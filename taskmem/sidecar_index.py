"""Immutable memory-mapped binary prototype index (.tmidx) and outward interval moments.

Stdlib-only implementation of the TMIDX001 binary layout:
  Section 0: 128-byte File Header (64-byte aligned)
  Section 1: Cluster Directory (K * 64 bytes)
  Section 2: Centroid Interval Table (K * 2 * d * 8 bytes)
  Section 3: Temporal Views Table (V views of 64-byte headers + K cluster intervals)
  Section 4: Member Metadata Arena (N * 24 bytes, CSR-ordered by cluster)
  Section 5: Vector Arena (N * d * 8 bytes, CSR-ordered by cluster)
  Section 6: 64-byte Footer (SHA-256 digest + magic mirror + total bytes)

No event prose, fact keys, tags, or source paths are stored in .tmidx files.
"""
from __future__ import annotations

import hashlib
import math
import mmap
import os
import struct
import sys
from pathlib import Path
from typing import Any

from .features import validate_vector

MAGIC = b"TMIDX001"
FORMAT_VERSION = 1
DTYPE_FLOAT64 = 0
DTYPE_FLOAT32 = 1
FLAG_OUTWARD_INTERVALS = 1

ALIGN = 64
HEADER_FMT = "<8sIBBHqQIIIIQd32sQQQQ"
HEADER_SIZE = struct.calcsize(HEADER_FMT)
assert HEADER_SIZE == 128

CLUSTER_FMT = "<IIQdddddQ"
CLUSTER_SIZE = struct.calcsize(CLUSTER_FMT)
assert CLUSTER_SIZE == 64

VIEW_HEADER_FMT = "<dddddddQ"
VIEW_HEADER_SIZE = struct.calcsize(VIEW_HEADER_FMT)
assert VIEW_HEADER_SIZE == 64

MEMBER_FMT = "<qqd"
MEMBER_SIZE = struct.calcsize(MEMBER_FMT)
assert MEMBER_SIZE == 24

FOOTER_FMT = "<32s8sQ16s"
FOOTER_SIZE = struct.calcsize(FOOTER_FMT)
assert FOOTER_SIZE == 64

_MARGIN_FACTOR = 32.0
_LITTLE_ENDIAN = sys.byteorder == "little"


def _align64(offset: int) -> int:
    return (offset + ALIGN - 1) & ~(ALIGN - 1)


def _pad64(buf: bytearray) -> None:
    rem = len(buf) & (ALIGN - 1)
    if rem:
        buf.extend(b"\x00" * (ALIGN - rem))


def _check_finite(value: float, label: str = "value") -> float:
    if not math.isfinite(value):
        raise ValueError(f"Non-finite floating-point {label} during certificate computation")
    return value


def rd_up(x: float) -> float:
    """Conservative 1-ULP upward step for IEEE 754 binary64 round-to-nearest results."""
    _check_finite(x)
    out = math.nextafter(x, math.inf)
    return _check_finite(out, "upward bound")


def rd_dn(x: float) -> float:
    """Conservative 1-ULP downward step for IEEE 754 binary64 round-to-nearest results."""
    _check_finite(x)
    out = math.nextafter(x, -math.inf)
    return _check_finite(out, "downward bound")


def ival_add(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    return rd_dn(a[0] + b[0]), rd_up(a[1] + b[1])


def ival_mul_nonneg(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    lo = 0.0 if (a[0] == 0.0 or b[0] == 0.0) else max(0.0, rd_dn(a[0] * b[0]))
    hi = 0.0 if (a[1] == 0.0 or b[1] == 0.0) else rd_up(a[1] * b[1])
    return lo, hi


def ival_mul(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    products = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    for p in products:
        _check_finite(p, "interval product")
    lo = min(products)
    hi = max(products)
    return (0.0 if lo == 0.0 and hi == 0.0 else rd_dn(lo)), (0.0 if lo == 0.0 and hi == 0.0 else rd_up(hi))


def ival_div_pos(num: tuple[float, float], den: tuple[float, float]) -> tuple[float, float]:
    if den[0] <= 0.0:
        raise ValueError("Interval denominator must be strictly positive")
    candidates = (num[0] / den[0], num[0] / den[1], num[1] / den[0], num[1] / den[1])
    for c in candidates:
        _check_finite(c, "interval quotient")
    lo = min(candidates)
    hi = max(candidates)
    return (0.0 if lo == 0.0 and hi == 0.0 else rd_dn(lo)), (0.0 if lo == 0.0 and hi == 0.0 else rd_up(hi))


def harmonic_weight_hi(n_a_hi: float, n_b_hi: float) -> float:
    """Overflow-free conservative upper bound on (N_A * N_B) / (N_A + N_B).

    Uses h(a, b) = n_min / (1 + n_min / n_max) <= n_min so large weights like 2^600
    never overflow N_A * N_B to infinity.
    """
    _check_finite(n_a_hi, "weight_a")
    _check_finite(n_b_hi, "weight_b")
    if n_a_hi <= 0.0 or n_b_hi <= 0.0:
        return 0.0
    n_min, n_max = (n_a_hi, n_b_hi) if n_a_hi <= n_b_hi else (n_b_hi, n_a_hi)
    ratio = n_min / n_max
    ratio_lo = max(0.0, rd_dn(ratio)) if ratio > 0.0 else 0.0
    denom_lo = max(1.0, rd_dn(1.0 + ratio_lo)) if ratio_lo > 0.0 else 1.0
    out = rd_up(n_min / denom_lo)
    return min(n_min, out) if out > n_min and denom_lo == 1.0 else out


def cgl_merge_intervals(
    a: dict[str, Any],
    b: dict[str, Any],
) -> dict[str, Any]:
    """Conservative Chan-Golub-LeVeque outward-interval merge (Proposition A.3).

    Inputs and output hold keys: weight_lo, weight_hi, c_lo, c_hi, m2_hi.
    """
    wa_lo, wa_hi = a["weight_lo"], a["weight_hi"]
    wb_lo, wb_hi = b["weight_lo"], b["weight_hi"]
    if wa_hi == 0.0:
        return dict(b)
    if wb_hi == 0.0:
        return dict(a)

    w_lo, w_hi = ival_add((wa_lo, wa_hi), (wb_lo, wb_hi))
    dim = len(a["c_lo"])
    c_lo = [0.0] * dim
    c_hi = [0.0] * dim
    diff_sq_hi = 0.0
    any_diff = False

    # Outward-rounded combined centroid: (N_A * c_A + N_B * c_B) / (N_A + N_B).
    # Divide each weight by N_AB first to avoid N_A * c_A overflow when weights are huge.
    frac_a = ival_div_pos((wa_lo, wa_hi), (w_lo, w_hi))
    frac_b = ival_div_pos((wb_lo, wb_hi), (w_lo, w_hi))
    for r in range(dim):
        ca = (a["c_lo"][r], a["c_hi"][r])
        cb = (b["c_lo"][r], b["c_hi"][r])
        # Convex combination stays inside [min(ca_lo, cb_lo), max(ca_hi, cb_hi)].
        t_a = ival_mul(frac_a, ca)
        t_b = ival_mul(frac_b, cb)
        comb_lo, comb_hi = ival_add(t_a, t_b)
        c_lo[r] = max(min(ca[0], cb[0]), comb_lo)
        c_hi[r] = min(max(ca[1], cb[1]), comb_hi)

        d1 = abs(ca[1] - cb[0])
        d2 = abs(cb[1] - ca[0])
        d_raw = d1 if d1 >= d2 else d2
        if d_raw > 0.0:
            any_diff = True
            d_hi = rd_up(d_raw)
            sq_hi = rd_up(d_hi * d_hi)
            diff_sq_hi = rd_up(diff_sq_hi + sq_hi) if diff_sq_hi > 0.0 else sq_hi

    if any_diff:
        h_hi = harmonic_weight_hi(wa_hi, wb_hi)
        cross_hi = rd_up(h_hi * diff_sq_hi)
    else:
        cross_hi = 0.0

    m2_sum = 0.0
    for term in (a["m2_hi"], b["m2_hi"], cross_hi):
        if term > 0.0:
            m2_sum = rd_up(m2_sum + term) if m2_sum > 0.0 else term

    return {
        "weight_lo": max(0.0, w_lo),
        "weight_hi": w_hi,
        "c_lo": c_lo,
        "c_hi": c_hi,
        "m2_hi": m2_sum,
    }


def compute_cluster_intervals(
    vectors: list[list[float]],
    weights: list[float],
    dim: int,
) -> dict[str, Any]:
    """Compute outward-rounded centered moments directly from source points."""
    if not vectors:
        return {
            "weight_lo": 0.0,
            "weight_hi": 0.0,
            "c_lo": [0.0] * dim,
            "c_hi": [0.0] * dim,
            "center_mid": [0.0] * dim,
            "m2_hi": 0.0,
            "radius_hi": 0.0,
            "center_radius_err": 0.0,
        }

    # Exact-source weight sum interval via sequential outward addition.
    w_lo = w_hi = 0.0
    nonzero_indices = []
    for idx, w in enumerate(weights):
        _check_finite(w, "weight")
        if w < 0.0:
            raise ValueError("Weights must be nonnegative")
        if w > 0.0:
            nonzero_indices.append(idx)
            if w_hi == 0.0:
                w_lo = w_hi = w
            else:
                w_lo, w_hi = ival_add((w_lo, w_hi), (w, w))

    if not nonzero_indices:
        return {
            "weight_lo": 0.0,
            "weight_hi": 0.0,
            "c_lo": [0.0] * dim,
            "c_hi": [0.0] * dim,
            "center_mid": [0.0] * dim,
            "m2_hi": 0.0,
            "radius_hi": 0.0,
            "center_radius_err": 0.0,
        }

    # Shift by an anchor point before summing so large common offsets (e.g., 1e8)
    # do not widen the centroid interval or lose precision in (z_i - c).
    anchor = vectors[nonzero_indices[0]]
    max_w = max(weights[i] for i in nonzero_indices)
    ds_lo = [0.0] * dim
    ds_hi = [0.0] * dim
    scaled_w_lo = scaled_w_hi = 0.0
    shifted_iv: list[list[tuple[float, float]]] = []
    for pos, idx in enumerate(nonzero_indices):
        rel = weights[idx] / max_w
        rel_iv = (1.0, 1.0) if weights[idx] == max_w else (max(0.0, rd_dn(rel)), rd_up(rel))
        if pos == 0:
            scaled_w_lo, scaled_w_hi = rel_iv
        else:
            scaled_w_lo, scaled_w_hi = ival_add((scaled_w_lo, scaled_w_hi), rel_iv)
        vec = vectors[idx]
        row_shift: list[tuple[float, float]] = []
        for r in range(dim):
            diff = vec[r] - anchor[r]
            _check_finite(diff, "anchored coordinate difference")
            d_iv = (0.0, 0.0) if diff == 0.0 else (rd_dn(diff), rd_up(diff))
            row_shift.append(d_iv)
            term = ival_mul(rel_iv, d_iv)
            if pos == 0:
                ds_lo[r], ds_hi[r] = term
            else:
                ds_lo[r], ds_hi[r] = ival_add((ds_lo[r], ds_hi[r]), term)
        shifted_iv.append(row_shift)

    dc_lo = [0.0] * dim
    dc_hi = [0.0] * dim
    c_lo = [0.0] * dim
    c_hi = [0.0] * dim
    center_mid = [0.0] * dim
    err_sq_hi = 0.0
    for r in range(dim):
        dlo_r, dhi_r = ival_div_pos((ds_lo[r], ds_hi[r]), (scaled_w_lo, scaled_w_hi))
        dc_lo[r], dc_hi[r] = dlo_r, dhi_r
        lo_r, hi_r = ival_add((anchor[r], anchor[r]), (dlo_r, dhi_r))
        # Clamp centroid interval to observed coordinate min/max.
        coord_min = min(vectors[i][r] for i in nonzero_indices)
        coord_max = max(vectors[i][r] for i in nonzero_indices)
        lo_r = max(coord_min, lo_r)
        hi_r = min(coord_max, hi_r)
        if lo_r > hi_r:
            mid = 0.5 * (coord_min + coord_max)
            lo_r, hi_r = mid, mid
        c_lo[r] = lo_r
        c_hi[r] = hi_r
        center_mid[r] = 0.5 * (lo_r + hi_r)
        half_w = max(center_mid[r] - lo_r, hi_r - center_mid[r])
        if half_w > 0.0:
            hw_hi = rd_up(half_w)
            err_sq_hi = rd_up(err_sq_hi + rd_up(hw_hi * hw_hi)) if err_sq_hi > 0.0 else rd_up(hw_hi * hw_hi)

    center_radius_err = rd_up(math.sqrt(err_sq_hi)) if err_sq_hi > 0.0 else 0.0

    # Conservative upper bound on M_2 = sum_i w_i ||(z_i - anchor) - delta_c||^2.
    m2_hi = 0.0
    for pos, idx in enumerate(nonzero_indices):
        row_shift = shifted_iv[pos]
        w = weights[idx]
        sq_hi = 0.0
        for r in range(dim):
            s_iv = row_shift[r]
            d1 = abs(s_iv[1] - dc_lo[r])
            d2 = abs(dc_hi[r] - s_iv[0])
            d_raw = d1 if d1 >= d2 else d2
            if d_raw > 0.0:
                d_hi = rd_up(d_raw)
                d2_hi = rd_up(d_hi * d_hi)
                sq_hi = rd_up(sq_hi + d2_hi) if sq_hi > 0.0 else d2_hi
        if sq_hi > 0.0:
            term_hi = rd_up(w * sq_hi)
            m2_hi = rd_up(m2_hi + term_hi) if m2_hi > 0.0 else term_hi

    # Covering radius around center_mid (used by metric_search) with outward step.
    radius_raw = max(math.dist(v, center_mid) for v in vectors)
    radius_hi = rd_up(radius_raw) if radius_raw > 0.0 else 0.0

    return {
        "weight_lo": max(0.0, w_lo),
        "weight_hi": w_hi,
        "c_lo": c_lo,
        "c_hi": c_hi,
        "center_mid": center_mid,
        "m2_hi": m2_hi,
        "radius_hi": radius_hi,
        "center_radius_err": center_radius_err,
    }


def build_tmidx(
    snapshot: dict[str, Any],
    *,
    revision: int,
    state_version: int,
    feature_version: str,
    seq_by_id: dict[int, int] | None = None,
) -> tuple[bytes, str, dict[str, Any]]:
    """Serialize a build_snapshot() result into the TMIDX001 binary format.

    Returns ``(payload_bytes, sha256_hex, summary_dict)``.
    """
    dim = int(snapshot["dimension"])
    records = snapshot["records"]
    clusters = snapshot["clusters"]
    views = snapshot["views"]
    now = float(snapshot["created_at"])
    by_id = {r["id"]: r for r in records}
    seq_map = seq_by_id or {}

    k_count = len(clusters)
    v_count = len(views)
    n_count = len(records)

    # Precompute CSR cluster layouts and outward-rounded uniform cluster intervals.
    ordered_records: list[dict[str, Any]] = []
    cluster_rows: list[tuple[int, int, int, float, float, float, float, float, int]] = []
    centroid_intervals: list[tuple[list[float], list[float]]] = []
    member_groups: list[list[dict[str, Any]]] = []

    offset = 0
    for j, group in enumerate(clusters):
        m_ids = sorted(group["member_ids"])
        m_recs = [by_id[eid] for eid in m_ids]
        member_groups.append(m_recs)
        m_vecs = [r["vector"] for r in m_recs]
        iv = compute_cluster_intervals(m_vecs, [1.0] * len(m_vecs), dim)
        cluster_rows.append((
            j,
            len(m_recs),
            offset,
            iv["weight_lo"],
            iv["weight_hi"],
            iv["m2_hi"],
            iv["radius_hi"],
            iv["center_radius_err"],
            0,
        ))
        centroid_intervals.append((iv["c_lo"], iv["c_hi"]))
        ordered_records.extend(m_recs)
        offset += len(m_recs)

    if offset != n_count:
        raise ValueError("Cluster memberships do not partition snapshot records")

    # Precompute outward-rounded temporal view moments.
    view_blobs: list[bytes] = []
    view_summaries: list[dict[str, Any]] = []
    vec_pack_fmt = f"<{dim}d" if dim else ""
    for view in views:
        decay = view["decay_seconds"]
        scale = float(view["weight_scale_log"])
        if decay is None or not ordered_records:
            rec_weights = {r["id"]: 1.0 for r in ordered_records}
        else:
            latest = max(min(now, r["created_at"]) for r in ordered_records)
            rec_weights = {
                r["id"]: math.exp(-(latest - min(now, r["created_at"])) / decay)
                for r in ordered_records
            }

        tw_lo = tw_hi = 0.0
        m2_total_hi = 0.0
        vc_buf = bytearray()
        for m_recs in member_groups:
            m_vecs = [r["vector"] for r in m_recs]
            m_w = [rec_weights[r["id"]] for r in m_recs]
            iv = compute_cluster_intervals(m_vecs, m_w, dim)
            if iv["weight_hi"] > 0.0:
                if tw_hi == 0.0:
                    tw_lo, tw_hi = iv["weight_lo"], iv["weight_hi"]
                else:
                    tw_lo, tw_hi = ival_add((tw_lo, tw_hi), (iv["weight_lo"], iv["weight_hi"]))
            if iv["m2_hi"] > 0.0:
                m2_total_hi = rd_up(m2_total_hi + iv["m2_hi"]) if m2_total_hi > 0.0 else iv["m2_hi"]
            vc_buf.extend(struct.pack("<ddd", iv["weight_lo"], iv["weight_hi"], iv["m2_hi"]))
            if dim:
                vc_buf.extend(struct.pack(vec_pack_fmt, *iv["c_lo"]))
                vc_buf.extend(struct.pack(vec_pack_fmt, *iv["c_hi"]))

        if tw_lo > 0.0 and m2_total_hi > 0.0:
            dist_hi = rd_up(m2_total_hi / tw_lo)
            lip_hi = rd_up(math.sqrt(dist_hi))
            hess_hi = rd_up(dist_hi / 2.0)
        else:
            dist_hi = lip_hi = hess_hi = 0.0

        vh = struct.pack(
            VIEW_HEADER_FMT,
            0.0 if decay is None else float(decay),
            scale,
            tw_lo,
            tw_hi,
            dist_hi,
            lip_hi,
            hess_hi,
            0,
        )
        view_blobs.append(vh + bytes(vc_buf))
        view_summaries.append({
            "name": view["name"],
            "decay_seconds": decay,
            "weight_scale_log": scale,
            "total_weight": view["total_weight"],
            "distortion": view["distortion"],
            "distortion_hi": dist_hi,
            "unit_lipschitz_error_bound_hi": lip_hi,
            "unit_hessian_error_bound_hi": hess_hi,
        })

    # Assemble 64-byte aligned sections.
    body = bytearray(HEADER_SIZE)

    # Section 1: Cluster Directory (starts immediately at 128, already 64-byte aligned).
    for row in cluster_rows:
        body.extend(struct.pack(CLUSTER_FMT, *row))
    _pad64(body)

    # Section 2: Centroid Interval Table.
    off_centroids = len(body)
    if dim:
        for c_lo, c_hi in centroid_intervals:
            body.extend(struct.pack(vec_pack_fmt, *c_lo))
            body.extend(struct.pack(vec_pack_fmt, *c_hi))
    _pad64(body)

    # Section 3: Temporal Views Table.
    off_views = len(body)
    for blob in view_blobs:
        body.extend(blob)
    _pad64(body)

    # Section 4: Member Metadata Arena.
    off_members = len(body)
    for rec in ordered_records:
        eid = int(rec["id"])
        body.extend(struct.pack(MEMBER_FMT, eid, int(seq_map.get(eid, -1)), float(rec["created_at"])))
    _pad64(body)

    # Section 5: Vector Arena.
    off_vectors = len(body)
    if dim:
        for rec in ordered_records:
            body.extend(struct.pack(vec_pack_fmt, *rec["vector"]))
    _pad64(body)

    # Fill Header now that all offsets are final.
    feature_hash = hashlib.sha256(feature_version.encode("utf-8")).digest()
    header = struct.pack(
        HEADER_FMT,
        MAGIC,
        FORMAT_VERSION,
        DTYPE_FLOAT64,
        FLAG_OUTWARD_INTERVALS,
        0,
        int(revision),
        int(state_version),
        dim,
        k_count,
        v_count,
        0,
        n_count,
        now,
        feature_hash,
        off_centroids,
        off_views,
        off_members,
        off_vectors,
    )
    body[:HEADER_SIZE] = header

    # Section 6: Footer with SHA-256 over [0..off_footer).
    digest = hashlib.sha256(body).digest()
    total_bytes = len(body) + FOOTER_SIZE
    footer = struct.pack(FOOTER_FMT, digest, MAGIC, total_bytes, b"\x00" * 16)
    body.extend(footer)

    payload = bytes(body)
    sha_hex = hashlib.sha256(payload).hexdigest()
    summary = {
        "as_of": now,
        "clusters": k_count,
        "views": view_summaries,
        "certificate": {
            **snapshot["certificate"],
            "arithmetic": "binary64 outward-rounded intervals (Chan-Golub-LeVeque centered moments, overflow-free harmonic merge)",
            "format": "TMIDX001",
            "vector_dtype": "float64",
        },
    }
    return payload, sha_hex, summary


def parse_and_validate_header(
    buf: memoryview | mmap.mmap | bytes,
    *,
    expected_revision: int | None = None,
    expected_state_version: int | None = None,
    expected_feature_version: str | None = None,
    verify_full_sha256: bool = False,
) -> dict[str, Any]:
    """Validate header, footer bounds, and section alignment without scanning Section 5."""
    total_len = len(buf)
    if total_len < HEADER_SIZE + FOOTER_SIZE or (total_len & (ALIGN - 1)) != 0:
        raise ValueError("Invalid .tmidx file size or alignment")

    fields = struct.unpack_from(HEADER_FMT, buf, 0)
    (
        magic,
        fmt_ver,
        vec_dtype,
        flags,
        _res_flags,
        revision,
        state_version,
        dim,
        k_count,
        v_count,
        _reserved,
        n_count,
        as_of_time,
        feature_hash,
        off_centroids,
        off_views,
        off_members,
        off_vectors,
    ) = fields

    if magic != MAGIC:
        raise ValueError("Invalid .tmidx magic header")
    if fmt_ver != FORMAT_VERSION:
        raise ValueError(f"Unsupported .tmidx format version {fmt_ver}")
    if vec_dtype != DTYPE_FLOAT64:
        raise ValueError(f"Unsupported .tmidx vector_dtype {vec_dtype}")
    if expected_revision is not None and revision != expected_revision:
        raise ValueError("Sidecar revision mismatch")
    if expected_state_version is not None and state_version != expected_state_version:
        raise ValueError("Sidecar state_version mismatch")
    if expected_feature_version is not None:
        want = hashlib.sha256(expected_feature_version.encode("utf-8")).digest()
        if feature_hash != want:
            raise ValueError("Sidecar feature_version mismatch")

    off_footer = total_len - FOOTER_SIZE
    footer_digest, magic_mirror, footer_total, _fres = struct.unpack_from(FOOTER_FMT, buf, off_footer)
    if magic_mirror != MAGIC or footer_total != total_len:
        raise ValueError("Corrupted .tmidx footer")

    # Validate 64-byte alignment and non-overlapping monotonic section layout.
    cluster_end = _align64(HEADER_SIZE + k_count * CLUSTER_SIZE)
    centroids_end = _align64(off_centroids + k_count * 2 * dim * 8)
    members_end = _align64(off_members + n_count * MEMBER_SIZE)
    vectors_end = _align64(off_vectors + n_count * dim * 8)

    offsets = (HEADER_SIZE, off_centroids, off_views, off_members, off_vectors, off_footer)
    for off in offsets:
        if (off & (ALIGN - 1)) != 0:
            raise ValueError("Unaligned .tmidx section offset")
    if not (
        cluster_end <= off_centroids
        and centroids_end <= off_views
        and off_views <= off_members
        and members_end <= off_vectors
        and vectors_end <= off_footer
    ):
        raise ValueError("Overlapping or truncated .tmidx sections")

    if bool(n_count) != bool(k_count):
        raise ValueError("Inconsistent record_count and cluster_count in .tmidx header")

    if verify_full_sha256:
        actual = hashlib.sha256(memoryview(buf)[:off_footer]).digest()
        if actual != footer_digest:
            raise ValueError("Sidecar SHA-256 integrity check failed")

    return {
        "revision": revision,
        "state_version": state_version,
        "dimension": dim,
        "cluster_count": k_count,
        "view_count": v_count,
        "record_count": n_count,
        "as_of_time": as_of_time,
        "flags": flags,
        "off_centroids": off_centroids,
        "off_views": off_views,
        "off_members": off_members,
        "off_vectors": off_vectors,
        "off_footer": off_footer,
        "footer_digest": footer_digest,
    }


def _vec_view(mv: memoryview, byte_offset: int, dim: int):
    end = byte_offset + dim * 8
    if _LITTLE_ENDIAN:
        return mv[byte_offset:end].cast("d")
    return struct.unpack_from(f"<{dim}d", mv, byte_offset)


def _member_distances(mv, meta, query, indices):
    stride = meta["dimension"] * 8
    for idx in indices:
        eid, = struct.unpack_from("<q", mv, meta["off_members"] + idx * MEMBER_SIZE)
        vector = _vec_view(mv, meta["off_vectors"] + idx * stride, meta["dimension"])
        yield math.dist(query, vector), eid


def search_tmidx_buffer(
    buf: memoryview | mmap.mmap | bytes,
    query_vector: list[float],
    *,
    k: int = 8,
    max_groups: int | None = None,
    expected_revision: int | None = None,
    expected_state_version: int | None = None,
    expected_feature_version: str | None = None,
    verify_full_sha256: bool = False,
    backend: str = "auto",
) -> dict[str, Any]:
    """Exact triangle-inequality metric search directly over an mmap/memoryview .tmidx buffer.

    Only Section 0, Section 1, Section 2, Section 6, and unpruned cluster slices of
    Sections 4 and 5 are touched.
    """
    if isinstance(k, bool) or not isinstance(k, int) or k < 0:
        raise ValueError("k must be a nonnegative integer")
    if max_groups is not None and (isinstance(max_groups, bool) or not isinstance(max_groups, int) or max_groups < 0):
        raise ValueError("max_groups must be a nonnegative integer")
    if backend not in ("auto", "python", "native"):
        raise ValueError("backend must be auto, python or native")
    scanner = None
    if backend != "python":
        from .metric_native import load
        scanner = load()
        if scanner is None and backend == "native":
            raise ValueError("Native metric filter unavailable; run taskmem build-metric first")
    member_filter = "native" if scanner is not None else "python"

    meta = parse_and_validate_header(
        buf,
        expected_revision=expected_revision,
        expected_state_version=expected_state_version,
        expected_feature_version=expected_feature_version,
        verify_full_sha256=verify_full_sha256,
    )
    dim = meta["dimension"]
    k_count = meta["cluster_count"]
    n_count = meta["record_count"]
    query = validate_vector(query_vector, dim if dim else None)

    target = min(k, n_count)
    if k_count == 0 or n_count == 0:
        return {
            "matches": [],
            "exact": True,
            "requested_k": k,
            "effective_k": 0,
            "searched_groups": 0,
            "total_groups": 0,
            "examined_records": 0,
            "distance_evaluations": 0,
            "member_filter": member_filter,
            "remaining_lower_bound": None,
            "certificate": {
                "scope": "Euclidean feature metric only; no semantic or answer guarantee",
                "method": "covering-radius triangle inequality over mmap TMIDX001; strict cutoff and source-id ties",
                "arithmetic": "binary64 with outward-rounded radius and dimension-scaled safety margin",
                "margin_factor": _MARGIN_FACTOR,
                "format": "TMIDX001",
            },
        }

    mv = memoryview(buf)
    off_centroids = meta["off_centroids"]
    off_members = meta["off_members"]
    off_vectors = meta["off_vectors"]
    centroid_stride = 2 * dim * 8
    vec_stride = dim * 8

    # Phase A: read only Cluster Directory (Section 1) and Centroid Intervals (Section 2).
    ordered: list[tuple[float, int, int, int]] = []
    expected_off = 0
    for j in range(k_count):
        cid, m_cnt, m_off, _w_lo, _w_hi, _m2_hi, radius_hi, _c_err, _res = struct.unpack_from(
            CLUSTER_FMT, mv, HEADER_SIZE + j * CLUSTER_SIZE
        )
        if cid != j or m_cnt == 0 or m_off != expected_off or not math.isfinite(radius_hi) or radius_hi < 0.0:
            raise ValueError("Corrupted .tmidx cluster directory")
        expected_off += m_cnt

        c_base = off_centroids + j * centroid_stride
        c_lo = _vec_view(mv, c_base, dim)
        c_hi = _vec_view(mv, c_base + vec_stride, dim)
        center_mid = [0.5 * (c_lo[r] + c_hi[r]) for r in range(dim)]
        center_distance = math.dist(query, center_mid)
        margin = _MARGIN_FACTOR * sys.float_info.epsilon * (dim + 2) * max(1.0, center_distance, radius_hi)
        lower_bound = max(0.0, center_distance - radius_hi - margin)
        ordered.append((lower_bound, cid, m_off, m_cnt))

    if expected_off != n_count:
        raise ValueError("Cluster directory member counts do not sum to record_count")

    ordered.sort(key=lambda item: (item[0], item[1]))

    # Phase B: fault in only unpruned cluster slices from Sections 4 and 5.
    best: list[tuple[float, int]] = []
    examined = 0
    evaluations = 0
    searched = 0
    for lower_bound, _cid, m_off, m_cnt in ordered:
        if target == 0:
            break
        if len(best) == target and lower_bound > best[-1][0]:
            break
        if max_groups is not None and searched >= max_groups:
            break
        end = m_off + m_cnt
        start = m_off
        if scanner is not None and len(best) < target:
            # Establish an exact cutoff before filtering, even for a single large group.
            start = min(end, m_off + target - len(best))
            best.extend(_member_distances(mv, meta, query, range(m_off, start)))
            best.sort()
            evaluations += start - m_off
        rows = range(start, end)
        kept = None
        if scanner is not None and rows:
            block = mv[off_vectors + start * vec_stride:off_vectors + end * vec_stride]
            kept = scanner(block, query, best[-1][0])
        if kept is not None:
            rows = (start + offset for offset in kept)
        best.extend(_member_distances(mv, meta, query, rows))
        evaluations += end - start if kept is None else len(kept)
        examined += m_cnt
        best.sort()
        best = best[:target]
        searched += 1

    remaining = ordered[searched][0] if searched < len(ordered) else None
    exact = (
        target == 0
        or searched == len(ordered)
        or (len(best) == target and remaining is not None and remaining > best[-1][0])
    )
    matches = []
    for value, eid in best:
        square = value * value
        if not math.isfinite(square):
            raise ValueError("squared query distance exceeds the floating-point range")
        matches.append({"id": eid, "distance": value, "squared_distance": square})

    return {
        "matches": matches,
        "exact": bool(exact),
        "requested_k": k,
        "effective_k": target,
        "searched_groups": searched,
        "total_groups": k_count,
        "examined_records": examined,
        "distance_evaluations": evaluations,
        "member_filter": member_filter,
        "remaining_lower_bound": remaining,
        "certificate": {
            "scope": "Euclidean feature metric only; no semantic or answer guarantee",
            "method": "covering-radius triangle inequality over mmap TMIDX001; strict cutoff and source-id ties",
            "arithmetic": "binary64 with outward-rounded radius and dimension-scaled safety margin",
            "margin_factor": _MARGIN_FACTOR,
            "format": "TMIDX001",
        },
    }


def search_tmidx_file(
    path: str | Path,
    query_vector: list[float],
    *,
    k: int = 8,
    max_groups: int | None = None,
    expected_revision: int | None = None,
    expected_state_version: int | None = None,
    expected_feature_version: str | None = None,
    verify_full_sha256: bool = False,
    backend: str = "auto",
) -> dict[str, Any]:
    """Open a .tmidx file read-only with mmap and run sublinear metric search."""
    with open(path, "rb") as handle:
        with mmap.mmap(handle.fileno(), 0, access=mmap.ACCESS_READ) as mm:
            return search_tmidx_buffer(
                mm,
                query_vector,
                k=k,
                max_groups=max_groups,
                expected_revision=expected_revision,
                expected_state_version=expected_state_version,
                expected_feature_version=expected_feature_version,
                verify_full_sha256=verify_full_sha256,
                backend=backend,
            )


def atomic_write_sidecar(target_path: Path, payload: bytes) -> None:
    """Write payload to a 0600 temp file, fsync, atomically rename, and fsync dir."""
    parent = target_path.parent
    parent.mkdir(parents=True, exist_ok=True)
    try:
        parent.chmod(0o700)
    except OSError:
        pass
    tmp_path = parent / f".{target_path.name}.{os.getpid()}.tmp"
    fd = os.open(tmp_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    try:
        try:
            view = memoryview(payload)
            written = 0
            while written < len(view):
                written += os.write(fd, view[written:])
            os.fsync(fd)
        finally:
            os.close(fd)
        os.replace(tmp_path, target_path)
    except BaseException:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass
        raise
    try:
        dir_fd = os.open(parent, os.O_RDONLY)
        try:
            os.fsync(dir_fd)
        finally:
            os.close(dir_fd)
    except OSError:
        pass


def secure_delete_file(path: Path) -> bool:
    """Overwrite file contents with zeros, fsync, and unlink. Returns True if gone."""
    if not path.exists():
        return True
    try:
        size = path.stat().st_size
        if size > 0:
            with open(path, "r+b") as handle:
                zero_chunk = b"\x00" * min(size, 65536)
                remaining = size
                while remaining > 0:
                    chunk = zero_chunk if remaining >= len(zero_chunk) else b"\x00" * remaining
                    handle.write(chunk)
                    remaining -= len(chunk)
                handle.flush()
                os.fsync(handle.fileno())
        path.unlink()
        return True
    except FileNotFoundError:
        return True
    except OSError:
        return False
