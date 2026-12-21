//! TMIDX001, version 2. Only a fully checked immutable generation can prune.
use crate::{
    domain::{StoreError, StoreResult, evidence::DIMENSION},
    features::{
        digest::sha256_hex,
        vector::{check_coordinates, decode_vector_le},
    },
    math::metric::{covering_radius_enclosing, euclidean_distance},
    storage::{
        events::{self, Snapshot},
        io::filesystem::SidecarDir,
    },
};
use num_bigint::BigInt;
use rusqlite::{Connection, Transaction, TransactionBehavior};
use sha2::{Digest, Sha256};
use std::{
    collections::{HashSet, VecDeque},
    io::Read,
    path::{Path, PathBuf},
    sync::{Arc, Mutex, OnceLock},
};

const MAGIC: &[u8; 8] = b"TMIDX001";
fn invalid() -> StoreError {
    StoreError::record("invalid or inconsistent TMIDX001 index")
}
fn add(a: usize, b: usize) -> StoreResult<usize> {
    a.checked_add(b).ok_or_else(invalid)
}
fn mul(a: usize, b: usize) -> StoreResult<usize> {
    a.checked_mul(b).ok_or_else(invalid)
}
fn align(a: usize) -> StoreResult<usize> {
    let a_u64 = a as u64;
    if !taskmem_scalar::align64_valid(a_u64) {
        return Err(invalid());
    }
    usize::try_from(taskmem_scalar::align64_rounded(a_u64)).map_err(|_| invalid())
}
fn count(a: u64) -> StoreResult<usize> {
    usize::try_from(a).map_err(|_| invalid())
}
fn finite(x: f64) -> StoreResult<f64> {
    if x.is_finite() { Ok(x) } else { Err(invalid()) }
}
fn up(x: f64) -> StoreResult<f64> {
    finite(finite(x)?.next_up())
}
fn down(x: f64) -> StoreResult<f64> {
    finite(finite(x)?.next_down())
}
fn midpoint(lo: f64, hi: f64) -> f64 {
    let mid = (lo + hi) * 0.5;
    (if mid.is_finite() {
        mid
    } else {
        lo * 0.5 + hi * 0.5
    })
    .clamp(lo, hi)
}
#[derive(Clone, Copy, Default, Debug)]
struct Interval {
    lo: f64,
    hi: f64,
}
impl Interval {
    fn point(x: f64) -> Self {
        Self { lo: x, hi: x }
    }
    fn enclosing(x: f64) -> StoreResult<Self> {
        Ok(Self {
            lo: down(x)?,
            hi: up(x)?,
        })
    }
    fn plus(self, b: Self) -> StoreResult<Self> {
        Ok(Self {
            lo: down(self.lo + b.lo)?,
            hi: up(self.hi + b.hi)?,
        })
    }
    fn bounds(xs: [f64; 4]) -> StoreResult<Self> {
        let mut lo = f64::INFINITY;
        let mut hi = f64::NEG_INFINITY;
        for x in xs {
            finite(x)?;
            lo = lo.min(x);
            hi = hi.max(x);
        }
        Ok(Self {
            lo: down(lo)?,
            hi: up(hi)?,
        })
    }
    fn zero(self) -> bool {
        self.lo == 0.0 && self.hi == 0.0
    }
    fn times(self, b: Self) -> StoreResult<Self> {
        if self.zero() || b.zero() {
            return Ok(Self::default());
        }
        Self::bounds([
            self.lo * b.lo,
            self.lo * b.hi,
            self.hi * b.lo,
            self.hi * b.hi,
        ])
    }
    fn div(self, b: Self) -> StoreResult<Self> {
        if b.lo <= 0.0 {
            return Err(invalid());
        }
        if self.zero() {
            return Ok(self);
        }
        Self::bounds([
            self.lo / b.lo,
            self.lo / b.hi,
            self.hi / b.lo,
            self.hi / b.hi,
        ])
    }
}
fn accum(total: f64, term: f64) -> StoreResult<f64> {
    if term == 0.0 {
        Ok(total)
    } else if total == 0.0 {
        Ok(term)
    } else {
        up(total + term)
    }
}

#[derive(Debug, Clone)]
pub struct Member {
    pub id: i64,
    pub seq: i64,
    pub created_at: f64,
    pub vector: Vec<f64>,
}
#[derive(Debug, Clone, Copy)]
pub struct View {
    pub decay_seconds: Option<f64>,
    pub weight_scale_log: f64,
}
#[derive(Debug, Clone, Copy)]
pub struct Identity<'a> {
    pub revision: i64,
    pub state_version: u64,
    pub feature_version: &'a str,
}
struct Moments {
    weight: Interval,
    center: Vec<Interval>,
    m2: f64,
    error: f64,
}
fn moments(group: &[&Member], weights: &[f64], dim: usize) -> StoreResult<Moments> {
    let mut result = Moments {
        weight: Interval::default(),
        center: vec![Interval::default(); dim],
        m2: 0.0,
        error: 0.0,
    };
    let active: Vec<_> = group
        .iter()
        .zip(weights)
        .filter(|(_, w)| **w > 0.0)
        .collect();
    let Some((anchor, _)) = active.first().copied() else {
        return Ok(result);
    };
    let max = weights.iter().copied().fold(0.0, f64::max);
    let mut scaled = Interval::default();
    let mut sums = vec![Interval::default(); dim];
    let mut min = anchor.vector.clone();
    let mut max_coord = min.clone();
    let mut shifts = Vec::new();
    for (i, (&member, &w)) in active.iter().copied().enumerate() {
        let weight = Interval::point(w);
        result.weight = if i == 0 {
            weight
        } else {
            result.weight.plus(weight)?
        };
        let relative = if w == max {
            Interval::point(1.0)
        } else {
            let r = Interval::enclosing(w / max)?;
            Interval {
                lo: r.lo.max(0.0),
                hi: r.hi,
            }
        };
        scaled = if i == 0 {
            relative
        } else {
            scaled.plus(relative)?
        };
        let mut row = Vec::with_capacity(dim);
        for d in 0..dim {
            let x = member.vector[d];
            let diff = x - anchor.vector[d];
            let delta = if diff == 0.0 {
                Interval::default()
            } else {
                Interval::enclosing(diff)?
            };
            let term = relative.times(delta)?;
            sums[d] = if i == 0 { term } else { sums[d].plus(term)? };
            min[d] = min[d].min(x);
            max_coord[d] = max_coord[d].max(x);
            row.push(delta);
        }
        shifts.push((w, row));
    }
    let mut err2 = 0.0;
    for d in 0..dim {
        sums[d] = sums[d].div(scaled)?;
        let c = Interval::point(anchor.vector[d]).plus(sums[d])?;
        let lo = c.lo.max(min[d]);
        let hi = c.hi.min(max_coord[d]);
        if lo > hi {
            return Err(invalid());
        }
        result.center[d] = Interval { lo, hi };
        let mid = midpoint(lo, hi);
        let err = (mid - lo).max(hi - mid);
        if err > 0.0 {
            let e = up(err)?;
            err2 = accum(err2, up(e * e)?)?;
        }
    }
    if err2 > 0.0 {
        result.error = up(err2.sqrt())?;
    }
    for (weight, row) in shifts {
        let mut squared = 0.0;
        for (shift, c) in row.iter().zip(&sums) {
            let d = (shift.hi - c.lo).abs().max((c.hi - shift.lo).abs());
            if d > 0.0 {
                let d = up(d)?;
                squared = accum(squared, up(d * d)?)?;
            }
        }
        if squared > 0.0 {
            result.m2 = accum(result.m2, up(weight * squared)?)?;
        }
    }
    result.weight.lo = result.weight.lo.max(0.0);
    Ok(result)
}
struct Layout {
    center: usize,
    views: usize,
    members: usize,
    vectors: usize,
    footer: usize,
}
struct Sizes {
    clusters: usize,
    center: usize,
    views: usize,
    members: usize,
    vectors: usize,
    view_stride: usize,
}
impl Sizes {
    fn new(dim: usize, k: usize, v: usize, n: usize) -> StoreResult<Self> {
        let center_stride = mul(dim, 16)?;
        let view_stride = add(64, mul(k, add(24, center_stride)?)?)?;
        Ok(Self {
            clusters: mul(k, 64)?,
            center: mul(k, center_stride)?,
            views: mul(v, view_stride)?,
            members: mul(n, 24)?,
            vectors: mul(n, mul(dim, 8)?)?,
            view_stride,
        })
    }
    fn layout(&self) -> StoreResult<Layout> {
        let center = align(add(128, self.clusters)?)?;
        let views = align(add(center, self.center)?)?;
        let members = align(add(views, self.views)?)?;
        let vectors = align(add(members, self.members)?)?;
        let footer = align(add(vectors, self.vectors)?)?;
        Ok(Layout {
            center,
            views,
            members,
            vectors,
            footer,
        })
    }
}
fn n32(x: usize) -> StoreResult<u32> {
    u32::try_from(x).map_err(|_| invalid())
}
fn floats(buf: &mut Vec<u8>, xs: impl IntoIterator<Item = f64>) {
    for x in xs {
        buf.extend(x.to_le_bytes());
    }
}
fn endpoints(buf: &mut Vec<u8>, center: &[Interval]) {
    floats(buf, center.iter().map(|c| c.lo));
    floats(buf, center.iter().map(|c| c.hi));
}
pub fn build(
    dim: usize,
    groups: &[Vec<Member>],
    views: &[View],
    identity: Identity,
    now: f64,
) -> StoreResult<Vec<u8>> {
    finite(now)?;
    let n = groups.iter().try_fold(0usize, |n, g| add(n, g.len()))?;
    let k = groups.len();
    let sizes = Sizes::new(dim, k, views.len(), n)?;
    let layout = sizes.layout()?;
    let total = add(layout.footer, 64)?;
    let mut out = Vec::new();
    out.try_reserve_exact(total).map_err(|_| invalid())?;
    out.extend(MAGIC);
    out.extend(2u32.to_le_bytes());
    out.extend([0, 1, 0, 0]);
    out.extend(identity.revision.to_le_bytes());
    out.extend(identity.state_version.to_le_bytes());
    for x in [n32(dim)?, n32(k)?, n32(views.len())?, 0] {
        out.extend(x.to_le_bytes());
    }
    out.extend((n as u64).to_le_bytes());
    out.extend(now.to_le_bytes());
    out.extend(Sha256::digest(identity.feature_version));
    for o in [layout.center, layout.views, layout.members, layout.vectors] {
        out.extend((o as u64).to_le_bytes());
    }
    let mut ids = HashSet::new();
    let mut start = 0usize;
    let mut ordered = Vec::new();
    let mut centers = Vec::new();
    let mut latest = f64::NEG_INFINITY;
    for (j, g) in groups.iter().enumerate() {
        if g.is_empty() {
            return Err(invalid());
        }
        let mut group = g.iter().collect::<Vec<_>>();
        group.sort_by_key(|m| m.id);
        for member in &group {
            check_coordinates(&member.vector, Some(dim))?;
            finite(member.created_at)?;
            latest = latest.max(member.created_at.min(now));
            if !ids.insert(member.id) {
                return Err(invalid());
            }
        }
        let moments = moments(&group, &vec![1.0; group.len()], dim)?;
        let mid = moments
            .center
            .iter()
            .map(|c| midpoint(c.lo, c.hi))
            .collect::<Vec<_>>();
        let points = group
            .iter()
            .map(|m| m.vector.as_slice())
            .collect::<Vec<_>>();
        let radius = covering_radius_enclosing(&mid, &points)?;
        out.extend(n32(j)?.to_le_bytes());
        out.extend(n32(g.len())?.to_le_bytes());
        out.extend((start as u64).to_le_bytes());
        floats(
            &mut out,
            [
                moments.weight.lo,
                moments.weight.hi,
                moments.m2,
                radius,
                moments.error,
            ],
        );
        out.extend([0; 8]);
        centers.push(moments.center);
        ordered.push(group);
        start = add(start, g.len())?;
    }
    out.resize(layout.center, 0);
    for c in centers {
        endpoints(&mut out, &c);
    }
    out.resize(layout.views, 0);
    for view in views {
        if view
            .decay_seconds
            .is_some_and(|d| !d.is_finite() || d <= 0.0)
        {
            return Err(invalid());
        }
        finite(view.weight_scale_log)?;
        let base = out.len();
        out.resize(add(base, 64)?, 0);
        let mut weight = Interval::default();
        let mut m2 = 0.0;
        for group in &ordered {
            let weights = group
                .iter()
                .map(|m| {
                    view.decay_seconds
                        .map_or(1.0, |d| (-(latest - m.created_at.min(now)) / d).exp())
                })
                .collect::<Vec<_>>();
            let iv = moments(group, &weights, dim)?;
            if iv.weight.hi > 0.0 {
                weight = if weight.hi == 0.0 {
                    iv.weight
                } else {
                    weight.plus(iv.weight)?
                };
            }
            m2 = accum(m2, iv.m2)?;
            floats(&mut out, [iv.weight.lo, iv.weight.hi, iv.m2]);
            endpoints(&mut out, &iv.center);
        }
        if weight.hi > 0.0 && weight.lo <= 0.0 {
            return Err(invalid());
        }
        let (d, l, h) = if weight.lo > 0.0 && m2 > 0.0 {
            let d = up(m2 / weight.lo)?;
            (d, up(d.sqrt())?, up(d * 0.5)?)
        } else {
            (0.0, 0.0, 0.0)
        };
        for (chunk, x) in out[base..base + 56].chunks_exact_mut(8).zip([
            view.decay_seconds.unwrap_or(0.0),
            view.weight_scale_log,
            weight.lo,
            weight.hi,
            d,
            l,
            h,
        ]) {
            chunk.copy_from_slice(&x.to_le_bytes());
        }
    }
    out.resize(layout.members, 0);
    for m in ordered.iter().flatten() {
        out.extend(m.id.to_le_bytes());
        out.extend(m.seq.to_le_bytes());
        out.extend(m.created_at.to_le_bytes());
    }
    out.resize(layout.vectors, 0);
    for m in ordered.iter().flatten() {
        floats(&mut out, m.vector.iter().copied());
    }
    out.resize(layout.footer, 0);
    let hash = Sha256::digest(&out);
    out.extend(hash);
    out.extend(MAGIC);
    out.extend((total as u64).to_le_bytes());
    out.extend([0; 16]);
    Ok(out)
}

fn u32_at(b: &[u8], i: usize) -> u32 {
    u32::from_le_bytes(b[i..i + 4].try_into().unwrap())
}
fn u64_at(b: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(b[i..i + 8].try_into().unwrap())
}
fn number(b: &[u8], i: usize) -> StoreResult<f64> {
    finite(f64::from_bits(u64_at(b, i)))
}
fn nonnegative(b: &[u8], i: usize) -> StoreResult<f64> {
    let x = number(b, i)?;
    if x < 0.0 {
        return Err(invalid());
    }
    Ok(x)
}
fn weight(b: &[u8], i: usize) -> StoreResult<()> {
    if nonnegative(b, i)? > nonnegative(b, i + 8)? {
        return Err(invalid());
    }
    Ok(())
}
fn interval_center(b: &[u8], i: usize, dim: usize) -> StoreResult<Vec<f64>> {
    (0..dim)
        .map(|d| {
            let lo = number(b, i + d * 8)?;
            let hi = number(b, i + (dim + d) * 8)?;
            if lo > hi {
                return Err(invalid());
            }
            Ok(midpoint(lo, hi))
        })
        .collect()
}
// Exact integer multiples of 2^-1074. Comparing squared magnitudes avoids an
// inexact subtraction or square root at the validation boundary.
fn dyadic(x: f64) -> BigInt {
    let bits = x.to_bits();
    let exp = ((bits >> 52) & 2047) as usize;
    let frac = bits & ((1u64 << 52) - 1);
    let mag = if exp == 0 {
        BigInt::from(frac)
    } else {
        BigInt::from(frac | (1u64 << 52)) << (exp - 1)
    };
    if bits >> 63 == 0 { mag } else { -mag }
}
fn enclosed(
    center: &[f64],
    exact_center: &[BigInt],
    vector: &[f64],
    radius_squared: &BigInt,
) -> bool {
    let mut sum = BigInt::default();
    for ((&x, &y), c) in vector.iter().zip(center).zip(exact_center) {
        if x != y {
            let d = dyadic(x) - c;
            sum += &d * &d;
            if &sum > radius_squared {
                return false;
            }
        }
    }
    true
}
#[derive(Debug)]
struct Group {
    start: usize,
    end: usize,
    center: Vec<f64>,
    radius: f64,
}
#[derive(Debug, Clone)]
pub struct MetricIndex {
    bytes: Arc<Vec<u8>>,
    groups: Arc<Vec<Group>>,
    members: usize,
    vectors: usize,
    dimension: usize,
    revision: i64,
    state_version: u64,
    geometry_checks: usize,
}
impl MetricIndex {
    pub fn dimension(&self) -> usize {
        self.dimension
    }
    pub fn revision(&self) -> i64 {
        self.revision
    }
    pub fn state_version(&self) -> u64 {
        self.state_version
    }
    pub fn geometry_checks(&self) -> usize {
        self.geometry_checks
    }

    pub fn validate(bytes: Vec<u8>, expected: Option<Identity>) -> StoreResult<Self> {
        let b = &bytes;
        if b.len() < 192
            || !b.len().is_multiple_of(64)
            || &b[..8] != MAGIC
            || u32_at(b, 8) != 2
            || b[12..16] != [0, 1, 0, 0]
            || u32_at(b, 44) != 0
        {
            return Err(invalid());
        }
        let revision = u64_at(b, 16) as i64;
        let state_version = u64_at(b, 24);
        let dim = u32_at(b, 32) as usize;
        let k = u32_at(b, 36) as usize;
        let v = u32_at(b, 40) as usize;
        let n = count(u64_at(b, 48))?;
        number(b, 56)?;
        if let Some(id) = expected
            && (id.revision != revision
                || id.state_version != state_version
                || b[64..96] != Sha256::digest(id.feature_version)[..])
        {
            return Err(StoreError::record("sidecar identity mismatch"));
        }
        let sizes = Sizes::new(dim, k, v, n)?;
        let l = Layout {
            center: count(u64_at(b, 96))?,
            views: count(u64_at(b, 104))?,
            members: count(u64_at(b, 112))?,
            vectors: count(u64_at(b, 120))?,
            footer: b.len() - 64,
        };
        // Prove every complete extent before indexing any data-dependent offset.
        for (start, len, next) in [
            (128, sizes.clusters, l.center),
            (l.center, sizes.center, l.views),
            (l.views, sizes.views, l.members),
            (l.members, sizes.members, l.vectors),
            (l.vectors, sizes.vectors, l.footer),
        ] {
            if !start.is_multiple_of(64) || align(add(start, len)?)? > next {
                return Err(invalid());
            }
        }
        if (k == 0) != (n == 0)
            || (n > 0 && dim == 0)
            || &b[l.footer + 32..l.footer + 40] != MAGIC
            || u64_at(b, l.footer + 40) != b.len() as u64
            || b[l.footer + 48..].iter().any(|&x| x != 0)
            || b[l.footer..l.footer + 32] != Sha256::digest(&b[..l.footer])[..]
        {
            return Err(invalid());
        }
        let mut groups = Vec::new();
        let mut ids = HashSet::new();
        let mut end = 0;
        for j in 0..k {
            let i = 128 + 64 * j;
            let start = count(u64_at(b, i + 8))?;
            let cnt = u32_at(b, i + 4) as usize;
            if u32_at(b, i) as usize != j || cnt == 0 || start != end || u64_at(b, i + 56) != 0 {
                return Err(invalid());
            }
            end = add(start, cnt)?;
            if end > n {
                return Err(invalid());
            }
            weight(b, i + 16)?;
            nonnegative(b, i + 32)?;
            let radius = nonnegative(b, i + 40)?;
            nonnegative(b, i + 48)?;
            let center = interval_center(b, l.center + j * dim * 16, dim)?;
            let exact_center = center.iter().copied().map(dyadic).collect::<Vec<_>>();
            let r = dyadic(radius);
            let square = &r * &r;
            for ordinal in start..end {
                let meta = l.members + ordinal * 24;
                if !ids.insert(u64_at(b, meta) as i64) {
                    return Err(invalid());
                }
                number(b, meta + 16)?;
                let x = l.vectors + ordinal * dim * 8;
                let vector = decode_vector_le(&b[x..x + dim * 8], dim)?;
                if !enclosed(&center, &exact_center, &vector, &square) {
                    return Err(StoreError::record(
                        "stored radius does not enclose its members",
                    ));
                }
            }
            groups.push(Group {
                start,
                end,
                center,
                radius,
            });
        }
        if end != n {
            return Err(invalid());
        }
        for t in 0..v {
            let base = l.views + t * sizes.view_stride;
            nonnegative(b, base)?;
            number(b, base + 8)?;
            weight(b, base + 16)?;
            for d in [32, 40, 48] {
                nonnegative(b, base + d)?;
            }
            if u64_at(b, base + 56) != 0 {
                return Err(invalid());
            }
            for j in 0..k {
                let i = base + 64 + j * (24 + dim * 16);
                weight(b, i)?;
                nonnegative(b, i + 16)?;
                interval_center(b, i + 24, dim)?;
            }
        }
        Ok(Self {
            bytes: Arc::new(bytes),
            groups: Arc::new(groups),
            members: l.members,
            vectors: l.vectors,
            dimension: dim,
            revision,
            state_version,
            geometry_checks: n,
        })
    }

    pub fn search(&self, query: &[f64], k: usize) -> StoreResult<Search> {
        check_coordinates(query, (self.dimension != 0).then_some(self.dimension))?;
        let mut best = Best::new(k);
        let mut order = Vec::with_capacity(self.groups.len());
        for (i, g) in self.groups.iter().enumerate() {
            let d = euclidean_distance(query, &g.center)?;
            let margin =
                32.0 * f64::EPSILON * (self.dimension as f64 + 2.0) * d.max(g.radius).max(1.0);
            order.push(((d - g.radius - margin).max(0.0), i));
        }
        order.sort_unstable_by(|a, b| a.0.total_cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        let mut searched = 0;
        let mut examined = 0;
        let mut evaluated = 0;
        for (lower, i) in order {
            if k == 0 || best.cutoff().is_some_and(|d| lower > d) {
                break;
            }
            let group = &self.groups[i];
            searched += 1;
            examined += group.end - group.start;
            const TILE: usize = 64;
            let stride = self.dimension * 8;
            let mut selected = [0u64; TILE];
            let mut first = group.start;
            while first < group.end {
                let size = if best.cutoff().is_none() {
                    (k - best.heap.len()).min(TILE)
                } else {
                    TILE
                }
                .min(group.end - first);
                let off = self.vectors + first * stride;
                let tile = &self.bytes[off..off + size * stride];
                let retained = best.cutoff().and_then(|tau| {
                    crate::math::metric::filter_rows_le(
                        tile,
                        query,
                        self.dimension,
                        tau,
                        &mut selected,
                    )
                });
                let count = retained.unwrap_or_else(|| {
                    for (i, row) in selected[..size].iter_mut().enumerate() {
                        *row = i as u64;
                    }
                    size
                });
                for &row in &selected[..count] {
                    let row = row as usize;
                    let vector =
                        decode_vector_le(&tile[row * stride..(row + 1) * stride], self.dimension)?;
                    let id = u64_at(&self.bytes, self.members + (first + row) * 24) as i64;
                    best.insert(Hit {
                        id,
                        distance: euclidean_distance(query, &vector)?,
                    });
                    evaluated += 1;
                }
                first += size;
            }
        }
        Ok(Search {
            hits: best.finish(),
            examined_records: examined,
            searched_groups: searched,
            total_groups: self.groups.len(),
            distance_evaluations: evaluated,
            indexed: true,
        })
    }
}
#[derive(Clone, Copy, Debug)]
pub struct Hit {
    pub id: i64,
    pub distance: f64,
}
impl PartialEq for Hit {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for Hit {}
impl Ord for Hit {
    fn cmp(&self, b: &Self) -> std::cmp::Ordering {
        self.distance
            .total_cmp(&b.distance)
            .then_with(|| self.id.cmp(&b.id))
    }
}
impl PartialOrd for Hit {
    fn partial_cmp(&self, b: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(b))
    }
}
struct Best {
    heap: std::collections::BinaryHeap<Hit>,
    k: usize,
}
impl Best {
    fn new(k: usize) -> Self {
        Self {
            k,
            heap: Default::default(),
        }
    }
    fn cutoff(&self) -> Option<f64> {
        (self.heap.len() == self.k)
            .then(|| self.heap.peek().map(|h| h.distance))
            .flatten()
    }
    fn insert(&mut self, hit: Hit) {
        if self.heap.len() < self.k {
            self.heap.push(hit);
        } else if let Some(mut last) = self.heap.peek_mut()
            && hit < *last
        {
            *last = hit;
        }
    }
    fn finish(self) -> Vec<Hit> {
        self.heap.into_sorted_vec()
    }
}
#[derive(Debug, Clone)]
pub struct Search {
    pub hits: Vec<Hit>,
    pub examined_records: usize,
    pub searched_groups: usize,
    pub total_groups: usize,
    pub distance_evaluations: usize,
    pub indexed: bool,
}

#[derive(PartialEq, Eq)]
struct FileKey {
    path: PathBuf,
    len: u64,
    sha: String,
    encoder: String,
    revision: i64,
    version: i64,
    modified: std::time::SystemTime,
    identity: (u64, u64, i64, i64),
}
fn file_key(db: &Path, name: &str, file: &std::fs::File, s: &Snapshot) -> StoreResult<FileKey> {
    let m = file.metadata()?;
    #[cfg(unix)]
    let identity = {
        use std::os::unix::fs::MetadataExt;
        (m.dev(), m.ino(), m.ctime(), m.ctime_nsec())
    };
    #[cfg(windows)]
    let identity = {
        use std::os::windows::io::AsRawHandle;
        use windows_sys::Win32::Storage::FileSystem::{
            BY_HANDLE_FILE_INFORMATION, GetFileInformationByHandle,
        };
        let mut info = BY_HANDLE_FILE_INFORMATION::default();
        // SAFETY: file owns a live handle and info is a writable output structure.
        if unsafe { GetFileInformationByHandle(file.as_raw_handle(), &mut info) } == 0 {
            return Err(std::io::Error::last_os_error().into());
        }
        (
            u64::from(info.dwVolumeSerialNumber),
            (u64::from(info.nFileIndexHigh) << 32) | u64::from(info.nFileIndexLow),
            0,
            0,
        )
    };
    let mut path = db.canonicalize()?.into_os_string();
    path.push(".sidecars");
    Ok(FileKey {
        path: PathBuf::from(path).join(name),
        len: m.len(),
        sha: s.file_sha256.clone(),
        encoder: s.feature_version.clone(),
        revision: s.revision,
        version: s.state_version,
        modified: m.modified()?,
        identity,
    })
}
#[derive(Default)]
struct ValidatedFiles {
    entries: VecDeque<(FileKey, MetricIndex, usize)>,
    bytes: usize,
}
fn validated(bytes: Vec<u8>, s: &Snapshot) -> StoreResult<MetricIndex> {
    if bytes.len() as u64 != s.file_bytes as u64 || sha256_hex(&bytes) != s.file_sha256 {
        return Err(invalid());
    }
    MetricIndex::validate(
        bytes,
        Some(Identity {
            revision: s.revision,
            state_version: s.state_version.try_into().map_err(|_| invalid())?,
            feature_version: &s.feature_version,
        }),
    )
}

fn load_cached(path: Option<&Path>, s: Snapshot) -> StoreResult<MetricIndex> {
    if s.format_version != 2 || s.file_bytes < 192 {
        return Err(invalid());
    }
    if let (Some(db), Some(name)) = (path, s.sidecar_relpath.as_deref()) {
        static CACHE: OnceLock<Mutex<ValidatedFiles>> = OnceLock::new();
        let mut file = SidecarDir::open(db, false)?.file(name, false, false)?;
        let key = file_key(db, name, &file, &s)?;
        if key.len != s.file_bytes as u64 {
            return Err(invalid());
        }
        let mut cache = CACHE
            .get_or_init(Default::default)
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if let Some((_, index, _)) = cache.entries.iter().find(|(k, _, _)| k == &key) {
            return Ok(index.clone());
        }
        let len = usize::try_from(key.len).map_err(|_| invalid())?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(len).map_err(|_| invalid())?;
        let mut chunk = [0u8; 64 * 1024];
        while bytes.len() < len {
            let n = (len - bytes.len()).min(chunk.len());
            file.read_exact(&mut chunk[..n])?;
            bytes.extend_from_slice(&chunk[..n]);
        }
        if file_key(db, name, &file, &s)? != key {
            return Err(invalid());
        }
        let index = validated(bytes, &s)?;
        let cost = len + index.groups.len() * (size_of::<Group>() + index.dimension * 8);
        const MAX: usize = 64 * 1024 * 1024;
        if cost <= MAX {
            while cache.bytes > MAX - cost {
                let (_, _, n) = cache.entries.pop_front().unwrap();
                cache.bytes -= n;
            }
            cache.entries.push_back((key, index.clone(), cost));
            cache.bytes += cost;
        }
        Ok(index)
    } else if path.is_none() && s.sidecar_relpath.is_none() {
        let mut s = s;
        let bytes = s.data.take().ok_or_else(invalid)?;
        validated(bytes, &s)
    } else {
        Err(invalid())
    }
}
fn load_generation(path: Option<&Path>, s: Snapshot) -> StoreResult<(String, MetricIndex)> {
    let sha = s.file_sha256.clone();
    Ok((sha, load_cached(path, s)?))
}
pub fn load(path: Option<&Path>, s: &Snapshot) -> StoreResult<MetricIndex> {
    load_cached(path, s.clone())
}

/// Publish the new generation only while SQLite still names its source state.
pub fn publish(
    c: &mut Connection,
    path: Option<&Path>,
    mut s: Snapshot,
    bytes: Vec<u8>,
) -> StoreResult<()> {
    let id = Identity {
        revision: s.revision,
        state_version: s.state_version.try_into().map_err(|_| invalid())?,
        feature_version: &s.feature_version,
    };
    let index = MetricIndex::validate(bytes, Some(id))?;
    let active_count = i64::try_from(index.geometry_checks).map_err(|_| invalid())?;
    let bytes = Arc::unwrap_or_clone(index.bytes);
    s.file_sha256 = sha256_hex(&bytes);
    s.format_version = 2;
    s.file_bytes = bytes.len().try_into().map_err(|_| invalid())?;
    let dir = path.map(|db| SidecarDir::open(db, true)).transpose()?;
    let name = format!(
        "{}.v{}.{}.tmidx",
        &sha256_hex(s.namespace.as_bytes())[..16],
        s.state_version,
        s.file_sha256
    );
    let stage = dir.as_ref().map(|d| d.stage(&name, &bytes)).transpose()?;
    if stage.is_some() {
        s.sidecar_relpath = Some(name);
        s.data = Some(Vec::new());
    } else {
        s.sidecar_relpath = None;
        s.data = Some(bytes);
    }
    let tx = c.transaction_with_behavior(TransactionBehavior::Immediate)?;
    super::schema::verify_namespace_encoder(&tx, &s.namespace, &s.feature_version)?;
    events::put_snapshot(&tx, &s)?;
    // Reconcile drifted legacy namespace_state.active_count while still pinned to
    // the exact revision, state_version, and state_digest validated above.
    tx.execute(
        "UPDATE namespace_state SET active_count=?1
         WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?2)
           AND revision=?3 AND state_version=?4 AND state_digest=?5 AND active_count!=?1",
        rusqlite::params![
            active_count,
            &s.namespace,
            s.revision,
            s.state_version,
            &s.state_digest
        ],
    )?;
    if let Some(stage) = stage {
        stage.publish()?;
    }
    tx.commit()?;
    crate::service::store::collect_sidecars(c, path, &s.namespace)
        .map_err(StoreError::with_unknown_outcome)
}

/// Keep the SQLite read transaction pinned through candidate selection and
/// subsequent winner hydration by the caller.
pub fn search_store(
    tx: &Transaction,
    path: Option<&Path>,
    ns: &str,
    encoder: &str,
    query: &[f64],
    k: usize,
    include_superseded: bool,
) -> StoreResult<Search> {
    QueryCache::default()
        .search(tx, path, ns, encoder, query, k, include_superseded)
        .map(|(result, _)| result)
}

#[derive(Clone, PartialEq)]
struct SourceGeneration {
    namespace_id: Option<i64>,
    namespace: String,
    state_version: i64,
    digest: String,
    encoder: String,
    history: bool,
    data_version: i64,
}
#[derive(PartialEq)]
struct QueryKey {
    source: SourceGeneration,
    bits: Vec<u64>,
    limit: usize,
    indexed: Option<String>,
}
struct SourceVectors {
    generation: SourceGeneration,
    rows: Vec<(i64, Vec<f64>)>,
}
#[derive(Default)]
pub(crate) struct QueryCache {
    results: Mutex<VecDeque<(QueryKey, Search)>>,
    vectors: Mutex<Option<SourceVectors>>,
}
impl QueryCache {
    pub(crate) fn clear(&self) {
        self.results
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clear();
        self.vectors
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take();
    }
    fn exhaustive(
        &self,
        tx: &Transaction,
        source: &SourceGeneration,
        query: &[f64],
        k: usize,
    ) -> StoreResult<Search> {
        let mut best = Best::new(k);
        let mut evaluated = 0;
        if k != 0 {
            let mut cache = self.vectors.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(cached) = cache.as_ref()
                && cached.generation == *source
            {
                for (id, vector) in &cached.rows {
                    best.insert(Hit {
                        id: *id,
                        distance: euclidean_distance(query, vector)?,
                    });
                }
                evaluated = cached.rows.len();
            } else {
                let version =
                    crate::features::vector::version_for_fingerprint(DIMENSION, &source.encoder)?;
                let mut stmt=tx.prepare("SELECT e.id,o.vector,e.text
                    FROM events e LEFT JOIN event_vector_overrides o ON o.event_id=e.id
                    LEFT JOIN facts f ON f.namespace_id=e.namespace_id AND f.fact_key=e.fact_key
                    WHERE e.namespace_id=?1 AND e.kind!='redacted' AND (?2 OR e.kind!='fact' OR e.id=f.event_id)")?;
                let mut rows =
                    stmt.query(rusqlite::params![source.namespace_id, source.history])?;
                let mut vectors = Some(Vec::new());
                const MAX_ROWS: usize =
                    16 * 1024 * 1024 / (DIMENSION * 8 + 2 * size_of::<(i64, Vec<f64>)>());
                while let Some(row) = rows.next()? {
                    let id = row.get(0)?;
                    let vector = events::source_vector(row, 1, 2, version)?;
                    best.insert(Hit {
                        id,
                        distance: euclidean_distance(query, &vector)?,
                    });
                    evaluated += 1;
                    if evaluated > MAX_ROWS {
                        vectors = None;
                    }
                    if let Some(v) = &mut vectors {
                        v.push((id, vector));
                    }
                }
                *cache = vectors.map(|rows| SourceVectors {
                    generation: source.clone(),
                    rows,
                });
            }
        }
        Ok(Search {
            hits: best.finish(),
            examined_records: evaluated,
            searched_groups: 0,
            total_groups: 0,
            distance_evaluations: evaluated,
            indexed: false,
        })
    }
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn search(
        &self,
        tx: &Transaction,
        path: Option<&Path>,
        ns: &str,
        encoder: &str,
        query: &[f64],
        k: usize,
        include_superseded: bool,
    ) -> StoreResult<(Search, bool)> {
        check_coordinates(query, Some(DIMENSION))?;
        let state = events::namespace_state(tx, ns)?;
        let index = if !include_superseded
            && let Some(s) = events::snapshot(tx, ns)?
            && s.revision == state.revision
            && s.state_version == state.state_version
            && s.state_digest == state.state_digest
            && s.feature_version == encoder
            && let Ok((sha, index)) = load_generation(path, s)
            && (index.dimension == DIMENSION
                || (index.dimension == 0 && index.geometry_checks == 0))
            && usize::try_from(state.active_count) == Ok(index.geometry_checks)
        {
            Some((sha, index))
        } else {
            None
        };
        let source = SourceGeneration {
            data_version: tx.pragma_query_value(None, "data_version", |r| r.get(0))?,
            namespace_id: tx.query_row(
                "SELECT (SELECT id FROM namespaces WHERE name=?)",
                [ns],
                |r| r.get(0),
            )?,
            namespace: ns.into(),
            state_version: state.state_version,
            digest: state.state_digest,
            encoder: encoder.into(),
            history: include_superseded,
        };
        let key = QueryKey {
            source,
            bits: query.iter().map(|x| x.to_bits()).collect(),
            limit: k,
            indexed: index.as_ref().map(|(sha, _)| sha.clone()),
        };
        if let Some((_, result)) = self
            .results
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .iter()
            .find(|(prior, _)| prior == &key)
        {
            return Ok((result.clone(), true));
        }
        let result = if let Some((_, index)) = index {
            index.search(query, k)?
        } else {
            self.exhaustive(tx, &key.source, query, k)?
        };
        if k <= 128 {
            let mut cache = self.results.lock().unwrap_or_else(|e| e.into_inner());
            if cache.len() == 64 {
                cache.pop_front();
            }
            cache.push_back((key, result.clone()));
        }
        Ok((result, false))
    }
}
