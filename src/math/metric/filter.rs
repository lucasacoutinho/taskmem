/// Filter row-major little-endian binary64 coordinates. A rejected scan leaves
/// output untouched. Retained rows (including nonfinite rows) require reranking.
pub fn filter_rows_le(
    data: &[u8],
    query: &[f64],
    dim: usize,
    cutoff: f64,
    out: &mut [u64],
) -> Option<usize> {
    filter_rows_into(data, query, dim, cutoff, out.len() as u64, |index, row| {
        out[index] = row
    })
}

fn supported_float_environment() -> bool {
    if cfg!(target_endian = "big") {
        return false;
    }
    #[cfg(any(
        target_arch = "x86_64",
        all(target_arch = "x86", target_feature = "sse2")
    ))]
    {
        let mut mxcsr = 0_u32;
        let mut x87 = 0_u16;
        // SAFETY: Nonprivileged instructions reading only the calling thread's FP control words.
        unsafe {
            core::arch::asm!(
                "stmxcsr [{mx}]",
                "fnstcw [{cw}]",
                mx = in(reg) &mut mxcsr,
                cw = in(reg) &mut x87,
                options(nostack, preserves_flags)
            );
        }
        mxcsr & 0xe040 == 0 && x87 & 0x0c00 == 0
    }
    #[cfg(target_arch = "aarch64")]
    {
        let control: u64;
        // SAFETY: FPCR is readable from userspace.
        unsafe {
            core::arch::asm!("mrs {}, fpcr", out(reg) control, options(nomem, nostack, preserves_flags));
        }
        control & ((3 << 22) | (1 << 24) | 3) == 0
    }
    #[cfg(not(any(
        target_arch = "x86_64",
        all(target_arch = "x86", target_feature = "sse2"),
        target_arch = "aarch64"
    )))]
    {
        false
    }
}

pub(crate) fn filter_rows_into(
    data: &[u8],
    query: &[f64],
    dim: usize,
    cutoff: f64,
    capacity: u64,
    mut emit: impl FnMut(usize, u64),
) -> Option<usize> {
    if !supported_float_environment()
        || !(1..=4096).contains(&dim)
        || !cutoff.is_finite()
        || cutoff < 0.0
        || query.len() != dim
        || query.iter().any(|x| !x.is_finite())
    {
        return None;
    }
    let stride = dim * 8;
    if !data.len().is_multiple_of(stride) || (data.len() / stride) as u64 > capacity {
        return None;
    }
    let square = cutoff * cutoff;
    if !square.is_finite() || (cutoff != 0.0 && square < f64::MIN_POSITIVE) {
        return None;
    }
    let slack = dim as f64 + 4.0;
    let margin = 1.0 + 16.0 * slack * f64::EPSILON;
    let threshold = (square * margin + slack * f64::MIN_POSITIVE).next_up();
    if !threshold.is_finite() {
        return None;
    }
    let mut used = 0;
    for (row, bytes) in data.chunks_exact(stride).enumerate() {
        let mut sum = 0.0;
        for (coordinate, q) in bytes.as_chunks::<8>().0.iter().zip(query) {
            let diff = f64::from_le_bytes(*coordinate) - q;
            sum += diff * diff;
        }
        if !sum.is_finite() || sum <= threshold {
            emit(used, row as u64);
            used += 1;
        }
    }
    Some(used)
}
