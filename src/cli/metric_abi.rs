//! Standalone cdylib entry point for the offline metric builder.
mod filter;
use std::{mem, slice};

fn region<T>(ptr: *const T, count: usize) -> Option<std::ops::Range<usize>> {
    let bytes = count.checked_mul(mem::size_of::<T>())?;
    if ptr.is_null() || !ptr.is_aligned() || bytes > isize::MAX as usize {
        return None;
    }
    let start = ptr.addr();
    Some(start..start.checked_add(bytes)?)
}

/// # Safety
/// Callers supply live readable input buffers and writable output buffers of
/// the declared sizes, and retain exclusive access to the outputs during the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn taskmem_metric_filter_v1(
    data: *const u8,
    bytes: u64,
    query: *const f64,
    dimension: u32,
    cutoff: f64,
    output: *mut u64,
    capacity: u64,
    written: *mut u64,
) -> i32 {
    let Ok(bytes) = usize::try_from(bytes) else {
        return 0;
    };
    let dim = dimension as usize;
    if !(1..=4096).contains(&dim) {
        return 0;
    }
    let rows = bytes / (dim * 8);
    if rows as u64 > capacity {
        return 0;
    }
    let (Some(d), Some(q), Some(o), Some(w)) = (
        region(data, bytes),
        region(query, dim),
        region(output, rows),
        region(written, 1),
    ) else {
        return 0;
    };
    let overlap =
        |a: &std::ops::Range<usize>, b: &std::ops::Range<usize>| a.start < b.end && b.start < a.end;
    if [&d, &q].iter().any(|r| overlap(r, &o) || overlap(r, &w)) || overlap(&o, &w) {
        return 0;
    }
    // Output slots may be uninitialized. Write only the ordinals actually retained.
    // SAFETY: region checked lengths, alignment and disjoint outputs. The caller
    // owns the buffers and filter_rows_into emits at most one ordinal per row.
    let result = unsafe {
        filter::filter_rows_into(
            slice::from_raw_parts(data, bytes),
            slice::from_raw_parts(query, dim),
            dim,
            cutoff,
            capacity,
            |i, row| output.add(i).write(row),
        )
    };
    if let Some(n) = result {
        // SAFETY: written points to its own validated, writable u64.
        unsafe { written.write(n as u64) };
        1
    } else {
        0
    }
}
