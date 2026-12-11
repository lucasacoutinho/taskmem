use vstd::prelude::*;

verus! {

/// An inclusive `[lo, hi]` interval over 0-based namespace sequence numbers.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DyadicBlock {
    pub lo: u64,
    pub hi: u64,
}

impl DyadicBlock {
    pub open spec fn width_spec(self) -> int {
        (self.hi as int) - (self.lo as int) + 1
    }

    pub open spec fn mid_spec(self) -> int {
        (self.lo as int) + ((self.hi as int) - (self.lo as int)) / 2
    }

    pub open spec fn strict_ancestor_of(self, inner: DyadicBlock) -> bool {
        self.lo <= inner.lo && self.hi >= inner.hi
            && (self.lo != inner.lo || self.hi != inner.hi)
    }
}

pub open spec fn is_pow2(n: int) -> bool
    decreases (if n > 0 { n } else { 0 })
{
    if n <= 0 {
        false
    } else if n == 1 {
        true
    } else if n % 2 != 0 {
        false
    } else {
        is_pow2(n / 2)
    }
}

pub open spec fn valid_dyadic(block: DyadicBlock) -> bool {
    let w = block.width_spec();
    block.lo < block.hi && w >= 2 && is_pow2(w) && (block.lo as int) % w == 0
}

pub proof fn pow2_double(n: int)
    requires is_pow2(n), n >= 1
    ensures is_pow2(2 * n), 2 * n >= 2
{
    assert((2 * n) % 2 == 0);
    assert((2 * n) / 2 == n);
}

pub proof fn pow2_half(n: int)
    requires is_pow2(n), n >= 2
    ensures n % 2 == 0, is_pow2(n / 2), n / 2 >= 1
{}

/// Splits a valid dyadic block `[lo, hi]` into its two aligned half-width children
/// `[lo, mid]` and `[mid + 1, hi]`.
pub fn dyadic_children(block: DyadicBlock) -> (children: (DyadicBlock, DyadicBlock))
    requires
        valid_dyadic(block),
    ensures
        children.0.lo == block.lo,
        children.0.hi == block.mid_spec(),
        children.1.lo == block.mid_spec() + 1,
        children.1.hi == block.hi,
        children.0.width_spec() == block.width_spec() / 2,
        children.1.width_spec() == block.width_spec() / 2,
        children.0.width_spec() + children.1.width_spec() == block.width_spec(),
        block.strict_ancestor_of(children.0),
        block.strict_ancestor_of(children.1),
{
    proof { pow2_half(block.width_spec()); }
    let half_minus_one = (block.hi - block.lo) / 2;
    let mid = block.lo + half_minus_one;
    let left = DyadicBlock { lo: block.lo, hi: mid };
    let right = DyadicBlock { lo: mid + 1, hi: block.hi };
    (left, right)
}

pub fn has_block(blocks: &[DyadicBlock], target: DyadicBlock) -> (found: bool)
    ensures found == blocks@.contains(target)
{
    let mut i: usize = 0;
    while i < blocks.len()
        invariant
            i <= blocks@.len(),
            !blocks@.take(i as int).contains(target),
        decreases blocks.len() - i,
    {
        if blocks[i].lo == target.lo && blocks[i].hi == target.hi {
            assert(blocks@[i as int] == target);
            return true;
        }
        i += 1;
    }
    assert(blocks@.take(i as int) =~= blocks@);
    false
}

/// Returns indices of all blocks in `blocks` that are strict ancestors of `target`.
pub fn strict_ancestor_indices(blocks: &[DyadicBlock], target: DyadicBlock) -> (indices: Vec<usize>)
    ensures
        forall |k: int| 0 <= k < indices@.len() ==>
            (#[trigger] indices@[k] as int) < blocks@.len()
            && blocks@[indices@[k] as int].strict_ancestor_of(target),
        forall |i: int| 0 <= i < blocks@.len() ==>
            ((#[trigger] blocks@[i]).strict_ancestor_of(target) <==> indices@.contains(i as usize)),
{
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < blocks.len()
        invariant
            i <= blocks@.len(),
            forall |k: int| 0 <= k < out@.len() ==>
                (#[trigger] out@[k] as int) < i
                && blocks@[out@[k] as int].strict_ancestor_of(target),
            forall |j: int| 0 <= j < i ==>
                ((#[trigger] blocks@[j]).strict_ancestor_of(target) <==> out@.contains(j as usize)),
        decreases blocks.len() - i,
    {
        let b = blocks[i];
        let is_anc = b.lo <= target.lo && b.hi >= target.hi && (b.lo != target.lo || b.hi != target.hi);
        let ghost prev = out@;
        if is_anc {
            out.push(i);
        }
        assert forall |j: int| 0 <= j < i + 1 implies
            ((#[trigger] blocks@[j]).strict_ancestor_of(target) <==> out@.contains(j as usize)) by {
            if j == i {
                if is_anc {
                    assert(out@[prev.len() as int] == i);
                } else {
                    if out@.contains(i) {
                        let k = choose |k: int| 0 <= k < out@.len() && out@[k] == i;
                        assert(out@[k] < i);
                    }
                }
            } else {
                if is_anc {
                    if out@.contains(j as usize) {
                        let k = choose |k: int| 0 <= k < out@.len() && out@[k] == j as usize;
                        if k < prev.len() {
                            assert(prev[k] == j as usize);
                        }
                    }
                    if prev.contains(j as usize) {
                        let k = choose |k: int| 0 <= k < prev.len() && prev[k] == j as usize;
                        assert(out@[k] == j as usize);
                    }
                }
            }
        };
        i += 1;
    }
    out
}

pub open spec fn ready_for_merge(block: DyadicBlock, event_count: u64, existing: Seq<DyadicBlock>) -> bool {
    let w = block.width_spec();
    let mid = block.mid_spec() as u64;
    &&& valid_dyadic(block)
    &&& block.hi < event_count
    &&& !existing.contains(block)
    &&& (w == 2 || (
        existing.contains(DyadicBlock { lo: block.lo, hi: mid })
        && existing.contains(DyadicBlock { lo: (mid + 1) as u64, hi: block.hi })
    ))
}

/// Schedules up to `limit` bottom-up dyadic summary tasks matching `Store::nap` (`src/service/summary.rs`).
pub fn plan_nap_tasks(
    event_count: u64,
    existing: &[DyadicBlock],
    limit: usize,
) -> (tasks: Vec<DyadicBlock>)
    requires
        event_count <= 0x4000_0000_0000_0000u64,
    ensures
        tasks@.len() <= limit,
        forall |i: int| 0 <= i < tasks@.len() ==>
            ready_for_merge(#[trigger] tasks@[i], event_count, existing@),
        forall |i: int, j: int| 0 <= i < j < tasks@.len() ==>
            (#[trigger] tasks@[i]).width_spec() <= (#[trigger] tasks@[j]).width_spec(),
{
    let mut tasks: Vec<DyadicBlock> = Vec::new();
    let mut width: u64 = 2;
    proof {
        assert(is_pow2(1));
        pow2_double(1);
    }

    while width <= event_count && tasks.len() < limit
        invariant
            width >= 2,
            is_pow2(width as int),
            event_count <= 0x4000_0000_0000_0000u64,
            tasks@.len() <= limit,
            forall |i: int| 0 <= i < tasks@.len() ==>
                ready_for_merge(#[trigger] tasks@[i], event_count, existing@),
            forall |i: int| 0 <= i < tasks@.len() ==>
                (#[trigger] tasks@[i]).width_spec() < (width as int),
            forall |i: int, j: int| 0 <= i < j < tasks@.len() ==>
                (#[trigger] tasks@[i]).width_spec() <= (#[trigger] tasks@[j]).width_spec(),
        decreases
            if width <= event_count { (event_count as int) - (width as int) + 1 } else { 0 },
    {
        let mut start: u64 = 0;
        let half = width / 2;
        proof { pow2_half(width as int); }

        while start <= event_count - width && tasks.len() < limit
            invariant
                width >= 2,
                width <= event_count,
                is_pow2(width as int),
                half == width / 2,
                half >= 1,
                2 * (half as int) == (width as int),
                event_count <= 0x4000_0000_0000_0000u64,
                (start as int) % (width as int) == 0,
                tasks@.len() <= limit,
                forall |i: int| 0 <= i < tasks@.len() ==>
                    ready_for_merge(#[trigger] tasks@[i], event_count, existing@),
                forall |i: int| 0 <= i < tasks@.len() ==>
                    (#[trigger] tasks@[i]).width_spec() <= (width as int),
                forall |i: int, j: int| 0 <= i < j < tasks@.len() ==>
                    (#[trigger] tasks@[i]).width_spec() <= (#[trigger] tasks@[j]).width_spec(),
            decreases
                if start <= event_count { (event_count as int) - (start as int) + 1 } else { 0 },
        {
            let lo = start;
            let hi = start + (width - 1);
            let mid = start + (half - 1);
            let block = DyadicBlock { lo, hi };
            let left = DyadicBlock { lo, hi: mid };
            let right = DyadicBlock { lo: mid + 1, hi };
            assert(block.width_spec() == width as int);
            assert(block.mid_spec() == mid as int);

            if !has_block(existing, block)
                && (width == 2 || (has_block(existing, left) && has_block(existing, right)))
            {
                assert(ready_for_merge(block, event_count, existing@));
                tasks.push(block);
            }

            assert(((start as int) + (width as int)) % (width as int) == 0) by (nonlinear_arith)
                requires (start as int) % (width as int) == 0, width > 0;
            start += width;
        }

        proof { pow2_double(width as int); }
        width *= 2;
    }

    tasks
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn schedules_bottom_up_dyadic_blocks() {
        let level1 = plan_nap_tasks(6, &[], 32);
        assert_eq!(
            level1,
            vec![
                DyadicBlock { lo: 0, hi: 1 },
                DyadicBlock { lo: 2, hi: 3 },
                DyadicBlock { lo: 4, hi: 5 },
            ]
        );
        let level2 = plan_nap_tasks(6, &level1, 32);
        assert_eq!(level2, vec![DyadicBlock { lo: 0, hi: 3 }]);
        let done = plan_nap_tasks(6, &[level1[0], level1[1], level1[2], level2[0]], 32);
        assert!(done.is_empty());
    }

    #[test]
    fn finds_exact_strict_ancestors() {
        let blocks = [
            DyadicBlock { lo: 0, hi: 1 },
            DyadicBlock { lo: 2, hi: 3 },
            DyadicBlock { lo: 0, hi: 3 },
            DyadicBlock { lo: 0, hi: 7 },
        ];
        assert_eq!(
            strict_ancestor_indices(&blocks, DyadicBlock { lo: 0, hi: 1 }),
            vec![2, 3]
        );
        assert_eq!(
            strict_ancestor_indices(&blocks, DyadicBlock { lo: 0, hi: 7 }),
            Vec::<usize>::new()
        );
    }
}
