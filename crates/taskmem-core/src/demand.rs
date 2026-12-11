use vstd::prelude::*;

verus! {

/// Minimum weighted feedback observations before demand selection may leave `hybrid` (index 0).
pub const MIN_SELECTION_OBSERVATIONS: usize = 5;

/// Selects the retrieval mode index (`0 = hybrid`, `1 = lexical`, `2 = metric`) with minimum
/// weighted miss risk, preserving cold-start `hybrid` when `weighted_observations < 5`
/// and deterministic lowest-index tie-breaking (`CausalMemory/Demand.lean: choose_minimizes`).
pub fn select_retrieval_mode(
    weighted_misses: &[u128; 3],
    weighted_observations: usize,
) -> (best: usize)
    ensures
        best < 3,
        weighted_observations < MIN_SELECTION_OBSERVATIONS ==> best == 0,
        weighted_observations >= MIN_SELECTION_OBSERVATIONS ==> (
            forall |k: int| 0 <= k < 3 ==> weighted_misses@[best as int] <= weighted_misses@[k]
        ),
        weighted_observations >= MIN_SELECTION_OBSERVATIONS ==> (
            forall |k: int| 0 <= k < (best as int) ==> weighted_misses@[k] > weighted_misses@[best as int]
        ),
{
    if weighted_observations < MIN_SELECTION_OBSERVATIONS {
        return 0;
    }
    let mut best: usize = 0;
    if weighted_misses[1] < weighted_misses[best] {
        best = 1;
    }
    if weighted_misses[2] < weighted_misses[best] {
        best = 2;
    }
    best
}

/// Exact integer representation of a positive claim probe `(cost, pass_prob = pass_num / den)`
/// with `0 <= pass_num < den` (so fail probability `fail_num = den - pass_num > 0`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProbeSpec {
    pub cost: u64,
    pub pass_num: u64,
    pub den: u64,
}

impl ProbeSpec {
    pub open spec fn valid(self) -> bool {
        self.cost > 0 && self.den > 0 && self.pass_num < self.den
    }

    pub open spec fn fail_num(self) -> int {
        (self.den as int) - (self.pass_num as int)
    }

    /// Exact integer cross-multiplication for Smith's rule:
    /// `cost_a / (1 - p_a) <= cost_b / (1 - p_b)` iff
    /// `cost_a * den_a * (den_b - pass_b) <= cost_b * den_b * (den_a - pass_a)`.
    pub open spec fn smith_le(self, other: ProbeSpec) -> bool {
        (self.cost as int) * (self.den as int) * other.fail_num()
            <= (other.cost as int) * (other.den as int) * self.fail_num()
    }
}

/// Adjacent-swap optimality theorem (`manuscript/TaskMemManuscript/ProbeOrdering.lean`):
/// Placing `a` before `b` has expected work `c_a + p_a * c_b` <= `c_b + p_b * c_a`
/// if and only if `a.smith_le(b)`.
pub proof fn smith_adjacent_swap_optimal(a: ProbeSpec, b: ProbeSpec)
    requires a.valid(), b.valid()
    ensures
        a.smith_le(b) <==>
            ((a.cost as int) * (a.den as int) * (b.den as int)
                + (a.pass_num as int) * (b.cost as int) * (b.den as int))
            <= ((b.cost as int) * (b.den as int) * (a.den as int)
                + (b.pass_num as int) * (a.cost as int) * (a.den as int))
{
    let ca = a.cost as int;
    let pa = a.pass_num as int;
    let da = a.den as int;
    let cb = b.cost as int;
    let pb = b.pass_num as int;
    let db = b.den as int;
    assert(
        ca * da * (db - pb) - cb * db * (da - pa)
        == (ca * da * db + pa * cb * db) - (cb * db * da + pb * ca * da)
    ) by (nonlinear_arith);
}

/// Transitivity of Smith's rule on valid probes.
pub proof fn smith_transitive(a: ProbeSpec, b: ProbeSpec, c: ProbeSpec)
    requires a.valid(), b.valid(), c.valid(), a.smith_le(b), b.smith_le(c)
    ensures a.smith_le(c)
{
    let ca = a.cost as int;
    let da = a.den as int;
    let fa = a.fail_num();
    let cb = b.cost as int;
    let db = b.den as int;
    let fb = b.fail_num();
    let cc = c.cost as int;
    let dc = c.den as int;
    let fc = c.fail_num();
    assert(ca * da * fc <= cc * dc * fa) by (nonlinear_arith)
        requires
            ca > 0, da > 0, fa > 0,
            cb > 0, db > 0, fb > 0,
            cc > 0, dc > 0, fc > 0,
            ca * da * fb <= cb * db * fa,
            cb * db * fc <= cc * dc * fb;
}

/// Decides `a.smith_le(b)` using exact overflow-free `u128` arithmetic when `cost, den <= 1_000_000_000_000`.
pub fn smith_le_exec(a: ProbeSpec, b: ProbeSpec) -> (le: bool)
    requires
        a.valid(),
        b.valid(),
        a.cost <= 1_000_000_000_000u64,
        a.den <= 1_000_000_000_000u64,
        b.cost <= 1_000_000_000_000u64,
        b.den <= 1_000_000_000_000u64,
    ensures
        le == a.smith_le(b),
{
    let fa = (a.den - a.pass_num) as u128;
    let fb = (b.den - b.pass_num) as u128;
    let ac = a.cost as u128;
    let ad = a.den as u128;
    let bc = b.cost as u128;
    let bd = b.den as u128;
    assert((ac as int) * (ad as int) <= 1_000_000_000_000_000_000_000_000) by (nonlinear_arith)
        requires ac <= 1_000_000_000_000u128, ad <= 1_000_000_000_000u128;
    let a_prod = ac * ad;
    assert((a_prod as int) * (fb as int) <= 1_000_000_000_000_000_000_000_000_000_000_000_000) by (nonlinear_arith)
        requires a_prod <= 1_000_000_000_000_000_000_000_000u128, fb <= 1_000_000_000_000u128;
    let lhs = a_prod * fb;
    assert((bc as int) * (bd as int) <= 1_000_000_000_000_000_000_000_000) by (nonlinear_arith)
        requires bc <= 1_000_000_000_000u128, bd <= 1_000_000_000_000u128;
    let b_prod = bc * bd;
    assert((b_prod as int) * (fa as int) <= 1_000_000_000_000_000_000_000_000_000_000_000_000) by (nonlinear_arith)
        requires b_prod <= 1_000_000_000_000_000_000_000_000u128, fa <= 1_000_000_000_000u128;
    let rhs = b_prod * fa;
    lhs <= rhs
}

/// Stable insertion sort returning the optimal conjunction probe index order.
pub fn order_probes(probes: &[ProbeSpec]) -> (order: Vec<usize>)
    requires
        forall |i: int| 0 <= i < probes@.len() ==> (#[trigger] probes@[i]).valid()
            && probes@[i].cost <= 1_000_000_000_000u64
            && probes@[i].den <= 1_000_000_000_000u64,
    ensures
        order@.len() == probes@.len(),
        order@.no_duplicates(),
        forall |k: int| 0 <= k < order@.len() ==> (#[trigger] order@[k] as int) < probes@.len(),
        forall |i: int, j: int| 0 <= i < j < order@.len() ==>
            probes@[order@[i] as int].smith_le(probes@[order@[j] as int]),
{
    let mut order: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < probes.len()
        invariant
            i <= probes@.len(),
            order@.len() == i,
            order@.no_duplicates(),
            forall |k: int| 0 <= k < order@.len() ==> (#[trigger] order@[k] as int) < i,
            forall |a: int, b: int| 0 <= a < b < order@.len() ==>
                probes@[order@[a] as int].smith_le(probes@[order@[b] as int]),
            forall |k: int| 0 <= k < probes@.len() ==> (#[trigger] probes@[k]).valid()
                && probes@[k].cost <= 1_000_000_000_000u64
                && probes@[k].den <= 1_000_000_000_000u64,
        decreases probes.len() - i,
    {
        order.push(i);
        let mut pos: usize = i;
        while pos > 0
            invariant
                i < probes@.len(),
                order@.len() == i + 1,
                pos <= i,
                order@[pos as int] == i,
                order@.no_duplicates(),
                forall |k: int| 0 <= k < order@.len() ==> (#[trigger] order@[k] as int) <= i,
                forall |a: int, b: int| 0 <= a < b < order@.len() && a != pos && b != pos ==>
                    probes@[#[trigger] order@[a] as int].smith_le(probes@[#[trigger] order@[b] as int]),
                forall |b: int| (pos as int) < b < order@.len() ==>
                    probes@[order@[pos as int] as int].smith_le(probes@[#[trigger] order@[b] as int]),
                forall |k: int| 0 <= k < probes@.len() ==> (#[trigger] probes@[k]).valid()
                    && probes@[k].cost <= 1_000_000_000_000u64
                    && probes@[k].den <= 1_000_000_000_000u64,
            ensures
                forall |a: int, b: int| 0 <= a < b < order@.len() ==>
                    probes@[#[trigger] order@[a] as int].smith_le(probes@[#[trigger] order@[b] as int]),
            decreases pos,
        {
            let prev = order[pos - 1];
            let curr = order[pos];
            if smith_le_exec(probes[prev], probes[curr]) {
                assert forall |a: int, b: int| 0 <= a < b < order@.len() implies
                    probes@[order@[a] as int].smith_le(probes@[order@[b] as int]) by {
                    if b == pos {
                        if a < pos - 1 {
                            smith_transitive(
                                probes@[order@[a] as int],
                                probes@[order@[pos - 1] as int],
                                probes@[order@[pos as int] as int],
                            );
                        }
                    } else if a == pos {
                        assert(probes@[order@[pos as int] as int].smith_le(probes@[order@[b] as int]));
                    }
                };
                break;
            }
            // Swap pos - 1 and pos.
            let ghost before_swap = order@;
            order.set(pos - 1, curr);
            order.set(pos, prev);
            assert(probes@[curr as int].smith_le(probes@[prev as int]));
            assert forall |b: int| (pos as int - 1) < b < order@.len() implies
                probes@[order@[pos as int - 1] as int].smith_le(probes@[#[trigger] order@[b] as int]) by {
                if b == pos {
                    assert(order@[b] == prev);
                    assert(probes@[curr as int].smith_le(probes@[prev as int]));
                } else {
                    assert(order@[b] == before_swap[b]);
                    assert(probes@[before_swap[pos as int] as int].smith_le(probes@[before_swap[b] as int]));
                }
            };
            assert forall |a: int, b: int|
                0 <= a < b < order@.len() && a != pos - 1 && b != pos - 1 implies
                probes@[#[trigger] order@[a] as int].smith_le(probes@[#[trigger] order@[b] as int]) by {
                if a == pos {
                    assert(order@[a] == before_swap[pos - 1]);
                    assert(order@[b] == before_swap[b]);
                    assert(probes@[before_swap[pos - 1] as int].smith_le(probes@[before_swap[b] as int]));
                } else if b == pos {
                    assert(order@[a] == before_swap[a]);
                    assert(order@[b] == before_swap[pos - 1]);
                    assert(probes@[before_swap[a] as int].smith_le(probes@[before_swap[pos - 1] as int]));
                } else {
                    assert(order@[a] == before_swap[a]);
                    assert(order@[b] == before_swap[b]);
                }
            };
            assert(order@.no_duplicates()) by {
                assert forall |a: int, b: int| 0 <= a < b < order@.len()
                    implies order@[a] != order@[b] by {
                    let oa = if a == pos - 1 { pos as int } else if a == pos { (pos - 1) as int } else { a };
                    let ob = if b == pos - 1 { pos as int } else if b == pos { (pos - 1) as int } else { b };
                    assert(oa != ob);
                    assert(order@[a] == before_swap[oa]);
                    assert(order@[b] == before_swap[ob]);
                };
            };
            pos -= 1;
        }
        i += 1;
    }
    order
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cold_start_and_min_risk_selection() {
        assert_eq!(select_retrieval_mode(&[100, 1, 0], 4), 0);
        assert_eq!(select_retrieval_mode(&[100, 1, 0], 5), 2);
        assert_eq!(select_retrieval_mode(&[5, 5, 10], 5), 0);
        assert_eq!(select_retrieval_mode(&[10, 5, 5], 5), 1);
    }

    #[test]
    fn orders_probes_by_smith_ratio() {
        let probes = [
            ProbeSpec {
                cost: 10,
                pass_num: 1,
                den: 2,
            }, // 10 / 0.5 = 20
            ProbeSpec {
                cost: 3,
                pass_num: 1,
                den: 4,
            }, // 3 / 0.75 = 4
            ProbeSpec {
                cost: 5,
                pass_num: 1,
                den: 2,
            }, // 5 / 0.5 = 10
        ];
        assert_eq!(order_probes(&probes), vec![1, 2, 0]);
    }
}
