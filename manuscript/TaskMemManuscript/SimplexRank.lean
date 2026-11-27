import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum

/-! Counts and lexicographic first-coordinate blocks for weak compositions.
The arithmetic model is independent of the Python implementation. -/
namespace TaskMemManuscript.SimplexRank

open Finset

/-- All weak compositions, represented by their entries on `Fin parts`. -/
def compositions (total parts : ℕ) : Finset (Fin parts →₀ ℕ) :=
  (Finset.univ : Finset (Fin parts)).finsuppAntidiag total

/-- The Python cardinality formula for positive `parts`. -/
theorem compositions_card (total parts : ℕ) (hp : 1 ≤ parts) :
    (compositions total parts).card = (total + parts - 1).choose (parts - 1) := by
  rw [compositions, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  have h : total ≤ parts + total - 1 := by omega
  have hc := (Nat.choose_symm h).symm
  have he : parts + total - 1 - total = parts - 1 := by omega
  rw [he] at hc
  simpa [Nat.add_comm] using hc

/-- Size of the first-coordinate block `first`, for `k + 2` parts. -/
def block (total k first : ℕ) : ℕ := (total - first + k).choose k

/-- A first-coordinate block has the cardinality of its suffix compositions. -/
theorem block_is_tail_count (total k first : ℕ) :
    (compositions (total - first) (k + 1)).card = block total k first := by
  rw [compositions_card _ _ (by omega)]
  simp [block]

/-- Binomial difference used by Python's `_prefix`, with `k + 2` parts. -/
def blockPrefix (total k first : ℕ) : ℕ :=
  (total + k + 1).choose (k + 1) - (total - first + k + 1).choose (k + 1)

/-- Consecutive blockPrefix boundaries differ by exactly the size of that block. -/
theorem blockPrefix_succ (total k first : ℕ) (hf : first < total) :
    blockPrefix total k (first + 1) = blockPrefix total k first + block total k first := by
  unfold blockPrefix block
  have heq : total - first + k + 1 = (total - (first + 1) + k + 1) + 1 := by omega
  have hc := Nat.choose_succ_succ' (total - (first + 1) + k + 1) k
  rw [← heq] at hc
  have hm : (total - first + k + 1).choose (k + 1) ≤
      (total + k + 1).choose (k + 1) := Nat.choose_le_choose _ (by omega)
  have ht : total - first + k = (total - (first + 1) + k + 1) := by omega
  rw [ht] at hm hc ⊢
  omega

/-- The binomial difference is the sum of all preceding block sizes. -/
theorem blockPrefix_eq_sum (total k first : ℕ) (hf : first ≤ total) :
    blockPrefix total k first = ∑ i ∈ Finset.range first, block total k i := by
  induction first with
  | zero => simp [blockPrefix]
  | succ first ih =>
    rw [Finset.sum_range_succ, blockPrefix_succ total k first (by omega), ih (by omega)]

/-- Each admissible first-coordinate block is nonempty. -/
theorem block_pos (total k first : ℕ) :
    0 < block total k first := by
  exact Nat.choose_pos (by omega)

/-- Prefixes are strictly increasing over the admissible block boundaries. -/
theorem blockPrefix_strict_step (total k first : ℕ) (hf : first < total) :
    blockPrefix total k first < blockPrefix total k (first + 1) := by
  rw [blockPrefix_succ total k first hf]
  have := block_pos total k first
  omega

/-- The final block ends at the full number of compositions. -/
theorem final_block_end (total k : ℕ) :
    blockPrefix total k total + block total k total = (total + k + 1).choose (k + 1) := by
  simp [blockPrefix, block]
  have h : 0 < (total + k + 1).choose (k + 1) := Nat.choose_pos (by omega)
  omega

/-- Summing all blocks gives the number of weak compositions. -/
theorem sum_blocks (total k : ℕ) :
    (∑ i ∈ Finset.range (total + 1), block total k i) =
      (total + k + 1).choose (k + 1) := by
  rw [Finset.sum_range_succ, ← blockPrefix_eq_sum total k total (by omega)]
  exact final_block_end total k

/-- Earlier block boundaries do not exceed later boundaries. -/
theorem blockPrefix_mono (total k a b : ℕ) (hab : a ≤ b) (hb : b ≤ total) :
    blockPrefix total k a ≤ blockPrefix total k b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    exact le_trans (ih (by omega)) (Nat.le_of_lt (blockPrefix_strict_step total k b (by omega)))

/-- An earlier block ends no later than a later block begins. -/
theorem blocks_ordered (total k a b : ℕ) (hab : a < b) (hb : b ≤ total) :
    blockPrefix total k a + block total k a ≤ blockPrefix total k b := by
  rw [← blockPrefix_succ total k a (by omega)]
  exact blockPrefix_mono total k (a + 1) b (by omega) hb

/-- Every index below the last selected block's end lies in some preceding block. -/
theorem block_cover_aux (total k last rank : ℕ) (hl : last ≤ total)
    (hr : rank < blockPrefix total k last + block total k last) :
    ∃ first, first ≤ last ∧ blockPrefix total k first ≤ rank ∧
      rank < blockPrefix total k first + block total k first := by
  induction last with
  | zero =>
    refine ⟨0, by omega, ?_, hr⟩
    simp [blockPrefix]
  | succ last ih =>
    by_cases h : blockPrefix total k (last + 1) ≤ rank
    · exact ⟨last + 1, by omega, h, hr⟩
    · have hprev : rank < blockPrefix total k last + block total k last := by
        rw [← blockPrefix_succ total k last (by omega)]
        omega
      obtain ⟨first, hf, hlo, hhi⟩ := ih (by omega) hprev
      exact ⟨first, by omega, hlo, hhi⟩

/-- Every in-range rank belongs to exactly one first-coordinate block. -/
theorem unique_block (total k rank : ℕ)
    (hr : rank < (total + k + 1).choose (k + 1)) :
    ∃! first, first ≤ total ∧ blockPrefix total k first ≤ rank ∧
      rank < blockPrefix total k first + block total k first := by
  obtain ⟨first, hf, hlo, hhi⟩ := block_cover_aux total k total rank (by omega) (by
    rw [final_block_end]; exact hr)
  refine ⟨first, ⟨hf, hlo, hhi⟩, ?_⟩
  intro other ⟨ho, olo, ohi⟩
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have := blocks_ordered total k other first h hf
    omega
  · have := blocks_ordered total k first other h ho
    omega

/-- Each admissible block lies within the full rank interval. -/
theorem block_end_le (total k first : ℕ) (hf : first ≤ total) :
    blockPrefix total k first + block total k first ≤ (total + k + 1).choose (k + 1) := by
  by_cases h : first = total
  · subst first
    exact le_of_eq (final_block_end total k)
  · rw [← blockPrefix_succ total k first (by omega)]
    exact Nat.sub_le _ _

/-- A composition of `total` into `k + 1` parts, stored by its first coordinates. -/
def Composition : ℕ → ℕ → Type
  | _, 0 => PUnit
  | total, k + 1 => (first : Fin (total + 1)) × Composition (total - first.val) k

/-- Recursive lexicographic rank of a weak composition. -/
def rank : (total k : ℕ) → Composition total k → ℕ
  | _, 0, _ => 0
  | total, k + 1, ⟨first, tail⟩ =>
      blockPrefix total k first.val + rank (total - first.val) k tail

/-- The recursive rank is in the advertised binomial range. -/
theorem rank_lt (total k : ℕ) (c : Composition total k) :
    rank total k c < (total + k).choose k := by
  induction k generalizing total with
  | zero => simp [rank]
  | succ k ih =>
    rcases c with ⟨first, tail⟩
    have hf : first.val ≤ total := by have := first.isLt; omega
    have ht := ih (total - first.val) tail
    have he := block_end_le total k first.val hf
    change blockPrefix total k first.val + rank (total - first.val) k tail <
      (total + (k + 1)).choose (k + 1)
    unfold block at he
    simpa [Nat.add_assoc] using (lt_of_lt_of_le (Nat.add_lt_add_left ht _) he)

/-- The half-open binary search used by the runtime to locate a rank's block. -/
def bisectBlock (total k r lo hi : ℕ) : ℕ :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if blockPrefix total k mid ≤ r then bisectBlock total k r mid hi
    else bisectBlock total k r lo mid
  else lo
termination_by hi-lo
decreasing_by all_goals omega

theorem bisectBlock_correct (total k r first lo hi : ℕ)
    (hlo : lo ≤ first) (hhi : first < hi) (ht : hi ≤ total+1)
    (lower : blockPrefix total k first ≤ r)
    (upper : r < blockPrefix total k first + block total k first) :
    bisectBlock total k r lo hi = first := by
  rw [bisectBlock]
  split
  next more =>
    let mid := (lo+hi)/2
    have bounds : lo < mid ∧ mid < hi := by dsimp [mid]; omega
    change (if blockPrefix total k mid ≤ r then _ else _) = first
    split
    next left =>
      have keep : mid ≤ first := by
        by_contra! before
        have ordered := blocks_ordered total k first mid before (by omega)
        omega
      exact bisectBlock_correct total k r first mid hi keep hhi ht lower upper
    next right =>
      have keep : first < mid := by
        by_contra! before
        have ordered := blockPrefix_mono total k mid first before (by omega)
        omega
      exact bisectBlock_correct total k r first lo mid hlo keep (by omega) lower upper
  next done => omega
termination_by hi-lo
decreasing_by all_goals omega

def findBlock (total k r : ℕ) (_hr : r < (total + k + 1).choose (k + 1)) : ℕ :=
  bisectBlock total k r 0 (total + 1)

theorem findBlock_spec (total k r : ℕ) (hr : r < (total + k + 1).choose (k + 1)) :
    findBlock total k r hr ≤ total ∧ blockPrefix total k (findBlock total k r hr) ≤ r ∧
      r < blockPrefix total k (findBlock total k r hr) + block total k (findBlock total k r hr) := by
  obtain ⟨first, spec, _⟩ := unique_block total k r hr
  have eq := bisectBlock_correct total k r first 0 (total+1) (by omega)
    (by have := spec.1; omega) le_rfl spec.2.1 spec.2.2
  simpa only [findBlock, eq] using spec

/-- Lexicographic decoding by a binomial block search on each coordinate. -/
def unrank : (total k : ℕ) → Fin ((total + k).choose k) → Composition total k
  | _, 0, _ => PUnit.unit
  | total, k + 1, r =>
      have hr : r.val < (total + k + 1).choose (k + 1) := by
        simp [Nat.add_assoc]
      let first := findBlock total k r.val hr
      have hs := findBlock_spec total k r.val hr
      have hb : r.val - blockPrefix total k first < (total - first + k).choose k := by
        change first ≤ total ∧ blockPrefix total k first ≤ r.val ∧
          r.val < blockPrefix total k first + block total k first at hs
        unfold block at hs
        omega
      ⟨⟨first, by omega⟩, unrank (total - first) k ⟨r.val - blockPrefix total k first, hb⟩⟩

/-- Decoding and re-encoding any in-range index returns that index. -/
theorem rank_unrank (total k : ℕ) (r : Fin ((total + k).choose k)) :
    rank total k (unrank total k r) = r.val := by
  induction k generalizing total with
  | zero =>
    have h : r.val = 0 := by simpa using r.isLt
    simp [rank, h]
  | succ k ih =>
    simp only [unrank, rank, ih]
    have hs := findBlock_spec total k r.val (by simp [Nat.add_assoc])
    omega

/-- Distinct compositions have distinct recursive ranks. -/
theorem rank_injective (total k : ℕ) : Function.Injective (rank total k) := by
  induction k generalizing total with
  | zero =>
    intro a b _
    cases a
    cases b
    rfl
  | succ k ih =>
    intro a b h
    rcases a with ⟨f, x⟩
    rcases b with ⟨g, y⟩
    change blockPrefix total k f.val + rank (total - f.val) k x =
      blockPrefix total k g.val + rank (total - g.val) k y at h
    have fx : f.val ≤ total := by have := f.isLt; omega
    have gx : g.val ≤ total := by have := g.isLt; omega
    have hx := rank_lt (total - f.val) k x
    have hy := rank_lt (total - g.val) k y
    have same : f.val = g.val := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hfg | hgf
      · have ho := blocks_ordered total k f.val g.val hfg gx
        unfold block at ho
        omega
      · have ho := blocks_ordered total k g.val f.val hgf fx
        unfold block at ho
        omega
    have hfg : f = g := Fin.ext same
    subst g
    have hxy : rank (total - f.val) k x = rank (total - f.val) k y := by omega
    have he := ih (total - f.val) hxy
    subst y
    rfl

/-- Encoding and decoding a composition returns the original composition. -/
theorem unrank_rank (total k : ℕ) (c : Composition total k) :
    unrank total k ⟨rank total k c, rank_lt total k c⟩ = c := by
  apply rank_injective total k
  exact rank_unrank total k ⟨rank total k c, rank_lt total k c⟩

/-- A smaller first coordinate always has a smaller rank. -/
theorem rank_first_lt (total k : ℕ) (f g : Fin (total + 1))
    (x : Composition (total - f.val) k) (y : Composition (total - g.val) k)
    (hfg : f.val < g.val) :
    rank total (k + 1) ⟨f, x⟩ < rank total (k + 1) ⟨g, y⟩ := by
  have hg : g.val ≤ total := by have := g.isLt; omega
  have ho := blocks_ordered total k f.val g.val hfg hg
  have hx := rank_lt (total - f.val) k x
  unfold block at ho
  change blockPrefix total k f.val + rank (total - f.val) k x <
    blockPrefix total k g.val + rank (total - g.val) k y
  omega

/-- Within a first-coordinate block, rank order is the tail's rank order. -/
theorem rank_same_first_lt (total k : ℕ) (f : Fin (total + 1))
    (x y : Composition (total - f.val) k) :
    rank total (k + 1) ⟨f, x⟩ < rank total (k + 1) ⟨f, y⟩ ↔
      rank (total - f.val) k x < rank (total - f.val) k y := by
  simp [rank]

/-- Materialize the entries, including the final residual coordinate. -/
def toList : (total k : ℕ) → Composition total k → List ℕ
  | total, 0, _ => [total]
  | total, k + 1, ⟨first, tail⟩ => first.val :: toList (total - first.val) k tail

theorem toList_length (total k : ℕ) (c : Composition total k) :
    (toList total k c).length = k + 1 := by
  induction k generalizing total with
  | zero => simp [toList]
  | succ k ih =>
    rcases c with ⟨first, tail⟩
    simp [toList, ih, Nat.add_assoc]

theorem toList_sum (total k : ℕ) (c : Composition total k) :
    (toList total k c).sum = total := by
  induction k generalizing total with
  | zero => simp [toList]
  | succ k ih =>
    rcases c with ⟨first, tail⟩
    have h : first.val ≤ total := by have := first.isLt; omega
    simp only [toList, List.sum_cons, ih]
    omega

/-- The list representation does not identify distinct compositions. -/
theorem toList_injective (total k : ℕ) : Function.Injective (toList total k) := by
  induction k generalizing total with
  | zero =>
    intro a b _
    cases a
    cases b
    rfl
  | succ k ih =>
    intro a b h
    rcases a with ⟨f, x⟩
    rcases b with ⟨g, y⟩
    change f.val :: toList (total - f.val) k x =
      g.val :: toList (total - g.val) k y at h
    have hf : f = g := Fin.ext (List.cons.inj h).1
    subst g
    have ht := (List.cons.inj h).2
    have he := ih (total - f.val) ht
    subst y
    rfl

/-- Every list of the required length and total has a composition representation. -/
theorem toList_complete (total k : ℕ) (xs : List ℕ)
    (hlen : xs.length = k + 1) (hsum : xs.sum = total) :
    ∃ c : Composition total k, toList total k c = xs := by
  induction k generalizing total xs with
  | zero =>
    cases xs with
    | nil => simp at hlen
    | cons first tail =>
      cases tail with
      | nil =>
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
        subst total
        exact ⟨PUnit.unit, rfl⟩
      | cons second rest => simp at hlen
  | succ k ih =>
    cases xs with
    | nil => simp at hlen
    | cons first tail =>
      have hlen' : tail.length = k + 1 := by simp only [List.length_cons] at hlen; omega
      have hsum' : first + tail.sum = total := by simpa using hsum
      have hf : first < total + 1 := by omega
      have htail : tail.sum = total - first := by omega
      obtain ⟨c, hc⟩ := ih (total - first) tail hlen' htail
      refine ⟨⟨⟨first, hf⟩, c⟩, ?_⟩
      simp [toList, hc]

example : toList 3 2 (unrank 3 2 ⟨4, by decide⟩) = [1, 0, 2] := by
  let c : Composition 3 2 := ⟨⟨1, by decide⟩, ⟨⟨0, by decide⟩, PUnit.unit⟩⟩
  have h := unrank_rank 3 2 c
  have hr : (⟨rank 3 2 c, rank_lt 3 2 c⟩ : Fin ((3 + 2).choose 2)) = ⟨4, by decide⟩ :=
    Fin.ext (by decide)
  rw [hr] at h
  simpa [c, toList] using congrArg (toList 3 2) h

example : toList 0 3 (unrank 0 3 ⟨0, by decide⟩) = [0, 0, 0, 0] := by
  let c : Composition 0 3 := ⟨⟨0, by decide⟩, ⟨⟨0, by decide⟩, ⟨⟨0, by decide⟩, PUnit.unit⟩⟩⟩
  have h := unrank_rank 0 3 c
  have hr : (⟨rank 0 3 c, rank_lt 0 3 c⟩ : Fin ((0 + 3).choose 3)) = ⟨0, by decide⟩ :=
    Fin.ext (by decide)
  rw [hr] at h
  simpa [c, toList] using congrArg (toList 0 3) h
example : toList 5 0 (unrank 5 0 ⟨0, by decide⟩) = [5] := by decide

#print axioms bisectBlock_correct
#print axioms compositions_card
#print axioms block_is_tail_count
#print axioms blockPrefix_succ
#print axioms blockPrefix_eq_sum
#print axioms block_pos
#print axioms blockPrefix_strict_step
#print axioms final_block_end
#print axioms sum_blocks
#print axioms blocks_ordered
#print axioms unique_block
#print axioms rank_lt
#print axioms rank_unrank
#print axioms rank_injective
#print axioms unrank_rank
#print axioms rank_first_lt
#print axioms rank_same_first_lt
#print axioms toList_length
#print axioms toList_sum
#print axioms toList_complete
#print axioms toList_injective

end TaskMemManuscript.SimplexRank
