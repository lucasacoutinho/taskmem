import TaskMemManuscript.SimplexMassBound
import Mathlib.Data.List.GetD
namespace TaskMemManuscript.SimplexQuantization

private theorem entries_indices (d m : Nat) (xs : List Nat) :
    (entries d m xs).map Entry.index = List.range xs.length := by
  simp only [entries, List.mapIdx_eq_zipIdx_map, List.map_map]
  change xs.zipIdx.map Prod.snd = List.range xs.length
  simp [List.range_eq_range']

private theorem bump_indices (r : Nat) (es : List Entry) :
    (bumpEntries r es).map Entry.index = es.map Entry.index := by
  induction es generalizing r with
  | nil => simp [bumpEntries]
  | cons e es ih =>
    cases r with
    | zero => simp [bumpEntries]
    | succ r => simp [bumpEntries, ih]

private theorem sorted_indices (d m : Nat) (xs : List Nat) :
    let es := entries d m xs
    let r := m - (es.map Entry.floor).sum
    let b := bumpEntries r (es.mergeSort remainderOrder)
    ((b.mergeSort indexOrder).map Entry.index) = List.range xs.length := by
  let es := entries d m xs
  let r := m - (es.map Entry.floor).sum
  let b := bumpEntries r (es.mergeSort remainderOrder)
  have hp : ((b.mergeSort indexOrder).map Entry.index).Perm (List.range xs.length) := by
    have h1 := (List.mergeSort_perm b indexOrder).map Entry.index
    have h2 := (List.mergeSort_perm es remainderOrder).map Entry.index
    rw [bump_indices] at h1
    rw [entries_indices] at h2
    exact h1.trans h2
  have hs : List.Pairwise (· ≤ ·) ((b.mergeSort indexOrder).map Entry.index) := by
    apply List.Pairwise.map Entry.index
    · intro a c h
      simpa [indexOrder] using h
    · have hh := List.pairwise_mergeSort (le := indexOrder)
        (by intro a c e h1 h2; simp only [indexOrder, decide_eq_true_eq] at *; omega)
        (by intro a c; simp only [indexOrder, Bool.or_eq_true, decide_eq_true_eq]; omega) b
      simpa [indexOrder] using hh
  exact List.Perm.eq_of_pairwise (by intro a b _ _ h1 h2; omega) hs List.pairwise_le_range hp

private theorem index_get (es : List Entry) (xs : List Nat)
    (h : es.map Entry.index = List.range xs.length) :
    ∀ i (hi : i < es.length), es[i].index = i := by
  intro i hi
  have h' := congrArg (fun l : List Nat => l[i]?) h
  have hx : i < xs.length := by
    have hl := congrArg List.length h
    simp only [List.length_map, List.length_range] at hl
    omega
  simpa [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range hx] using h'

private theorem zip_entry (f : Nat → Nat → ℚ) (xs : List Nat) (es : List Entry)
    (h : es.map Entry.index = List.range xs.length) :
    xs.zipWith f (es.map Entry.floor) =
      es.map (fun e => f (xs.getD e.index 0) e.floor) := by
  have hlen : es.length = xs.length := by
    have := congrArg List.length h
    simpa using this
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    have hi : i < es.length := by simpa [hlen] using hi2
    have hx : i < xs.length := by omega
    have he := index_get es xs h i hi
    simp [List.getElem_zipWith, hx, he]

private theorem entries_correct (d m : Nat) (xs : List Nat) (e : Entry)
    (he : e ∈ entries d m xs) :
    e.floor = m * xs.getD e.index 0 / d ∧
      e.remainder = m * xs.getD e.index 0 % d := by
  obtain ⟨i, hi, heq⟩ := List.mem_mapIdx.mp he
  subst e
  change _ = m * xs.getD i 0 / d ∧ _ = m * xs.getD i 0 % d
  rw [List.getD_eq_getElem xs 0 hi]
  exact ⟨rfl, rfl⟩

private theorem sum_zip_sub (xs ys : List Nat) (d m : Nat)
    (hlen : xs.length = ys.length) :
    (xs.zipWith (fun (n c : Nat) => (c : ℚ) / m - (n : ℚ) / d) ys).sum =
       (ys.sum : ℚ) / m - (xs.sum : ℚ) / d := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, List.sum_cons, Nat.cast_add]
      rw [ih ys hlen]
      simp only [add_div]
      ring

private theorem map_sum_cast_div {α : Type} (xs : List α) (f : α → Nat) (q : ℚ) :
    (xs.map (fun x => ((f x : Nat) : ℚ) / q)).sum = ((xs.map f).sum : ℚ) / q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (f x : ℚ) / q + (xs.map (fun x => (f x : ℚ) / q)).sum = ((f x + (xs.map f).sum : Nat) : ℚ) / q
    rw [ih, Nat.cast_add, add_div]

private theorem rounded_signed_sum_zero (d m : Nat) (xs : List Nat)
    (hd : 0 < d) (hm : 0 < m) (hn : xs.sum = d) :
    let es := entries d m xs
    let r := m - (es.map Entry.floor).sum
    let b := bumpEntries r (es.mergeSort remainderOrder)
    (b.map (fun e => (e.floor : ℚ) / m - (xs.getD e.index 0 : ℚ) / d)).sum = 0 := by
  let es := entries d m xs
  let r := m - (es.map Entry.floor).sum
  let b := bumpEntries r (es.mergeSort remainderOrder)
  let sorted := b.mergeSort indexOrder
  let f : Nat → Nat → ℚ := fun n c => (c : ℚ) / m - (n : ℚ) / d
  have hp := ((List.mergeSort_perm b indexOrder).map (fun e => f (xs.getD e.index 0) e.floor)).sum_eq
  have hi : sorted.map Entry.index = List.range xs.length := sorted_indices d m xs
  have hz := zip_entry f xs sorted hi
  have hl : xs.length = (sorted.map Entry.floor).length := by
    have hlen := congrArg List.length hi
    simp only [List.length_map, List.length_range] at hlen
    simpa using hlen.symm
  have hsum := sum_zip_sub xs (sorted.map Entry.floor) d m hl
  change (xs.zipWith f (sorted.map Entry.floor)).sum = _ at hsum
  rw [hz] at hsum
  have hout : (sorted.map Entry.floor).sum = m := largestRemainder_sum_normalized d m xs hd hn
  rw [hout, hn] at hsum
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  simp [hdq, hmq] at hsum
  change (b.map (fun e => f (xs.getD e.index 0) e.floor)).sum = 0
  exact hp.symm.trans hsum


private def signedError (d m : Nat) (xs : List Nat) (e : Entry) : ℚ :=
  (e.floor : ℚ) / m - (xs.getD e.index 0 : ℚ) / d

private theorem signed_unbumped (d m : Nat) (xs : List Nat) (e : Entry)
    (hd : 0 < d) (hm : 0 < m) (he : e ∈ entries d m xs) :
    signedError d m xs e = -((e.remainder : ℚ) / ((d : ℚ) * m)) := by
  obtain ⟨hf, hr⟩ := entries_correct d m xs e he
  rw [signedError, hf, hr]
  have hh := floor_error_exact d m (xs.getD e.index 0) hd hm
  linarith

private theorem signed_bumped (d m : Nat) (xs : List Nat) (e : Entry)
    (hd : 0 < d) (hm : 0 < m) (he : e ∈ entries d m xs) :
    signedError d m xs { e with floor := e.floor + 1 } =
      ((d - e.remainder : Nat) : ℚ) / ((d : ℚ) * m) := by
  obtain ⟨hf, hr⟩ := entries_correct d m xs e he
  change ((e.floor + 1 : Nat) : ℚ) / m - (xs.getD e.index 0 : ℚ) / d = _
  rw [Nat.cast_add, Nat.cast_one, hf, hr]
  exact bumped_error_exact d m (xs.getD e.index 0) hd hm

private theorem sum_map_neg {α : Type} (xs : List α) (f : α → ℚ) :
    (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, neg_add_rev, add_comm]

private theorem balanced_abs {α : Type} (xs ys : List α) (f : α → ℚ)
    (hp : ∀ x ∈ xs, 0 ≤ f x) (hn : ∀ y ∈ ys, f y ≤ 0)
    (hz : (xs.map f).sum + (ys.map f).sum = 0) :
    ((xs ++ ys).map (fun x => |f x|)).sum = 2 * (xs.map f).sum := by
  have h1 : xs.map (fun x => |f x|) = xs.map f := by
    apply List.map_congr_left
    intro x hx
    exact abs_of_nonneg (hp x hx)
  have h2 : ys.map (fun x => |f x|) = ys.map (fun x => -f x) := by
    apply List.map_congr_left
    intro x hx
    exact abs_of_nonpos (hn x hx)
  simp only [List.map_append, List.sum_append, h1, h2, sum_map_neg]
  linarith

private theorem bumped_sum_exact (d m : Nat) (xs : List Nat)
    (hd : 0 < d) (hm : 0 < m) :
    let es := entries d m xs
    let r := m - (es.map Entry.floor).sum
    let sorted := es.mergeSort remainderOrder
    (((sorted.take r).map (fun e => { e with floor := e.floor + 1 })).map
      (signedError d m xs)).sum =
      (((sorted.take r).map (fun e => d - e.remainder)).sum : ℚ) / ((d : ℚ) * m) := by
  let es := entries d m xs
  let r := m - (es.map Entry.floor).sum
  let sorted := es.mergeSort remainderOrder
  have hmap : ((sorted.take r).map (fun e => signedError d m xs { e with floor := e.floor + 1 })) =
      (sorted.take r).map (fun e => ((d - e.remainder : Nat) : ℚ) / ((d : ℚ) * m)) := by
    apply List.map_congr_left
    intro e he
    apply signed_bumped d m xs e hd hm
    exact (List.mergeSort_perm es remainderOrder).mem_iff.mp (List.mem_of_mem_take he)
  simp only [List.map_map, Function.comp_def]
  change (((sorted.take r).map (fun e => signedError d m xs { e with floor := e.floor + 1 })).sum) = _
  rw [hmap]
  exact map_sum_cast_div (sorted.take r) (fun e => d - e.remainder) ((d : ℚ) * m)

private theorem rounded_abs_sum (d m : Nat) (xs : List Nat)
    (hd : 0 < d) (hm : 0 < m) (hn : xs.sum = d) :
    let es := entries d m xs
    let r := m - (es.map Entry.floor).sum
    let sorted := es.mergeSort remainderOrder
    ((bumpEntries r sorted).map (fun e => |signedError d m xs e|)).sum =
      2 * (((sorted.take r).map (fun e => d - e.remainder)).sum : ℚ) / ((d : ℚ) * m) := by
  let es := entries d m xs
  let r := m - (es.map Entry.floor).sum
  let sorted := es.mergeSort remainderOrder
  let pre := (sorted.take r).map (fun e => { e with floor := e.floor + 1 })
  let post := sorted.drop r
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hpos : ∀ e ∈ pre, 0 ≤ signedError d m xs e := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    have ha' : a ∈ es := (List.mergeSort_perm es remainderOrder).mem_iff.mp (List.mem_of_mem_take ha)
    rw [signed_bumped d m xs a hd hm ha']
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (mul_pos hdq hmq))
  have hneg : ∀ e ∈ post, signedError d m xs e ≤ 0 := by
    intro e he
    have he' : e ∈ es := (List.mergeSort_perm es remainderOrder).mem_iff.mp (List.mem_of_mem_drop he)
    rw [signed_unbumped d m xs e hd hm he']
    have h : (0 : ℚ) ≤ (e.remainder : ℚ) / ((d : ℚ) * m) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt (mul_pos hdq hmq))
    linarith
  have hz : (pre.map (signedError d m xs)).sum + (post.map (signedError d m xs)).sum = 0 := by
    have h := rounded_signed_sum_zero d m xs hd hm hn
    change ((bumpEntries r sorted).map (signedError d m xs)).sum = 0 at h
    rw [bumpEntries_split, List.map_append, List.sum_append] at h
    exact h
  have habs := balanced_abs pre post (signedError d m xs) hpos hneg hz
  have hpre := bumped_sum_exact d m xs hd hm
  change (pre.map (signedError d m xs)).sum = _ at hpre
  change ((bumpEntries r sorted).map (fun e => |signedError d m xs e|)).sum = _
  rw [bumpEntries_split]
  change ((pre ++ post).map (fun e => |signedError d m xs e|)).sum = _
  rw [habs, hpre]
  ring


/-- Total variation of the actual output equals the positive error of the
selected prefix, after restoring the original input order. -/
theorem totalVariation_eq_bumped_prefix (d m : Nat) (xs : List Nat)
    (hd : 0 < d) (hm : 0 < m) (hn : xs.sum = d) :
    let es := entries d m xs
    let r := m - (es.map Entry.floor).sum
    let sorted := es.mergeSort remainderOrder
    totalVariation d m xs =
      ((((sorted.take r).map Entry.remainder).map (fun rem => d - rem)).sum : ℚ) /
        ((d : ℚ) * m) := by
  let es := entries d m xs
  let r := m - (es.map Entry.floor).sum
  let sorted := es.mergeSort remainderOrder
  let b := bumpEntries r sorted
  let output := b.mergeSort indexOrder
  let f : Nat → Nat → ℚ := fun n c => |(n : ℚ) / d - (c : ℚ) / m|
  have hi : output.map Entry.index = List.range xs.length := sorted_indices d m xs
  have hz := zip_entry f xs output hi
  have hp := ((List.mergeSort_perm b indexOrder).map (fun e => f (xs.getD e.index 0) e.floor)).sum_eq
  have he : (b.map (fun e => f (xs.getD e.index 0) e.floor)).sum =
      (b.map (fun e => |signedError d m xs e|)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    exact abs_sub_comm _ _
  have habs := rounded_abs_sum d m xs hd hm hn
  change (b.map (fun e => |signedError d m xs e|)).sum = _ at habs
  dsimp only
  unfold totalVariation largestRemainder
  have hcast (ys : List Nat) : ys.flatMap (fun (a : Nat) => [(a : ℚ)]) =
      ys.map (fun (a : Nat) => (a : ℚ)) := List.map_eq_flatMap.symm
  simp only [List.bind_eq_flatMap, List.pure_def]
  rw [hcast, hcast, List.zipWith_map]
  change (xs.zipWith f (output.map Entry.floor)).sum / 2 = _
  rw [hz, hp, he, habs]
  simp only [List.map_map, Function.comp_def]
  ring

/-- The executable largest-remainder quantizer satisfies the manuscript's uniform
upper bound on total variation on positive-scale normalized rational inputs. -/
theorem massErrorBound : MassErrorBound := by
  intro d m xs hd hm hk hn
  rw [totalVariation_eq_bumped_prefix d m xs hd hm hn]
  exact bumped_prefix_error_bound d m xs hd hm hk hn

/-- A positive denominator and normalized natural numerators already imply
that the input list is nonempty. -/
theorem totalVariation_le_normalized (d m : Nat) (xs : List Nat)
    (hd : 0 < d) (hm : 0 < m) (hn : xs.sum = d) :
    totalVariation d m xs ≤
      (massBudget xs.length m : ℚ) / ((xs.length : ℚ) * m) := by
  have hk : 0 < xs.length := by
    cases xs with
    | nil => simp at hn; omega
    | cons x xs => simp
  exact massErrorBound d m xs hd hm hk hn

/-- At scale one, every normalized four-coordinate input has TV at most 3/4. -/
example (d : Nat) (xs : List Nat) (hd : 0 < d) (hn : xs.sum = d)
    (hk : xs.length = 4) : totalVariation d 1 xs ≤ 3 / 4 := by
  have h := totalVariation_le_normalized d 1 xs hd (by decide) hn
  rw [hk, show massBudget 4 1 = 3 by decide] at h
  norm_num at h ⊢ <;> exact h

#print axioms totalVariation_le_normalized
#print axioms totalVariation_eq_bumped_prefix
#print axioms massErrorBound
end TaskMemManuscript.SimplexQuantization
