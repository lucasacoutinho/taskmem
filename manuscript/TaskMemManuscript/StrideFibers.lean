import CausalMemory.ClocklessCapacity
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Singleton-fiber orbit obstruction and cardinal bounds for stride transitions. -/
namespace TaskMemManuscript.StrideFibers

open Function CausalMemory.Binary

/-- Iterates of a block embedding follow the block map. -/
theorem block_iterate {A M : Type*} (S : A → A) (e : A → M) (F : M → M)
    (L : ℕ) (h : ∀ x, (F^[L]) (e x) = e (S x)) (k : ℕ) (x : A) :
    (F^[L*k]) (e x) = e ((S^[k]) x) := by
  have hc : Semiconj e S (F^[L]) := fun x => (h x).symm
  simpa only [iterate_mul] using ((hc.iterate_right k) x).symm

/-- An intermediate iterate that returns to the fibers propagates along the
block orbit. -/
theorem stride_propagate {A M : Type*} (S : A → A) (e : A → M) (F : M → M)
    (L r : ℕ) (h : ∀ x, (F^[L]) (e x) = e (S x)) (x y : A)
    (he : (F^[r]) (e x) = e y) :
    (F^[r]) (e (S x)) = e (S y) := by
  rw [← h x, (Function.Commute.iterate_iterate_self F r L) (e x), he, h y]

/-- Return to singleton fibers is impossible at height two for every stride. -/
theorem stride_height_two {A M : Type*} (S : A → A) (e : A → M) (F : M → M)
    (inj : Injective e) (L r : ℕ) (rpos : 0 < r) (rlt : r < L)
    (block : ∀ x, (F^[L]) (e x) = e (S x))
    (z u v : A) (hz : S z = z) (hu : S u = z) (hv : S v = u)
    (hne : u ≠ z) (fixed : ∀ a, S a = a → a = z)
    (fiber : ∀ a, S a = z → a = z ∨ a = u) :
    (F^[r]) (e v) ∉ Set.range e := by
  rintro ⟨y, hy⟩
  have vy : (F^[r]) (e v) = e y := hy.symm
  have uy : (F^[r]) (e u) = e (S y) := by
    simpa [hv] using stride_propagate S e F L r block v y vy
  have zy : (F^[r]) (e z) = e (S (S y)) := by
    simpa [hu] using stride_propagate S e F L r block u (S y) uy
  have rz : (F^[r]) (e z) = e z := by
    have hf : S (S (S y)) = S (S y) := by
      apply inj
      calc
        e (S (S (S y))) = (F^[r]) (e (S z)) := (stride_propagate S e F L r block z (S (S y)) zy).symm
        _ = (F^[r]) (e z) := by rw [hz]
        _ = e (S (S y)) := zy
    simpa [fixed _ hf] using zy
  have killed (k : ℕ) (hk : 0 < k) : (S^[k]) u = z := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp [iterate_succ_apply, hu, iterate_fixed hz]
  have nofix (q : ℕ) (hq : 0 < q) : (F^[q]) (e u) ≠ e u := by
    intro hfix
    have hh : (F^[L*q]) (e u) = e z := by rw [block_iterate S e F L block q u, killed q hq]
    have he : (F^[L*q]) (e u) = e u := by
      rw [Nat.mul_comm, iterate_mul]
      exact iterate_fixed hfix L
    exact hne (inj (he.symm.trans hh))
  have ru : (F^[r]) (e u) = e z := by
    have hs : S (S y) = z := inj (by
      calc
        e (S (S y)) = (F^[r]) (e z) := by simpa [hu] using (stride_propagate S e F L r block u (S y) uy).symm
        _ = e z := rz)
    rcases fiber (S y) hs with h | h
    · simpa [h] using uy
    · exact False.elim (nofix r rpos (by simpa [h] using uy))
  have sy : S y = z := inj (uy.symm.trans ru)
  have restpos : 0 < L-r := by omega
  have rzrest : (F^[L-r]) (e z) = e z := by
    calc
      (F^[L-r]) (e z) = (F^[L-r]) ((F^[r]) (e z)) := by rw [rz]
      _ = (F^[L]) (e z) := by rw [← iterate_add_apply]; congr 1; omega
      _ = e z := by rw [block z, hz]
  have hcomp : (F^[L-r]) ((F^[r]) (e v)) = e u := by
    rw [← iterate_add_apply, show L-r+r = L by omega, block v, hv]
  rcases fiber y sy with h | h
  · rw [vy, h, rzrest] at hcomp
    exact hne (inj hcomp.symm)
  · rw [vy, h] at hcomp
    exact nofix (L-r) restpos hcomp

/-- Every embedded point whose block orbit reaches height two has all its
strict intermediate iterates outside the embedded fiber set. -/
theorem stride_orbit_outside {A M : Type*} (S : A → A) (e : A → M) (F : M → M)
    (inj : Injective e) (L r : ℕ) (rpos : 0 < r) (rlt : r < L)
    (block : ∀ x, (F^[L]) (e x) = e (S x))
    (z u : A) (hz : S z = z) (hu : S u = z) (hne : u ≠ z)
    (fixed : ∀ a, S a = a → a = z)
    (fiber : ∀ a, S a = z → a = z ∨ a = u)
    (x : A) (k : ℕ) (hk : (S^[k+1]) x = u) :
    (F^[r]) (e x) ∉ Set.range e := by
  rintro ⟨y, hy⟩
  have hp : ∀ k, (F^[r]) (e ((S^[k]) x)) = e ((S^[k]) y) := by
    intro k
    induction k with
    | zero => exact hy.symm
    | succ k ih =>
      simpa only [iterate_succ_apply'] using
        stride_propagate S e F L r block _ _ ih
  have hv : S ((S^[k]) x) = u := by
    simpa only [iterate_succ_apply'] using hk
  exact stride_height_two S e F inj L r rpos rlt block z u ((S^[k]) x)
    hz hu hv hne fixed fiber ⟨(S^[k]) y, (hp k).symm⟩

open scoped BigOperators

/-- General-stride count for any finite set whose block orbits reach height two. -/
theorem stride_orbit_cardinal {A M : Type*} [Fintype A] [Fintype M] [DecidableEq A]
    (S : A → A) (e : A → M) (F : M → M) (inj : Injective e)
    (L : ℕ) (_hL : 2 ≤ L) (block : ∀ x, (F^[L]) (e x) = e (S x))
    (z u : A) (hz : S z = z) (hu : S u = z) (hne : u ≠ z)
    (fixed : ∀ a, S a = a → a = z)
    (fiber : ∀ a, S a = z → a = z ∨ a = u)
    (T : Finset A) (reach : ∀ x ∈ T, ∃ k, (S^[k+1]) x = u) :
    Fintype.card A + (L-1) * (T.image S).card ≤ Fintype.card M := by
  classical
  let P : Finset M := Finset.univ.image e
  let R := Finset.Ico 1 L
  let Q (r : ℕ) : Finset M := T.image (fun x => (F^[r]) (e x))
  have out (r : ℕ) (hr : r ∈ R) (x : A) (hx : x ∈ T) :
      (F^[r]) (e x) ∉ Set.range e := by
    have hr' : 1 ≤ r ∧ r < L := Finset.mem_Ico.mp hr
    obtain ⟨k, hk⟩ := reach x hx
    exact stride_orbit_outside S e F inj L r (by omega) hr'.2 block z u hz hu hne
      fixed fiber x k hk
  have disjP (r : ℕ) (hr : r ∈ R) : Disjoint P (Q r) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp ha
    exact out r hr x hx ⟨y, hy⟩
  have disj_lt (r s : ℕ) (hr : r ∈ R) (hs : s ∈ R) (hrs : r < s) :
      Disjoint (Q r) (Q s) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, hya⟩ := Finset.mem_image.mp hb
    have hr' : 1 ≤ r ∧ r < L := Finset.mem_Ico.mp hr
    have hs' : 1 ≤ s ∧ s < L := Finset.mem_Ico.mp hs
    have eq : (F^[L-s+r]) (e x) = e (S y) := by
      rw [iterate_add_apply]
      rw [hxa, ← hya, ← iterate_add_apply, show L-s+s = L by omega, block y]
    have hm : L-s+r ∈ R := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact out (L-s+r) hm x hx ⟨S y, eq.symm⟩
  have pair : (R : Set ℕ).PairwiseDisjoint Q := by
    intro r hr s hs hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact disj_lt r s hr hs h
    · exact (disj_lt s r hs hr h).symm
  have disj : Disjoint P (R.biUnion Q) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨r, hr, hb⟩ := Finset.mem_biUnion.mp hb
    exact Finset.disjoint_left.mp (disjP r hr) ha hb
  have cp : P.card = Fintype.card A := by
    simp [P, Finset.card_image_of_injective _ inj]
  have cq (r : ℕ) (hr : r ∈ R) : (T.image S).card ≤ (Q r).card := by
    have hr' : 1 ≤ r ∧ r < L := Finset.mem_Ico.mp hr
    have im : (Q r).image (F^[L-r]) = (T.image S).image e := by
      simp only [Q, Finset.image_image, Function.comp_def]
      congr 1
      funext x
      rw [← iterate_add_apply, show L-r+r = L by omega, block x]
    have h := Finset.card_image_le (s := Q r) (f := F^[L-r])
    rw [im, Finset.card_image_of_injective _ inj] at h
    exact h
  have sum : (L-1) * (T.image S).card ≤ (R.biUnion Q).card := by
    rw [Finset.card_biUnion pair]
    have h := Finset.sum_le_sum (fun r hr => cq r hr)
    simpa [R, Nat.card_Ico, Nat.sub_zero] using h
  have bound := (P ∪ R.biUnion Q).card_le_univ
  rw [Finset.card_union_of_disjoint disj, cp] at bound
  omega

private def z5 : Bits 5 := fun _ => false
private def u5 : Bits 5 := fun i => decide (i.val = 4)

private def candidates5 : Finset (Bits 5) :=
  Finset.univ.filter (fun x => x 4 = false ∧ x ≠ z5)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem fixed5 : ∀ x : Bits 5, shift false x = x → x = z5 := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem fiber5 : ∀ x : Bits 5, shift false x = z5 → x = z5 ∨ x = u5 := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem reach5 : ∀ x ∈ candidates5, ∃ k : Fin 4,
    ((shift false)^[k.val+1]) x = u5 := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem count5 : (candidates5.image (shift false)).card = 15 := by
  decide +kernel

/-- For five-bit singleton fibers, every stride `L ≥ 2` needs at least
`32 + 15 * (L-1)` states. -/
theorem binary_five_general_stride_lower {M : Type*} [Fintype M]
    (e : Bits 5 → M) (F : M → M) (inj : Injective e)
    (L : ℕ) (hL : 2 ≤ L)
    (block : ∀ x, (F^[L]) (e x) = e (shift false x)) :
    32 + (L-1)*15 ≤ Fintype.card M := by
  classical
  have h := stride_orbit_cardinal (shift false) e F inj L hL block z5 u5
    (by funext i; simp [shift, z5])
    (by funext i; fin_cases i <;> decide)
    (by intro h; have := congrFun h (4 : Fin 5); contradiction)
    fixed5 fiber5 candidates5 (by
      intro x hx
      obtain ⟨k, hk⟩ := reach5 x hx
      exact ⟨k.val, hk⟩)
  simpa [Bits, Fintype.card_fun, Fintype.card_bool, count5] using h

/-- At five block bits, a singleton embedding with a stride-two zero
transition needs at least 47 states. -/
theorem binary_five_singleton_lower {M : Type*} [Fintype M]
    (e : Bits 5 → M) (F : M → M) (inj : Injective e)
    (square : ∀ x, F (F (e x)) = e (shift false x)) :
    47 ≤ Fintype.card M := by
  have h := binary_five_general_stride_lower e F inj 2 (by omega) (by
    intro x
    simpa [Function.iterate_succ_apply] using square x)
  simpa using h

#print axioms stride_orbit_outside
#print axioms stride_orbit_cardinal
#print axioms binary_five_general_stride_lower
#print axioms binary_five_singleton_lower
end TaskMemManuscript.StrideFibers
