import TaskMemManuscript.SimplexQuantization
import Mathlib.Data.List.Indexes

/-! Normalized mass conservation for the executable largest-remainder algorithm. -/
namespace TaskMemManuscript.SimplexQuantization

private theorem mapIdx_project {α β γ : Type} (xs : List α) (f : Nat → α → β)
    (g : β → γ) (h : α → γ) (hf : ∀ i x, g (f i x) = h x) :
    (xs.mapIdx f).map g = xs.map h := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapIdx_cons, List.map_cons, hf]
    exact congrArg (List.cons (h x)) (ih _ (by intros; apply hf))

private theorem entries_floors (d m : Nat) (xs : List Nat) :
    ((entries d m xs).map Entry.floor) = xs.map (fun n => m * n / d) := by
  apply mapIdx_project
  intros
  rfl

private theorem entries_remainders (d m : Nat) (xs : List Nat) :
    ((entries d m xs).map Entry.remainder) = xs.map (fun n => m * n % d) := by
  apply mapIdx_project
  intros
  rfl

/-- The total scaled numerator is the sum of its quotient and remainder parts. -/
theorem quotient_remainder_sum (d m : Nat) (xs : List Nat) :
    d * ((entries d m xs).map Entry.floor).sum +
      ((entries d m xs).map Entry.remainder).sum = m * xs.sum := by
  rw [entries_floors, entries_remainders]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := Nat.div_add_mod (m * x) d
    nlinarith

/-- Every remainder is at most the positive denominator, so their sum is at
most the number of entries times that denominator. -/
theorem remainder_sum_le (d m : Nat) (xs : List Nat) (hd : 0 < d) :
    ((entries d m xs).map Entry.remainder).sum ≤ xs.length * d := by
  rw [entries_remainders]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h := Nat.mod_lt (m * x) hd
    nlinarith

/-- Normalized input establishes both preconditions of `largestRemainder_sum`. -/
theorem normalized_floor_feasible (d m : Nat) (xs : List Nat)
    (hd : 0 < d) (hn : xs.sum = d) :
    ((entries d m xs).map Entry.floor).sum ≤ m ∧
      m - ((entries d m xs).map Entry.floor).sum ≤ xs.length := by
  have heq := quotient_remainder_sum d m xs
  rw [hn] at heq
  have hrem := remainder_sum_le d m xs hd
  have hfloor : ((entries d m xs).map Entry.floor).sum ≤ m := by nlinarith
  constructor
  · exact hfloor
  · have hsub := Nat.sub_add_cancel hfloor
    nlinarith

/-- For any positive denominator and normalized natural numerators, the actual
largest-remainder output conserves the requested integer mass. -/
theorem largestRemainder_sum_normalized (d m : Nat) (xs : List Nat)
    (hd : 0 < d) (hn : xs.sum = d) :
    (largestRemainder d m xs).sum = m := by
  obtain ⟨hf, hb⟩ := normalized_floor_feasible d m xs hd hn
  exact largestRemainder_sum d m xs hf hb

/-- The implementation sorts entries by descending remainder. -/
theorem sorted_remainders (xs : List Entry) :
    List.Pairwise (fun a b => b.remainder ≤ a.remainder)
      (xs.mergeSort remainderOrder) := by
  have hs := List.pairwise_mergeSort (le := remainderOrder)
    (by
      intro a b c hab hbc
      simp only [remainderOrder, decide_eq_true_eq] at *
      omega)
    (by
      intro a b
      simp only [Bool.or_eq_true, remainderOrder, decide_eq_true_eq]
      omega) xs
  exact hs.imp (by
    intro a b h
    simp only [remainderOrder, decide_eq_true_eq] at h
    omega)

private theorem sum_le_mul_of_each (x : Nat) (ys : List Nat)
    (h : ∀ y ∈ ys, y ≤ x) : ys.sum ≤ ys.length * x := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have hy := h y (by simp)
    have ht := ih (by intro z hz; exact h z (by simp [hz]))
    simp only [List.sum_cons, List.length_cons]
    nlinarith

/-- For two groups ordered across their boundary, the first group's mean is
at least the second group's mean, without division or nonempty assumptions. -/
theorem ordered_groups_sum (xs ys : List Nat)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, y ≤ x) :
    xs.length * ys.sum ≤ ys.length * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := sum_le_mul_of_each x ys (by
      intro y hy; exact h x (by simp) y hy)
    have ht := ih (by
      intro a ha b hb; exact h a (by simp [ha]) b hb)
    simp only [List.length_cons, List.sum_cons]
    nlinarith

/-- Under normalization, the sum of the integer remainders is exactly the
positive denominator times the computed deficit. -/
theorem normalized_remainder_sum (d m : Nat) (xs : List Nat)
    (hd : 0 < d) (hn : xs.sum = d) :
    ((entries d m xs).map Entry.remainder).sum =
      d * (m - ((entries d m xs).map Entry.floor).sum) := by
  have heq := quotient_remainder_sum d m xs
  rw [hn] at heq
  have hf := (normalized_floor_feasible d m xs hd hn).1
  have hsub := Nat.sub_add_cancel hf
  nlinarith

/-- The remainders in the actual sorted prefix have sum at least the
number of bumps times the overall mean, expressed without division. -/
theorem sorted_prefix_remainder_bound (d m : Nat) (xs : List Nat)
    (hd : 0 < d) (hn : xs.sum = d) :
    let es := entries d m xs
    let r := m - (es.map Entry.floor).sum
    let sorted := es.mergeSort remainderOrder
    xs.length * ((sorted.take r).map Entry.remainder).sum ≥ r * r * d := by
  let es := entries d m xs
  let r := m - (es.map Entry.floor).sum
  let sorted := es.mergeSort remainderOrder
  let pre := (sorted.take r).map Entry.remainder
  let post := (sorted.drop r).map Entry.remainder
  have hr : r ≤ xs.length := (normalized_floor_feasible d m xs hd hn).2
  have hlen : sorted.length = xs.length := by
    simp [sorted, es, entries]
  have hp : pre.length = r := by
    simp [pre, List.length_take, hlen, Nat.min_eq_left hr]
  have hq : post.length = xs.length - r := by
    simp [post, List.length_drop, hlen]
  have hord : ∀ x ∈ pre, ∀ y ∈ post, y ≤ x := by
    have hs := sorted_remainders es
    change List.Pairwise (fun a b => b.remainder ≤ a.remainder) sorted at hs
    rw [← List.take_append_drop r sorted, List.pairwise_append] at hs
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact hs.2.2 a ha b hb
  have havg := ordered_groups_sum pre post hord
  rw [hp, hq] at havg
  have hsum : pre.sum + post.sum = d * r := by
    have hs := ((List.mergeSort_perm es remainderOrder).map Entry.remainder).sum_eq
    have hsplit : pre.sum + post.sum = (sorted.map Entry.remainder).sum := by
      simp only [pre, post, ← List.sum_append, ← List.map_append, List.take_append_drop]
    rw [hsplit]
    exact hs.trans (normalized_remainder_sum d m xs hd hn)
  have hmul := congrArg (fun z : Nat => r * z) hsum
  have hlen' := Nat.sub_add_cancel hr
  nlinarith

/-- The sharp quadratic budget for the selected remainders, in units of the
common denominator and with no rational division. -/
theorem sorted_prefix_sharp_budget (d m : Nat) (xs : List Nat)
    (hd : 0 < d) (hn : xs.sum = d) :
    let es := entries d m xs
    let r := m - (es.map Entry.floor).sum
    let sorted := es.mergeSort remainderOrder
    xs.length * (r * d - ((sorted.take r).map Entry.remainder).sum) ≤
      (xs.length * xs.length / 4) * d := by
  let es := entries d m xs
  let r := m - (es.map Entry.floor).sum
  let sorted := es.mergeSort remainderOrder
  let p := ((sorted.take r).map Entry.remainder).sum
  have hr : r ≤ xs.length := (normalized_floor_feasible d m xs hd hn).2
  have ht : r * r * d ≤ xs.length * p := sorted_prefix_remainder_bound d m xs hd hn
  have hquad := Nat.mul_le_mul_right d (quadratic_bound xs.length r hr)
  change xs.length * (r * d - p) ≤ (xs.length * xs.length / 4) * d
  by_cases hp : r * d ≤ p
  · simp [Nat.sub_eq_zero_of_le hp]
  · have hp' : p ≤ r * d := by omega
    have ha := Nat.sub_add_cancel hp'
    have hb := Nat.sub_add_cancel hr
    have hc := congrArg (fun z : Nat => xs.length * z) ha
    have he := congrArg (fun z : Nat => r * d * z) hb
    nlinarith

/-- The entries receiving a bump are exactly the sorted prefix; their original
indices and remainders are retained. -/
theorem bumpEntries_split (r : Nat) (xs : List Entry) :
    bumpEntries r xs =
      (xs.take r).map (fun e => { e with floor := e.floor + 1 }) ++ xs.drop r := by
  induction xs generalizing r with
  | nil => simp [bumpEntries]
  | cons x xs ih =>
    cases r with
    | zero => simp [bumpEntries]
    | succ r => simp [bumpEntries, ih]

private theorem sum_sub_from_constant (d : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, x ≤ d) :
    (xs.map (fun x => d - x)).sum = xs.length * d - xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    have hbound := sum_le_mul_of_each d xs (by intro y hy; exact h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, ht, Nat.add_mul, Nat.one_mul]
    omega

/-- The sharp integer budget is exactly the sum of the positive numerator
errors for the entries receiving a bump. -/
theorem bumped_prefix_error_identity (d m : Nat) (xs : List Nat)
    (hd : 0 < d) (hn : xs.sum = d) :
    let es := entries d m xs
    let r := m - (es.map Entry.floor).sum
    let sorted := es.mergeSort remainderOrder
    (((sorted.take r).map Entry.remainder).map (fun rem => d - rem)).sum =
      r * d - ((sorted.take r).map Entry.remainder).sum := by
  let es := entries d m xs
  let r := m - (es.map Entry.floor).sum
  let sorted := es.mergeSort remainderOrder
  have hr : r ≤ xs.length := (normalized_floor_feasible d m xs hd hn).2
  have hlen : sorted.length = xs.length := by simp [sorted, es, entries]
  have hrem : ∀ rem ∈ (sorted.take r).map Entry.remainder, rem ≤ d := by
    intro rem hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    have hs : e ∈ sorted := List.mem_of_mem_take he
    have he' : e ∈ es := (List.mergeSort_perm es remainderOrder).mem_iff.mp hs
    have hm' : e.remainder ∈ es.map Entry.remainder := List.mem_map.mpr ⟨e, he', rfl⟩
    rw [entries_remainders] at hm'
    obtain ⟨n, _, heq⟩ := List.mem_map.mp hm'
    rw [← heq]
    exact Nat.le_of_lt (Nat.mod_lt (m * n) hd)
  have h := sum_sub_from_constant d ((sorted.take r).map Entry.remainder) hrem
  simpa [List.length_take, hlen, Nat.min_eq_left hr] using h

/-- An unbumped quotient lies below the original mass by its scaled remainder. -/
theorem floor_error_exact (d m n : Nat) (hd : 0 < d) (hm : 0 < m) :
    (n : ℚ) / d - ((m * n / d : Nat) : ℚ) / m =
      ((m * n % d : Nat) : ℚ) / ((d : ℚ) * m) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have he : (d : ℚ) * ((m * n / d : Nat) : ℚ) +
      ((m * n % d : Nat) : ℚ) = (m : ℚ) * n := by
    exact_mod_cast Nat.div_add_mod (m * n) d
  field_simp
  nlinarith

/-- A bumped quotient lies above the original mass by the complementary
remainder, in the same rational units used by `totalVariation`. -/
theorem bumped_error_exact (d m n : Nat) (hd : 0 < d) (hm : 0 < m) :
    (((m * n / d : Nat) : ℚ) + 1) / m - (n : ℚ) / d =
      ((d - m * n % d : Nat) : ℚ) / ((d : ℚ) * m) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hrem : m * n % d ≤ d := Nat.le_of_lt (Nat.mod_lt (m * n) hd)
  have he : (d : ℚ) * ((m * n / d : Nat) : ℚ) +
      ((m * n % d : Nat) : ℚ) = (m : ℚ) * n := by
    exact_mod_cast Nat.div_add_mod (m * n) d
  rw [Nat.cast_sub hrem]
  field_simp
  nlinarith

/-- The sum of positive errors in the bumped prefix satisfies the paper's
sharp rational bound. This statement refers to the concrete selected prefix. -/
theorem bumped_prefix_error_bound (d m : Nat) (xs : List Nat)
    (hd : 0 < d) (hm : 0 < m) (hk : 0 < xs.length) (hn : xs.sum = d) :
    let es := entries d m xs
    let r := m - (es.map Entry.floor).sum
    let sorted := es.mergeSort remainderOrder
    ((((sorted.take r).map Entry.remainder).map (fun rem => d - rem)).sum : ℚ) /
        ((d : ℚ) * m) ≤
      ((xs.length * xs.length / 4 : Nat) : ℚ) / ((xs.length : ℚ) * m) := by
  let es := entries d m xs
  let r := m - (es.map Entry.floor).sum
  let sorted := es.mergeSort remainderOrder
  let p := (((sorted.take r).map Entry.remainder).map (fun rem => d - rem)).sum
  have hp : p = r * d - ((sorted.take r).map Entry.remainder).sum :=
    bumped_prefix_error_identity d m xs hd hn
  have hi : xs.length * p ≤ (xs.length * xs.length / 4) * d := by
    rw [hp]
    exact sorted_prefix_sharp_budget d m xs hd hn
  have hq : (xs.length : ℚ) * (p : ℚ) ≤
      ((xs.length * xs.length / 4 : Nat) : ℚ) * d := by exact_mod_cast hi
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hkq : (0 : ℚ) < xs.length := by exact_mod_cast hk
  change (p : ℚ) / ((d : ℚ) * m) ≤
    ((xs.length * xs.length / 4 : Nat) : ℚ) / ((xs.length : ℚ) * m)
  apply (div_le_div_iff₀ (mul_pos hdq hmq) (mul_pos hkq hmq)).2
  nlinarith

/-- The concrete output is a list of the requested length and total mass. -/
theorem largestRemainder_composition (d m : Nat) (xs : List Nat)
    (hd : 0 < d) (hn : xs.sum = d) :
    (largestRemainder d m xs).length = xs.length ∧
      (largestRemainder d m xs).sum = m := by
  exact ⟨largestRemainder_length d m xs, largestRemainder_sum_normalized d m xs hd hn⟩

#print axioms bumped_prefix_error_bound
#print axioms largestRemainder_sum_normalized
#print axioms floor_error_exact
#print axioms bumped_error_exact
#print axioms bumped_prefix_error_identity
#print axioms sorted_prefix_sharp_budget
#print axioms sorted_prefix_remainder_bound
end TaskMemManuscript.SimplexQuantization
