import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! Scalar centered merge and an interval enclosure model. The arithmetic is
rational-valued; directed rounding is an explicit primitive contract, not an IEEE
implementation or a proof about the separately maintained Python program. -/
namespace TaskMemManuscript.CenteredMoments

structure Moment where
  weight : ℚ
  center : ℚ
  m2 : ℚ

/-- CGL merge for one coordinate; independent coordinate contributions add. -/
def merge (a b : Moment) : Moment :=
  ⟨a.weight + b.weight,
   (a.weight * a.center + b.weight * b.center) / (a.weight + b.weight),
   a.m2 + b.m2 + (a.weight * b.weight / (a.weight + b.weight)) *
     (a.center - b.center)^2⟩

/-- Parallel-axis identity for two weighted centers, with their internal
centered sums already accounted for. -/
theorem parallel_axis (a b : Moment) (ha : 0 < a.weight) (hb : 0 < b.weight) :
    a.m2 + b.m2 + a.weight * (a.center - (merge a b).center)^2 +
        b.weight * (b.center - (merge a b).center)^2 = (merge a b).m2 := by
  have h : a.weight + b.weight ≠ 0 := ne_of_gt (add_pos ha hb)
  simp only [merge]
  field_simp
  ring

/-- A weighted center lies in the hull of the two input centers. -/
theorem center_hull (a b : Moment) (ha : 0 < a.weight) (hb : 0 < b.weight) :
    min a.center b.center ≤ (merge a b).center ∧
      (merge a b).center ≤ max a.center b.center := by
  have ht : 0 < a.weight + b.weight := add_pos ha hb
  simp only [merge]
  constructor
  · rw [le_div_iff₀ ht]
    have h₁ := min_le_left a.center b.center
    have h₂ := min_le_right a.center b.center
    nlinarith [mul_nonneg (le_of_lt ha) (sub_nonneg.mpr h₁),
      mul_nonneg (le_of_lt hb) (sub_nonneg.mpr h₂)]
  · rw [div_le_iff₀ ht]
    have h₁ := le_max_left a.center b.center
    have h₂ := le_max_right a.center b.center
    nlinarith [mul_nonneg (le_of_lt ha) (sub_nonneg.mpr h₁),
      mul_nonneg (le_of_lt hb) (sub_nonneg.mpr h₂)]

/-- One directed rounding step: the bounds enclose the exact input. -/
structure Directed where
  down : ℚ → ℚ
  up : ℚ → ℚ
  down_le : ∀ x, down x ≤ x
  le_up : ∀ x, x ≤ up x

structure Interval where
  lo : ℚ
  hi : ℚ

def contains (i : Interval) (x : ℚ) : Prop := i.lo ≤ x ∧ x ≤ i.hi

def add (r : Directed) (a b : Interval) : Interval :=
  ⟨r.down (a.lo + b.lo), r.up (a.hi + b.hi)⟩

theorem add_encloses (r : Directed) (a b : Interval) (x y : ℚ)
    (hx : contains a x) (hy : contains b y) : contains (add r a b) (x+y) := by
  constructor <;> simp only [add]
  · linarith [hx.1, hy.1, r.down_le (a.lo + b.lo)]
  · linarith [hx.2, hy.2, r.le_up (a.hi + b.hi)]

/-- Nonnegative product enclosure, including exact and underflowed zero. -/
def mulNonneg (r : Directed) (a b : Interval) : Interval :=
  ⟨max 0 (r.down (a.lo*b.lo)), r.up (a.hi*b.hi)⟩

theorem mul_nonneg_encloses (r : Directed) (a b : Interval) (x y : ℚ)
    (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo)
    (hx : contains a x) (hy : contains b y) :
    contains (mulNonneg r a b) (x*y) := by
  have hx0 : 0 ≤ x := le_trans ha hx.1
  have hy0 : 0 ≤ y := le_trans hb hy.1
  have hlo : a.lo*b.lo ≤ x*y := mul_le_mul hx.1 hy.1 hb hx0
  have hhi : x*y ≤ a.hi*b.hi := mul_le_mul hx.2 hy.2 hy0 (le_trans hx0 hx.2)
  constructor <;> simp only [mulNonneg]
  · exact max_le (mul_nonneg hx0 hy0) (le_trans (r.down_le _) hlo)
  · exact le_trans hhi (r.le_up _)

/-- An executable upper-bound computation given a nonnegative bound on the
harmonic weight and on the absolute difference of the two centers. -/
def momentUpper (r : Directed) (mA mB h d : ℚ) : ℚ :=
  r.up (r.up (mA + mB) + r.up (h * r.up (d*d)))

theorem moment_upper_encloses (r : Directed) (a b : Moment) (mA mB h d : ℚ)
    (ha : 0 < a.weight) (hb : 0 < b.weight)
    (hmA : a.m2 ≤ mA) (hmB : b.m2 ≤ mB)
    (hh : a.weight * b.weight / (a.weight + b.weight) ≤ h)
    (hd : |a.center - b.center| ≤ d) :
    (merge a b).m2 ≤ momentUpper r mA mB h d := by
  have hw : 0 ≤ a.weight * b.weight / (a.weight + b.weight) :=
    div_nonneg (mul_nonneg (le_of_lt ha) (le_of_lt hb)) (le_of_lt (add_pos ha hb))
  have hd0 : 0 ≤ d := le_trans (abs_nonneg _) hd
  have hs : (a.center - b.center)^2 ≤ d*d := by
    have h := sq_le_sq₀ (abs_nonneg (a.center - b.center)) hd0
    have h' := h.mpr hd
    simpa [sq_abs, pow_two] using h'
  have hh0 : 0 ≤ h := le_trans hw hh
  have hs0 : 0 ≤ r.up (d*d) := le_trans (mul_nonneg hd0 hd0) (r.le_up _)
  have hc : (a.weight * b.weight / (a.weight + b.weight)) * (a.center - b.center)^2 ≤
      h * r.up (d*d) :=
    mul_le_mul hh (le_trans hs (r.le_up _)) (sq_nonneg _) hh0
  simp only [merge, momentUpper]
  linarith [r.le_up (mA + mB), r.le_up (h * r.up (d*d)),
    r.le_up (r.up (mA + mB) + r.up (h * r.up (d*d)))]

/-- A safe (possibly wide) centroid interval requiring no division. -/
def hull (a b : Interval) : Interval := ⟨min a.lo b.lo, max a.hi b.hi⟩

theorem merge_center_encloses (a b : Moment) (ia ib : Interval)
    (ha : 0 < a.weight) (hb : 0 < b.weight)
    (hca : contains ia a.center) (hcb : contains ib b.center) :
    contains (hull ia ib) (merge a b).center := by
  have hh := center_hull a b ha hb
  constructor
  · change min ia.lo ib.lo ≤ _
    exact le_trans (le_min (le_trans (min_le_left _ _) hca.1)
      (le_trans (min_le_right _ _) hcb.1)) hh.1
  · change _ ≤ max ia.hi ib.hi
    exact le_trans hh.2 (max_le (le_trans hca.2 (le_max_left _ _))
      (le_trans hcb.2 (le_max_right _ _)))

/-- Harmonic weight is monotone in both positive masses. -/
theorem harmonic_monotone (a b A B : ℚ) (ha : 0 < a) (hb : 0 < b)
    (hA : a ≤ A) (hB : b ≤ B) : a*b/(a+b) ≤ A*B/(A+B) := by
  have hAp : 0 < A := lt_of_lt_of_le ha hA
  have hBp : 0 < B := lt_of_lt_of_le hb hB
  apply (div_le_div_iff₀ (add_pos ha hb) (add_pos hAp hBp)).2
  have h1 := mul_nonneg (sub_nonneg.mpr hA) (le_of_lt hb)
  have h2 := mul_nonneg (sub_nonneg.mpr hB) (le_of_lt ha)
  have h3 := mul_nonneg h1 (le_of_lt hBp)
  have h4 := mul_nonneg h2 (le_of_lt hAp)
  nlinarith

/-- The overflow-free harmonic calculation is conservative when the rounded
ratio and denominator are lower bounds and the final division rounds up. -/
theorem harmonic_lower_denominator (r : Directed) (s t ratio den : ℚ)
    (hs : 0 < s) (ht : 0 < t) (hr : ratio ≤ s/t)
    (hd : den ≤ 1+ratio) (hdpos : 0 < den) :
    s*t/(s+t) ≤ r.up (s/den) := by
  apply le_trans _ (r.le_up (s/den))
  apply (div_le_div_iff₀ (add_pos hs ht) hdpos).2
  have hratio : ratio*t ≤ s := (le_div_iff₀ ht).mp hr
  have hden : den*t ≤ t+ratio*t := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (le_of_lt ht)]
  have hnonneg : 0 ≤ s := le_of_lt hs
  nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hratio),
    mul_nonneg hnonneg (sub_nonneg.mpr hden)]

structure Bounds where
  weight : Interval
  center : Interval
  m2Hi : ℚ

def encloses (bounds : Bounds) (value : Moment) : Prop :=
  contains bounds.weight value.weight ∧ contains bounds.center value.center ∧
    value.m2 ≤ bounds.m2Hi

/-- Hull-centered interval merge. The caller supplies a harmonic upper bound
and an absolute centroid-distance upper bound. -/
def mergeBounds (r : Directed) (a b : Bounds) (h d : ℚ) : Bounds :=
  ⟨add r a.weight b.weight, hull a.center b.center,
    momentUpper r a.m2Hi b.m2Hi h d⟩

theorem merge_bounds_encloses (r : Directed) (a b : Moment) (ia ib : Bounds)
    (h d : ℚ) (ha : 0 < a.weight) (hb : 0 < b.weight)
    (hia : encloses ia a) (hib : encloses ib b)
    (hh : a.weight*b.weight/(a.weight+b.weight) ≤ h)
    (hd : |a.center-b.center| ≤ d) :
    encloses (mergeBounds r ia ib h d) (merge a b) := by
  refine ⟨?_, ?_, ?_⟩
  · exact add_encloses r ia.weight ib.weight a.weight b.weight hia.1 hib.1
  · exact merge_center_encloses a b ia.center ib.center ha hb hia.2.1 hib.2.1
  · exact moment_upper_encloses r a b ia.m2Hi ib.m2Hi h d ha hb hia.2.2 hib.2.2 hh hd

#print axioms merge_bounds_encloses

#print axioms harmonic_lower_denominator

#print axioms merge_center_encloses
#print axioms harmonic_monotone

#print axioms moment_upper_encloses

#print axioms parallel_axis
#print axioms center_hull
#print axioms add_encloses
#print axioms mul_nonneg_encloses
end TaskMemManuscript.CenteredMoments
