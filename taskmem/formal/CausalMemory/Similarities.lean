import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-! A separated family of state maps, with lists ordered from newest to oldest. -/
namespace CausalMemory.Similarities

variable {Event X : Type*} [PseudoMetricSpace X]

/-- Apply a newest-first history to an initial state. -/
def applyHistory (F : Event → X → X) : List Event → X → X
  | [], x => x
  | e :: h, x => F e (applyHistory F h x)

/-- The exact state reached by a newest-first history. -/
def state (F : Event → X → X) (initial : X) (h : List Event) : X :=
  applyHistory F h initial

/-- Accuracy holds at every permitted age, including the initial state. -/
def Accurate {M : Type*} (F : Event → X → X) (initial : X) (ε : ℝ) (D : ℕ)
    (encode : List Event → M) (read : M → ℕ → X) : Prop :=
  ∀ h j, j ≤ D → j ≤ h.length → dist (read (encode h) j) (state F initial (h.drop j)) ≤ ε

private theorem close_of_same_state {M : Type*} {F : Event → X → X} {initial : X}
    {ε : ℝ} {D : ℕ} {encode : List Event → M} {read : M → ℕ → X}
    (accuracy : Accurate F initial ε D encode read) (h h' : List Event) (j : ℕ)
    (hj : j ≤ D) (hjh : j ≤ h.length) (hjh' : j ≤ h'.length)
    (same : encode h = encode h') :
    dist (state F initial (h.drop j)) (state F initial (h'.drop j)) ≤ 2 * ε := by
  have h₁ := accuracy h j hj hjh
  have h₂ := accuracy h' j hj hjh'
  rw [same] at h₁
  calc
    _ ≤ dist (state F initial (h.drop j)) (read (encode h') j) +
        dist (read (encode h') j) (state F initial (h'.drop j)) := dist_triangle _ _ _
    _ ≤ 2 * ε := by rw [dist_comm (state F initial (h.drop j))]; linarith

private theorem take_eq_of_drop_heads {α : Type*} (n : ℕ) (l l' : List α)
    (same : ∀ j < n, (l.drop j).head? = (l'.drop j).head?) : l.take n = l'.take n := by
  induction n generalizing l l' with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil =>
      cases l' with
      | nil => rfl
      | cons a l' => have := same 0 (by omega); simp at this
    | cons a l =>
      cases l' with
      | nil => have := same 0 (by omega); simp at this
      | cons a' l' =>
        have heq : a = a' := by simpa using same 0 (by omega)
        subst a'
        simp only [List.take_succ_cons]
        congr 1
        apply ih
        intro j hj
        have hj' := same (j + 1) (by omega)
        simpa [List.drop_succ_cons] using hj'

private theorem prefix_eq_of_same_state {M : Type*} {F : Event → X → X} {initial : X}
    {ε Δ : ℝ} {D : ℕ} {encode : List Event → M} {read : M → ℕ → X}
    (branch : ∀ e e', e ≠ e' → ∀ x y, Δ ≤ dist (F e x) (F e' y))
    (gap : 2 * ε < Δ) (accuracy : Accurate F initial ε D encode read)
    (h h' : List Event) (hh : D ≤ h.length) (hh' : D ≤ h'.length)
    (same : encode h = encode h') : h.take D = h'.take D := by
  classical
  apply take_eq_of_drop_heads
  intro j hj
  have hl : 0 < (h.drop j).length := by simp; omega
  have hl' : 0 < (h'.drop j).length := by simp; omega
  have hc := close_of_same_state accuracy h h' j (by omega) (by omega) (by omega) same
  cases hd : h.drop j with
  | nil => simp [hd] at hl
  | cons b t =>
    cases hd' : h'.drop j with
    | nil => simp [hd'] at hl'
    | cons b' t' =>
      rw [hd, hd'] at hc
      have hb : b = b' := by
        by_contra hne
        have hsep := branch b b' hne (state F initial t) (state F initial t')
        simp only [state, applyHistory] at hc
        change Δ ≤ dist (F b (applyHistory F t initial)) (F b' (applyHistory F t' initial)) at hsep
        linarith
      simp [hb]

/-- A differing equal-length word contains a most-recent differing symbol;
its branch separation survives the common newer symbols. -/
private theorem word_separation {F : Event → X → X} {initial : X} {a Δ : ℝ}
    (apos : 0 < a)
    (branch : ∀ e e', e ≠ e' → ∀ x y, Δ ≤ dist (F e x) (F e' y))
    (lower : ∀ e x y, a * dist x y ≤ dist (F e x) (F e y))
    (h h' : List Event) (hlen : h.length = h'.length) (hne : h ≠ h') :
    ∃ t < h.length, Δ * a ^ t ≤ dist (state F initial h) (state F initial h') := by
  classical
  induction h generalizing h' with
  | nil =>
    cases h' with
    | nil => exact False.elim (hne rfl)
    | cons e h' => simp at hlen
  | cons e h ih =>
    cases h' with
    | nil => simp at hlen
    | cons e' h' =>
      have hlen' : h.length = h'.length := by simpa using hlen
      by_cases he : e = e'
      · subst e'
        have ht : h ≠ h' := by intro eq; apply hne; simp [eq]
        obtain ⟨t, htlen, htsep⟩ := ih h' hlen' ht
        refine ⟨t + 1, by simp; omega, ?_⟩
        have hm := mul_le_mul_of_nonneg_left htsep (le_of_lt apos)
        have hl := lower e (state F initial h) (state F initial h')
        simp only [state] at hm
        simp only [state, applyHistory] at hl ⊢
        rw [pow_succ]
        nlinarith
      · refine ⟨0, by simp, ?_⟩
        have hb := branch e e' he (state F initial h) (state F initial h')
        simpa [state, applyHistory] using hb

/-- The family requires at least `|Event|^(D+k)` distinct memory states whenever
`2ε < Δ a^(k-1)`. This lower bound applies even to a noncausal encoder. -/
theorem cardinal_lower_bound {M : Type*} [Fintype Event] [Fintype M]
    (F : Event → X → X) (initial : X) {a Δ ε : ℝ} {D k : ℕ}
    (apos : 0 < a) (aone : a ≤ 1) (Δpos : 0 < Δ)
    (branch : ∀ e e', e ≠ e' → ∀ x y, Δ ≤ dist (F e x) (F e' y))
    (lower : ∀ e x y, a * dist x y ≤ dist (F e x) (F e y))
    (precision : 2 * ε < Δ * a ^ (k - 1))
    (encode : List Event → M) (read : M → ℕ → X)
    (accuracy : Accurate F initial ε D encode read) :
    Fintype.card Event ^ (D + k) ≤ Fintype.card M := by
  classical
  have gap : 2 * ε < Δ := by
    have hp := pow_le_one₀ (le_of_lt apos) aone (n := k - 1)
    nlinarith
  let history (x : (Fin D → Event) × (Fin k → Event)) : List Event :=
    List.ofFn x.1 ++ List.ofFn x.2
  have history_len (x : (Fin D → Event) × (Fin k → Event)) :
      D ≤ (history x).length := by simp [history]
  have inject : Function.Injective (fun x => encode (history x)) := by
    intro x y same
    have pref := prefix_eq_of_same_state branch gap accuracy (history x) (history y)
      (history_len x) (history_len y) same
    have first : x.1 = y.1 := by
      apply List.ofFn_injective
      simpa [history] using pref
    have hc := close_of_same_state accuracy (history x) (history y) D le_rfl
      (history_len x) (history_len y) same
    have second : x.2 = y.2 := by
      by_contra hne
      have hlist : List.ofFn x.2 ≠ List.ofFn y.2 := fun heq => hne (List.ofFn_injective heq)
      obtain ⟨t, ht, hs⟩ := word_separation apos branch lower (List.ofFn x.2)
        (List.ofFn y.2) (by simp) hlist
      simp only [List.length_ofFn] at ht
      have hp := pow_le_pow_of_le_one (le_of_lt apos) aone (show t ≤ k - 1 by omega)
      have hm := mul_le_mul_of_nonneg_left hp (le_of_lt Δpos)
      have hc' : dist (state F initial (List.ofFn x.2))
          (state F initial (List.ofFn y.2)) ≤ 2 * ε := by simpa [history] using hc
      linarith
    exact Prod.ext first second
  have bound := Fintype.card_le_of_injective (fun x => encode (history x)) inject
  simpa [pow_add] using bound

/-- A bounded history retains its actual length during initialization. -/
abbrev Register (Event : Type*) (n : ℕ) := {h : List Event // h.length ≤ n}

private def indexedHistory {Event : Type*} {n : ℕ} (h : Register Event n) :
    Σ j : Fin (n + 1), Fin j.val → Event :=
  ⟨⟨h.val.length, by have := h.property; omega⟩, h.val.get⟩

private theorem indexedHistory_injective {Event : Type*} {n : ℕ} :
    Function.Injective (indexedHistory : Register Event n → _) := by
  intro h h' same
  apply Subtype.ext
  have heq := congrArg (fun (x : Σ j : Fin (n + 1), Fin j.val → Event) =>
    List.ofFn x.2) same
  simpa [indexedHistory] using heq

private theorem indexedHistory_surjective {Event : Type*} {n : ℕ} :
    Function.Surjective (indexedHistory : Register Event n → _) := by
  rintro ⟨⟨j, hj⟩, f⟩
  refine ⟨⟨List.ofFn f, by simp; omega⟩, ?_⟩
  simp [indexedHistory]
  have heq := (List.equivSigmaTuple (α := Event)).right_inv ⟨j, f⟩
  exact (Sigma.mk.inj_iff.mp heq).2

noncomputable instance registerFintype [Fintype Event] (n : ℕ) : Fintype (Register Event n) :=
  Fintype.ofInjective indexedHistory indexedHistory_injective

/-- Counting all short initial histories adds a geometric sum, not an extra
sentinel choice at every position. -/
theorem register_card_le [Fintype Event] (n : ℕ) :
    Fintype.card (Register Event n) ≤
      ∑ j : Fin (n + 1), Fintype.card Event ^ j.val := by
  have bound := Fintype.card_le_of_injective
    (indexedHistory : Register Event n → (Σ j : Fin (n + 1), Fin j.val → Event))
    indexedHistory_injective
  simpa using bound

theorem register_card [Fintype Event] (n : ℕ) :
    Fintype.card (Register Event n) =
      ∑ j : Fin (n + 1), Fintype.card Event ^ j.val := by
  apply le_antisymm (register_card_le n)
  have bound := Fintype.card_le_of_surjective
    (indexedHistory : Register Event n → (Σ j : Fin (n + 1), Fin j.val → Event))
    indexedHistory_surjective
  simpa using bound

def remember (n : ℕ) (h : List Event) : Register Event n :=
  ⟨h.take n, List.length_take_le n h⟩

def registerInitial (n : ℕ) : Register Event n := remember n []

def registerStep {n : ℕ} (e : Event) (s : Register Event n) : Register Event n :=
  remember n (e :: s.val)

/-- Register updates are fixed and causal, including during initialization. -/
theorem remember_is_causal (n : ℕ) (h : List Event) :
    h.foldr registerStep (registerInitial n) = remember n h := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    simp only [List.foldr_cons, ih]
    apply Subtype.ext
    cases n with
    | zero => rfl
    | succ n => simp [registerStep, remember, List.take_take]

def registerRead (F : Event → X → X) (initial : X) (k : ℕ)
    {n : ℕ} (s : Register Event n) (j : ℕ) : X :=
  state F initial ((s.val.drop j).take k)

private theorem truncated_error {F : Event → X → X} {initial : X} {b R : ℝ}
    (b0 : 0 ≤ b) (diameter : ∀ x y : X, dist x y ≤ R)
    (upper : ∀ e x y, dist (F e x) (F e y) ≤ b * dist x y)
    (k : ℕ) (h : List Event) :
    dist (state F initial (h.take k)) (state F initial h) ≤ R * b ^ k := by
  have R0 : 0 ≤ R := (dist_nonneg : 0 ≤ dist initial initial).trans (diameter _ _)
  induction k generalizing h with
  | zero => simpa [state, applyHistory] using diameter initial (state F initial h)
  | succ k ih =>
    cases h with
    | nil => simp [state, applyHistory, mul_nonneg R0 (pow_nonneg b0 _)]
    | cons e h =>
      have hu := upper e (state F initial (h.take k)) (state F initial h)
      have hi := mul_le_mul_of_nonneg_left (ih h) b0
      simp only [List.take_succ_cons, state, applyHistory] at hu ⊢
      simp only [state] at hi
      rw [pow_succ]
      nlinarith

/-- The newest `D+k` events give a causal finite-state decoder with error
at most `R b^k`, including before the register fills. -/
theorem register_accurate (F : Event → X → X) (initial : X) {b R ε : ℝ} (D k : ℕ)
    (b0 : 0 ≤ b) (diameter : ∀ x y : X, dist x y ≤ R)
    (upper : ∀ e x y, dist (F e x) (F e y) ≤ b * dist x y)
    (precision : R * b ^ k ≤ ε) :
    Accurate F initial ε D
      (List.foldr registerStep (registerInitial (D + k))) (registerRead F initial k) := by
  intro h j hj _
  rw [remember_is_causal]
  have heq : ((h.take (D + k)).drop j).take k = (h.drop j).take k := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega : k ≤ D + k - j)]
  change dist (state F initial (((h.take (D + k)).drop j).take k))
    (state F initial (h.drop j)) ≤ ε
  rw [heq]
  exact (truncated_error b0 diameter upper k (h.drop j)).trans precision

/-- Two-sided finite capacity bounds for maps with distinct lower and upper
contraction factors. The register count includes every shorter initial history. -/
theorem two_rate_bounds {M : Type*} [Fintype Event] [Fintype M]
    (F : Event → X → X) (initial : X) {a b Δ R ε : ℝ} (D kl ku : ℕ)
    (apos : 0 < a) (ab : a ≤ b) (blt : b < 1) (Δpos : 0 < Δ)
    (branch : ∀ e e', e ≠ e' → ∀ x y, Δ ≤ dist (F e x) (F e' y))
    (lower : ∀ e x y, a * dist x y ≤ dist (F e x) (F e y))
    (upper : ∀ e x y, dist (F e x) (F e y) ≤ b * dist x y)
    (diameter : ∀ x y : X, dist x y ≤ R)
    (lower_precision : 2 * ε < Δ * a ^ (kl - 1))
    (upper_precision : R * b ^ ku ≤ ε)
    (encode : List Event → M) (read : M → ℕ → X)
    (accuracy : Accurate F initial ε D encode read) :
    Fintype.card Event ^ (D + kl) ≤ Fintype.card M ∧
      Accurate F initial ε D
        (List.foldr registerStep (registerInitial (D + ku))) (registerRead F initial ku) ∧
      Fintype.card (Register Event (D + ku)) =
        ∑ j : Fin (D + ku + 1), Fintype.card Event ^ j.val := by
  have aone : a ≤ 1 := by linarith
  have b0 : 0 ≤ b := by linarith
  exact ⟨cardinal_lower_bound F initial apos aone Δpos branch lower lower_precision
    encode read accuracy, register_accurate F initial D ku b0 diameter upper upper_precision,
    register_card (D + ku)⟩

end CausalMemory.Similarities
