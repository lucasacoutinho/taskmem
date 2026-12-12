import TaskMemManuscript.BinaryStrideCount

namespace TaskMemManuscript.FullPairFibers
open Function CausalMemory.Binary TaskMemManuscript.BinaryStrideCount

/-- A height-two orbit forces one of the first two fibers to contain two states. -/
theorem height_two_iterate_split {A M : Type*} (label : M → A) (F : M → M) (S : A → A)
    (L : ℕ) (hL : 2 ≤ L) (sq : ∀ s, label ((F^[L]) s) = S (label s))
    (z u v : A) (hz : S z = z) (hu : S u = z) (hv : S v = u)
    (hne : u ≠ z) (fixed : ∀ x, S x = x → x = z)
    (fiber : ∀ x, S x = z → x = z ∨ x = u)
    (sz su sv : M) (lz : label sz = z) (lu : label su = u) (lv : label sv = v) :
    (∃ a b, label a = z ∧ label b = z ∧ a ≠ b) ∨
    (∃ a b, label a = u ∧ label b = u ∧ a ≠ b) := by
  classical
  by_contra h
  push Not at h
  have single_z : ∀ a b, label a = z → label b = z → a = b := by
    intro a b ha hb
    exact h.1 a b ha hb
  have single_u : ∀ a b, label a = u → label b = u → a = b := by
    intro a b ha hb
    exact h.2 a b ha hb
  have comm (s : M) : (F^[L]) (F s) = F ((F^[L]) s) :=
    Function.iterate_succ_apply' F L s
  have zz : (F^[L]) sz = sz := single_z _ _ (by rw [sq, lz, hz]) lz
  have fz : F sz = sz := by
    have hfix : S (label (F sz)) = label (F sz) := by
      rw [← sq, comm, zz]
    exact single_z _ _ (fixed _ hfix) lz
  have uz : (F^[L]) su = sz := single_z _ _ (by rw [sq, lu, hu]) lz
  have fu : F su = sz := by
    have pre : S (label (F su)) = z := by rw [← sq, comm, uz, fz, lz]
    rcases fiber _ pre with hlabel | hlabel
    · exact single_z _ _ hlabel lz
    · have eq : F su = su := single_u _ _ hlabel lu
      have : su = sz := by rwa [Function.iterate_fixed eq] at uz
      exact False.elim (hne (lu.symm.trans ((congrArg label this).trans lz)))
  have vu : (F^[L]) sv = su := single_u _ _ (by rw [sq, lv, hv]) lu
  have pre : S (label (F sv)) = z := by rw [← sq, comm, vu, fu, lz]
  have drop (h : F (F sv) = sz) : su = sz := by
    rw [← vu, show L = (L-2)+2 by omega, Function.iterate_add_apply]
    change (F^[L-2]) (F (F sv)) = sz
    rw [h, Function.iterate_fixed fz]
  rcases fiber _ pre with hlabel | hlabel
  · have fs : F sv = sz := single_z _ _ hlabel lz
    have : su = sz := drop (by rw [fs, fz])
    exact hne (lu.symm.trans ((congrArg label this).trans lz))
  · have fs : F sv = su := single_u _ _ hlabel lu
    have : su = sz := drop (by rw [fs, fu])
    exact hne (lu.symm.trans ((congrArg label this).trans lz))

theorem height_two_split {A M : Type*} (label : M → A) (F : M → M) (S : A → A)
    (sq : ∀ s, label (F (F s)) = S (label s))
    (z u v : A) (hz : S z = z) (hu : S u = z) (hv : S v = u)
    (hne : u ≠ z) (fixed : ∀ x, S x = x → x = z)
    (fiber : ∀ x, S x = z → x = z ∨ x = u)
    (sz su sv : M) (lz : label sz = z) (lu : label su = u) (lv : label sv = v) :
    (∃ a b, label a = z ∧ label b = z ∧ a ≠ b) ∨
    (∃ a b, label a = u ∧ label b = u ∧ a ≠ b) :=
  height_two_iterate_split label F S 2 (by decide) sq z u v hz hu hv hne fixed fiber sz su sv lz lu lv

/-- Two distinct split fibers add two states to any surjective finite labeling. -/
theorem card_two_split {A M : Type*} [Fintype A] [Fintype M]
    (label : M → A) (onto : Surjective label) (x y : A) (hxy : x ≠ y)
    (hx : ∃ a b, label a = x ∧ label b = x ∧ a ≠ b)
    (hy : ∃ a b, label a = y ∧ label b = y ∧ a ≠ b) :
    Fintype.card A + 2 ≤ Fintype.card M := by
  classical
  let e : A → M := fun a => Classical.choose (onto a)
  have he (a : A) : label (e a) = a := Classical.choose_spec (onto a)
  have inj : Injective e := by
    intro a b h
    exact (he a).symm.trans ((congrArg label h).trans (he b))
  let P : Finset M := Finset.univ.image e
  have outside (a : A) (ha : ∃ s t, label s = a ∧ label t = a ∧ s ≠ t) :
      ∃ s, label s = a ∧ s ∉ P := by
    obtain ⟨s, t, hs, ht, hst⟩ := ha
    have absent (s : M) (hs : label s = a) (hne : s ≠ e a) : s ∉ P := by
      intro hm
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hm
      have : b = a := (he b).symm.trans (hb ▸ hs)
      subst b
      exact hne hb.symm
    by_cases h : s = e a
    · exact ⟨t, ht, absent t ht (by intro ht'; exact hst (h.trans ht'.symm))⟩
    · exact ⟨s, hs, absent s hs h⟩
  obtain ⟨s, hs, hsP⟩ := outside x hx
  obtain ⟨t, ht, htP⟩ := outside y hy
  have hst : s ≠ t := by
    intro h
    exact hxy (hs.symm.trans ((congrArg label h).trans ht))
  have sub : insert s (insert t P) ⊆ Finset.univ := Finset.subset_univ _
  have hc := Finset.card_le_card sub
  have hs' : s ∉ insert t P := by simp [hst, hsP]
  rw [Finset.card_insert_of_notMem hs', Finset.card_insert_of_notMem htP,
    Finset.card_image_of_injective _ inj] at hc
  simp only [Finset.card_univ] at hc
  omega

def flipBits {n : ℕ} (x : Bits n) : Bits n := fun i => !x i

theorem flip_shift {n : ℕ} (b : Bool) (x : Bits n) :
    flipBits (shift b x) = shift (!b) (flipBits x) := by
  funext ⟨i, hi⟩
  cases i <;> simp [flipBits, shift]

theorem flip_involution {n : ℕ} (x : Bits n) : flipBits (flipBits x) = x := by
  funext i
  simp [flipBits]

theorem false_iterate_split {k : ℕ} {M : Type*} (label : M → Bits (k+2))
    (onto : Surjective label) (F : M → M)
    (L : ℕ) (hL : 2 ≤ L) (sq : ∀ s, label ((F^[L]) s) = shift false (label s)) :
    ∃ x, (x = zeroBits (k+2) ∨ x = oneBit (k+2) (k+1)) ∧
      ∃ a b, label a = x ∧ label b = x ∧ a ≠ b := by
  obtain ⟨sz, hz⟩ := onto (zeroBits (k+2))
  obtain ⟨su, hu⟩ := onto (oneBit (k+2) (k+1))
  obtain ⟨sv, hv⟩ := onto (oneBit (k+2) k)
  have h := height_two_iterate_split label F (shift false) L hL sq
    (zeroBits (k+2)) (oneBit (k+2) (k+1)) (oneBit (k+2) k)
    (zero_fixed _) (shift_last (k+1)) (height_two k).1
    (last_ne_zero (k+1)) fixed_zero zero_fiber sz su sv hz hu hv
  rcases h with h | h
  · exact ⟨_, Or.inl rfl, h⟩
  · exact ⟨_, Or.inr rfl, h⟩

theorem false_split {k : ℕ} {M : Type*} (label : M → Bits (k+2))
    (onto : Surjective label) (F : M → M)
    (sq : ∀ s, label (F (F s)) = shift false (label s)) :
    ∃ x, (x = zeroBits (k+2) ∨ x = oneBit (k+2) (k+1)) ∧
      ∃ a b, label a = x ∧ label b = x ∧ a ≠ b :=
  false_iterate_split label onto F 2 (by decide) sq

theorem full_stride_lower {n : ℕ} {M : Type*} [Fintype M] (hn : 2 ≤ n)
    (label : M → Bits n) (onto : Surjective label) (F : Bool → M → M)
    (L : ℕ) (hL : 2 ≤ L) (sq : ∀ b s, label (((F b)^[L]) s) = shift b (label s)) :
    2^n + 2 ≤ Fintype.card M := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  obtain ⟨x, hx, xs⟩ := false_iterate_split label onto (F false) L hL (sq false)
  let inverted : M → Bits (k+2) := fun s => flipBits (label s)
  have inverted_onto : Surjective inverted := by
    intro a
    obtain ⟨s, hs⟩ := onto (flipBits a)
    refine ⟨s, ?_⟩
    change flipBits (label s) = a
    rw [hs, flip_involution]
  have inverted_sq : ∀ s, inverted (((F true)^[L]) s) = shift false (inverted s) := by
    intro s
    change flipBits (label (((F true)^[L]) s)) = shift false (flipBits (label s))
    rw [sq true, flip_shift]
    rfl
  obtain ⟨y, hy, ys⟩ := false_iterate_split inverted inverted_onto (F true) L hL inverted_sq
  have ys' : ∃ a b, label a = flipBits y ∧ label b = flipBits y ∧ a ≠ b := by
    obtain ⟨a, b, ha, hb, hab⟩ := ys
    refine ⟨a, b, ?_, ?_, hab⟩
    · have h := congrArg flipBits ha
      simpa [inverted, flip_involution] using h
    · have h := congrArg flipBits hb
      simpa [inverted, flip_involution] using h
  have ne : x ≠ flipBits y := by
    intro h
    have h0 := congrFun h (⟨0, by omega⟩ : Fin (k+2))
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp [hx, hy, zeroBits, oneBit, flipBits] at h0
  have bound := card_two_split label onto x (flipBits y) ne xs ys'
  simpa [Bits, Fintype.card_bool] using bound

theorem full_pair_lower {n : ℕ} {M : Type*} [Fintype M] (hn : 2 ≤ n)
    (label : M → Bits n) (onto : Surjective label) (F : Bool → M → M)
    (sq : ∀ b s, label (F b (F b s)) = shift b (label s)) :
    2^n + 2 ≤ Fintype.card M :=
  full_stride_lower hn label onto F 2 (by decide) sq

#print axioms full_stride_lower
#print axioms full_pair_lower
#print axioms height_two_split
#print axioms card_two_split
end TaskMemManuscript.FullPairFibers
