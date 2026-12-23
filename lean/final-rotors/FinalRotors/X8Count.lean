/-
The crossing lemma: the number of bonds that carry both changes, and the alternation of the lines of the two
families. `torusBasics` is a hypothesis.
-/
import FinalRotors.X8
import FinalRotors.C
import FinalRotors.J1Aux
import FinalRotors.X24a

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace X8

/-! ### Labels -/

/-- The sign of the flip in coordinate `i`. -/
def sg (k ℓ : Z2) (i : Fin 2) : ℤ := 2 * k i - 1 - 2 * ℓ i

lemma sg_sq {k ℓ : Z2} (hc : Compatible k ℓ) (i : Fin 2) : sg k ℓ i * sg k ℓ i = 1 := by
  unfold sg
  rcases hc i with h | h
  · rw [show 2 * k i - 1 - 2 * ℓ i = -1 by omega]; norm_num
  · rw [show 2 * k i - 1 - 2 * ℓ i = 1 by omega]; norm_num

lemma compat_flipK {k ℓ : Z2} (hc : Compatible k ℓ) (j : Fin 2) :
    Compatible (flipK k ℓ j) ℓ := by
  intro i
  unfold flipK
  by_cases h : i = j
  · subst h
    rw [Function.update_self]
    rcases hc i with h | h <;> omega
  · rw [Function.update_of_ne h]
    exact hc i

lemma compat_flipL {k ℓ : Z2} (hc : Compatible k ℓ) (j : Fin 2) :
    Compatible k (flipL k ℓ j) := by
  intro i
  unfold flipL
  by_cases h : i = j
  · subst h
    rw [Function.update_self]
    rcases hc i with h | h <;> omega
  · rw [Function.update_of_ne h]
    exact hc i

lemma flipL_sub (k ℓ : Z2) (h : Fin 2) : flipL k ℓ h - ℓ = sg k ℓ h • unitStep h := by
  funext a
  unfold flipL sg unitStep
  by_cases ha : a = h
  · subst ha
    simp only [Pi.sub_apply, Function.update_self, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul]
    ring
  · simp [Function.update_of_ne ha, Pi.single_eq_of_ne ha]

lemma sub_flipK (k ℓ : Z2) (j : Fin 2) : k - flipK k ℓ j = sg k ℓ j • unitStep j := by
  funext a
  unfold flipK sg unitStep
  by_cases ha : a = j
  · subst ha
    simp only [Pi.sub_apply, Function.update_self, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul]
    ring
  · simp [Function.update_of_ne ha, Pi.single_eq_of_ne ha]

lemma toC_sub' (x y : Z2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

lemma toC_zsmul' (n : ℤ) (x : Z2) : toC (n • x) = (n : ℂ) * toC x := by
  apply Complex.ext <;> simp [toC]

lemma re_unit (j h : Fin 2) :
    ((starRingEnd ℂ) (toC (unitStep h)) * toC (unitStep j)).re = if j = h then 1 else 0 := by
  fin_cases j <;> fin_cases h <;> simp [toC, unitStep]

/-! ### The two changes -/

section

variable {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k ℓ : Z2)

/-- The orientation at a pair of labels. -/
lemma eta_half {a b : Z2} (hc : Compatible a b) (i : Fin 2) (x : Z2) :
    T.E ζ a i x + T.al ζ b i x = 1 / 2 ∨ T.E ζ a i x + T.al ζ b i x = -(1 / 2) := by
  have e : T.E ζ a i x + T.al ζ b i x = T.E0 a i x + T.al0 b i x
      + constField ((toC b + hhalf - toC a) / (starRingEnd ℂ) (toC q)) i x := by
    have h : (toC b + hhalf - toC a) / (starRingEnd ℂ) (toC q)
        = (ζ - toC a) / (starRingEnd ℂ) (toC q)
          + (toC b + hhalf - ζ) / (starRingEnd ℂ) (toC q) := by ring
    rw [h, constField_add]
    unfold TorusFields.E TorusFields.al
    ring
  rw [e]
  exact T.half a b hc i x

lemma dE_eq (j : Fin 2) (i : Fin 2) (x : Z2) :
    dE T ζ k ℓ j i x = T.E0 (flipK k ℓ j) i x - T.E0 k i x
      + constField ((toC k - toC (flipK k ℓ j)) / (starRingEnd ℂ) (toC q)) i x := by
  unfold dE
  exact E_sub_E T ζ _ _ i x

lemma dAl_eq (h : Fin 2) (i : Fin 2) (x : Z2) :
    dAl T ζ k ℓ h i x = T.al0 (flipL k ℓ h) i x - T.al0 ℓ i x
      + constField ((toC (flipL k ℓ h) - toC ℓ) / (starRingEnd ℂ) (toC q)) i x := by
  have e : (toC (flipL k ℓ h) - toC ℓ) / (starRingEnd ℂ) (toC q)
      = (toC (flipL k ℓ h) + hhalf - ζ) / (starRingEnd ℂ) (toC q)
        - (toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q) := by ring
  rw [e, constField_sub]
  unfold dAl TorusFields.al
  ring

lemma dE_per (j : Fin 2) : Periodic q (dE T ζ k ℓ j) := by
  intro i x z
  rw [dE_eq, dE_eq, T.E0_per, T.E0_per]
  rfl

lemma dAl_per (h : Fin 2) : Periodic q (dAl T ζ k ℓ h) := by
  intro i x z
  obtain ⟨P, hP, hg⟩ := T.al0_grad (flipL k ℓ h)
  obtain ⟨P0, hP0, hg0⟩ := T.al0_grad ℓ
  have e : ∀ y : Z2, x + mulG q z + y = x + y + mulG q z := fun y => by abel
  rw [dAl_eq, dAl_eq, hg, hg, hg0, hg0, e, hP, hP, hP0, hP0]
  rfl

lemma dE_divg (j : Fin 2) (x : Z2) : divg (dE T ζ k ℓ j) x = 0 := by
  have e : divg (dE T ζ k ℓ j) x
      = divg (T.E ζ (flipK k ℓ j)) x - divg (T.E ζ k) x := by
    unfold divg dE
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, divg_E, divg_E, sub_zero]

variable {k ℓ}

/-- A nonzero change of the current is `-2η`. -/
lemma dE_val (hc : Compatible k ℓ) (j i : Fin 2) (x : Z2) :
    dE T ζ k ℓ j i x = 0 ∨
      (dE T ζ k ℓ j i x = -2 * (T.E ζ k i x + T.al ζ ℓ i x) ∧
        (dE T ζ k ℓ j i x = 1 ∨ dE T ζ k ℓ j i x = -1)) := by
  have e : dE T ζ k ℓ j i x = (T.E ζ (flipK k ℓ j) i x + T.al ζ ℓ i x)
      - (T.E ζ k i x + T.al ζ ℓ i x) := by
    unfold dE; ring
  rw [e]
  rcases eta_half T ζ (compat_flipK hc j) i x with a | a <;>
    rcases eta_half T ζ hc i x with b | b <;> rw [a, b] <;> norm_num

lemma dAl_val (hc : Compatible k ℓ) (h i : Fin 2) (x : Z2) :
    dAl T ζ k ℓ h i x = 0 ∨
      (dAl T ζ k ℓ h i x = -2 * (T.E ζ k i x + T.al ζ ℓ i x) ∧
        (dAl T ζ k ℓ h i x = 1 ∨ dAl T ζ k ℓ h i x = -1)) := by
  have e : dAl T ζ k ℓ h i x = (T.E ζ k i x + T.al ζ (flipL k ℓ h) i x)
      - (T.E ζ k i x + T.al ζ ℓ i x) := by
    unfold dAl; ring
  rw [e]
  rcases eta_half T ζ (compat_flipL hc h) i x with a | a <;>
    rcases eta_half T ζ hc i x with b | b <;> rw [a, b] <;> norm_num

/-! ### Sums over the fundamental square -/

lemma sum_shift (hB : torusBasics) (hq : q ≠ 0) (hfin : (fund q).Finite) (P : Z2 → ℝ)
    (hP : ∀ x z, P (x + mulG q z) = P x) (v : Z2) :
    ∑ x ∈ hfin.toFinset, P (x + v) = ∑ x ∈ hfin.toFinset, P x := by
  rw [← finsum_mem_eq_finite_toFinset_sum (fun x => P (x + v)) hfin,
    ← finsum_mem_eq_finite_toFinset_sum P hfin]
  exact (hB q hq).2.2.2.1 P hP v

lemma sum_E0 (hfin : (fund q).Finite) (hN : NN q ≠ 0) (a : Z2) (i : Fin 2) :
    ∑ x ∈ hfin.toFinset, T.E0 a i x = 0 := by
  have h := T.E0_mean a
  unfold mean at h
  rw [div_eq_zero_iff, finsum_mem_eq_finite_toFinset_sum _ hfin] at h
  rcases h with h | h
  · fin_cases i
    · have := congrArg Complex.re h
      simpa [Complex.re_sum] using this
    · have := congrArg Complex.im h
      simpa [Complex.im_sum] using this
  · exact absurd (by exact_mod_cast h) hN

/-- By parts: a periodic solenoidal field is orthogonal to the periodic gradients. -/
lemma sum_grad (hB : torusBasics) (hq : q ≠ 0) (hfin : (fund q).Finite)
    (C : Fin 2 → Z2 → ℝ) (hC : Periodic q C) (hd : ∀ x, divg C x = 0) (R : Z2 → ℝ)
    (hR : ∀ x z, R (x + mulG q z) = R x) :
    ∑ i, ∑ x ∈ hfin.toFinset, C i x * (R (x + unitStep i) - R x) = 0 := by
  have h : ∀ i : Fin 2, ∑ x ∈ hfin.toFinset, C i x * (R (x + unitStep i) - R x)
      = ∑ x ∈ hfin.toFinset, -((C i x - C i (x - unitStep i)) * R x) := by
    intro i
    have s := sum_shift hB hq hfin (fun y => C i (y - unitStep i) * R y) (fun x z => by
      have e : x + mulG q z - unitStep i = x - unitStep i + mulG q z := by abel
      show C i (x + mulG q z - unitStep i) * R (x + mulG q z) = C i (x - unitStep i) * R x
      rw [e, hC i, hR]) (unitStep i)
    simp only [add_sub_cancel_right] at s
    simp only [mul_sub, sub_mul, neg_sub, Finset.sum_sub_distrib]
    rw [s]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
  have := hd x
  unfold divg at this
  rw [this, zero_mul, neg_zero]

/-- The sum of the product of the two changes is one for equal coordinates, zero otherwise. -/
lemma sum_mul (hB : torusBasics) (hq : q ≠ 0) (hfin : (fund q).Finite)
    (hc : Compatible k ℓ) (j h : Fin 2) :
    ∑ i, ∑ x ∈ hfin.toFinset, dE T ζ k ℓ j i x * dAl T ζ k ℓ h i x
      = if j = h then 1 else 0 := by
  have hqc : toC q ≠ 0 := by
    intro h0
    apply hq
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp [toC] at h1 h2
    funext a
    fin_cases a <;> assumption
  have hN : NN q ≠ 0 := by
    unfold NN
    exact (Complex.normSq_pos.2 hqc).ne'
  have hcard : (hfin.toFinset.card : ℝ) = NN q := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact (hB q hq).2.1
  obtain ⟨P, hP, hg⟩ := T.al0_grad (flipL k ℓ h)
  obtain ⟨P0, hP0, hg0⟩ := T.al0_grad ℓ
  set a : ℂ := (toC k - toC (flipK k ℓ j)) / (starRingEnd ℂ) (toC q) with ha
  set c : ℂ := (toC (flipL k ℓ h) - toC ℓ) / (starRingEnd ℂ) (toC q) with hc'
  have hsum : ∀ i, ∑ x ∈ hfin.toFinset, dE T ζ k ℓ j i x = NN q * constField a i 0 := by
    intro i
    simp only [dE_eq, ← ha]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_E0 T hfin hN, sum_E0 T hfin hN,
      sub_zero, zero_add, ← hcard]
    simp [constField]
  have hD : ∀ i x, dAl T ζ k ℓ h i x
      = ((P (x + unitStep i) - P0 (x + unitStep i)) - (P x - P0 x)) + constField c i 0 := by
    intro i x
    rw [dAl_eq, ← hc', hg, hg0]
    unfold constField
    ring
  have hsplit : ∀ i, ∑ x ∈ hfin.toFinset, dE T ζ k ℓ j i x * dAl T ζ k ℓ h i x
      = ∑ x ∈ hfin.toFinset, dE T ζ k ℓ j i x
          * ((P (x + unitStep i) - P0 (x + unitStep i)) - (P x - P0 x))
        + NN q * constField a i 0 * constField c i 0 := by
    intro i
    rw [← hsum i, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hD]; ring
  simp only [hsplit]
  rw [Finset.sum_add_distrib, sum_grad hB hq hfin _ (dE_per T ζ k ℓ j) (dE_divg T ζ k ℓ j)
    (fun x => P x - P0 x) (fun x z => by simp only [hP, hP0]), zero_add]
  have hre : ∑ i, NN q * constField a i 0 * constField c i 0
      = NN q * ((starRingEnd ℂ) c * a).re := by
    simp [Fin.sum_univ_two, constField, Complex.mul_re]
    ring
  have ea : a = (sg k ℓ j : ℂ) * toC (unitStep j) / (starRingEnd ℂ) (toC q) := by
    rw [ha, ← toC_sub', sub_flipK, toC_zsmul']
  have ec : c = (sg k ℓ h : ℂ) * toC (unitStep h) / (starRingEnd ℂ) (toC q) := by
    rw [hc', ← toC_sub', flipL_sub, toC_zsmul']
  have hqc' : (starRingEnd ℂ) (toC q) ≠ 0 := (map_ne_zero _).2 hqc
  have eca : (starRingEnd ℂ) c * a
      = (((sg k ℓ h : ℝ) * sg k ℓ j / NN q : ℝ) : ℂ)
        * ((starRingEnd ℂ) (toC (unitStep h)) * toC (unitStep j)) := by
    have eN : ((NN q : ℝ) : ℂ) = (starRingEnd ℂ) (toC q) * toC q := by
      unfold NN
      exact Complex.normSq_eq_conj_mul_self
    rw [ea, ec, map_div₀, map_mul, map_intCast, Complex.conj_conj]
    push_cast
    rw [eN]
    field_simp
  rw [hre, eca, Complex.re_ofReal_mul, re_unit]
  split_ifs with e
  · subst e
    have s : (sg k ℓ j : ℝ) * sg k ℓ j = 1 := by exact_mod_cast sg_sq hc j
    rw [s]
    field_simp
  · simp

end

/-! ### Potentials with integer values -/

lemma const_of_steps (g : Z2 → ℝ) (h : ∀ i x, g (x + unitStep i) = g x) (x : Z2) :
    g x = g 0 := by
  have p : ∀ i, Function.Periodic g (unitStep i) := fun i y => h i y
  have hx : x = 0 + x 0 • unitStep 0 + x 1 • unitStep 1 := by
    funext a
    fin_cases a <;> simp [unitStep]
  calc g x = g (0 + x 0 • unitStep 0 + x 1 • unitStep 1) := congrArg g hx
    _ = g (0 + x 0 • unitStep 0) := (p 1).zsmul (x 1) _
    _ = g 0 := (p 0).zsmul (x 0) _

lemma exists_strip (D : Fin 2 → Z2 → ℝ) (f : Z2 → ℝ)
    (hf : ∀ i x, f (x + unitStep i) - f x = D i x) (hD : ∀ i x, ∃ n : ℤ, D i x = n) :
    ∃ G, IsStrip D G := by
  have h0 : ∀ x, Int.fract (f x - f 0) = 0 := by
    intro x
    have := const_of_steps (fun y => Int.fract (f y - f 0)) (fun i y => by
      obtain ⟨n, hn⟩ := hD i y
      have e : f (y + unitStep i) - f 0 = f y - f 0 + n := by
        have := hf i y
        linarith
      simp only [e, Int.fract_add_intCast]) x
    simpa using this
  have h1 : ∀ x, (⌊f x - f 0⌋ : ℝ) = f x - f 0 := by
    intro x
    have := Int.self_sub_floor (f x - f 0)
    rw [h0] at this
    linarith
  refine ⟨fun x => ⌊f x - f 0⌋, fun i x => ?_⟩
  simp only [h1]
  have := hf i x
  linarith

lemma strip_diff {D : Fin 2 → Z2 → ℝ} {G : Z2 → ℤ} (hG : IsStrip D G) (f : Z2 → ℝ)
    (hf : ∀ i x, f (x + unitStep i) - f x = D i x) (x v : Z2) :
    (G (x + v) : ℝ) - G x = f (x + v) - f x := by
  have h : ∀ y, (G y : ℝ) - f y = G 0 - f 0 :=
    const_of_steps (fun y => (G y : ℝ) - f y) fun i y => by
      have a := hG i y
      have b := hf i y
      linarith
  linarith [h (x + v), h x]

/-- A periodic function plus a linear one. -/
noncomputable def pot (R : Z2 → ℝ) (c : ℂ) (x : Z2) : ℝ := R x + ((starRingEnd ℂ) c * toC x).re

lemma pot_step (R : Z2 → ℝ) (c : ℂ) (i : Fin 2) (x : Z2) :
    pot R c (x + unitStep i) - pot R c x = R (x + unitStep i) - R x + constField c i x := by
  have h : ((starRingEnd ℂ) c * toC (unitStep i)).re = constField c i x := by
    fin_cases i
    · simp [toC_unit0, constField]
    · simp [toC_unit1, constField, Complex.mul_re]
  unfold pot
  rw [toC_add', mul_add, Complex.add_re, h]
  ring

lemma pot_shift {q : Z2} (R : Z2 → ℝ) (hR : ∀ x z, R (x + mulG q z) = R x) (c : ℂ) (x z : Z2) :
    pot R c (x + mulG q z) - pot R c x = ((starRingEnd ℂ) c * (toC q * toC z)).re := by
  unfold pot
  rw [hR, toC_add', X24a.toC_mulG, mul_add, Complex.add_re]
  ring

lemma stepVal_strip {D : Fin 2 → Z2 → ℝ} {G : Z2 → ℤ} (hG : IsStrip D G) (x : Z2) (d : Fin 4) :
    (G (x + step d) : ℝ) - G x = stepVal D x d := by
  have back : ∀ i : Fin 2, (G (x + -unitStep i) : ℝ) - G x = -D i (x - unitStep i) := by
    intro i
    have := hG i (x - unitStep i)
    rw [sub_add_cancel] at this
    rw [← sub_eq_add_neg]
    linarith
  fin_cases d
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, step0_eq]
    simpa [stepVal] using hG 0 x
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, step1_eq]
    simpa [stepVal] using hG 1 x
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, step2_eq]
    simpa [stepVal, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide]
      using back 0
  · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, step3_eq]
    simpa [stepVal, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide] using back 1

lemma stepVal_disjoint {F F' : Fin 2 → Z2 → ℝ} (h : ∀ i x, F i x ≠ 0 → F' i x = 0)
    (x : Z2) (d : Fin 4) (hd : stepVal F x d ≠ 0) : stepVal F' x d = 0 := by
  unfold stepVal at hd ⊢
  split_ifs at hd ⊢
  · exact h _ _ hd
  · exact h _ _ hd
  · rw [neg_eq_zero]; exact h _ _ (neg_ne_zero.1 hd)
  · rw [neg_eq_zero]; exact h _ _ (neg_ne_zero.1 hd)

/-! ### One line in each strip -/

lemma line_mul (L : LatticeLine) (n N : ℤ) : L.X (n + N * L.len) = L.X n + N • L.p := by
  induction N using Int.induction_on with
  | zero => simp
  | succ N ih =>
    rw [add_mul, one_mul, ← add_assoc, L.per, ih, add_smul, one_smul, add_assoc]
  | pred N ih =>
    have e : n + (-(N : ℤ) - 1) * L.len + L.len = n + -(N : ℤ) * L.len := by ring
    have h := L.per (n + (-(N : ℤ) - 1) * L.len)
    rw [e, ih] at h
    rw [sub_smul, one_smul, ← add_sub_assoc, h, add_sub_cancel_right]

lemma onePerStrip {q : Z2} {D : Fin 2 → Z2 → ℝ} {G : Z2 → ℤ} (hG : IsStrip D G)
    (L : LatticeLine) {h j : Fin 2} (hne : h ≠ j) {τ σ : ℤ} (hτ : τ * τ = 1) (hσ : σ * σ = 1)
    (hshift : ∀ x z : Z2, G (x + mulG q z) = G x + τ * z h)
    (hp : L.p = mulG q (σ • unitStep j)) (hz : ∀ n, stepVal D (L.X n) (L.D n) = 0) :
    OnePerStrip q G L := by
  have hnext : ∀ n, G (L.X (n + 1)) = G (L.X n) := by
    intro n
    have := stepVal_strip hG (L.X n) (L.D n)
    rw [hz, ← L.next, sub_eq_zero] at this
    exact_mod_cast this
  have hcon : ∀ n, G (L.X n) = G (L.X 0) := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [hnext, ih]
    | pred n ih =>
      have := hnext (-(n : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [← this, ih]
  refine ⟨fun z n => ?_, fun v => ?_, fun z z' e => ?_⟩
  · rw [hshift, hshift, hcon]
  · refine ⟨(τ * (v - G (L.X 0))) • unitStep h, ?_⟩
    have e : ((τ * (v - G (L.X 0))) • unitStep h) h = τ * (v - G (L.X 0)) := by
      simp [unitStep]
    rw [hshift, e, ← mul_assoc, hτ]
    ring
  · rw [hshift, hshift, add_right_inj] at e
    have eh : z h = z' h := by
      have := congrArg (τ * ·) e
      simpa only [← mul_assoc, hτ, one_mul] using this
    have ez : z' = (z' j - z j) • unitStep j + z := by
      funext a
      by_cases ha : a = j
      · subst ha
        simp [unitStep]
      · have : a = h := by omega
        subst this
        simp [unitStep, Pi.single_eq_of_ne ha, eh]
    refine ⟨0 + σ * (z' j - z j) * L.len, ?_⟩
    have es : (σ * (z' j - z j)) • (σ • unitStep j) = (z' j - z j) • unitStep j := by
      rw [smul_smul, mul_right_comm, hσ, one_mul]
    rw [line_mul, hp, ← X24a.mulG_zsmul, es, add_assoc, ← X24a.mulG_add, ← ez]

lemma re_unit_mul (h : Fin 2) (z : Z2) :
    ((starRingEnd ℂ) (toC (unitStep h)) * toC z).re = z h := by
  fin_cases h
  · show ((starRingEnd ℂ) (toC (unitStep 0)) * toC z).re = z 0
    rw [toC_unit0, map_one, one_mul]
    rfl
  · show ((starRingEnd ℂ) (toC (unitStep 1)) * toC z).re = z 1
    rw [toC_unit1, Complex.conj_I]
    simp [toC, Complex.mul_re]

lemma im_unit_mul {h j : Fin 2} (hne : h ≠ j) (z : Z2) :
    ((starRingEnd ℂ) (toC (unitStep j)) * toC z).im
      = (((if j = 0 then 1 else -1 : ℤ) * z h : ℤ) : ℝ) := by
  have c : j = 0 ∧ h = 1 ∨ j = 1 ∧ h = 0 := by omega
  rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [toC_unit0, map_one, one_mul, if_pos rfl, one_mul]
    rfl
  · rw [toC_unit1, Complex.conj_I, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    simp [toC, Complex.mul_im]

end X8

open X8

theorem CrossCount_holds (hB : torusBasics) : CrossCount := by
  intro q m T hq ζ k ℓ hc j h
  have hq0 : q ≠ 0 := by
    intro h0
    have : toC q = 0 := by
      rw [h0]
      apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at hq
    norm_num at hq
  have hfin : (fund q).Finite := (hB q hq0).1
  refine ⟨fun i x he ha => ?_, ?_⟩
  · rcases dE_val T ζ hc j i x with e | ⟨e, _⟩
    · exact absurd e he
    rcases dAl_val T ζ hc h i x with a | ⟨a, _⟩
    · exact absurd a ha
    rw [e, a]
  classical
  have hprod : ∀ i x, dE T ζ k ℓ j i x * dAl T ζ k ℓ h i x
      = if dE T ζ k ℓ j i x ≠ 0 ∧ dAl T ζ k ℓ h i x ≠ 0 then 1 else 0 := by
    intro i x
    split_ifs with hh
    · rcases dE_val T ζ hc j i x with e | ⟨e, u⟩
      · exact absurd e hh.1
      rcases dAl_val T ζ hc h i x with a | ⟨a, _⟩
      · exact absurd a hh.2
      rw [a, ← e]
      rcases u with u | u <;> rw [u] <;> norm_num
    · rcases not_and_or.1 hh with e | e <;> rw [not_not.1 e] <;> simp
  have hset : {e : Fin 2 × Z2 | e.2 ∈ fund q ∧ dE T ζ k ℓ j e.1 e.2 ≠ 0
        ∧ dAl T ζ k ℓ h e.1 e.2 ≠ 0}
      = ↑((Finset.univ ×ˢ hfin.toFinset).filter fun e : Fin 2 × Z2 =>
          dE T ζ k ℓ j e.1 e.2 ≠ 0 ∧ dAl T ζ k ℓ h e.1 e.2 ≠ 0) := by
    ext e
    simp
  have key : (({e : Fin 2 × Z2 | e.2 ∈ fund q ∧ dE T ζ k ℓ j e.1 e.2 ≠ 0
        ∧ dAl T ζ k ℓ h e.1 e.2 ≠ 0}.ncard : ℕ) : ℝ) = if j = h then 1 else 0 := by
    rw [hset, Set.ncard_coe_finset, ← Finset.sum_boole, Finset.sum_product,
      ← sum_mul T ζ hB hq0 hfin hc j h]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => (hprod i x).symm
  split_ifs at key ⊢ <;> exact_mod_cast key

theorem AlternateLines_holds (hB : torusBasics) : AlternateLines := by
  intro q m T hq ζ k ℓ hc j h hne
  have hq0 : q ≠ 0 := by
    intro h0
    have : toC q = 0 := by
      rw [h0]
      apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at hq
    norm_num at hq
  have hfin : (fund q).Finite := (hB q hq0).1
  have hqc : toC q ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hq
    norm_num at hq
  have hN : NN q ≠ 0 := by
    unfold NN
    exact (Complex.normSq_pos.2 hqc).ne'
  have hqc' : (starRingEnd ℂ) (toC q) ≠ 0 := (map_ne_zero _).2 hqc
  -- no bond carries both changes
  have dis : ∀ i x, dE T ζ k ℓ j i x ≠ 0 → dAl T ζ k ℓ h i x = 0 := by
    intro i x hx
    by_contra ha
    obtain ⟨y, hy, z, rfl⟩ := (hB q hq0).2.2.1 x
    rw [dE_per T ζ k ℓ j] at hx
    rw [dAl_per T ζ k ℓ h] at ha
    have h0 := (CrossCount_holds hB q m T hq ζ k ℓ hc j h).2
    rw [if_neg (Ne.symm hne), Set.ncard_eq_zero
      (Set.Finite.subset (Set.finite_univ.prod hfin) fun e he => ⟨Set.mem_univ _, he.1⟩)] at h0
    have : (i, y) ∈ ({e : Fin 2 × Z2 | e.2 ∈ fund q ∧ dE T ζ k ℓ j e.1 e.2 ≠ 0
        ∧ dAl T ζ k ℓ h e.1 e.2 ≠ 0} : Set _) := ⟨hy, hx, ha⟩
    rw [h0] at this
    exact this
  have dis' : ∀ i x, dualRot (dAl T ζ k ℓ h) i x ≠ 0 → dualRot (dE T ζ k ℓ j) i x = 0 := by
    have dis2 : ∀ i x, dAl T ζ k ℓ h i x ≠ 0 → dE T ζ k ℓ j i x = 0 := fun i x ha => by
      by_contra he
      exact ha (dis i x he)
    intro i x
    unfold dualRot
    split_ifs
    · rw [neg_ne_zero, neg_eq_zero]; exact dis2 _ _
    · exact dis2 _ _
  -- the potential of the gradient change
  obtain ⟨P, hP, hg⟩ := T.al0_grad (flipL k ℓ h)
  obtain ⟨P0, hP0, hg0⟩ := T.al0_grad ℓ
  set c : ℂ := (toC (flipL k ℓ h) - toC ℓ) / (starRingEnd ℂ) (toC q) with hc'
  set f : Z2 → ℝ := pot (fun x => P x - P0 x) c with hf'
  have hf : ∀ i x, f (x + unitStep i) - f x = dAl T ζ k ℓ h i x := by
    intro i x
    rw [hf', pot_step, dAl_eq, ← hc', hg, hg0]
    ring
  -- the potential of the dual current change
  set F0 : Fin 2 → Z2 → ℝ := fun i x => T.E0 (flipK k ℓ j) i x - T.E0 k i x with hF0
  obtain ⟨H, hH, hHg⟩ : ∃ H : Z2 → ℝ, (∀ f z, H (f + mulG q z) = H f) ∧ gradF H = dualRot F0 := by
    refine (hB q hq0).2.2.2.2 F0 (fun i x z => ?_) (fun x => ?_) ?_
    · simp only [hF0, T.E0_per _ i x z]
    · have e : divg F0 x = divg (T.E0 (flipK k ℓ j)) x - divg (T.E0 k) x := by
        unfold divg
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [hF0]; ring
      rw [e, T.E0_div, T.E0_div, sub_zero]
    · have s : ∀ i, ∑ x ∈ hfin.toFinset, F0 i x = 0 := fun i => by
        simp only [hF0, Finset.sum_sub_distrib, sum_E0 T hfin hN, sub_zero]
      unfold mean
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Complex.ofReal_sum, ← Complex.ofReal_sum, s, s]
      simp
  set a : ℂ := (toC k - toC (flipK k ℓ j)) / (starRingEnd ℂ) (toC q) with ha
  set g : Z2 → ℝ := pot H (I * a) with hg'
  have hgs : ∀ i x, g (x + unitStep i) - g x = dualRot (dE T ζ k ℓ j) i x := by
    intro i x
    have e1 : H (x + unitStep i) - H x = dualRot F0 i x := by
      rw [← hHg]
      rfl
    rw [hg', pot_step, e1]
    fin_cases i <;> simp [dualRot, dE_eq, ← ha, hF0, constField, Complex.mul_re, Complex.mul_im]
    ring
  -- integer values
  have intD : ∀ i x, ∃ n : ℤ, dAl T ζ k ℓ h i x = n := by
    intro i x
    rcases dAl_val T ζ hc h i x with e | ⟨_, e | e⟩
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  have intE : ∀ i x, ∃ n : ℤ, dE T ζ k ℓ j i x = n := by
    intro i x
    rcases dE_val T ζ hc j i x with e | ⟨_, e | e⟩
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  have intE' : ∀ i x, ∃ n : ℤ, dualRot (dE T ζ k ℓ j) i x = n := by
    intro i x
    unfold dualRot
    split_ifs
    · obtain ⟨n, hn⟩ := intE 1 (x + unitStep 0)
      exact ⟨-n, by rw [hn]; push_cast; rfl⟩
    · exact intE 0 _
  refine ⟨exists_strip _ f hf intD, exists_strip _ g hgs intE', ?_, ?_⟩
  · intro G hG L hL
    have ec : c = (sg k ℓ h : ℂ) * toC (unitStep h) / (starRingEnd ℂ) (toC q) := by
      rw [hc', ← toC_sub', flipL_sub, toC_zsmul']
    refine onePerStrip hG L hne (sg_sq hc h) (sg_sq hc j) (fun x z => ?_)
      (by rw [hL.1, sub_flipK]) (fun n => ?_)
    · have d := strip_diff hG f hf x (mulG q z)
      rw [hf', pot_shift _ (fun x z => by simp only [hP, hP0])] at d
      have e : (starRingEnd ℂ) c * (toC q * toC z)
          = ((sg k ℓ h : ℝ) : ℂ) * ((starRingEnd ℂ) (toC (unitStep h)) * toC z) := by
        rw [ec, map_div₀, map_mul, map_intCast, Complex.conj_conj]
        push_cast
        field_simp
      rw [e, Complex.re_ofReal_mul, re_unit_mul, sub_eq_iff_eq_add'] at d
      exact_mod_cast d
    · refine stepVal_disjoint dis _ _ ?_
      rw [(hL.2 (L.X n) (L.D n)).2 ⟨n, 0, by rw [X24a.mulG_zero, add_zero], rfl⟩]
      exact one_ne_zero
  · intro F hF M hM
    set s : ℤ := if j = 0 then 1 else -1 with hs
    set s' : ℤ := if h = 0 then 1 else -1 with hs'
    have ss : s * s = 1 := by rw [hs]; split_ifs <;> norm_num
    have ss' : s' * s' = 1 := by rw [hs']; split_ifs <;> norm_num
    have ea : a = (sg k ℓ j : ℂ) * toC (unitStep j) / (starRingEnd ℂ) (toC q) := by
      rw [ha, ← toC_sub', sub_flipK, toC_zsmul']
    have ew : mulG ![0, 1] (flipL k ℓ h - ℓ) = (s' * sg k ℓ h) • unitStep j := by
      rw [flipL_sub, X24a.mulG_zsmul, mul_comm s', ← smul_smul]
      congr 1
      rw [hs']
      funext b
      fin_cases h <;> fin_cases j <;> fin_cases b <;> simp [mulG, unitStep] at hne ⊢
    refine onePerStrip (τ := sg k ℓ j * s) (σ := s' * sg k ℓ h) hF M hne
      (by rw [mul_mul_mul_comm, sg_sq hc j, ss, one_mul])
      (by rw [mul_mul_mul_comm, ss', sg_sq hc h, one_mul]) (fun x z => ?_)
      (by rw [hM.1, ew]) (fun n => ?_)
    · have d := strip_diff hF g hgs x (mulG q z)
      rw [hg', pot_shift _ hH] at d
      have e : (starRingEnd ℂ) (I * a) * (toC q * toC z)
          = -I * (((sg k ℓ j : ℝ) : ℂ) * ((starRingEnd ℂ) (toC (unitStep j)) * toC z)) := by
        rw [ea, map_mul, map_div₀, map_mul, map_intCast, Complex.conj_conj, Complex.conj_I]
        push_cast
        field_simp
      have e' : ∀ w : ℂ, (-I * w).re = w.im := fun w => by simp [Complex.mul_re]
      rw [e, e', Complex.im_ofReal_mul, im_unit_mul hne, ← hs, sub_eq_iff_eq_add'] at d
      rw [mul_assoc]
      exact_mod_cast d
    · refine stepVal_disjoint dis' _ _ ?_
      rw [(hM.2 (M.X n) (M.D n)).2 ⟨n, 0, by rw [X24a.mulG_zero, add_zero], rfl⟩]
      exact one_ne_zero

end FinalRotors

#print axioms FinalRotors.CrossCount_holds
#print axioms FinalRotors.AlternateLines_holds
