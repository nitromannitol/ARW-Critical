/- The strip number of a dual change: the difference of the two normalised potentials plus the linear part. -/
import FinalRotors.J3
import FinalRotors.J1Aux

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace J3Strip

private lemma fund_finite (q : Z2) (hq : toC q ≠ 0) : (fund q).Finite := by
  obtain ⟨B, hB⟩ : ∃ B : ℤ, 2 * ‖toC q‖ ≤ B := ⟨⌈2 * ‖toC q‖⌉, Int.le_ceil _⟩
  refine (Set.finite_Icc (fun _ => -B : Z2) (fun _ => B)).subset fun x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hN : NN q = ‖toC q‖ ^ 2 := by rw [NN, Complex.normSq_eq_norm_sq]
  have hn : ‖toC x * (starRingEnd ℂ) (toC q)‖ ≤ 2 * NN q := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg h1, abs_of_nonneg h3]
    linarith
  rw [norm_mul, Complex.norm_conj, hN] at hn
  have hx : ‖toC x‖ ≤ 2 * ‖toC q‖ := by
    have hq' : 0 < ‖toC q‖ := norm_pos_iff.2 hq
    exact le_of_mul_le_mul_right (by nlinarith) hq'
  have key : ∀ i, |(x i : ℝ)| ≤ B := by
    intro i
    refine le_trans ?_ (hx.trans hB)
    fin_cases i
    · simpa [toC] using Complex.abs_re_le_norm (toC x)
    · simpa [toC] using Complex.abs_im_le_norm (toC x)
  have key' : ∀ i, -B ≤ x i ∧ x i ≤ B := by
    intro i
    have h := abs_le.1 (key i)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  exact ⟨fun i => (key' i).1, fun i => (key' i).2⟩

private lemma zero_mem_fund (q : Z2) (hq : toC q ≠ 0) : (0 : Z2) ∈ fund q := by
  have h0 : toC 0 = 0 := by apply Complex.ext <;> simp [toC]
  have hN : 0 < NN q := Complex.normSq_pos.2 hq
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h0, hN]

/-- The potential of `al0 ℓ` with mean zero. -/
private lemma pot {q m : Z2} (T : TorusFields q m) (hq : toC q ≠ 0) (ℓ : Z2) : ∃ P, IsPot q (T.al0 ℓ) P := by
  obtain ⟨P, hper, hgrad⟩ := T.al0_grad ℓ
  have hfin := fund_finite q hq
  set s := hfin.toFinset with hs
  have hne : s.Nonempty := ⟨0, by rw [hs, Set.Finite.mem_toFinset]; exact zero_mem_fund q hq⟩
  set c : ℝ := (∑ x ∈ s, P x) / s.card with hc
  refine ⟨fun x => P x - c, fun x z => by simp only [hper], fun i x => by rw [hgrad]; ring, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hs, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc,
    mul_div_cancel₀, sub_self]
  exact_mod_cast hne.card_pos.ne'

private lemma xi_add (q x y : Z2) (i : Fin 2) : xi q (x + y) i = xi q x i + xi q y i := by
  have h : toC (x + y) / toC q = toC x / toC q + toC y / toC q := by
    rw [Circuit.toC_add, add_div]
  unfold xi
  rw [h]
  split_ifs <;> simp

private lemma xi_mulG (q z : Z2) (hq : toC q ≠ 0) (i : Fin 2) : xi q (mulG q z) i = z i := by
  have h : toC (mulG q z) / toC q = toC z := by
    have : toC (mulG q z) = toC q * toC z := by
      apply Complex.ext <;> simp [toC, mulG, Complex.mul_re, Complex.mul_im]
    rw [this, mul_div_cancel_left₀ _ hq]
  unfold xi
  rw [h]
  fin_cases i <;> simp [toC]

/-- The linear part of the dual change `i` is the gradient of the coordinate `i` in periods. -/
private lemma xi_unit (q : Z2) (a i : Fin 2) :
    xi q (unitStep a) i = constField (toC (unitStep i) / (starRingEnd ℂ) (toC q)) a 0 := by
  have h0 : toC (unitStep 0) = 1 := toC_unit0
  have h1 : toC (unitStep 1) = I := toC_unit1
  fin_cases a <;> fin_cases i <;>
    simp [xi, constField, h0, h1, Complex.div_re, Complex.div_im, Complex.normSq_apply]

end J3Strip

open J3Strip in
theorem stripExists_holds : stripExists := by
  intro C q m T hq hpot ζ k ℓ hk i
  have hq0 : toC q ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hq
    norm_num at hq
  set ℓ' : Z2 := flipL k ℓ i with hℓ'
  set s : ℤ := ℓ' i - ℓ i with hs
  have hℓ'i : ℓ' i = 2 * k i - 1 - ℓ i := by rw [hℓ']; simp [flipL]
  have hs1 : s = 1 ∨ s = -1 := by
    rcases hk i with h | h <;> omega
  have hsingle : ℓ' = ℓ + Pi.single i s := by
    funext a
    by_cases ha : a = i
    · subst ha
      simp only [Pi.add_apply, Pi.single_eq_same, hs]
      ring
    · simp [hℓ', flipL, Function.update_of_ne ha, Pi.single_eq_of_ne ha]
  have hk' : Compatible k ℓ' := by
    intro a
    by_cases ha : a = i
    · subst ha
      rcases hk a with h | h <;> omega
    · have : ℓ' a = ℓ a := by simp [hℓ', flipL, Function.update_of_ne ha]
      rw [this]
      exact hk a
  have htoC : toC ℓ' - toC ℓ = (s : ℂ) * toC (unitStep i) := by
    have h1 : ℓ' = ℓ + s • unitStep i := by
      rw [hsingle]
      congr 1
      rw [unitStep, ← Pi.single_smul, smul_eq_mul, mul_one]
    have h2 : toC (ℓ + s • unitStep i) = toC ℓ + (s : ℂ) * toC (unitStep i) := by
      apply Complex.ext <;> simp [toC]
    rw [h1, h2]
    ring
  obtain ⟨P, hP⟩ := pot T hq0 ℓ
  obtain ⟨P', hP'⟩ := pot T hq0 ℓ'
  set H : Z2 → ℝ := fun x => P' x - P x + s * xi q x i with hH
  -- the gradient of `H` is the change
  have grad : ∀ a x, H (x + unitStep a) - H x = dAl T ζ k ℓ i a x := by
    intro a x
    have e1 := hP.2.1 a x
    have e2 := hP'.2.1 a x
    have e3 : constField ((toC ℓ' + hhalf - ζ) / (starRingEnd ℂ) (toC q)) a x
        - constField ((toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q)) a x = s * xi q (unitStep a) i := by
      rw [← constField_sub, ← sub_div,
        show toC ℓ' + hhalf - ζ - (toC ℓ + hhalf - ζ) = toC ℓ' - toC ℓ by ring, htoC, xi_unit, mul_div_assoc]
      unfold constField
      split_ifs <;> simp [Complex.mul_re, Complex.mul_im]
    have e4 : dAl T ζ k ℓ i a x = T.al0 ℓ' a x - T.al0 ℓ a x + s * xi q (unitStep a) i := by
      rw [← e3]
      simp only [dAl, TorusFields.al, ← hℓ']
      ring
    rw [e4, e1, e2]
    simp only [hH, xi_add]
    ring
  -- and takes integer values
  have int : ∀ a x, ∃ n : ℤ, dAl T ζ k ℓ i a x = n := by
    intro a x
    have eta : ∀ l : Z2, T.al ζ l a x + T.E ζ k a x
        = T.E0 k a x + T.al0 l a x + constField ((toC l + hhalf - toC k) / (starRingEnd ℂ) (toC q)) a x := by
      intro l
      have h1 : constField ((toC l + hhalf - ζ) / (starRingEnd ℂ) (toC q)) a x
          + constField ((ζ - toC k) / (starRingEnd ℂ) (toC q)) a x
          = constField ((toC l + hhalf - toC k) / (starRingEnd ℂ) (toC q)) a x := by
        rw [← constField_add, ← add_div]
        congr 2
        ring
      rw [← h1]
      simp only [TorusFields.al, TorusFields.E]
      ring
    have d : dAl T ζ k ℓ i a x = (T.al ζ ℓ' a x + T.E ζ k a x) - (T.al ζ ℓ a x + T.E ζ k a x) := by
      simp only [dAl, ← hℓ']
      ring
    rw [d, eta, eta]
    rcases T.half k ℓ' hk' a x with h1 | h1 <;> rcases T.half k ℓ hk a x with h2 | h2 <;> rw [h1, h2]
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  set Z : Set Z2 := {x | ∃ n : ℤ, H x - H 0 = n} with hZ
  have move : ∀ a x, (x + unitStep a ∈ Z ↔ x ∈ Z) := by
    intro a x
    obtain ⟨n, hn⟩ := int a x
    rw [← grad] at hn
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w - n, by push_cast; linarith⟩
    · rintro ⟨w, hw⟩
      exact ⟨w + n, by push_cast; linarith⟩
  have far : ∀ a (t : ℤ) x, x ∈ Z → x + t • unitStep a ∈ Z := by
    intro a t x hx
    induction t using Int.induction_on with
    | zero => simpa using hx
    | succ t ih =>
      rw [add_smul, one_smul, ← add_assoc, move]
      exact ih
    | pred t ih =>
      rw [← move a, sub_smul, one_smul, ← add_sub_assoc, sub_add_cancel]
      exact ih
  have all : ∀ x, x ∈ Z := by
    intro x
    have h0 : (0 : Z2) ∈ Z := ⟨0, by simp⟩
    have h := far 1 (x 1) _ (far 0 (x 0) _ h0)
    have e : (0 : Z2) + x 0 • unitStep 0 + x 1 • unitStep 1 = x := by
      funext a
      fin_cases a <;> simp [unitStep]
    rwa [e] at h
  set G : Z2 → ℤ := fun x => ⌊H x - H 0⌋ with hG
  have cast : ∀ x, (G x : ℝ) = H x - H 0 := by
    intro x
    obtain ⟨n, hn⟩ := all x
    simp only [hG, hn, Int.floor_intCast]
  refine ⟨G, ⟨?_, ?_, ?_⟩⟩
  · intro a x
    rw [cast, cast, ← grad]
    ring
  · intro x z
    rw [← hℓ', ← hs]
    have h1 : H (x + mulG q z) = H x + s * z i := by
      simp only [hH, hP.1, hP'.1, xi_add, xi_mulG q z hq0]
      ring
    have h2 : (G (x + mulG q z) : ℝ) = ((G x + s * z i : ℤ) : ℝ) := by
      push_cast
      rw [cast, cast, h1]
      ring
    exact_mod_cast h2
  · intro x y
    rw [← hℓ', ← hs]
    have bound : ∀ w, |P' w - P w| ≤ C := by
      intro w
      rcases hs1 with h | h
      · have e : ℓ' = ℓ + unitStep i := by rw [hsingle, h]; rfl
        rw [e] at hP'
        exact hpot ℓ i P P' hP hP' w
      · have e : ℓ = ℓ' + unitStep i := by
          rw [hsingle, h, unitStep, add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]
        rw [e] at hP
        rw [abs_sub_comm]
        exact hpot ℓ' i P' P hP' hP w
    have h1 : ((G x - G y : ℤ) : ℝ) - (s : ℝ) * (xi q x i - xi q y i) = (P' x - P x) - (P' y - P y) := by
      push_cast
      rw [cast, cast]
      simp only [hH]
      ring
    rw [h1, two_mul]
    exact (abs_sub _ _).trans (add_le_add (bound x) (bound y))

end FinalRotors

#print axioms FinalRotors.stripExists_holds
