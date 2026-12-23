/-
The uniform bounds, `uni_field`: the reindexing `x = v ā` and the reciprocal field. `h(a)` is the stream of
`E_k` at the face of `v ā`, `p(a)` the potential of `α_k` at `v ā`, and `A` is `(∇₂⁻ p, -∇₁⁻ p)` minus the two
constants given by `uni_strips`.
-/
import FinalRotors.U1
import FinalRotors.G1a0

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace UniField

/-- `v ā`. -/
private def X (v a : Z2) : Z2 := mulG v ![a 0, -a 1]

private theorem X_add (v a b : Z2) : X v (a + b) = X v a + X v b := by
  funext i
  fin_cases i <;> simp [X, mulG] <;> ring

private theorem X_zero (v : Z2) : X v 0 = 0 := by
  funext i
  fin_cases i <;> simp [X, mulG]

private theorem X_per (q v a w : Z2) : X v (a + mulG ![q 0, -q 1] w) = X v a + mulG q (X v w) := by
  funext i
  fin_cases i <;> simp [X, mulG] <;> ring

private theorem dioph_parts {q m v : Z2} {t : GaussianInt} (ht : gi m * star (gi v) - 1 = t * star (gi q)) :
    m 0 * v 0 + m 1 * v 1 - 1 = t.re * q 0 + t.im * q 1 ∧
      m 1 * v 0 - m 0 * v 1 = t.im * q 0 - t.re * q 1 := by
  have h1 := congrArg Zsqrtd.re ht
  have h2 := congrArg Zsqrtd.im ht
  simp [gi] at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- `m v̄ ≡ 1`: the translation by `v ē` moves the label by `e` modulo `q̄`. -/
private theorem label_shift {q m v : Z2} {t : GaussianInt}
    (ht : gi m * star (gi v) - 1 = t * star (gi q)) (e : Z2) :
    mulG m ![X v e 0, -X v e 1] = e + mulG ![q 0, -q 1] (mulG ![t.re, t.im] e) := by
  obtain ⟨h1, h2⟩ := dioph_parts ht
  funext i
  fin_cases i <;> simp [X, mulG]
  · linear_combination e 0 * h1 - e 1 * h2
  · linear_combination e 1 * h1 + e 0 * h2

private theorem surj {q m v : Z2} {t : GaussianInt}
    (ht : gi m * star (gi v) - 1 = t * star (gi q)) (f : Z2) :
    f = X v (mulG m ![f 0, -f 1]) + mulG q (-mulG ![t.re, -t.im] f) := by
  obtain ⟨h1, h2⟩ := dioph_parts ht
  funext i
  fin_cases i <;> simp [X, mulG]
  · linear_combination (-(f 0)) * h1 - f 1 * h2
  · linear_combination (-(f 1)) * h1 + f 0 * h2

private theorem const_of_periodic {q : Z2} (hb : torusBasics) (h5 : 5 ≤ ‖toC q‖) {D : Z2 → ℝ}
    (hD : ∀ i x, D (x + unitStep i) = D x) (hs : ∑ᶠ x ∈ fund q, D x = 0) : ∀ x, D x = 0 := by
  have hc : ∀ x, D x = D 0 := G1a0.lattice_const D (hD 0) (hD 1)
  obtain ⟨hfin, -⟩ := hb q (Uni.ne_zero_of h5)
  have hne : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.2 (Uni.zero_mem_fund h5)⟩
  have hn : (hfin.toFinset.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_congr rfl (fun x _ => hc x), Finset.sum_const,
    nsmul_eq_mul] at hs
  intro x
  rw [hc x]
  exact (mul_eq_zero.1 hs).resolve_left hn

private theorem stream_unique {q : Z2} (hb : torusBasics) (h5 : 5 ≤ ‖toC q‖) {F : Fin 2 → Z2 → ℝ}
    {H H' : Z2 → ℝ} (h : IsStream q F H) (h' : IsStream q F H') : H' = H := by
  have hfin := (hb q (Uni.ne_zero_of h5)).1
  funext x
  refine sub_eq_zero.1 (const_of_periodic hb h5 (D := fun x => H' x - H x) (fun i x => ?_) ?_ x)
  · have a := h.2.1 i x
    have b := h'.2.1 i x
    linarith
  · rw [finsum_mem_sub_distrib _ _ hfin, h'.2.2, h.2.2, sub_zero]

private theorem pot_unique {q : Z2} (hb : torusBasics) (h5 : 5 ≤ ‖toC q‖) {F : Fin 2 → Z2 → ℝ}
    {P P' : Z2 → ℝ} (h : IsPot q F P) (h' : IsPot q F P') : P' = P := by
  have hfin := (hb q (Uni.ne_zero_of h5)).1
  funext x
  refine sub_eq_zero.1 (const_of_periodic hb h5 (D := fun x => P' x - P x) (fun i x => ?_) ?_ x)
  · have a := h.2.1 i x
    have b := h'.2.1 i x
    linarith
  · rw [finsum_mem_sub_distrib _ _ hfin, h'.2.2, h.2.2, sub_zero]

/-- Integer increments give integer differences. -/
private theorem int_diff (F : Z2 → ℝ) (h : ∀ (i : Fin 2) (x : Z2), ∃ n : ℤ, F (x + unitStep i) - F x = n)
    (x : Z2) : ∃ n : ℤ, F x - F 0 = n := by
  have key : ∀ (i : Fin 2) (y : Z2), Int.fract (F (y + unitStep i) - F 0) = Int.fract (F y - F 0) := by
    intro i y
    obtain ⟨n, hn⟩ := h i y
    rw [show F (y + unitStep i) - F 0 = (F y - F 0) + n by rw [← hn]; ring, Int.fract_add_intCast]
  have := G1a0.lattice_const (fun y => Int.fract (F y - F 0)) (key 0) (key 1) x
  simp only [sub_self, Int.fract_zero] at this
  refine ⟨⌊F x - F 0⌋, ?_⟩
  have e := Int.floor_add_fract (F x - F 0)
  linarith

/-- The increment of `H_{k+e} - H_k` has the class of the ramp `(J e / q̄) · x`. -/
private theorem ramp {q m : Z2} (T : TorusFields q m) (k : Z2) (j : Fin 2) {H H' : Z2 → ℝ}
    (h : IsStream q (T.E0 k) H) (h' : IsStream q (T.E0 (k + unitStep j)) H') (x : Z2) :
    ∃ n : ℤ, (H' x - H x - linS q j x) - (H' 0 - H 0) = n := by
  have cls : ∀ z, (∃ n : ℤ, T.E0 (k + unitStep j) 0 z - T.E0 k 0 z
        - (toC (unitStep j) / (starRingEnd ℂ) (toC q)).re = n) ∧
      (∃ n : ℤ, T.E0 (k + unitStep j) 1 z - T.E0 k 1 z
        - (toC (unitStep j) / (starRingEnd ℂ) (toC q)).im = n) := by
    intro z
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := T.E0_class k z
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := T.E0_class (k + unitStep j) z
    have e : toC (k + unitStep j) = toC k + toC (unitStep j) := by
      apply Complex.ext <;> simp [toC]
    have e' : L0 q m z + (toC (k + unitStep j) - T.c) / (starRingEnd ℂ) (toC q)
        = (L0 q m z + (toC k - T.c) / (starRingEnd ℂ) (toC q))
          + toC (unitStep j) / (starRingEnd ℂ) (toC q) := by
      rw [e]
      ring
    simp only [e', Complex.add_re, Complex.add_im] at hc hd ha hb
    refine ⟨⟨c - a, ?_⟩, ⟨d - b, ?_⟩⟩ <;> push_cast <;> linarith
  have lin : ∀ (i : Fin 2) (y : Z2), linS q j (y + unitStep i) = linS q j y + linS q j (unitStep i) := by
    intro i y
    have e : toC (y + unitStep i) = toC y + toC (unitStep i) := by
      apply Complex.ext <;> simp [toC]
    simp only [linS, e, map_add, mul_add, Complex.add_re]
  have l0 : linS q j (unitStep 0) = -(toC (unitStep j) / (starRingEnd ℂ) (toC q)).im := by
    have e : toC (unitStep 0) = 1 := by apply Complex.ext <;> simp [toC, unitStep]
    simp only [linS, e, map_one, mul_one, mul_div_assoc, Complex.I_mul_re]
  have l1 : linS q j (unitStep 1) = (toC (unitStep j) / (starRingEnd ℂ) (toC q)).re := by
    have e : toC (unitStep 1) = I := by apply Complex.ext <;> simp [toC, unitStep]
    have e' : I * toC (unitStep j) / (starRingEnd ℂ) (toC q) * -I
        = toC (unitStep j) / (starRingEnd ℂ) (toC q) := by
      linear_combination (-(toC (unitStep j) / (starRingEnd ℂ) (toC q))) * Complex.I_mul_I
    simp only [linS, e, Complex.conj_I, e']
  have z : linS q j 0 = 0 := by
    have e : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
    simp [linS, e]
  have inc0 : ∀ y, ∃ n : ℤ, (H' (y + unitStep 0) - H (y + unitStep 0) - linS q j (y + unitStep 0))
      - (H' y - H y - linS q j y) = n := by
    intro y
    obtain ⟨n, hn⟩ := (cls (y + unitStep 0)).2
    have a : H (y + unitStep 0) - H y = -T.E0 k 1 (y + unitStep 0) := h.2.1 0 y
    have b : H' (y + unitStep 0) - H' y = -T.E0 (k + unitStep j) 1 (y + unitStep 0) := h'.2.1 0 y
    refine ⟨-n, ?_⟩
    rw [lin, l0]
    push_cast
    linarith
  have inc1 : ∀ y, ∃ n : ℤ, (H' (y + unitStep 1) - H (y + unitStep 1) - linS q j (y + unitStep 1))
      - (H' y - H y - linS q j y) = n := by
    intro y
    obtain ⟨n, hn⟩ := (cls (y + unitStep 1)).1
    have a : H (y + unitStep 1) - H y = T.E0 k 0 (y + unitStep 1) := h.2.1 1 y
    have b : H' (y + unitStep 1) - H' y = T.E0 (k + unitStep j) 0 (y + unitStep 1) := h'.2.1 1 y
    refine ⟨n, ?_⟩
    rw [lin, l1]
    linarith
  have key := int_diff (fun y => H' y - H y - linS q j y) (Fin.forall_fin_two.2 ⟨inc0, inc1⟩) x
  simpa only [z, sub_zero] using key

private theorem toC_X (v a : Z2) : toC (X v a) = toC v * (starRingEnd ℂ) (toC a) := by
  apply Complex.ext <;> simp [toC, X, mulG]

/-- The linear part of `∇h`, modulo one, is `-γ ā` with `γ = i v / q`. -/
private theorem lin_X (q v a : Z2) :
    linS q 0 (X v a) = -(I * (toC v / toC q) * (starRingEnd ℂ) (toC a)).re ∧
      linS q 1 (X v a) = -(I * (toC v / toC q) * (starRingEnd ℂ) (toC a)).im := by
  have hW : I * (starRingEnd ℂ) (toC v) / (starRingEnd ℂ) (toC q) * toC a
      = (starRingEnd ℂ) (-(I * (toC v / toC q) * (starRingEnd ℂ) (toC a))) := by
    simp only [map_neg, map_mul, map_div₀, Complex.conj_I, Complex.conj_conj]
    ring
  have e0 : toC (unitStep 0) = 1 := by apply Complex.ext <;> simp [toC, unitStep]
  have e1 : toC (unitStep 1) = I := by apply Complex.ext <;> simp [toC, unitStep]
  constructor
  · have e : I * toC (unitStep 0) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (X v a))
        = I * (starRingEnd ℂ) (toC v) / (starRingEnd ℂ) (toC q) * toC a := by
      rw [e0, toC_X, map_mul, Complex.conj_conj]
      ring
    rw [linS, e, hW, Complex.conj_re, Complex.neg_re]
  · have e : I * toC (unitStep 1) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (X v a))
        = I * (I * (starRingEnd ℂ) (toC v) / (starRingEnd ℂ) (toC q) * toC a) := by
      rw [e1, toC_X, map_mul, Complex.conj_conj]
      ring
    rw [linS, e, hW, Complex.I_mul_re, Complex.conj_im, neg_neg, Complex.neg_im]

private theorem distZi_I (z : ℂ) : distZi z ≤ distZi (I * z) := by
  set a : ℤ := round (I * z).re with ha
  set b : ℤ := round (I * z).im with hb
  have e : I * toC ![b, -a] = (a : ℂ) + (b : ℂ) * I := by
    apply Complex.ext <;> simp [toC]
  refine (distZi_le z ![b, -a]).trans_eq ?_
  have : distZi (I * z) = ‖I * (z - toC ![b, -a])‖ := by
    rw [mul_sub, e, ha, hb]
    rfl
  rw [this, norm_mul, Complex.norm_I, one_mul]

end UniField

open UniField in
theorem uni_field_holds (hb : torusBasics) (hs : uni_strips) : uni_field := by
  intro c0 hc0 q m h5 _ hD T hT
  obtain ⟨v, ⟨t, ht⟩, hdio⟩ := hD
  have hq := Uni.ne_zero_of h5
  refine ⟨v, fun f => ⟨mulG m ![f 0, -f 1], -mulG ![t.re, -t.im] f, surj ht f⟩, fun k₀ => ?_⟩
  choose H hH using fun k => Uni.stream_exists hb h5 T k
  choose P hP using fun k => Uni.pot_exists hb h5 T k
  have hHshift : ∀ k e x, H k (x + X v e) = H (k + e) x := by
    intro k e
    have hE : ∀ i z, T.E0 k i (z + X v e) = T.E0 (k + e) i z := fun i z => by
      rw [hT.shift_E, label_shift ht, ← add_assoc, hT.per_E]
    refine congrFun (stream_unique hb h5 (H := H (k + e)) (H' := fun x => H k (x + X v e)) (hH (k + e))
      ⟨fun f z => ?_, fun i f => ?_, ?_⟩)
    · show H k (f + mulG q z + X v e) = H k (f + X v e)
      rw [add_right_comm, (hH k).1]
    · have e' : dualRot (T.E0 k) i (f + X v e) = dualRot (T.E0 (k + e)) i f := by
        unfold dualRot
        split_ifs <;> rw [add_right_comm, hE]
      rw [← e', ← (hH k).2.1, add_right_comm]
    · rw [(hb q hq).2.2.2.1 (H k) (hH k).1 (X v e)]
      exact (hH k).2.2
  have hPshift : ∀ ℓ e x, P ℓ (x + X v e) = P (ℓ + e) x := by
    intro ℓ e
    have hA : ∀ i z, T.al0 ℓ i (z + X v e) = T.al0 (ℓ + e) i z := fun i z => by
      rw [hT.shift_al, label_shift ht, ← add_assoc, hT.per_al]
    refine congrFun (pot_unique hb h5 (P := P (ℓ + e)) (P' := fun x => P ℓ (x + X v e)) (hP (ℓ + e))
      ⟨fun f z => ?_, fun i f => ?_, ?_⟩)
    · show P ℓ (f + mulG q z + X v e) = P ℓ (f + X v e)
      rw [add_right_comm, (hP ℓ).1]
    · rw [← hA, (hP ℓ).2.1, add_right_comm]
    · rw [(hb q hq).2.2.2.1 (P ℓ) (hP ℓ).1 (X v e)]
      exact (hP ℓ).2.2
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hs q m h5 T k₀ (H k₀) (H (k₀ + unitStep 0)) (H (k₀ + unitStep 1)) (P k₀)
    (P (k₀ - unitStep 0)) (P (k₀ - unitStep 1)) (hH _) (hH _) (hH _) (hP _) (hP _) (hP _)
  obtain ⟨g, hgdef⟩ : ∃ g : Z2 → ℝ, g = fun a => H k₀ (X v a) := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : Z2 → ℝ, p = fun a => P k₀ (X v a) := ⟨_, rfl⟩
  obtain ⟨A, hA0, hA1⟩ : ∃ A : Fin 2 → Z2 → ℝ, (∀ a, A 0 a = p a - p (a - unitStep 1) - (c + 1 / 2)) ∧
      (∀ a, A 1 a = -(p a - p (a - unitStep 0)) - (d + 1 / 2)) :=
    ⟨fun i a => if i = 0 then p a - p (a - unitStep 1) - (c + 1 / 2)
      else -(p a - p (a - unitStep 0)) - (d + 1 / 2), fun a => rfl, fun a => rfl⟩
  have hg : ∀ j a, gradF g j a = H (k₀ + unitStep j) (X v a) - H k₀ (X v a) := fun j a => by
    simp only [gradF, hgdef, X_add, hHshift]
  have hp : ∀ j a, p (a - unitStep j) = P (k₀ - unitStep j) (X v a) := fun j a => by
    simp only [hpdef, sub_eq_add_neg, X_add, hPshift]
  have hp0 : ∀ a, p a = P k₀ (X v a) := fun a => by rw [hpdef]
  have hxi : ∀ i a, xiF A g i a = 1 / 2 ∨ xiF A g i a = -(1 / 2) := by
    refine Fin.forall_fin_two.2 ⟨fun a => ?_, fun a => ?_⟩
    · simp only [xiF]
      rw [hA0, hg, hp, hp0]
      rcases hc (X v a) with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · simp only [xiF]
      rw [hA1, hg, hp, hp0]
      rcases hd (X v a) with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  have hxiZ : ∀ i a, ∃ n : ℤ, xiF A g i a - xiF A g i 0 = n := fun i a => by
    rcases hxi i a with h | h <;> rcases hxi i 0 with h' | h'
    · exact ⟨0, by rw [h, h']; norm_num⟩
    · exact ⟨1, by rw [h, h']; norm_num⟩
    · exact ⟨-1, by rw [h, h']; norm_num⟩
    · exact ⟨0, by rw [h, h']; norm_num⟩
  have hcl : ∀ j a, ∃ n : ℤ, A j a - A j 0 + linS q j (X v a) = n := fun j a => by
    obtain ⟨n, hn⟩ := hxiZ j a
    obtain ⟨n', hn'⟩ := ramp T k₀ j (hH k₀) (hH (k₀ + unitStep j)) (X v a)
    refine ⟨n - n', ?_⟩
    simp only [xiF, hg, X_zero] at hn
    push_cast
    linarith
  refine ⟨I * (toC v / toC q), ⟨A 0 0, A 1 0⟩, A, g,
    ⟨?_, lt_min hc0 one_pos, min_le_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    refine hq (funext fun i => ?_)
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i
    · simpa using h0
    · simpa using h1
  · intro w hw hle
    have e : toC ![q 0, -q 1] = (starRingEnd ℂ) (toC q) := by
      apply Complex.ext <;> simp [toC]
    rw [e, Complex.norm_conj] at hle
    have h := hdio w hw hle
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)).trans
      (h.trans ?_)
    rw [mul_assoc]
    exact distZi_I _
  · intro i x z
    have e : ∀ y, p (y + mulG ![q 0, -q 1] z) = p y := fun y => by
      simp only [hpdef, X_per, (hP k₀).1]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [hA0, add_sub_right_comm, e]
    · simp only [hA1, add_sub_right_comm, e]
  · intro x z
    simp only [hgdef, X_per, (hH k₀).1]
  · intro x
    simp only [divg, Fin.sum_univ_two, hA0, hA1]
    rw [sub_right_comm x (unitStep 1) (unitStep 0)]
    ring
  · intro a
    have h0 := lin_X q v a
    obtain ⟨n, hn⟩ := hcl 0 a
    obtain ⟨n', hn'⟩ := hcl 1 a
    rw [h0.1] at hn
    rw [h0.2] at hn'
    refine ⟨⟨n, ?_⟩, ⟨n', ?_⟩⟩
    · show A 0 a - (A 0 0 + (I * (toC v / toC q) * (starRingEnd ℂ) (toC a)).re) = n
      linarith
    · show A 1 a - (A 1 0 + (I * (toC v / toC q) * (starRingEnd ℂ) (toC a)).im) = n'
      linarith
  · intro i x
    rcases hxi i x with h | h <;> rw [h] <;> norm_num
  · intro j H₁ H₂ h1 h2 a
    rw [hg, stream_unique hb h5 (hH k₀) h1, stream_unique hb h5 (hH (k₀ + unitStep j)) h2]
    try rfl
  · intro j P₁ P₂ h1 h2
    rw [pot_unique hb h5 (hP k₀) h1, pot_unique hb h5 (hP (k₀ - unitStep j)) h2]
    fin_cases j
    · refine ⟨d + 1 / 2, fun a => ?_⟩
      show |P (k₀ - unitStep 0) (X v a) - P k₀ (X v a) - (d + 1 / 2)| = |A 1 a|
      rw [hA1, hp, hp0]
      congr 1
      ring
    · refine ⟨-(c + 1 / 2), fun a => ?_⟩
      show |P (k₀ - unitStep 1) (X v a) - P k₀ (X v a) - -(c + 1 / 2)| = |A 0 a|
      rw [hA0, hp, hp0, ← abs_neg]
      congr 1
      ring

end FinalRotors

#print axioms FinalRotors.uni_field_holds
