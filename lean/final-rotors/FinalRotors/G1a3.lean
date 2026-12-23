/-
Symmetry in final rotors: the optimality inequality for a minimiser, and the cycle bound.
The centred energy of `F + A - h / q̄` is that of `F` plus twice the excess in the optimality inequality, and the
least energy does not depend on the label.
-/
import FinalRotors.C

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace G1a3

private lemma toC_sub' (a b : Z2) : toC (a - b) = toC a - toC b := by
  apply Complex.ext <;> simp [toC]

private lemma toC_neg' (a : Z2) : toC (-a) = -toC a := by
  apply Complex.ext <;> simp [toC]

end G1a3

open G1a3 in
/-- The optimality inequality. -/
theorem optIneq_of (hbas : torusBasics) (hmin : minExists) : optIneq := by
  intro q m c hq hc k F hF A hAper hAint hAdiv h hmean G
  have hq0 : q ≠ 0 := by
    intro h0
    have h5 := hq.1
    have : toC q = 0 := by rw [h0]; apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at h5
    linarith
  obtain ⟨hfin, hcard, -⟩ := hbas q hq0
  set S := hfin.toFinset with hS
  have hN : (S.card : ℝ) = NN q := by rw [← hcard, Set.ncard_eq_toFinset_card _ hfin]
  have hNpos : (0 : ℝ) < NN q := by
    refine Complex.normSq_pos.2 fun h0 => ?_
    have h5 := hq.1
    rw [h0, norm_zero] at h5
    linarith
  have hNC : (NN q : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hNq : (NN q : ℂ) = toC q * (starRingEnd ℂ) (toC q) := by
    rw [NN, Complex.mul_conj]
  have hqc : (starRingEnd ℂ) (toC q) ≠ 0 := by
    intro h0
    apply hNC
    rw [hNq, h0, mul_zero]
  have hsum : ∀ f : Z2 → ℝ, ∑ᶠ x ∈ fund q, f x = ∑ x ∈ S, f x := fun f =>
    finsum_mem_eq_finite_toFinset_sum _ hfin
  have hmeanS : ∀ E : Fin 2 → Z2 → ℝ, mean q E = (∑ x ∈ S, ((E 0 x : ℂ) + (E 1 x : ℂ) * I)) / (NN q : ℂ) := by
    intro E
    rw [mean, finsum_mem_eq_finite_toFinset_sum _ hfin]
  have parts : ∀ (E : Fin 2 → Z2 → ℝ) (z : ℂ), mean q E = z →
      ∑ x ∈ S, E 0 x = NN q * z.re ∧ ∑ x ∈ S, E 1 x = NN q * z.im := by
    intro E z hz
    rw [hmeanS, div_eq_iff hNC] at hz
    have h1 := congrArg Complex.re hz
    have h2 := congrArg Complex.im hz
    simp [Complex.re_sum] at h1
    simp [Complex.im_sum] at h2
    exact ⟨by rw [h1, mul_comm], by rw [h2, mul_comm]⟩
  set s : ℂ := -(toC h) / (starRingEnd ℂ) (toC q) with hs
  have hFsum := parts F 0 hF.1.mean_zero
  have hAsum := parts A _ hmean
  have hsA : s = -(toC h / (starRingEnd ℂ) (toC q)) := by rw [hs, neg_div]
  have hA0 : ∑ x ∈ S, A 0 x = -(NN q * s.re) := by rw [hAsum.1, hsA, Complex.neg_re]; ring
  have hA1 : ∑ x ∈ S, A 1 x = -(NN q * s.im) := by rw [hAsum.2, hsA, Complex.neg_im]; ring
  have hF0 : ∑ x ∈ S, F 0 x = 0 := by rw [hFsum.1]; simp
  have hF1 : ∑ x ∈ S, F 1 x = 0 := by rw [hFsum.2]; simp
  have G0 : ∀ x, G 0 x = F 0 x + A 0 x + s.re := fun x => by simp [G, constField, hs]
  have G1 : ∀ x, G 1 x = F 1 x + A 1 x + s.im := fun x => by simp [G, constField, hs]
  have hG : InE q m c (k - h) G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i x z
      simp only [G, constField]
      rw [hF.1.per, hAper]
    · rw [hmeanS, div_eq_zero_iff]
      left
      apply Complex.ext
      · simp only [G0, Complex.re_sum, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hF0, hA0, Finset.sum_const, nsmul_eq_mul, hN]
        ring
      · simp only [G1, Complex.im_sum, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, zero_add, add_zero, Complex.zero_im]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hF1, hA1, Finset.sum_const, nsmul_eq_mul, hN]
        ring
    · intro x
      have h1 := hF.1.sol x
      have h2 := hAdiv x
      simp only [divg, Fin.sum_univ_two] at h1 h2 ⊢
      simp only [G0, G1]
      linarith
    · intro x
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hF.1.cls x
      obtain ⟨a', ha'⟩ := hAint 0 x
      obtain ⟨b', hb'⟩ := hAint 1 x
      have e : L0 q m x + (toC (k - h) - c) / (starRingEnd ℂ) (toC q)
          = (L0 q m x + (toC k - c) / (starRingEnd ℂ) (toC q)) + s := by
        rw [toC_sub', hs]; ring
      refine ⟨⟨a + a', ?_⟩, ⟨b + b', ?_⟩⟩
      · show G 0 x - (L0 q m x + (toC (k - h) - c) / (starRingEnd ℂ) (toC q)).re = _
        rw [e, Complex.add_re, G0, Int.cast_add, ← ha, ← ha']; ring
      · show G 1 x - (L0 q m x + (toC (k - h) - c) / (starRingEnd ℂ) (toC q)).im = _
        rw [e, Complex.add_im, G1, Int.cast_add, ← hb, ← hb']; ring
  have hNs : NN q * (s.re * s.re + s.im * s.im) = Complex.normSq (toC h) := by
    rw [← Complex.normSq_apply, hs, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_conj]
    change NN q * (Complex.normSq (toC h) / NN q) = _
    rw [mul_div_cancel₀ _ hNpos.ne']
  set X : ℝ := ∑ᶠ x ∈ fund q, (F 0 x * A 0 x + F 1 x * A 1 x) with hX
  have hE : energy q G = energy q F + 2 * X + energy q A - Complex.normSq (toC h) := by
    have e : ∀ x, G 0 x ^ 2 + G 1 x ^ 2
        = (F 0 x ^ 2 + F 1 x ^ 2) + 2 * (F 0 x * A 0 x + F 1 x * A 1 x) + (A 0 x ^ 2 + A 1 x ^ 2)
          + (2 * s.re) * F 0 x + (2 * s.im) * F 1 x + (2 * s.re) * A 0 x + (2 * s.im) * A 1 x
          + (s.re * s.re + s.im * s.im) := by
      intro x; rw [G0, G1]; ring
    simp only [energy, hX, hsum, e, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hF0, hF1, hA0, hA1, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hN, ← hNs]
    ring
  obtain ⟨hex, heq, -⟩ := hmin q m c hq hc
  obtain ⟨Fm, hFm⟩ := hex (k - h)
  have hFF : energy q F = energy q Fm := heq _ _ _ _ hF hFm
  have hle : energy q F ≤ energy q G := hFF ▸ hFm.2 G hG
  refine ⟨hG, by linarith, fun hx => ?_, fun hx => ?_⟩
  · have hGF : energy q G = energy q F := by linarith
    exact ⟨hG, fun F' hF' => by rw [hGF, hFF]; exact hFm.2 F' hF'⟩
  · have hGF : energy q G = energy q F := (heq _ _ _ _ hx hFm).trans hFF.symm
    linarith

/-- The cycle bound. -/
theorem cycleBound_of (hopt : optIneq) (hflow : flowFacts) : cycleBound := by
  intro q m c hq hc k F hF h cyc
  have hq0 : q ≠ 0 := by
    intro h0
    have h5 := hq.1
    have : toC q = 0 := by rw [h0]; apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at h5
    linarith
  obtain ⟨-, -, -, -, hpair, hen, cyc', hrev⟩ := hflow q h hq0 cyc
  obtain ⟨hper, hint, hdiv, hmean, -⟩ := hflow q (-h) hq0 cyc'
  have h1 := (hopt q m c hq hc k F hF cyc'.flow hper hint hdiv (-h) hmean).2.1
  have hn : Complex.normSq (toC (-h)) = Complex.normSq (toC h) := by
    rw [G1a3.toC_neg', Complex.normSq_neg]
  have hp : ∑ᶠ x ∈ fund q, (F 0 x * cyc'.flow 0 x + F 1 x * cyc'.flow 1 x)
      = -∑ n ∈ Finset.range cyc.len, stepVal F (cyc.x n) (cyc.d n) := by
    rw [← hpair F hF.1.per, ← finsum_neg_distrib]
    refine finsum_congr fun x => ?_
    rw [← finsum_neg_distrib]
    refine finsum_congr fun _ => ?_
    rw [hrev]; ring
  have he : energy q cyc'.flow = energy q cyc.flow := by
    unfold energy
    refine finsum_congr fun x => finsum_congr fun _ => ?_
    rw [hrev]; ring
  rw [hn, hp, he] at h1
  linarith

#print axioms optIneq_of
#print axioms cycleBound_of

end FinalRotors
