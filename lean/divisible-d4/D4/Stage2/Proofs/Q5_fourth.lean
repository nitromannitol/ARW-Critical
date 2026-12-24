/-
Q5 (l.1851-1855): the stopping rule of the walk with the fourth moment of the stage sum.
The stages are those of the second moment (l.713-752); only the end is new.
Uses: L01, S02, S03, S08, S09 (hypotheses).
-/
import D4.Stage2.Large
import D4.Proofs.Shared.L02Stages

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem Q5_fourth_holds (h1 : L01_hit) (h2 : S02_range) (h3 : S03_origin) (h4 : S08_variance)
    (h5 : S09_latticeInput) : Q5_fourth := by
  intro χ hχ T hT
  obtain ⟨C1, C2, c2, r0, hC10, hC20, hc20, hr01, hev⟩ :=
    shared_l02_stages h1 h2 h4 h5 h3 χ hχ T hT
  obtain ⟨_, _, _, _, _, _, CV, hCV⟩ := h4 χ hχ
  set Cq : ℝ := 2 ^ (2 * 4 - 1)
    * (3 ^ (2 * 4) + ∫ z, z ^ (2 * 4) ∂(gaussianReal 0 1)) with hCq
  have hCq0 : 0 ≤ Cq := by
    have : 0 ≤ ∫ z, z ^ (2 * 4) ∂(gaussianReal 0 1) :=
      integral_nonneg fun z => (even_two_mul _).pow_nonneg _
    positivity
  set δ := c2 / 32 with hδ
  have hδ0 : 0 < δ := by positivity
  set B0 := |cstar χ| + |CV| with hB0
  have hB00 : 0 ≤ B0 := by positivity
  set E0 := (C2 + Cq / 4) * ((1 / δ + B0) ^ 4 * Real.exp (c2 / 2) * r0 ^ (c2 / 8)) with hE0
  set Smain := C1 ^ 4 * C2 * Real.exp c2 * ∑' k : ℕ, (k : ℝ) ^ 4 * Real.exp (-c2 * k)
    with hSmain
  refine ⟨Smain + E0, ?_⟩
  filter_upwards [hev] with N hN
  obtain ⟨hN1, _, hn1, H⟩ := hN
  intro Ω _ P _ h Fl hL x0
  obtain ⟨K, a, len, haS, haM, hKlow, hprob⟩ := H Ω P h Fl hL x0
  set n := Vsc χ N with hn
  set M := ⌊T * N ^ 2⌋₊ with hM
  set thr : ℕ → ℝ := fun k => mlat n - C1 * k with hthr
  have hHm : ∀ x, Measurable (h n x) := fun x => hL.measurable_h n x
  obtain ⟨hσm, hσs⟩ := shared_l02_sigma hHm K M a len thr
  refine ⟨_, hσm, hσs, fun ω X => shared_l02_first_le _ _, ?_⟩
  set Fail := shared_l02_Fail (h n) a len thr with hFail
  have hFm : ∀ j, MeasurableSet (Fail j) := fun j => shared_l02_Fail_meas hHm a len thr j
  set Y : (ℕ → Z4) × Ω → ℝ := fun p => mlat n - h n (p.1 M) p.2 with hY
  have hYm : Measurable Y := measurable_const.sub (shared_l02_site hHm M)
  have hn0 : (0 : ℝ) < n := by linarith
  set lam := n ^ 4 * Real.exp (c2 * K / 2) with hlam
  have hlam0 : 0 < lam := by positivity
  have hhigh : ∫⁻ p, ENNReal.ofReal (Y p ^ (2 * 4)) ∂jointLaw x0 P
      ≤ ENNReal.ofReal (Cq * n ^ (2 * 4)) :=
    shared_l02_moment h4 hχ hL hn1 x0 M 4 (by norm_num)
  clear_value Cq
  have hmain : ∑ k ∈ Finset.Icc 1 K, ∫⁻ p,
      (Fail (k - 1)).indicator (fun _ => ENNReal.ofReal ((C1 * k) ^ 4)) p ∂jointLaw x0 P
      ≤ ENNReal.ofReal Smain :=
    shared_l02_sum (jointLaw x0 P) 4 Fail hFm hC10 hC20 hc20 hprob
  have hdef : ∫⁻ p, (Fail K).indicator (fun p => ENNReal.ofReal (Y p ^ 4)) p ∂jointLaw x0 P
      ≤ ENNReal.ofReal E0 := by
    have e4 : ∀ y : ℝ, (y ^ 2) ^ 2 = y ^ 4 := fun y => by ring
    have e8 : ∀ y : ℝ, (y ^ 2) ^ 4 = y ^ (2 * 4) := fun y => by ring
    have H8 := shared_l02_default (jointLaw x0 P) (Fail K) (hFm K) (fun p => Y p ^ 2)
      (hYm.pow_const 2) hlam0 (mul_nonneg hC20 (Real.exp_pos _).le)
      (mul_nonneg hCq0 (by positivity : (0 : ℝ) ≤ n ^ (2 * 4))) (hprob K le_rfl)
      (by simpa only [e8] using hhigh)
    simp only [e4] at H8
    refine H8.trans (ENNReal.ofReal_le_ofReal ?_)
    exact shared_l02_num hN1 hn1 hr01 hc20 hC20 hCq0 hδ0 hB00 (by rw [hδ]; push_cast; ring)
      (shared_l02_nle hN1 hδ0 (hCV N hN1)) hKlow
  have hSm0 : 0 ≤ Smain := by
    have : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ 4 * Real.exp (-c2 * k) := tsum_nonneg fun k => by positivity
    positivity
  have hE00 : 0 ≤ E0 :=
    mul_nonneg (add_nonneg hC20 (div_nonneg hCq0 (by norm_num)))
      (mul_nonneg (mul_nonneg (pow_nonneg (add_nonneg (one_div_nonneg.2 hδ0.le) hB00) 4)
        (Real.exp_pos _).le) (Real.rpow_nonneg (by linarith) _))
  have hpoint : ∀ p : (ℕ → Z4) × Ω,
      ENNReal.ofReal (max (mlat n - h n (p.1 (shared_l02_first M
          (shared_l02_Q (h n) K a len thr p.2 p.1))) p.2) 0 ^ 4)
        ≤ (∑ k ∈ Finset.Icc 1 K,
            (Fail (k - 1)).indicator (fun _ => ENNReal.ofReal ((C1 * k) ^ 4)) p)
          + (Fail K).indicator (fun p => ENNReal.ofReal (Y p ^ 4)) p := fun p =>
    shared_l02_pointwise (h n) (m := mlat n) (C1 := C1) (e := 4) (by decide) (by norm_num)
      hC10 haS haM p
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_add_left (Finset.measurable_sum _ fun k _ =>
      measurable_const.indicator (hFm (k - 1))),
    lintegral_finsetSum _ fun k _ => measurable_const.indicator (hFm (k - 1)),
    ENNReal.ofReal_add hSm0 hE00]
  exact add_le_add hmain hdef

end D4

#print axioms D4.Q5_fourth_holds
