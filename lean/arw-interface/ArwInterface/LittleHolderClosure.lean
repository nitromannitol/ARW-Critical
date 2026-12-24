/-
The little Hoelder space of exponent `γ ∈ (0, 1)` on the unit interval is the closure of the
smooth functions: smooth functions belong to it, and every element is a limit of smooth functions.
The approximants are convolutions of the extension of the function by the clamp `projIcc` with a
smooth bump of a radius at which the Hoelder quotient is already small.
-/
import ArwInterface.Limit
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal unitInterval

namespace ArwInterface

/-- A function on the unit interval that satisfies a Lipschitz bound is little Hoelder of every
exponent in `(0, 1)`: its quotient is at most a constant times `|x - y| ^ (1 - γ)`. -/
private lemma isLittleHolder_of_lipschitz {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (f : C(I, ℝ))
    (K : ℝ) (hK : ∀ x y : I, |f x - f y| ≤ K * |(x : ℝ) - y|) : IsLittleHolder γ f := by
  have hd : Continuous fun p : I × I => |(p.1 : ℝ) - p.2| := by fun_prop
  have hγ1' : 1 - γ ≠ 0 := sub_ne_zero.2 hγ1.ne'
  have hb : ∀ p : I × I, ‖holderQuot γ f p‖ ≤ K * |(p.1 : ℝ) - p.2| ^ (1 - γ) := by
    rintro ⟨x, y⟩
    simp only [Real.norm_eq_abs, holderQuot, abs_div]
    rcases (abs_nonneg ((x : ℝ) - y)).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hγ.ne', Real.zero_rpow hγ1', abs_zero, div_zero, mul_zero]
    · have hp := Real.rpow_pos_of_pos h0 γ
      rw [abs_of_pos hp, Real.rpow_sub h0, Real.rpow_one, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hK x y) hp.le
  rw [IsLittleHolder, continuous_iff_continuousAt]
  rintro ⟨x, y⟩
  by_cases hxy : x = y
  · subst hxy
    have h0 : holderQuot γ f (x, x) = 0 := by simp [holderQuot]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm hb ?_
    have hc : Continuous fun p : I × I => K * |(p.1 : ℝ) - p.2| ^ (1 - γ) :=
      continuous_const.mul (hd.rpow_const fun _ => Or.inr (sub_pos.2 hγ1).le)
    simpa [Real.zero_rpow hγ1'] using hc.tendsto (x, x)
  · have hne : |(x : ℝ) - y| ^ γ ≠ 0 :=
      (Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 (Subtype.coe_injective.ne hxy))) γ).ne'
    exact ((by fun_prop : Continuous fun p : I × I => f p.1 - f p.2).continuousAt).div
      (hd.rpow_const fun _ => Or.inr hγ.le).continuousAt hne

/-- The restriction of a smooth function to the unit interval is little Hoelder. -/
private lemma smooth_isLittleHolder {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) {f : C(I, ℝ)} (hfg : ∀ x : I, f x = g x) :
    IsLittleHolder γ f := by
  obtain ⟨K, hK⟩ := (hg.contDiffOn (s := Set.Icc 0 1)).exists_lipschitzOnWith (by simp)
    (convex_Icc 0 1) isCompact_Icc
  refine isLittleHolder_of_lipschitz hγ hγ1 f K fun x y => ?_
  rw [hfg, hfg, ← Real.dist_eq, ← Real.dist_eq]
  exact hK.dist_le_mul x x.2 y y.2

/-- For a little Hoelder function the quotient is uniformly small near the diagonal. -/
private lemma small_quot {γ : ℝ} (hγ : 0 < γ) {f : C(I, ℝ)} (hf : IsLittleHolder γ f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ d > 0, d ≤ 1 ∧ ∀ x y : I, |(x : ℝ) - y| ≤ d → |f x - f y| ≤ ε * |(x : ℝ) - y| ^ γ := by
  obtain ⟨δ, hδ, h⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, min_le_right _ _, fun x y hxy => ?_⟩
  have hdist : dist (x, y) (y, y) < δ := by
    rw [Prod.dist_eq]
    show max (dist x y) (dist y y) < δ
    rw [dist_self, Subtype.dist_eq, Real.dist_eq, max_eq_left (abs_nonneg _)]
    have := min_le_left (δ / 2) 1
    linarith
  have h1 := h hdist
  simp only [holderQuot, sub_self, zero_div, Real.dist_eq, sub_zero, abs_div] at h1
  rcases (abs_nonneg ((x : ℝ) - y)).eq_or_lt with h0 | h0
  · have hxy' : x = y := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h0.symm))
    simp [hxy', Real.zero_rpow hγ.ne']
  · have hp := Real.rpow_pos_of_pos h0 γ
    rw [abs_of_pos hp, div_lt_iff₀ hp] at h1
    exact h1.le

/-- Convolution with a normed smooth bump of radius `d` gives a smooth function that keeps the
Hoelder bound at distances at most `d` and is uniformly within `ε d ^ γ` of the function. -/
private lemma exists_smooth {F : ℝ → ℝ} (hF : Continuous F) {d ε γ : ℝ} (hd : 0 < d)
    (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hFd : ∀ a b, |a - b| ≤ d → |F a - F b| ≤ ε * |a - b| ^ γ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (∀ a b, |a - b| ≤ d → |g a - g b| ≤ ε * |a - b| ^ γ) ∧ ∀ a, |g a - F a| ≤ ε * d ^ γ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ContDiffBump (0 : ℝ), φ.rOut = d :=
    ⟨⟨d / 2, d, half_pos hd, half_lt_self hd⟩, rfl⟩
  have hφc : Continuous (φ.normed volume) := φ.continuous_normed
  have hint : ∀ a, Integrable (fun t => φ.normed volume t * F (a - t)) := fun a =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (φ.hasCompactSupport_normed.mul_right (f' := fun t => F (a - t)))
  refine ⟨convolution (φ.normed volume) F (ContinuousLinearMap.lsmul ℝ ℝ) volume,
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hF.locallyIntegrable,
    fun a b hab => ?_, fun a => ?_⟩
  · simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub (hint a) (hint b)]
    calc |∫ t, (φ.normed volume t * F (a - t) - φ.normed volume t * F (b - t))|
        ≤ ∫ t, φ.normed volume t * (ε * |a - b| ^ γ) := by
          show ‖∫ t, (φ.normed volume t * F (a - t) - φ.normed volume t * F (b - t))‖ ≤ _
          refine norm_integral_le_of_norm_le ((φ.integrable_normed (μ := volume)).mul_const _)
            (Filter.Eventually.of_forall fun t => ?_)
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul,
            abs_of_nonneg (φ.nonneg_normed (μ := volume) t)]
          refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed (μ := volume) t)
          have e : a - t - (b - t) = a - b := by ring
          have h := hFd (a - t) (b - t) (by rw [e]; exact hab)
          rwa [e] at h
      _ = ε * |a - b| ^ γ := by
          rw [integral_mul_const, φ.integral_normed (μ := volume), one_mul]
  · have hball : ∀ t ∈ Metric.ball a φ.rOut, dist (F t) (F a) ≤ ε * d ^ γ := by
      intro t ht
      have ht' : |t - a| ≤ d := by
        have := Metric.mem_ball.mp ht
        rw [Real.dist_eq, hφ] at this
        exact this.le
      rw [Real.dist_eq]
      exact (hFd t a ht').trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ht' hγ) hε)
    have h := φ.dist_normed_convolution_le (μ := volume) hF.aestronglyMeasurable hball
    rwa [Real.dist_eq] at h

/-- A bound on the differences of `u - v` by `C |x - y| ^ γ` bounds the difference of the
Hoelder quotients of `u` and `v` by `C`. -/
private lemma quot_sub_le {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (u v : I → ℝ)
    (h : ∀ x y : I, |(u x - v x) - (u y - v y)| ≤ C * |(x : ℝ) - y| ^ γ) (p : I × I) :
    |holderQuot γ u p - holderQuot γ v p| ≤ C := by
  obtain ⟨x, y⟩ := p
  simp only [holderQuot]
  rw [← sub_div, abs_div]
  rcases (abs_nonneg ((x : ℝ) - y)).eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow hγ.ne', abs_zero, div_zero]
    exact hC
  · have hp := Real.rpow_pos_of_pos h0 γ
    rw [abs_of_pos hp, div_le_iff₀ hp]
    calc |u x - u y - (v x - v y)| = |(u x - v x) - (u y - v y)| := by congr 1; ring
      _ ≤ C * |(x : ℝ) - y| ^ γ := h x y

/-- The little Hoelder space is the closure of the smooth functions, for `0 < γ < 1`. -/
theorem LittleHolderIsClosure_holds : LittleHolderIsClosure := by
  intro γ hγ hγ1
  refine ⟨fun g hg f hfg => smooth_isLittleHolder hγ hγ1 hg hfg, ?_⟩
  rw [Metric.dense_iff]
  rintro ⟨⟨f, q⟩, hq⟩ η hη
  have hq' : ∀ z, q z = holderQuot γ f z := hq
  have hf : IsLittleHolder γ f := by
    have : (q : I × I → ℝ) = holderQuot γ f := funext hq'
    rw [IsLittleHolder, ← this]
    exact q.continuous
  obtain ⟨d, hd, hd1, hfd⟩ := small_quot hγ hf (ε := η / 4) (by linarith)
  -- The extension of `f` to the line by the clamp keeps the bound at distances at most `d`.
  have hFd : ∀ a b : ℝ, |a - b| ≤ d → |f (Set.projIcc (0 : ℝ) 1 zero_le_one a) -
      f (Set.projIcc (0 : ℝ) 1 zero_le_one b)| ≤ η / 4 * |a - b| ^ γ := by
    intro a b hab
    have h := Set.abs_projIcc_sub_projIcc (zero_le_one' ℝ) (c := a) (d := b)
    exact (hfd _ _ (h.trans hab)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) h hγ.le) (by linarith))
  obtain ⟨g, hg, hgd, hgF⟩ := exists_smooth
    (F := fun t => f (Set.projIcc (0 : ℝ) 1 zero_le_one t)) (f.continuous.comp continuous_projIcc)
    hd (by linarith : (0 : ℝ) ≤ η / 4) hγ.le hFd
  have hgF' : ∀ x : I, |g x - f x| ≤ η / 4 * d ^ γ := fun x => by
    have h1 := hgF x
    simp only [Set.projIcc_val] at h1
    exact h1
  let gI : C(I, ℝ) := ⟨fun x => g x, hg.continuous.comp continuous_subtype_val⟩
  have hgI : IsLittleHolder γ gI := smooth_isLittleHolder hγ hγ1 hg fun _ => rfl
  -- Near the diagonal both quotients are small; away from it the uniform bound suffices.
  have hdiff : ∀ x y : I, |(gI x - f x) - (gI y - f y)| ≤ η / 2 * |(x : ℝ) - y| ^ γ := by
    intro x y
    show |(g x - f x) - (g y - f y)| ≤ _
    rcases le_or_gt |(x : ℝ) - y| d with hxy | hxy
    · have h1 := hgd x y hxy
      have h2 := hfd x y hxy
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    · have h1 := hgF' x
      have h2 := hgF' y
      have h3 : η / 4 * d ^ γ ≤ η / 4 * |(x : ℝ) - y| ^ γ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hxy.le hγ.le) (by linarith)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
  have hdist : dist ((gI, (⟨holderQuot γ gI, hgI⟩ : C(I × I, ℝ))) : C(I, ℝ) × C(I × I, ℝ))
      (f, q) < η := by
    rw [Prod.dist_eq, max_lt_iff, ContinuousMap.dist_lt_iff hη, ContinuousMap.dist_lt_iff hη]
    constructor
    · intro x
      show |g x - f x| < η
      calc |g x - f x| ≤ η / 4 * d ^ γ := hgF' x
        _ ≤ η / 4 * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one hd.le hd1 hγ.le) (by linarith)
        _ < η := by linarith
    · rintro ⟨x, y⟩
      show |holderQuot γ gI (x, y) - q (x, y)| < η
      rw [hq']
      exact (quot_sub_le hγ (by linarith) gI f hdiff (x, y)).trans_lt (by linarith)
  exact ⟨⟨(gI, ⟨holderQuot γ gI, hgI⟩), fun _ => rfl⟩, hdist, g, hg, fun _ => rfl⟩

end ArwInterface
