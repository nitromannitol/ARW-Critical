import D4.PieceDefs
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# General facts on centred Gaussian variables, used by the coupling
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace D4

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma S14_coupling_cauchy {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hfa : ∫ ω, f ω ^ 2 ∂P ≤ a ^ 2) (hgb : ∫ ω, g ω ^ 2 ∂P ≤ b ^ 2) :
    |∫ ω, f ω * g ω ∂P| ≤ a * b := by
  have hf2 : Integrable (fun ω => f ω ^ 2) P := hf.integrable_sq
  have hg2 : Integrable (fun ω => g ω ^ 2) P := hg.integrable_sq
  have hfg : Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg
  have key : ∀ t : ℝ, 0 ≤ (∫ ω, g ω ^ 2 ∂P) * (t * t)
      + (-2 * ∫ ω, f ω * g ω ∂P) * t + ∫ ω, f ω ^ 2 ∂P := by
    intro t
    have h0 : 0 ≤ ∫ ω, (f ω - t * g ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have e : (fun ω => (f ω - t * g ω) ^ 2)
        = fun ω => ((t * t) * g ω ^ 2 + (-2 * t) * (f ω * g ω)) + f ω ^ 2 := by
      funext ω; ring
    have i1 : Integrable (fun ω => (t * t) * g ω ^ 2) P := hg2.const_mul _
    have i2 : Integrable (fun ω => (-2 * t) * (f ω * g ω)) P := hfg.const_mul _
    have i3 : Integrable (fun ω => (t * t) * g ω ^ 2 + (-2 * t) * (f ω * g ω)) P := i1.add i2
    rw [e, integral_add i3 hf2, integral_add i1 i2, integral_const_mul, integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  have h1 : (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * (∫ ω, g ω ^ 2 ∂P) := by nlinarith
  have h2 : (∫ ω, f ω ^ 2 ∂P) * (∫ ω, g ω ^ 2 ∂P) ≤ a ^ 2 * b ^ 2 :=
    mul_le_mul hfa hgb (integral_nonneg fun ω => sq_nonneg _) (sq_nonneg a)
  exact abs_le_of_sq_le_sq (by rw [mul_pow]; linarith) (mul_nonneg ha hb)

lemma S14_coupling_sumSq {α : Type*} (s : Finset α) (f : α → Ω → ℝ)
    (hf : ∀ a ∈ s, MemLp (f a) 2 P) (c b : α → ℝ) (hb : ∀ a ∈ s, 0 ≤ b a)
    (hfb : ∀ a ∈ s, c a ≠ 0 → ∫ ω, f a ω ^ 2 ∂P ≤ b a ^ 2) :
    ∫ ω, (∑ a ∈ s, c a * f a ω) ^ 2 ∂P ≤ (∑ a ∈ s, |c a| * b a) ^ 2 := by
  have hint : ∀ a ∈ s, ∀ a' ∈ s, Integrable (fun ω => (c a * f a ω) * (c a' * f a' ω)) P :=
    fun a ha a' ha' => ((hf a ha).const_mul (c a)).integrable_mul ((hf a' ha').const_mul (c a'))
  have e : ∫ ω, (∑ a ∈ s, c a * f a ω) ^ 2 ∂P
      = ∑ a ∈ s, ∑ a' ∈ s, ∫ ω, (c a * f a ω) * (c a' * f a' ω) ∂P := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun a ha => integral_finsetSum _ (hint a ha)
    · exact fun a ha => integrable_finsetSum _ (hint a ha)
  rw [e, sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a' ha' => ?_
  have e2 : ∫ ω, (c a * f a ω) * (c a' * f a' ω) ∂P = (c a * c a') * ∫ ω, f a ω * f a' ω ∂P := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  rw [e2]
  by_cases h : c a = 0
  · simp [h]
  by_cases h' : c a' = 0
  · simp [h']
  calc (c a * c a') * ∫ ω, f a ω * f a' ω ∂P
      ≤ |(c a * c a') * ∫ ω, f a ω * f a' ω ∂P| := le_abs_self _
    _ = |c a| * |c a'| * |∫ ω, f a ω * f a' ω ∂P| := by rw [abs_mul, abs_mul]
    _ ≤ |c a| * |c a'| * (b a * b a') :=
        mul_le_mul_of_nonneg_left (S14_coupling_cauchy (hf a ha) (hf a' ha') (hb a ha) (hb a' ha')
          (hfb a ha h) (hfb a' ha' h')) (by positivity)
    _ = (|c a| * b a) * (|c a'| * b a') := by ring

lemma S14_coupling_gsum {T σ : Type*} [Fintype σ] {Y : T → Ω → ℝ} (hY : IsGaussianProcess Y P)
    (m : σ → T) (c : σ → ℝ) : HasGaussianLaw (fun ω => ∑ a, c a * Y (m a) ω) P := by
  have h := (hY.comp_right m).hasGaussianLaw Finset.univ
  have h2 := h.map_fun (∑ a : σ, c a • ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : (Finset.univ : Finset σ) => ℝ) ⟨a, Finset.mem_univ a⟩)
  refine h2.congr (ae_of_all _ fun ω => ?_)
  simp

lemma S14_coupling_law {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : ∫ ω, X ω ∂P = 0) :
    P.map X = gaussianReal 0 (∫ ω, X ω ^ 2 ∂P).toNNReal := by
  rw [hX.map_eq_gaussianReal, h0, variance_of_integral_eq_zero hX.aemeasurable h0]

lemma S14_coupling_cexp {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : ∫ ω, X ω ∂P = 0) :
    ∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂P
      = Complex.exp (-((∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) / 2) := by
  have h := charFun_gaussianReal (μ := 0) (v := (∫ ω, X ω ^ 2 ∂P).toNNReal) 1
  rw [← S14_coupling_law hX h0, charFun_apply_real, integral_map hX.aemeasurable
    (by fun_prop)] at h
  have hv : (((∫ ω, X ω ^ 2 ∂P).toNNReal : ℝ) : ℂ) = ((∫ ω, X ω ^ 2 ∂P : ℝ) : ℂ) := by
    rw [Real.coe_toNNReal _ (integral_nonneg fun ω => sq_nonneg _)]
  simp only [Complex.ofReal_one, one_mul, one_pow, mul_one, Complex.ofReal_zero, mul_zero,
    zero_mul, zero_sub, hv] at h
  rw [h, neg_div]

/-- Twelfth absolute moment of the standard Gaussian. -/
noncomputable def S14_coupling_m12 : ℝ := ∫ x, |x| ^ 12 ∂(gaussianReal 0 1)

lemma S14_coupling_m12_nonneg : 0 ≤ S14_coupling_m12 :=
  integral_nonneg fun x => by positivity

lemma S14_coupling_pow12 {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : ∫ ω, X ω ∂P = 0) :
    Integrable (fun ω => |X ω| ^ 12) P ∧
      ∫ ω, |X ω| ^ 12 ∂P = (∫ ω, X ω ^ 2 ∂P) ^ 6 * S14_coupling_m12 := by
  have hv0 : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  refine ⟨?_, ?_⟩
  · have h := (hX.memLp (p := 12) (by simp)).integrable_norm_pow (p := 12) (by norm_num)
    simpa [Real.norm_eq_abs] using h
  · set v := ∫ ω, X ω ^ 2 ∂P with hv
    have h1 : ∫ ω, |X ω| ^ 12 ∂P = ∫ x, |x| ^ 12 ∂(P.map X) := by
      rw [integral_map hX.aemeasurable (by fun_prop)]
    have h2 : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v.toNNReal := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      apply NNReal.eq
      simp [Real.sq_sqrt hv0, Real.coe_toNNReal _ hv0]
    rw [h1, S14_coupling_law hX h0, ← hv, ← h2, integral_map (by fun_prop) (by fun_prop)]
    have h3 : (fun x : ℝ => |Real.sqrt v * x| ^ 12) = fun x => v ^ 6 * |x| ^ 12 := by
      funext x
      rw [abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg v)]
      congr 1
      rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, Real.sq_sqrt hv0]
    rw [h3, integral_const_mul]
    rfl

end D4
