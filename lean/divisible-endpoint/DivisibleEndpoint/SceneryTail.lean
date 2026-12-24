/-
The walk being fixed, the probability over the masses that the payoff up to time `n` is
positive: the masses are cut at `√n` and centred, the sixth moment of the resulting sum is
bounded, and the parts above `√n` are bounded in mean.
-/
import DivisibleEndpoint.Statements
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DivisibleEndpoint

universe u

/-- The cut mass, kept above `-M`. -/
private noncomputable def clamp (M : ℝ) (n : ℕ) (z : ℝ) : ℝ := max (cut n z) (-M)

private lemma measurable_clamp (M : ℝ) (n : ℕ) : Measurable (clamp M n) :=
  (measurable_id.min measurable_const).max measurable_const

private lemma abs_clamp_le (M : ℝ) (n : ℕ) (z : ℝ) : |clamp M n z| ≤ Real.sqrt n + |M| := by
  have h0 : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
  have h1 : clamp M n z ≤ Real.sqrt n + |M| :=
    max_le (le_trans (min_le_right _ _) (le_add_of_nonneg_right (abs_nonneg M)))
      (le_trans (neg_le_abs M) (le_add_of_nonneg_left h0))
  have h2 : -|M| ≤ clamp M n z :=
    le_trans (neg_le_neg (le_abs_self M)) (le_max_right _ _)
  exact abs_le.2 ⟨by linarith, h1⟩

private lemma cut_ae_eq_clamp {ν : Measure ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hlow : ∀ᵐ z ∂ν, -M ≤ z) (n : ℕ) : cut n =ᵐ[ν] clamp M n := by
  filter_upwards [hlow] with z hz
  have : -M ≤ cut n z := le_min hz (le_trans (neg_nonpos.2 hM) (Real.sqrt_nonneg _))
  exact (max_eq_left this).symm

/-- A sum over the times is a sum over the visited vertices, weighted by the coefficients. -/
private lemma sum_times_eq_sum_coef {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (n : ℕ) (X : ℕ → V) (f : V → ℝ) :
    ∑ k ∈ Finset.range n, f (X k) / G.degree (X k)
      = ∑ v ∈ (Finset.range n).image X, coef G n X v * f v := by
  classical
  rw [Finset.sum_comp (fun v => f v / (G.degree v : ℝ)) X]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : RWRS.localTime n v X = ((Finset.range n).filter fun k => X k = v).card := by
    unfold RWRS.localTime
    congr 1
    exact Finset.filter_congr_decidable _ _ _
  rw [coef, h, nsmul_eq_mul]
  ring

/-- **P3.** -/
theorem sceneryTail : SixthMoment.{u} → SceneryTail.{u} := by
  intro h6 V G _ _ hdeg d hd hbd ν hν M m hlow hcube hm hmneg n hn X
  classical
  have := hν
  set P : Measure (V → ℝ) := RWRS.iidLaw V ν with hPdef
  have hPpi : P = Measure.infinitePi (fun _ : V => ν) := rfl
  have : IsProbabilityMeasure P := by rw [hPpi]; infer_instance
  have hz : Integrable (fun z : ℝ => z) ν := by
    refine Integrable.mono' ((integrable_const 1).add hcube) aestronglyMeasurable_id
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    show |z| ≤ 1 + |z| ^ 3
    rcases le_total |z| 1 with h | h
    · have := pow_nonneg (abs_nonneg z) 3
      linarith
    · have := le_self_pow₀ h (by norm_num : (3 : ℕ) ≠ 0)
      linarith
  -- `M` is nonnegative since the masses are above `-M` and their mean is negative
  have hM : 0 ≤ M := by
    have h1 : ∫ _ : ℝ, -M ∂ν ≤ ∫ z, z ∂ν := integral_mono_ae (integrable_const _) hz hlow
    rw [integral_const, probReal_univ, one_smul, hm] at h1
    linarith
  have hae := cut_ae_eq_clamp hM hlow n
  have hwint : Integrable (clamp M n) ν :=
    Integrable.of_bound (measurable_clamp M n).aestronglyMeasurable _
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_clamp_le M n z)
  set μ : ℝ := cutMean ν n with hμdef
  have hμw : ∫ z, clamp M n z ∂ν = μ := (integral_congr_ae hae).symm
  have hμm : μ ≤ m := by
    rw [hμdef, cutMean, ← hm]
    exact integral_mono (hwint.congr hae.symm) hz fun z => min_le_left _ _
  -- the independent centred variables
  set Y : V → (V → ℝ) → ℝ := fun v ξ => coef G n X v * (clamp M n (ξ v) - μ) with hYdef
  have heval : ∀ (v : V) (f : ℝ → ℝ), Measurable f → ∫ ξ, f (ξ v) ∂P = ∫ z, f z ∂ν := by
    intro v f hf
    have hmp := measurePreserving_eval_infinitePi (fun _ : V => ν) v
    rw [← hPpi] at hmp
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
  have hfm : ∀ v : V, Measurable fun z => coef G n X v * (clamp M n z - μ) := fun v =>
    ((measurable_clamp M n).sub_const μ).const_mul _
  have hYm : ∀ v, Measurable (Y v) := fun v => (hfm v).comp (measurable_pi_apply v)
  have hind : iIndepFun Y P := by
    rw [hPpi]
    exact iIndepFun_infinitePi (P := fun _ : V => ν) hfm
  have hcoef : ∀ v, 0 ≤ coef G n X v := fun v => by unfold coef; positivity
  have hYbd : ∀ v, ∃ C : ℝ, ∀ ξ, |Y v ξ| ≤ C := fun v => by
    refine ⟨coef G n X v * (Real.sqrt n + |M| + |μ|), fun ξ => ?_⟩
    rw [hYdef]
    simp only
    rw [abs_mul, abs_of_nonneg (hcoef v)]
    refine mul_le_mul_of_nonneg_left ?_ (hcoef v)
    exact le_trans (abs_sub _ _) (add_le_add (abs_clamp_le M n _) le_rfl)
  have hY0 : ∀ v, ∫ ξ, Y v ξ ∂P = 0 := fun v => by
    rw [heval v _ (hfm v), integral_const_mul, integral_sub hwint (integrable_const _), hμw,
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hmom : ∀ (k : ℕ) (v : V), ∫ ξ, |Y v ξ| ^ k ∂P = cutMoment ν n k * coef G n X v ^ k := by
    intro k v
    rw [heval v (fun z => |coef G n X v * (clamp M n z - μ)| ^ k)
      ((continuous_abs.measurable.comp (hfm v)).pow_const k), cutMoment, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z h
    rw [h, ← hμdef, abs_mul, abs_of_nonneg (hcoef v), mul_pow, mul_comm]
  set s : Finset V := (Finset.range n).image X with hsdef
  set S : (V → ℝ) → ℝ := fun ξ => ∑ v ∈ s, Y v ξ with hSdef
  have h6S : ∫ ξ, S ξ ^ 6 ∂P ≤ phi G n X (cutMoment ν n 2) (cutMoment ν n 3)
      (cutMoment ν n 4) (cutMoment ν n 6) := by
    refine le_trans (h6 (V → ℝ) P inferInstance V Y hYm hind hYbd hY0 s) (le_of_eq ?_)
    simp only [hmom, ← Finset.mul_sum]
    rfl
  -- the parts above `√n`
  set e : ℝ → ℝ := fun z => max (z - Real.sqrt n) 0 with hedef
  have hem : Measurable e := (measurable_id.sub_const _).max measurable_const
  have heint : Integrable e ν := (hz.sub (integrable_const _)).pos_part
  set E : (V → ℝ) → ℝ := fun ξ => ∑ k ∈ Finset.range n, e (ξ (X k)) with hEdef
  have hekint : ∀ k, Integrable (fun ξ : V → ℝ => e (ξ (X k))) P := fun k => by
    have hmp := measurePreserving_eval_infinitePi (fun _ : V => ν) (X k)
    rw [← hPpi] at hmp
    exact hmp.integrable_comp_of_integrable heint
  have hEint : Integrable E P := integrable_finsetSum _ fun k _ => hekint k
  have hEval : ∫ ξ, E ξ ∂P = n * excessMean ν n := by
    rw [hEdef, integral_finsetSum _ fun k _ => hekint k]
    simp only [heval _ e hem]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rfl
  -- the payoff is at most the centred sum, the drift and the parts above `√n`
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdegR : ∀ v, (1 : ℝ) ≤ G.degree v := fun v => by exact_mod_cast hdeg v
  have hsumc : (n : ℝ) / d ≤ ∑ v ∈ s, coef G n X v := by
    have h := sum_times_eq_sum_coef G n X (fun _ => 1)
    simp only [mul_one] at h
    rw [← h]
    calc (n : ℝ) / d = ∑ _k ∈ Finset.range n, (1 : ℝ) / d := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun k _ =>
          one_div_le_one_div_of_le (lt_of_lt_of_le one_pos (hdegR _))
            (by exact_mod_cast hbd (X k))
  have hpay : ∀ ξ : V → ℝ, RWRS.payoff G ξ n X ≤ S ξ + m * n / d + E ξ := by
    intro ξ
    have h1 : RWRS.payoff G ξ n X
        ≤ (∑ k ∈ Finset.range n, clamp M n (ξ (X k)) / G.degree (X k)) + E ξ := by
      rw [hEdef, RWRS.payoff]
      simp only
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hD := hdegR (X k)
      have hsplit : ξ (X k) ≤ clamp M n (ξ (X k)) + e (ξ (X k)) := by
        have hc : cut n (ξ (X k)) ≤ clamp M n (ξ (X k)) := le_max_left _ _
        have : ξ (X k) ≤ cut n (ξ (X k)) + e (ξ (X k)) := by
          rcases le_total (ξ (X k)) (Real.sqrt n) with h | h
          · rw [cut, min_eq_left h]
            exact le_add_of_nonneg_right (le_max_right _ _)
          · rw [cut, min_eq_right h]
            have := le_max_left (ξ (X k) - Real.sqrt n) 0
            simp only [hedef]
            linarith
        linarith
      refine le_trans (div_le_div_of_nonneg_right hsplit (by positivity)) ?_
      rw [add_div]
      exact add_le_add le_rfl (div_le_self (le_max_right _ _) hD)
    have h2 : (∑ k ∈ Finset.range n, clamp M n (ξ (X k)) / G.degree (X k))
        = S ξ + μ * ∑ v ∈ s, coef G n X v := by
      rw [sum_times_eq_sum_coef G n X (fun v => clamp M n (ξ v)), ← hsdef, hSdef, hYdef]
      simp only
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have h3 : μ * ∑ v ∈ s, coef G n X v ≤ m * n / d := by
      have h4 : μ * ∑ v ∈ s, coef G n X v ≤ μ * (n / d) :=
        mul_le_mul_of_nonpos_left hsumc (by linarith)
      have h5 : μ * (n / d : ℝ) ≤ m * (n / d) :=
        mul_le_mul_of_nonneg_right hμm (by positivity)
      rw [mul_div_assoc]
      linarith
    linarith
  -- Markov's inequality, at the level `a`
  set a : ℝ := -m * n / (2 * d) with hadef
  have hapos : 0 < a := div_pos (mul_pos (neg_pos.2 hmneg) hnpos) (by positivity)
  have hsub : {ξ : V → ℝ | 0 < RWRS.payoff G ξ n X}
      ⊆ {ξ | a ^ 6 ≤ S ξ ^ 6} ∪ {ξ | a ≤ E ξ} := by
    intro ξ hξ
    have h1 := lt_of_lt_of_le hξ (hpay ξ)
    have h2 : m * n / d = -(2 * a) := by rw [hadef]; field_simp
    rcases le_or_gt a (E ξ) with h | h
    · exact Or.inr h
    · have : a ≤ S ξ := by linarith
      exact Or.inl (pow_le_pow_left₀ hapos.le this 6)
  have hSint : Integrable (fun ξ => S ξ ^ 6) P := by
    choose C hC using hYbd
    refine Integrable.of_bound
      ((Finset.measurable_sum s fun v _ => hYm v).pow_const 6).aestronglyMeasurable
      ((∑ v ∈ s, C v) ^ 6) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => hC v ξ)) 6
  have hA : P.real {ξ | a ^ 6 ≤ S ξ ^ 6} ≤ (2 * d / (-m * n)) ^ 6 *
      phi G n X (cutMoment ν n 2) (cutMoment ν n 3) (cutMoment ν n 4) (cutMoment ν n 6) := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ξ => S ξ ^ 6)
      (ae_of_all _ fun ξ => by positivity) hSint (a ^ 6)
    have h2 : (2 * d / (-m * n) : ℝ) = 1 / a := by rw [hadef, one_div_div]
    rw [h2, one_div_pow, one_div_mul_eq_div, le_div_iff₀ (pow_pos hapos 6), mul_comm]
    exact le_trans h1 h6S
  have hB : P.real {ξ | a ≤ E ξ} ≤ 2 * d / (-m) * excessMean ν n := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := E)
      (ae_of_all _ fun ξ => Finset.sum_nonneg fun k _ => le_max_right _ _) hEint a
    rw [hEval] at h1
    have h2 : (2 * d / (-m) * excessMean ν n : ℝ) = n * excessMean ν n / a := by
      have hm0 : -m ≠ 0 := (neg_pos.2 hmneg).ne'
      rw [hadef]
      field_simp
    rw [h2, le_div_iff₀ hapos, mul_comm]
    exact h1
  have hex : 0 ≤ 2 * d / (-m) * excessMean ν n :=
    mul_nonneg (div_nonneg (by positivity) (neg_pos.2 hmneg).le)
      (integral_nonneg fun z => le_max_right _ _)
  calc P {ξ | 0 < RWRS.payoff G ξ n X}
      ≤ P {ξ | a ^ 6 ≤ S ξ ^ 6} + P {ξ | a ≤ E ξ} :=
        le_trans (measure_mono hsub) (measure_union_le _ _)
    _ = ENNReal.ofReal (P.real {ξ | a ^ 6 ≤ S ξ ^ 6})
          + ENNReal.ofReal (P.real {ξ | a ≤ E ξ}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ _ := add_le_add (ENNReal.ofReal_le_ofReal hA) (ENNReal.ofReal_le_ofReal hB)

end DivisibleEndpoint
