/-
The bound of the mean number of particles on every finite set: Jensen's inequality for the number
of marked edges under the law given the minimality event, `eq:gain`, `eq:neg` and `eq:detcost`.
Lines of the text: l.247-251 of driven.tex.
-/
import HighDim.Strict.Pieces
import ArwStacks.SelectionProb
import ArwStacks.AllMeasurable
import ArwStacks.BitLawsStationary
import ArwStacks.BNet

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim.Strict

private lemma FiniteFrom_fac_pos (d : ℕ) [NeZero d] : 0 < fac d := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have h2 : (0 : ℝ) < 2 * d := by linarith
  have ha : (1 : ℝ) / (2 * d) ≤ 1 := by rw [div_le_one h2]; linarith
  have ha0 : (0 : ℝ) ≤ 1 / (2 * d) := by positivity
  have hb0 : (0 : ℝ) ≤ hit (2 * d) := by unfold hit; nlinarith
  have hb1 : hit (2 * d) ≤ 1 := by
    unfold hit; nlinarith [sq_nonneg (1 - 1 / (2 * (d : ℝ)))]
  have hb2 : hit (2 * d) ^ 2 ≤ 1 := pow_le_one₀ hb0 hb1
  have he : (0 : ℝ) < Real.exp (-4) := Real.exp_pos _
  have he1 : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  unfold fac
  nlinarith [mul_le_mul_of_nonneg_left hb2 (sub_nonneg.2 he1)]

theorem FiniteFrom_holds : FiniteFrom := by
  intro gain s1 s2 s3 s4 neg all one det lt d _ V
  set net := gridNet d V with hnet
  set ν : Measure (Bits V) := parityBits with hν
  have h1 := gain s1 s2 s3 s4 d V
  have h2 := neg one all d V
  have h3 := det lt d (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) V
  rw [← hnet] at h1 h2
  rw [← hν] at h1
  have hstat : Stationary ν := (BitLawsStationary_holds V).2
  have htr : net.Transient := GridTransient_holds d V
  have : IsProbabilityMeasure ν := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law ν) := by unfold Net.law; infer_instance
  obtain ⟨hdet, -, hG⟩ := (SelectionProb_holds (net := net) (ν := ν)) hstat htr
  have hG0 : net.law ν net.Gev ≠ 0 := by
    rw [hG]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have : IsProbabilityMeasure (net.lawG ν) := cond_isProbabilityMeasure hG0
  have hW : walkM d V = net.P := by
    rw [hnet, GridNetWalk_holds d V]
    rfl
  set M : (∀ _ : V, ℤ → Fin d × Bool) → ℝ := fun e => (marks net.head (two e) : ℝ) with hM
  have htwo : Measurable fun e : (∀ _ : V, ℤ → Fin d × Bool) => two e :=
    Measurable.of_eval fun i =>
      ((measurable_pi_apply (0 : ℤ)).comp (measurable_pi_apply i)).prodMk
        ((measurable_pi_apply (-1 : ℤ)).comp (measurable_pi_apply i))
  have hMm : Measurable M :=
    (Measurable.of_discrete (f := fun t : V → (Fin d × Bool) × (Fin d × Bool) =>
      (marks net.head t : ℝ))).comp htwo
  have hM0 : ∀ e, 0 ≤ M e := fun e => Nat.cast_nonneg _
  have hMi : Integrable (fun ω : Env (fun _ : V => Fin d × Bool) => M ω.1) (net.lawG ν) := by
    obtain ⟨C, hC⟩ := Finite.exists_le fun t : V → (Fin d × Bool) × (Fin d × Bool) =>
      ‖(marks net.head t : ℝ)‖
    exact Integrable.of_bound (hMm.comp measurable_fst).aestronglyMeasurable C
      (ae_of_all _ fun ω => hC (two ω.1))
  have hexp1 : ∀ e, Real.exp (-4 * M e) ≤ 1 := fun e =>
    Real.exp_le_one_iff.2 (by nlinarith [hM0 e])
  have hEm : Measurable fun e => Real.exp (-4 * M e) := (hMm.const_mul _).exp
  have hEi : ∀ (μ : Measure (Env (fun _ : V => Fin d × Bool))), IsFiniteMeasure μ →
      Integrable (fun ω => Real.exp (-4 * M ω.1)) μ := by
    intro μ _
    refine Integrable.of_bound (hEm.comp measurable_fst).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hexp1 _
  -- Jensen
  have hJ : Real.exp (∫ ω, -4 * M ω.1 ∂net.lawG ν) ≤ ∫ ω, Real.exp (-4 * M ω.1) ∂net.lawG ν :=
    ConvexOn.map_integral_le (g := Real.exp) convexOn_exp Real.continuous_exp.continuousOn
      isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) (hMi.const_mul (-4))
      (hEi _ inferInstance)
  -- the conditional mean against the unconditional one
  have hcond : ∫ ω, Real.exp (-4 * M ω.1) ∂net.lawG ν
      ≤ (1 - net.P).det⁻¹ * fac d ^ edges d V := by
    have hset : ∫ ω in net.Gev, Real.exp (-4 * M ω.1) ∂net.law ν
        ≤ fac d ^ edges d V := by
      refine (setIntegral_le_integral (hEi _ inferInstance)
        (ae_of_all _ fun ω => (Real.exp_pos _).le)).trans ?_
      have : ∫ ω, Real.exp (-4 * M ω.1) ∂net.law ν
          = ∫ e, Real.exp (-4 * M e) ∂net.dirLaw := by
        unfold Net.law
        rw [integral_fun_fst (fun e => Real.exp (-4 * M e)), probReal_univ, one_smul]
      rw [this]
      exact h2
    unfold Net.lawG ProbabilityTheory.cond
    rw [integral_smul_measure, hG, ENNReal.toReal_inv, ENNReal.toReal_ofReal hdet.le, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hset (inv_nonneg.2 hdet.le)
  have hfac : 0 < fac d := FiniteFrom_fac_pos d
  have hlog := Real.log_le_log (Real.exp_pos _) (hJ.trans hcond)
  rw [Real.log_exp, integral_const_mul,
    Real.log_mul (inv_ne_zero hdet.ne') (pow_ne_zero _ hfac.ne'), Real.log_inv,
    Real.log_pow] at hlog
  rw [hW] at h3
  refine le_trans ?_ h1
  unfold lowV
  have h4 : (V.card : ℝ) * (Real.log 2 / d) = V.card * (Real.log 2 / d) := rfl
  change _ ≤ (V.card : ℝ) / 2 + (∫ ω, M ω.1 ∂net.lawG ν) / 9
  linarith

end ArwHighDim.Strict

