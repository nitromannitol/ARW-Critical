/-
The column `E[e^{-tJ}; the bits after the drive are y]` is a slice of the chain with the weight
`e^{-tw}` on the letters. It lies below the law of the bits, and the projections at that weight
are nonnegative on it.
-/
import Hyperuniformity.ProjSteps
import Hyperuniformity.PenaltyNeg
import Hyperuniformity.Iter

open MeasureTheory
open scoped ENNReal NNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower

open Sys

theorem dampColumn_holds : SharedUsed → RestUsed → TimeZeroLaw → LabelledRealizes →
    WeightFacts → DampColumn := by
  intro sh rs _ lr wf S w h t
  -- the stationary stacks
  have sh0 := sh
  obtain ⟨hall, -⟩ := sh
  obtain ⟨hm, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbs, -, -⟩ :=
    hall S (iidBits S.s)
  have hstat : Stationary (iidBits S.s) := hbs.1 S.s
  have hprob : IsProbabilityMeasure S.law := S.law_prob
  obtain ⟨-, -, -, hap, -, -, -, -, -, -⟩ := rs S (iidBits S.s)
  have hev : Measurable fun p : (ℤ → Bool) × ℤ => p.1 p.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  have hfin : Measurable (S.finalBits h) := Measurable.of_eval fun i =>
    hev.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp (hm.2.2.2.1 (S.int h))))
  have hb0 : Measurable (bits0 : Env S.A → S.V → Bool) := Measurable.of_eval fun i =>
    (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd)
  -- the integrand
  have hJ : Integrable (S.rew w h) S.law := S.rew_integrable sh0 rs w h
  have hdamp : S.damp w h t = fun ω => Real.exp (-((t : ℝ) * S.rew w h ω)) := by
    funext ω
    unfold damp
    rw [S.reward_eq, ENNReal.toReal_ofReal (S.rew_nonneg w h ω), neg_mul]
  have hle : ∀ ω, Real.exp (-((t : ℝ) * S.rew w h ω)) ≤ 1 := fun ω =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg t.coe_nonneg (S.rew_nonneg w h ω)))
  have hint : Integrable (fun ω => Real.exp (-((t : ℝ) * S.rew w h ω))) S.law :=
    Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable (hJ.1.const_mul (t : ℝ)).neg) 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hle ω)
  -- the column of the chain
  have hr : ∀ i a, S.tiltW w t i a ≤ 1 := S.tiltW_le_one w t.coe_nonneg
  have hpi : ∀ x, S.law.real {ω | bits0 ω = x} = S.piCol x := fun x => by
    have h0 : 0 ≤ S.piCol x :=
      stab_nonneg (wf.1 S _ fun _ _ => le_rfl) (fun ζ _ => S.pchain_ind_nonneg x ζ) _
    have e : S.law {ω | bits0 ω = x} = ENNReal.ofReal (S.piCol x) := by
      rw [S.law_bits, S.piCol_eq_law wf.1]
      exact congrArg _ (lawFrom_eq_stab' S.chainData_admissible _ x)
    rw [measureReal_def, e, ENNReal.toReal_ofReal h0]
  have key : S.dampCol w h t = S.muh (S.tiltW w t) h := by
    funext y
    unfold dampCol muh
    rw [hdamp, ← sum_cells S.law hb0 hint.integrableOn]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [S.ew_stacks lr wf w t.coe_nonneg h x y hJ, hpi]
    rfl
  have hK : S.Kz (S.tiltW w t) (S.dampCol w h t) := key ▸ S.muh_cone wf hr h
  refine ⟨hK.nonneg, fun y => ?_, fun x y =>
    hK.proj x (S.ind y) fun ζ _ => S.pchain_ind_nonneg y ζ⟩
  rw [← S.final_law hstat (hap hstat S.transient (S.int h)) y hb0]
  unfold dampCol
  rw [hdamp]
  refine (setIntegral_mono hint.integrableOn (integrable_const (1 : ℝ)).integrableOn hle).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_one]

end ArwLower
