/-
The splitting of the jump law: the step law conditioned beyond `ρ_{n-1}` is the mixture of its local
part, of the long-jump component and of a rest of positive mass (Lemma 2).
-/
import LongRange.SplitComp

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

open Split

/-- **SplitPiece.** -/
theorem SplitPiece_holds : SplitPiece := by
  intro d lam c₀ C₀ α hS n hn sc
  have := step_prob hS
  have hε0 := eps_pos hS
  have hP := step_le hS
  have hc0 : 0 < c₀ := hS.2.2.1.1
  have hα0 : 0 < α := hS.2.2.2.1.1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hS.1
  set ε := eps d α with hε
  set loc : Set (Site d) := locSet d sc n with hloc
  set D : Measure (Site d) := dLaw d sc (n - 1) with hD
  have : IsProbabilityMeasure D := d_prob hS _
  have hDp : ∀ m, IsProbabilityMeasure (dLaw d sc m) := d_prob hS
  have := hDp n
  set A : ℕ → Set (Site d) := fun m => {y | rho d m < euclNorm y} with hA
  set T : ℕ → ℝ := fun m => tailMass d α (rho d m) with hT
  have hT0 : ∀ m, 0 < T m := tail_pos hS
  have hTlo : ∀ m, 1 ≤ m → c₀ * rho d m ^ (-α) ≤ T m := fun m hm =>
    (tail_bounds hS _ (one_le_rho d m hm)).1
  have hDat : ∀ m y, y ∈ A m → (dLaw d sc m).real {y} = stepP α y / T m := fun m y hy =>
    d_real hS m y hy
  have hDat0 : ∀ m y, y ∉ A m → (dLaw d sc m).real {y} = 0 := fun m y hy => d_real0 m y hy
  have h1pg : 1 - pN d sc n ≤ gOf lam / 8 := one_sub_p hS n hn
  have hg1 : gOf lam ≤ 1 / 2 := by
    have hlam : 0 < lam := hS.2.1
    have : 0 ≤ lam / (1 + lam) := div_nonneg hlam.le (by linarith)
    rw [gOf, uOf, sOf]
    linarith
  obtain ⟨hom0, hzp, hcp, hle, hstrict⟩ := comp_facts hS n hn
  have hθ := theta_bound hS n hn
  set p : ℝ := pN d sc n with hp
  set om : ℝ := omegaN d sc n with hom
  have hpD : p = D.real loc := rfl
  have hp78 : 1 - gOf lam / 8 ≤ p := by linarith
  have hp15 : 15 / 16 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have h1p : 1 - p = D.real locᶜ := by
    rw [measureReal_compl .of_discrete, probReal_univ, hpD]
  have hDloc : D loc = ENNReal.ofReal p := by rw [hpD, ofReal_measureReal]
  have hDlocc : D locᶜ = ENNReal.ofReal (1 - p) := by rw [h1p, ofReal_measureReal]
  have hsub : ∀ w ∈ wBox d sc n,
      (D.restrict locᶜ - ENNReal.ofReal om • compLaw d sc n w) Set.univ
          = ENNReal.ofReal (1 - p - om) ∧
        (D.restrict locᶜ - ENNReal.ofReal om • compLaw d sc n w)
          + ENNReal.ofReal om • compLaw d sc n w = D.restrict locᶜ := by
    intro w hw
    have := hcp w
    have : IsFiniteMeasure (ENNReal.ofReal om • compLaw d sc n w) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    refine ⟨?_, Measure.sub_add_cancel_of_le (hle w hw)⟩
    rw [Measure.sub_apply .univ (hle w hw), Measure.restrict_apply_univ, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one, hDlocc, ← ENNReal.ofReal_sub _ hom0]
  have h1po : 0 < 1 - p - om := by linarith
  have h1p0 : 0 < 1 - p := by linarith
  have hne1 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hne2 : ENNReal.ofReal (1 - p - om) ≠ 0 := (ENNReal.ofReal_pos.2 h1po).ne'
  have hne3 : ENNReal.ofReal (1 - p) ≠ 0 := (ENNReal.ofReal_pos.2 h1p0).ne'
  have hvD : ENNReal.ofReal p • vLaw d sc n = D.restrict loc := by
    show ENNReal.ofReal p • ((D loc)⁻¹ • D.restrict loc) = _
    rw [hDloc, smul_smul, ENNReal.mul_inv_cancel hne1 ENNReal.ofReal_ne_top, one_smul]
  have hres1 : ∀ w ∈ wBox d sc n, resLaw d sc n w = (ENNReal.ofReal (1 - p - om))⁻¹ •
      (D.restrict locᶜ - ENNReal.ofReal om • compLaw d sc n w) := fun w hw => by
    rw [resLaw, ite_eq_left hw]
  have hres2 : ∀ w ∉ wBox d sc n, resLaw d sc n w = cond D locᶜ := fun w hw => by
    rw [resLaw, ite_eq_right hw]
  refine ⟨hDp _, hDp _, ?_, hzp, ?_, ?_, hp15, hp78, hom0, hstrict, ?_, ?_, ?_, ?_, ?_⟩
  · exact cond_isProbabilityMeasure (show D loc ≠ 0 by rw [hDloc]; exact hne1)
  · refine ⟨?_⟩
    unfold catLaw
    rw [← hp, ← hom]
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0.le hom0, ← ENNReal.ofReal_add (add_nonneg hp0.le hom0) h1po.le,
      ← ENNReal.ofReal_one]
    congr 1
    ring
  · intro w
    by_cases hw : w ∈ wBox d sc n
    · refine ⟨?_⟩
      rw [hres1 w hw, Measure.smul_apply, (hsub w hw).1, smul_eq_mul,
        ENNReal.inv_mul_cancel hne2 ENNReal.ofReal_ne_top]
    · rw [hres2 w hw]
      exact cond_isProbabilityMeasure (show D locᶜ ≠ 0 by rw [hDlocc]; exact hne3)
  · intro w hw
    rw [hvD, hres1 w hw, smul_smul, ENNReal.mul_inv_cancel hne2 ENNReal.ofReal_ne_top, one_smul,
      add_assoc, add_comm (ENNReal.ofReal om • compLaw d sc n w), (hsub w hw).2,
      Measure.restrict_add_restrict_compl .of_discrete]
  · intro w hw
    rw [hvD, hres2 w hw, ProbabilityTheory.cond, hDlocc, smul_smul,
      ENNReal.mul_inv_cancel hne3 ENNReal.ofReal_ne_top, one_smul,
      Measure.restrict_add_restrict_compl .of_discrete]
  · intro h y
    have h1 : (vLaw d sc n).real {y} ≤ D.real {y} / p := by
      show (cond D loc).real {y} ≤ _
      rw [cond_real, ← hpD, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (measureReal_mono Set.inter_subset_right) hp0.le
    refine h1.trans (div_le_div_of_nonneg_right ?_ hp0.le)
    have hn0 : n - 1 = 0 := by omega
    by_cases hy : y ∈ A 0
    · have hT00 : (dLaw d sc 0).real {y} ≤ ε := by
        have h2 : (A 0)ᶜ ⊆ {0} := fun x hx => by
          have hx' : euclNorm x ≤ 0 := by
            have := not_lt.1 (show ¬ rho d 0 < euclNorm x from hx)
            rwa [rho_zero] at this
          funext i
          have := (coord x i).trans hx'
          exact_mod_cast abs_nonpos_iff.1 this
        have h3 : (stepLaw d α).real {0} = 0 := by
          rw [step_real hS]
          simp [stepP, weight]
        have h4 : (stepLaw d α).real (A 0)ᶜ = 0 :=
          le_antisymm (h3 ▸ measureReal_mono h2) measureReal_nonneg
        rw [measureReal_compl .of_discrete, probReal_univ, sub_eq_zero] at h4
        have h5 : T 0 = 1 := h4.symm
        rw [hDat 0 y hy, h5, div_one]
        exact (hP y).2
      rw [hD, hn0]
      exact hT00
    · rw [hD, hn0, hDat0 0 y hy]
      exact hε0.le
  · intro h y
    have h1 : (vLaw d sc n).real {y} ≤ D.real {y} / p := by
      show (cond D loc).real {y} ≤ _
      rw [cond_real, ← hpD, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (measureReal_mono Set.inter_subset_right) hp0.le
    refine h1.trans ?_
    have e : ε / (c₀ * p * 2 ^ (n - 1)) = ε / (c₀ * 2 ^ (n - 1)) / p := by
      rw [div_div]
      ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hp0.le
    have hn1 : 1 ≤ n - 1 := by omega
    by_cases hy : y ∈ A (n - 1)
    · set ρ := rho d (n - 1) with hρ
      have hρ1 : 1 ≤ ρ := one_le_rho d _ hn1
      have hρ0 : 0 < ρ := one_pos.trans_le hρ1
      have hy1 : ρ < euclNorm y := hy
      have hne : y ≠ 0 := by
        intro h0
        have h2 : euclNorm (0 : Site d) = 0 := by simp [euclNorm]
        rw [h0, h2] at hy1
        linarith
      have hρd : ρ ^ d = 2 ^ (n - 1) := by
        rw [hρ, rho, ite_eq_right (by omega), ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          div_mul_cancel₀ _ hdR.ne', Real.rpow_natCast]
      have h2 : stepP α y ≤ ε * (ρ ^ (-α) * (ρ ^ d)⁻¹) := by
        rw [stepP, weight, ite_eq_right hne]
        refine mul_le_mul_of_nonneg_left ?_ hε0.le
        refine (Real.rpow_le_rpow_of_nonpos hρ0 hy1.le (by linarith)).trans_eq ?_
        rw [show -((d : ℝ) + α) = -α + -(d : ℝ) by ring, Real.rpow_add hρ0,
          Real.rpow_neg hρ0.le (d : ℝ), Real.rpow_natCast]
      rw [hD, hDat _ _ hy, div_le_iff₀ (hT0 _)]
      have h3 := mul_le_mul_of_nonneg_left (hTlo _ hn1)
        (show 0 ≤ ε / (c₀ * 2 ^ (n - 1)) by positivity)
      refine h2.trans (le_trans (le_of_eq ?_) h3)
      rw [← hρ, hρd]
      field_simp
    · rw [hD, hDat0 _ _ hy]
      positivity
  · exact hθ

end Short
end ArwLongrange
