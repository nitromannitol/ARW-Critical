/-
`NearThresholdPiece` (o.82-86): the laws at `ρ_⋆` itself and `c:critical`.
-/
import HighDimSeeded.Lower.Cuts.Near
import HighDimSeeded.UpperTrialsRoot

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower.LowerCut

/-- Above density `1` the product of the coins is not a probability, and the model has no mass. -/
private lemma theta_of_one_lt (d : ℕ) (lam : ℝ) {ρ : ℝ} (h : 1 < ρ) : theta d lam ρ = 0 := by
  have h0 : (Measure.infinitePi fun _ : Site d => coin ρ) = 0 := by
    unfold Measure.infinitePi
    rw [dite_eq_right]
    intro hp
    have h1 := (hp 0).measure_univ
    have h2 : coin ρ Set.univ = ENNReal.ofReal ρ := by
      simp [coin, ENNReal.ofReal_of_nonpos (by linarith : 1 - ρ ≤ 0)]
    rw [h2, ENNReal.ofReal_eq_one] at h1
    linarith
  unfold theta ArwThreshold.law
  rw [h0, Measure.zero_prod, measureReal_def]
  simp

private lemma rhoStar_nonneg (d : ℕ) (lam : ℝ) : 0 ≤ rhoStar d lam :=
  Real.sInf_nonneg fun _ hx => hx.1.1

private lemma theta_small (mono : ThetaMonoStmt) (surv : NearSurvivalStatement) {lam : ℝ}
    (hlam : 0 < lam) (j : ℕ) :
    Tendsto (fun d => theta d lam (rhoStar d lam) / tauOf d ^ j) atTop (𝓝 0) := by
  have hs : 0 < sOf lam := by
    unfold sOf
    positivity
  have hδ : Tendsto (fun d => tauOf d ^ (j + 1)) atTop (𝓝 0) := by
    simpa using tauOf_tendsto.pow (j + 1)
  have h := surv lam hlam (j + 1) (fun d => tauOf d ^ (j + 1)) hδ
    (Eventually.of_forall fun _ => le_rfl)
  have hpos : (0 : ℝ) < 1 / sOf lam := by positivity
  have hup : 1 / sOf lam < 2 / sOf lam := by
    gcongr
    norm_num
  refine squeeze_zero' (g := fun d => 2 / sOf lam * tauOf d) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have := tauOf_pos hd
    exact div_nonneg measureReal_nonneg (by positivity)
  · filter_upwards [eventually_ge_atTop 1, h.eventually (eventually_gt_nhds hpos),
      h.eventually (eventually_le_nhds hup)] with d hd h1 h2
    have hτ := tauOf_pos hd
    have hτj : 0 < tauOf d ^ (j + 1) := pow_pos hτ _
    have hθ : 0 < theta d lam (rhoStar d lam + tauOf d ^ (j + 1)) := by
      have := mul_pos h1 hτj
      rwa [div_mul_cancel₀ _ hτj.ne'] at this
    have hle1 : rhoStar d lam + tauOf d ^ (j + 1) ≤ 1 := by
      by_contra hc
      rw [theta_of_one_lt d lam (not_le.1 hc)] at hθ
      exact lt_irrefl _ hθ
    have h0 := rhoStar_nonneg d lam
    have hm := mono d lam hd hlam (rhoStar d lam) (rhoStar d lam + tauOf d ^ (j + 1))
      ⟨h0, by linarith⟩ ⟨by linarith, hle1⟩ (by linarith)
    rw [div_le_iff₀ (pow_pos hτ j)]
    refine hm.trans ?_
    rw [div_le_iff₀ hτj] at h2
    refine h2.trans_eq ?_
    rw [pow_succ]
    ring
  · simpa using tauOf_tendsto.const_mul (2 / sOf lam)

/-- The limit of the tail at `a = 0`, `x = 1`. -/
private lemma tailLimit_zero {lam : ℝ} (hlam : 0 < lam) :
    tailLimit lam 0 1 = 1 / Real.sqrt (Real.pi * lam) := by
  have hint : (∫ y in Set.Ioi (1 : ℝ),
      y ^ (-(3 / 2) : ℝ) * Real.exp (-((0 : ℝ) ^ 2 * y) / (4 * sOf lam * uOf lam))) = 2 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, neg_zero,
      zero_div, Real.exp_zero, mul_one]
    rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos, Real.one_rpow]
    norm_num
  have hus : uOf lam / sOf lam = lam⁻¹ := by
    unfold uOf sOf
    have : (1 + lam) ≠ 0 := by positivity
    field_simp
    ring
  unfold tailLimit
  rw [hint, hus, Real.sqrt_inv, Real.sqrt_mul Real.pi_pos.le]
  have h1 : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hlam).ne'
  have h2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  simp only [max_self, zero_div, zero_add]
  field_simp

private lemma tail_at (tail : NearTailStatement) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (hk : ∀ᶠ d in atTop, (n d : ℝ) ≤ (2 * d : ℝ) ^ (2 * k)) :
    Tendsto (fun d => Real.sqrt (n d) *
        (law d lam (rhoStar d lam)).real {ω | (n d : ℕ∞) ≤ J ω})
      atTop (𝓝 (1 / Real.sqrt (Real.pi * lam))) ∧
    Tendsto (fun d => Real.sqrt (n d) *
        (law d lam (rhoStar d lam)).real {ω | (n d : ℕ∞) ≤ R ω})
      atTop (𝓝 (1 / Real.sqrt (Real.pi * lam))) := by
  have h := tail lam hlam k n hn hk (fun d => rhoStar d lam) 0 (by simp) 1 one_pos
  have hev : ∀ (m : ℕ) (X : ℕ∞), ENNReal.ofReal (1 * m) ≤ (X : ℝ≥0∞) ↔ (m : ℕ∞) ≤ X := by
    intro m X
    rw [one_mul, ENNReal.ofReal_natCast, ← ENat.toENNReal_le, ENat.toENNReal_coe]
  simp only [hev, tailLimit_zero hlam] at h
  exact h

theorem NearThresholdPiece_holds : NearThresholdPiece := by
  intro mono surv tail
  refine ⟨fun lam hlam => ⟨theta_small mono surv hlam,
      fun k n hn hk => tail_at tail hlam k n hn hk⟩,
    fun lam hlam => ⟨theta_small mono surv hlam, ?_, ?_, ?_⟩⟩
  · intro k n hn hk ε hε
    have hk2 : ∀ᶠ d in atTop, (n d : ℝ) ≤ (2 * d : ℝ) ^ (2 * k) := by
      filter_upwards [hk, eventually_ge_atTop 1] with d hd h1
      have : (1 : ℝ) ≤ d := by exact_mod_cast h1
      exact hd.trans (pow_le_pow_right₀ (by linarith) (by omega))
    obtain ⟨hJ, hR⟩ := tail_at tail hlam k n hn hk2
    have hlt : 1 / Real.sqrt (Real.pi * lam) < 1 / Real.sqrt (Real.pi * lam) + ε := by linarith
    filter_upwards [hJ.eventually (eventually_le_nhds hlt),
      hR.eventually (eventually_le_nhds hlt)] with d h1 h2
    exact ⟨h1, h2⟩
  · intro n hn h6
    refine tail_at tail hlam 3 n hn ?_
    filter_upwards [h6.eventually (eventually_le_nhds one_pos), eventually_ge_atTop 1] with d hd h1
    have hτ := tauOf_pos h1
    have hcancel : (2 * d : ℝ) ^ (2 * 3) * tauOf d ^ 6 = 1 := by
      have : (2 * d : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast h1
        positivity
      rw [show 2 * 3 = 6 by norm_num, ← mul_pow]
      unfold tauOf
      rw [mul_one_div_cancel this, one_pow]
    refine le_of_mul_le_mul_right ?_ (pow_pos hτ 6)
    rw [hcancel]
    exact hd
  · intro δ hδ0 hδ3
    refine surv lam hlam 3 δ hδ0 ?_
    filter_upwards [hδ3.eventually_ge_atTop 1, eventually_ge_atTop 1] with d hd h1
    rwa [le_div_iff₀ (pow_pos (tauOf_pos h1) 3), one_mul] at hd

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.NearThresholdPiece_holds
