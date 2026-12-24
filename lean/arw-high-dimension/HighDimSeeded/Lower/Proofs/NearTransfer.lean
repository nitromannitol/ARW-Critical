/-
`NearTransferPiece` (o.509-510): localization moves the survival and tail laws from `r_h` to `ρ_⋆`.
-/
import HighDimSeeded.Lower.Cuts.Near
import HighDimSeeded.UpperTrialsRoot

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower.LowerCut

private lemma tauOf_le_one {d : ℕ} (hd : 1 ≤ d) : tauOf d ≤ 1 := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold tauOf
  rw [div_le_one (by positivity)]
  linarith

/-- Localization to an order `q`, with the depth `h` of the branching model. -/
private lemma eventually_localized (loc : LocalizationStatement) {lam : ℝ} (hlam : 0 < lam)
    {q h : ℕ} (hq : 4 ≤ q) (hh : 2 * q ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d in atTop, |rhoStar d lam - rh d lam h| ≤ C * tauOf d ^ q := by
  obtain ⟨C, d₀, hC⟩ := loc lam hlam q h hq hh
  refine ⟨|C|, abs_nonneg _, ?_⟩
  filter_upwards [eventually_ge_atTop d₀] with d hd
  refine (hC d hd).trans (mul_le_mul_of_nonneg_right (le_abs_self C) ?_)
  unfold tauOf
  positivity

private lemma nearSurvival (loc : LocalizationStatement) (surv : SurvivalStatement) :
    NearSurvivalStatement := by
  intro lam hlam k δ hδ0 hδk
  obtain ⟨K, hK⟩ : ∃ K, K = max k 3 + 1 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = 4000 * (K + 3) := ⟨_, rfl⟩
  have hkK : k + 1 ≤ K := by omega
  obtain ⟨C, hC0, hloc⟩ := eventually_localized loc hlam (q := K + 2) (h := h)
    (by omega) (by omega)
  set e : ℕ → ℝ := fun d => rhoStar d lam - rh d lam h with he
  have hCτ : Tendsto (fun d => C * tauOf d ^ 2) atTop (𝓝 0) := by
    simpa using (tauOf_tendsto.pow 2).const_mul C
  have hsum : Tendsto (fun d => tauOf d + C * tauOf d ^ 2) atTop (𝓝 0) := by
    simpa using tauOf_tendsto.add hCτ
  have hmain : ∀ᶠ d in atTop, 0 < δ d ∧ |e d| ≤ C * tauOf d ^ 2 * δ d ∧
      tauOf d ^ K ≤ δ d + e d := by
    filter_upwards [eventually_ge_atTop 1, hloc, hδk,
      hsum.eventually (eventually_le_nhds one_pos)] with d hd hl hk hs
    have hτ := tauOf_pos hd
    have hτ1 := tauOf_le_one hd
    have hδ : 0 < δ d := (pow_pos hτ k).trans_le hk
    have hKk : tauOf d ^ K ≤ tauOf d * δ d := by
      refine (pow_le_pow_of_le_one hτ.le hτ1 hkK).trans ?_
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hk hτ.le
    have hKδ : tauOf d ^ K ≤ δ d :=
      hKk.trans (mul_le_of_le_one_left hδ.le hτ1)
    have he' : |e d| ≤ C * tauOf d ^ 2 * δ d := by
      refine hl.trans ?_
      have : C * tauOf d ^ (K + 2) = C * tauOf d ^ 2 * tauOf d ^ K := by
        rw [pow_add]
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hKδ (by positivity)
    refine ⟨hδ, he', ?_⟩
    have h1 := (abs_le.1 he').1
    have h2 := mul_le_mul_of_nonneg_right hs hδ.le
    rw [add_mul, one_mul] at h2
    linarith only [hKk, h1, h2]
  have hratio : Tendsto (fun d => e d / δ d) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hCτ
    filter_upwards [hmain] with d hd
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hd.1, div_le_iff₀ hd.1]
    exact hd.2.1
  have he0 : Tendsto e atTop (𝓝 0) := by
    have := hratio.mul hδ0
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hmain] with d hd
    exact div_mul_cancel₀ _ hd.1.ne'
  have hε0 : Tendsto (fun d => δ d + e d) atTop (𝓝 0) := by simpa using hδ0.add he0
  have hs := surv lam hlam K h (by omega) (by omega) (by omega)
    (fun d => δ d + e d) hε0 (hmain.mono fun d hd => hd.2.2)
  have hone : Tendsto (fun d => 1 + e d / δ d) atTop (𝓝 1) := by
    simpa using hratio.const_add 1
  have := hs.mul hone
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [hmain, eventually_ge_atTop 1] with d hd h1
  have hε : 0 < δ d + e d := (pow_pos (tauOf_pos h1) K).trans_le hd.2.2
  have hadd : rh d lam h + (δ d + e d) = rhoStar d lam + δ d := by
    simp only [he]
    ring
  have hfrac : 1 + e d / δ d = (δ d + e d) / δ d := by
    rw [add_div, div_self hd.1.ne']
  rw [hadd, hfrac, div_mul_div_cancel₀ hε.ne']

private lemma nearTail (loc : LocalizationStatement) (tail : TailStatement) :
    NearTailStatement := by
  intro lam hlam k n hn hnk r a hr x hx
  obtain ⟨K, hK⟩ : ∃ K, K = max k 3 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = 4000 * (K + 3) := ⟨_, rfl⟩
  obtain ⟨C, hC0, hloc⟩ := eventually_localized loc hlam (q := K + 2) (h := h)
    (by omega) (by omega)
  have hCτ : Tendsto (fun d => C * tauOf d ^ 2) atTop (𝓝 0) := by
    simpa using (tauOf_tendsto.pow 2).const_mul C
  have herr : Tendsto (fun d => Real.sqrt (n d) * (rhoStar d lam - rh d lam h)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hCτ
    filter_upwards [eventually_ge_atTop 1, hloc, hnk] with d hd hl hk
    have hτ := tauOf_pos hd
    have hτ1 := tauOf_le_one hd
    have hsq : Real.sqrt (n d) ≤ (2 * d : ℝ) ^ k := by
      rw [Real.sqrt_le_left (by positivity), ← pow_mul, mul_comm k 2]
      exact hk
    have hcancel : (2 * d : ℝ) ^ k * tauOf d ^ k = 1 := by
      have : (2 * d : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        positivity
      rw [← mul_pow]
      unfold tauOf
      rw [mul_one_div_cancel this, one_pow]
    have hKk : tauOf d ^ K ≤ tauOf d ^ k := pow_le_pow_of_le_one hτ.le hτ1 (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (n d) * |rhoStar d lam - rh d lam h|
        ≤ (2 * d : ℝ) ^ k * (C * tauOf d ^ (K + 2)) :=
          mul_le_mul hsq hl (abs_nonneg _) (by positivity)
      _ = C * tauOf d ^ 2 * ((2 * d : ℝ) ^ k * tauOf d ^ K) := by
          rw [pow_add]
          ring
      _ ≤ C * tauOf d ^ 2 * ((2 * d : ℝ) ^ k * tauOf d ^ k) := by
          gcongr
      _ = C * tauOf d ^ 2 := by rw [hcancel, mul_one]
  have hr' : Tendsto (fun d => Real.sqrt (n d) * (r d - rh d lam h)) atTop (𝓝 a) := by
    have := hr.add herr
    rw [add_zero] at this
    refine this.congr fun d => ?_
    ring
  refine tail lam hlam K h (by omega) (by omega) (by omega) n hn ?_
    r a hr' x hx
  filter_upwards [hnk, eventually_ge_atTop 1] with d hd h1
  have : (1 : ℝ) ≤ d := by exact_mod_cast h1
  exact hd.trans (pow_le_pow_right₀ (by linarith) (by omega))

theorem NearTransferPiece_holds : NearTransferPiece := fun loc surv tail =>
  ⟨nearSurvival loc surv, nearTail loc tail⟩

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.NearTransferPiece_holds
