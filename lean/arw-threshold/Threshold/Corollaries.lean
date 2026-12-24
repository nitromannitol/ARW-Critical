/-
Two consequences of the statements: the order of the survival probability in the distance to the
threshold, and the two tails at the threshold itself.
-/
import Threshold.Statements

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

/-! ## The statements -/

/-- Above the threshold by `C / d`, the survival probability is of the order of the distance to the
threshold. The first conjunct under `∀ d` shows that the range of densities is not empty. -/
def ThetaNearThresholdStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c C C' : ℝ, 0 < c ∧ 0 < C ∧ 0 < C' ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    rhoStar d lam + C / d < 1 ∧
    ∀ ρ ∈ Set.Icc (rhoStar d lam + C / d) 1,
      c * (ρ - rhoStar d lam) ≤ theta d lam ρ ∧ theta d lam ρ ≤ C' * (ρ - rhoStar d lam)

/-- The two tails at the threshold. -/
def CriticalAtThresholdStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ A : ℝ, 0 < A →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ A * (d : ℝ) ^ 2 →
        (c * (n : ℝ) ^ (-(1 / 2) : ℝ)
            ≤ (law d lam (rhoStar d lam)).real {ω | (n : ℕ∞) ≤ R ω} ∧
          (law d lam (rhoStar d lam)).real {ω | (n : ℕ∞) ≤ R ω}
            ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ)) ∧
        (c * (n : ℝ) ^ (-(1 / 2) : ℝ)
            ≤ (law d lam (rhoStar d lam)).real {ω | (n : ℕ∞) ≤ J ω} ∧
          (law d lam (rhoStar d lam)).real {ω | (n : ℕ∞) ≤ J ω}
            ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ))

/-! ## Where the threshold lies -/

/-- In high dimension the threshold lies between `s` and `s + C / d`. -/
private lemma threshold_window (h : ThresholdStatement) (lam : ℝ) (hlam : 0 < lam) :
    ∃ c C C' : ℝ, 0 < c ∧ 0 < C ∧ 0 < C' ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      sOf lam ≤ rhoStar d lam ∧ rhoStar d lam ≤ sOf lam + C / d ∧ sOf lam + 2 * C / d < 1 ∧
      ∀ ρ ∈ Set.Icc (sOf lam + C / d) 1,
        c * (ρ - sOf lam) ≤ theta d lam ρ ∧ theta d lam ρ ≤ C' * (ρ - sOf lam) := by
  obtain ⟨c, C, C', hc, hC, hC', d₀, H⟩ := h lam hlam
  have hs : 0 < sOf lam := by unfold sOf; positivity
  have hu : 0 < uOf lam := by
    have : sOf lam < 1 := by
      unfold sOf; rw [div_lt_one (by positivity)]; linarith
    unfold uOf; linarith
  set a : ℝ := sOf lam * uOf lam with ha
  have ha0 : 0 < a := mul_pos hs hu
  set M : ℝ := 8 * C' ^ 2 / a ^ 2 with hM
  refine ⟨c, C, C', hc, hC, hC',
    max d₀ (max 1 (max ⌈M ^ 2⌉₊ (⌊2 * C / uOf lam⌋₊ + 1))), fun d hd => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨hd₀, hd1, hdM, hdC⟩ := hd
  obtain ⟨⟨hlow, hup, _⟩, hθ⟩ := H d hd₀
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.2 hd'
  have hM0 : 0 ≤ M := by positivity
  have hMd : M ≤ Real.sqrt d := by
    have h1 : M ^ 2 ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hdM)
    simpa [Real.sqrt_sq hM0] using Real.sqrt_le_sqrt h1
  have hlog : Real.log d ≤ 2 * Real.sqrt d := by
    have h1 := Real.log_le_sub_one_of_pos hsq
    rw [Real.log_sqrt hd'.le] at h1
    linarith
  have herr : C' * Real.sqrt (Real.log d) / (d : ℝ) ^ (3 / 2 : ℝ) ≤ a / (2 * d) := by
    have hpow : (d : ℝ) ^ (3 / 2 : ℝ) = d * Real.sqrt d := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd', Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hkey : 2 * C' * Real.sqrt (Real.log d) ≤ a * Real.sqrt d := by
      have h8 : 8 * C' ^ 2 ≤ a ^ 2 * Real.sqrt d := by
        have h1 := mul_le_mul_of_nonneg_left hMd (sq_nonneg a)
        rwa [hM, mul_div_cancel₀ _ (pow_ne_zero 2 ha0.ne')] at h1
      have h4 : 4 * C' ^ 2 * Real.log d ≤ a ^ 2 * d := by
        have h1 := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 4 * C' ^ 2 by positivity)
        have h2 := mul_le_mul_of_nonneg_right h8 hsq.le
        have h3 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd'.le
        nlinarith
      have hlog0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog0, Real.sq_sqrt hd'.le]
      linarith
    rw [hpow, div_le_div_iff₀ (mul_pos hd' hsq) (by positivity)]
    have := mul_le_mul_of_nonneg_left hkey hd'.le
    nlinarith
  refine ⟨by linarith, hup, ?_, hθ⟩
  have h1 : 2 * C / uOf lam < d :=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hdC)
  rw [div_lt_iff₀ hu] at h1
  have h2 : 2 * C / d < uOf lam := by rw [div_lt_iff₀ hd']; linarith
  unfold uOf at h2
  linarith

/-! ## The two consequences -/

theorem theta_near_threshold (h : ThresholdStatement) : ThetaNearThresholdStatement := by
  intro lam hlam
  obtain ⟨c, C, C', hc, hC, hC', d₀, H⟩ := threshold_window h lam hlam
  refine ⟨c, C, 2 * C', hc, hC, by positivity, d₀, fun d hd => ?_⟩
  obtain ⟨hlow, hup, h1, hθ⟩ := H d hd
  have h2 : 2 * C / (d : ℝ) = C / d + C / d := by ring
  refine ⟨by linarith, fun ρ hρ => ?_⟩
  obtain ⟨hρ, hρ1⟩ := hρ
  obtain ⟨hθl, hθu⟩ := hθ ρ ⟨by linarith, hρ1⟩
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith) hc.le) hθl, hθu.trans ?_⟩
  rw [mul_comm 2 C', mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hC'.le

theorem critical_at_threshold (h : ThresholdStatement) (hcr : CriticalStatement) :
    CriticalAtThresholdStatement := by
  intro lam hlam A hA
  obtain ⟨_, C, _, _, hC, _, d₀, H⟩ := threshold_window h lam hlam
  obtain ⟨c, C₁, hc, hC₁, d₁, H₁⟩ := hcr lam hlam A C hA hC
  refine ⟨c, C₁, hc, hC₁, max d₀ d₁, fun d hd n hn hnA => ?_⟩
  obtain ⟨hlow, hup, _⟩ := H d (le_trans (le_max_left _ _) hd)
  exact H₁ d (le_trans (le_max_right _ _) hd) _ ⟨hlow, hup⟩ n hn hnA

end ArwThreshold
