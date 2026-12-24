/-
Lemma P with step 9: the tilted chain satisfies the hypotheses of the steering lemma, the steered
walk is the hypothesis of the many-to-one formula, and this gives the expected number of endpoints.
-/
import HighDimSeeded.UpperPieces

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace LemmaP

variable {d h : ℕ}

/-- A step of the tilted chain moves by at most one in the plane. -/
private lemma tiltStep_le (V : State h → ℝ) (t : TS (d := d) V) :
    (tiltStep V t).1.natAbs + (tiltStep V t).2.natAbs ≤ 1 := by
  unfold tiltStep
  cases oForest t.1 0 with
  | none => simp
  | some n =>
    simp only [Option.elim_some]
    split_ifs <;> simp <;> omega

private lemma nrm_sub_le (a b c : ℝ × ℝ) : nrm (a - c) ≤ nrm (b - c) + nrm (a - b) := by
  unfold nrm
  refine max_le ?_ ?_
  · refine (abs_sub_le a.1 b.1 c.1).trans ?_
    rw [add_comm]
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · refine (abs_sub_le a.2 b.2 c.2).trans ?_
    rw [add_comm]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)

private lemma nrm_sub_comm (a b : ℝ × ℝ) : nrm (a - b) = nrm (b - a) := by
  simp only [nrm, Prod.fst_sub, Prod.snd_sub, abs_sub_comm]

end LemmaP

open LemmaP

theorem LemmaPStmt_holds : LemmaPStmt := by
  intro hSteer hMix hVar hMany _ lam hlam h hh
  obtain ⟨C₁, ρ₁, d₁, hC₁, hρ₁, hmix⟩ := hMix lam hlam h hh
  obtain ⟨ρ₂, d₂, hρ₂, hvar⟩ := hVar lam hlam h hh
  obtain ⟨p, L₁, hp, hL₁, hsteer⟩ := hSteer h C₁ (by omega) hC₁
  obtain ⟨c, ρ₃, L₂, d₃, hc, hρ₃, hL₂, hmany⟩ := hMany lam hlam h hh
  refine ⟨c * p, max L₁ L₂, min ρ₁ (min ρ₂ ρ₃), max d₁ (max d₂ (max d₃ (max ⌈C₁⌉₊ 1))),
    mul_pos hc hp, lt_max_of_lt_left hL₁, lt_min hρ₁ (lt_min hρ₂ hρ₃),
    fun d hd r hr γ V hP n L hL hL0 x w w' hx hw => ?_⟩
  simp only [max_le_iff] at hd hL0
  obtain ⟨hd₁, hd₂, hd₃, hdC, hd1⟩ := hd
  have hr₁ : |r - sOf lam| ≤ ρ₁ := hr.trans (min_le_left _ _)
  have hr₂ : |r - sOf lam| ≤ ρ₂ := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₃ : |r - sOf lam| ≤ ρ₃ := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hne, h0, hrow, hosc⟩ := hmix d hd₁ r hr₁ γ V hP
  obtain ⟨ϖ, hϖ0, hϖ1, hstat, hdrift, hvariance⟩ := hvar d hd₂ r hr₂ γ V hP
  have hCd : C₁ ≤ d := (Nat.le_ceil C₁).trans (by exact_mod_cast hdC)
  have hchain : ChainHyp (tiltMat d h lam r γ V) (tiltStep V) ϖ h C₁ d :=
    ⟨h0, hrow, tiltStep_le V, hϖ0, hϖ1, hstat, hCd, hd1, hosc, hdrift, hvariance⟩
  have hy : nrm (w' - proj2 x) ≤ 11 * Real.sqrt (n / d) := by
    rw [← hL]
    have h1 := nrm_sub_le w' w (proj2 x)
    rw [nrm_sub_comm w (proj2 x)] at h1
    linarith
  have hq := hsteer (TS (d := d) V) _ _ ϖ d hchain n (hL ▸ hL0.1) (w' - proj2 x) hy
  rw [← hL] at hq
  have := hmany d hd₃ r hr₃ γ V hP n L p hL hL0.2 x w w' hx hw hq
  rwa [mul_right_comm] at this

end ArwHighDim.Seeded
