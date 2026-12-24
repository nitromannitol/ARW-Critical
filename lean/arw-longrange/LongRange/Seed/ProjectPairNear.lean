import LongRange.Seed.ProjectPair

/-!
# The two limits `ν W → 1` and `ν B(W, W) → s u` (lines 150-153)
-/

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB
namespace ProjectPair

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {P : G → ℝ} {δ s : ℝ} {r p : 𝕜}

lemma nuW_near (h : ℕ) (hh : 1 ≤ h) (lam : ℝ) (hlam : 0 < lam) (η : ℝ) (hη : 0 < η) :
    ∃ δ₀ ρ : ℝ, 0 < δ₀ ∧ 0 < ρ ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 - ρ) 1 →
        |nu P (sOf lam) r p (Wfun (G := G) (h := h)) - 1| ≤ η := by
  obtain ⟨δ₁, ρ₁, C, hδ₁, hρ₁, hC, rank⟩ := RankPiece_holds h hh lam hlam
  have cont : Continuous fun x : ℝ × ℝ => (x.2 * (uOf lam + x.1)) ^ h := by fun_prop
  obtain ⟨d, hd, near1⟩ := Metric.continuous_iff.1 cont (sOf lam, 1) (η / 2) (half_pos hη)
  set ρ : ℝ := min (min ρ₁ (d / 2)) (1 / 4) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hρ₁ (half_pos hd)) (by norm_num)
  refine ⟨min δ₁ (η / (2 * C)), ρ, lt_min hδ₁ (by positivity), hρ0, ?_⟩
  intro G _ _ P δ hP hδ r p hr hp
  have hρa : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρb : ρ ≤ d / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρc : ρ ≤ 1 / 4 := min_le_right _ _
  have near : NearPar lam ρ₁ (r : ℂ) (p : ℂ) := by
    refine ⟨?_, p, ⟨by linarith [hp.1], hp.2⟩, by simpa using hρ₁.le⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hr.trans hρa
  have h1 := (rank G P δ hP (hδ.trans (min_le_left _ _)) r p near).2.2
  have e : (Wfun (G := G) (h := h) : TState G h → ℂ)
      = fun x => ((Wfun x : ℝ) : ℂ) := funext fun x => Wfun_cast x
  rw [e, nu_cast, bOf_cast, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h1
  have h2 : C * δ ≤ η / 2 := by
    have := mul_le_mul_of_nonneg_left (hδ.trans (min_le_right _ _)) hC.le
    rwa [show C * (η / (2 * C)) = η / 2 by field_simp] at this
  have h3 : |bOf lam r p ^ h - 1| ≤ η / 2 := by
    have dist : dist ((r, p) : ℝ × ℝ) (sOf lam, 1) < d := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      have : |p - 1| ≤ ρ := abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
      exact ⟨by linarith, by linarith⟩
    have := near1 (r, p) dist
    have one : ((1 : ℝ) * (uOf lam + sOf lam)) ^ h = 1 := by simp [uOf]
    rw [Real.dist_eq] at this
    simp only [one] at this
    have eb : bOf lam r p = p * (uOf lam + r) := by simp [bOf]
    rw [eb]
    exact this.le
  have := abs_sub_le (nu P (sOf lam) r p (Wfun (G := G) (h := h))) (bOf lam r p ^ h) 1
  linarith

lemma nu_pairW_near (h : ℕ) (hh : 1 ≤ h) (lam : ℝ) (hlam : 0 < lam) (η : ℝ) (hη : 0 < η) :
    ∃ δ₀ ρ : ℝ, 0 < δ₀ ∧ 0 < ρ ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 - ρ) 1 →
        |nu (h := h) P (sOf lam) r p (pairOp P (sOf lam) r p Wfun Wfun)
            - sOf lam * uOf lam| ≤ η := by
  obtain ⟨C, hC, pair⟩ := nu_pairW h hh
  have hs := sOf_mem hlam
  set s := sOf lam with hsd
  have cont : Continuous fun x : ℝ × ℝ × ℝ => x.1 * (1 - s) * x.2.1 ^ 2 * x.2.2 ^ 2 := by
    fun_prop
  obtain ⟨d, hd, near1⟩ := Metric.continuous_iff.1 cont (s, 1, 1) (η / 2) (half_pos hη)
  obtain ⟨δ₁, ρ₁, hδ₁, hρ₁, one⟩ := nuW_near h hh lam hlam (d / 2) (half_pos hd)
  have s0 : 0 < s := by
    rw [hsd, sOf]
    positivity
  have s1 : s < 1 := by
    rw [hsd, sOf, div_lt_one (by positivity)]
    linarith
  set ρ : ℝ := min (min ρ₁ (d / 2)) (min (min s (1 - s)) (1 / 2)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hρ₁ (half_pos hd))
    (lt_min (lt_min s0 (by linarith)) (by norm_num))
  refine ⟨min δ₁ (η / (2 * C)), ρ, lt_min hδ₁ (by positivity), hρ0, ?_⟩
  intro G _ _ P δ hP hδ r p hr hp
  have ρa : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have ρb : ρ ≤ d / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have ρc : ρ ≤ s := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have ρd : ρ ≤ 1 - s := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have ρe : ρ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have r01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have := abs_le.1 hr
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have p01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have h1 := pair G P δ hP s hs r r01 p p01
  have h2 : C * δ ≤ η / 2 := by
    have := mul_le_mul_of_nonneg_left (hδ.trans (min_le_right _ _)) hC.le
    rwa [show C * (η / (2 * C)) = η / 2 by field_simp] at this
  have h3 := one G P δ hP (hδ.trans (min_le_left _ _)) r p (hr.trans ρa)
    ⟨by linarith [hp.1], hp.2⟩
  set a := nu P s r p (Wfun (G := G) (h := h)) with ha
  have dist : dist ((r, p, a) : ℝ × ℝ × ℝ) (s, 1, 1) < d := by
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
      Real.dist_eq]
    have : |p - 1| ≤ ρ := abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  have h4 := near1 (r, p, a) dist
  rw [Real.dist_eq] at h4
  simp only [one_pow, mul_one] at h4
  have eu : s * uOf lam = s * (1 - s) := rfl
  rw [eu]
  have := abs_sub_le (nu (h := h) P s r p (pairOp P s r p Wfun Wfun))
    (r * (1 - s) * p ^ 2 * a ^ 2) (s * (1 - s))
  linarith [h4.le]

end ProjectPair
end StageB
end ArwLongrange
