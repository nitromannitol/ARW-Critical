/-
The text defines the critical density of the branching process as the zero near `s` of `A_h` at
`p = 1`, and `rCrit` is an infimum of densities. The two agree for small `α`.
-/
import LongRange.StageBClosed
import LongRange.WalkMassPiece

open ArwMonotonicity

namespace ArwLongrange

open StageB

/-- For small `α`, `rCrit` lies within `ρ` of `s`, and it is the only zero of `A_h` at `p = 1`
there. -/
theorem rCrit_unique_zero (d : ℕ) (hd : 1 ≤ d) (lam : ℝ) (hlam : 0 < lam) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ α₀ : ℝ, 0 < ρ ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h - sOf lam| ≤ ρ ∧ ∀ r : ℝ, |r - sOf lam| ≤ ρ →
        (branchA (fun x : Site d => stepP α x) (sOf lam) r 1 h = 0 ↔ r = rCrit d lam α h) := by
  obtain ⟨δ₀, ρ, _, hδ₀, hρ, _, hroot⟩ := RootPiece_holds h hh lam hlam
  obtain ⟨α₁, C, hα₁, hC, hcrit⟩ := CritPiece_holds d hd lam hlam h hh
  obtain ⟨_, c, Cw, hc, hcC, hw⟩ := WalkMassPiece_holds d hd
  have hCw : 0 < Cw := lt_of_lt_of_le hc hcC
  refine ⟨ρ, min (min α₁ (1 / 4)) (min (δ₀ / Cw) (ρ / (C * Cw))), hρ,
    lt_min (lt_min hα₁ (by norm_num)) (lt_min (div_pos hδ₀ hCw) (div_pos hρ (mul_pos hC hCw))), ?_⟩
  intro α hα
  have h1 : α ≤ α₁ := hα.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h4 : α ≤ 1 / 4 := hα.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ : α ≤ δ₀ / Cw := hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρα : α ≤ ρ / (C * Cw) := hα.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, hεle, hstep, hsum⟩ := hw α ⟨hα.1, h4⟩
  have heps : eps d α ≤ δ₀ :=
    hεle.trans (by rw [mul_comm]; exact (le_div_iff₀ hCw).1 hδ)
  have hlaw : IsStepLaw (fun x : Site d => stepP α x) (eps d α) :=
    ⟨fun x => (hstep x).1, hsum, fun x => (hstep x).2.1⟩
  obtain ⟨r₀, _, _, _, huniq⟩ := hroot (Site d) _ _ hlaw heps
  obtain ⟨hnear, hzero⟩ := hcrit α ⟨hα.1, h1⟩
  have hnearρ : |rCrit d lam α h - sOf lam| ≤ ρ := by
    refine hnear.trans ?_
    calc C * eps d α ≤ C * (Cw * α) := mul_le_mul_of_nonneg_left hεle hC.le
      _ = α * (C * Cw) := by ring
      _ ≤ ρ := (le_div_iff₀ (mul_pos hC hCw)).1 hρα
  have hr₀ : rCrit d lam α h = r₀ := huniq _ hnearρ hzero
  refine ⟨hnearρ, fun r hr => ?_⟩
  constructor
  · intro hz
    rw [hr₀]; exact huniq r hr hz
  · rintro rfl
    exact hzero

end ArwLongrange
