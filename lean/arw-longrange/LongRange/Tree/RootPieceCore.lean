/-
The root `r_h` of `A_h` at `p = 1` (line 130), from the expansion of `A_h` and of its derivative:
`A_h(r) = s - r + O(δ)` with derivative `-1 + O(δ)`, so there is exactly one zero near `s`.
-/
import LongRange.Tree.BranchReal

open MeasureTheory ArwMonotonicity

namespace ArwLongrange
namespace StageB

/-- **The root**, from the expansion of `A_h` and of `∂_r A_h`. The first two premises give
that the complex `A_h` at real parameters is the real one. -/
theorem rootPiece_of (hOp : OperatorPiece) (hSys : SystemPiece) (hExp : ExpansionPiece)
    (hDer : DerivativePiece) : RootPiece := by
  intro h hh lam hlam
  obtain ⟨δ₁, ρ₁, CE, hδ₁, hρ₁, hCE, HE⟩ := hExp h hh lam hlam
  obtain ⟨δ₂, ρ₂, CD, hδ₂, hρ₂, hCD, HD⟩ := hDer h hh lam hlam
  obtain ⟨δ₃, ρ₃, hδ₃, hρ₃, HR⟩ := branchA_ofReal hOp hSys h hh lam hlam
  set ρ : ℝ := min (min ρ₁ ρ₂) ρ₃ with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) hρ₃
  have hρ1' : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2' : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3' : ρ ≤ ρ₃ := min_le_right _ _
  have ha : (0 : ℝ) < ρ / CE := by positivity
  have hb : (0 : ℝ) < 1 / (2 * CD) := by positivity
  refine ⟨min (min (min δ₁ δ₂) δ₃) (min (ρ / CE) (1 / (2 * CD))), ρ, CE,
    lt_min (lt_min (lt_min hδ₁ hδ₂) hδ₃) (lt_min ha hb), hρ, hCE, ?_⟩
  intro G _ _ P δ hP hδ
  have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have hδ12 : δ ≤ min δ₁ δ₂ := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ1 : δ ≤ δ₁ := hδ12.trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := hδ12.trans (min_le_right _ _)
  have hδ3 : δ ≤ δ₃ := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hEρ : CE * δ ≤ ρ := by
    have := (le_div_iff₀ hCE).1 (hδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hD2 : CD * δ ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * CD)).1
      (hδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  set s := sOf lam with hs
  set A : ℝ → ℝ := fun x => branchA P s x 1 h with hA
  have h1 : (1 : ℝ) ∈ Set.Icc (1 / 16 : ℝ) 1 := by constructor <;> norm_num
  have hder : ∀ x, |x - s| ≤ ρ → ∃ D : ℝ, HasDerivAt A D x ∧ |D + 1| ≤ CD * δ := fun x hx =>
    (HD G P δ hP hδ2 x 1 (hx.trans hρ2') h1).2
  -- `A_h(r) = s - r + O(δ)`
  have hexp : ∀ x, |x - s| ≤ ρ → |A x - (s - x)| ≤ CE * δ := by
    intro x hx
    have hcast := HR G P δ hP hδ3 x 1 (hx.trans hρ3') h1
    have hnear : NearPar lam ρ₁ (x : ℂ) ((1 : ℝ) : ℂ) := by
      refine ⟨?_, 1, h1, by simpa using hρ₁.le⟩
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hx.trans hρ1'
    have H := (HE G P δ hP hδ1 _ _ hnear).1
    have e : branchA P s (x : ℂ) ((1 : ℝ) : ℂ) h - (1 - bOf lam (x : ℂ) ((1 : ℝ) : ℂ))
        = ((A x - (s - x) : ℝ) : ℂ) := by
      have hb : bOf lam (x : ℂ) ((1 : ℝ) : ℂ) = ((1 - s + x : ℝ) : ℂ) := by
        simp [bOf, uOf, hs]
      rw [hcast, hb, show branchA P s x 1 h = A x from rfl]
      push_cast; ring
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at H
  have hmem : ∀ x ∈ Set.Icc (s - ρ) (s + ρ), |x - s| ≤ ρ := fun x hx =>
    abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn A (Set.Icc (s - ρ) (s + ρ)) := fun x hx => by
    obtain ⟨D, hD, -⟩ := hder x (hmem x hx)
    exact hD.continuousAt.continuousWithinAt
  have hanti : StrictAntiOn A (Set.Icc (s - ρ) (s + ρ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun x hx => ?_
    obtain ⟨D, hD, hD1⟩ := hder x (hmem x (interior_subset hx))
    rw [hD.deriv]
    have := (abs_le.1 hD1).2
    linarith
  have hE0 : 0 ≤ CE * δ := mul_nonneg hCE.le hδ0
  have hsub : Set.Icc (s - CE * δ) (s + CE * δ) ⊆ Set.Icc (s - ρ) (s + ρ) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hzero : (0 : ℝ) ∈ A '' Set.Icc (s - CE * δ) (s + CE * δ) := by
    refine intermediate_value_Icc' (by linarith) (hcont.mono hsub) ⟨?_, ?_⟩
    · have H := hexp (s + CE * δ) (by rw [add_sub_cancel_left, abs_of_nonneg hE0]; exact hEρ)
      have := (abs_le.1 H).2
      linarith
    · have H := hexp (s - CE * δ)
        (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hE0]; exact hEρ)
      have := (abs_le.1 H).1
      linarith
  obtain ⟨r₀, hr₀, hz⟩ := hzero
  have hr₀C : |r₀ - s| ≤ CE * δ := abs_le.2 ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  refine ⟨r₀, hr₀C.trans hEρ, hr₀C, hz, fun r hr hr0 => ?_⟩
  have hrI : r ∈ Set.Icc (s - ρ) (s + ρ) := by
    have := abs_le.1 hr
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  exact hanti.injOn hrI (hsub hr₀) (hr0.trans hz.symm)

end StageB
end ArwLongrange
