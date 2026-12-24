/-
`SpectrumAsmPiece` (line 132 of the text): the column, the row and the bound for the rest of
`M ^ n` give `γ`, `V_*`, `ℓ_*`. The errors are monotone in their constant.
-/
import LongRange.StageBTree

namespace ArwLongrange
namespace StageB

private lemma IsColumn.mono {lam r p C C' δ γ : ℝ} {G : Type} [AddCommGroup G] [DecidableEq G]
    {h : ℕ} {P : G → ℝ} {V : TState G h → ℝ} (hc : IsColumn lam P r p C δ γ V) (hC : C ≤ C')
    (hδ : 0 ≤ δ) : IsColumn lam P r p C' δ γ V := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  have m : C * δ ≤ C' * δ := mul_le_mul_of_nonneg_right hC hδ
  exact ⟨h1.trans m, h2, h3, fun t => (h4 t).trans m, h5⟩

private lemma IsRow.mono {lam r p C C' δ γ : ℝ} {G : Type} [AddCommGroup G] [DecidableEq G]
    {h : ℕ} {P : G → ℝ} {V l : TState G h → ℝ} (hr : IsRow lam P r p C δ γ V l) (hC : C ≤ C')
    (hδ : 0 ≤ δ) : IsRow lam P r p C' δ γ V l := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  refine ⟨h1, h2, fun f B hf => (h3 f B hf).trans ?_, h4, h5⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hδ) hB

theorem SpectrumAsmPiece_holds : SpectrumAsmPiece := by
  intro hCol hRow hRest hRank h hh lam hlam
  obtain ⟨δc, ρc, Cc, hδc, hρc, hCc, col⟩ := hCol hRank h hh lam hlam
  obtain ⟨δr, ρr, Cr, hδr, hρr, hCr, row⟩ := hRow hRank h hh lam hlam Cc hCc
  obtain ⟨δt, ρt, Ct, hδt, hρt, hCt, rest⟩ :=
    hRest hRank h hh lam hlam (max Cc Cr) (lt_max_of_lt_left hCc)
  set C : ℝ := max (max Cc Cr) Ct with hC
  refine ⟨min (min δc δr) δt, min (min ρc ρr) ρt, C, lt_min (lt_min hδc hδr) hδt,
    lt_min (lt_min hρc hρr) hρt, lt_max_of_lt_right hCt, ?_⟩
  intro G _ _ P δ hP hδ r p hr hp
  have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have δ1 : δ ≤ δc := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have δ2 : δ ≤ δr := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have δ3 : δ ≤ δt := hδ.trans (min_le_right _ _)
  have ρ1 : min (min ρc ρr) ρt ≤ ρc := (min_le_left _ _).trans (min_le_left _ _)
  have ρ2 : min (min ρc ρr) ρt ≤ ρr := (min_le_left _ _).trans (min_le_right _ _)
  have ρ3 : min (min ρc ρr) ρt ≤ ρt := min_le_right _ _
  have wid : ∀ a, min (min ρc ρr) ρt ≤ a → p ∈ Set.Icc (1 - a) 1 := fun a ha =>
    ⟨by linarith [hp.1], hp.2⟩
  obtain ⟨γ, V, hc⟩ := col G P δ hP δ1 r p (hr.trans ρ1) (wid _ ρ1)
  obtain ⟨l, hl⟩ := row G P δ hP δ2 r p (hr.trans ρ2) (wid _ ρ2) γ V hc
  have hrest := rest G P δ hP δ3 r p (hr.trans ρ3) (wid _ ρ3) γ V l
    (hc.mono (le_max_left _ _) hδ0) (hl.mono (le_max_right _ _) hδ0)
  have c1 : Cc ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have c2 : Cr ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨n1, n2, n3, n4, n5⟩ := hc.mono c1 hδ0
  obtain ⟨m1, m2, m3, m4, m5⟩ := hl.mono c2 hδ0
  refine ⟨γ, V, l, ⟨n1, n2, n3, n4, m1, m2, m3, m4, n5, m5, fun f B hf n t => ?_⟩⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
  refine (hrest f B hf n t).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hB

end StageB
end ArwLongrange
