/-
The centred mean at `ν_*` tends to `(1/2) log J_∞` plus the mean of `W(T)`, with one `J_∞`
for all `T`.
-/
import D4.Stage3.Pieces
import D4.Stage2.All2

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem LC2_meanLimit_holds : LC2_meanLimit := by
  intro χ hχ
  obtain ⟨J, Jlim, hJ, Jinf, hpos, hlim, hpin⟩ := coefficients_of_pieces
    C21_coefficients_proved C26_chargeLimit_proved E12_evolutionLimit_proved R04_finite_proved
    R05_pinned_proved χ hχ
  refine ⟨J, Jlim, Jinf, hJ, hpos, hlim, fun Ω _ P _ X F hin Xlim D v W hc T hT => ?_⟩
  -- along a subsequence of any sequence, on a coupling
  have hsub : ∀ ns : ℕ → ℝ, Tendsto ns atTop atTop → ∃ t : ℕ → ℕ,
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (X' : ℝ≥0 → E4 → Ω' → ℝ) (F' : E4 → Ω' → ℝ) (Xlim' : (E4 → ℝ) → Ω' → ℝ)
        (D' : ℕ → Ω' → Measure E4) (v' : ℕ → ℕ → Ω' → ℝ → E4 → ℝ≥0∞) (W' : ℝ → Ω' → E4 → ℝ)
        (Wbar : ℝ), IsInput χ P' X' F' ∧ IsConstruction P' X' F' Xlim' D' v' W' ∧
        (∀ᵐ x : E4, ∫ ω, W' T ω x ∂P' = Wbar) ∧
        Tendsto (fun k => Sandpile.meanOdometer (massesLaw nuStar) ⌊T * ns (t k) ^ 2⌋₊ -
          mlat (Vsc χ (ns (t k)))) atTop (𝓝 (Real.log Jinf / 2 + Wbar)) := by
    intro ns hns
    obtain ⟨t, Ω', _, P', _, h, Fl, X', F', Xlim', D', v', W', hcd, hc'⟩ :=
      CouplingData_exists ConstructionExists_proved S14_coupling_proved M04_properties_proved
        χ hχ ns hns
    have h12 := R12_tested_explicit R06_removeBarrier_proved R07_shift_proved
      R08_default_proved H03_comparison_proved H07_measurable_proved S13_pinnedGrowth_proved
      H01_finitePoints_proved χ hχ J Jlim hJ Jinf hpos hlim hpin T hT Ω' P' _ h Fl X' F' Xlim'
      D' hcd v' W' hc'
    obtain ⟨Wbar, hWbar, hmean⟩ := R13_centre_proved χ hχ T hT (Real.log Jinf / 2) Ω' P' _ h Fl
      X' F' Xlim' D' hcd v' W' hc' h12
    exact ⟨t, Ω', inferInstance, P', inferInstance, X', F', Xlim', D', v', W', Wbar,
      hcd.coupling.input, hc', hWbar, hmean⟩
  -- the mean of `W(T)` on a coupling is the one on the given space
  obtain ⟨-, Ω0, _, P0, _, X0, F0, Xlim0, D0, v0, W0, Wbar, hin0, hc0, hW0, -⟩ :=
    hsub (fun k => (k : ℝ)) tendsto_natCast_atTop_atTop
  have h0 := (NG02_jointLaw_proved χ hχ Ω P X F hin Xlim D v W hc Ω0 P0 X0 F0 hin0 Xlim0 D0 v0
    W0 hc0).2 T hT
  have hW : ∀ᵐ x : E4, ∫ ω, W T ω x ∂P = Wbar := by
    filter_upwards [h0, hW0] with x h1 h2
    rw [h1, h2]
  refine ⟨Wbar, hW, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨t, Ω', _, P', _, X', F', Xlim', D', v', W', Wbar', hin', hc', hW', hlim'⟩ := hsub ns hns
  have heq : Wbar = Wbar' := by
    have h := (NG02_jointLaw_proved χ hχ Ω P X F hin Xlim D v W hc Ω' P' X' F' hin' Xlim' D' v'
      W' hc').2 T hT
    obtain ⟨x, hx, h1, h2⟩ := (h.and (hW.and hW')).exists
    rw [← h1, ← h2, hx]
  exact ⟨t, heq ▸ hlim'⟩

end D4
