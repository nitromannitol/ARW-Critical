/-
The conditions along sequences and local growth, in every dimension `d ≥ 1`. The proofs are those of
HighDim/Ident/CondGen.lean and HighDim/Ident/GrowGen.lean. Condition (T5) is known for small cubes
only, `α ≤ α0(b, γ)`, so it is used at `α = 1 / (j + 1)` for all large `j`.
-/
import SpreadLine.Forms
import HighDim.Ident.CondGen
import HighDim.Ident.GrowGen
import ArwPoint.InterpProps
import ArwPoint.DiagExtract
import ArwPoint.LimitData
import ArwPoint.FaceLimits
import ArwPoint.EtaLimit
import ArwPoint.FacesCover
import ArwPoint.GrowMax
import ArwPoint.WeakMax
import ArwPoint.PosPropagate

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SpreadLine

/-- **CondPiece** (its body is the type). The conditions (T1)-(T5) hold outside countably many exponentially small events,
(T5) for all large `j`. -/
theorem CondPiece_holds :
    DirLpProbAll → StepDirProbAll → FluctDirProbAll → PoissonPotAll →
      ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ m : Model d, ModelFacts m →
        (∀ A M : ℝ, 0 < A → 1 ≤ M → ∀ (p : ℝ≥0) (ρ : ℝ), ρ ∈ Set.Icc (0 : ℝ) 1 →
          Concentrates d m.nu ρ → ∀ b γ : ℝ, 0 < b → 0 < γ → ∃ α0 : ℝ, 0 < α0 ∧
            ∀ α : ℝ, 0 < α → α ≤ α0 →
              ExpSmall (poissonInput m p) fun R => {ω | ∃ t : Tuple d,
                Stabilizes m ⌈A * R⌉₊ M R ω.1 ω.2 t ∧ ¬ T5 ⌈A * R⌉₊ R b γ α ρ t}) →
        CondListFor m := by
  intro hT1 hT3 hT4 hT2 d _ hd m hm hT5 A M hA hM p ρ hρ hconc D hD htest
  have h0 : ∀ b γ : ℚ, ∃ J : ℕ, 0 < b → 0 < γ → ∀ j : ℕ, J ≤ j →
      ExpSmall (poissonInput m p) fun R => {ω | ∃ t : Tuple d,
        Stabilizes m ⌈A * R⌉₊ M R ω.1 ω.2 t ∧ ¬ T5 ⌈A * R⌉₊ R b γ (1 / (j + 1)) ρ t} := by
    intro b γ
    by_cases h : 0 < b ∧ 0 < γ
    · obtain ⟨α0, hα0, hα⟩ := hT5 A M hA hM p ρ hρ hconc b γ (by exact_mod_cast h.1)
        (by exact_mod_cast h.2)
      obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hα0
      refine ⟨J, fun _ _ j hj => hα _ (by positivity) (le_trans ?_ hJ.le)⟩
      have : (J : ℝ) ≤ j := by exact_mod_cast hj
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose J hJ using h0
  obtain ⟨C6, T, hT, h⟩ := condList_core hT1 hT3 hT4 hT2 hd hm hA hM J hJ hD htest
  refine ⟨C6, T, hT, fun s hR hR1 hst hav => ?_⟩
  obtain ⟨h1, h3, h4, h5⟩ := h s hR hR1 hst hav
  exact ⟨h1, h3, h4, fun b γ hb hγ => (eventually_ge_atTop (J b γ)).mono fun j hj =>
    h5 b γ hb hγ j hj⟩

/-- **GrowPiece** (its body is the type). No bounded quadratic odometer off the density. -/
theorem GrowPiece_holds :
    CompactAll → PdeAll → ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ m : Model d, ModelFacts m →
      EventMeasLocalFor m → CondListFor m → Grow m := fun hcompact hpde d _ hd m hm hmeas hcond =>
  GrowGen_holds InterpProps_holds DiagExtract_holds hcompact hpde
    (LimitData_holds FaceLimits_holds EtaLimit_holds) FacesCover_holds
    (GrowMax_holds WeakMax_holds PosPropagate_holds) d hd m hm hmeas hcond

end SpreadLine
