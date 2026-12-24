-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
import D4.Pieces.Removal
import D4.Pieces.Scales

/-! A coupling of S14 along a subsequence of any sequence, carrying a construction of the
right side. -/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem CouplingData_exists
    (hex : ∀ (χ : 𝓢(ℝ, ℝ)), Admissible χ →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
      ∃ Xlim D v W, IsConstruction P X F Xlim D v W)
    (s14 : S14_coupling) (m04 : M04_properties) (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ)
    (ns : ℕ → ℝ) (hns : Tendsto ns atTop atTop) : ∃ t : ℕ → ℕ,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ)
        (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ)
        (D : ℕ → Ω → Measure E4) (v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞) (W : ℝ → Ω → E4 → ℝ),
        CData χ (fun k => ns (t k)) P h Fl X F Xlim D ∧ IsConstruction P X F Xlim D v W := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hns.eventually_ge_atTop 1)
  obtain ⟨s, -, Ω', _, P', _, h, Fl, X', F', Xlim', hcoup⟩ := s14 χ hχ
    (fun k => ns (k + K)) (hns.comp (tendsto_add_atTop_nat K))
    (fun k => hK _ (Nat.le_add_left K k))
  refine ⟨fun k => s k + K, ?_⟩
  obtain ⟨Nk, hNk⟩ : ∃ Nk : ℕ → ℝ, Nk = fun k => ns (s k + K) := ⟨_, rfl⟩
  rw [← hNk] at hcoup ⊢
  obtain ⟨Xl, D', v', W', hc'⟩ := hex χ hχ Ω' P' X' F' hcoup.input
  have hmf := m04 χ hχ Ω' P' X' F' hcoup.input D' hc'.barrier
  have hgood : ∀ᵐ ω ∂P', ∀ b, 1 ≤ b → GoodMeasure (D' b ω) := by
    refine ae_all_iff.2 fun b => ?_
    by_cases hb : 1 ≤ b
    · filter_upwards [hmf.1 b hb] with ω hω using fun _ => hω
    · exact Eventually.of_forall fun ω h => absurd h hb
  have hmono : ∀ᵐ ω ∂P', ∀ b b', 1 ≤ b → b ≤ b' → D' b ω ≤ D' b' ω := by
    refine ae_all_iff.2 fun b => ae_all_iff.2 fun b' => ?_
    by_cases hb : 1 ≤ b ∧ b ≤ b'
    · filter_upwards [hmf.2.2.1 b b' hb.1 hb.2] with ω hω using fun _ _ => hω
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hb
  -- the construction has its own scale limit, a.e. equal to the coupling's
  have hcd : CData χ Nk P' h Fl X' F' Xl D' := by
    refine ⟨⟨hcoup.large, hcoup.one_le, hcoup.lattice, hcoup.input, hc'.scaleLimit,
      hcoup.coarse, hcoup.pinned, fun ψ hψ => ?_⟩, hc'.barrier, hgood, hmono⟩
    have h1 := (hcoup.scaleLimit ψ hψ).2
    have h2 := (hc'.scaleLimit ψ hψ).2
    have h3 : Xlim' ψ =ᵐ[P'] Xl ψ := by
      have e1 := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h1
      have e2 := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h2
      exact tendstoInMeasure_ae_unique e1 e2
    refine (hcoup.fine ψ hψ).congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [h3] with ω hω
    rw [hω]
  exact ⟨Ω', inferInstance, P', inferInstance, h, Fl, X', F', Xl, D', v', W', hcd, hc'⟩

end D4
