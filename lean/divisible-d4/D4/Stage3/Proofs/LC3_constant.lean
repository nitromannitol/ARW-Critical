/-
The constant in the mean: `T = 1` and `N = √j` in the limit of the centred mean.
-/
import D4.Stage3.Pieces
import D4.Stage2.All2

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma LC3_constant_var (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) :
    Tendsto (fun N : ℝ => Vsc χ N - Real.log N) atTop (𝓝 (cstar χ)) := by
  obtain ⟨C, hC⟩ := (S08_variance_proved χ hχ).2.2.2.2.2.2
  have hlim : Tendsto (fun N : ℝ => Vsc χ N - Real.log N - cstar χ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℝ => C / N ^ 2) ?_
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    exact hC N hN
  simpa only [sub_add_cancel, zero_add] using hlim.add_const (cstar χ)

theorem LC3_constant_holds : LC3_constant := by
  intro h χ hχ
  refine ⟨LC3_constant_var χ hχ, ?_⟩
  obtain ⟨J, Jlim, Jinf, hJ, hpos, hlim, hmain⟩ := h χ hχ
  refine ⟨J, Jlim, Jinf, hJ, hpos, hlim, fun Ω _ P _ X F hin Xlim D v W hc => ?_⟩
  obtain ⟨Wbar, hW, hL⟩ := hmain Ω P X F hin Xlim D v W hc 1 one_pos
  refine ⟨Wbar, hW, fun ν hν => ?_⟩
  have h1 := MT02_meanIntro_explicit S08_variance_proved S09_latticeInput_proved
    S15_representation_proved χ hχ _ hL ν hν
  have h2 : Real.log Jinf / 2 + Wbar + 2 * cstar χ + 3 / 4 * Real.log 2 =
      2 * cstar χ + 3 / 4 * Real.log 2 + Real.log Jinf / 2 + Wbar := by ring
  rwa [h2] at h1

end D4
