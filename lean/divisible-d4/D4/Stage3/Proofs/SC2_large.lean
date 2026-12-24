/-
A fixed test of mass one at large times: the scaling in time and the limit on small tests at
`ε = 1/√T`.
-/
import D4.Stage3.Pieces

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem SC2_large_holds : SC2_large := by
  intro hsc hsm χ hχ Ω _ P _ X F hin Xlim D v W hcon ν hν φ hφ hφ1 T hT htop
  set ε : ℕ → ℝ := fun k => 1 / Real.sqrt (T k) with hεdef
  have hε : ∀ k, 0 < ε k := fun k => one_div_pos.2 (Real.sqrt_pos.2 (hT k))
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    refine (Real.tendsto_sqrt_atTop.comp htop).inv_tendsto_atTop.congr fun k => ?_
    simp only [hεdef, Pi.inv_apply, Function.comp_apply, one_div]
  have h := hsm χ hχ Ω P X F hin Xlim D v W hcon ν hν 1 one_pos 0 φ hφ hφ1 ε hε hε0
  have hL : ∀ k, 2 * Real.log (1 / ε k) = Real.log (T k) := by
    intro k
    rw [hεdef]
    simp only [one_div_one_div, Real.log_sqrt (hT k).le]
    ring
  have hid : ∀ k, IdentDistrib (limitField ν P F Xlim W (T k) φ)
      (limitField ν P F Xlim W 1 (shrink (ε k) 0 φ)) P P := fun k =>
    hsc χ hχ Ω P X F hin Xlim D v W hcon ν hν (T k) (hT k) φ hφ
  simp only [hL] at h
  refine ⟨⟨fun k => (hid k).aemeasurable_fst.div_const _, h.1.aemeasurable_limit, ?_⟩, ?_⟩
  · refine h.1.tendsto.congr fun k => Subtype.ext ?_
    exact ((hid k).comp (measurable_id.div_const (Real.sqrt (Real.log (T k))))).map_eq.symm
  · refine h.2.congr fun k => ?_
    rw [(hid k).variance_eq]

end D4
