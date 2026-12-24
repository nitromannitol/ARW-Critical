-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/- H06: stability (l.787-794, l.813-815). -/
import D4.Proofs.Shared.HeatLimit

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

theorem H06_stable_holds (h1 : H01_finitePoints) (h2 : H04_unique) : H06_stable := by
  intro μ hμ g gl hg hgl ⟨C, k, hC⟩ hconv v vl hv hvl t x hx
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hconv' : ∀ᵐ y ∂μ, ∀ V : ℝ,
      TendstoUniformlyOn (fun j a => g (ns j) y a) (gl y) atTop (Set.Icc 0 V) := by
    filter_upwards [hconv] with y hy V s hs
    exact hns.eventually (hy V s hs)
  obtain ⟨φ, _, w, hw, hlim⟩ := heatLimit_limit μ hμ (h1 μ hμ).2 (fun j => g (ns j)) gl
    (fun j => hg _) hgl C k (fun j => hC _) hconv' (fun _ => 0) (fun _ => le_rfl)
    tendsto_const_nhds (fun j => v (ns j)) (fun j => (hv _).1)
    (fun j t x => by rw [sub_zero]; exact (hv _).2 t x)
  refine ⟨φ, ?_⟩
  have e : w = vl := h2 μ hμ gl hgl w vl hw hvl
  rw [← e]
  exact (hlim t x hx).2.2

end D4
