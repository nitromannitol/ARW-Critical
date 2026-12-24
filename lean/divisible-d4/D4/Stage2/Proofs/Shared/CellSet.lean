/-
The set of points of `ℝ⁴` whose lattice cell is `x` is measurable and has volume `N⁻⁴`.
-/
import D4.Stage2.Statements2

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

lemma cellSet_volume (N : ℝ) (hN : 0 < N) (x : Sandpile.Site 4) :
    MeasurableSet (cellSet N x) ∧ volume (cellSet N x) = ENNReal.ofReal (N⁻¹ ^ 4) := by
  have he : cellSet N x = WithLp.ofLp ⁻¹'
      Set.univ.pi fun i => Set.Ico ((x i : ℝ) / N) (((x i : ℝ) + 1) / N) := by
    ext z
    simp only [cellSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico,
      Int.floor_eq_iff, div_le_iff₀ hN, lt_div_iff₀ hN, mul_comm N]
  have hm : MeasurableSet
      (Set.univ.pi fun i => Set.Ico ((x i : ℝ) / N) (((x i : ℝ) + 1) / N)) :=
    MeasurableSet.univ_pi fun i => measurableSet_Ico
  have hp := PiLp.volume_preserving_ofLp (Fin 4)
  refine ⟨he ▸ hp.measurable hm, ?_⟩
  have hs : ∀ i, ((x i : ℝ) + 1) / N - (x i : ℝ) / N = N⁻¹ := fun i => by ring
  rw [he, hp.measure_preimage hm.nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ico, hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (inv_nonneg.2 hN.le)]

end D4
