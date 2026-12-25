import StoredChipsThreshold.Claims
import StoredChipsThreshold.JumpCountFacts

/-!
`LowerTest`, the lower test: if the cube and its exterior boundary lie in `W`, the input in the cube
is at least that of the test and the exterior sites make at least `bd` jumps, then the jumps in the
cube are at least those of the test. The jump counts in `W` satisfy the inequality of which the
counts of the test are the least solution. The restriction to a subset is not needed.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Heights Concentration centred poissonInput)

namespace HeightStacks.Threshold

theorem lowerTest_holds : JumpCountEquation → RestrictionAndTranslation → LowerTest := by
  intro h1 _ R d _ x L W t t' bd e b hW ht hbd y hy
  have hfix := ((h1 R d).1 W t' e b).1
  have hreq : required (centred x L) (testInput (centred x L) t bd e) e b (jumps W t' e b)
      ≤ jumps W t' e b := by
    intro z
    by_cases hz : z ∈ centred x L
    · refine le_trans ?_ (congrFun hfix z).le
      unfold required
      rw [ite_eq_left hz, ite_eq_left (hW (Finset.mem_union_left _ hz))]
      refine upto_mono _ ?_
      have hdisj : Disjoint (outerBd (centred x L)) (centred x L) := Finset.sdiff_disjoint
      have hin : ((testInput (centred x L) t bd e z : ℕ) : ℕ∞)
          = (t z : ℕ∞) + ((deliver (outerBd (centred x L)) e bd z : ℕ) : ℕ∞) := Nat.cast_add _ _
      have hent : ((deliver (outerBd (centred x L)) e bd z : ℕ) : ℕ∞)
          ≤ ∑ w ∈ outerBd (centred x L), upto (sentTo e w z) (jumps W t' e b w) := by
        unfold deliver
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum fun w hw => le_upto (hbd w hw)
      have hsub : outerBd (centred x L) ∪ centred x L ⊆ W := by
        rw [Finset.union_comm]
        exact hW
      rw [hin, add_assoc]
      refine add_le_add (Nat.cast_le.2 (ht z hz)) ((add_le_add hent le_rfl).trans ?_)
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset hsub
    · unfold required
      rw [ite_eq_right hz]
      exact zero_le
  exact jumps_le (centred x L) (testInput (centred x L) t bd e) e b hreq y

end HeightStacks.Threshold
