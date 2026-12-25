import StoredChipsThreshold.Claims
import StoredChipsThreshold.JumpCountFacts
import ArwPoint.Toppling

/-!
`UpperTest`, the upper test: if the input in the cube is at most that of the test and the exterior
sites make at most `bd` jumps, then the jumps in the cube are at most those of the test, for every
finite `W`, also when the cube crosses its boundary. The counts in `W`, cut off in the cube at the
counts of the test, still satisfy the inequality of which they are the least solution. No finiteness
is used, and the restriction to a subset is not needed.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Heights Concentration centred poissonInput)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-- Only sites of `Q` and of its exterior boundary send particles into `Q`. -/
private theorem sentTo_eq_zero_of_far {Q : Finset (Site d)} (e : DirSt d) {w z : Site d}
    (hz : z ∈ Q) (hw : w ∉ outerBd Q ∪ Q) (n : ℕ) : sentTo e w z n = 0 := by
  unfold sentTo
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h
  have hwQ : w ∉ Q := fun hq => hw (Finset.mem_union_right _ hq)
  refine hw (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨z, hz, ?_⟩, hwQ⟩))
  refine Finset.mem_image.2 ⟨((e w i).1, !(e w i).2), Finset.mem_univ _, ?_⟩
  rw [← h]
  exact ArwPoint.nbr_back w (e w i)

theorem upperTest_holds : JumpCountEquation → RestrictionAndTranslation → UpperTest := by
  intro h1 _ R d _ x L W t t' bd e b ht hbd y hy
  have hfix := ((h1 R d).1 W t' e b).1
  have hfixQ : required (centred x L) (testInput (centred x L) t bd e) e b
      (testJumps (centred x L) t bd e b) = testJumps (centred x L) t bd e b :=
    ((h1 R d).1 (centred x L) (testInput (centred x L) t bd e) e b).1
  obtain ⟨v, hvQ, hvD⟩ : ∃ v : Site d → ℕ∞,
      (∀ z ∈ centred x L, v z = min (jumps W t' e b z) (testJumps (centred x L) t bd e b z)) ∧
      ∀ z ∉ centred x L, v z = jumps W t' e b z :=
    ⟨fun z => if z ∈ centred x L then
        min (jumps W t' e b z) (testJumps (centred x L) t bd e b z) else jumps W t' e b z,
      fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩
  have hvU : v ≤ jumps W t' e b := fun z => by
    by_cases hz : z ∈ centred x L
    · exact (hvQ z hz).trans_le (min_le_left _ _)
    · exact (hvD z hz).le
  have hreq : required W t' e b v ≤ v := by
    intro z
    have hU : required W t' e b v z ≤ jumps W t' e b z :=
      (required_mono W t' e b hvU z).trans (congrFun hfix z).le
    by_cases hz : z ∈ centred x L
    · rw [hvQ z hz]
      refine le_min hU ?_
      by_cases hzW : z ∈ W
      · refine le_trans ?_ (congrFun hfixQ z).le
        unfold required
        rw [ite_eq_left hzW, ite_eq_left hz]
        refine upto_mono _ ?_
        have hdisj : Disjoint (outerBd (centred x L)) (centred x L) := Finset.sdiff_disjoint
        have hin : ((testInput (centred x L) t bd e z : ℕ) : ℕ∞)
            = (t z : ℕ∞) + ((deliver (outerBd (centred x L)) e bd z : ℕ) : ℕ∞) :=
          Nat.cast_add _ _
        have hnear : ∑ w ∈ W, upto (sentTo e w z) (v w)
            ≤ ∑ w ∈ outerBd (centred x L) ∪ centred x L, upto (sentTo e w z) (v w) := by
          refine Finset.sum_le_sum_of_ne_zero fun w _ hne => ?_
          by_contra hw
          refine hne (le_antisymm (upto_le fun n _ => ?_) zero_le)
          exact (Nat.cast_eq_zero.2 (sentTo_eq_zero_of_far e hz hw n)).le
        have hent : ∑ w ∈ outerBd (centred x L), upto (sentTo e w z) (v w)
            ≤ ((deliver (outerBd (centred x L)) e bd z : ℕ) : ℕ∞) := by
          unfold deliver
          rw [Nat.cast_sum]
          refine Finset.sum_le_sum fun w hw => ?_
          rw [← upto_natCast (sentTo_mono e w z) (bd w)]
          exact upto_mono _ ((hvU w).trans (hbd w hw))
        have hins : ∑ w ∈ centred x L, upto (sentTo e w z) (v w)
            ≤ ∑ w ∈ centred x L, upto (sentTo e w z) (testJumps (centred x L) t bd e b w) :=
          Finset.sum_le_sum fun w hw =>
            upto_mono _ ((hvQ w hw).trans_le (min_le_right _ _))
        rw [Finset.sum_union hdisj] at hnear
        rw [hin, add_assoc]
        exact add_le_add (Nat.cast_le.2 (ht z hz hzW)) (hnear.trans (add_le_add hent hins))
      · unfold required
        rw [ite_eq_right hzW]
        exact zero_le
    · rw [hvD z hz]
      exact hU
  exact (jumps_le W t' e b hreq y).trans ((hvQ y hy).trans_le (min_le_right _ _))

end HeightStacks.Threshold
