/-
The total charge of a union is at most the sum of the total charges of the
parts, and a potential ordering gives a total charge ordering.
-/
import D4.Pieces.Heat
import D4.Proofs.Shared.Potential

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem C04_partition_holds (h1 : C01_charge) (h3 : C03_total) : C04_partition := by
  refine ⟨fun I Q _ H => ?_, fun Q q q' h => shared_pot_total_le h1 Q q q' h⟩
  have hc : ∀ i, IsCharge (Q i) H (charge (Q i) H) := fun i => (h1 (Q i) H).2.1
  have hnn : ∀ i x, 0 ≤ charge (Q i) H x := by
    intro i x
    by_cases hx : x ∈ Q i
    · exact ((hc i).2 x hx).1
    · exact ((hc i).1 x hx).ge
  set s : Z4 → ℝ := fun x => ∑ i ∈ I, charge (Q i) H x with hs
  have hsnn : ∀ x, 0 ≤ s x := fun x => Finset.sum_nonneg fun i _ => hnn i x
  have hsub : ∀ i ∈ I, Q i ⊆ I.biUnion Q :=
    fun i hi => Finset.subset_biUnion_of_mem Q hi
  -- the sum of the separate potentials is an admissible majorant
  have hmaj : ∀ x ∈ I.biUnion Q, H x ≤ greenOn (I.biUnion Q) s x := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.1 hx
    have e : greenOn (I.biUnion Q) (charge (Q i) H) x = greenOn (Q i) (charge (Q i) H) x :=
      (Finset.sum_subset (hsub i hi) fun y _ hy => by rw [(hc i).1 y hy, mul_zero]).symm
    refine (((hc i).2 x hxi).2.1.trans e.ge).trans ?_
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (shared_green4_nonneg _ _)
    exact Finset.single_le_sum (f := fun j => charge (Q j) H y) (fun j _ => hnn j y) hi
  have hsol : IsCharge (I.biUnion Q) (greenOn (I.biUnion Q) s) s := by
    refine ⟨fun x hx => Finset.sum_eq_zero fun i hi => ?_,
      fun x _ => ⟨hsnn x, le_rfl, by rw [sub_self, mul_zero]⟩⟩
    exact (hc i).1 x fun h => hx (hsub i hi h)
  have htot : total (I.biUnion Q) (greenOn (I.biUnion Q) s) = ∑ i ∈ I, total (Q i) H := by
    rw [total, ← (h1 _ _).2.2 _ hsol]
    simp only [hs, total]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (Finset.sum_subset (hsub i hi) fun y _ hy => (hc i).1 y hy).symm
  exact ((h3 _).2.1 H _ hmaj).trans htot.le

end D4
