import StoredChips.Network
import StoredChips.DeletionSteps
import StoredChips.DeleteSites
import ArwStacks.BNet
import ArwStacks.RestrictTransient
import StoredChips.RestrictStationary
import StoredChips.Claims.RestrictionAndIndependence

/-
Taken from `lean/arw-stacks/ArwStacks/ThermoDelete.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
The deletion bound: the terminal law of the walk on `U`, seen on a subset `A`, is at most the ratio
of the determinants of `1 - P` on `A` and on `U` times the terminal law of the walk on `A`.
-/

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

open ArwStacks

namespace HeightStacks

namespace Th

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

/-- The deletion bound for two finite sets `A ⊆ U`: the general bound for deleting sites of a
network, applied to the walk on `U` and the sites of `A`, and carried to the walk on `A`. -/
theorem Delete_of {β : Measure (Seq Ht)}
    (hst : ∀ (V : Type) [Fintype V] [DecidableEq V], Stationary (prodLaw β V))
    (hrel : StatRelabel Ht) (hgr : GridRestrict β) : Delete β := by
  intro d _ U A h F
  obtain ⟨e, he, hR, hmap⟩ := hgr d U A h
  have hstat : Stationary (prodLaw β U) := hst U
  have hW : (gridNet d U).P = walk d U := GridNetWalk_holds d U
  have htr : (gridNet d U).Transient := GridTransient_holds d U
  have key := DeleteSites_holds (net := gridNet d U) (ν := prodLaw β U) hstat htr
    (Finset.univ.filter fun x : U => (x : Site d) ∈ A) {x | relabel e x ∈ F}
  -- The event on the bits of the sites of `A`, read in `U`, is the event `res ∈ F`.
  have hL : {x : U → Ht | (fun i : (Finset.univ.filter fun x : U => (x : Site d) ∈ A) => x i.1)
      ∈ {x | relabel e x ∈ F}} = {η | res d h η ∈ F} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have hx : relabel e (fun i : (Finset.univ.filter fun x : U => (x : Site d) ∈ A) => x i.1)
        = res d h x := by
      funext j
      simp only [relabel, res]
      congr 1
      exact Subtype.ext (by rw [← he, Equiv.apply_symm_apply])
    rw [hx]
  -- The terminal law of the restriction, carried along `e`, is the terminal law on `A`.
  have hlaw : law d β A = Measure.map (relabel e)
      (((gridNet d U).restrict (Finset.univ.filter fun x : U => (x : Site d) ∈ A)).stat
        (restrictBits _ (prodLaw β _))) := by
    rw [← hrel _ _ _ _ _ _ e _ hR (RestrictTransient_holds _ htr _) _
      (RestrictStationary_holds _ hstat _), hmap]
  have hmeas : Measurable (relabel e : (_ → Ht) → A → Ht) :=
    Measurable.of_eval fun j => measurable_pi_apply (e.symm j)
  have hA : law d β A F
      = ((gridNet d U).restrict (Finset.univ.filter fun x : U => (x : Site d) ∈ A)).stat
        (restrictBits _ (prodLaw β _)) {x | relabel e x ∈ F} := by
    rw [hlaw, Measure.map_apply hmeas (Set.toFinite F).measurableSet]
    rfl
  -- The matrix of the restriction is the walk on `A`, up to the relabelling `e`.
  have hM : 1 - ((gridNet d U).restrict (Finset.univ.filter fun x : U => (x : Site d) ∈ A)).P
      = (1 - walk d A).submatrix e e := by
    ext i j
    have hP : ((gridNet d U).restrict (Finset.univ.filter fun x : U => (x : Site d) ∈ A)).P i j
        = walk d U i.1 j.1 := by
      rw [← hW]
      unfold HeightStacks.gridNet HeightStacks.Net.restrict
      convert Restr.P_restrict (ArwStacks.gridNet d U) _ i j <;> rfl
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq, hP, walk, Matrix.of_apply, he]
  rw [hW, hM, Matrix.det_submatrix_equiv_self, hL, ← hA] at key
  exact key

end Th

end HeightStacks
