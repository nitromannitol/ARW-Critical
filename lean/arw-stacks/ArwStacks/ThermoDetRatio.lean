/-
Deleting sites one by one, each next to a site which is already outside, changes the determinant of
`I - P` by a factor at most `2d` per site.
-/
import ArwStacks.ThermoCut
import ArwStacks.Restriction
import ArwStacks.Cofactor
import ArwStacks.DiagDist
import ArwStacks.BNet
import ArwStacks.LeastExists
import ArwStacks.StatProduct

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Th

/-- The ratio of the determinants before and after deleting one site is the Green function at that
site. -/
private lemma det_erase (d : ℕ) [NeZero d] (U : Finset (Site d)) (x : Site d) (hx : x ∈ U) :
    (1 - walk d (U.erase x)).det / (1 - walk d U).det = greenMat d U ⟨x, hx⟩ ⟨x, hx⟩ := by
  set x' : U := ⟨x, hx⟩ with hx'
  have hP : (gridNet d U).P = walk d U := GridNetWalk_holds d U
  have key := Cofactor_holds (net := gridNet d U) (GridTransient_holds d U) x'
  unfold Net.green at key
  rw [hP] at key
  let e : (Finset.univ.erase x' : Finset U) ≃ (U.erase x : Finset (Site d)) :=
    { toFun := fun i => ⟨i.1.1, Finset.mem_erase.2
        ⟨fun h => Finset.ne_of_mem_erase i.2 (Subtype.ext h), i.1.2⟩⟩
      invFun := fun a => ⟨⟨a.1, Finset.mem_of_mem_erase a.2⟩, Finset.mem_erase.2
        ⟨fun h => Finset.ne_of_mem_erase a.2 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hM : 1 - ((gridNet d U).restrict (Finset.univ.erase x')).P
      = (1 - walk d (U.erase x)).submatrix e e := by
    ext i j
    have h1 : ((gridNet d U).restrict (Finset.univ.erase x')).P i j
        = (gridNet d U).P i.1 j.1 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      exact ite_cond_congr (propext (ArwStacks.Product.restrict_head (gridNet d U) _ i j a))
    rw [Matrix.sub_apply, h1, hP, Matrix.submatrix_apply, Matrix.sub_apply]
    congr 1
    simp only [Matrix.one_apply, e.apply_eq_iff_eq]
  rw [hM, Matrix.det_submatrix_equiv_self] at key
  exact key

theorem DetRatio_of : GridRestrict → DetRatio := by
  intro _ d _ U A hAU hpeel
  have hd : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
  induction hk : (U \ A).card generalizing U with
  | zero =>
    have : U = A := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hk)) hAU
    rw [this, div_self (Restrict.det_ne_zero A), pow_zero]
  | succ k ih =>
    obtain ⟨x, hx, y, hadj, hyD, hyA⟩ :=
      hpeel (U \ A) (Finset.card_pos.1 (by omega)) (Finset.Subset.refl _)
    have hxU := (Finset.mem_sdiff.1 hx).1
    have hxA := (Finset.mem_sdiff.1 hx).2
    have hyU : y ∉ U := fun h => hyD (Finset.mem_sdiff.2 ⟨h, hyA⟩)
    have hsub : A ⊆ U.erase x := fun a ha =>
      Finset.mem_erase.2 ⟨fun h => hxA (h ▸ ha), hAU ha⟩
    have hD : U.erase x \ A = (U \ A).erase x := Finset.erase_sdiff_comm _ _ _
    have hpeel' : Peel d (U.erase x) A := fun D hD' h => hpeel D hD'
      (h.trans (Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) (Finset.Subset.refl _)))
    have h1 := ih (U.erase x) hsub hpeel' (by rw [hD, Finset.card_erase_of_mem hx, hk]; omega)
    have hG0 : 0 ≤ greenMat d U ⟨x, hxU⟩ ⟨x, hxU⟩ := by
      have := Least.green_nonneg (gridNet d U) (GridTransient_holds d U) ⟨x, hxU⟩ ⟨x, hxU⟩
      rwa [GridNetWalk_holds d U] at this
    have hG : greenMat d U ⟨x, hxU⟩ ⟨x, hxU⟩ ≤ 2 * (d : ℝ) := by
      have h := DiagDist_holds d (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) U ⟨x, hxU⟩ y hyU
      have h2 : ∑ i, |(x i : ℝ) - (y i : ℝ)| = 1 := by
        unfold Adj at hadj
        have h3 : ∀ i, |(x i : ℝ) - (y i : ℝ)| = (((x i - y i).natAbs : ℕ) : ℝ) := fun i => by
          rw [Nat.cast_natAbs]
          push_cast
          rfl
        simp only [h3]
        exact_mod_cast hadj
      rw [h2, mul_one] at h
      exact h
    have h2 : (1 - walk d A).det / (1 - walk d U).det
        = (1 - walk d A).det / (1 - walk d (U.erase x)).det
          * greenMat d U ⟨x, hxU⟩ ⟨x, hxU⟩ := by
      rw [← det_erase d U x hxU, div_mul_div_cancel₀ (Restrict.det_ne_zero _)]
    rw [h2, pow_succ]
    exact mul_le_mul h1 hG hG0 (pow_nonneg hd _)

end Th

end ArwStacks
