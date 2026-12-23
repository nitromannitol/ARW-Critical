/- Deleting sites one by one changes the determinant of `I - P` by at most the product of `2d` times
their distances to what is already outside. -/
import Incompressibility.Pieces
import ArwStacks.Restriction
import ArwStacks.LeastExists
import ArwStacks.StatProduct

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

/-- The ratio of the determinants after and before deleting one site is the Green function at that
site. -/
private lemma det_erase (hW : GridNetWalk) (hT : GridTransient)
    (hC : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), Cofactor (gridNet d V))
    (d : ℕ) [NeZero d] (U : Finset (Site d)) (x : Site d) (hx : x ∈ U) :
    (1 - walk d (U.erase x)).det / (1 - walk d U).det = greenMat d U ⟨x, hx⟩ ⟨x, hx⟩ := by
  set x' : U := ⟨x, hx⟩ with hx'
  have hP : (gridNet d U).P = walk d U := hW d U
  have key := hC d U (hT d U) x'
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
        = (gridNet d U).P i.1 j.1 :=
      Finset.sum_congr rfl fun a _ =>
        ite_cond_congr (propext (ArwStacks.Product.restrict_head (gridNet d U) _ i j a))
    rw [Matrix.sub_apply, h1, hP, Matrix.submatrix_apply, Matrix.sub_apply]
    congr 1
    simp only [Matrix.one_apply, e.apply_eq_iff_eq]
  rw [hM, Matrix.det_submatrix_equiv_self] at key
  exact key

private lemma erase_sdiff_image {d n : ℕ} (U : Finset (Site d)) (c : Fin (n + 1) → Site d) :
    U \ Finset.univ.image c = U.erase (c 0) \ Finset.univ.image (c ∘ Fin.succ) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
    Fin.exists_fin_succ, not_or, Function.comp_apply, Ne, eq_comm (a := c 0)]
  tauto

theorem CornerCost_holds : GridNetWalk → GridTransient →
    (∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), Cofactor (gridNet d V)) → DiagDist →
    CornerCost := by
  intro hW hT hC hD d _ U n c a hc hU hy
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  induction n generalizing U with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.image_empty, Finset.sdiff_empty,
      div_self (Restrict.det_ne_zero U), Finset.prod_empty]
  | succ n ih =>
    have ha : ∀ i, 0 ≤ a i := fun i => by
      obtain ⟨y, _, h⟩ := hy i
      exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans h
    have h1 := ih (U.erase (c 0)) (c ∘ Fin.succ) (a ∘ Fin.succ) (hc.comp (Fin.succ_injective _))
      (fun i => Finset.mem_erase.2 ⟨fun h => Fin.succ_ne_zero i (hc h), hU _⟩) (fun i => by
        obtain ⟨y, hout, hdist⟩ := hy i.succ
        refine ⟨y, ?_, hdist⟩
        rcases hout with h | ⟨j, hj, hcj⟩
        · exact Or.inl fun h' => h (Finset.mem_of_mem_erase h')
        · induction j using Fin.cases with
          | zero => exact Or.inl (hcj ▸ Finset.notMem_erase _ _)
          | succ j => exact Or.inr ⟨j, Fin.succ_lt_succ_iff.1 hj, hcj⟩)
    have h0 : c 0 ∈ U := hU 0
    obtain ⟨y, hout, hdist⟩ := hy 0
    have hyU : y ∉ U := hout.resolve_right fun ⟨j, hj, _⟩ => Fin.not_lt_zero j hj
    have hG0 : 0 ≤ greenMat d U ⟨c 0, h0⟩ ⟨c 0, h0⟩ := by
      have := Least.green_nonneg (gridNet d U) (hT d U) ⟨c 0, h0⟩ ⟨c 0, h0⟩
      rwa [hW d U] at this
    have hG : greenMat d U ⟨c 0, h0⟩ ⟨c 0, h0⟩ ≤ 2 * (d : ℝ) * a 0 :=
      (hD d hd U ⟨c 0, h0⟩ y hyU).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    have h2 : (1 - walk d (U \ Finset.univ.image c)).det / (1 - walk d U).det
        = (1 - walk d (U.erase (c 0) \ Finset.univ.image (c ∘ Fin.succ))).det
            / (1 - walk d (U.erase (c 0))).det * greenMat d U ⟨c 0, h0⟩ ⟨c 0, h0⟩ := by
      rw [← det_erase hW hT hC d U (c 0) h0, erase_sdiff_image U c,
        div_mul_div_cancel₀ (Restrict.det_ne_zero _)]
    rw [h2, Fin.prod_univ_succ, mul_comm (2 * (d : ℝ) * a 0)]
    exact mul_le_mul h1 hG hG0
      (Finset.prod_nonneg fun i _ => mul_nonneg (by positivity) (ha _))

end ArwIncompressibility
