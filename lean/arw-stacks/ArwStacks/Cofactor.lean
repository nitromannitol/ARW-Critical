/-
The ratio of the two determinants is the diagonal entry of the Green matrix.
-/
import ArwStacks.RestrictTransient
import ArwStacks.PopStops

open MeasureTheory Filter Matrix

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

theorem Cofactor_holds {net : Net V A} : Cofactor net := by
  intro htr x
  have hdet : (1 - net.P).det ≠ 0 := Stops.det_ne_zero net htr
  set M : Matrix V V ℝ := (1 - net.P).updateRow x (Pi.single x 1) with hM
  have hadj : (1 - net.P).adjugate x x = M.det := adjugate_apply _ _ _
  have htri : M.det = (M.toSquareBlockProp fun i => i ≠ x).det
      * (M.toSquareBlockProp fun i => ¬i ≠ x).det := by
    refine twoBlockTriangular_det M (fun i => i ≠ x) fun i hi j hj => ?_
    obtain rfl : i = x := not_not.1 hi
    rw [hM, updateRow_self, Pi.single_eq_of_ne hj]
  have h1 : (M.toSquareBlockProp fun i => ¬i ≠ x).det = 1 := by
    have : M.toSquareBlockProp (fun i => ¬i ≠ x) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      obtain rfl : i = x := not_not.1 hi
      obtain rfl : j = i := not_not.1 hj
      simp [toSquareBlockProp_def, hM]
    rw [this, det_one]
  have h2 : (M.toSquareBlockProp fun i => i ≠ x).det
      = (1 - (net.restrict (Finset.univ.erase x)).P).det := by
    let e : (Finset.univ.erase x : Finset V) ≃ {i // i ≠ x} :=
      Equiv.subtypeEquivRight fun i => by simp
    rw [← det_submatrix_equiv_self e]
    congr 1
    ext i j
    have hi : i.1 ≠ x := (Finset.mem_erase.1 i.2).1
    simp only [submatrix_apply, toSquareBlockProp_def, of_apply, hM, Matrix.sub_apply, Matrix.one_apply,
      Restr.P_restrict, Subtype.ext_iff, e, Equiv.subtypeEquivRight_apply_coe]
    rw [updateRow_ne hi, Matrix.sub_apply, Matrix.one_apply]
  have hg : net.green x x = (1 - net.P).adjugate x x / (1 - net.P).det := by
    rw [Net.green, inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
  rw [hg, hadj, htri, h1, h2, mul_one]

end ArwStacks
