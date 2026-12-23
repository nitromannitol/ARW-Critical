/-
The first quantity divided by the length converges: it is subadditive along the unit shift.
-/
import ExtremalInterval.Pieces
import LatticeProb.Prob.ErgodicTheorems.Kingman

open MeasureTheory Filter
open scoped Topology

namespace ArwExtremal

private lemma iterate_shift (m : ℕ) (I : Instrs) : (shiftI 1)^[m] I = shiftI (m : ℤ) I := by
  induction m generalizing I with
  | zero => funext x i; simp [shiftI]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    funext x i
    simp only [shiftI, Nat.cast_add_one, add_assoc]

theorem pXLimExists_holds : pXLimExists := by
  intro hg hm hlaw lam hlam
  obtain ⟨hprob, hmp, -⟩ := hlaw lam hlam
  have hXm : ∀ n, Measurable fun I => (Xn n I : ℝ) := fun n =>
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (hm n).1
  refine LatticeProb.ae_tendsto_div (g := fun n I => (Xn n I : ℝ)) (c := 0) (hmp 1) ?_ hXm ?_ ?_
  · intro m n I
    rw [iterate_shift]
    beta_reduce
    exact_mod_cast hg.2 m n I
  · refine Integrable.of_bound (hXm 1).aestronglyMeasurable 1 (Eventually.of_forall fun I => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hg.1 1 I
  · intro n I _
    simp

end ArwExtremal
