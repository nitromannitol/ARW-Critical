/-
`BridgeChainPiece`, and with it `ChainPiece` (line 179 of the text): the network of the torus is
admissible and each of its rows sums to `p`. The step law vanishes at `0`, and `P ^ n` has rows
summing to `p ^ n`.
-/
import LongRange.StageBBridgeParts
import LongRange.StageBReleaseModel
import LongRange.Forest.Shared

open MeasureTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

private lemma row_pow {V : Type} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ} {p : ℝ}
    (hnn : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = p) (n : ℕ) :
    (∀ i j, 0 ≤ (P ^ n) i j) ∧ ∀ i, ∑ j, (P ^ n) i j = p ^ n := by
  induction n with
  | zero =>
    refine ⟨fun i j => ?_, fun i => by simp [Matrix.one_apply]⟩
    rw [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ n ih =>
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1 _ _) (hnn _ _)
    · simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hrow, ← Finset.sum_mul, ih.2]

theorem BridgeChainPiece_holds : BridgeChainPiece := by
  intro d N _ lam α p hlam hp0 hp1 hsum
  have hnn : ∀ x y : Torus d N, 0 ≤ (torusChain d N α p lam).P x y := fun x y => by
    refine mul_nonneg hp0 (mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun z _ => ?_))
      (WalkShells.weight_nonneg _ _))
    exact WalkShells.weight_nonneg _ _
  have hrow : ∀ x : Torus d N, ∑ y, (torusChain d N α p lam).P x y = p := fun x => by
    show ∑ y, p * torusStep α (y - x) = p
    rw [← Finset.mul_sum]
    have h : ∑ y : Torus d N, torusStep α (y - x) = ∑ y : Torus d N, torusStep α y :=
      Equiv.sum_comp (Equiv.subRight x) fun z : Torus d N => torusStep α z
    rw [h, hsum, mul_one]
  refine ⟨?_, hrow⟩
  refine
    { nonneg := hnn
      row_le_one := fun i => (hrow i).trans_le hp1.le
      zero_diag := fun i => ?_
      transient := ?_
      lam_pos := fun _ => hlam }
  · show p * torusStep α (i - i) = 0
    rw [sub_self]
    show p * (torusEps d N α * torusWeight α (0 : Torus d N)) = 0
    rw [Forest.weight_torus_zero, mul_zero, mul_zero]
  · have h := row_pow hnn hrow
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1) (fun n => (h n).1 a b) fun n => ?_
    exact (Finset.single_le_sum (fun j _ => (h n).1 a j) (Finset.mem_univ b)).trans_eq ((h n).2 a)

theorem ChainPiece_holds : Release.ChainPiece := fun d N _ lam α p hlam hp0 hp1 hsum =>
  (BridgeChainPiece_holds d N lam α p hlam hp0 hp1 hsum).1

end StageB
end ArwLongrange
