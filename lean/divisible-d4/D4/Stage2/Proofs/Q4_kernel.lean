import D4.Stage2.Large
import D4.Proofs.Shared.WalkKernel
import Sandpile.External.HeatKernelBoundsProved

open MeasureTheory
open scoped ENNReal NNReal Topology

namespace D4

private lemma Q4_kernel_summable (n : ℕ) (x : Z4) : Summable fun z => pk n x z := by
  simpa using E04_summable n x fun _ => 1

private lemma Q4_kernel_dist (x y : Z4) :
    Sandpile.External.latticeDist x y = ‖toE x - toE y‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold Sandpile.External.latticeDist
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  simp [toE]

private lemma Q4_kernel_add (x y : Z4) : toE (x + y) = toE x + toE y := by
  ext i
  simp [toE]

private lemma Q4_kernel_unit (i : Fin 4) : ‖toE (Pi.single i 1 : Z4)‖ = 1 := by
  have e : toE (Pi.single i 1 : Z4) = EuclideanSpace.single i (1 : ℝ) := by
    ext j
    by_cases h : j = i <;> simp [toE, h]
  rw [e, PiLp.norm_single, norm_one]

theorem Q4_kernel_holds : Q4_kernel := by
  obtain ⟨-, ⟨C, hC, H⟩, -⟩ := Sandpile.External.heatKernelBounds 4 (by norm_num)
  refine ⟨2 * C, fun k hk x y => ?_⟩
  intro d
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set D := ‖toE x - toE y‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have s := Q4_kernel_summable
  have sabs : ∀ (n : ℕ) (u v : Z4), Summable fun z => |pk n u z - pk n v z| :=
    fun n u v => ((s n u).sub (s n v)).abs
  -- points of one parity
  have B : ∀ n : ℕ, k ≤ n → ∀ u v : Z4, Sandpile.External.SameParity u v →
      ∑' z, |pk n u z - pk n v z| ≤ C * ‖toE u - toE v‖ / Real.sqrt k := by
    intro n hn u v huv
    refine (H n (hk.trans hn) u v huv).trans ?_
    rw [Q4_kernel_dist, div_eq_mul_inv (C * ‖toE u - toE v‖)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (norm_nonneg _))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hk0.le, neg_div]
    exact Real.rpow_le_rpow_of_nonpos hk0 (by exact_mod_cast hn) (by norm_num)
  have hd : Summable d :=
    ((((s k x).add (s (k + 1) x)).div_const 2).sub
      (((s k y).add (s (k + 1) y)).div_const 2)).abs
  refine ⟨hd, ?_⟩
  by_cases hpar : Sandpile.External.SameParity x y
  · have hg : Summable fun z =>
        (|pk k x z - pk k y z| + |pk (k + 1) x z - pk (k + 1) y z|) / 2 :=
      ((sabs k x y).add (sabs (k + 1) x y)).div_const 2
    refine (hd.tsum_le_tsum (fun z => ?_) hg).trans ?_
    · show |(pk k x z + pk (k + 1) x z) / 2 - (pk k y z + pk (k + 1) y z) / 2| ≤ _
      rw [div_sub_div_same, abs_div, abs_two, add_sub_add_comm]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
    · rw [tsum_div_const, (sabs k x y).tsum_add (sabs (k + 1) x y)]
      have h1 := B k le_rfl x y hpar
      have h2 := B (k + 1) (Nat.le_succ k) x y hpar
      rw [← hD] at h1 h2
      have h0 : 0 ≤ C * D / Real.sqrt k := div_nonneg (mul_nonneg hC.le hD0) hsk.le
      have e : 2 * C * D / Real.sqrt k = 2 * (C * D / Real.sqrt k) := by ring
      linarith
  -- points of the two parities: one step of the walk
  · have hodd : Odd (∑ i : Fin 4, (x i - y i)) := Int.not_even_iff_odd.1 hpar
    have hD1 : 1 ≤ D := by
      have hxy : x ≠ y := fun h => hpar (by
        simp [Sandpile.External.SameParity, h])
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
      refine le_trans ?_ (E04_coord (toE x - toE y) i)
      have e : (toE x - toE y) i = ((x i - y i : ℤ) : ℝ) := by simp [toE]
      rw [e, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
    have step : ∀ v : Z4, ‖toE v‖ = 1 → Odd (∑ i : Fin 4, v i) →
        ∑' z, |pk k x z - pk k (y + v) z| ≤ 2 * C * D / Real.sqrt k ∧
        ∑' z, |pk k (x + v) z - pk k y z| ≤ 2 * C * D / Real.sqrt k := by
      intro v hv hvo
      have p1 : Sandpile.External.SameParity x (y + v) := by
        have e : ∑ i, (x i - (y + v) i) = (∑ i, (x i - y i)) - ∑ i, v i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
        unfold Sandpile.External.SameParity
        rw [e]
        exact hodd.sub_odd hvo
      have p2 : Sandpile.External.SameParity (x + v) y := by
        have e : ∑ i, ((x + v) i - y i) = (∑ i, (x i - y i)) + ∑ i, v i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
        unfold Sandpile.External.SameParity
        rw [e]
        exact hodd.add_odd hvo
      have far : ∀ w : ℝ, w ≤ D + 1 → C * w / Real.sqrt k ≤ 2 * C * D / Real.sqrt k := by
        intro w hw
        refine div_le_div_of_nonneg_right ?_ hsk.le
        rw [mul_comm 2 C, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) hC.le
      refine ⟨(B k le_rfl _ _ p1).trans (far _ ?_), (B k le_rfl _ _ p2).trans (far _ ?_)⟩
      · rw [Q4_kernel_add, ← sub_sub]
        exact (norm_sub_le _ _).trans (by rw [hv])
      · rw [Q4_kernel_add, add_sub_right_comm]
        exact (norm_add_le _ _).trans (by rw [hv])
    set e : Fin 4 → Z4 := fun i => Pi.single i 1 with he
    have eo : ∀ i, Odd (∑ j, e i j) := fun i => by
      rw [he]
      simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true]
      exact odd_one
    have eo' : ∀ i, Odd (∑ j, (-e i) j) := fun i => by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      exact (eo i).neg
    have en : ∀ i, ‖toE (e i)‖ = 1 := Q4_kernel_unit
    have en' : ∀ i, ‖toE (-e i)‖ = 1 := fun i => by
      have h : toE (-e i) = -toE (e i) := by
        ext j
        simp [toE]
      rw [h, norm_neg, en]
    set f : Fin 4 → Z4 → ℝ := fun i z =>
      |pk k x z - pk k (y + e i) z| + |pk k x z - pk k (y + -e i) z|
        + (|pk k (x + e i) z - pk k y z| + |pk k (x + -e i) z - pk k y z|) with hf
    have sf : ∀ i, Summable (f i) := fun i =>
      ((sabs _ _ _).add (sabs _ _ _)).add ((sabs _ _ _).add (sabs _ _ _))
    have hg : Summable fun z => (∑ i, f i z) / 16 :=
      (summable_sum fun i _ => sf i).div_const 16
    have hf4 : ∀ i, ∑' z, f i z ≤ 4 * (2 * C * D / Real.sqrt k) := by
      intro i
      have a := step (e i) (en i) (eo i)
      have b := step (-e i) (en' i) (eo' i)
      have t : ∑' z, f i z
          = (∑' z, |pk k x z - pk k (y + e i) z|) + (∑' z, |pk k x z - pk k (y + -e i) z|)
            + ((∑' z, |pk k (x + e i) z - pk k y z|)
              + ∑' z, |pk k (x + -e i) z - pk k y z|) := by
        have s12 : Summable fun z =>
            |pk k x z - pk k (y + e i) z| + |pk k x z - pk k (y + -e i) z| :=
          (sabs _ _ _).add (sabs _ _ _)
        have s34 : Summable fun z =>
            |pk k (x + e i) z - pk k y z| + |pk k (x + -e i) z - pk k y z| :=
          (sabs _ _ _).add (sabs _ _ _)
        simp only [hf]
        rw [s12.tsum_add s34, (sabs _ _ _).tsum_add (sabs _ _ _),
          (sabs _ _ _).tsum_add (sabs _ _ _)]
      rw [t]
      linarith [a.1, a.2, b.1, b.2]
    refine (hd.tsum_le_tsum (fun z => ?_) hg).trans ?_
    · show |(pk k x z + pk (k + 1) x z) / 2 - (pk k y z + pk (k + 1) y z) / 2| ≤ _
      have st : ∀ u : Z4, pk (k + 1) u z
          = (∑ i : Fin 4, (pk k (u + e i) z + pk k (u + -e i) z)) / 8 := by
        intro u
        rw [E04_step]
        simp only [he, ← sub_eq_add_neg]
        norm_num
      have id : (pk k x z + pk (k + 1) x z) / 2 - (pk k y z + pk (k + 1) y z) / 2
          = (∑ i : Fin 4, ((pk k x z - pk k (y + e i) z) + (pk k x z - pk k (y + -e i) z)
            + ((pk k (x + e i) z - pk k y z) + (pk k (x + -e i) z - pk k y z)))) / 16 := by
        rw [st x, st y]
        simp only [Fin.sum_univ_four]
        ring
      rw [id, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)) (by norm_num)
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    · rw [tsum_div_const, Summable.tsum_finsetSum fun i _ => sf i]
      refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hf4 i)
        (by norm_num)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

end D4

#print axioms D4.Q4_kernel_holds
