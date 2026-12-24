/-
The Green function of simple random walk in dimension four: it converges, it is
symmetric and nonnegative, its diagonal is at least one, and the transition
probabilities satisfy the Chapman--Kolmogorov identity.
-/
import D4.PieceDefs
import Sandpile.External.GaussianUpperProved
import Sandpile.Support.TightSmallPower

open MeasureTheory

namespace D4

/-- The transition probabilities in dimension four are summable in time. -/
lemma shared_heat4_summable (x y : Z4) :
    Summable fun k : ℕ => Sandpile.heatKernel 4 k x y := by
  obtain ⟨C, c, hC, hc, h⟩ := Sandpile.External.gaussianUpper 4 (by norm_num)
  have hs : Summable fun k : ℕ => C * ((k : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv.2 one_lt_two).mul_left C
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k => Sandpile.heatKernel_nonneg _ _ _) (fun k => ?_)
    ((summable_nat_add_iff 1).2 hs)
  refine (h (k + 1) (Nat.le_add_left 1 k) x y).trans ?_
  have e : ((k + 1 : ℕ) : ℝ) ^ (-((4 : ℕ) : ℝ) / 2) = (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    rw [show (-((4 : ℕ) : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
  rw [e]
  refine mul_le_of_le_one_right (mul_nonneg hC.le (by positivity)) (Real.exp_le_one_iff.2 ?_)
  rw [neg_mul, neg_div]
  exact neg_nonpos.2 (div_nonneg (mul_nonneg hc.le (sq_nonneg _)) (Nat.cast_nonneg _))

lemma shared_green4_nonneg (x y : Z4) : 0 ≤ greenM x y :=
  tsum_nonneg fun _ => Sandpile.heatKernel_nonneg _ _ _

lemma shared_green4_symm (x y : Z4) : greenM x y = greenM y x :=
  tsum_congr fun k => Sandpile.heatKernel_symm k x y

lemma shared_green4_diag (x : Z4) : 1 ≤ greenM x x := by
  have h0 : Sandpile.heatKernel 4 0 x x = 1 := by
    change (if x = x then (1 : ℝ) else 0) = 1
    simp
  rw [← h0]
  exact (shared_heat4_summable x x).le_tsum 0 fun k _ => Sandpile.heatKernel_nonneg _ _ _

/-- Chapman--Kolmogorov. -/
lemma shared_heat4_add (a b : ℕ) (x y : Z4) :
    ∑' w : Z4, Sandpile.heatKernel 4 a x w * Sandpile.heatKernel 4 b w y =
      Sandpile.heatKernel 4 (a + b) x y := by
  let δ : Z4 → ℝ := fun v => if v = y then 1 else 0
  have key : ∀ (m : ℕ) (w : Z4), (Sandpile.avg^[m] δ) w = Sandpile.heatKernel 4 m w y := by
    intro m w
    rw [Sandpile.avg_iterate]
    simp [δ, mul_ite, tsum_ite_eq]
  have h := Sandpile.avg_iterate a (Sandpile.avg^[b] δ) x
  rw [← Function.iterate_add_apply, key] at h
  rw [h]
  exact tsum_congr fun w => by rw [key]

end D4
