/-
The increments of the rescaled sums of signs `S_n` between two nodes `k < l` are bounded in every
`L^p`, `p ≥ 2`, by a constant times the square root of `(l - k) / (n + 1)`.
-/
import ArwInterface.SpatialModel

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace ArwInterface

open Process

/-- The indicator of the sites `j ≤ L`. -/
private noncomputable def ind (L j : ℕ) : ℝ := if j ≤ L then 1 else 0

/-- Weighting a sum over `1, …, n` by the indicator of `j ≤ L` cuts it at `L`. -/
private lemma sum_ind {n L : ℕ} (hL : L ≤ n) {f : ℕ → ℝ} :
    ∑ j ∈ Finset.Icc 1 n, ind L j * f j = ∑ j ∈ Finset.Icc 1 L, f j := by
  have h : Finset.Icc 1 L = (Finset.Icc 1 n).filter (· ≤ L) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  rw [h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ind
  split_ifs <;> simp

/-- The increment of `S_n` is a weighted sum of the `M_j`. -/
private lemma sNode_sub (Φ : Process) {n k l : ℕ} (ω : Φ.Ω n) :
    sNode Φ n l ω - sNode Φ n k ω = ∑ j ∈ Finset.Icc 1 n,
      (ind (min l n) j - ind (min k n) j) / (n : ℝ) ^ ((3 : ℝ) / 2) * (Φ.M n j ω : ℝ) := by
  unfold sNode
  rw [← sub_div, ← sum_ind (min_le_right l n), ← sum_ind (min_le_right k n),
    ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The variance of the increment: at most `l - k` sites count, each with `m_j ≤ n ^ 2`. -/
private lemma sum_le {n k l : ℕ} (hn : 1 ≤ n) (hkl : k ≤ l) (a : ℝ) (ha : a ^ 2 = (n : ℝ) ^ 3) :
    ∑ j ∈ Finset.Icc 1 n, ((ind (min l n) j - ind (min k n) j) / a) ^ 2 * m n j
      ≤ ((l : ℝ) - k) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK : (n : ℝ) ^ 2 / a ^ 2 = 1 / n := by
    rw [ha, div_eq_div_iff (pow_pos hn' 3).ne' hn'.ne']
    ring
  calc ∑ j ∈ Finset.Icc 1 n, ((ind (min l n) j - ind (min k n) j) / a) ^ 2 * m n j
      ≤ ∑ j ∈ Finset.Icc 1 n, (ind (min l n) j * (1 / n) - ind (min k n) j * (1 / n)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
        have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
        have hm : m n j ≤ (n : ℝ) ^ 2 := by
          rw [m, sq]
          exact mul_le_mul hjn' (by linarith) (by linarith) (by linarith)
        unfold ind
        split_ifs with h1 h2 h2
        · simp
        · calc ((1 - 0) / a) ^ 2 * m n j = m n j / a ^ 2 := by ring
            _ ≤ (n : ℝ) ^ 2 / a ^ 2 := div_le_div_of_nonneg_right hm (sq_nonneg _)
            _ = 1 * (1 / n) - 0 * (1 / n) := by rw [hK]; ring
        · exfalso
          omega
        · simp
    _ = (((min l n : ℕ) : ℝ) - ((min k n : ℕ) : ℝ)) * (1 / (n : ℝ)) := by
        rw [Finset.sum_sub_distrib, sum_ind (min_le_right l n), sum_ind (min_le_right k n)]
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring
    _ ≤ ((l : ℝ) - k) / n := by
        have h : ((min l n + k : ℕ) : ℝ) ≤ ((min k n + l : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        rw [Nat.cast_add, Nat.cast_add] at h
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (by linarith) hn'.le

/-- The square root of the variance is at most twice `((l - k) / (n + 1)) ^ (1 / 2)`. -/
private lemma sqrt_le {n k l : ℕ} (hn : 1 ≤ n) (hkl : k ≤ l) :
    √(∑ j ∈ Finset.Icc 1 n,
        ((ind (min l n) j - ind (min k n) j) / (n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 * m n j)
      ≤ 2 * (((l : ℝ) - k) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) ≤ l - k := sub_nonneg.mpr (by exact_mod_cast hkl)
  have ha : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_natCast _ 3]
    norm_num
  have hS := sum_le hn hkl _ ha
  have hp : (0 : ℝ) < n := by linarith
  have hp1 : (0 : ℝ) < n + 1 := by linarith
  have h4 : ((l : ℝ) - k) / n ≤ 4 * (((l : ℝ) - k) / ((n : ℝ) + 1)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hp hp1]
    nlinarith [mul_nonneg hd (by linarith : (0 : ℝ) ≤ 3 * n - 1)]
  rw [← Real.sqrt_eq_rpow]
  calc _ ≤ √(2 ^ 2 * (((l : ℝ) - k) / ((n : ℝ) + 1))) := Real.sqrt_le_sqrt (by linarith)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- The increments of `S_n` between nodes are bounded in `L^p` by a constant times the square
root of the relative distance of the nodes. -/
theorem SnIncrement_holds : SnIncrement := by
  intro Φ _ hS p hp
  obtain ⟨C, hC⟩ := hS.2 p hp
  refine ⟨max C 0 * 2, mul_nonneg (le_max_right C 0) zero_le_two, fun n hn k l hkl _ => ?_⟩
  obtain ⟨hmem, hle⟩ :=
    hC n (fun j => (ind (min l n) j - ind (min k n) j) / (n : ℝ) ^ ((3 : ℝ) / 2))
  have hfun : (fun ω => sNode Φ n l ω - sNode Φ n k ω) = fun ω => ∑ j ∈ Finset.Icc 1 n,
      (ind (min l n) j - ind (min k n) j) / (n : ℝ) ^ ((3 : ℝ) / 2) * (Φ.M n j ω : ℝ) :=
    funext fun ω => sNode_sub Φ ω
  rw [hfun]
  refine ⟨hmem, hle.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left (sqrt_le hn hkl.le) (le_max_right _ _)).trans_eq (by ring))

end ArwInterface
