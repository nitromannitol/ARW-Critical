/-
The two cases exclude each other. For the closed unit box `W` the lattice set `nW ∩ ℤ^d` is the
box of side `2n`, so in case (ii), with `L = ε = 1`, the sink odometer at the origin is at least
`c n²`. It is at most the open odometer of the same set, which is `o(n²)` in case (i).
-/
import OdometerGrowth.Constants
import OdometerGrowth.SinkLeOpen
import Mathlib.Analysis.Convex.Measure

noncomputable section

open Filter Topology MeasureTheory
open scoped Classical Pointwise

namespace OdometerGrowth

variable {d : ℕ}

/-- The closed unit box of `ℝ^d`. -/
def unitBox (d : ℕ) : Set (Rd d) := {x | ∀ i, |x i| ≤ 1}

theorem isBounded_unitBox : Bornology.IsBounded (unitBox d) := by
  refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt d, fun x hx => ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have h : ∀ i ∈ (Finset.univ : Finset (Fin d)), ‖x i‖ ^ 2 ≤ (1 : ℝ) := fun i _ => by
    rw [Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hx i)
  exact (Finset.sum_le_sum h).trans (by simp)

theorem convex_unitBox : Convex ℝ (unitBox d) := by
  intro x hx y hy a b ha hb hab i
  calc |(a • x + b • y) i| = |a * x i + b * y i| := by simp
    _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = 1 := by rw [mul_one, mul_one, hab]

theorem discretize_unitBox {n : ℕ} (hn : 0 < n) :
    (discretize (unitBox d) n : Set (Site d)) = boxZ (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  ext y
  change toE y ∈ (n : ℝ) • unitBox d ↔ ∀ i, |(y i : ℝ)| ≤ n
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hn'.ne']
  refine forall_congr' fun i => ?_
  have h : ((n : ℝ)⁻¹ • toE y) i = (n : ℝ)⁻¹ * (y i : ℝ) := by simp [toE]
  rw [h, abs_mul, abs_inv, abs_of_pos hn', inv_mul_le_iff₀ hn', mul_one]

theorem exclusive_of (h9 : SinkLeOpen) : Exclusive := by
  intro d hd η c hc hquad hsub
  have h1 := hquad 1 1 one_pos one_pos
  have h2 := hsub (unitBox d) isBounded_unitBox (convex_unitBox.addHaar_frontier volume)
    (c / 2) (half_pos hc)
  obtain ⟨n, ⟨h1n, h2n⟩, hn⟩ := ((h1.and h2).and (eventually_gt_atTop 0)).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : (0 : Site d) ∈ deep (boxZ (n : ℝ)) (1 * n) := by
    refine ⟨fun i => by simp, fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := not_forall.1 hy
    have h3 : dist ((0 : Site d) i) (y i) ≤ dist (0 : Site d) y := dist_le_pi_dist _ _ i
    rw [Int.dist_eq] at h3
    simp only [Pi.zero_apply, Int.cast_zero, zero_sub, abs_neg] at h3
    rw [one_mul]
    exact (not_le.1 hi).le.trans h3
  have h4 := h1n (boxZ (n : ℝ)) (by rw [one_mul]) 0 hz
  have h5 := h9 d (by omega) η (boxZ (n : ℝ)) (boxZ_finite _) 0
  have h6 := h2n 0
  rw [discretize_unitBox hn] at h6
  have h7 : (wSink η (boxZ (n : ℝ)) 0 : ℝ) ≤ (vOpen η (boxZ (n : ℝ)) 0 : ℝ) := by
    exact_mod_cast h5
  have h8 : 0 < c * (n : ℝ) ^ 2 := by positivity
  linarith

theorem exclusive : Exclusive := exclusive_of sinkLeOpen

end OdometerGrowth

#print axioms OdometerGrowth.exclusive_of
#print axioms OdometerGrowth.exclusive
