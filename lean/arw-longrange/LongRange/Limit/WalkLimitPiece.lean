/-
The walk on large tori (lines 303-305): on the torus of side `2 m + 1` the sums of functions of the
shortest representative are the sums over the box of radius `m`, so the normalizing constant and
`P^{*2}(0)` tend to those of the lattice.
-/
import LongRange.StageBLimitPieces
import LongRange.WalkShells

open ArwMonotonicity ArwDensity Filter
open scoped Topology

namespace ArwLongrange
namespace StageB
namespace LimitLift

variable {d : ℕ}

/-- A site of the box of radius `m` is the shortest representative of its class on the torus of side
`2 m + 1`. -/
lemma torusLift_cast {m : ℕ} {y : Site d} (hy : y ∈ box d m) :
    torusLift (fun i => (y i : ZMod (2 * m + 1))) = y := by
  funext i
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hy
  have h := hy i
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩ <;> push_cast <;> omega

/-- The shortest representatives on the torus of side `2 m + 1` are the sites of the box of radius
`m`. -/
lemma sum_torus (m : ℕ) (f : Site d → ℝ) :
    ∑ x : Torus d (2 * m + 1), f (torusLift x) = ∑ y ∈ box d m, f y := by
  refine Finset.sum_bij' (fun x _ => torusLift x) (fun y _ i => (y i : ZMod (2 * m + 1)))
    (fun x _ => ?_) (fun _ _ => Finset.mem_univ _) (fun x _ => ?_)
    (fun y hy => torusLift_cast hy) (fun _ _ => rfl)
  · simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h := ZMod.valMinAbs_mem_Ioc (x i)
    simp only [Set.mem_Ioc] at h
    push_cast at h
    simp only [torusLift]
    omega
  · funext i
    exact ZMod.coe_valMinAbs (x i)

/-- The sums over the boxes tend to the sum over the lattice. -/
lemma tendsto_sum_box {f : Site d → ℝ} (hf : Summable f) :
    Tendsto (fun m => ∑ y ∈ box d m, f y) atTop (𝓝 (∑' y, f y)) :=
  hf.hasSum.comp <| tendsto_atTop_finset_of_monotone
    (monotone_nat_of_le_succ fun m => WalkShells.box_mono d m) fun x => by
      obtain ⟨m, hm⟩ := WalkShells.exists_box d {x}
      exact ⟨m, hm (Finset.mem_singleton_self x)⟩

end LimitLift

open LimitLift

/-- **L2. The walk on large tori.** -/
theorem WalkLimitPiece_holds : WalkLimitPiece := by
  intro hM d hd α hα
  obtain ⟨hsum, c, C, hc, -, hbd⟩ := hM d hd
  have hs : Summable fun x : Site d => weight α x := hsum α hα.1
  have hε : 0 < eps d α := (mul_pos hc hα.1).trans_le (hbd α hα).1
  have hT : 0 < ∑' x : Site d, weight α x := inv_pos.1 hε
  have hsq : Summable fun x : Site d => weight α x ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => by
      rw [sq]
      exact mul_le_of_le_one_right (WalkShells.weight_nonneg α x)
        (WalkShells.weight_le_one hα.1 x)) hs
  have htor : ∀ m, torusEps d (2 * m + 1) α = (∑ y ∈ box d m, weight α y)⁻¹ := fun m => by
    unfold torusEps torusWeight
    rw [sum_torus m (weight α)]
  have h1 : Tendsto (fun m => torusEps d (2 * m + 1) α) atTop (𝓝 (eps d α)) := by
    simp only [htor]
    exact (tendsto_sum_box hs).inv₀ hT.ne'
  refine ⟨h1, ?_, ?_⟩
  · have h2 : returnTwo d α = eps d α ^ 2 * ∑' x : Site d, weight α x ^ 2 := by
      unfold returnTwo stepP
      rw [← tsum_mul_left]
      exact tsum_congr fun x => by rw [WalkShells.weight_neg]; ring
    have h3 : ∀ m, ∑ x : Torus d (2 * m + 1), torusStep α x ^ 2
        = torusEps d (2 * m + 1) α ^ 2 * ∑ y ∈ box d m, weight α y ^ 2 := fun m => by
      rw [← sum_torus m (fun y => weight α y ^ 2), Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [torusStep, torusWeight, mul_pow]
    rw [h2]
    simp only [h3]
    exact (h1.pow 2).mul (tendsto_sum_box hsq)
  · filter_upwards [(tendsto_sum_box hs).eventually_const_lt hT] with m hm
    rw [htor]
    exact inv_anti₀ hm (hs.sum_le_tsum _ fun x _ => WalkShells.weight_nonneg α x)

end StageB
end ArwLongrange
