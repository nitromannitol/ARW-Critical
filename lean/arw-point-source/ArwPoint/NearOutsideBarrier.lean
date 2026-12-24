/-
The barrier of the bound near the boundary: the face of a cube domain near a site outside, a
paraboloid plus a concave function of the distance to that face, and its average over neighbours.
-/
import ArwPoint.PiecesB
import ArwStacks.NetExt

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-- A site of a cube domain within distance `τ` of a site outside has a face of the domain at
distance at most `τ`. -/
lemma cube_face (z' x z : Site d) (m : ℕ) (τ : ℕ)
    (hz : z ∉ ArwDensity.shift d z' (cube d m)) (hτ : ∀ i, (x i - z i).natAbs ≤ τ) :
    ∃ j : Fin d, ∃ σ h : ℤ, (σ = 1 ∨ σ = -1) ∧
      (∀ y ∈ ArwDensity.shift d z' (cube d m), 1 ≤ σ * (y j - h)) ∧ σ * (x j - h) ≤ τ := by
  rw [NetExt.mem_V, not_forall] at hz
  obtain ⟨j, hj⟩ := hz
  have := hτ j
  by_cases hlow : z j < z' j
  · refine ⟨j, 1, z' j - 1, Or.inl rfl, fun y hy => ?_, by omega⟩
    have := (NetExt.mem_V.1 hy) j
    omega
  · refine ⟨j, -1, z' j + m, Or.inr rfl, fun y hy => ?_, by omega⟩
    have := (NetExt.mem_V.1 hy) j
    omega

/-- The barrier: a paraboloid around `x` plus a concave function of the distance to a face. -/
def faceBarrier (x : Site d) (j : Fin d) (σ h : ℤ) (α β L : ℝ) (y : Site d) : ℝ :=
  α * ∑ i, ((y i - x i : ℤ) : ℝ) ^ 2
    + β * (((σ * (y j - h) : ℤ) : ℝ) * (2 * L - ((σ * (y j - h) : ℤ) : ℝ)))

/-- The barrier after one step in the direction of a coordinate. -/
lemma faceBarrier_step (x : Site d) (j : Fin d) (σ h : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (α β L : ℝ) (y : Site d) (i : Fin d) (c : ℤ) (hc : c = 1 ∨ c = -1) :
    faceBarrier x j σ h α β L (Function.update y i (y i + c))
      = faceBarrier x j σ h α β L y + α * (2 * c * ((y i - x i : ℤ) : ℝ) + 1)
        + if i = j then
            β * (σ * c * (2 * L - 2 * ((σ * (y j - h) : ℤ) : ℝ)) - 1) else 0 := by
  have hc2 : (c : ℝ) ^ 2 = 1 := by
    rcases hc with rfl | rfl <;> norm_num
  have hσ2 : (σ : ℝ) ^ 2 = 1 := by
    rcases hσ with rfl | rfl <;> norm_num
  have hsq : ∑ k, ((Function.update y i (y i + c) k - x k : ℤ) : ℝ) ^ 2
      = (∑ k, ((y k - x k : ℤ) : ℝ) ^ 2) + (2 * c * ((y i - x i : ℤ) : ℝ) + 1) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun k => ((y k - x k : ℤ) : ℝ) ^ 2) (Finset.mem_univ i)]
    have h1 : ∑ k ∈ Finset.univ.erase i, ((Function.update y i (y i + c) k - x k : ℤ) : ℝ) ^ 2
        = ∑ k ∈ Finset.univ.erase i, ((y k - x k : ℤ) : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [h1, Function.update_self]
    push_cast
    linear_combination hc2
  unfold faceBarrier
  rw [hsq]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Function.update_self]
    push_cast
    linear_combination (-β * (c : ℝ) ^ 2) * hσ2 - β * hc2
  · rw [ite_eq_right hij, Function.update_of_ne (Ne.symm hij)]
    ring

/-- The average of the barrier over the neighbours. -/
lemma faceBarrier_avg [NeZero d] (x : Site d) (j : Fin d) (σ h : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (α β L : ℝ) (y : Site d) :
    nbrAvg (faceBarrier x j σ h α β L) y = faceBarrier x j σ h α β L y + α - β / d := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hi : ∀ i : Fin d, ∑ b : Bool, faceBarrier x j σ h α β L (nbr y (i, b))
      = (2 * faceBarrier x j σ h α β L y + 2 * α) - if i = j then 2 * β else 0 := by
    intro i
    have h1 : nbr y (i, true) = Function.update y i (y i + 1) := by
      rw [nbr, ite_eq_left rfl]
    have h2 : nbr y (i, false) = Function.update y i (y i + -1) := by
      rw [nbr, ite_eq_right Bool.false_ne_true]
    rw [Fintype.sum_bool, h1, h2, faceBarrier_step x j σ h hσ α β L y i 1 (Or.inl rfl),
      faceBarrier_step x j σ h hσ α β L y i (-1) (Or.inr rfl)]
    split_ifs <;> push_cast <;> ring
  unfold nbrAvg
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end ArwPoint
