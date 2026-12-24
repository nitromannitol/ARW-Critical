/-
The coefficient of order `n` of the mean count of the walk on a finite set of sites equals the sum,
over the sets of oriented nearest neighbour edges, of the part `kappa` which uses every edge of the
set, divided by `(2d)^n`. The walk at retention `p` puts the weight `p / (2d)` on every oriented
edge, so its coefficient is the coefficient of the full edge set rescaled; the alternating sums
defining `kappa` are then inverted over the subsets of the edge set.
-/
import HighDim.Pieces
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Module.Equiv

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-- Rescaling the variable by a positive factor `c` multiplies the Taylor coefficient of order `n`
at `0`, taken from the right, by `c ^ n`. No smoothness is needed, since the rescaling is a linear
isomorphism which maps the half line onto itself. -/
lemma coef_comp_mul (g : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    coef (fun p => g (p * c)) n = c ^ n * coef g n := by
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc.ne')
  have he : ∀ p, e p = p * c := fun p => rfl
  have hpre : e ⁻¹' Set.Ici 0 = Set.Ici 0 := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Ici, he, mul_nonneg_iff_of_pos_right hc]
  have h := e.iteratedFDerivWithin_comp_right g (uniqueDiffOn_Ici 0) (x := 0)
    (by simp only [he, zero_mul, Set.mem_Ici, le_refl]) n
  rw [hpre, he, zero_mul] at h
  have key : ∀ m : Fin n → ℝ,
      ((iteratedFDerivWithin ℝ n g (Set.Ici 0) 0).compContinuousLinearMap
        fun _ => (e : ℝ →L[ℝ] ℝ)) m =
        iteratedFDerivWithin ℝ n g (Set.Ici 0) 0 (fun i => c • m i) := by
    intro m
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    rw [ContinuousLinearEquiv.coe_coe, he, smul_eq_mul, mul_comm]
  unfold coef
  rw [show (fun p => g (p * c)) = g ∘ e from rfl, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedDerivWithin_eq_iteratedFDerivWithin, h, key,
    ContinuousMultilinearMap.map_smul_univ _ (fun _ => c) (fun _ => (1 : ℝ)), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_div_assoc]

/-- Inversion of the alternating sum over subsets: summing over all subsets `E` of `A` the
alternating sums of `c` over the subsets of `E` gives back `c A`. -/
lemma sum_powerset_alt {α : Type*} (c : Finset α → ℝ) (A : Finset α) :
    ∑ E ∈ A.powerset, ∑ E' ∈ E.powerset, (-1 : ℝ) ^ (E.card - E'.card) * c E' = c A := by
  classical
  rw [Finset.sum_comm' (t' := A.powerset) (s' := fun E' => Finset.Icc E' A) (fun E E' => by
    simp only [Finset.mem_powerset, Finset.mem_Icc]
    exact ⟨fun h => ⟨⟨h.2, h.1⟩, h.2.trans h.1⟩, fun h => ⟨h.1.2, h.1.1⟩⟩)]
  rw [Finset.sum_eq_single_of_mem A (Finset.mem_powerset_self A)]
  · simp
  · intro E' hE' hne
    rw [Finset.mem_powerset] at hE'
    have hdis : ∀ F ∈ (A \ E').powerset, Disjoint E' F := fun F hF =>
      Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hF) Finset.disjoint_sdiff
    rw [Finset.Icc_eq_image_powerset hE', Finset.sum_image]
    · have key : ∀ F ∈ (A \ E').powerset,
          (-1 : ℝ) ^ ((E' ∪ F).card - E'.card) * c E' = (-1 : ℝ) ^ F.card * c E' := by
        intro F hF
        rw [Finset.card_union_of_disjoint (hdis F hF), Nat.add_sub_cancel_left]
      rw [Finset.sum_congr rfl key, ← Finset.sum_mul]
      have hne' : (A \ E').Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
        exact fun h => hne (Finset.Subset.antisymm hE' h)
      have h0 := congrArg (Int.cast : ℤ → ℝ)
        (Finset.sum_powerset_neg_one_pow_card_of_nonempty hne')
      push_cast at h0
      rw [h0, zero_mul]
    · intro F hF G hG hFG
      have hFG' : E' ∪ F = E' ∪ G := hFG
      rw [← Finset.union_sdiff_cancel_left (hdis F hF), hFG',
        Finset.union_sdiff_cancel_left (hdis G hG)]

/-- **Decomposition.** The coefficient of order `n` of the mean count of the walk on `V` is the
sum of `kappa` over the sets of oriented nearest neighbour edges of `V`, divided by `(2d)^n`. -/
theorem Decomposition_holds : Decomposition := by
  intro lam _ d hd V n _
  set A := Finset.univ.filter fun e : V × V => Adj (e.1 : Site d) e.2 with hA
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc : (0 : ℝ) < 1 / (2 * d) := one_div_pos.mpr (by linarith)
  have hW : ∀ p : ℝ, p • walkM d V = ind A (p * (1 / (2 * d))) := by
    intro p
    ext i j
    rw [Matrix.smul_apply]
    simp only [walkM, grid, ind, hA, Matrix.of_apply, Finset.mem_filter,
      Finset.mem_univ, true_and, smul_eq_mul]
    split_ifs <;> ring
  have hm : mcoef d lam V n = (1 / (2 * d)) ^ n * coef (fun y => meanW lam (ind A y)) n := by
    unfold mcoef
    simp only [hW]
    exact coef_comp_mul (fun y => meanW lam (ind A y)) hc n
  rw [hm]
  simp only [kappa]
  rw [sum_powerset_alt, div_pow, one_pow]
  ring

end ArwHighDim
