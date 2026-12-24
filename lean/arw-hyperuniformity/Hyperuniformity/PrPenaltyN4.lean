/-
The end of the penalty bound: the lower bounds for `D` and `(I - P)D` are solved by the Green
matrix of the walk killed on leaving `A`, and the result is rewritten with lower integrals.
-/
import Hyperuniformity.PenaltySteps
import ArwStacks.RestrictTransient
import ArwStacks.LeastExists

open MeasureTheory
open scoped ENNReal NNReal Classical
open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys)

/-- A lower bound for `(I - P)D` inside `A` and for `D` outside `A` gives one for `D` inside. -/
private lemma green_bound (A0 : Finset S.V) (D q c : S.V → ℝ)
    (hD : ∀ k, -(q k) ≤ D k) (hr : ∀ j, -(c j) ≤ D j - ∑ k, S.net.P j k * D k) (x : A0) :
    -(∑ j : A0, (S.net.restrict A0).green x j * (c j + ∑ k ∈ A0ᶜ, S.net.P j k * q k)) ≤ D x := by
  set N := S.net.restrict A0 with hN
  have htr : N.Transient := RestrictTransient_holds S.net S.transient A0
  have hinv : N.green * (1 - N.P) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (Stops.det_ne_zero N htr))
  set e : A0 → ℝ := (1 - N.P).mulVec fun j => D j with he
  have hDe : N.green.mulVec e = fun j : A0 => D j := by
    rw [he, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hle : ∀ j : A0, -(c j + ∑ k ∈ A0ᶜ, S.net.P j k * q k) ≤ e j := by
    intro j
    have h1 : e j = D j - ∑ k : A0, S.net.P j k * D k := by
      rw [he, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      congr 1
      exact Finset.sum_congr rfl fun k _ => congrArg (· * D k) (Restr.P_restrict S.net A0 j k)
    have h2 : ∑ k : A0, S.net.P j k * D k + ∑ k ∈ A0ᶜ, S.net.P j k * D k
        = ∑ k, S.net.P j k * D k := by
      rw [Finset.sum_coe_sort A0 fun k => S.net.P j k * D k, Finset.sum_add_sum_compl]
    have h3 : -(∑ k ∈ A0ᶜ, S.net.P j k * q k) ≤ ∑ k ∈ A0ᶜ, S.net.P j k * D k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (hD k) (Least.P_nonneg S.net j k)
    have h4 := hr j
    linarith
  have h5 := congrFun hDe x
  rw [← h5, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (hle j) (Least.green_nonneg N htr x j)

private lemma walkReward_nonneg (v : ∀ k, S.A k → ℝ≥0) (j : S.V) : 0 ≤ S.walkReward v j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (Least.green_nonneg S.net S.transient j k)
    (Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (v k a).coe_nonneg)

private lemma reward_ne_top (v : ∀ k, S.A k → ℝ≥0) (ω : Env S.A) (z : S.V → ℤ) :
    S.reward v ω z ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun _ _ => ENNReal.sum_ne_top.2 fun _ _ =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _)

end Sys

private lemma ofReal_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases h : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ hf)).le
  · rw [integral_undef h, ENNReal.ofReal_zero]
    exact zero_le

/-- The penalty bound from the bounds on `D`. -/
theorem pN4_holds : pN4 := by
  intro _ _ _ _ hproj S w v A0 x h t J damp G
  have hd0 : ∀ ω, 0 ≤ S.damp w h t ω := fun ω => (Real.exp_pos _).le
  set R : Env S.A → ℝ := fun ω => (S.addReward v x (S.after h ω)).toReal with hR
  have hR0 : ∀ ω, 0 ≤ R ω := fun ω => ENNReal.toReal_nonneg
  set q : S.V → ℝ := S.walkReward v with hq
  set c : S.V → ℝ := fun j => (t : ℝ) * (1 - S.s j) * S.walkReward w j * S.walkReward v j with hc
  have hq0 : ∀ j, 0 ≤ q j := S.walkReward_nonneg v
  have hG0 : ∀ j : A0, 0 ≤ G x j := fun j =>
    Least.green_nonneg _ (RestrictTransient_holds S.net S.transient A0) x j
  have hc0 : ∀ j, 0 ≤ c j := fun j => mul_nonneg
    (mul_nonneg (mul_nonneg t.coe_nonneg (by linarith [S.s_lt j])) (S.walkReward_nonneg w j))
    (hq0 j)
  have hb0 : ∀ j : A0, 0 ≤ ∑ k ∈ A0ᶜ, S.net.P j k * q k := fun j =>
    Finset.sum_nonneg fun k _ => mul_nonneg (Least.P_nonneg S.net j k) (hq0 k)
  have hD := S.green_bound A0 (S.penD w v h t) q c (fun k => (hproj S w v h t k).2.1)
    (fun j => (hproj S w v h t j).2.2) x
  have hpen : S.penD w v h t x
      = q x * ∫ ω, S.damp w h t ω ∂S.law - ∫ ω, S.damp w h t ω * R ω ∂S.law := rfl
  have hsum : ∑ j : A0, G x j * (c j + ∑ k ∈ A0ᶜ, S.net.P j k * q k)
      = ∑ j : A0, G x j * ∑ k ∈ A0ᶜ, S.net.P j k * q k
        + (t : ℝ) * ∑ j : A0, G x j * (1 - S.s j) * S.walkReward w j * S.walkReward v j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hc]
    ring
  have hreal : ∫ ω, S.damp w h t ω * R ω ∂S.law
      ≤ q x * ∫ ω, S.damp w h t ω ∂S.law
        + ∑ j : A0, G x j * ∑ k ∈ A0ᶜ, S.net.P j k * q k
        + (t : ℝ) * ∑ j : A0, G x j * (1 - S.s j) * S.walkReward w j * S.walkReward v j := by
    change -(∑ j : A0, G x j * (c j + ∑ k ∈ A0ᶜ, S.net.P j k * q k)) ≤ S.penD w v h t x at hD
    rw [hsum, hpen] at hD
    linarith
  have hA : 0 ≤ ∑ j : A0, G x j * ∑ k ∈ A0ᶜ, S.net.P j k * q k :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hG0 j) (hb0 j)
  have hB : 0 ≤ (t : ℝ) * ∑ j : A0, G x j * (1 - S.s j) * S.walkReward w j * S.walkReward v j :=
    mul_nonneg t.coe_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (mul_nonneg (hG0 j) (by linarith [S.s_lt j])) (S.walkReward_nonneg w j)) (hq0 j))
  have hI0 : 0 ≤ ∫ ω, S.damp w h t ω ∂S.law := integral_nonneg hd0
  have hlhs : ∫⁻ ω, damp ω * S.addReward v x (S.after h ω) ∂S.law
      = ENNReal.ofReal (∫ ω, S.damp w h t ω * R ω ∂S.law) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hproj S w v h t x).1
      (ae_of_all _ fun ω => mul_nonneg (hd0 ω) (hR0 ω))]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_mul (hd0 ω)]
    exact congrArg _ (ENNReal.ofReal_toReal (S.reward_ne_top _ _ _)).symm
  rw [hlhs]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (hq0 x) hI0) hA) hB,
    ENNReal.ofReal_add (mul_nonneg (hq0 x) hI0) hA, ENNReal.ofReal_mul (hq0 x)]
  exact add_le_add (add_le_add (mul_le_mul_right (ofReal_integral_le _ _ hd0) _) le_rfl) le_rfl

end ArwLower
