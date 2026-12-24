/-
`ℝ × ℝ^d` with the Euclidean norm.  The product `ℝ × Rd d` carries the sup norm, so it is
not an inner product space; `WithLp 2 (ℝ × Rd d)` is one.  This file carries the scalar
product, the norm, volume, null sets and the topology from one to the other.

-/
import DirectedSandpile.Defs

open MeasureTheory
open scoped ContDiff

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The identity map `WithLp 2 (ℝ × ℝ^d) ≃L ℝ × ℝ^d`. -/
noncomputable def withLpL (d : ℕ) : WithLp 2 (ℝ × Rd d) ≃L[ℝ] ℝ × Rd d :=
  WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Rd d)

theorem withLpL_apply (x : WithLp 2 (ℝ × Rd d)) : withLpL d x = x.ofLp := rfl

theorem withLpL_symm_apply (z : ℝ × Rd d) : (withLpL d).symm z = WithLp.toLp 2 z := rfl

theorem withLp_inner (p q : ℝ × Rd d) :
    inner ℝ (WithLp.toLp 2 p) (WithLp.toLp 2 q) = dot p q := by
  rw [WithLp.prod_inner_apply]
  show inner ℝ p.1 q.1 + inner ℝ p.2 q.2 = p.1 * q.1 + inner ℝ p.2 q.2
  rw [real_inner_eq_re_inner, RCLike.inner_apply]
  simp [mul_comm]

theorem withLp_norm_sq (p : ℝ × Rd d) : ‖WithLp.toLp 2 p‖ ^ 2 = dot p p := by
  rw [← withLp_inner, real_inner_self_eq_norm_sq]

theorem withLp_dist_sq (z z' : ℝ × Rd d) :
    ‖WithLp.toLp 2 z - WithLp.toLp 2 z'‖ ^ 2 = sqd z z' := by
  rw [← WithLp.toLp_sub, withLp_norm_sq]
  simp only [dot, sqd, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_sq]
  ring

theorem withLp_sqd (x y : WithLp 2 (ℝ × Rd d)) : sqd x.ofLp y.ofLp = ‖x - y‖ ^ 2 := by
  rw [← withLp_dist_sq]

theorem withLp_sqd_zero (x : WithLp 2 (ℝ × Rd d)) : sqd x.ofLp 0 = ‖x‖ ^ 2 := by
  have h := withLp_sqd x 0
  rwa [WithLp.ofLp_zero, sub_zero] at h

/-- Volume is the same on both sides, for every set. -/
theorem withLp_volume_preimage (s : Set (ℝ × Rd d)) :
    volume ((WithLp.ofLp : WithLp 2 (ℝ × Rd d) → ℝ × Rd d) ⁻¹' s) = volume s :=
  MeasurePreserving.measure_preimage_equiv
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ (Rd d)) s

theorem withLp_volume_image (s : Set (WithLp 2 (ℝ × Rd d))) :
    volume ((WithLp.ofLp : WithLp 2 (ℝ × Rd d) → ℝ × Rd d) '' s) = volume s := by
  rw [← withLp_volume_preimage, Set.preimage_image_eq _ (WithLp.ofLp_injective 2)]

/-- Almost every point is the same on both sides. -/
theorem withLp_ae_iff (P : ℝ × Rd d → Prop) :
    (∀ᵐ x : WithLp 2 (ℝ × Rd d), P x.ofLp) ↔ ∀ᵐ z : ℝ × Rd d, P z := by
  rw [ae_iff, ae_iff]
  exact Iff.of_eq (congrArg (· = 0) (withLp_volume_preimage {z | ¬ P z}))

end DirectedSandpile
