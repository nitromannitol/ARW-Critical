import D4.Statements

/-!
# The unit ball is a bounded smooth domain

The theorems that assume `D4.IsSmoothDomain` are therefore not empty.
-/

open Set Metric Sandpile Sandpile.Continuum
open scoped ContDiff

namespace D4

/-- A linear isometry from `ℝ³ × ℝ` onto `ℝ⁴` that sends the last unit vector to `w`. -/
private lemma exists_isometry_last (w : E4) (hw : ‖w‖ = 1) :
    ∃ P : WithLp 2 (LatticeProb.Sobolev.Space 3 × ℝ) ≃ₗᵢ[ℝ] E4,
      P (WithLp.toLp 2 (0, 1)) = w := by
  have h4 : Module.finrank ℝ (WithLp 2 (LatticeProb.Sobolev.Space 3 × ℝ)) = 4 := by
    rw [(WithLp.linearEquiv 2 ℝ (LatticeProb.Sobolev.Space 3 × ℝ)).finrank_eq,
      Module.finrank_prod]
    simp
  set J : WithLp 2 (LatticeProb.Sobolev.Space 3 × ℝ) ≃ₗᵢ[ℝ] E4 :=
    ((stdOrthonormalBasis ℝ _).reindex (finCongr h4)).repr with hJ
  have he : ‖J (WithLp.toLp 2 (0, 1))‖ = ‖w‖ := by
    rw [J.norm_map, hw]
    simp
  exact ⟨J.trans (ℝ ∙ (J (WithLp.toLp 2 (0, 1)) - w))ᗮ.reflection,
    Submodule.reflection_sub he⟩

/-- At every point of the unit sphere the unit ball lies above a smooth graph. -/
private lemma nonempty_boundaryGraph_ball (p : E4) (hp : ‖p‖ = 1) :
    Nonempty (SmoothBoundaryGraph (LatticeProb.Sobolev.Space 3) E4 (ball (0 : E4) 1) p) := by
  obtain ⟨P, hP⟩ := exists_isometry_last (-p) (by rw [norm_neg, hp])
  -- in these coordinates the ball has its centre at height one
  have hchart : ∀ (a : LatticeProb.Sobolev.Space 3) (y : ℝ),
      ‖rigidChart P p (a, y)‖ ^ 2 = ‖a‖ ^ 2 + (y - 1) ^ 2 := by
    intro a y
    have hp' : P (WithLp.toLp 2 (0, -1)) = p := by
      have : (WithLp.toLp 2 (0, -1) : WithLp 2 (LatticeProb.Sobolev.Space 3 × ℝ))
          = -WithLp.toLp 2 (0, 1) := by
        rw [← WithLp.toLp_neg]; simp
      rw [this, map_neg, hP, neg_neg]
    have hsum : rigidChart P p (a, y) = P (WithLp.toLp 2 (a, y - 1)) := by
      rw [rigidChart_apply]
      rw [← hp']
      rw [← map_add, ← WithLp.toLp_add]
      simp [sub_eq_add_neg]
    rw [hsum, P.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp [sq_abs]
  refine ⟨⟨P, 1 / 2, by norm_num, fun a => 1 - Real.sqrt (1 - ‖a‖ ^ 2), by simp, ?_, ?_⟩⟩
  · refine contDiffAt_const.sub (ContDiffAt.sqrt ?_ (by simp))
    exact contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
  · intro a ha y hy
    rw [mem_ball_zero_iff] at ha ⊢
    have ha2 : ‖a‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg a]
    have hs := Real.sq_sqrt (show 0 ≤ 1 - ‖a‖ ^ 2 by linarith)
    have hs0 := Real.sqrt_nonneg (1 - ‖a‖ ^ 2)
    have hs1 : 1 / 2 < Real.sqrt (1 - ‖a‖ ^ 2) := by nlinarith
    rw [← sq_lt_one_iff₀ (norm_nonneg _), hchart]
    constructor
    · intro h
      nlinarith [hy.2]
    · intro h
      nlinarith [hy.2]

/-- The open unit ball of `ℝ⁴` is a bounded smooth domain. -/
theorem isSmoothDomain_ball : IsSmoothDomain (Metric.ball (0 : E4) 1) := by
  refine ⟨⟨isOpen_ball, isBounded_ball, ⟨0, mem_ball_self one_pos⟩⟩, fun p hp => ?_⟩
  rw [frontier_ball (0 : E4) one_ne_zero, mem_sphere_zero_iff_norm] at hp
  exact nonempty_boundaryGraph_ball p hp

end D4
