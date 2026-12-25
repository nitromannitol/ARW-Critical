import StoredChipsShape.Claims

/-!
# Every site off the origin and inside the ball emits (S l.422)

The rescaled counts converge uniformly to the profile on the closed annulus, and on the closed
ball for `d = 1`. There the profile has a positive minimum.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

/-- Proof of `EmittingOffOrigin` (S l.422). -/
theorem emittingOffOrigin_holds : ObstacleEquation → KilledPileLimit → EmittingOffOrigin := by
  intro h8 h10 R d _ ρ J hs ε hε hεr
  obtain ⟨-, -, hFc, hF1, -, hFpos, hF0, -⟩ := h8 R d ρ J hs
  filter_upwards [h10 R d ρ J hs] with ω hω δ hδ
  obtain ⟨⟨-, hloc, huni⟩, -⟩ := hω
  set K : Set (Pt d) := {p | (d = 1 ∨ δ ≤ ‖p‖) ∧ ‖p‖ ≤ radius d ρ - ε} with hK
  have hKc : IsCompact K := by
    have h1 : IsClosed {p : Pt d | d = 1 ∨ δ ≤ ‖p‖} := by
      by_cases hd : d = 1
      · simp [hd]
      · simp only [hd, false_or]
        exact isClosed_le continuous_const continuous_norm
    refine (isCompact_closedBall (0 : Pt d) (radius d ρ - ε)).of_isClosed_subset
      (h1.inter (isClosed_le continuous_norm continuous_const)) fun p hp => ?_
    exact mem_closedBall_zero_iff.2 hp.2
  have hsub : d ≠ 1 → K ⊆ {0}ᶜ := by
    intro hd p hp h0
    rw [Set.mem_singleton_iff] at h0
    have h1 := hp.1.resolve_left hd
    rw [h0, norm_zero] at h1
    exact absurd hδ (not_lt.2 h1)
  have hcont : ContinuousOn (profile d ρ) K := by
    by_cases hd : d = 1
    · exact (hF1 hd).continuousOn
    · exact hFc.mono (hsub hd)
  have hpos : ∀ p ∈ K, 0 < profile d ρ p := by
    intro p hp
    by_cases h0 : p = 0
    · have hd : d = 1 := by
        by_contra hd
        exact hsub hd hp h0
      rw [h0]
      exact hF0 hd
    · exact (hFpos p h0).2 (lt_of_le_of_lt hp.2 (by linarith))
  obtain ⟨m, hm, hmin⟩ := hKc.exists_forall_le' hcont hpos
  have hconv : TendstoUniformlyOn (fun n => scaledJumps J n ω) (profile d ρ) atTop K := by
    by_cases hd : d = 1
    · exact (huni hd).tendstoUniformlyOn
    · exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_compl_singleton).1 hloc K
        (hsub hd) hKc
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv m hm, eventually_ge_atTop 1]
    with n hn hn1 x hx hxr
  have hR : 0 < scale d n := Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
  set p : Pt d := (scale d n)⁻¹ • toPt x with hp
  have hnorm : ‖p‖ = ‖toPt x‖ / scale d n := by
    rw [hp, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_eq_div]
  have hcell : cellOf (scale d n) p = x := by
    funext k
    have e : scale d n * p k = (x k : ℝ) := by
      show scale d n * ((scale d n)⁻¹ * (x k : ℝ)) = (x k : ℝ)
      rw [mul_inv_cancel_left₀ hR.ne']
    show ⌊scale d n * p k⌋ = x k
    rw [e, Int.floor_intCast]
  have hpK : p ∈ K := by
    refine ⟨hx.imp_right fun h => ?_, ?_⟩
    · rw [hnorm, le_div_iff₀ hR]
      exact h
    · rw [hnorm, div_le_iff₀ hR]
      exact hxr.le
  have h1 := hn p hpK
  rw [Real.dist_eq] at h1
  have h2 := (abs_lt.1 h1).2
  have h3 : 0 < scaledJumps J n ω p := by
    have := hmin p hpK
    linarith
  unfold scaledJumps at h3
  rw [hcell] at h3
  have h4 : 0 < boxMade J n ω x := by
    by_contra h
    exact absurd h3 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (sq_nonneg _)))
  have h5 : boxMade J n ω x = (((boxJumps J n ω x).toNat : ℕ) : ℝ) := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h5, h] at h4
    simp at h4
  · rw [h5, h] at h4
    simp at h4

end HeightStacks.Shape
