import StoredChipsShape.WeakHeightTools
import StoredChipsThreshold.Claims

/-! # The heights on the whole lattice (`WeakHeightLimit`)

For large `n` the heights on the whole lattice are those in the killing box, and they vanish far
from the origin. The sum over the sites is an integral of a step function, and moving the test
function from the corner of a cell to the point costs little. The weak limit in the box then
applies. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

private lemma heightLimit_radius (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < radius d ρ := by
  have h : 0 < ballVol d :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Pt d) one_pos).ne'
      measure_ball_lt_top.ne
  exact Real.rpow_pos_of_pos (mul_pos h hρ) _

/-- Proof of `WeakHeightLimit`. -/
theorem weakHeightLimit_holds : ArrivalsAsStacks → CellsAndLaplacian → KilledPileLimit →
    VisitedInsideBall → WholeLattice → WeakHeightLimit := by
  intro h8 h0 h10 h17a h17b R d _ ρ J hset
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hr := heightLimit_radius d hset.1
  set r := radius d ρ
  set ε : ℝ := min 1 r / 2
  have hε0 : 0 < ε := half_pos (lt_min one_pos hr)
  have hε1 : ε < min 1 r := half_lt_self (lt_min one_pos hr)
  have hsJ : r + ε ≤ J := by
    have h1 := min_le_left (1 : ℝ) r
    have h2 : 2 * r + 4 < (J : ℝ) := hset.2.2
    linarith
  obtain ⟨h17b1, h17b2, -⟩ := h17b R d ρ J hset
  filter_upwards [(h17a R d).2 ρ J hset ε hε0 hε1, h17b1, h17b2, h10 R d ρ J hset, (h8 R d).2.1]
    with ω hvis hfree hfine hlim hzero f
  set χ : Pt d → ℝ := fun x => max 0 (min 1 (r + 3 - ‖x‖)) with hχ
  set F : Pt d → ℝ := fun x => f x * χ x with hFdef
  have hF : Continuous F := f.continuous.mul
    (continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm)))
  have hF0 : ∀ x : Pt d, r + 3 < ‖x‖ → F x = 0 := by
    intro x hx
    have h : χ x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simp only [hFdef, h, mul_zero]
  have hF1 : ∀ x : Pt d, ‖x‖ ≤ r + 2 → F x = f x := by
    intro x hx
    have h : χ x = 1 := by
      simp only [hχ, min_eq_left (show (1 : ℝ) ≤ r + 3 - ‖x‖ by linarith),
        max_eq_right zero_le_one]
    simp only [hFdef, h, mul_one]
  have hFc : HasCompactSupport F :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Pt d) (r + 3)) fun x hx =>
      hF0 x (by rwa [mem_closedBall_zero_iff, not_le] at hx)
  have hBm : ∀ n y, |boxEta J n ω y| ≤ (R.B : ℝ) := by
    intro n y
    unfold boxEta
    split_ifs
    · rw [Nat.abs_cast]
      exact_mod_cast Fin.is_le _
    · rw [abs_zero]
      exact Nat.cast_nonneg _
  have hscale : Tendsto (fun n : ℕ => scale d n) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.2 hdR)).comp tendsto_natCast_atTop_atTop
  have hB : Tendsto (fun n : ℕ => ∫ x, boxEta J n ω (cellOf (scale d n) x) * F x) atTop
      (𝓝 (ρ * ∫ x in Metric.ball (0 : Pt d) r, f x)) := by
    have h := hlim.2.2 F hF hFc
    have e : ∫ x, Set.indicator (Metric.ball (0 : Pt d) r) (fun _ => ρ) x * F x
        = ρ * ∫ x in Metric.ball (0 : Pt d) r, f x := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Metric.ball (0 : Pt d) r
      · have h1 := mem_ball_zero_iff.1 hx
        simp only [Set.indicator_of_mem hx, hF1 x (by linarith)]
      · simp only [Set.indicator_of_notMem hx, zero_mul]
    rwa [e] at h
  have hdiff : Tendsto (fun n : ℕ =>
      (∫ x, boxEta J n ω (cellOf (scale d n) x)
        * F ((scale d n)⁻¹ • toPt (cellOf (scale d n) x)))
        - ∫ x, boxEta J n ω (cellOf (scale d n) x) * F x) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    set W := volume.real (Metric.closedBall (0 : Pt d) (r + 3 + 1)) with hW
    have hW0 : 0 ≤ W := measureReal_nonneg
    set e : ℝ := δ / (2 * (R.B * W + 1)) with he
    have he0 : 0 < e := by
      rw [he]
      positivity
    obtain ⟨τ, hτ, hτF⟩ := Metric.uniformContinuous_iff.1
      (hFc.uniformContinuous_of_continuous hF) e he0
    filter_upwards [hscale.eventually_gt_atTop (d / τ), hscale.eventually_ge_atTop (d : ℝ)]
      with n h1 h2
    have hL : 0 < scale d n := lt_of_lt_of_le hdR h2
    have hdL : (d : ℝ) / scale d n ≤ 1 := (div_le_one hL).2 h2
    have hdτ : (d : ℝ) / scale d n < τ := by
      rw [div_lt_iff₀ hL, mul_comm]
      exact (div_lt_iff₀ hτ).1 h1
    have h := heightLimit_corner hL (hBm n) hF hFc hF0 he0.le hdL fun x y hxy => by
      have h := @hτF x y (by
        rw [dist_eq_norm]
        exact hxy.trans_lt hdτ)
      rw [Real.dist_eq] at h
      exact h.le
    rw [Real.dist_eq, sub_zero]
    refine h.trans_lt ?_
    rw [← hW]
    have h3 : e * (R.B * W + 1) = δ / 2 := by
      rw [he, div_mul_eq_mul_div, div_eq_div_iff (by positivity) two_ne_zero]
      ring
    have h4 : (R.B : ℝ) * e * W = e * (R.B * W) := by ring
    linarith
  have hA := hdiff.add hB
  simp only [sub_add_cancel, zero_add] at hA
  refine hA.congr' ?_
  filter_upwards [hvis, hfree, eventually_ge_atTop 1] with n h1 h2 h3
  have hL : 0 < scale d n :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 h3) _
  obtain ⟨heq, hfar⟩ := heightLimit_heights ω hsJ h2 (hfine n).2 h1 hzero
  set g : Site d → ℝ := fun y => boxEta J n ω y * F ((scale d n)⁻¹ • toPt y) with hg
  have hgs : (Function.support g).Finite := by
    refine (killBox d J n).finite_toSet.subset fun y hy => ?_
    by_contra h
    exact hy (by simp only [hg, boxEta, ite_eq_right (show y ∉ killBox d J n from h), zero_mul])
  have hpow : scale d n ^ d = (n : ℝ) :=
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) hd.ne'
  have hsum : ∑ᶠ x : Site d, (heights ω.2 (source d n) ω.1 (freeJumps n ω) x : ℝ)
      * f ((scale d n)⁻¹ • toPt x) = ∑ᶠ y, g y := by
    refine finsum_congr fun x => ?_
    rw [heq x]
    by_cases hx : (r + ε) * scale d n ≤ ‖toPt x‖
    · simp only [hg, hfar x hx, zero_mul]
    have h : ‖(scale d n)⁻¹ • toPt x‖ ≤ r + 2 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hL, inv_mul_le_iff₀ hL, mul_comm]
      have h5 := mul_le_mul_of_nonneg_right (show r + ε ≤ r + 2 by
        have := min_le_left (1 : ℝ) r
        linarith) hL.le
      linarith [not_le.1 hx]
    simp only [hg, hF1 _ h]
  have h := (h0 d).2.1 (scale d n) hL g hgs
  rw [hpow] at h
  rw [hsum, ← h]

end HeightStacks.Shape
