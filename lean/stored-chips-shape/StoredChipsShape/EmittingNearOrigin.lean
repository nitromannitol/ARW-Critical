import StoredChipsShape.Claims
import StoredChipsThreshold.TestBasics
import ArwStacks.NetExt
import ArwPoint.DiscreteMax

/-!
In dimension at least two every site near the origin emits. On a thin shell around the origin the
rescaled counts are close to the profile, which is large there, so the rescaled Green function is
large on the shell. It is superharmonic, hence just as large inside the shell. The potential of the
heights is bounded, and so the counts inside the shell are positive and finite.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d : ℕ}

/-! ### Superharmonicity of the Green function -/

private lemma nbrAvg_const_mul (a : ℝ) (f : Site d → ℝ) (x : Site d) :
    nbrAvg (fun y => a * f y) x = a * nbrAvg f x := by
  simp only [nbrAvg, ← Finset.mul_sum, mul_div_assoc]

private lemma green_super [NeZero d] (V : Finset (Site d)) {x : Site d} (hx : x ∈ V) :
    nbrAvg (greenAt d V 0) x ≤ greenAt d V 0 x := by
  have e : greenAt d V 0 = gpot V (fun y => if y = 0 then 1 else 0) := funext fun y => by
    by_cases hy : y ∈ V
    · rw [gpot_eq_sum _ _ hy, greenAt_symm V 0 y]
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' V (0 : Site d)]
      by_cases h0 : (0 : Site d) ∈ V
      · rw [ite_eq_left h0]
      · rw [ite_eq_right h0]
        exact dite_eq_right fun h => h0 h.2
    · have h1 : greenAt d V 0 y = 0 := dite_eq_right fun h => hy h.2
      have h2 : gpot V (fun y : Site d => if y = 0 then (1 : ℝ) else 0) y = 0 := dite_eq_right hy
      rw [h1, h2]
  have h1 : gpot V (fun y => if y = 0 then 1 else 0) x
      - nbrAvg (gpot V fun y => if y = 0 then 1 else 0) x = if x = 0 then 1 else 0 :=
    NetExt.ext0_lap V (fun j => if (j : Site d) = 0 then 1 else 0) x hx
  have h2 : (0 : ℝ) ≤ if x = 0 then 1 else 0 := by
    split_ifs
    exacts [zero_le_one, le_rfl]
  rw [e]
  linarith

private lemma greenS_super [NeZero d] (J n : ℕ) {x : Site d} (hx : x ∈ killBox d J n) :
    nbrAvg (greenS d J n) x ≤ greenS d J n x := by
  have e : greenS d J n
      = fun y => (n : ℝ) / scale d n ^ 2 * greenAt d (killBox d J n) 0 y := rfl
  rw [e, nbrAvg_const_mul]
  exact mul_le_mul_of_nonneg_left (green_super _ hx) (by positivity)

private lemma norm_nbr (y : Site d) (p : Fin d × Bool) : ‖toPt (nbr y p)‖ ≤ ‖toPt y‖ + 1 := by
  have h : toPt (nbr y p) = toPt y + EuclideanSpace.single p.1 (if p.2 then (1 : ℝ) else -1) := by
    ext i
    by_cases hi : i = p.1
    · subst hi
      cases h2 : p.2 <;> simp [toPt, nbr, h2]
    · simp [toPt, nbr, hi]
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [PiLp.norm_single]
  split_ifs <;> simp

/-- A lower bound on the shell of thickness one outside a ball holds in the ball. -/
private lemma green_min [NeZero d] {J n : ℕ} {r K : ℝ}
    (hin : ∀ y : Site d, ‖toPt y‖ ≤ r → y ∈ killBox d J n)
    (hK : ∀ y : Site d, r < ‖toPt y‖ → ‖toPt y‖ ≤ r + 1 → K ≤ greenS d J n y)
    {x : Site d} (hx : ‖toPt x‖ ≤ r) : K ≤ greenS d J n x := by
  have h : (-1) * greenS d J n x ≤ -K := by
    refine ArwPoint.DiscreteMax_holds d ((killBox d J n).filter fun y => ‖toPt y‖ ≤ r)
      (fun y => (-1) * greenS d J n y) (-K) (fun y hy => ?_) (fun y hy p hp => ?_) x
      (Finset.mem_filter.2 ⟨hin x hx, hx⟩)
    · rw [nbrAvg_const_mul]
      have h1 := greenS_super J n (Finset.mem_filter.1 hy).1
      change (-1) * greenS d J n y ≤ (-1) * nbrAvg (greenS d J n) y
      linarith
    · have h1 : r < ‖toPt (nbr y p)‖ := by
        by_contra h
        exact hp (Finset.mem_filter.2 ⟨hin _ (not_lt.1 h), not_lt.1 h⟩)
      have h2 := hK _ h1 ((norm_nbr y p).trans
        (by linarith [(Finset.mem_filter.1 hy).2] : ‖toPt y‖ + 1 ≤ r + 1))
      change (-1) * greenS d J n (nbr y p) ≤ -K
      linarith
  linarith

/-! ### The potential of the heights, and the scale -/

private lemma boxEta_mem {B : ℕ} (J n : ℕ) (ω : DirSt d × (Site d → ℕ → Fin (B + 1)))
    (x : Site d) : 0 ≤ boxEta J n ω x ∧ boxEta J n ω x ≤ B := by
  unfold boxEta
  split_ifs
  · exact ⟨Nat.cast_nonneg _, Nat.cast_le.2 (Fin.is_le _)⟩
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩

private lemma scale_atTop (d : ℕ) [NeZero d] : Tendsto (fun n : ℕ => scale d n) atTop atTop := by
  have hd : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos d))
  exact (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop

/-- The rescaled potential of the heights has a bound that does not depend on the outcome. -/
private lemma pot_bound [NeZero d] (h0 : KilledWalkGreenBounds) (B J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ scale d n → ∀ ω : DirSt d × (Site d → ℕ → Fin (B + 1)),
      ∀ x ∈ killBox d J n, 0 ≤ gpot (killBox d J n) (boxEta J n ω) x / scale d n ^ 2 ∧
        gpot (killBox d J n) (boxEta J n ω) x / scale d n ^ 2 ≤ C := by
  obtain ⟨G, hG, h⟩ := gpot_one_le h0 d
  refine ⟨B * (G * (2 * J) ^ 2), by positivity, fun n hs ω x hx => ?_⟩
  have hs0 : 0 < scale d n := one_pos.trans_le hs
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJs : 1 ≤ (J : ℝ) * scale d n := one_le_mul_of_one_le_of_one_le hJ1 hs
  have hL : 1 ≤ ⌈(J : ℝ) * scale d n⌉₊ := Nat.ceil_pos.2 (one_pos.trans_le hJs)
  have hL2 : (⌈(J : ℝ) * scale d n⌉₊ : ℝ) ≤ 2 * J * scale d n := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hJs)]
  obtain ⟨h1, h2⟩ := h (0 : Site d) _ hL
  have hgr : ∀ y z, 0 ≤ greenAt d (killBox d J n) y z := h2
  have hone : gpot (killBox d J n) 1 x ≤ G * (⌈(J : ℝ) * scale d n⌉₊ : ℝ) ^ 2 := (h1 x).2
  constructor
  · refine div_nonneg ?_ (sq_nonneg _)
    rw [gpot_eq_sum _ _ hx]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hgr x y) (boxEta_mem J n ω y).1
  · rw [div_le_iff₀ (by positivity)]
    calc gpot (killBox d J n) (boxEta J n ω) x
        ≤ gpot (killBox d J n) (fun _ => (B : ℝ)) x :=
          gpot_mono hgr (fun y _ => (boxEta_mem J n ω y).2) hx
      _ = B * gpot (killBox d J n) 1 x := gpot_const _ _ hx
      _ ≤ B * (G * (2 * J * scale d n) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (hone.trans ?_) (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hL2 2) hG.le
      _ = B * (G * (2 * J) ^ 2) * scale d n ^ 2 := by ring

/-! ### Sites and points -/

private lemma cell_point {s : ℝ} (hs : 0 < s) (y : Site d) : cellOf s (s⁻¹ • toPt y) = y := by
  funext i
  change ⌊s * (s⁻¹ * (y i : ℝ))⌋ = y i
  rw [mul_inv_cancel_left₀ hs.ne', Int.floor_intCast]

private lemma mem_killBox {J n : ℕ} {y : Site d} (h : ‖toPt y‖ < J * scale d n) :
    y ∈ killBox d J n := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  have h1 : |(y i : ℝ)| ≤ ‖toPt y‖ := PiLp.norm_apply_le (toPt y) i
  have h2 : ((|y i| : ℤ) : ℝ) < ((⌈(J : ℝ) * scale d n⌉₊ : ℤ) : ℝ) := by
    rw [Int.cast_abs, Int.cast_natCast]
    exact (h1.trans_lt h).trans_le (Nat.le_ceil _)
  have h3 := abs_lt.1 (Int.cast_lt.1 h2)
  refine Finset.mem_Ioo.2 ⟨?_, ?_⟩
  · change (0 : ℤ) - (⌈(J : ℝ) * scale d n⌉₊ : ℤ) < y i
    linarith [h3.1]
  · change y i < (0 : ℤ) + (⌈(J : ℝ) * scale d n⌉₊ : ℤ)
    linarith [h3.2]

/-! ### The proof -/

theorem emittingNearOrigin_holds : PotentialEquation → ObstacleEquation → KilledPileLimit →
    KilledWalkGreenBounds → EmittingNearOrigin := by
  intro hB4 hB8 hB10 h0 R d _ ρ J hset hd
  have hinf : Tendsto (profile d ρ) (𝓝[≠] 0) atTop := (hB8 R d ρ J hset).2.2.2.2.2.2.2 hd
  have hr : 0 ≤ radius d ρ :=
    Real.rpow_nonneg (mul_nonneg ENNReal.toReal_nonneg hset.1.le) _
  have hJ4 : (4 : ℝ) < J := by linarith [hset.2.2]
  have hJ : 1 ≤ J := by
    have h1 : (1 : ℝ) ≤ J := by linarith
    exact_mod_cast h1
  obtain ⟨C, hC, hpot⟩ := pot_bound (d := d) h0 R.B J hJ
  obtain ⟨ε, hε, hF⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hinf.eventually_ge_atTop (3 * C + 5)))
  obtain ⟨δ, hδ, hδε, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ < ε ∧ δ ≤ 1 :=
    ⟨min (ε / 3) 1, lt_min (by linarith) one_pos,
      by linarith [min_le_left (ε / 3) 1], min_le_right _ _⟩
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [(hB4 R d ρ J hset).1, hB10 R d ρ J hset] with ω h4 h10
  have hK := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_compl_singleton).1 h10.1.2.1
    (Metric.closedBall 0 (2 * δ) \ Metric.ball 0 δ)
    (fun p hp => Set.mem_compl_singleton_iff.2 fun h =>
      hp.2 (by rw [h]; exact Metric.mem_ball_self hδ))
    ((isCompact_closedBall _ _).diff Metric.isOpen_ball)
  filter_upwards [h4 (1 / 2) (by norm_num), Metric.tendstoUniformlyOn_iff.1 hK 1 one_pos,
    (scale_atTop d).eventually_ge_atTop (max 1 (1 / δ))] with n hn hu hs x hx
  have hs1 : 1 ≤ scale d n := (le_max_left _ _).trans hs
  have hs0 : 0 < scale d n := one_pos.trans_le hs1
  have hδs : 1 ≤ scale d n * δ := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hs)
  have hbox : ∀ y : Site d, ‖toPt y‖ ≤ 2 * (δ * scale d n) → y ∈ killBox d J n := fun y hy => by
    refine mem_killBox (hy.trans_lt ?_)
    have h1 : δ * scale d n ≤ 1 * scale d n := mul_le_mul_of_nonneg_right hδ1 hs0.le
    have h2 : 4 * scale d n < J * scale d n := mul_lt_mul_of_pos_right hJ4 hs0
    linarith
  -- the Green function on the shell
  have hshell : ∀ y : Site d, δ * scale d n < ‖toPt y‖ → ‖toPt y‖ ≤ δ * scale d n + 1 →
      2 * C + 2 ≤ greenS d J n y := by
    intro y h1 h2
    have h3 : ‖toPt y‖ ≤ 2 * (δ * scale d n) := by linarith
    have hyV := hbox y h3
    have hnorm : ‖(scale d n)⁻¹ • toPt y‖ = ‖toPt y‖ / scale d n := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs0, inv_mul_eq_div]
    have hp1 : δ < ‖(scale d n)⁻¹ • toPt y‖ := by rwa [hnorm, lt_div_iff₀ hs0]
    have hp2 : ‖(scale d n)⁻¹ • toPt y‖ ≤ 2 * δ := by
      rw [hnorm, div_le_iff₀ hs0]
      linarith
    have h5 : 3 * C + 5 ≤ profile d ρ ((scale d n)⁻¹ • toPt y) := by
      refine hF (by rw [dist_zero_right]; linarith)
        (Set.mem_compl_singleton_iff.2 fun h => ?_)
      rw [h, norm_zero] at hp1
      linarith
    have h6 := hu ((scale d n)⁻¹ • toPt y) ⟨by rwa [mem_closedBall_zero_iff],
      by rw [mem_ball_zero_iff, not_lt]; exact hp1.le⟩
    have h7 : scaledJumps J n ω ((scale d n)⁻¹ • toPt y) = boxMade J n ω y / scale d n ^ 2 := by
      unfold scaledJumps
      rw [cell_point hs0]
    rw [h7, Real.dist_eq] at h6
    have h8 := (abs_le.1 (hn y hyV)).2
    linarith [(abs_lt.1 h6).2, (hpot n hs1 ω y hyV).1]
  have hxS := green_min (fun y hy => hbox y (by linarith)) hshell hx
  have hxV := hbox x (by linarith)
  have hpos : 0 < boxMade J n ω x / scale d n ^ 2 := by
    linarith [(abs_le.1 (hn x hxV)).1, (hpot n hs1 ω x hxV).2]
  have hm : boxMade J n ω x ≠ 0 := fun h => by
    rw [h, zero_div] at hpos
    exact lt_irrefl _ hpos
  have e : boxMade J n ω x = ((boxJumps J n ω x).toNat : ℝ) := rfl
  exact ⟨fun h => hm (by rw [e, h, ENat.toNat_zero, Nat.cast_zero]),
    fun h => hm (by rw [e, h, ENat.toNat_top, Nat.cast_zero])⟩

end HeightStacks.Shape
