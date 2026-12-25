import StoredChipsShape.AnnulusGrowthEvents
import StoredChipsThreshold.Claims

/-!
`AnnulusCounts` (S l.414-418). Almost surely, for all large `n`, every count in the smaller annulus
is below `⌈R^(1/8)⌉`.

The counts in the larger annulus are at most `s² R²` for every fixed `s > 0`, since the limit
vanishes there. A site of the smaller annulus with a count of at least `⌈R^(1/8)⌉` would start a
chain of sites with growing counts, whose whole length is at most a constant times `s R`; so its
last site could not leave the larger annulus. The growth is the estimate of `GrowthEstimate` with
`p = 0`; the exceptional events are summed over the value `M` and over the sites at distance at most
a constant times `M^8`, which covers all large `n` at once.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration poissonInput)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

open GrowthEvents

/-! ### The two norms of a site -/

private lemma sup_le_norm {d : ℕ} (x : Site d) : (supNorm x : ℝ) ≤ ‖toPt x‖ := by
  refine (Nat.le_floor_iff (norm_nonneg _)).1 (Finset.sup_le fun k _ => Nat.le_floor ?_)
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact PiLp.norm_apply_le (toPt x) k

private lemma norm_le_sup {d : ℕ} [NeZero d] (x : Site d) : ‖toPt x‖ ≤ d * (supNorm x : ℝ) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hs : (0 : ℝ) ≤ supNorm x := Nat.cast_nonneg _
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ k ∈ (Finset.univ : Finset (Fin d)), ‖toPt x k‖ ^ 2 ≤ (supNorm x : ℝ) ^ 2 := by
    intro k _
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 : ((x k).natAbs : ℝ) ≤ supNorm x := by exact_mod_cast natAbs_le_sup x k
    rw [Nat.cast_natAbs, Int.cast_abs] at h1
    exact h1
  calc ∑ k, ‖toPt x k‖ ^ 2 ≤ ∑ _k : Fin d, (supNorm x : ℝ) ^ 2 := Finset.sum_le_sum h
    _ = d * (supNorm x : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (d : ℝ) ^ 2 * (supNorm x : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ = (d * (supNorm x : ℝ)) ^ 2 := by ring

private lemma toPt_sub {d : ℕ} (x y : Site d) : toPt (x - y) = toPt x - toPt y := by
  ext k
  change ((x k - y k : ℤ) : ℝ) = (x k : ℝ) - (y k : ℝ)
  exact Int.cast_sub _ _

/-! ### The chain cannot leave the annulus -/

/-- The deterministic part. If the values in the larger annulus are at most `s² T²` and grow there
from every value of at least `k` on, no site of the smaller annulus has a value of at least `k`. -/
private lemma chain_stuck {d : ℕ} [NeZero d] (h : GrowthChain) {κ r ε : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hε : 0 < ε) : ∃ s : ℝ, 0 < s ∧ ∀ (u : Site d → ℕ) (T : ℝ) (k : ℕ), 0 < T → 1 ≤ k →
      (∃ n : ℕ, ∀ y, u y ≤ n) →
      (∀ x, (r + ε / 4) * T ≤ ‖toPt x‖ ∧ ‖toPt x‖ ≤ (r + 3 * ε / 4) * T →
        (u x : ℝ) ≤ s ^ 2 * T ^ 2) →
      (∀ x, (r + ε / 4) * T ≤ ‖toPt x‖ ∧ ‖toPt x‖ ≤ (r + 3 * ε / 4) * T → k ≤ u x →
        Real.sqrt (u x) ≤ supNorm x →
        ∃ y, (supNorm (y - x) : ℝ) ≤ Real.sqrt (u x) ∧ (1 + κ) * (u x : ℝ) ≤ u y) →
      ∀ x₀, (r + ε / 3) * T ≤ ‖toPt x₀‖ → ‖toPt x₀‖ ≤ (r + 2 * ε / 3) * T → u x₀ < k := by
  obtain ⟨C', hC', H⟩ := h d κ 1 hκ zero_le_one
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨min (r / d) (ε / (12 * d * C')), lt_min (by positivity) (by positivity), ?_⟩
  have hs0 : 0 < min (r / d) (ε / (12 * d * C')) := lt_min (by positivity) (by positivity)
  have hs1 : min (r / d) (ε / (12 * d * C')) * d ≤ r :=
    (le_div_iff₀ hd).1 (min_le_left _ _)
  have hs2 : min (r / d) (ε / (12 * d * C')) * (12 * d * C') ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  generalize min (r / d) (ε / (12 * d * C')) = s at hs0 hs1 hs2 ⊢
  intro u T k hT hk1 hb hsmall hstep x₀ h1 h2
  by_contra hlt
  have hk : k ≤ u x₀ := not_lt.1 hlt
  have hεT : 0 < ε * T := mul_pos hε hT
  have hsq : ∀ x, (r + ε / 4) * T ≤ ‖toPt x‖ ∧ ‖toPt x‖ ≤ (r + 3 * ε / 4) * T →
      Real.sqrt (u x) ≤ s * T := fun x hx =>
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow]; exact hsmall x hx⟩
  have hfar : ∀ x, (r + ε / 4) * T ≤ ‖toPt x‖ ∧ ‖toPt x‖ ≤ (r + 3 * ε / 4) * T →
      Real.sqrt (u x) ≤ supNorm x := fun x hx => by
    refine (hsq x hx).trans (le_of_mul_le_mul_left ?_ hd)
    have h3 : s * d * T ≤ r * T := mul_le_mul_of_nonneg_right hs1 hT.le
    have h4 := hx.1.trans (norm_le_sup x)
    linarith
  obtain ⟨y, -, hny, hcase⟩ := H u
    (fun x => (r + ε / 4) * T ≤ ‖toPt x‖ ∧ ‖toPt x‖ ≤ (r + 3 * ε / 4) * T) k hk1 hb
    (fun x hx hkx => by
      obtain ⟨y, h3, h4⟩ := hstep x hx hkx (hfar x hx)
      exact ⟨y, by rwa [one_mul], h4⟩) x₀ hk
  rcases hcase with rfl | ⟨x, hx, -, -, -, hxy⟩
  · exact hny ⟨by linarith, by linarith⟩
  · have h3 : ‖toPt y - toPt x₀‖ ≤ ε * T / 12 := by
      rw [← toPt_sub]
      calc ‖toPt (y - x₀)‖ ≤ d * (supNorm (y - x₀) : ℝ) := norm_le_sup _
        _ ≤ d * (C' * (s * T)) := mul_le_mul_of_nonneg_left
            (hxy.trans (mul_le_mul_of_nonneg_left (hsq x hx) hC'.le)) hd.le
        _ = s * (12 * d * C') * T / 12 := by ring
        _ ≤ ε * T / 12 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs2 hT.le) (by norm_num)
    obtain ⟨h4, h5⟩ := abs_le.1 ((abs_norm_sub_norm_le (toPt y) (toPt x₀)).trans h3)
    exact hny ⟨by linarith, by linarith⟩

/-! ### The scale and the level -/

private lemma scale_tendsto (d : ℕ) [NeZero d] : Tendsto (scale d) atTop atTop := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  exact (tendsto_rpow_atTop (inv_pos.2 hd)).comp tendsto_natCast_atTop_atTop

private lemma scale_nonneg (d n : ℕ) : 0 ≤ scale d n := Real.rpow_nonneg (Nat.cast_nonneg n) _

private lemma cap_tendsto (d : ℕ) [NeZero d] : Tendsto (capLevel d) atTop atTop := by
  have h : Tendsto (fun n => scale d n ^ ((1 : ℝ) / 8)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp (scale_tendsto d)
  exact (tendsto_natCast_atTop_iff (R := ℝ)).1 (tendsto_atTop_mono (fun n => Nat.le_ceil _) h)

private lemma scale_le_cap (d n : ℕ) : scale d n ≤ (capLevel d n : ℝ) ^ 8 := by
  have h0 := scale_nonneg d n
  calc scale d n = (scale d n ^ ((1 : ℝ) / 8)) ^ 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
        norm_num
    _ ≤ (capLevel d n : ℝ) ^ 8 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) (Nat.le_ceil _) 8

private lemma radius_pos {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) : 0 < radius d ρ := by
  have h : 0 < ballVol d := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Pt d) one_pos).ne' measure_ball_lt_top.ne
  exact Real.rpow_pos_of_pos (mul_pos h hρ) _

/-! ### The counts outside the ball -/

/-- Between the distances `r R` and `(r + 1) R` the counts are at most `δ R²` for large `n`. -/
private lemma counts_small {B d J : ℕ} [NeZero d] {ρ : ℝ} (hρ : 0 < ρ)
    {ω : DirSt d × (Site d → ℕ → Fin (B + 1))}
    (h : TendstoLocallyUniformlyOn (fun n => scaledJumps J n ω) (profile d ρ) atTop {0}ᶜ)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ x : Site d,
      radius d ρ * scale d n ≤ ‖toPt x‖ → ‖toPt x‖ ≤ (radius d ρ + 1) * scale d n →
        (madeJumps (killBox d J n) (source d n) ω x : ℝ) ≤ δ * scale d n ^ 2 := by
  have hr := radius_pos (d := d) hρ
  have hK : IsCompact (Metric.closedBall (0 : Pt d) (radius d ρ + 1) ∩
      {p | radius d ρ ≤ ‖p‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hK0 : Metric.closedBall (0 : Pt d) (radius d ρ + 1) ∩ {p | radius d ρ ≤ ‖p‖} ⊆ {0}ᶜ := by
    rintro p ⟨-, hp⟩ h0
    have h1 : radius d ρ ≤ ‖p‖ := hp
    rw [show p = 0 from h0, norm_zero] at h1
    linarith
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_compl_singleton).1 h _ hK0 hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδ,
    (scale_tendsto d).eventually_gt_atTop 0] with n hn hT x h1 h2
  have hnorm : ‖(scale d n)⁻¹ • toPt x‖ = (scale d n)⁻¹ * ‖toPt x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hT.le)]
  have h3 : radius d ρ ≤ ‖(scale d n)⁻¹ • toPt x‖ := by
    rw [hnorm, le_inv_mul_iff₀ hT]
    linarith
  have h4 : ‖(scale d n)⁻¹ • toPt x‖ ≤ radius d ρ + 1 := by
    rw [hnorm, inv_mul_le_iff₀ hT]
    linarith
  have hcell : cellOf (scale d n) ((scale d n)⁻¹ • toPt x) = x := by
    funext k
    change ⌊scale d n * ((scale d n)⁻¹ * (x k : ℝ))⌋ = x k
    rw [mul_inv_cancel_left₀ hT.ne', Int.floor_intCast]
  have h5 := hn _ ⟨mem_closedBall_zero_iff.2 h4, h3⟩
  have h6 : profile d ρ ((scale d n)⁻¹ • toPt x) = 0 := ite_eq_right (not_lt.2 h3)
  have h7 : scaledJumps J n ω ((scale d n)⁻¹ • toPt x) =
      (madeJumps (killBox d J n) (source d n) ω x : ℝ) / scale d n ^ 2 := by
    unfold scaledJumps boxMade
    rw [hcell]
  rw [h6, h7, Real.dist_eq, zero_sub, abs_neg] at h5
  exact ((div_lt_iff₀ (by positivity)).1 ((le_abs_self _).trans_lt h5)).le

/-! ### The proof -/

/-- Proof of `AnnulusCounts`. -/
theorem annulusCounts_holds : JumpCountEquation → GrowthEstimate → GrowthChain → KilledPileLimit →
    AnnulusCounts := by
  intro h1a h10a h10b hb10 R d _ ρ J hS ε hε hεr
  have hr : 0 < radius d ρ := radius_pos hS.1
  have hε1 : ε < 1 := hεr.trans_le (min_le_left _ _)
  obtain ⟨κ, hκ, hgrow⟩ := h10a R d ρ hS.2.1 0 (by simpa using hS.1)
  obtain ⟨s, hs, hstuck⟩ := chain_stuck (d := d) h10b hκ hr hε
  have hrare := rare (R := R) (d := d) κ (fun N => by
    obtain ⟨C, hC⟩ := hgrow N
    refine ⟨C, fun M hM x => (stack_le ?_).trans (hC M hM x)⟩
    rintro ω ⟨W, t, h1, h2, h3⟩
    exact ⟨W, t, fun y hy => (h1 y hy).le, h2, h3⟩) ⌈radius d ρ + 1⌉₊
  have hfin : ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ (n : ℕ) (x : Site d),
      jumps (killBox d J n) (source d n) ω.1 ω.2 x ≠ ⊤ :=
    ae_all_iff.2 fun n => ((h1a R d).2.2.2.1 (killBox d J n) (source d n) fun _ => 0).2.1
  filter_upwards [hfin, hrare, hb10 R d ρ J hS] with ω ha hb hc
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hb
  filter_upwards [(cap_tendsto d).eventually_ge_atTop (max M₀ 1),
    (scale_tendsto d).eventually_gt_atTop 0,
    counts_small hS.1 hc.1.2.1 (pow_pos hs 2)] with n hk hT hsmall x hx
  have hoff : ∀ y ∉ killBox d J n, madeJumps (killBox d J n) (source d n) ω y = 0 := by
    intro y hy
    change (jumps (killBox d J n) (source d n) ω.1 ω.2 y).toNat = 0
    rw [((h1a R d).1 (killBox d J n) (source d n) ω.1 ω.2).2 y hy]
    rfl
  have hlow : ∀ y : Site d, (radius d ρ + ε / 4) * scale d n ≤ ‖toPt y‖ ∧
      ‖toPt y‖ ≤ (radius d ρ + 3 * ε / 4) * scale d n →
      radius d ρ * scale d n ≤ ‖toPt y‖ ∧ ‖toPt y‖ ≤ (radius d ρ + 1) * scale d n := fun y hy =>
    ⟨(mul_le_mul_of_nonneg_right (by linarith) hT.le).trans hy.1,
      hy.2.trans (mul_le_mul_of_nonneg_right (by linarith) hT.le)⟩
  have hlt : madeJumps (killBox d J n) (source d n) ω x < capLevel d n := by
    refine hstuck (madeJumps (killBox d J n) (source d n) ω) (scale d n) (capLevel d n) hT
      ((le_max_right _ _).trans hk)
      ⟨∑ y ∈ killBox d J n, madeJumps (killBox d J n) (source d n) ω y, fun y => ?_⟩
      (fun y hy => hsmall y (hlow y hy).1 (hlow y hy).2) (fun y hy hky hfar => ?_) x hx.1 hx.2
    · by_cases hy : y ∈ killBox d J n
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy
      · rw [hoff y hy]
        exact Nat.zero_le _
    · by_contra hno
      have hdist : supNorm y ≤ ⌈radius d ρ + 1⌉₊ *
          madeJumps (killBox d J n) (source d n) ω y ^ 8 := by
        have h1 : (capLevel d n : ℝ) ≤ madeJumps (killBox d J n) (source d n) ω y := by
          exact_mod_cast hky
        have h2 : (supNorm y : ℝ) ≤ (⌈radius d ρ + 1⌉₊ : ℝ) *
            (madeJumps (killBox d J n) (source d n) ω y : ℝ) ^ 8 :=
          calc (supNorm y : ℝ) ≤ (radius d ρ + 1) * scale d n :=
                (sup_le_norm y).trans (hlow y hy).2
            _ ≤ (⌈radius d ρ + 1⌉₊ : ℝ) *
                (madeJumps (killBox d J n) (source d n) ω y : ℝ) ^ 8 :=
              mul_le_mul (Nat.le_ceil _) ((scale_le_cap d n).trans
                (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 8)) hT.le (Nat.cast_nonneg _)
        exact_mod_cast h2
      refine hM₀ _ (((le_max_left _ _).trans hk).trans hky) y hdist
        ⟨killBox d J n, source d n, fun z hz => ?_, rfl,
          fun z hz => not_le.1 fun h => hno ⟨z, hz, h⟩⟩
      refine Pi.single_eq_of_ne (fun h0 => ?_) _
      rw [h0, supNorm_neg'] at hz
      exact absurd hz (not_lt.2 hfar)
  have he : boxJumps J n ω x = (madeJumps (killBox d J n) (source d n) ω x : ℕ∞) :=
    (ENat.natCast_toNat (ha n x)).symm
  rw [he]
  exact_mod_cast hlt

end HeightStacks.Shape
