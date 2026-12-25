import StoredChipsShape.FrozenCubeTest

/-!
`AnnulusSilent` (S l.420). Almost surely, for all large `n`, no site of the middle annulus emits.

Around a site `x` of the middle annulus take the cube of size `L`, a small multiple of `R`. By
`AnnulusCounts` all counts in it are below `k = ⌈R^(1/8)⌉`, so a jump at `x` gives a jump in the
frozen test in the cube. By `FrozenDecay` this has probability at most `C k exp (-c L / √k)`, and
the sum over the sites `x` and over `n` is finite.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

namespace CubeTest

/-! ### Norms, the scale and the size of a cube -/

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

private lemma scale_tendsto (d : ℕ) [NeZero d] : Tendsto (scale d) atTop atTop := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  exact (tendsto_rpow_atTop (inv_pos.2 hd)).comp tendsto_natCast_atTop_atTop

private lemma scale_pow (d n : ℕ) [NeZero d] : scale d n ^ d = n :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (NeZero.ne d)

private lemma scale_le (d : ℕ) [NeZero d] {n : ℕ} (h : 1 ≤ scale d n) : scale d n ≤ n :=
  (le_self_pow₀ h (NeZero.ne d)).trans_eq (scale_pow d n)

private lemma radius_pos {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) : 0 < radius d ρ := by
  have h : 0 < ballVol d := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Pt d) one_pos).ne' measure_ball_lt_top.ne
  exact Real.rpow_pos_of_pos (mul_pos h hρ) _

private lemma card_centred (d L : ℕ) : (centred (0 : Site d) L).card ≤ (2 * L) ^ d := by
  unfold centred
  rw [Fintype.card_piFinset]
  calc ∏ i : Fin d, (Finset.Ioo ((0 : Site d) i - L) ((0 : Site d) i + L)).card
      ≤ ∏ _i : Fin d, 2 * L := Finset.prod_le_prod fun i _ => by
        rw [Int.card_Ioo]
        omega
    _ = (2 * L) ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### The probability of the test -/

private lemma exp_small (d : ℕ) [NeZero d] {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(a * Real.sqrt (scale d n))) ≤ 1 / (n : ℝ) ^ m := by
  have hT : Tendsto (fun n => Real.sqrt (scale d n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (scale_tendsto d)
  have h := (isLittleO_exp_neg_mul_rpow_atTop ha (-((2 * d * m : ℕ) : ℝ))).comp_tendsto hT
  filter_upwards [h.bound one_pos, (scale_tendsto d).eventually_gt_atTop 0] with n hn h0
  have h1 : Real.sqrt (scale d n) ^ (-((2 * d * m : ℕ) : ℝ)) = 1 / (n : ℝ) ^ m := by
    rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_natCast, pow_mul, pow_mul,
      Real.sq_sqrt h0.le, scale_pow, one_div]
  simp only [Function.comp_apply, one_mul] at hn
  rw [h1, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity),
    neg_mul] at hn
  exact hn

private lemma rate (d : ℕ) [NeZero d] {C c δ : ℝ} (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊δ * scale d n⌋₊ ∧ 1 ≤ capLevel d n ∧
      C * capLevel d n * Real.exp (-(c * ⌊δ * scale d n⌋₊ / Real.sqrt (capLevel d n))) ≤
        C * (1 / (n : ℝ) ^ (d + 2)) := by
  filter_upwards [exp_small d (a := c * δ / 2) (by positivity) (d + 3),
    (scale_tendsto d).eventually_ge_atTop (2 ^ 8),
    (scale_tendsto d).eventually_ge_atTop (2 / δ), eventually_ge_atTop 1] with n h1 h2 h3 h4
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h4
  have hT : 1 ≤ scale d n := le_trans (by norm_num) h2
  have h0 : 0 ≤ scale d n := zero_le_one.trans hT
  have hδR : 2 ≤ δ * scale d n := by
    have := (div_le_iff₀ hδ).1 h3
    linarith
  have hy : (2 : ℝ) ≤ scale d n ^ ((1 : ℝ) / 8) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ 8) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ scale d n ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by norm_num) h2 (by norm_num)
  have hy8 : (scale d n ^ ((1 : ℝ) / 8)) ^ 8 = scale d n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have hk : (capLevel d n : ℝ) ≤ scale d n := by
    have h5 : (capLevel d n : ℝ) < scale d n ^ ((1 : ℝ) / 8) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg h0 _)
    have h6 : (scale d n ^ ((1 : ℝ) / 8)) ^ 2 ≤ (scale d n ^ ((1 : ℝ) / 8)) ^ 8 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [hy8] at h6
    nlinarith
  have hk1 : 1 ≤ capLevel d n :=
    Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos (zero_lt_one.trans_le hT) _)
  have hk0 : (0 : ℝ) < capLevel d n := by exact_mod_cast hk1
  have hL : δ * scale d n / 2 ≤ ⌊δ * scale d n⌋₊ := by
    have := Nat.lt_floor_add_one (δ * scale d n)
    linarith
  have hexp : c * δ / 2 * Real.sqrt (scale d n) ≤
      c * ⌊δ * scale d n⌋₊ / Real.sqrt (capLevel d n) := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hk0)]
    calc c * δ / 2 * Real.sqrt (scale d n) * Real.sqrt (capLevel d n)
        ≤ c * δ / 2 * Real.sqrt (scale d n) * Real.sqrt (scale d n) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk) (by positivity)
      _ = c * (δ * scale d n / 2) := by
          rw [mul_assoc, Real.mul_self_sqrt h0]
          ring
      _ ≤ c * ⌊δ * scale d n⌋₊ := mul_le_mul_of_nonneg_left hL hc.le
  refine ⟨Nat.le_floor (by rw [Nat.cast_one]; linarith), hk1, ?_⟩
  calc C * capLevel d n * Real.exp (-(c * ⌊δ * scale d n⌋₊ / Real.sqrt (capLevel d n)))
      ≤ C * n * (1 / (n : ℝ) ^ (d + 3)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hk.trans (scale_le d hT)) hC.le)
          ((Real.exp_le_exp.2 (neg_le_neg hexp)).trans h1) (Real.exp_pos _).le (by positivity)
    _ = C * (1 / (n : ℝ) ^ (d + 2)) := by
        rw [show (n : ℝ) ^ (d + 3) = (n : ℝ) ^ (d + 2) * n from pow_succ _ _]
        field_simp

/-- Almost surely, for all large `n`, the test succeeds at no site within `K n`. -/
private lemma never (h14 : FrozenDecay) (R : Rule) (d : ℕ) [NeZero d] {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊δ * scale d n⌋₊ ∧
      ∀ x : Site d, supNorm x ≤ K * n → ¬ 0 < frozenMade (capLevel d n)
        (centred x ⌊δ * scale d n⌋₊) (edge (capLevel d n) x ⌊δ * scale d n⌋₊) ω x := by
  have i2 : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have i3 : ∀ h, IsProbabilityMeasure (chainLaw R h) := fun h => by unfold chainLaw; infer_instance
  have i4 : IsProbabilityMeasure (heightLaw R d fun _ => 0) := by unfold heightLaw; infer_instance
  have i5 : IsProbabilityMeasure (stackLaw R d fun _ => 0) := by unfold stackLaw; infer_instance
  obtain ⟨C, c, hC, hc, H⟩ := h14 R d
  obtain ⟨N, hN⟩ := eventually_atTop.1 (rate d hC hc hδ)
  let A : ℕ → Site d → Set (DirSt d × HtSt R d) := fun n x =>
    {ω | 0 < frozenMade (capLevel d n) (centred x ⌊δ * scale d n⌋₊)
      (edge (capLevel d n) x ⌊δ * scale d n⌋₊) ω x}
  let s : ℕ → Set (DirSt d × HtSt R d) := fun n =>
    {ω | max N 1 ≤ n ∧ ∃ x : Site d, supNorm x ≤ K * n ∧ ω ∈ A n x}
  have hA : ∀ n, N ≤ n → ∀ x, (stackLaw R d fun _ => 0) (A n x) ≤
      ENNReal.ofReal (C * (1 / (n : ℝ) ^ (d + 2))) := by
    intro n hn x
    obtain ⟨h1, h2, h3⟩ := hN n hn
    have h4 := (H (capLevel d n) h2 x ⌊δ * scale d n⌋₊ h1
      (edge (capLevel d n) x ⌊δ * scale d n⌋₊) fun y _ hy => by
        by_contra hno
        exact hy (ite_eq_right hno)).2
    rw [← ofReal_measureReal (measure_ne_top _ (A n x))]
    exact ENNReal.ofReal_le_ofReal (h4.trans h3)
  have hs : ∀ n : ℕ, (stackLaw R d fun _ => 0) (s n) ≤
      ENNReal.ofReal ((2 * K + 2 : ℝ) ^ d * C * (1 / (n : ℝ) ^ 2)) := by
    intro n
    by_cases hn : max N 1 ≤ n
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hsub : s n ⊆ ⋃ x ∈ centred (0 : Site d) (K * n + 1), A n x := by
        rintro ω ⟨-, x, hx, hω⟩
        refine Set.mem_iUnion₂.2 ⟨x, mem_centred_of ?_, hω⟩
        rw [sub_zero]
        exact Nat.lt_succ_of_le hx
      have hcard : ((centred (0 : Site d) (K * n + 1)).card : ℝ) ≤
          ((2 * K + 2) * (n : ℝ)) ^ d := by
        have h1 : ((centred (0 : Site d) (K * n + 1)).card : ℝ) ≤
            (2 * ((K : ℝ) * (n : ℝ) + 1)) ^ d := by
          exact_mod_cast card_centred d (K * n + 1)
        exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) d)
      calc (stackLaw R d fun _ => 0) (s n)
          ≤ ∑ x ∈ centred (0 : Site d) (K * n + 1), (stackLaw R d fun _ => 0) (A n x) :=
            (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ _x ∈ centred (0 : Site d) (K * n + 1),
              ENNReal.ofReal (C * (1 / (n : ℝ) ^ (d + 2))) :=
            Finset.sum_le_sum fun x _ => hA n ((le_max_left N 1).trans hn) x
        _ = ENNReal.ofReal ((centred (0 : Site d) (K * n + 1)).card *
              (C * (1 / (n : ℝ) ^ (d + 2)))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal ((2 * K + 2 : ℝ) ^ d * C * (1 / (n : ℝ) ^ 2)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc ((centred (0 : Site d) (K * n + 1)).card : ℝ) * (C * (1 / (n : ℝ) ^ (d + 2)))
                ≤ ((2 * K + 2) * (n : ℝ)) ^ d * (C * (1 / (n : ℝ) ^ (d + 2))) :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = (2 * K + 2 : ℝ) ^ d * C * (1 / (n : ℝ) ^ 2) := by
                  rw [mul_pow, pow_add]
                  field_simp
    · have e : s n = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hn hω.1
      rw [e, measure_empty]
      exact zero_le
  have hsum : Summable fun n : ℕ => (2 * K + 2 : ℝ) ^ d * C * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  have hae := ae_eventually_notMem (μ := stackLaw R d fun _ => 0) (s := s)
    (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hs))
  filter_upwards [hae] with ω hω
  filter_upwards [hω, eventually_ge_atTop (max N 1)] with n h1 h2
  exact ⟨(hN n ((le_max_left N 1).trans h2)).1, fun x hx hpos => h1 ⟨h2, x, hx, hpos⟩⟩

end CubeTest

open CubeTest

/-! ### The proof -/

/-- Proof of `AnnulusSilent`. -/
theorem annulusSilent_holds : JumpCountEquation → RestrictionAndTranslation → FrozenProcessFacts →
    FrozenDecay → AnnulusCounts → AnnulusSilent := by
  intro h1a h1d h11 h14 h15 R d _ ρ J hS ε hε hεr
  have hr : 0 < radius d ρ := radius_pos hS.1
  have hJ := hS.2.2
  have hε1 : ε < 1 := hεr.trans_le (min_le_left _ _)
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hfin : ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ (n : ℕ) (x : Site d),
      jumps (killBox d J n) (source d n) ω.1 ω.2 x ≠ ⊤ :=
    ae_all_iff.2 fun n => ((h1a R d).2.2.2.1 (killBox d J n) (source d n) fun _ => 0).2.1
  filter_upwards [hfin, h15 R d ρ J hS ε hε hεr,
    never h14 R d (δ := ε / (12 * d)) (by positivity) ⌈radius d ρ + 1⌉₊] with ω ha hb hc
  filter_upwards [hb, hc, (scale_tendsto d).eventually_ge_atTop 1] with n hbn hcn hT x hx
  have hT0 : 0 < scale d n := zero_lt_one.trans_le hT
  have hεT : 0 < ε * scale d n := mul_pos hε hT0
  have hrT : 0 < radius d ρ * scale d n := mul_pos hr hT0
  have hεT1 : ε * scale d n ≤ scale d n := by nlinarith
  obtain ⟨hx1, hx2⟩ := hx
  by_contra hne
  have hxK : supNorm x ≤ ⌈radius d ρ + 1⌉₊ * n := by
    have h1 : (supNorm x : ℝ) ≤ (⌈radius d ρ + 1⌉₊ : ℝ) * (n : ℝ) :=
      calc (supNorm x : ℝ) ≤ (radius d ρ + 1) * scale d n := (sup_le_norm x).trans (by linarith)
        _ ≤ (⌈radius d ρ + 1⌉₊ : ℝ) * (n : ℝ) :=
          mul_le_mul (Nat.le_ceil _) (scale_le d hT) hT0.le (Nat.cast_nonneg _)
    exact_mod_cast h1
  refine hcn.2 x hxK (test_pos h1d h11 hcn.1 (ha n) (fun y hy => ?_) hne)
  have hdist : ‖toPt y - toPt x‖ ≤ ε * scale d n / 12 := by
    rw [← toPt_sub]
    calc ‖toPt (y - x)‖ ≤ d * (supNorm (y - x) : ℝ) := norm_le_sup _
      _ ≤ d * (ε / (12 * d) * scale d n) := by
          refine mul_le_mul_of_nonneg_left ?_ hd.le
          have h1 : (supNorm (y - x) : ℝ) ≤ ⌊ε / (12 * d) * scale d n⌋₊ := by exact_mod_cast hy
          exact h1.trans (Nat.floor_le (by positivity))
      _ = ε * scale d n / 12 := by field_simp
  obtain ⟨h3, h4⟩ := abs_le.1 ((abs_norm_sub_norm_le (toPt y) (toPt x)).trans hdist)
  have hy1 : (radius d ρ + ε / 3) * scale d n ≤ ‖toPt y‖ := by linarith
  have hy2 : ‖toPt y‖ ≤ (radius d ρ + 2 * ε / 3) * scale d n := by linarith
  refine ⟨?_, ?_, hbn y ⟨hy1, hy2⟩⟩
  · refine mem_centred_of (Nat.lt_ceil.2 ?_)
    rw [sub_zero]
    have h5 : (2 * radius d ρ + 4) * scale d n < J * scale d n := mul_lt_mul_of_pos_right hJ hT0
    refine (sup_le_norm y).trans_lt (lt_of_le_of_lt hy2 (lt_of_le_of_lt ?_ h5))
    linarith
  · refine Pi.single_eq_of_ne (fun h0 => ?_) _
    have h6 : ‖toPt y‖ = 0 := by
      rw [h0, show toPt (0 : Site d) = 0 by ext k; exact Int.cast_zero, norm_zero]
    linarith

end HeightStacks.Shape
