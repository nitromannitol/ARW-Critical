/-
Lower half of the seeded theorem, every order: `ord:prop:lower` on a large torus with `p` close
to `1` (o.497-501), from the two-sided bound, the calibration, the conservation of mass, the
bound on `w` and the expansion of `r_h`.
-/
import HighDimSeeded.Lower.Proofs.Shared.EvBound

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower

open EvBound

/-- `1 / T_h` is at least `(1 - C τ) (r_h - r)` below its root. -/
private lemma root_lower {ΔT NT Q Q' : MvPolynomial (Fin 3) ℝ} {lam r R τ LQ BN : ℝ}
    (hu : uOf lam = 1 - sOf lam)
    (hQ : ∀ r p τ : ℝ, ev ΔT r p τ = ev ΔT r p 0 + τ * ev Q r p τ)
    (hQ' : ∀ r p τ : ℝ, ev NT r p τ = ev NT r p 0 + τ * ev Q' r p τ)
    (hΔ0 : ∀ r p : ℝ, ev ΔT r p 0 = 1 - p * (uOf lam + r)) (hNT0 : ∀ r p : ℝ, ev NT r p 0 = 1)
    (hlip : |ev Q r 1 τ - ev Q R 1 τ| ≤ LQ * (R - r)) (hNbd : |ev Q' r 1 τ| ≤ BN)
    (hroot0 : ev ΔT R 1 τ = 0) (hτ0 : 0 < τ) (hrr : r < R) (hLQ : 0 ≤ LQ) (hBN : 0 ≤ BN)
    (hBNτ : BN * τ ≤ 1 / 2) (hLBτ : (LQ + BN) * τ ≤ 1) :
    (1 - (LQ + BN) * τ) * (R - r) ≤ ev ΔT r 1 τ / ev NT r 1 τ := by
  have hN := abs_le.1 hNbd
  have hNT : ev NT r 1 τ = 1 + τ * ev Q' r 1 τ := by rw [hQ' r 1 τ, hNT0]
  have hNhi : ev NT r 1 τ ≤ 1 + BN * τ := by
    rw [hNT, mul_comm BN]
    linarith [mul_le_mul_of_nonneg_left hN.2 hτ0.le]
  have hNpos : 0 < ev NT r 1 τ := by
    rw [hNT]
    linarith [mul_le_mul_of_nonneg_left hN.1 hτ0.le, mul_comm BN τ]
  have hΔr : ∀ x, ev ΔT x 1 τ = sOf lam - x + τ * ev Q x 1 τ := by
    intro x
    rw [hQ x 1 τ, hΔ0, hu]; ring
  have hlow : (1 - LQ * τ) * (R - r) ≤ ev ΔT r 1 τ := by
    have h1 : ev ΔT r 1 τ = R - r + τ * (ev Q r 1 τ - ev Q R 1 τ) := by
      linear_combination hΔr r - hΔr R + hroot0
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hlip).1 hτ0.le
    rw [h1]; linarith
  have hX : 0 ≤ R - r := (sub_pos.2 hrr).le
  rw [le_div_iff₀ hNpos]
  calc (1 - (LQ + BN) * τ) * (R - r) * ev NT r 1 τ
      ≤ (1 - (LQ + BN) * τ) * (R - r) * (1 + BN * τ) :=
        mul_le_mul_of_nonneg_left hNhi (mul_nonneg (by linarith) hX)
    _ = (1 - LQ * τ) * (R - r) - (LQ + BN) * BN * τ ^ 2 * (R - r) := by ring
    _ ≤ (1 - LQ * τ) * (R - r) := sub_le_self _ (mul_nonneg (by positivity) hX)
    _ ≤ ev ΔT r 1 τ := hlow

/-- The term with `w`: here `a = s u` and the left side is at most `(b - C τ) τ³ w`. -/
private lemma far_term {a τ z p Cs X T W : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hτ0 : 0 < τ)
    (hz2 : |z| ≤ 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hCsτ : Cs * τ ≤ a ^ 2 / 4) (hX : 0 ≤ X)
    (hT0 : 0 ≤ T) (hw0 : 0 ≤ W) (hwT : τ * W ≤ T)
    (hbp : a * 1 ^ 2 * (-z + a * 1 + a * 1 ^ 2) - a ^ 2 / 4
      < a * p ^ 2 * (-z + a * p + a * p ^ 2))
    (hgap : z < a / 2 → a / 4 * τ ≤ X) (hz3 : z ≤ 3 * a / 2) :
    -(20 / a) * τ * X * T ≤ (a * p ^ 2 * (-z + a * p + a * p ^ 2) - Cs * τ) * τ ^ 3 * W := by
  have h20 : 0 ≤ 20 / a := by positivity
  have hCsτ1 : Cs * τ ≤ 1 := by
    have : a ^ 2 ≤ 1 := pow_le_one₀ ha.le ha1
    linarith
  rcases lt_or_ge z (a / 2) with hz1 | hz1
  · have hb : -4 ≤ a * p ^ 2 * (-z + a * p + a * p ^ 2) := by
      have hz' := abs_le.1 hz2
      have ha0 : 0 ≤ a * p ^ 2 := by positivity
      have hap : a * p ^ 2 ≤ 1 := by
        have := mul_le_mul ha1 (pow_le_one₀ (n := 2) hp0 hp1) (by positivity) zero_le_one
        linarith
      have hb0 : -2 ≤ -z + a * p + a * p ^ 2 := by
        have : 0 ≤ a * p := mul_nonneg ha.le hp0
        linarith [hz'.2]
      have := mul_le_mul_of_nonneg_left hb0 ha0
      linarith
    have h1 : -5 * τ ^ 3 * W ≤ (a * p ^ 2 * (-z + a * p + a * p ^ 2) - Cs * τ) * τ ^ 3 * W :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hw0
    have h2 : 5 * τ ^ 2 * (τ * W) ≤ 5 * τ ^ 2 * T := mul_le_mul_of_nonneg_left hwT (by positivity)
    have h3 : 5 * τ ^ 2 ≤ 20 / a * τ * X := by
      have h4 := mul_le_mul_of_nonneg_left (hgap hz1) (mul_nonneg h20 hτ0.le)
      have h5 : 20 / a * τ * (a / 4 * τ) = 5 * τ ^ 2 := by
        have h6 := ha.ne'
        field_simp
        ring
      linarith
    have h8 := mul_le_mul_of_nonneg_right h3 hT0
    linarith
  · have hb1 : a ^ 2 / 2 ≤ a * 1 ^ 2 * (-z + a * 1 + a * 1 ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left (show a / 2 ≤ -z + 2 * a by linarith) ha.le
      linarith
    have h1 : 0 ≤ a * p ^ 2 * (-z + a * p + a * p ^ 2) - Cs * τ := by
      have : 0 ≤ a ^ 2 := by positivity
      linarith
    have h2 : 0 ≤ (a * p ^ 2 * (-z + a * p + a * p ^ 2) - Cs * τ) * τ ^ 3 * W :=
      mul_nonneg (mul_nonneg h1 (by positivity)) hw0
    have h3 : 0 ≤ 20 / a * τ * X * T := mul_nonneg (mul_nonneg (mul_nonneg h20 hτ0.le) hX) hT0
    linarith

/-- The division by `1 - K τ` at the end. -/
private lemma final_alg {K τ C3 ε P R r T S : ℝ} (hK0 : 0 ≤ K) (hτ0 : 0 < τ) (hC30 : 0 ≤ C3)
    (hP : 0 ≤ P) (hε : 0 < ε) (hKτ : K * τ ≤ 1 / 2) (hT0 : 0 ≤ T) (hS0 : 0 ≤ S)
    (hmain : ((1 - K * τ) * (R - r) - C3 * P - ε / 2) * T ≤ S) :
    (R - (1 + 2 * C3 + 2 * K) * P - r - ε) * T ≤ (1 + (1 + 2 * C3 + 2 * K) * τ) * S := by
  have hfin : (1 - K * τ) * (R - (1 + 2 * C3 + 2 * K) * P - r - ε) * T ≤ S := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hT0) hmain
    have h1 : C3 * P ≤ (1 - K * τ) * (1 + 2 * C3 + 2 * K) * P := by
      refine mul_le_mul_of_nonneg_right ?_ hP
      have h2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - K * τ by linarith)
        (show 0 ≤ 1 + 2 * C3 + 2 * K by positivity)
      linarith
    have h3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - K * τ by linarith) hε.le
    linarith
  have hinv : 1 ≤ (1 + 2 * K * τ) * (1 - K * τ) := by
    have := mul_nonneg (mul_nonneg hK0 hτ0.le) (show 0 ≤ 1 - 2 * (K * τ) by linarith)
    linarith
  have hKτ0 : 0 ≤ K * τ := mul_nonneg hK0 hτ0.le
  have hcoef : (1 + 2 * K * τ) * S ≤ (1 + (1 + 2 * C3 + 2 * K) * τ) * S := by
    refine mul_le_mul_of_nonneg_right ?_ hS0
    have := mul_nonneg (show 0 ≤ 1 + 2 * C3 by positivity) hτ0.le
    linarith
  refine le_trans ?_ hcoef
  obtain ⟨X, hX⟩ : ∃ X, X = (R - (1 + 2 * C3 + 2 * K) * P - r - ε) * T := ⟨_, rfl⟩
  rw [← hX]
  rw [mul_assoc, ← hX] at hfin
  have h2 := mul_le_mul_of_nonneg_left hfin (show 0 ≤ 1 + 2 * K * τ by linarith)
  rcases le_or_gt 0 X with h0 | h0
  · have h3 := mul_le_mul_of_nonneg_right hinv h0
    linarith
  · have h4 : 0 ≤ (1 + 2 * K * τ) * S := mul_nonneg (by linarith) hS0
    linarith

theorem TorusSusPiece_holds : TorusSusPiece := by
  intro hsand hcal hcons hw hmod hrh lam hlam q h hq hqh
  obtain ⟨L₀, A₀, N, Δ, hL, hS⟩ := hsand lam hlam q hq
  obtain ⟨ΔT, NT, NJ, hΔ0, hNT0, _, δ, hδ, d₁, hroot⟩ := hmod lam hlam h (by omega)
  obtain ⟨Cc, dc, hc⟩ := hcal lam hlam q h L₀ hq hqh hL A₀ N Δ hS ΔT NT hΔ0 hNT0
    ⟨δ, hδ, d₁, fun d hd r hr p hp h0 => (((hroot d hd).2 r hr p hp).2 h0).1⟩
  obtain ⟨cf, hc0, hc1, _, hexp⟩ := hrh lam hlam
  obtain ⟨Ce, de, he⟩ := hexp 1 h le_rfl (by omega) (by omega)
  obtain ⟨Cs, c, hCs, hcpos, ds, hsd⟩ := hS.2 (1 / 2) (by norm_num)
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  have hu : uOf lam = 1 - sOf lam := rfl
  have hu0 : 0 < uOf lam := by rw [hu]; linarith
  have hsu : 0 < sOf lam * uOf lam := mul_pos hs0 hu0
  have hsu1 : sOf lam * uOf lam ≤ 1 := by
    rw [hu]; nlinarith
  obtain ⟨Q, hQ⟩ := ev_split ΔT
  obtain ⟨Q', hQ'⟩ := ev_split NT
  obtain ⟨_, LQ, _, hLQ, hQlip⟩ := ev_lip Q
  obtain ⟨BN, _, hBN, _, hNbd⟩ := ev_lip Q'
  obtain ⟨K, hK⟩ : ∃ K, K = LQ + BN + 20 / (sOf lam * uOf lam) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = |Cc| + Cs := ⟨_, rfl⟩
  have hC30 : 0 ≤ C3 := by rw [hC3]; positivity
  refine ⟨1 + 2 * C3 + 2 * K, by positivity, eventually_atTop.1 ?_⟩
  filter_upwards [eventually_ge_atTop d₁, eventually_ge_atTop dc, eventually_ge_atTop de,
    eventually_ge_atTop ds, eventually_ge_atTop 1, tau_small 2 (lt_min hs0 hu0), tau_small 2 hδ,
    tau_small 1 one_pos, tau_small BN (show (0 : ℝ) < 1 / 2 by norm_num),
    tau_small K (show (0 : ℝ) < 1 / 2 by norm_num),
    tau_small Ce (show 0 < sOf lam * uOf lam / 4 by positivity),
    tau_small Cs (show 0 < (sOf lam * uOf lam) ^ 2 / 4 by positivity), ev_ne Δ hS.1]
    with d hd1 hdc hde hds hd0 hmin hdel hτ1 hBNτ hKτ hCeτ hCsτ hΔne r hr hlt ε hε
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = tauOf d := ⟨_, rfl⟩
  rw [← hτ] at hmin hdel hτ1 hBNτ hKτ hCeτ hCsτ hr hlt ⊢
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hτ0 : 0 < τ := by rw [hτ]; unfold tauOf; positivity
  have hdτ : 2 * (d : ℝ) * τ = 1 := by
    rw [hτ]; unfold tauOf; field_simp
  -- the variable `z`
  obtain ⟨z, hz⟩ : ∃ z, z = (r - sOf lam) / τ := ⟨_, rfl⟩
  have hrz : sOf lam + z * τ = r := by
    rw [hz, div_mul_cancel₀ _ hτ0.ne']; ring
  have hz2 : |z| ≤ 2 := by
    rw [hz, abs_div, abs_of_pos hτ0, div_le_iff₀ hτ0]
    exact hr
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 hr
    have h2 : 2 * τ ≤ sOf lam := hmin.trans (min_le_left _ _)
    have h3 : 2 * τ ≤ 1 - sOf lam := hu ▸ hmin.trans (min_le_right _ _)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  -- the root `r_h`
  obtain ⟨⟨hrhI, hroot0⟩, _⟩ := hroot d hd1
  rw [← hτ] at hroot0
  have hrh2 : |rh d lam h - (sOf lam + sOf lam * uOf lam * τ)| ≤ Ce * τ ^ 2 := by
    have h1 := he d hde
    rw [← hτ] at h1
    simpa [Finset.sum_range_succ, hc0, hc1] using h1
  have hrh3 : Ce * τ ^ 2 ≤ sOf lam * uOf lam / 4 * τ := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCeτ hτ0.le
  have hrhlo := (abs_le.1 (hrh2.trans hrh3)).1
  have hrhhi := (abs_le.1 (hrh2.trans hrh3)).2
  have hC0 : 0 ≤ (1 + 2 * C3 + 2 * K) * τ ^ q := by positivity
  have hrrh : r < rh d lam h := by linarith
  -- the rational function `1 / T_h` near its root
  have hrh1 : |rh d lam h| ≤ 3 := by
    have h1 : δ ≥ 0 := hδ.le
    have h2 : sOf lam * uOf lam * τ ≤ 1 := by
      have := mul_le_mul hsu1 hτ1 (by positivity) zero_le_one
      linarith
    have h3 : sOf lam * uOf lam / 4 * τ ≤ 1 := by
      have := mul_le_mul (show sOf lam * uOf lam / 4 ≤ 1 by linarith) hτ1 (by positivity)
        zero_le_one
      linarith
    have h4 : 0 ≤ sOf lam * uOf lam * τ := by positivity
    have h5 : 0 ≤ sOf lam * uOf lam / 4 * τ := by positivity
    have h6 : sOf lam * uOf lam / 4 * τ ≤ sOf lam * uOf lam * τ :=
      mul_le_mul_of_nonneg_right (by linarith) hτ0.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hr3 : |r| ≤ 3 := abs_le.2 ⟨by linarith [hr01.1], by linarith [hr01.2]⟩
  have hτ3 : |τ| ≤ 3 := by rw [abs_of_pos hτ0]; linarith
  have h13 : |(1 : ℝ)| ≤ 3 := by norm_num
  have hLBτ : (LQ + BN) * τ ≤ 1 := by
    have h1 : (LQ + BN) * τ ≤ K * τ := by
      refine mul_le_mul_of_nonneg_right ?_ hτ0.le
      rw [hK]; linarith [show 0 ≤ 20 / (sOf lam * uOf lam) by positivity]
    linarith
  have hlip := (hQlip r 1 τ (rh d lam h) 1 τ hr3 h13 hτ3 hrh1 h13 hτ3).2
  rw [sub_self, sub_self, abs_zero, add_zero, add_zero, abs_sub_comm r,
    abs_of_pos (sub_pos.2 hrrh)] at hlip
  have hF : (1 - (LQ + BN) * τ) * (rh d lam h - r) ≤ ev ΔT r 1 τ / ev NT r 1 τ :=
    root_lower hu hQ hQ' hΔ0 hNT0 hlip (hNbd r 1 τ r 1 τ hr3 h13 hτ3 hr3 h13 hτ3).1 hroot0 hτ0
      hrrh hLQ hBN hBNτ hLBτ
  -- the calibration at `p = 1`
  have hcal1 : ev ΔT r 1 τ / ev NT r 1 τ - |Cc| * τ ^ q
      ≤ ev A₀ r 1 τ + ev N z 1 τ / ev Δ z 1 τ := by
    have h1 := hc d hdc z hz2
    simp only [← hτ, hrz] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : Cc * τ ^ q ≤ |Cc| * τ ^ q :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    linarith
  -- `p` close to `1`
  have hev : ∀ᶠ p in 𝓝 (1 : ℝ),
      ev A₀ r 1 τ + ev N z 1 τ / ev Δ z 1 τ - ε / 2
          < ev A₀ r p τ + ev N z p τ / ev Δ z p τ ∧
        bCoef lam 1 z - (sOf lam * uOf lam) ^ 2 / 4 < bCoef lam p z := by
    have hA : ContinuousAt (fun p => ev A₀ r p τ + ev N z p τ / ev Δ z p τ) 1 :=
      (ev_cont A₀ r τ).continuousAt.add ((ev_cont N z τ).continuousAt.div
        (ev_cont Δ z τ).continuousAt (hτ ▸ hΔne z hz2))
    have hb : ContinuousAt (fun p => bCoef lam p z) 1 := by
      unfold bCoef
      exact (by fun_prop : Continuous fun p : ℝ => sOf lam * uOf lam * p ^ 2 *
        (-z + sOf lam * uOf lam * p + sOf lam * uOf lam * p ^ 2)).continuousAt
    refine (hA.eventually (lt_mem_nhds ?_)).and (hb.eventually (lt_mem_nhds ?_))
    · linarith
    · have : 0 < (sOf lam * uOf lam) ^ 2 / 4 := by positivity
      linarith
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨n₀, hn⟩ := hsd d hds
  refine ⟨max (1 / 2) (1 - η / 2), max_lt (by norm_num) (by linarith), n₀, fun n hn' p hp α => ?_⟩
  have hp12 : (1 : ℝ) / 2 ≤ p := (le_max_left _ _).trans hp.1
  have hpη : 1 - η / 2 ≤ p := (le_max_right _ _).trans hp.1
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p < 1 := hp.2
  obtain ⟨hAp, hbp⟩ := hball (show dist p 1 < η by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]; linarith)
  have hQfar := hw d n (Hsize q L₀) (Lsize q L₀) lam r p (by omega) hlam hr01 ⟨hp0, hp1⟩ α
  have hT0 : 0 ≤ Tsum lam r p α := hQfar.1.trans hQfar.2
  have hZ : 0 ≤ Zbar lam r p α (2 * q) := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hU : Usum lam r p α ≤ (sizeT α : ℝ) := by
    have h1 := (hcons d n lam r p (by omega) hlam hr01 ⟨hp0, hp1⟩ α).2
    have h2 := mul_nonneg (show 0 ≤ 1 - p by linarith)
      (ENNReal.toReal_nonneg (a := ∫⁻ κ, jumpsW κ (holdT α ∅ κ).2 ∂lawT d n lam r p))
    linarith
  have hlow : (ev A₀ r p τ + ev N z p τ / ev Δ z p τ) * Tsum lam r p α
      + (bCoef lam p z - Cs * τ) * τ ^ 3 *
        (2 * d * Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀))
      + c * Zbar lam r p α (2 * q) - Cs * τ ^ q * Tsum lam r p α ≤ Usum lam r p α := by
    have h0 := (hn n hn' z p hz2 ⟨hp12, hp1⟩ α).1
    simpa only [← hτ, hrz] using h0
  have hw0 : 0 ≤ 2 * d * Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀) :=
    mul_nonneg (by positivity) hQfar.1
  have hwT : τ * (2 * d * Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀)) ≤ Tsum lam r p α := by
    have h1 : τ * (2 * d * Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀))
        = Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀) := by
      linear_combination Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀) * hdτ
    rw [h1]; exact hQfar.2
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * d * Qfar lam r p α (Hsize q L₀) 1 (Lsize q L₀) := ⟨_, rfl⟩
  rw [← hW] at hlow hw0 hwT
  -- the far term
  have hfar : -(K - (LQ + BN)) * τ * (rh d lam h - r) * Tsum lam r p α
      ≤ (bCoef lam p z - Cs * τ) * τ ^ 3 * W := by
    have hKL : K - (LQ + BN) = 20 / (sOf lam * uOf lam) := by rw [hK]; ring
    have hzr : z * τ = r - sOf lam := by linarith
    have hgap : z < sOf lam * uOf lam / 2 → sOf lam * uOf lam / 4 * τ ≤ rh d lam h - r := by
      intro hz1
      have hzτ : z * τ ≤ sOf lam * uOf lam / 2 * τ := mul_le_mul_of_nonneg_right hz1.le hτ0.le
      linarith
    have hz3 : z ≤ 3 * (sOf lam * uOf lam) / 2 := by
      by_contra hcon
      have h1 := mul_le_mul_of_nonneg_right (not_le.1 hcon).le hτ0.le
      have h2 : 0 < sOf lam * uOf lam * τ := by positivity
      linarith
    unfold bCoef at hbp ⊢
    rw [hKL]
    exact far_term hsu hsu1 hτ0 hz2 hp0 hp1.le hCsτ (sub_pos.2 hrrh).le hT0 hw0 hwT hbp hgap hz3
  -- the sum of the estimates
  have hmain : ((1 - K * τ) * (rh d lam h - r) - C3 * τ ^ q - ε / 2) * Tsum lam r p α
      ≤ (sizeT α : ℝ) := by
    have h1 : (1 - (LQ + BN) * τ) * (rh d lam h - r) - |Cc| * τ ^ q - ε / 2
        ≤ ev A₀ r p τ + ev N z p τ / ev Δ z p τ := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hT0
    have h3 := mul_nonneg hcpos.le hZ
    rw [hC3]
    linarith
  exact final_alg hK0 hτ0 hC30 (pow_nonneg hτ0.le q) hε hKτ hT0 (Nat.cast_nonneg _) hmain

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.TorusSusPiece_holds
