/-
The lower bound for the range at density `s = λ / (1 + λ)`.

Raise the density by `δ` of order `n^{-1/2}`. There the walk survives with probability of order
`δ`, so the range is at least `n` with probability of order `n^{-1/2}`, and the entropy bound
brings this down to density `s`. For bounded `n` the particle follows a path whose steps all go
in positive directions.
-/
import Threshold.KlBern
import Threshold.RangePath

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d n : ℕ}

/-! ### The mean of the range up to `n` -/

private lemma toNat_min (x : ℕ∞) (n : ℕ) :
    ((min x n).toNat : ℝ)
      = ∑ m ∈ Finset.Icc 1 n, if (m : ℕ∞) ≤ x then (1 : ℝ) else 0 := by
  have key : ∀ k : ℕ, k ≤ n → ((Finset.Icc 1 n).filter fun m => m ≤ k) = Finset.Icc 1 k := by
    intro k hk
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [Finset.sum_boole]
  congr 1
  induction x using ENat.recTopCoe with
  | top => simp
  | coe x =>
    have e : (min (x : ℕ∞) n).toNat = min x n := by
      rw [← Nat.mono_cast.map_min, ENat.toNat_natCast]
    have e' : (Finset.Icc 1 n).filter (fun m : ℕ => (m : ℕ∞) ≤ x)
        = Finset.Icc 1 (min x n) := by
      rw [← key (min x n) (min_le_right _ _)]
      refine Finset.filter_congr fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      rw [Nat.cast_le]
      omega
    rw [e, e', Nat.card_Icc]
    omega

private lemma sum_inv_sqrt (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (Real.sqrt m)⁻¹ ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : 0 < Real.sqrt (n + 1 : ℕ) := Real.sqrt_pos.2 (by positivity)
    have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have h3 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n + 1))
    push_cast at h1 h3 ⊢
    have h4 : (Real.sqrt (n + 1))⁻¹ ≤ 2 * Real.sqrt (n + 1) - 2 * Real.sqrt n := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith [sq_nonneg (Real.sqrt (n + 1) - Real.sqrt n)]
    linarith

/-! ### The bound -/

theorem RangeLowerStep_holds : RangeLowerStep := by
  intro hM _ _ hS hU hE _ lam hlam A hA
  obtain ⟨c0, K, hc0, hK, d₀, hsup⟩ := hS lam hlam
  obtain ⟨C, hC, hup⟩ := hU lam hlam
  have h1l : 0 < 1 + lam := by positivity
  have hs0 : 0 < sOf lam := by
    unfold sOf
    positivity
  have hu0 : 0 < uOf lam := by
    have : uOf lam = 1 / (1 + lam) := by
      rw [uOf, sOf]
      field_simp
      ring
    rw [this]
    positivity
  have hsu : uOf lam = 1 - sOf lam := rfl
  have hs1 : sOf lam < 1 := by linarith
  set s := sOf lam with hs
  set u := uOf lam with hu
  obtain ⟨B, hB1, hBK⟩ : ∃ B : ℝ, 1 ≤ B ∧ K * Real.sqrt A ≤ B :=
    ⟨max 1 (K * Real.sqrt A), le_max_left _ _, le_max_right _ _⟩
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB1
  set D := B ^ 2 * (C * (B + 2)) / (s * u) with hD
  have hD0 : 0 ≤ D := by positivity
  set L := 1 + D / (c0 * B) with hL
  set N := ⌊(2 * B / u) ^ 2⌋₊ with hN
  have hu2 : u / 2 ≤ 1 := by linarith
  set c := min (min (c0 * B * Real.exp (-L)) ((u / 2) ^ N)) 1 with hc
  have hc0' : 0 < c := lt_min (lt_min (by positivity) (pow_pos (by positivity) _)) one_pos
  refine ⟨c, hc0', max d₀ 1, fun d hd n hn hnA => ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set q := Real.sqrt n with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hn0
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hq2 : q ^ 2 = n := Real.sq_sqrt hn0.le
  have hrpow : ∀ m : ℕ, (m : ℝ) ^ (-(1 / 2) : ℝ) = (Real.sqrt m)⁻¹ := fun m => by
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow]
  rw [hrpow, ← hq]
  have hqinv : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hcq : c * q⁻¹ ≤ c := mul_le_of_le_one_right hc0'.le hqinv
  have hPs := (hM d lam s hd1 hlam ⟨hs0.le, hs1.le⟩).1
  have hpath := Path.path_prob lam s hd1 hlam hPs n
  rw [← hu] at hpath
  set ps := Pr d lam s {ω | (n : ℕ∞) ≤ R ω} with hps
  have hps0 : 0 < ps := lt_of_lt_of_le (pow_pos (by positivity) _) hpath
  rcases le_or_gt n N with hnN | hnN
  · refine hcq.trans ((min_le_left _ _).trans ((min_le_right _ _).trans ?_))
    exact (pow_le_pow_of_le_one (by positivity) hu2 hnN).trans hpath
  have hps1 : ps ≤ 1 := measureReal_le_one
  rcases hps1.eq_or_lt with h1 | h1
  · rw [h1]
    exact hcq.trans (min_le_right _ _)
  -- the raised density
  set δ := B / q with hδ
  have hδ0 : 0 < δ := by positivity
  have hbig : 2 * B / u < q := by
    have h : (2 * B / u) ^ 2 < (n : ℝ) := (Nat.floor_lt (sq_nonneg _)).1 hnN
    rw [← hq2] at h
    exact lt_of_pow_lt_pow_left₀ 2 hq0.le h
  have hδu : δ < u / 2 := by
    rw [hδ, div_lt_iff₀ hq0]
    rw [div_lt_iff₀ hu0] at hbig
    linarith
  set r := s + δ with hr
  have hr1 : r < 1 := by linarith
  have hr0 : 0 < r := by linarith
  have hPr := (hM d lam r hd1 hlam ⟨hr0.le, hr1.le⟩).1
  set pr := Pr d lam r {ω | (n : ℕ∞) ≤ R ω} with hpr
  have hKd : K / d ≤ δ := by
    have hqA : q ≤ Real.sqrt A * d := by
      rw [hq, ← Real.sqrt_sq hd0.le, ← Real.sqrt_mul hA.le]
      exact Real.sqrt_le_sqrt hnA
    rw [hδ, div_le_div_iff₀ hd0 hq0]
    calc K * q ≤ K * (Real.sqrt A * d) := mul_le_mul_of_nonneg_left hqA hK.le
      _ = K * Real.sqrt A * d := by ring
      _ ≤ B * d := mul_le_mul_of_nonneg_right hBK hd0.le
  have hsurv : c0 * δ ≤ pr := by
    refine (hsup d (le_trans (le_max_left _ _) hd) δ hKd (by linarith)).trans ?_
    unfold theta
    refine measureReal_mono fun ω h => ?_
    rw [Set.mem_ofPred_eq] at h ⊢
    rw [h]
    exact le_top
  have hpr0 : 0 < pr := lt_of_lt_of_le (mul_pos hc0 hδ0) hsurv
  -- the mean range up to `n` at the raised density
  have hmeas : ∀ m : ℕ, MeasurableSet {ω : Env d | (m : ℕ∞) ≤ R ω} := fun m =>
    (hM d lam r hd1 hlam ⟨hr0.le, hr1.le⟩).2.1 (MeasurableSet.of_discrete (s := Set.Ici (m : ℕ∞)))
  have hint : ∀ m : ℕ, Integrable
      (fun ω : Env d => if (m : ℕ∞) ≤ R ω then (1 : ℝ) else 0) (law d lam r) := fun m => by
    have e : (fun ω : Env d => if (m : ℕ∞) ≤ R ω then (1 : ℝ) else 0)
        = Set.indicator {ω | (m : ℕ∞) ≤ R ω} 1 := by
      funext ω
      simp [Set.indicator_apply]
    rw [e]
    exact (integrable_const 1).indicator (hmeas m)
  have hmean : ∫ ω, (((min (R ω) n).toNat : ℝ) - 1) ∂law d lam r ≤ C * (B + 2) * q := by
    have e : ∫ ω, ((min (R ω) n).toNat : ℝ) ∂law d lam r
        = ∑ m ∈ Finset.Icc 1 n, Pr d lam r {ω | (m : ℕ∞) ≤ R ω} := by
      simp_rw [toNat_min]
      rw [integral_finsetSum _ fun m _ => hint m]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold Pr
      rw [← integral_indicator_one (hmeas m)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp [Set.indicator_apply]
    have hi : Integrable (fun ω : Env d => ((min (R ω) n).toNat : ℝ)) (law d lam r) := by
      simp_rw [toNat_min]
      exact integrable_finsetSum _ fun m _ => hint m
    rw [integral_sub hi (integrable_const 1), integral_const, probReal_univ, one_smul, e]
    have hbound : ∀ m ∈ Finset.Icc 1 n, Pr d lam r {ω | (m : ℕ∞) ≤ R ω}
        ≤ C * δ + C * (Real.sqrt m)⁻¹ := by
      intro m hm
      have h := hup d hd1 r ⟨by linarith, hr1.le⟩ m (Finset.mem_Icc.1 hm).1
      rw [hrpow] at h
      refine h.trans_eq ?_
      rw [hr]
      ring
    have h := Finset.sum_le_sum hbound
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, ← Finset.mul_sum] at h
    have h2 := mul_le_mul_of_nonneg_left (sum_inv_sqrt n) hC.le
    rw [← hq] at h2
    have h3 : (n : ℝ) * (C * δ) = C * B * q := by
      rw [← hq2, hδ]
      field_simp
    have e2 : C * (B + 2) * q = C * B * q + C * (2 * q) := by ring
    linarith
  -- the entropy bound
  have hkl : klBern pr ps ≤ D / q := by
    have h := hE d lam hd1 hlam n hn r s ⟨hr0, hr1⟩ ⟨hs0, hs1⟩
    rw [← hpr, ← hps] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hmean
      (klBern_nonneg ⟨hr0.le, hr1.le⟩ ⟨hs0, hs1⟩)).trans ?_)
    refine (mul_le_mul_of_nonneg_right (klBern_le_sq ⟨hr0, hr1⟩ ⟨hs0, hs1⟩)
      (by positivity)).trans_eq ?_
    have e : r - s = δ := by rw [hr]; ring
    have := hs0.ne'
    have := hu0.ne'
    rw [e, ← hsu, hD, hδ]
    field_simp
  have hlow : pr * Real.log (pr / ps) - pr ≤ klBern pr ps := by
    have hpr1 : pr ≤ 1 := measureReal_le_one
    have h := sub_le_mul_log_div (sub_nonneg.2 hpr1) (sub_pos.2 h1)
    unfold klBern
    linarith
  have hDpr : D / q ≤ pr * (D / (c0 * B)) := by
    have e : D / q = c0 * δ * (D / (c0 * B)) := by
      rw [hδ]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hsurv (by positivity)
  have hlog : Real.log (pr / ps) ≤ L := by
    refine le_of_mul_le_mul_left ?_ hpr0
    rw [hL, mul_add, mul_one]
    linarith
  rw [Real.log_le_iff_le_exp (div_pos hpr0 hps0), div_le_iff₀ hps0] at hlog
  have hfin : pr * Real.exp (-L) ≤ ps := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm ps]
    exact hlog
  refine le_trans ?_ hfin
  refine (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
    (inv_nonneg.2 hq0.le)).trans ?_
  have e : c0 * B * Real.exp (-L) * q⁻¹ = c0 * δ * Real.exp (-L) := by
    rw [hδ]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hsurv (Real.exp_pos _).le

end ArwThreshold
