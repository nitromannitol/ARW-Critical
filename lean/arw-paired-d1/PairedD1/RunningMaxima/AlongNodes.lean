import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Steps

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

lemma AlongNodesPiece_dyad_pos (i : ℕ) : (0 : ℚ) < dyad i := by
  unfold dyad; positivity

lemma AlongNodesPiece_cast (i : ℕ) : ((dyad i : ℚ) : ℝ) = (1 / 2 : ℝ) ^ i := by
  unfold dyad; push_cast; ring

lemma AlongNodesPiece_succ (i : ℕ) :
    ((dyad (i + 1) : ℚ) : ℝ) = ((dyad i : ℚ) : ℝ) / 2 := by
  rw [AlongNodesPiece_cast, AlongNodesPiece_cast, pow_succ]; ring

lemma AlongNodesPiece_lt (i : ℕ) : dyad (i + 1) < dyad i := by
  have h : ((dyad (i + 1) : ℚ) : ℝ) < ((dyad i : ℚ) : ℝ) := by
    have h0 : (0 : ℝ) < ((dyad i : ℚ) : ℝ) := by exact_mod_cast AlongNodesPiece_dyad_pos i
    rw [AlongNodesPiece_succ]; linarith
  exact_mod_cast h

lemma AlongNodesPiece_anti {i j : ℕ} (h : i ≤ j) : dyad j ≤ dyad i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (AlongNodesPiece_lt n).le.trans ih

/-- The two chord slope bounds on one rational subinterval of a path. -/
lemma AlongNodesPiece_piece {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (ω : Ω) (x y : ℚ)
    (a c : ℝ) (p p' : ℝ → ℝ) (h : IsPath F G ω x y a c p p') (s t : ℚ) (hxs : x ≤ s)
    (hst : s < t) (hty : t ≤ y) (Bd : ℝ → ℝ → ℝ)
    (hBc : Continuous fun w : ℝ × ℝ => Bd w.1 w.2)
    (hB : ∀ u v : ℝ, bigger (resid F G s t u v ω) ≤ Bd u v) :
    |p' s - (p t - p s) / ((t : ℝ) - s)| ≤ Bd (p s) (p t) ∧
      |p' t - (p t - p s) / ((t : ℝ) - s)| ≤ Bd (p s) (p t) := by
  have hU : ∀ u v : ℝ, |F s t u v ω - (u - v) / ((t : ℝ) - s)| ≤ Bd u v := fun u v =>
    (le_max_left _ _).trans (hB u v)
  have hV : ∀ u v : ℝ, |G s t u v ω - (v - u) / ((t : ℝ) - s)| ≤ Bd u v := fun u v =>
    (le_max_right _ _).trans (hB u v)
  set l : ℝ := (t : ℝ) - s with hl
  have e : (p s - p t) / l = -((p t - p s) / l) := by ring
  have lim : ∀ g : ℝ × ℝ → ℝ, Continuous g → ∀ z : ℝ,
      (∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝[Ioi (p s) ×ˢ Ioi (p t)] (p s, p t), g w ≤ z + ε) →
      g (p s, p t) ≤ z := by
    intro g hg z hz
    have : (𝓝[Ioi (p s) ×ˢ Ioi (p t)] (p s, p t)).NeBot := by
      rw [nhdsWithin_prod_eq]; infer_instance
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact le_of_tendsto (hg.continuousWithinAt (s := Ioi (p s) ×ˢ Ioi (p t))) (hz ε hε)
  have h1 : -Bd (p s) (p t) + (p t - p s) / l ≤ p' s := by
    have h0 := h.lowF s t hxs hst hty
    have h2 := (abs_le.1 (hU (p s) (p t))).2
    rw [e] at h2
    linarith
  have h2 : p' s - (p t - p s) / l ≤ Bd (p s) (p t) := by
    have := lim (fun w => -Bd w.1 w.2 + (w.1 - w.2) / l)
      (hBc.neg.add ((continuous_fst.sub continuous_snd).div_const l)) (-p' s) (fun ε hε => by
        filter_upwards [h.highF s t hxs hst hty ε hε] with w hw
        have h3 := (abs_le.1 (hU w.1 w.2)).1
        linarith)
    simp only at this
    rw [e] at this
    linarith
  have h3 : p' t - (p t - p s) / l ≤ Bd (p s) (p t) := by
    have h0 := h.highG s t hxs hst hty
    have h4 := (abs_le.1 (hV (p s) (p t))).2
    linarith
  have h4 : -Bd (p s) (p t) + (p t - p s) / l ≤ p' t := by
    have := lim (fun w => -Bd w.1 w.2 + (w.2 - w.1) / l)
      (hBc.neg.add ((continuous_snd.sub continuous_fst).div_const l)) (p' t) (fun ε hε => by
        filter_upwards [h.lowG s t hxs hst hty ε hε] with w hw
        have h5 := (abs_le.1 (hV w.1 w.2)).1
        linarith)
    simp only at this
    linarith
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem AlongNodesPiece_holds : AlongNodesPiece := by
  intro Ω _ P _ F G q κ hu K hK C₀
  have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(9 / 20 : ℝ)) := by positivity
  have hr1 : (2 : ℝ) ^ (-(9 / 20 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  set ρ : ℝ := (2 : ℝ) ^ (-(9 / 20 : ℝ)) with hρ
  have hwρ : ∀ n : ℕ, (2 : ℝ) ^ (-(9 / 20 : ℝ) * n) = ρ ^ n := fun n => by
    rw [hρ, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have hs0 : Summable fun n : ℕ => ρ ^ n := summable_geometric_of_lt_one hr0 hr1
  have hs1 : Summable fun n : ℕ => (n : ℝ) * ρ ^ n := by
    have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := ρ) (by rwa [Real.norm_of_nonneg hr0])
    simpa using this
  set S0 : ℝ := ∑' n : ℕ, ρ ^ n with hS0
  set S1 : ℝ := ∑' n : ℕ, (n : ℝ) * ρ ^ n with hS1
  have hS01 : 1 ≤ S0 := by
    have := hs0.le_tsum 0 (fun n _ => pow_nonneg hr0 n)
    simpa using this
  have hS10 : 0 ≤ S1 := tsum_nonneg fun n => mul_nonneg n.cast_nonneg (pow_nonneg hr0 n)
  set Z : ℝ := |C₀| + 4 * S0 + 2 * S1 with hZ
  have hZ0 : 0 < Z := by positivity
  refine ⟨3 * K * Z, by positivity, ?_⟩
  intro ω α β j hreg T a c p p' hjT hpath d hd hnode i hij
  obtain ⟨z, hz, hzs, hzC⟩ := hreg
  have hqp : ∀ r : ℝ, 0 < r → 0 < q r := hu.family.toRowPaths.toRowBase.q_pos
  set R : ℕ → ℝ := fun n => ((dyad n : ℚ) : ℝ) with hR
  have hR0 : ∀ n, 0 < R n := fun n => by
    simp only [hR]; exact_mod_cast AlongNodesPiece_dyad_pos n
  have hRsucc : ∀ n, R (n + 1) = R n / 2 := fun n => AlongNodesPiece_succ n
  have hRanti : ∀ {m n : ℕ}, m ≤ n → R n ≤ R m := fun h => by
    simp only [hR]; exact_mod_cast AlongNodesPiece_anti h
  have hRT : ∀ n, j ≤ n → R n ≤ (T : ℝ) := fun n hn => by
    have := (AlongNodesPiece_anti hn).trans hjT
    simp only [hR]; exact_mod_cast this
  set D : ℝ := Dq q (dyad j) with hD
  have hDR : D = R j * q (R j) := rfl
  set Q : ℝ := q (R j) with hQ
  have hQ0 : 0 < Q := hqp _ (hR0 j)
  set Lg : ℝ := Real.log (2 + d) with hLg
  have hLg0 : 0 ≤ Lg := Real.log_nonneg (by linarith)
  -- the chord slope and the error of `(R (n+1), R n]`
  set m : ℕ → ℝ := fun n => (p (R n) - p (R (n + 1))) / (R n - R (n + 1)) with hm
  set E : ℕ → ℝ := fun n =>
    if j ≤ n then K * q (R (n + 1)) * (z n + Real.log (2 +
      (|p (R (n + 1)) - (α + β * R (n + 1))| + |p (R n) - (α + β * R n)|)
        / Dq q (dyad (n + 1)))) else 0 with hE
  have hstep : ∀ n, j ≤ n → |p' (R (n + 1)) - m n| ≤ E n ∧ |p' (R n) - m n| ≤ E n := by
    intro n hn
    have hcast : ((dyad n : ℚ) : ℝ) - ((dyad (n + 1) : ℚ) : ℝ) = R n - R (n + 1) := rfl
    have hD1 : 0 < Dq q (dyad (n + 1)) := mul_pos (hR0 (n + 1)) (hqp _ (hR0 (n + 1)))
    set Bd : ℝ → ℝ → ℝ := fun u v => K * q (R (n + 1)) * (z n + Real.log (2 +
      (|u - (α + β * R (n + 1))| + |v - (α + β * R n)|) / Dq q (dyad (n + 1)))) with hBd
    have hBc : Continuous fun w : ℝ × ℝ => Bd w.1 w.2 := by
      simp only [hBd]
      refine continuous_const.mul (continuous_const.add (Continuous.log ?_ ?_))
      · exact continuous_const.add (((continuous_fst.sub continuous_const).abs.add
          (continuous_snd.sub continuous_const).abs).div_const _)
      · intro w
        have : 0 ≤ (|w.1 - (α + β * R (n + 1))| + |w.2 - (α + β * R n)|)
            / Dq q (dyad (n + 1)) := by positivity
        linarith
    have := AlongNodesPiece_piece F G ω 0 T a c p p' hpath (dyad (n + 1)) (dyad n)
      (AlongNodesPiece_dyad_pos _).le (AlongNodesPiece_lt n)
      ((AlongNodesPiece_anti hn).trans hjT) Bd hBc (fun u v => (hz n hn).2 u v)
    have eE : E n = Bd (p (R (n + 1))) (p (R n)) := by simp only [hE, hBd, ite_eq_left hn]
    rw [eE]
    exact this
  -- the bound for one error
  set e : ℕ → ℝ := fun k => K * Q * (ρ ^ k * z (j + k) + (Lg + 3) * ρ ^ k
    + 2 * ((k : ℝ) * ρ ^ k)) with he
  have hEe : ∀ k, E (j + k) ≤ e k := by
    intro k
    have hn : j ≤ j + k := Nat.le_add_right _ _
    set n := j + k with hnk
    have hRn1 : R (n + 1) = R j * (1 / 2) ^ (k + 1) := by
      simp only [hR]
      rw [AlongNodesPiece_cast, AlongNodesPiece_cast, hnk, add_assoc, pow_add]
    have hle : R (n + 1) ≤ R j := hRanti (by omega)
    have hrat := hu.ratio (R (n + 1)) (R j) (hR0 _) hle
    have hdiv : R (n + 1) / R j = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [hRn1, mul_div_cancel_left₀ _ (hR0 j).ne']
    rw [hdiv] at hrat
    have hq1 : 0 < q (R (n + 1)) := hqp _ (hR0 _)
    have hpow : ∀ b : ℝ, ((1 / 2 : ℝ) ^ (k + 1)) ^ b = (2 : ℝ) ^ (-(b * (k + 1))) := by
      intro b
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
      congr 1
      push_cast
      ring
    have hqup : q (R (n + 1)) ≤ Q * ρ ^ k := by
      have h1 := hrat.2
      rw [div_le_iff₀ hQ0, hpow] at h1
      refine h1.trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hQ0.le
      rw [← hwρ]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      linarith
    have hqlow : Q ≤ q (R (n + 1)) * (2 : ℝ) ^ (k + 1) := by
      have h1 := hrat.1
      rw [le_div_iff₀ hQ0, hpow] at h1
      have h2 : (2 : ℝ) ^ (-((k : ℝ) + 1)) ≤ (2 : ℝ) ^ (-((11 / 20 : ℝ) * (k + 1))) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        linarith
      have h3 : (2 : ℝ) ^ (-((k : ℝ) + 1)) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
        rw [Real.rpow_neg zero_le_two, ← Real.rpow_natCast]
        push_cast
        ring
      have h4 := (mul_le_mul_of_nonneg_right h2 hQ0.le).trans h1
      rw [h3, inv_mul_le_iff₀ (by positivity)] at h4
      linarith [mul_comm ((2 : ℝ) ^ (k + 1)) (q (R (n + 1)))]
    have hD1 : 0 < Dq q (dyad (n + 1)) := mul_pos (hR0 (n + 1)) hq1
    have hDD : D ≤ Dq q (dyad (n + 1)) * (4 : ℝ) ^ (k + 1) := by
      have e1 : Dq q (dyad (n + 1)) = R (n + 1) * q (R (n + 1)) := rfl
      have e2 : R j = R (n + 1) * (2 : ℝ) ^ (k + 1) := by
        rw [hRn1, mul_assoc, ← mul_pow]; norm_num
      have e3 : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by
        rw [← mul_pow]; norm_num
      rw [hDR, e1, e3, e2]
      have := mul_le_mul_of_nonneg_left hqlow
        (show 0 ≤ R (n + 1) * (2 : ℝ) ^ (k + 1) by
          have := hR0 (n + 1); positivity)
      refine this.trans (le_of_eq ?_)
      ring
    have hΔ : ∀ i', j ≤ i' → |p (R i') - (α + β * R i')| ≤ d * D := fun i' hi' => hnode i' hi'
    have hlog : Real.log (2 + (|p (R (n + 1)) - (α + β * R (n + 1))|
        + |p (R n) - (α + β * R n)|) / Dq q (dyad (n + 1))) ≤ Lg + 2 * k + 3 := by
      have hX : (|p (R (n + 1)) - (α + β * R (n + 1))| + |p (R n) - (α + β * R n)|)
          / Dq q (dyad (n + 1)) ≤ 2 * d * (4 : ℝ) ^ (k + 1) := by
        rw [div_le_iff₀ hD1]
        have h1 := hΔ (n + 1) (by omega)
        have h2 := hΔ n hn
        have h3 := mul_le_mul_of_nonneg_left hDD hd
        nlinarith only [h1, h2, h3]
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      have hX0 : 0 ≤ (|p (R (n + 1)) - (α + β * R (n + 1))| + |p (R n) - (α + β * R n)|)
          / Dq q (dyad (n + 1)) := by positivity
      have h5 : 2 + (|p (R (n + 1)) - (α + β * R (n + 1))| + |p (R n) - (α + β * R n)|)
          / Dq q (dyad (n + 1)) ≤ (2 + d) * (2 : ℝ) ^ (2 * k + 3) := by
        have e4 : (2 : ℝ) ^ (2 * k + 3) = 2 * (4 : ℝ) ^ (k + 1) := by
          rw [show 2 * k + 3 = 2 * (k + 1) + 1 from by ring, pow_succ, pow_mul]
          norm_num
          ring
        rw [e4]
        have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 4 by norm_num)
        nlinarith only [hX, h4, h6, hd]
      have h7 := Real.log_le_log (by linarith only [hX0]) h5
      rw [Real.log_mul (by linarith only [hd]) (by positivity), Real.log_pow] at h7
      have h8 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith only [this]
      have h9 := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) by positivity)
      push_cast at h7 h9
      linarith only [h7, h9, hLg]
    have hz1 : 1 ≤ z n := (hz n hn).1
    have hEn : E n = K * q (R (n + 1)) * (z n + Real.log (2 +
        (|p (R (n + 1)) - (α + β * R (n + 1))| + |p (R n) - (α + β * R n)|)
          / Dq q (dyad (n + 1)))) := by simp only [hE, ite_eq_left hn]
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hF0 : 0 ≤ z n + (Lg + 2 * k + 3) := by linarith
    have h10 : E n ≤ K * q (R (n + 1)) * (z n + (Lg + 2 * k + 3)) := by
      rw [hEn]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [hlog]
    have h11 : K * q (R (n + 1)) * (z n + (Lg + 2 * k + 3))
        ≤ K * (Q * ρ ^ k) * (z n + (Lg + 2 * k + 3)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqup hK.le) hF0
    refine (h10.trans h11).trans (le_of_eq ?_)
    simp only [he, ← hnk]
    ring
  have hzs' : Summable fun k : ℕ => ρ ^ k * z (j + k) := by
    refine hzs.congr fun k => ?_
    rw [hwρ]
  have hzC' : ∑' k : ℕ, ρ ^ k * z (j + k) ≤ C₀ := by
    refine le_of_eq_of_le (tsum_congr fun k => ?_) hzC
    rw [hwρ]
  have hes : Summable e :=
    ((hzs'.add (hs0.mul_left (Lg + 3))).add (hs1.mul_left 2)).mul_left (K * Q)
  have hetsum : ∑' k, e k ≤ K * Q * Z * (1 + Lg) := by
    have h1 : ∑' k, e k = K * Q * (∑' k : ℕ, ρ ^ k * z (j + k) + (Lg + 3) * S0 + 2 * S1) := by
      simp only [he]
      rw [tsum_mul_left, (hzs'.add (hs0.mul_left (Lg + 3))).tsum_add (hs1.mul_left 2),
        hzs'.tsum_add (hs0.mul_left (Lg + 3)), tsum_mul_left, tsum_mul_left]
    have h2 : ∑' k : ℕ, ρ ^ k * z (j + k) + (Lg + 3) * S0 + 2 * S1 ≤ Z * (1 + Lg) := by
      have h3 : C₀ ≤ |C₀| := le_abs_self _
      have h4 : 0 ≤ (|C₀| + 2 * S1 + 3 * S0) * Lg := by positivity
      have h5 : 0 ≤ S0 := by linarith only [hS01]
      rw [hZ]
      nlinarith only [hzC', h3, h4, h5]
    rw [h1]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    ring
  have hE0 : ∀ n, j ≤ n → 0 ≤ E n := fun n hn => (abs_nonneg _).trans (hstep n hn).1
  set Et : ℝ := ∑' k, e k with hEt
  -- partial sums of the errors from level `i`
  have hsum : ∀ N : ℕ, ∑ l ∈ Finset.range N, E (i + l) ≤ Et := by
    intro N
    have hsub : ∑ l ∈ Finset.range N, E (i + l)
        ≤ ∑ k ∈ Finset.range (i - j + N), E (j + k) := by
      rw [Finset.sum_range_add]
      have h1 : 0 ≤ ∑ k ∈ Finset.range (i - j), E (j + k) :=
        Finset.sum_nonneg fun k _ => hE0 _ (Nat.le_add_right _ _)
      have h2 : ∑ x ∈ Finset.range N, E (j + (i - j + x)) = ∑ l ∈ Finset.range N, E (i + l) :=
        Finset.sum_congr rfl fun l _ => by
          rw [show j + (i - j + l) = i + l from by omega]
      linarith only [h1, h2]
    refine hsub.trans ((Finset.sum_le_sum fun k _ => hEe k).trans ?_)
    exact hes.sum_le_tsum _ (fun k _ => (hE0 _ (Nat.le_add_right _ _)).trans (hEe k))
  have hEl : ∀ n, i ≤ n → E n ≤ Et := by
    intro n hn
    have h1 := (hEe (n - j)).trans (hes.le_tsum (n - j)
      (fun k _ => (hE0 _ (Nat.le_add_right _ _)).trans (hEe k)))
    rwa [show j + (n - j) = n from by omega] at h1
  have htel : ∀ N : ℕ, |p' (R i) - p' (R (i + N))| ≤ 2 * ∑ l ∈ Finset.range N, E (i + l) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 := hstep (i + N) (by omega)
      have h2 : |p' (R (i + N)) - p' (R (i + N + 1))| ≤ 2 * E (i + N) := by
        have h3 := abs_sub_le (p' (R (i + N))) (m (i + N)) (p' (R (i + N + 1)))
        rw [abs_sub_comm (m (i + N)) (p' (R (i + N + 1)))] at h3
        linarith only [h3, h1.1, h1.2]
      rw [Finset.sum_range_succ]
      have h4 := abs_sub_le (p' (R i)) (p' (R (i + N))) (p' (R (i + (N + 1))))
      rw [show i + (N + 1) = i + N + 1 from by omega] at h4 ⊢
      linarith only [h4, ih, h2]
  -- the limit at the common end
  have hRlim : Tendsto (fun N => R (i + N)) atTop (𝓝[Icc ((0 : ℚ) : ℝ) (T : ℝ)] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => ?_⟩
    · have h1 : Tendsto (fun N => (1 / 2 : ℝ) ^ (N + i)) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat i).2
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      refine h1.congr fun N => ?_
      simp only [hR]
      rw [AlongNodesPiece_cast, add_comm]
    · rw [Rat.cast_zero]
      exact ⟨(hR0 _).le, hRT _ (by omega)⟩
  have h0mem : (0 : ℝ) ∈ Icc ((0 : ℚ) : ℝ) (T : ℝ) := by
    rw [Rat.cast_zero]
    exact ⟨le_rfl, (hR0 i).le.trans (hRT i hij)⟩
  have hp'lim : Tendsto (fun N => p' (R (i + N))) atTop (𝓝 (p' 0)) :=
    Tendsto.comp (hpath.cont 0 h0mem) hRlim
  have hplim : Tendsto (fun N => p (R (i + N))) atTop (𝓝 (p 0)) :=
    Tendsto.comp (hpath.deriv 0 h0mem).continuousWithinAt hRlim
  have hder : ∀ n, i ≤ n → |p' (R n) - p' 0| ≤ 2 * Et := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hlim : Tendsto (fun N => |p' (R (i + k)) - p' (R (i + k + N))|) atTop
        (𝓝 |p' (R (i + k)) - p' 0|) := by
      have h1 : Tendsto (fun N => p' (R (i + (N + k)))) atTop (𝓝 (p' 0)) :=
        (tendsto_add_atTop_iff_nat k).2 hp'lim
      refine (tendsto_const_nhds.sub (h1.congr fun N => ?_)).abs
      rw [show i + (N + k) = i + k + N from by omega]
    refine le_of_tendsto hlim (Eventually.of_forall fun N => ?_)
    have h2 : |p' (R (i + k)) - p' (R (i + k + N))|
        ≤ 2 * ∑ l ∈ Finset.range N, E (i + k + l) := by
      have htel' : ∀ M : ℕ, |p' (R (i + k)) - p' (R (i + k + M))|
          ≤ 2 * ∑ l ∈ Finset.range M, E (i + k + l) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          have h1 := hstep (i + k + M) (by omega)
          have h2 : |p' (R (i + k + M)) - p' (R (i + k + M + 1))| ≤ 2 * E (i + k + M) := by
            have h3 := abs_sub_le (p' (R (i + k + M))) (m (i + k + M)) (p' (R (i + k + M + 1)))
            rw [abs_sub_comm (m (i + k + M)) (p' (R (i + k + M + 1)))] at h3
            linarith only [h3, h1.1, h1.2]
          rw [Finset.sum_range_succ]
          have h4 := abs_sub_le (p' (R (i + k))) (p' (R (i + k + M)))
            (p' (R (i + k + (M + 1))))
          rw [show i + k + (M + 1) = i + k + M + 1 from by omega] at h4 ⊢
          linarith only [h4, ih, h2]
      exact htel' N
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have h3 : ∑ l ∈ Finset.range N, E (i + k + l) ≤ ∑ l ∈ Finset.range (k + N), E (i + l) := by
      rw [Finset.sum_range_add]
      have h4 : 0 ≤ ∑ l ∈ Finset.range k, E (i + l) :=
        Finset.sum_nonneg fun l _ => hE0 _ (by omega)
      have h5 : ∑ x ∈ Finset.range N, E (i + (k + x)) = ∑ l ∈ Finset.range N, E (i + k + l) :=
        Finset.sum_congr rfl fun l _ => by rw [add_assoc]
      linarith only [h4, h5]
    exact h3.trans (hsum _)
  have hslope : ∀ n, i ≤ n → |m n - p' 0| ≤ 3 * Et := by
    intro n hn
    have h1 := (hstep n (hij.trans hn)).2
    have h2 := hder n hn
    have h3 := abs_sub_le (m n) (p' (R n)) (p' 0)
    rw [abs_sub_comm (m n) (p' (R n))] at h3
    linarith only [h1, h2, h3, hEl n hn]
  have hchordN : ∀ N : ℕ, |p (R i) - p (R (i + N)) - p' 0 * (R i - R (i + N))|
      ≤ 3 * Et * (R i - R (i + N)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hlen : 0 < R (i + N) - R (i + N + 1) := by
        have := hR0 (i + N)
        rw [hRsucc]; linarith only [this]
      have h1 := hslope (i + N) (by omega)
      have h2 : |p (R (i + N)) - p (R (i + N + 1)) - p' 0 * (R (i + N) - R (i + N + 1))|
          ≤ 3 * Et * (R (i + N) - R (i + N + 1)) := by
        have e5 : p (R (i + N)) - p (R (i + N + 1)) - p' 0 * (R (i + N) - R (i + N + 1))
            = (m (i + N) - p' 0) * (R (i + N) - R (i + N + 1)) := by
          simp only [hm]
          rw [sub_mul, div_mul_cancel₀ _ hlen.ne']
        rw [e5, abs_mul, abs_of_pos hlen]
        exact mul_le_mul_of_nonneg_right h1 hlen.le
      rw [show i + (N + 1) = i + N + 1 from by omega]
      have h3 := abs_add_le (p (R i) - p (R (i + N)) - p' 0 * (R i - R (i + N)))
        (p (R (i + N)) - p (R (i + N + 1)) - p' 0 * (R (i + N) - R (i + N + 1)))
      have e6 : p (R i) - p (R (i + N + 1)) - p' 0 * (R i - R (i + N + 1))
          = (p (R i) - p (R (i + N)) - p' 0 * (R i - R (i + N)))
            + (p (R (i + N)) - p (R (i + N + 1)) - p' 0 * (R (i + N) - R (i + N + 1))) := by
        ring
      rw [e6]
      refine (h3.trans (add_le_add ih h2)).trans (le_of_eq ?_)
      ring
  have hRi0 : Tendsto (fun N => R (i + N)) atTop (𝓝 0) := hRlim.mono_right nhdsWithin_le_nhds
  have hchord : |p (R i) - p 0 - p' 0 * R i| ≤ 3 * Et * R i := by
    have hl : Tendsto (fun N => |p (R i) - p (R (i + N)) - p' 0 * (R i - R (i + N))|) atTop
        (𝓝 |p (R i) - p 0 - p' 0 * (R i - 0)|) :=
      ((tendsto_const_nhds.sub hplim).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hRi0))).abs
    have hr : Tendsto (fun N => 3 * Et * (R i - R (i + N))) atTop (𝓝 (3 * Et * (R i - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hRi0)
    have := le_of_tendsto_of_tendsto' hl hr hchordN
    simpa using this
  have hEt0 : 0 ≤ Et := (hE0 i hij).trans (hEl i le_rfl)
  have hfin : 3 * Et ≤ 3 * K * Z * Q * (1 + Lg) := by
    have := mul_le_mul_of_nonneg_left hetsum (show (0 : ℝ) ≤ 3 by norm_num)
    exact this.trans (le_of_eq (by ring))
  refine ⟨?_, ?_⟩
  · exact (hder i le_rfl).trans (by linarith only [hfin, hEt0])
  · have e7 : (p (R i) - p 0) / R i - p' 0 = (p (R i) - p 0 - p' 0 * R i) / R i := by
      rw [sub_div (p (R i) - p 0), mul_div_cancel_right₀ _ (hR0 i).ne']
    change |(p (R i) - p 0) / R i - p' 0| ≤ 3 * K * Z * Q * (1 + Lg)
    rw [e7, abs_div, abs_of_pos (hR0 i), div_le_iff₀ (hR0 i)]
    exact hchord.trans (mul_le_mul_of_nonneg_right hfin (hR0 i).le)

end ArwHyper.RunningMaxima

#print axioms ArwHyper.RunningMaxima.AlongNodesPiece_holds
