/-
The cut inputs are located (lines 557-563).

The actual input of a prefix at a cut gives the prefix the same left response as the whole
interval. The uniform estimate on the prefix, around the deterministic pair of the cut, and on
the whole interval show that the order of the responses is reversed at two extreme integers, so
the actual input lies between them. The same argument for suffixes locates the other input.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The mean responses at zero input lie between `0` and the length. -/
lemma P1_BoxesLocated_mean (𝓜 : Set Model) (hSol : SolAE 𝓜) (hZero : ZeroSol) {lam : Model} (hl : lam ∈ 𝓜)
    (n : ℕ) : 0 ≤ fmean lam n ∧ fmean lam n ≤ n ∧ 0 ≤ gmean lam n ∧ gmean lam n ≤ n := by
  have : IsProbabilityMeasure (lawLeft lam) := by unfold lawLeft; infer_instance
  have key : ∀ f : LineEnv → ℝ, (∀ᵐ ω ∂lawLeft lam, 0 ≤ f ω ∧ f ω ≤ n) →
      0 ≤ ∫ ω, f ω ∂lawLeft lam ∧ ∫ ω, f ω ∂lawLeft lam ≤ n := by
    intro f hf
    refine ⟨integral_nonneg_of_ae (hf.mono fun ω h => h.1), ?_⟩
    have h1 : ‖∫ ω, f ω ∂lawLeft lam‖ ≤ (n : ℝ) * (lawLeft lam).real Set.univ :=
      norm_integral_le_of_norm_le_const (hf.mono fun ω h => by
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have h : ∀ᵐ ω ∂lawLeft lam, (0 ≤ (respS 0 ω 0 n 0 0).1 ∧ (respS 0 ω 0 n 0 0).1 ≤ n) ∧
      (0 ≤ (respS 0 ω 0 n 0 0).2 ∧ (respS 0 ω 0 n 0 0).2 ≤ n) := by
    filter_upwards [(hSol lam hl).1] with ω hω
    obtain ⟨h1, h2, h3, -⟩ := hZero ω hω 0 n
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
  obtain ⟨a, b⟩ := key _ (h.mono fun ω h => h.1)
  obtain ⟨c, d⟩ := key _ (h.mono fun ω h => h.2)
  exact ⟨a, b, c, d⟩

/-- A part of comparable length has comparable units. -/
lemma P1_BoxesLocated_units {β A : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hA : 0 ≤ A)
    {K l N : ℕ} (hK : 1 ≤ K) (hlN : l ≤ N) (hNl : N ≤ K * l) :
    Qs β A l ≤ Qs β A N ∧ bigD (Qs β A) N ≤ 4 * (K : ℝ) ^ 2 * bigD (Qs β A) l := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlN' : (l : ℝ) ≤ N := by exact_mod_cast hlN
  have hNl' : (N : ℝ) ≤ K * l := by exact_mod_cast hNl
  have hQl : 0 ≤ Qs β A l := mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hlN' hβ0) hA, ?_⟩
  have h1 : Qs β A N ≤ K * Qs β A l := by
    have h2 : (N : ℝ) ^ β ≤ (K : ℝ) * (l : ℝ) ^ β := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hNl' hβ0).trans ?_
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact (Real.rpow_le_rpow_of_exponent_le hK1 hβ1).trans_eq (Real.rpow_one _)
    unfold Qs
    exact (mul_le_mul_of_nonneg_left h2 hA).trans_eq (by ring)
  have h3 : (N : ℝ) + 1 ≤ 4 * K * ((l : ℝ) + 1) := by
    have h4 : (K : ℝ) * l ≤ 4 * K * ((l : ℝ) + 1) := by
      have : (0 : ℝ) ≤ K * l := by positivity
      linarith
    have h5 : (1 : ℝ) ≤ 4 * K * ((l : ℝ) + 1) - K * l := by
      have : (0 : ℝ) ≤ K * l := by positivity
      linarith
    have h6 : (K : ℝ) * l + 1 ≤ 4 * K * ((l : ℝ) + 1) := by linarith
    linarith
  unfold bigD
  calc ((N : ℝ) + 1) * Qs β A N ≤ (4 * K * ((l : ℝ) + 1)) * (K * Qs β A l) :=
        mul_le_mul h3 h1 (mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by positivity)
    _ = 4 * (K : ℝ) ^ 2 * (((l : ℝ) + 1) * Qs β A l) := by ring

/-- The test at two extreme integers. `T` is the response of a part as a function of the input at
the cut, `z` is the actual input, `p` the deterministic value of the cut. -/
private lemma P1_BoxesLocated_test (T : ℤ → ℝ) (hT : Antitone T) (z : ℤ)
    (p W x y f U e q R : ℝ) (M N : ℕ) (hMN : M ≤ N) (hq : 1 ≤ q)
    (hx : |x| ≤ ((N : ℝ) + 1) * q) (hy : |y| ≤ ((N : ℝ) + 1) * q) (hU : |U| ≤ e)
    (hR : 2 * e ≤ R * q) (hR0 : 0 ≤ R) (hW : (R + 5) * (((N : ℝ) + 1) * q) ≤ W)
    (hz : T z = f + (x - y) / (N + 1) + U)
    (hv : ∀ v : ℤ, |(v : ℝ) - p| ≤ W → |T v - (f + (x - ((v : ℝ) - p)) / (M + 1))| ≤ e) :
    |(z : ℝ) - p| ≤ W := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hMN' : (M : ℝ) + 1 ≤ (N : ℝ) + 1 := by
    have : (M : ℝ) ≤ N := by exact_mod_cast hMN
    linarith
  set D : ℝ := ((N : ℝ) + 1) * q with hD
  have hD1 : 1 ≤ D := hq.trans (le_mul_of_one_le_left (zero_le_one.trans hq) (by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith))
  have he0 : 0 ≤ e := (abs_nonneg _).trans hU
  have h2 : ((N : ℝ) + 1) * (2 * e) ≤ R * D := by
    refine (mul_le_mul_of_nonneg_left hR hN1.le).trans_eq ?_
    rw [hD]; ring
  have hW1 : 1 ≤ W :=
    hD1.trans ((le_mul_of_one_le_left (zero_le_one.trans hD1) (by linarith)).trans hW)
  -- the affine term of the part dominates
  have hdom : ∀ s : ℝ, 2 * D + R * D < s → 2 * e + 2 * q < s / (M + 1) := by
    intro s hs
    rw [lt_div_iff₀ hM1]
    have h3 : (2 * e + 2 * q) * ((M : ℝ) + 1) ≤ (2 * e + 2 * q) * ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hMN' (by linarith)
    have h4 : (2 * e + 2 * q) * ((N : ℝ) + 1) = ((N : ℝ) + 1) * (2 * e) + 2 * D := by
      rw [hD]; ring
    linarith
  have haff : |(x - y) / (N + 1)| ≤ 2 * q := by
    rw [abs_div, abs_of_pos hN1, div_le_iff₀ hN1]
    have h1 := abs_sub x y
    have h3 : 2 * q * ((N : ℝ) + 1) = D + D := by rw [hD]; ring
    linarith
  have hWD : 2 * D + R * D < W - 1 - D := by
    have : (R + 5) * D = R * D + 5 * D := by ring
    linarith
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hU1, hU2⟩ := abs_le.1 hU
  obtain ⟨ha1, ha2⟩ := abs_le.1 haff
  rw [abs_le]
  constructor
  · by_contra hlt
    set v : ℤ := ⌈p - W⌉ with hvdef
    have hv1 : p - W ≤ v := Int.le_ceil _
    have hv2 : (v : ℝ) ≤ p - W + 1 := (Int.ceil_lt_add_one _).le
    have hzv : z ≤ v := by
      have : (z : ℝ) ≤ v := by linarith
      exact_mod_cast this
    have h1 := hT hzv
    have h5 := (abs_le.1 (hv v (abs_le.2 ⟨by linarith, by linarith⟩))).1
    have h6 := hdom (x - ((v : ℝ) - p)) (by linarith)
    have h7 : (x - ((v : ℝ) - p)) / (M + 1) + f - e ≤ T v := by linarith
    linarith
  · by_contra hlt
    set v : ℤ := ⌊p + W⌋ with hvdef
    have hv1 : (v : ℝ) ≤ p + W := Int.floor_le _
    have hv2 : p + W - 1 ≤ v := (Int.sub_one_lt_floor _).le
    have hzv : v ≤ z := by
      have : (v : ℝ) ≤ z := by linarith
      exact_mod_cast this
    have h1 := hT hzv
    have h5 := (abs_le.1 (hv v (abs_le.2 ⟨by linarith, by linarith⟩))).2
    have h6 := hdom (((v : ℝ) - p) - x) (by linarith)
    have h7 : (((v : ℝ) - p) - x) / (M + 1) = -((x - ((v : ℝ) - p)) / (M + 1)) := by
      rw [← neg_div, neg_sub]
    linarith

/-- The two errors on a box without a bad input. -/
private lemma P1_BoxesLocated_err {lam : Model} {thr r : ℝ} {n : ℕ} {p : ℝ × ℝ} {ω : LineEnv}
    (h : ω ∉ boxBad lam 0 n p r thr) (a c : ℤ) (ha : |(a : ℝ) - p.1| ≤ r)
    (hc : |(c : ℝ) - p.2| ≤ r) :
    |(respS 0 ω 0 n a c).1 - (fmean lam n + ((a : ℝ) - c) / (n + 1))| ≤ thr ∧
      |(respS 0 ω 0 n a c).2 - (gmean lam n + ((c : ℝ) - a) / (n + 1))| ≤ thr := by
  have h1 : errS lam ω 0 n a c ≤ thr := not_lt.1 fun h2 => h ⟨a, c, ha, hc, h2⟩
  unfold errS bigger residS at h1
  obtain ⟨h2, h3⟩ := max_le_iff.1 h1
  simp only [Prod.fst_sub, Prod.snd_sub] at h2 h3
  constructor
  · refine le_of_eq_of_le (congrArg _ ?_) h2; ring
  · refine le_of_eq_of_le (congrArg _ ?_) h3; ring

/-- A cut into `K` intervals: prefixes and suffixes have length at least `N / (2K)`. -/
private lemma P1_BoxesLocated_cut {N K i : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (hi : i < K) :
    1 ≤ cutAt N K (i + 1) ∧ cutAt N K (i + 1) ≤ N ∧ N ≤ 2 * K * cutAt N K (i + 1) ∧
      cutAt N K i ≤ N ∧ 1 ≤ N - cutAt N K i ∧ N ≤ 2 * K * (N - cutAt N K i) := by
  have hq : 2 ≤ N / K := (Nat.le_div_iff_mul_le hK).2 hN
  have hNq : N < K * (N / K + 1) := Nat.lt_mul_div_succ N hK
  have hNq' : N ≤ 2 * K * (N / K) := by
    have h1 : K * (N / K + 1) ≤ K * (2 * (N / K)) := Nat.mul_le_mul_left _ (by omega)
    have h2 : K * (2 * (N / K)) = 2 * K * (N / K) := by ring
    omega
  have h3 : N / K ≤ cutAt N K (i + 1) :=
    Nat.div_le_div_right (Nat.le_mul_of_pos_left N (Nat.succ_pos i))
  have h4 : cutAt N K (i + 1) ≤ N := by
    refine (Nat.div_le_div_right (Nat.mul_le_mul_right N (show i + 1 ≤ K by omega))).trans_eq ?_
    exact Nat.mul_div_cancel_left N hK
  have h5 : cutAt N K i + N / K ≤ N := by
    refine Nat.le_of_mul_le_mul_right (c := K) ?_ hK
    have h6 : cutAt N K i * K ≤ i * N := Nat.div_mul_le_self _ _
    have h7 : N / K * K ≤ N := Nat.div_mul_le_self _ _
    have h8 : (i + 1) * N ≤ K * N := Nat.mul_le_mul_right N (by omega)
    rw [add_mul, mul_comm N K]
    rw [add_mul, one_mul] at h8
    omega
  refine ⟨by omega, h4, hNq'.trans (Nat.mul_le_mul_left _ h3), by omega, by omega,
    hNq'.trans (Nat.mul_le_mul_left _ (by omega))⟩

set_option maxHeartbeats 400000 in
-- one long chain of estimates
theorem P1_BoxesLocated_holds (𝓜 : Set Model) : P1_BoxesLocated 𝓜 := by
  intro hSol _ hZero hTr hMono hRes hUni lam hl β hβ hβ1
  obtain ⟨C1, hC1, hU⟩ := hUni lam hl β hβ hβ1
  set C : ℝ := 2 + 32 * C1 + 4 * C1 * |Real.log (72 * C1)| with hCdef
  have hC2 : 2 ≤ C := by
    have h1 : 0 ≤ 4 * C1 * |Real.log (72 * C1)| := by positivity
    linarith
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC0, fun K hK => ?_⟩
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by linarith
  set B : ℝ := 16 * C * (K : ℝ) ^ 5 with hBdef
  have hK5 : (K : ℝ) ≤ (K : ℝ) ^ 5 := le_self_pow₀ hK1 (by norm_num)
  have hBK : 16 * (K : ℝ) ≤ B := by
    have h1 : 16 * 1 * (K : ℝ) ≤ 16 * C * (K : ℝ) ^ 5 :=
      mul_le_mul (by linarith) hK5 (by positivity) (by positivity)
    linarith
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨A1, -, hUA⟩ := hU B hB1
  refine ⟨max A1 1, 2 * K, fun A hA N hN hrec t ht => ?_⟩
  have hA1 : 1 ≤ A := (le_max_right _ _).trans hA
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hIH : IndHyp lam β A N := hrec.1
  have hβ0 : 0 ≤ β := by linarith
  have hK0 : 0 < K := by omega
  have hN1 : 1 ≤ N := by omega
  set t' : ℝ := t + Real.log (3 * K) with ht'def
  have hlog3 : 0 ≤ Real.log (3 * K) := Real.log_nonneg (by linarith)
  have htt : t ≤ t' := by linarith
  have ht' : 1 ≤ t' := ht.trans htt
  set L : ℝ := t' + Real.log (2 + B) with hLdef
  have hlogB : 0 ≤ Real.log (2 + B) := Real.log_nonneg (by linarith)
  have hL0 : 0 ≤ L := by linarith
  set Q : ℝ := Qs β A N with hQdef
  have hQ1 : 1 ≤ Q :=
    one_le_mul_of_one_le_of_one_le hA1 (Real.one_le_rpow (by exact_mod_cast hN1) hβ0)
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ1
  set D : ℝ := bigD (Qs β A) N with hD
  have hDN : D = ((N : ℝ) + 1) * Q := rfl
  have hD1 : 1 ≤ D := hQ1.trans (le_mul_of_one_le_left hQ0 (by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith))
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  set W : ℝ := C * (K : ℝ) ^ 3 * t * D with hWdef
  set R : ℝ := C * (K : ℝ) ^ 3 * t - 5 with hRdef
  -- the constants
  have hK3 : 8 ≤ (K : ℝ) ^ 3 * t := by
    have h1 : (2 : ℝ) ^ 3 ≤ (K : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hK2 3
    have h2 := le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hK1) 3) ht
    linarith
  have hRL : 2 * (C1 * L) ≤ R := by
    set Y : ℝ := (K : ℝ) ^ 3 * t with hY
    have htY : t ≤ Y := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hK1)
    have hKY : (K : ℝ) ≤ Y :=
      (le_self_pow₀ hK1 (by norm_num : (3 : ℕ) ≠ 0)).trans
        (le_mul_of_one_le_right (by positivity) ht)
    have hl18 : 0 ≤ Real.log (18 * C) := Real.log_nonneg (by linarith)
    have h1 : Real.log (3 * K) ≤ 3 * K := by
      have := Real.log_le_sub_one_of_pos (x := 3 * (K : ℝ)) (by positivity)
      linarith
    have h2 : Real.log (2 + B) ≤ Real.log (18 * C) + 5 * K := by
      have h3 : 2 + B ≤ 18 * C * (K : ℝ) ^ 5 := by
        have h4 : (1 : ℝ) ≤ (K : ℝ) ^ 5 := one_le_pow₀ hK1
        have h5 : 1 * 1 ≤ C * (K : ℝ) ^ 5 := mul_le_mul (by linarith) h4 zero_le_one hC0.le
        linarith
      refine (Real.log_le_log (by linarith) h3).trans ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have := Real.log_le_sub_one_of_pos (x := (K : ℝ)) (by positivity)
      push_cast
      linarith
    have h6 : L ≤ (9 + Real.log (18 * C)) * Y := by
      have h7 := le_mul_of_one_le_right hl18 (show 1 ≤ Y by linarith)
      linarith
    have h8 : Real.log (18 * C) ≤ C / (4 * C1) + Real.log (72 * C1) - 1 := by
      have h := Real.log_le_sub_one_of_pos (x := 18 * C / (72 * C1)) (by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      have h9 : 18 * C / (72 * C1) = C / (4 * C1) := by ring
      linarith
    have h10 : 2 * C1 * (9 + Real.log (18 * C)) + 5 / 8 ≤ C := by
      have h11 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2 * C1 by positivity)
      have h12 : 2 * C1 * (C / (4 * C1)) = C / 2 := by field_simp; ring
      have h13 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (72 * C1)))
        (show 0 ≤ 4 * C1 by positivity)
      have h14 : 0 ≤ 4 * C1 * |Real.log (72 * C1)| := by positivity
      have h11' : 2 * C1 * Real.log (18 * C) ≤
          2 * C1 * (C / (4 * C1)) + 2 * C1 * Real.log (72 * C1) - 2 * C1 :=
        h11.trans_eq (by ring)
      rw [h12] at h11'
      linarith
    have h15 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * C1 by positivity)
    have h16 := mul_le_mul_of_nonneg_right h10 (show 0 ≤ Y by linarith)
    have h17 : R = C * Y - 5 := by rw [hRdef, hY]; ring
    linarith
  have hR0 : 0 ≤ R := (by positivity : 0 ≤ 2 * (C1 * L)).trans hRL
  have hWR : (R + 5) * D = W := by rw [hRdef, hWdef]; ring
  have hDW : D ≤ W := by
    rw [← hWR]; exact le_mul_of_one_le_left hD0 (by linarith)
  have hRQ : 2 * (C1 * L * Q) ≤ R * Q := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hRL hQ0
  -- the events
  set box : ℕ → ℝ × ℝ → Set LineEnv := fun n p =>
    boxBad lam 0 n p (B * t' * bigD (Qs β A) n) (C1 * L * Qs β A n) with hbox
  have hboxμ : ∀ (n : ℕ) (p : ℝ × ℝ), 1 ≤ n → n ≤ N →
      |p.1| ≤ B * ((n : ℝ) ^ 2 + t' * bigD (Qs β A) n) →
      |p.2| ≤ B * ((n : ℝ) ^ 2 + t' * bigD (Qs β A) n) →
      lawLeft lam (box n p) ≤ ENNReal.ofReal (Real.exp (-t')) :=
    fun n p hn hnN h1 h2 => hUA A ((le_max_left _ _).trans hA) N hIH n hn hnN t' p ht' h1 h2
  set p1 : ℕ → ℝ := fun i => (centre lam N K i).1 with hp1
  set p2 : ℕ → ℝ := fun i => (centre lam N K i).2 with hp2
  set E : Set LineEnv := box N 0 ∪ ⋃ i ∈ Finset.range K,
    (box (cutAt N K (i + 1)) (0, p2 i) ∪
      moveSites (cutAt N K i : ℤ) ⁻¹' box (N - cutAt N K i) (p1 i, 0)) with hE
  -- the centres are small
  have hcentre : ∀ (n : ℕ) (d : ℝ), 1 ≤ n → N ≤ 2 * K * n → |d| ≤ N →
      |((n : ℝ) + 1) * d| ≤ B * ((n : ℝ) ^ 2 + t' * bigD (Qs β A) n) := by
    intro n d hn hNn hd
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hNn' : (N : ℝ) ≤ 2 * K * n := by exact_mod_cast hNn
    have hDn : 0 ≤ bigD (Qs β A) n :=
      mul_nonneg (by positivity) (mul_nonneg hA0 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have h1 : ((n : ℝ) + 1) * |d| ≤ (2 * n) * (2 * K * n) :=
      mul_le_mul (by linarith) (hd.trans hNn') (abs_nonneg _) (by positivity)
    have h2 : (2 * (n : ℝ)) * (2 * K * n) = 4 * K * (n : ℝ) ^ 2 := by ring
    have h3 : 4 * (K : ℝ) * (n : ℝ) ^ 2 ≤ B * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h4 : 0 ≤ B * (t' * bigD (Qs β A) n) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) hDn)
    rw [mul_add]
    linarith
  have hdiff : ∀ (x y : ℝ), 0 ≤ x → x ≤ N → 0 ≤ y → y ≤ N → |x - y| ≤ N := by
    intro x y h1 h2 h3 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hmean := P1_BoxesLocated_mean 𝓜 hSol hZero hl
  -- the units of a part
  have hpart : ∀ n : ℕ, n ≤ N → N ≤ 2 * K * n → Qs β A n ≤ Q ∧ W ≤ B * t' * bigD (Qs β A) n := by
    intro n hnN hNn
    obtain ⟨h1, h2⟩ := P1_BoxesLocated_units (β := β) (A := A) hβ0 hβ1.le hA0
      (K := 2 * K) (by omega) hnN hNn
    refine ⟨h1, ?_⟩
    have hDn : 0 ≤ bigD (Qs β A) n :=
      mul_nonneg (by positivity) (mul_nonneg hA0 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have h3 : W ≤ C * (K : ℝ) ^ 3 * t' * (4 * ((2 * K : ℕ) : ℝ) ^ 2 * bigD (Qs β A) n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left htt (by positivity)) h2 hD0 (by positivity)
    refine h3.trans_eq ?_
    rw [hBdef]; push_cast; ring
  -- outside the events the cut inputs are located
  have hsub : ∀ᵐ ω ∂lawLeft lam, ω ∈ {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ D ∧ |(c : ℝ)| ≤ D ∧ ∃ i < K,
      W < bigger (((cutR 0 ω 0 N a c (cutAt N K i) : ℝ),
        (cutL 0 ω 0 N a c (cutAt N K (i + 1)) : ℝ)) - centre lam N K i)} → ω ∈ E := by
    filter_upwards [(hSol lam hl).1] with ω hω
    rintro ⟨a, c, ha, hc, i, hi, hbad⟩
    by_contra hgood
    rw [hE, Set.mem_union, not_or, Set.mem_iUnion₂] at hgood
    obtain ⟨hfull, hparts⟩ := hgood
    have hpre : ω ∉ box (cutAt N K (i + 1)) (0, p2 i) := fun h =>
      hparts ⟨i, Finset.mem_range.2 hi, Or.inl h⟩
    have hsuf : ω ∉ moveSites (cutAt N K i : ℤ) ⁻¹' box (N - cutAt N K i) (p1 i, 0) := fun h =>
      hparts ⟨i, Finset.mem_range.2 hi, Or.inr h⟩
    obtain ⟨hl1, hlN, hNl, hsN, hm1, hNm⟩ := P1_BoxesLocated_cut hK0 hN hi
    have hbig : ∀ x : ℝ, |x| ≤ D → |x - 0| ≤ B * t' * D := fun x hx => by
      rw [sub_zero]
      exact hx.trans (le_mul_of_one_le_left hD0 (one_le_mul_of_one_le_of_one_le hB1 ht'))
    obtain ⟨hF, hG⟩ := P1_BoxesLocated_err hfull a c (hbig _ ha) (hbig _ hc)
    have hN0 : 0 < N := hN1
    have hout1 : ∀ (u : ℤ) (n : ℕ) (x y : ℤ), 0 < n →
        cutL 0 ω u n x y 0 = (outS 0 ω u n x y).1 := by
      intro u n x y hn
      unfold cutL outS
      rw [dite_eq_left hn, dite_eq_left hn]
      simp
    have hout2 : ∀ (u : ℤ) (n : ℕ) (x y : ℤ), 0 < n →
        cutR 0 ω u n x y n = (outS 0 ω u n x y).2 := by
      intro u n x y hn
      unfold cutR outS
      rw [ite_eq_right hn.ne', dite_eq_left (by omega : n - 1 < n), dite_eq_left hn]
    -- the prefix
    set l : ℕ := cutAt N K (i + 1) with hldef
    have hz : |(cutL 0 ω 0 N a c l : ℝ) - p2 i| ≤ W := by
      obtain ⟨hQl, hWl⟩ := hpart l hlN hNl
      refine P1_BoxesLocated_test (fun v => (respS 0 ω 0 l a v).1) ?_ (cutL 0 ω 0 N a c l)
        (p2 i) W a c (fmean lam N)
        ((respS 0 ω 0 N a c).1 - (fmean lam N + ((a : ℝ) - c) / (N + 1)))
        (C1 * L * Q) Q R l N hlN hQ1 ha hc hF hRQ hR0 hWR.le ?_ ?_
      · intro v v' hvv
        have h1 := (hMono ω hω 0 0 l a a v v' le_rfl hvv 0 (Nat.zero_le _)).2
        rw [hout1 _ _ _ _ hl1, hout1 _ _ _ _ hl1] at h1
        unfold respS
        dsimp only
        exact_mod_cast sub_le_sub_left h1 a
      · have h1 := hRes ω hω 0 0 N a c 0 l (Nat.zero_le _) hlN
        have h2 : cutR 0 ω 0 N a c 0 = a := ite_eq_left rfl
        rw [h2, hout1 _ _ _ _ hN0, Nat.sub_zero, Nat.cast_zero, add_zero] at h1
        have h3 := congrArg Prod.fst h1
        dsimp only at h3 ⊢
        have h4 : (respS 0 ω 0 l a (cutL 0 ω 0 N a c l)).1 = (respS 0 ω 0 N a c).1 := by
          unfold respS
          dsimp only
          rw [h3]
        rw [h4]; ring
      · intro v hv
        have hcen : p2 i = ((l : ℝ) + 1) * (fmean lam l - fmean lam N) := rfl
        have hpre' : ω ∉ boxBad lam 0 l (0, p2 i)
            (B * t' * bigD (Qs β A) l) (C1 * L * Qs β A l) := hpre
        have ha' : |(a : ℝ) - (((0 : ℝ), p2 i) : ℝ × ℝ).1| ≤ B * t' * bigD (Qs β A) l := by
          simp only [sub_zero]
          exact ha.trans (hDW.trans hWl)
        have h1 := (P1_BoxesLocated_err (p := (0, p2 i)) hpre' a v ha' (hv.trans hWl)).1
        have h2 : fmean lam l + ((a : ℝ) - v) / (l + 1)
            = fmean lam N + ((a : ℝ) - ((v : ℝ) - p2 i)) / (l + 1) := by
          rw [hcen]
          have : (l : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hQl (mul_nonneg hC1.le hL0))
    -- the suffix
    set s : ℕ := cutAt N K i with hsdef
    set m : ℕ := N - s with hmdef
    have hw : |(cutR 0 ω 0 N a c s : ℝ) - p1 i| ≤ W := by
      have hmN : m ≤ N := Nat.sub_le _ _
      obtain ⟨hQm, hWm⟩ := hpart m hmN hNm
      have htr : ∀ x y : ℤ, respS 0 ω (s : ℤ) m x y = respS 0 (moveSites (s : ℤ) ω) 0 m x y := by
        intro x y
        have h := hTr.2 0 ω (s : ℤ) m x y
        unfold respS
        rw [h]
        rfl
      refine P1_BoxesLocated_test (fun v => (respS 0 ω (s : ℤ) m v c).2) ?_
        (cutR 0 ω 0 N a c s) (p1 i) W c a (gmean lam N)
        ((respS 0 ω 0 N a c).2 - (gmean lam N + ((c : ℝ) - a) / (N + 1)))
        (C1 * L * Q) Q R m N hmN hQ1 hc ha hG hRQ hR0 hWR.le ?_ ?_
      · intro v v' hvv
        have h1 := (hMono ω hω 0 s m v v' c c hvv le_rfl m le_rfl).1
        rw [hout2 _ _ _ _ hm1, hout2 _ _ _ _ hm1] at h1
        unfold respS
        dsimp only
        exact_mod_cast sub_le_sub_left h1 c
      · have h1 := hRes ω hω 0 0 N a c s N hsN le_rfl
        have h2 : cutL 0 ω 0 N a c N = c := dite_eq_right (lt_irrefl N)
        rw [h2, hout2 _ _ _ _ hN0, zero_add] at h1
        have h3 := congrArg Prod.snd h1
        dsimp only at h3 ⊢
        have h4 : (respS 0 ω (s : ℤ) m (cutR 0 ω 0 N a c s) c).2 = (respS 0 ω 0 N a c).2 := by
          unfold respS
          dsimp only
          rw [h3]
        rw [h4]; ring
      · intro v hv
        have hcen : p1 i = ((m : ℝ) + 1) * (gmean lam m - gmean lam N) := rfl
        have hsuf' : moveSites (s : ℤ) ω ∉ boxBad lam 0 m (p1 i, 0)
            (B * t' * bigD (Qs β A) m) (C1 * L * Qs β A m) := hsuf
        have hc' : |(c : ℝ) - ((p1 i, (0 : ℝ)) : ℝ × ℝ).2| ≤ B * t' * bigD (Qs β A) m := by
          simp only [sub_zero]
          exact hc.trans (hDW.trans hWm)
        have h1 := (P1_BoxesLocated_err (p := (p1 i, 0)) hsuf' v c (hv.trans hWm) hc').2
        rw [← htr] at h1
        have h2 : gmean lam m + ((c : ℝ) - v) / (m + 1)
            = gmean lam N + ((c : ℝ) - ((v : ℝ) - p1 i)) / (m + 1) := by
          rw [hcen]
          have : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hQm (mul_nonneg hC1.le hL0))
    exact absurd hbad (not_lt.2 (max_le hw hz))
  -- the union bound
  have hpiece : ∀ i ∈ Finset.range K, lawLeft lam (box (cutAt N K (i + 1)) (0, p2 i) ∪
      moveSites (cutAt N K i : ℤ) ⁻¹' box (N - cutAt N K i) (p1 i, 0))
        ≤ ENNReal.ofReal (2 * Real.exp (-t')) := by
    intro i hi
    obtain ⟨hl1, hlN, hNl, hsN, hm1, hNm⟩ :=
      P1_BoxesLocated_cut hK0 hN (Finset.mem_range.1 hi)
    have hzero : ∀ n : ℕ, |(0 : ℝ)| ≤ B * ((n : ℝ) ^ 2 + t' * bigD (Qs β A) n) := by
      intro n
      rw [abs_zero]
      have hDn : 0 ≤ bigD (Qs β A) n :=
        mul_nonneg (by positivity) (mul_nonneg hA0 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      exact mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hDn))
    have hpre := hboxμ (cutAt N K (i + 1)) (0, p2 i) hl1 hlN (hzero _)
      (hcentre _ _ hl1 hNl (hdiff _ _ (hmean _).1
        ((hmean _).2.1.trans (by exact_mod_cast hlN)) (hmean N).1 (hmean N).2.1))
    have hsuf := hboxμ (N - cutAt N K i) (p1 i, 0) hm1 (Nat.sub_le _ _)
      (hcentre _ _ hm1 hNm (hdiff _ _ (hmean _).2.2.1
        ((hmean _).2.2.2.trans (by exact_mod_cast Nat.sub_le _ _)) (hmean N).2.2.1
        (hmean N).2.2.2)) (hzero _)
    have hmp := hTr.1 lam hl (cutAt N K i : ℤ)
    have hsuf' : lawLeft lam (moveSites (cutAt N K i : ℤ) ⁻¹' box (N - cutAt N K i) (p1 i, 0))
        ≤ ENNReal.ofReal (Real.exp (-t')) := by
      refine le_trans ?_ hsuf
      refine (Measure.le_map_apply hmp.measurable.aemeasurable _).trans_eq ?_
      rw [hmp.map_eq]
    refine (measure_union_le _ _).trans ((add_le_add hpre hsuf').trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
  have hfull : lawLeft lam (box N 0) ≤ ENNReal.ofReal (Real.exp (-t')) := by
    have h0 : |(0 : ℝ)| ≤ B * ((N : ℝ) ^ 2 + t' * D) := by
      rw [abs_zero]
      exact mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hD0))
    exact hboxμ N 0 hN1 le_rfl h0 h0
  have hsum : lawLeft lam E ≤ ENNReal.ofReal (Real.exp (-t)) := by
    refine (measure_union_le _ _).trans ((add_le_add hfull
      ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hpiece))).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (-t') = Real.exp (-t) / (3 * K) := by
      rw [ht'def, neg_add, Real.exp_add, Real.exp_neg (Real.log _),
        Real.exp_log (by positivity), div_eq_mul_inv]
    have h2 : Real.exp (-t') * (3 * K) = Real.exp (-t) := by
      rw [h1, div_mul_cancel₀]; positivity
    have h3 := mul_le_mul_of_nonneg_left (show 2 * (K : ℝ) + 1 ≤ 3 * K by linarith)
      (Real.exp_pos (-t')).le
    linarith
  exact (measure_mono_ae hsub).trans hsum

end ArwHyper
