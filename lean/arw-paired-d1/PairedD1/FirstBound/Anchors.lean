/-
Activated random walk in dimension one: the anchors of the induction step (lines 517-521).

A grid of at most `441 θ^(-4)` deterministic centres of mesh about `θ² t D_n / 4` is moved to
the origin by the shift identity. At each centre the left input is the centre itself and the
right input is the random one that the shift produces.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The error at zero input is measurable. -/
private lemma P1_Anchors_meas (hmeas : OutMeas) (lam : Model) (n : ℕ) :
    Measurable fun ω => errS lam ω 0 n 0 0 := by
  have h : Measurable fun ω => respS 0 ω 0 n 0 0 := (hmeas 0 0 n 0 0).2.2
  unfold errS bigger residS
  have h1 := (h.fst.sub_const ((((0 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) / ((n : ℝ) + 1))).sub_const
    (fmean lam n)
  have h2 := (h.snd.sub_const ((((0 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) / ((n : ℝ) + 1))).sub_const
    (gmean lam n)
  exact (continuous_abs.measurable.comp h1).max (continuous_abs.measurable.comp h2)

/-- Markov's inequality for the exponential moment of the induction hypothesis. -/
private lemma P1_Anchors_markov (hmeas : OutMeas) (lam : Model) (n : ℕ) (Q u : ℝ) (hQ : 0 < Q)
    (hmom : momS lam n Q ≤ 2) :
    lawLeft lam {ω | Q * u < errS lam ω 0 n 0 0} ≤ ENNReal.ofReal (2 * Real.exp (-u)) := by
  have hf : Measurable fun ω => ENNReal.ofReal (Real.exp (errS lam ω 0 n 0 0 / Q)) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((P1_Anchors_meas hmeas lam n).div_const Q))
  have he : ENNReal.ofReal (Real.exp u) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos u)).ne'
  have hsub : {ω | Q * u < errS lam ω 0 n 0 0}
      ⊆ {ω | ENNReal.ofReal (Real.exp u)
          ≤ ENNReal.ofReal (Real.exp (errS lam ω 0 n 0 0 / Q))} := by
    intro ω hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [le_div_iff₀ hQ, mul_comm]
    exact le_of_lt hω
  refine (measure_mono hsub).trans
    ((meas_ge_le_lintegral_div hf.aemeasurable he ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right hmom _).trans_eq ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (Real.exp_pos u),
    ENNReal.ofReal_ofNat]

/-- The shift identity at zero input and zero source: the error at the moved input pair is at
most the error at zero in the other copy, plus the miss of the right input divided by `n + 1`. -/
private lemma P1_Anchors_err (hid : ShiftId) (lam : Model) (ω : LineEnv) (hω : GoodEnv ω)
    (n : ℕ) (a j : ℤ) :
    errS lam ω 0 n a (dlt 0 0 0 (a + j) j ω n)
      ≤ errS lam (shiftEnv 0 0 0 n (a + j) j ω) 0 n 0 0
        + |(dlt 0 0 0 (a + j) j ω n : ℝ) - (traj 0 0 0 (a + j) j n : ℝ)| / ((n : ℝ) + 1) := by
  have h := (hid ω hω 0 0 0 n (a + j) j).2 0 0
  have h1 : (0 : ℤ) + (a + j) - j = a := by ring
  have h2 : fluxAt 0 0 0 j n = j := by simp [fluxAt]
  have h3 : traj 0 0 0 (a + j) j n = a + j + n * j := by simp [traj, fluxAt]
  rw [h1, zero_add, h2] at h
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set c : ℤ := dlt 0 0 0 (a + j) j ω n with hc
  set W := shiftEnv 0 0 0 n (a + j) j ω with hW
  set e : ℝ := ((c : ℝ) - (traj 0 0 0 (a + j) j n : ℝ)) / ((n : ℝ) + 1) with he
  have he' : |(c : ℝ) - (traj 0 0 0 (a + j) j n : ℝ)| / ((n : ℝ) + 1) = |e| := by
    rw [he, abs_div, abs_of_pos hn]
  rw [he']
  have hF : (residS 0 ω 0 n a c).1 - fmean lam n
      = ((residS 0 W 0 n 0 0).1 - fmean lam n) + e := by
    simp only [residS, h, Prod.fst_add, he, h3]
    push_cast
    field_simp
    ring
  have hG : (residS 0 ω 0 n a c).2 - gmean lam n
      = ((residS 0 W 0 n 0 0).2 - gmean lam n) - e := by
    simp only [residS, h, Prod.snd_add, he, h3]
    push_cast
    field_simp
    ring
  unfold errS bigger
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [hF, hG]
  refine max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) le_rfl)) ?_
  exact (abs_sub _ _).trans (add_le_add (le_max_right _ _) le_rfl)

set_option maxHeartbeats 1000000 in
theorem P1_Anchors_holds (𝓜 : Set Model) : P1_Anchors 𝓜 := by
  intro hsol hpin hmeas _hzero hid hlaw htail lam hlam β hβ hβ1
  obtain ⟨Cs, hCs, htail⟩ := htail
  refine ⟨17, by norm_num, ?_⟩
  intro θ hθ hθ1
  set L : ℝ := Real.log (2 / θ) with hL
  have h2θ : 1 ≤ 2 / θ := by rw [le_div_iff₀ hθ]; linarith
  have hL0 : 0 ≤ L := Real.log_nonneg h2θ
  set S : ℝ := 1 + 16 * L with hS
  have hS0 : 0 < S := by rw [hS]; linarith
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hθ21 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1.le
  refine ⟨max 1 (max (16 / θ ^ 2) (max (32 * Cs * S / θ ^ 2) (10240 * Cs ^ 2 * S / θ ^ 4))),
    le_max_left _ _, ?_⟩
  intro A hA N n hind hn hnN t ht
  simp only [max_le_iff] at hA
  obtain ⟨hA1, hA16, hA32, hA10⟩ := hA
  have ht0 : 0 < t := by linarith
  have hA0 : 0 < A := by linarith
  have hβ0 : 0 < β := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set Q : ℝ := Qs β A n with hQ
  have hQA : A ≤ Q := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβ0.le
    calc A = A * 1 := (mul_one A).symm
      _ ≤ Q := mul_le_mul_of_nonneg_left h1 hA0.le
  have hQ1 : 1 ≤ Q := hA1.trans hQA
  have hQ0 : 0 < Q := by linarith
  set D : ℝ := bigD (Qs β A) n with hD
  have hDQ : D = ((n : ℝ) + 1) * Q := rfl
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hD0 : 0 < D := by rw [hDQ]; positivity
  have hnD : (n : ℝ) + 1 ≤ D := by
    rw [hDQ]; exact le_mul_of_one_le_right hn0.le hQ1
  set w : ℝ := θ ^ 2 * t * D with hw
  have hw0 : 0 < w := by positivity
  have h16 : 16 ≤ θ ^ 2 * Q := by
    have h1 := (div_le_iff₀ hθ2).1 (hA16.trans hQA)
    linarith
  have hw16 : 16 ≤ w := by
    have h1 : Q ≤ D := by
      rw [hDQ]; exact le_mul_of_one_le_left hQ0.le (by linarith)
    have h2 : Q ≤ t * D := h1.trans (le_mul_of_one_le_left hD0.le ht)
    calc (16 : ℝ) ≤ θ ^ 2 * Q := h16
      _ ≤ θ ^ 2 * (t * D) := mul_le_mul_of_nonneg_left h2 hθ2.le
      _ = w := by rw [hw]; ring
  -- the mesh
  set m : ℤ := ⌊w / 4⌋ with hm
  have hm_le : (m : ℝ) ≤ w / 4 := Int.floor_le _
  have hm_ge : 3 * w / 16 ≤ (m : ℝ) := by
    have h1 := Int.sub_one_lt_floor (w / 4)
    rw [← hm] at h1
    linarith
  have hm0R : (0 : ℝ) < (m : ℝ) := by linarith
  have hm0 : 0 < m := by exact_mod_cast hm0R
  set K : ℤ := ⌈9 / θ ^ 2⌉ with hK
  have hK_ge : 9 / θ ^ 2 ≤ (K : ℝ) := Int.le_ceil _
  have hK_lt : (K : ℝ) < 9 / θ ^ 2 + 1 := Int.ceil_lt_add_one _
  have h9 : 9 ≤ 9 / θ ^ 2 := by
    rw [le_div_iff₀ hθ2]; linarith
  have hK0 : 0 ≤ K := by
    have h1 : (0 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast h1
  set t' : ℝ := t + Real.log (3969 / θ ^ 4) with ht'
  have hlog : 0 ≤ Real.log (3969 / θ ^ 4) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have h1 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ.le hθ1.le
    linarith
  have hlogL : Real.log (3969 / θ ^ 4) ≤ 16 * L := by
    have h1 : 3969 / θ ^ 4 ≤ (2 / θ) ^ 16 := by
      have h2 : (3969 : ℝ) / θ ^ 4 ≤ 2 ^ 12 / θ ^ 4 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have h3 : (2 : ℝ) ^ 12 / θ ^ 4 ≤ (2 / θ) ^ 12 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_of_le_one hθ.le hθ1.le (by norm_num))
      exact h2.trans (h3.trans (pow_le_pow_right₀ h2θ (by norm_num)))
    have h4 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, ← hL] at h4
    exact_mod_cast h4
  have htt' : t ≤ t' := by rw [ht']; linarith
  have ht'1 : 1 ≤ t' := ht.trans htt'
  have ht'0 : 0 < t' := by linarith
  have ht'S : t' ≤ t * S := by
    have h1 : 16 * L ≤ t * (16 * L) := le_mul_of_one_le_left (by linarith) ht
    rw [ht', hS]; nlinarith
  set V : ℝ := 10 * (t * D) with hV
  -- the miss of the right input allowed by the shift tail
  have hmiss : Cs * (Real.sqrt ((n : ℝ) * t' * V) + (n : ℝ) * t') ≤ w / 16 := by
    have h1 : Real.sqrt ((n : ℝ) * t' * V)
        ≤ ((n : ℝ) + 1) * t * Real.sqrt (10 * S * Q) := by
      have h2 : (n : ℝ) * t' * V ≤ (((n : ℝ) + 1) * t) ^ 2 * (10 * S * Q) := by
        calc (n : ℝ) * t' * V ≤ ((n : ℝ) + 1) * (t * S) * V :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (by linarith) ht'S ht'0.le hn0.le) (by rw [hV]; positivity)
          _ = (((n : ℝ) + 1) * t) ^ 2 * (10 * S * Q) := by rw [hV, hDQ]; ring
      refine (Real.sqrt_le_sqrt h2).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h3 : (n : ℝ) * t' ≤ ((n : ℝ) + 1) * t * S := by
      rw [mul_assoc]
      exact mul_le_mul (by linarith) ht'S ht'0.le hn0.le
    have h4 : Cs * S ≤ θ ^ 2 * Q / 32 := by
      have h5 := (div_le_iff₀ hθ2).1 (hA32.trans hQA)
      linarith
    have h6 : Cs * Real.sqrt (10 * S * Q) ≤ θ ^ 2 * Q / 32 := by
      have h7 : Real.sqrt (10 * S * Q) ≤ θ ^ 2 * Q / (32 * Cs) := by
        rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
        have h8 := (div_le_iff₀ (by positivity : (0 : ℝ) < θ ^ 4)).1 (hA10.trans hQA)
        have h9' := mul_le_mul_of_nonneg_right h8 hQ0.le
        nlinarith
      calc Cs * Real.sqrt (10 * S * Q) ≤ Cs * (θ ^ 2 * Q / (32 * Cs)) :=
            mul_le_mul_of_nonneg_left h7 hCs.le
        _ = θ ^ 2 * Q / 32 := by field_simp
    have h10 : Cs * (Real.sqrt ((n : ℝ) * t' * V) + (n : ℝ) * t')
        ≤ ((n : ℝ) + 1) * t * (Cs * Real.sqrt (10 * S * Q) + Cs * S) := by
      have h11 := mul_le_mul_of_nonneg_left (add_le_add h1 h3) hCs.le
      nlinarith
    have h12 : ((n : ℝ) + 1) * t * (Cs * Real.sqrt (10 * S * Q) + Cs * S)
        ≤ ((n : ℝ) + 1) * t * (θ ^ 2 * Q / 16) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine h10.trans (h12.trans_eq ?_)
    rw [hw, hDQ]; ring
  -- the centres
  set j : ℤ × ℤ → ℤ := fun k => round (((m * k.2 : ℤ) - (m * k.1 : ℤ) : ℝ) / ((n : ℝ) + 1))
    with hj
  set d : ℤ × ℤ → ℤ := fun k => m * k.1 + j k with hd
  set G : Finset (ℤ × ℤ) := Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K with hG
  set E : Set LineEnv := {ω | Q * (t' + Real.log 2) < errS lam ω 0 n 0 0} with hE
  set Bs : ℤ × ℤ → Set LineEnv := fun k => {ω | ∃ i ≤ n,
    Cs * (Real.sqrt ((n : ℝ) * t' * V) + (n : ℝ) * t')
      < |(dlt 0 0 0 (d k) (j k) ω i : ℝ) - traj 0 0 0 (d k) (j k) i|} with hBs
  set Be : ℤ × ℤ → Set LineEnv := fun k => shiftEnv 0 0 0 n (d k) (j k) ⁻¹' E with hBe
  have hmk : ∀ k : ℤ, k ∈ Finset.Icc (-K) K → |((m * k : ℤ) : ℝ)| ≤ 3 * (t * D) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    have h3 : |(k : ℝ)| ≤ (K : ℝ) := by
      exact_mod_cast abs_le.2 ⟨h1, h2⟩
    rw [Int.cast_mul, abs_mul, abs_of_pos hm0R]
    have h4 : |(k : ℝ)| ≤ 10 / θ ^ 2 := by
      have h5 : 9 / θ ^ 2 + 1 ≤ 10 / θ ^ 2 := by
        have h6 : (1 : ℝ) ≤ 1 / θ ^ 2 := by rw [le_div_iff₀ hθ2]; linarith
        have h7 : 10 / θ ^ 2 = 9 / θ ^ 2 + 1 / θ ^ 2 := by ring
        linarith
      linarith
    calc (m : ℝ) * |(k : ℝ)| ≤ (w / 4) * (10 / θ ^ 2) :=
          mul_le_mul hm_le h4 (abs_nonneg _) (by positivity)
      _ = 5 / 2 * (t * D) := by rw [hw]; field_simp; ring
      _ ≤ 3 * (t * D) := by
          have h8 : 0 ≤ t * D := by positivity
          linarith
  have htraj : ∀ k ∈ G, ∀ i ≤ n, |(traj 0 0 0 (d k) (j k) i : ℝ)| ≤ V := by
    intro k hk i hi
    obtain ⟨hk1, hk2⟩ := Finset.mem_product.1 hk
    have h1 : traj 0 0 0 (d k) (j k) i = m * k.1 + ((i : ℤ) + 1) * j k := by
      simp [traj, fluxAt, hd]; ring
    have h2 := abs_sub_round (((m * k.2 : ℤ) - (m * k.1 : ℤ) : ℝ) / ((n : ℝ) + 1))
    have h3 : ((n : ℝ) + 1) * |(j k : ℝ)|
        ≤ |((m * k.2 : ℤ) : ℝ) - ((m * k.1 : ℤ) : ℝ)| + ((n : ℝ) + 1) / 2 := by
      set x : ℝ := (((m * k.2 : ℤ) - (m * k.1 : ℤ) : ℝ) / ((n : ℝ) + 1)) with hx
      have h4 : |(j k : ℝ)| ≤ |x| + 1 / 2 := by
        have h5 : (j k : ℝ) = (round x : ℝ) := rfl
        rw [h5]
        have h6 := abs_sub_abs_le_abs_sub (round x : ℝ) x
        rw [abs_sub_comm] at h6
        linarith
      have h7 : ((n : ℝ) + 1) * |x|
          = |((m * k.2 : ℤ) : ℝ) - ((m * k.1 : ℤ) : ℝ)| := by
        rw [hx, abs_div, abs_of_pos hn0, mul_div_cancel₀ _ hn0.ne']
      have h8 := mul_le_mul_of_nonneg_left h4 hn0.le
      linarith
    have h9 : |(((i : ℤ) + 1) * j k : ℝ)| ≤ ((n : ℝ) + 1) * |(j k : ℝ)| := by
      have h10 : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      push_cast
      rw [abs_of_nonneg (by positivity)]
      linarith
    have h11 := abs_sub ((m * k.2 : ℤ) : ℝ) ((m * k.1 : ℤ) : ℝ)
    have h12 := hmk k.1 hk1
    have h13 := hmk k.2 hk2
    have h14 : (n : ℝ) + 1 ≤ t * D := hnD.trans (le_mul_of_one_le_left hD0.le ht)
    have h15 : |(traj 0 0 0 (d k) (j k) i : ℝ)|
        ≤ |((m * k.1 : ℤ) : ℝ)| + |(((i : ℤ) + 1) * j k : ℝ)| := by
      rw [h1, Int.cast_add]
      refine (abs_add_le _ _).trans_eq ?_
      push_cast
      ring
    rw [hV]
    linarith
  -- off the bad events both anchors exist
  have hanchor : ∀ ω, GoodEnv ω → ∀ k : ℤ × ℤ, ω ∉ Bs k → ω ∉ Be k →
      errS lam ω 0 n (m * k.1) (dlt 0 0 0 (d k) (j k) ω n) ≤ 17 * (t + L) * Q ∧
        |(dlt 0 0 0 (d k) (j k) ω n : ℝ) - ((m * k.2 : ℤ) : ℝ)| ≤ w / 8 := by
    intro ω hω k hks hke
    have h1 : |(dlt 0 0 0 (d k) (j k) ω n : ℝ) - (traj 0 0 0 (d k) (j k) n : ℝ)| ≤ w / 16 := by
      refine le_trans (le_of_not_gt fun h => hks ?_) hmiss
      exact ⟨n, le_rfl, h⟩
    have h2 : errS lam (shiftEnv 0 0 0 n (d k) (j k) ω) 0 n 0 0 ≤ Q * (t' + Real.log 2) :=
      le_of_not_gt hke
    constructor
    · have h3 := P1_Anchors_err hid lam ω hω n (m * k.1) (j k)
      have h4 : |(dlt 0 0 0 (d k) (j k) ω n : ℝ) - (traj 0 0 0 (d k) (j k) n : ℝ)|
          / ((n : ℝ) + 1) ≤ t * Q := by
        rw [div_le_iff₀ hn0]
        have h5 : w / 16 ≤ t * Q * ((n : ℝ) + 1) := by
          have h6 : w = θ ^ 2 * (t * Q * ((n : ℝ) + 1)) := by rw [hw, hDQ]; ring
          have h7 : w ≤ t * Q * ((n : ℝ) + 1) := by
            rw [h6]; exact mul_le_of_le_one_left (by positivity) hθ21
          linarith
        exact h1.trans h5
      have h8 : Real.log 2 ≤ L :=
        Real.log_le_log two_pos (by rw [le_div_iff₀ hθ]; linarith)
      have h9 : Q * (t' + Real.log 2) ≤ Q * (t + 17 * L) :=
        mul_le_mul_of_nonneg_left (by rw [ht']; linarith) hQ0.le
      have h10 : 0 ≤ t * Q := by positivity
      have h11 : 0 ≤ L * Q := mul_nonneg hL0 hQ0.le
      refine h3.trans ((add_le_add h2 h4).trans ?_)
      nlinarith
    · have h3 : |(traj 0 0 0 (d k) (j k) n : ℝ) - ((m * k.2 : ℤ) : ℝ)| ≤ w / 32 := by
        have h4 : traj 0 0 0 (d k) (j k) n = m * k.1 + ((n : ℤ) + 1) * j k := by
          simp [traj, fluxAt, hd]; ring
        set x : ℝ := (((m * k.2 : ℤ) - (m * k.1 : ℤ) : ℝ) / ((n : ℝ) + 1)) with hx
        have h5 := abs_sub_round x
        have h6 : (traj 0 0 0 (d k) (j k) n : ℝ) - ((m * k.2 : ℤ) : ℝ)
            = -(((n : ℝ) + 1) * (x - (round x : ℝ))) := by
          have h7 : (j k : ℝ) = (round x : ℝ) := rfl
          have h8 : ((n : ℝ) + 1) * x = ((m * k.2 : ℤ) : ℝ) - ((m * k.1 : ℤ) : ℝ) := by
            rw [hx, mul_div_cancel₀ _ hn0.ne']
          rw [h4, mul_sub, h8, ← h7]
          push_cast
          ring
        rw [h6, abs_neg, abs_mul, abs_of_pos hn0]
        have h9 := mul_le_mul_of_nonneg_left h5 hn0.le
        have h10 : ((n : ℝ) + 1) * (1 / 2) ≤ w / 32 := by
          have h11 : 16 * ((n : ℝ) + 1) ≤ w := by
            have h12 : 16 * ((n : ℝ) + 1) ≤ θ ^ 2 * D := by
              have h13 := mul_le_mul_of_nonneg_right h16 hn0.le
              rw [hDQ]; linarith
            refine h12.trans ?_
            rw [hw]
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hθ2.le ht) hD0.le
          linarith
        exact h9.trans h10
      have h14 := abs_sub_le (dlt 0 0 0 (d k) (j k) ω n : ℝ)
        (traj 0 0 0 (d k) (j k) n : ℝ) ((m * k.2 : ℤ) : ℝ)
      linarith
  -- the grid point next to an input
  have hgrid : ∀ a : ℤ, |(a : ℝ)| ≤ t * D → ∀ s : ℤ, -1 ≤ s → s ≤ 2 →
      a / m + s ∈ Finset.Icc (-K) K := by
    intro a ha s hs1 hs2
    have h1 := Int.mul_ediv_add_emod a m
    have h2 := Int.emod_nonneg a hm0.ne'
    have h3 := Int.emod_lt_of_pos a hm0
    set q := a / m with hq
    set r := a % m with hr
    have h4 : (m : ℝ) * (q : ℝ) + (r : ℝ) = (a : ℝ) := by exact_mod_cast h1
    have h5 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2
    have h6 : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3.le
    have h7 : (m : ℝ) * |(q : ℝ)| ≤ t * D + m := by
      have h8 : (m : ℝ) * |(q : ℝ)| = |(a : ℝ) - (r : ℝ)| := by
        rw [← h4, add_sub_cancel_right, abs_mul, abs_of_pos hm0R]
      rw [h8]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h5]
      linarith
    have h9 : t * D ≤ (m : ℝ) * (6 / θ ^ 2) := by
      have h10 : t * D = w / θ ^ 2 := by rw [hw]; field_simp
      have h11 : w ≤ (m : ℝ) * 6 := by linarith
      rw [h10, mul_div_assoc']
      exact div_le_div_of_nonneg_right h11 hθ2.le
    have h12 : |(q : ℝ)| ≤ 6 / θ ^ 2 + 1 := by
      refine le_of_mul_le_mul_left ?_ hm0R
      rw [mul_add, mul_one]
      linarith
    have h13 : |(q : ℝ)| + 2 ≤ (K : ℝ) := by
      have h14 : 6 / θ ^ 2 + 3 ≤ 9 / θ ^ 2 := by
        have h15 : (1 : ℝ) ≤ 1 / θ ^ 2 := by rw [le_div_iff₀ hθ2]; linarith
        have h17 : 9 / θ ^ 2 = 6 / θ ^ 2 + 3 * (1 / θ ^ 2) := by ring
        linarith
      linarith
    have h18 : |q| + 2 ≤ K := by exact_mod_cast h13
    have h19 := abs_le.1 (le_refl |q|)
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hsub : {ω | ¬ ∀ a c : ℤ, |(a : ℝ)| ≤ t * D → |(c : ℝ)| ≤ t * D →
        (∃ a0 c0 : ℤ, a0 ≤ a ∧ c0 ≤ c ∧ (a : ℝ) - a0 ≤ 2 * θ ^ 2 * t * D ∧
          (c : ℝ) - c0 ≤ 2 * θ ^ 2 * t * D ∧ errS lam ω 0 n a0 c0 ≤ 17 * (t + L) * Q) ∧
        (∃ a1 c1 : ℤ, a ≤ a1 ∧ c ≤ c1 ∧ (a1 : ℝ) - a ≤ 2 * θ ^ 2 * t * D ∧
          (c1 : ℝ) - c ≤ 2 * θ ^ 2 * t * D ∧ errS lam ω 0 n a1 c1 ≤ 17 * (t + L) * Q)}
      ⊆ {ω | ¬ GoodEnv ω} ∪ ⋃ k ∈ G, (Bs k ∪ Be k) := by
    intro ω hω
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨hgood, hcon⟩ := hcon
    replace hgood : GoodEnv ω := not_not.1 hgood
    have hoff : ∀ k ∈ G, ω ∉ Bs k ∧ ω ∉ Be k := by
      intro k hk
      constructor
      · exact fun h => hcon (Set.mem_biUnion hk (Or.inl h))
      · exact fun h => hcon (Set.mem_biUnion hk (Or.inr h))
    refine hω fun a c ha hc => ?_
    have h2w : 2 * θ ^ 2 * t * D = 2 * w := by rw [hw]; ring
    have h1 := Int.mul_ediv_add_emod a m
    have h2 := Int.emod_nonneg a hm0.ne'
    have h3 := Int.emod_lt_of_pos a hm0
    have h4 := Int.mul_ediv_add_emod c m
    have h5 := Int.emod_nonneg c hm0.ne'
    have h6 := Int.emod_lt_of_pos c hm0
    have h2R : (0 : ℝ) ≤ ((a % m : ℤ) : ℝ) := by exact_mod_cast h2
    have h3R : ((a % m : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3.le
    have h5R : (0 : ℝ) ≤ ((c % m : ℤ) : ℝ) := by exact_mod_cast h5
    have h6R : ((c % m : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h6.le
    have h1R : (m : ℝ) * ((a / m : ℤ) : ℝ) + ((a % m : ℤ) : ℝ) = (a : ℝ) := by exact_mod_cast h1
    have h4R : (m : ℝ) * ((c / m : ℤ) : ℝ) + ((c % m : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast h4
    constructor
    · set k : ℤ × ℤ := (a / m + -1, c / m + -1) with hk
      have hkG : k ∈ G := Finset.mem_product.2
        ⟨hgrid a ha (-1) le_rfl (by norm_num), hgrid c hc (-1) le_rfl (by norm_num)⟩
      obtain ⟨he, hc0⟩ := hanchor ω hgood k (hoff k hkG).1 (hoff k hkG).2
      have ha1 : ((m * k.1 : ℤ) : ℝ) = (a : ℝ) - ((a % m : ℤ) : ℝ) - m := by
        rw [hk, ← h1R]; push_cast; ring
      have hc1 : ((m * k.2 : ℤ) : ℝ) = (c : ℝ) - ((c % m : ℤ) : ℝ) - m := by
        rw [hk, ← h4R]; push_cast; ring
      obtain ⟨hc2, hc3⟩ := abs_le.1 hc0
      refine ⟨m * k.1, dlt 0 0 0 (d k) (j k) ω n, ?_, ?_, ?_, ?_, he⟩
      · have : ((m * k.1 : ℤ) : ℝ) ≤ (a : ℝ) := by linarith
        exact_mod_cast this
      · have : (dlt 0 0 0 (d k) (j k) ω n : ℝ) ≤ (c : ℝ) := by linarith
        exact_mod_cast this
      · rw [h2w]; linarith
      · rw [h2w]; linarith
    · set k : ℤ × ℤ := (a / m + 2, c / m + 2) with hk
      have hkG : k ∈ G := Finset.mem_product.2
        ⟨hgrid a ha 2 (by norm_num) le_rfl, hgrid c hc 2 (by norm_num) le_rfl⟩
      obtain ⟨he, hc0⟩ := hanchor ω hgood k (hoff k hkG).1 (hoff k hkG).2
      have ha1 : ((m * k.1 : ℤ) : ℝ) = (a : ℝ) - ((a % m : ℤ) : ℝ) + 2 * m := by
        rw [hk, ← h1R]; push_cast; ring
      have hc1 : ((m * k.2 : ℤ) : ℝ) = (c : ℝ) - ((c % m : ℤ) : ℝ) + 2 * m := by
        rw [hk, ← h4R]; push_cast; ring
      obtain ⟨hc2, hc3⟩ := abs_le.1 hc0
      refine ⟨m * k.1, dlt 0 0 0 (d k) (j k) ω n, ?_, ?_, ?_, ?_, he⟩
      · have : (a : ℝ) ≤ ((m * k.1 : ℤ) : ℝ) := by linarith
        exact_mod_cast this
      · have : (c : ℝ) ≤ (dlt 0 0 0 (d k) (j k) ω n : ℝ) := by linarith
        exact_mod_cast this
      · rw [h2w]; linarith
      · rw [h2w]; linarith
  -- the probabilities
  have hgood0 : lawLeft lam {ω | ¬ GoodEnv ω} = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [hpin lam hlam, (hsol lam hlam).1] with ω h1 h2
    exact ⟨h1.1, h1.2, fun h u m' a c => h2 u m' (srcAt h u m' a c)⟩
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_const (P1_Anchors_meas hmeas lam n)
  have hmom : momS lam n Q ≤ 2 := hind n hn hnN
  have hone : ∀ k ∈ G, lawLeft lam (Bs k ∪ Be k) ≤ ENNReal.ofReal (3 * Real.exp (-t')) := by
    intro k hk
    have h1 : lawLeft lam (Bs k) ≤ ENNReal.ofReal (2 * Real.exp (-t')) :=
      htail lam hlam 0 0 0 n (d k) (j k) V (htraj k hk) t' ht'1
    have h2 : lawLeft lam (Be k) ≤ ENNReal.ofReal (Real.exp (-t')) := by
      rw [hBe]
      rw [((hlaw lam hlam 0 0 0 n (d k) (j k)).2).measure_preimage hEm.nullMeasurableSet]
      refine (P1_Anchors_markov hmeas lam n Q (t' + Real.log 2) hQ0 hmom).trans_eq ?_
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos]
      congr 1
      ring
    refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
    congr 1
    ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hgood0, zero_add]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hcard : ((G.card : ℕ) : ℝ) ≤ 441 / θ ^ 4 := by
    have h1 : (((Finset.Icc (-K) K).card : ℕ) : ℝ) = 2 * (K : ℝ) + 1 := by
      have h2 : (((Finset.Icc (-K) K).card : ℕ) : ℤ) = 2 * K + 1 := by
        rw [Int.card_Icc]; omega
      exact_mod_cast h2
    have h3 : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK0
    have h4 : 2 * (K : ℝ) + 1 ≤ 21 / θ ^ 2 := by
      have h5 : (1 : ℝ) ≤ 1 / θ ^ 2 := by rw [le_div_iff₀ hθ2]; linarith
      have h6 : 21 / θ ^ 2 = 2 * (9 / θ ^ 2) + 3 * (1 / θ ^ 2) := by ring
      linarith
    rw [hG, Finset.card_product, Nat.cast_mul, h1]
    calc (2 * (K : ℝ) + 1) * (2 * (K : ℝ) + 1) ≤ (21 / θ ^ 2) * (21 / θ ^ 2) :=
          mul_le_mul h4 h4 (by positivity) (by positivity)
      _ = 441 / θ ^ 4 := by ring
  have hexp : Real.exp (-t') = Real.exp (-t) * (θ ^ 4 / 3969) := by
    rw [ht', neg_add, Real.exp_add, Real.exp_neg (Real.log _),
      Real.exp_log (by positivity), inv_div]
  calc _ ≤ (441 / θ ^ 4) * (3 * Real.exp (-t')) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = Real.exp (-t) / 3 := by rw [hexp]; field_simp; ring

end ArwHyper
