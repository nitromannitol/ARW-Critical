/-
Line 936: one cut of an interval with a short portion. The number of jumps that arrive
at the long portion across the cut differs from the outer input of the short portion by at most
`M η (1 + log (1 / η)) D_m`, outside probability `ε`. The proof uses three box events: the whole
interval, the long portion on a fixed box, and the short portion on a box of radius `η ^ (-2)`.
Monotonicity in one input traps the unknown number of arrivals.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The box bound for the sites `v+1, ..., v+ℓ`, at any length up to that of the scales. -/
private lemma L8b1_box (𝓜 : Set Model) (box : BoxBound 𝓜) (shift : LineShiftStmt 𝓜) {lam : Model} {b B : ℝ}
    (h : Consts 𝓜 lam b B) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H → ∃ Q0 : ℝ, ∀ (n : ℕ) (Q : ℕ → ℝ),
      ScalesUpTo lam b B Q n → Q0 ≤ Q 1 → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → ∀ (θ : ℝ) (v : ℤ)
        (t p₁ p₂ : ℝ), 1 ≤ t → |p₁| ≤ H * t * bigD Q ℓ → |p₂| ≤ H * t * bigD Q ℓ →
        lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ H * t * bigD Q ℓ ∧
            |(c : ℝ) - p₂| ≤ H * t * bigD Q ℓ ∧
            C * (t + Real.log (2 + H)) * Q ℓ < resAt lam θ ω v ℓ a c}
          ≤ ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨hlam, hb, hbB, hB⟩ := h
  obtain ⟨C, hC, hbox⟩ := box lam b B hlam hb hbB hB
  refine ⟨C, hC, fun H hH => ?_⟩
  obtain ⟨Q0, hQ0⟩ := hbox H hH
  refine ⟨Q0, fun n Q hS hQ ℓ hℓ hℓn θ v t p₁ p₂ ht h1 h2 => ?_⟩
  have hSℓ : ScalesUpTo lam b B Q ℓ :=
    ⟨fun m hm hm' => hS.pos m hm (hm'.trans hℓn),
      fun k m hk hkm hm => hS.ratio k m hk hkm (hm.trans hℓn),
      fun m hm hm' => hS.moment m hm (hm'.trans hℓn)⟩
  have key := hQ0 ℓ Q hℓ hSℓ hQ (θ + v * lam.rho) t p₁ p₂ ht h1 h2
  obtain ⟨_, hmp, hsh⟩ := shift lam hlam
  have hres : ∀ (ω : LineEnv) (a c : ℤ), resAt lam θ ω v ℓ a c
      = resAt lam (θ + v * lam.rho) (trans v ω) 0 ℓ a c := by
    intro ω a c
    unfold resAt
    rw [hsh θ ω v ℓ a c]
  simp only [hres]
  refine le_trans (Measure.le_map_apply (hmp v).measurable.aemeasurable
    {ω | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ H * t * bigD Q ℓ ∧
      |(c : ℝ) - p₂| ≤ H * t * bigD Q ℓ ∧
      C * (t + Real.log (2 + H)) * Q ℓ
        < resAt lam (θ + v * lam.rho) ω 0 ℓ a c}) ?_
  rw [(hmp v).map_eq]
  exact key

/-- Outside a box event, both residuals are small at every point of the box. -/
private lemma L8b1_point {lam : Model} {θ : ℝ} {ω : LineEnv} {v : ℤ} {ℓ : ℕ} {a c : ℤ} {R p₁ p₂ E : ℝ}
    (h : ¬ ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ R ∧ |(c : ℝ) - p₂| ≤ R ∧ E < resAt lam θ ω v ℓ a c)
    (ha : |(a : ℝ) - p₁| ≤ R) (hc : |(c : ℝ) - p₂| ≤ R) :
    |(resp lam θ ω v ℓ a c).1 - ((a : ℝ) - c) / (ℓ + 1)| ≤ E ∧
      |(resp lam θ ω v ℓ a c).2 - ((c : ℝ) - a) / (ℓ + 1)| ≤ E := by
  have hr : resAt lam θ ω v ℓ a c ≤ E := not_lt.1 fun hlt => h ⟨a, c, ha, hc, hlt⟩
  exact max_le_iff.1 hr

private lemma L8b1_respI (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    ((respI lam θ ω u m a c).1 : ℝ) = (resp lam θ ω u m a c).1 ∧
      ((respI lam θ ω u m a c).2 : ℝ) = (resp lam θ ω u m a c).2 := by
  unfold respI resp
  split_ifs <;> simp only [Int.floor_intCast, and_self]

/-- A response that is nonincreasing in one input and close to the affine term on a large box
takes a moderate value only at a moderate input. -/
private lemma L8b1_trap (f : ℤ → ℝ) (hf : Antitone f) (s a : ℤ) (k m : ℕ) (hkm : k ≤ m)
    (q A S e y : ℝ) (hq : 1 < q) (hA : 0 ≤ A) (he : 0 ≤ e) (hy : 0 ≤ y)
    (ha : |(a : ℝ)| ≤ A * (((m : ℝ) + 1) * q)) (hS : A + e + y + 1 ≤ S)
    (hfs : |f s| ≤ y * q)
    (happ : ∀ v : ℤ, |(v : ℝ)| ≤ S * (((m : ℝ) + 1) * q) →
      |f v - ((a : ℝ) - v) / (k + 1)| ≤ e * q) :
    |(s : ℝ)| ≤ S * (((m : ℝ) + 1) * q) := by
  set D : ℝ := ((m : ℝ) + 1) * q with hD
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by
    have : (k : ℝ) ≤ m := by exact_mod_cast hkm
    linarith
  have hDq : q ≤ D := by
    have : (0 : ℝ) ≤ (m : ℝ) := by positivity
    rw [hD]; nlinarith
  have hD1 : 1 < D := hq.trans_le hDq
  have hS1 : 1 ≤ S := by linarith
  have hSD : 1 < (S - A) * D := by
    have : 1 ≤ S - A := by linarith
    nlinarith
  have hq0 : 0 < q := by linarith
  have hfin : 1 < (S - A - e - y) * q := by
    have : 1 ≤ S - A - e - y := by linarith
    nlinarith
  have hinv : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hm1]
    have : (0 : ℝ) ≤ (m : ℝ) := by positivity
    linarith
  have hmain : (S - A) * D / ((m : ℝ) + 1) = (S - A) * q := by
    rw [hD]; field_simp
  set V : ℤ := ⌊S * D⌋ with hV
  have hSD0 : 0 ≤ S * D := by positivity
  have hV0 : (0 : ℝ) ≤ (V : ℝ) := by
    have : (0 : ℤ) ≤ V := Int.floor_nonneg.2 hSD0
    exact_mod_cast this
  have hVle : (V : ℝ) ≤ S * D := Int.floor_le _
  have hVge : S * D - 1 ≤ (V : ℝ) := (Int.sub_one_lt_floor _).le
  have haA := abs_le.1 ha
  have hfsb := abs_le.1 hfs
  -- at `V` the response is below the value
  have hup : f V < f s := by
    have h1 := (abs_le.1 (happ V (by rw [abs_of_nonneg hV0]; exact hVle))).2
    have hnum : (a : ℝ) - V ≤ -((S - A) * D - 1) := by nlinarith [haA.2]
    have h2 : ((a : ℝ) - V) / (k + 1) ≤ -((S - A) * q - 1) := by
      refine le_trans (div_le_div_of_nonneg_right hnum hk1.le) ?_
      rw [neg_div, neg_le_neg_iff]
      have h3 : ((S - A) * D - 1) / ((m : ℝ) + 1) ≤ ((S - A) * D - 1) / (k + 1) :=
        div_le_div_of_nonneg_left (by linarith) hk1 hkm'
      rw [sub_div, hmain] at h3
      linarith
    nlinarith [hfsb.1]
  have hlow : f s < f (-V) := by
    have h1 := (abs_le.1 (happ (-V) (by
      rw [Int.cast_neg, abs_neg, abs_of_nonneg hV0]; exact hVle))).1
    rw [Int.cast_neg, sub_neg_eq_add] at h1
    have hnum : (S - A) * D - 1 ≤ (a : ℝ) + V := by nlinarith [haA.1]
    have h2 : (S - A) * q - 1 ≤ ((a : ℝ) + V) / (k + 1) := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hnum hk1.le)
      have h3 : ((S - A) * D - 1) / ((m : ℝ) + 1) ≤ ((S - A) * D - 1) / (k + 1) :=
        div_le_div_of_nonneg_left (by linarith) hk1 hkm'
      rw [sub_div, hmain] at h3
      linarith
    nlinarith [hfsb.2]
  have hsV : s < V := lt_of_not_ge fun hle => not_lt.2 (hf hle) hup
  have hVs : -V < s := lt_of_not_ge fun hle => not_lt.2 (hf hle) hlow
  have hsV' : (s : ℝ) ≤ V := by exact_mod_cast hsV.le
  have hVs' : -(V : ℝ) ≤ s := by exact_mod_cast hVs.le
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem L8b1_holds (𝓜 : Set Model) : L8b1 𝓜 := by
  intro box solve shift cut lam b B A h hA ε hε
  have hcons := h
  obtain ⟨hlam, hb, hbB, hB⟩ := h
  obtain ⟨C0, hC0, hbox⟩ := L8b1_box 𝓜 box shift hcons
  -- the constants, in the order in which they are chosen
  obtain ⟨t, ht⟩ : ∃ x : ℝ, x = max 1 (Real.log (3 / ε)) := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by rw [ht]; exact le_max_left _ _
  have ht3 : 3 * Real.exp (-t) ≤ ε := by
    have h1 : Real.exp (-t) ≤ Real.exp (-Real.log (3 / ε)) :=
      Real.exp_le_exp.2 (neg_le_neg (by rw [ht]; exact le_max_right _ _))
    rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at h1
    linarith
  obtain ⟨H1, hH1⟩ : ∃ x : ℝ, x = max 1 A := ⟨_, rfl⟩
  have hH11 : 1 ≤ H1 := by rw [hH1]; exact le_max_left _ _
  have hAH1 : A ≤ H1 := by rw [hH1]; exact le_max_right _ _
  obtain ⟨C1, hC1⟩ : ∃ x : ℝ, x = C0 * (t + Real.log (2 + H1)) := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by
    rw [hC1]
    exact mul_nonneg hC0.le (add_nonneg (by linarith) (Real.log_nonneg (by linarith)))
  obtain ⟨S0, hS0⟩ : ∃ x : ℝ, x = max H1 (2 * (3 * A + C1 + 1 + C0 * t + C0 * |Real.log (12 * C0)|)) := ⟨_, rfl⟩
  have hS01 : 1 ≤ S0 := hH11.trans (by rw [hS0]; exact le_max_left _ _)
  have hAS0 : A ≤ S0 := hAH1.trans (by rw [hS0]; exact le_max_left _ _)
  obtain ⟨H2, hH2⟩ : ∃ x : ℝ, x = 4 * S0 := ⟨_, rfl⟩
  have hH21 : 1 ≤ H2 := by rw [hH2]; linarith
  obtain ⟨C2, hC2⟩ : ∃ x : ℝ, x = C0 * (t + Real.log (2 + H2)) := ⟨_, rfl⟩
  have hC20 : 0 ≤ C2 := by
    rw [hC2]
    exact mul_nonneg hC0.le (add_nonneg (by linarith) (Real.log_nonneg (by linarith)))
  have hS0big : 3 * A + C1 + C2 + 1 ≤ S0 := by
    have h1 : Real.log (2 + H2) ≤ Real.log (S0 / (2 * C0)) + Real.log (12 * C0) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      have : S0 / (2 * C0) * (12 * C0) = 6 * S0 := by field_simp; ring
      rw [this, hH2]; linarith
    have h2 := Real.log_le_sub_one_of_pos (x := S0 / (2 * C0)) (by positivity)
    have h3 : Real.log (2 + H2) ≤ S0 / (2 * C0) + |Real.log (12 * C0)| := by
      linarith [le_abs_self (Real.log (12 * C0))]
    have h4 : C2 ≤ C0 * t + S0 / 2 + C0 * |Real.log (12 * C0)| := by
      have h5 := mul_le_mul_of_nonneg_left h3 hC0.le
      have h6 : C0 * (S0 / (2 * C0)) = S0 / 2 := by field_simp
      rw [hC2]; linarith only [h5, h6, mul_add C0 t (Real.log (2 + H2)), mul_add C0 (S0 / (2 * C0)) |Real.log (12 * C0)|]
    have h7 : 2 * (3 * A + C1 + 1 + C0 * t + C0 * |Real.log (12 * C0)|) ≤ S0 :=
      by rw [hS0]; exact le_max_right _ _
    linarith
  obtain ⟨M1, hM1⟩ : ∃ x : ℝ, x = 2 * (S0 + A) + C2 := ⟨_, rfl⟩
  have hM10 : 0 ≤ M1 := by rw [hM1]; linarith
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = S0 + A + M1 + 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  refine ⟨4 * M1 + 3 * (C0 * (t + Real.log (2 + K) + 2)), 1 / 4, by norm_num,
    fun η hη hη4 => ?_⟩
  obtain ⟨H3, hH3⟩ : ∃ x : ℝ, x = K / η ^ 2 := ⟨_, rfl⟩
  have hη1 : η ≤ 1 := by linarith
  have hη2 : 0 < η ^ 2 := by positivity
  have hη21 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
  have hKH3 : K ≤ H3 := by
    rw [hH3, le_div_iff₀ hη2]; exact mul_le_of_le_one_right (by linarith) hη21
  have hH31 : 1 ≤ H3 := hK1.trans hKH3
  obtain ⟨C3, hC3⟩ : ∃ x : ℝ, x = C0 * (t + Real.log (2 + H3)) := ⟨_, rfl⟩
  have hC30 : 0 ≤ C3 := by
    rw [hC3]
    exact mul_nonneg hC0.le (add_nonneg (by linarith) (Real.log_nonneg (by linarith)))
  obtain ⟨L, hL⟩ : ∃ x : ℝ, x = 1 + Real.log (1 / η) := ⟨_, rfl⟩
  have hlogη : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  -- the logarithm of the large radius
  have hC3L : 4 * M1 + 3 * C3 ≤ (4 * M1 + 3 * (C0 * (t + Real.log (2 + K) + 2))) * L := by
    have h1 : Real.log (2 + H3) ≤ Real.log (2 + K) + 2 * Real.log (1 / η) := by
      have h2 : 2 + H3 ≤ (2 + K) / η ^ 2 := by
        have h3 : (2 : ℝ) ≤ 2 / η ^ 2 := by
          rw [le_div_iff₀ hη2]; linarith
        have h4 : (2 + K) / η ^ 2 = 2 / η ^ 2 + K / η ^ 2 := add_div _ _ _
        rw [h4, ← hH3]; linarith
      refine le_trans (Real.log_le_log (by linarith) h2) (le_of_eq ?_)
      rw [Real.log_div (by positivity) hη2.ne', Real.log_pow, one_div, Real.log_inv]
      push_cast; ring
    have h3 : 0 ≤ Real.log (2 + K) := Real.log_nonneg (by linarith)
    have h4 : C3 ≤ C0 * (t + Real.log (2 + K) + 2) * L := by
      rw [hC3, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC0.le
      rw [hL]; nlinarith only [h1, h3, ht1, hlogη, mul_nonneg (show 0 ≤ t + Real.log (2 + K) by linarith) hlogη]
    linarith only [h4, mul_le_mul_of_nonneg_left hL1 (show 0 ≤ 4 * M1 by linarith)]
  obtain ⟨q1, hq1⟩ := hbox H1 hH11
  obtain ⟨q2, hq2⟩ := hbox H2 hH21
  obtain ⟨q3, hq3⟩ := hbox H3 hH31
  refine ⟨max (max q1 q2) (max q3 2), ⌈1 / η⌉₊, ?_⟩
  intro n Q hS hQ θ u k m hm0 hmn hk hkm a c ha hc
  have hQ1 : q1 ≤ Q 1 := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hQ
  have hQ2 : q2 ≤ Q 1 := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hQ
  have hQ3 : q3 ≤ Q 1 := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hQ
  have hQ4 : 2 ≤ Q 1 := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hQ
  have hm1 : 1 ≤ m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hηm : 1 ≤ η * m := by
    have h1 : 1 / η ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm0)
    rw [div_le_iff₀ hη] at h1
    linarith
  -- the scales
  have hmono : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ m → Q ℓ ≤ Q m := by
    intro ℓ hℓ hℓm
    have h1 := (hS.ratio ℓ m hℓ hℓm hmn).2
    have h2 : ((ℓ : ℝ) / m) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hb.le
      rw [div_le_one (by linarith)]
      exact_mod_cast hℓm
    have h3 := h1.trans h2
    rwa [div_le_one (hS.pos m hm1 hmn)] at h3
  have hQm : 1 < Q m := by
    have := hmono 1 le_rfl hm1
    linarith
  have hQm0 : 0 < Q m := by linarith
  obtain ⟨D, hD⟩ : ∃ x : ℝ, x = bigD Q m := ⟨_, rfl⟩
  have hDm : D = ((m : ℝ) + 1) * Q m := by rw [hD]; rfl
  have hD0 : 0 < D := by rw [hDm]; positivity
  have hQD : Q m ≤ η * D := by
    have h1 : 1 ≤ η * ((m : ℝ) + 1) := by linarith only [hηm, hη]
    rw [hDm]; linarith only [mul_le_mul_of_nonneg_right h1 hQm0.le]
  -- a portion of at least half the length
  have hhalf : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ m → m ≤ 2 * ℓ → D ≤ 4 * bigD Q ℓ := by
    intro ℓ hℓ hℓm h2
    have h3 := (hS.ratio ℓ m hℓ hℓm hmn).1
    have h4 : (1 / 2 : ℝ) ≤ (ℓ : ℝ) / m := by
      rw [le_div_iff₀ (by linarith)]
      have : (m : ℝ) ≤ 2 * ℓ := by exact_mod_cast h2
      linarith
    have h5 : (1 / 2 : ℝ) ≤ ((ℓ : ℝ) / m) ^ B := by
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ B :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hB.le
        _ ≤ ((ℓ : ℝ) / m) ^ B := Real.rpow_le_rpow (by norm_num) h4 (by linarith)
    have h6 := h5.trans h3
    rw [le_div_iff₀ hQm0] at h6
    have h7 : (m : ℝ) + 1 ≤ 2 * ((ℓ : ℝ) + 1) := by
      have : (m : ℝ) ≤ 2 * ℓ := by exact_mod_cast h2
      linarith
    have hQℓ : 0 < Q ℓ := hS.pos ℓ hℓ (hℓm.trans hmn)
    rw [hDm, bigD]; linarith only [mul_le_mul h7 (show Q m ≤ 2 * Q ℓ by linarith only [h6]) hQm0.le (by positivity)]
  -- a portion of at least a proportion `η`
  have hshort : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ m → η * m ≤ (ℓ : ℝ) → η ^ 2 * D ≤ bigD Q ℓ := by
    intro ℓ hℓ hℓm h2
    have h3 := (hS.ratio ℓ m hℓ hℓm hmn).1
    have h4 : η ≤ (ℓ : ℝ) / m := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have h5 : η ≤ ((ℓ : ℝ) / m) ^ B := by
      calc η = η ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ η ^ B := Real.rpow_le_rpow_of_exponent_ge hη hη1 hB.le
        _ ≤ ((ℓ : ℝ) / m) ^ B := Real.rpow_le_rpow hη.le h4 (by linarith)
    have h6 := h5.trans h3
    rw [le_div_iff₀ hQm0] at h6
    have h7 : η * ((m : ℝ) + 1) ≤ (ℓ : ℝ) + 1 := by linarith only [h2, hη1]
    have h8 := mul_le_mul h7 h6 (by positivity) (by positivity)
    calc η ^ 2 * D = η * ((m : ℝ) + 1) * (η * Q m) := by rw [hDm]; ring
      _ ≤ bigD Q ℓ := h8
  -- the large box reaches `K * D`
  have hreach : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ m → η * m ≤ (ℓ : ℝ) → K * D ≤ H3 * t * bigD Q ℓ := by
    intro ℓ hℓ hℓm h2
    have h3 := hshort ℓ hℓ hℓm h2
    have hH30 : 0 ≤ H3 := by linarith
    have hDℓ : 0 ≤ bigD Q ℓ := le_trans (by positivity) h3
    calc K * D = H3 * (η ^ 2 * D) := by rw [hH3]; field_simp
      _ ≤ H3 * bigD Q ℓ := mul_le_mul_of_nonneg_left h3 hH30
      _ ≤ H3 * t * bigD Q ℓ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hH30 ht1) hDℓ
  -- the event for the whole interval
  have haD : |(a : ℝ)| ≤ A * D := by rw [hD]; exact ha
  have hcD : |(c : ℝ)| ≤ A * D := by rw [hD]; exact hc
  have hself : ∀ x : ℝ, 0 ≤ H1 * t * D → |x - x| ≤ H1 * t * D := by
    intro x h; simpa using h
  have hHtD : 0 ≤ H1 * t * D := by positivity
  have hAH1D : A * D ≤ H1 * t * D :=
    mul_le_mul_of_nonneg_right (hAH1.trans (le_mul_of_one_le_right (by linarith) ht1)) hD0.le
  have P1 := hq1 n Q hS hQ1 m hm1 hmn θ u t a c ht1
    (by rw [← hD]; exact haD.trans hAH1D) (by rw [← hD]; exact hcD.trans hAH1D)
  rw [← hD, ← hC1] at P1
  obtain ⟨E1, hE1⟩ : ∃ x : Set LineEnv, x = {ω | ∃ a' c' : ℤ, |(a' : ℝ) - a| ≤ H1 * t * D ∧
    |(c' : ℝ) - c| ≤ H1 * t * D ∧ C1 * Q m < resAt lam θ ω u m a' c'} := ⟨_, rfl⟩
  have haff : ∀ x y : ℤ, |(x : ℝ)| ≤ A * D → |(y : ℝ)| ≤ A * D →
      |((x : ℝ) - y) / (m + 1)| ≤ 2 * A * Q m := by
    intro x y hx hy
    have hm0' : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [abs_div, abs_of_pos hm0', div_le_iff₀ hm0']
    refine le_trans (abs_sub _ _) ?_
    rw [hDm] at hx hy
    linarith only [hx, hy]
  have hwhole : ∀ ω ∉ E1, |(resp lam θ ω u m a c).1| ≤ (2 * A + C1) * Q m ∧
      |(resp lam θ ω u m a c).2| ≤ (2 * A + C1) * Q m := by
    intro ω hω
    rw [hE1] at hω
    have h1 := L8b1_point hω (a := a) (c := c) (hself _ hHtD) (hself _ hHtD)
    have h2 := haff a c haD hcD
    have h3 := haff c a hcD haD
    constructor
    · have h4 := abs_sub_abs_le_abs_sub (resp lam θ ω u m a c).1 (((a : ℝ) - c) / (m + 1))
      linarith only [h1.1, h2, h4]
    · have h4 := abs_sub_abs_le_abs_sub (resp lam θ ω u m a c).2 (((c : ℝ) - a) / (m + 1))
      linarith only [h1.2, h3, h4]
  -- the union of three rare events
  have hunion : ∀ G E F F' : Set LineEnv,
      (∀ᵐ ω ∂lawLeft lam, ω ∈ G → ω ∈ E ∨ ω ∈ F ∨ ω ∈ F') →
      lawLeft lam E ≤ ENNReal.ofReal (Real.exp (-t)) →
      lawLeft lam F ≤ ENNReal.ofReal (Real.exp (-t)) →
      lawLeft lam F' ≤ ENNReal.ofReal (Real.exp (-t)) →
      lawLeft lam G ≤ ENNReal.ofReal ε := by
    intro G E F F' h h1 h2 h3
    have h4 : lawLeft lam G ≤ lawLeft lam (E ∪ (F ∪ F')) := measure_mono_ae h
    refine h4.trans ((measure_union_le _ _).trans ?_)
    refine le_trans (add_le_add h1 ((measure_union_le _ _).trans (add_le_add h2 h3))) ?_
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
      ← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [← hE1] at P1
  refine ⟨fun hl1 hl2 => ?_, fun hk1 hk2 => ?_⟩
  · -- short portion on the right
    obtain ⟨l, hl⟩ : ∃ x : ℕ, x = m - k := ⟨_, rfl⟩
    rw [← hl] at hl1 hl2
    have hl1' : 1 ≤ l := by omega
    have hlm : l ≤ m := by omega
    have hkm' : k ≤ m := by omega
    have h2k : m ≤ 2 * k := by
      have h1 : (l : ℝ) * 2 ≤ m := by
        have : η * m ≤ 1 / 4 * m := mul_le_mul_of_nonneg_right hη4 (by positivity)
        linarith
      have h2 : l * 2 ≤ m := by exact_mod_cast h1
      omega
    have hDk := hhalf k hk hkm' h2k
    have hDk0 : 0 ≤ bigD Q k := by linarith
    have hH2k : 4 * S0 * bigD Q k ≤ H2 * t * bigD Q k := by
      rw [hH2]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) ht1) hDk0
    have hSk : ∀ x : ℝ, |x| ≤ S0 * D → |x - 0| ≤ H2 * t * bigD Q k := by
      intro x hx
      rw [sub_zero]
      refine hx.trans (le_trans ?_ hH2k)
      linarith only [mul_le_mul_of_nonneg_left hDk (show 0 ≤ S0 by linarith)]
    have h00 : |(0 : ℝ)| ≤ H2 * t * bigD Q k := by
      rw [abs_zero]; exact le_trans (by positivity) hH2k
    have P2 := hq2 n Q hS hQ2 k hk (hkm'.trans hmn) θ u t 0 0 ht1 h00 h00
    rw [← hC2] at P2
    have hcl : |(c : ℝ)| ≤ H3 * t * bigD Q l := by
      refine hcD.trans (le_trans ?_ (hreach l hl1' hlm hl1))
      exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hD0.le
    have P3 := hq3 n Q hS hQ3 l hl1' (hlm.trans hmn) θ (u + k) t c c ht1 hcl hcl
    rw [← hC3] at P3
    refine hunion _ E1 _ _ ?_ P1 P2 P3
    filter_upwards [solve lam hlam, cut lam hlam] with ω hsol hcut hbad
    by_contra hcon
    rw [not_or, not_or] at hcon
    obtain ⟨n1, n2, n3⟩ := hcon
    apply not_lt.2 _ hbad
    have hc4 := hcut θ u k m hk hkm a c
    dsimp only at hc4
    obtain ⟨s, hs⟩ : ∃ x : ℤ, x = (cutInt lam θ ω u k m a c).1 := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ x : ℤ, x = (cutInt lam θ ω u k m a c).2 := ⟨_, rfl⟩
    rw [← hs, ← hf, ← hl] at hc4
    rw [← hs]
    try rw [← hf]
    obtain ⟨_, hH, hJ, hresp⟩ := hc4
    have hG : (resp lam θ ω u k a s).2 = (f : ℝ) := by
      rw [← (L8b1_respI _ _ _ _ _ _ _).2]; exact_mod_cast hH
    have hFS : (resp lam θ ω (u + k) l (s - f) c).1 = -(f : ℝ) := by
      rw [hH] at hJ
      rw [← (L8b1_respI _ _ _ _ _ _ _).1]
      have : (respI lam θ ω (u + k) l (s - f) c).1 = -f := by omega
      exact_mod_cast this
    have hF : (resp lam θ ω u m a c).1 = (resp lam θ ω u k a s).1 := by rw [hresp]
    have ha0 : |(a : ℝ) - 0| ≤ H2 * t * bigD Q k :=
      hSk _ (haD.trans (mul_le_mul_of_nonneg_right hAS0 hD0.le))
    have hQkm : Q k ≤ Q m := hmono k hk hkm'
    have happ : ∀ v : ℤ, |(v : ℝ)| ≤ S0 * D →
        |(resp lam θ ω u k a v).1 - ((a : ℝ) - v) / (k + 1)| ≤ C2 * Q m := by
      intro v hv
      exact (L8b1_point n2 (a := a) (c := v) ha0 (hSk _ hv)).1.trans
        (mul_le_mul_of_nonneg_left hQkm hC20)
    have hsb : |(s : ℝ)| ≤ S0 * D := by
      rw [hDm] at happ ⊢
      refine L8b1_trap (fun v => (resp lam θ ω u k a v).1) ((hsol θ u k).2.1 a) s a k m hkm'
        (Q m) A S0 C2 (2 * A + C1) hQm hA hC20 (by positivity) (by rw [← hDm]; exact haD) (by linarith) ?_ happ
      show |(resp lam θ ω u k a s).1| ≤ _
      rw [← hF]; exact (hwhole ω n1).1
    have hfb : |(f : ℝ)| ≤ M1 * Q m := by
      have h1 := (L8b1_point n2 (a := a) (c := s) ha0 (hSk _ hsb)).2
      rw [hG] at h1
      have h2 : |((s : ℝ) - a) / (k + 1)| ≤ 2 * (S0 + A) * Q m := by
        have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
        have h3 : |(s : ℝ) - a| ≤ (S0 + A) * D := by
          refine le_trans (abs_sub _ _) ?_
          linarith
        have h4 : (m : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by
          have : (m : ℝ) ≤ 2 * k := by exact_mod_cast h2k
          linarith
        have h5 : D ≤ 2 * Q m * ((k : ℝ) + 1) := by
          rw [hDm]; linarith only [mul_le_mul_of_nonneg_right h4 hQm0.le]
        have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ S0 + A by linarith)
        linarith only [h3, h6]
      have h3 := abs_sub_abs_le_abs_sub (f : ℝ) (((s : ℝ) - a) / (k + 1))
      have h4 := mul_le_mul_of_nonneg_left hQkm hC20
      rw [hM1]; linarith only [h1, h2, h3, h4]
    have hQmD : Q m ≤ D := by
      have : η * D ≤ 1 * D := mul_le_mul_of_nonneg_right hη1 hD0.le
      linarith
    have hr : |((s - f : ℤ) : ℝ) - c| ≤ K * D := by
      have h1 : |((s - f : ℤ) : ℝ) - c| ≤ |(s : ℝ)| + |(f : ℝ)| + |(c : ℝ)| := by
        push_cast
        exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have h2 := mul_le_mul_of_nonneg_left hQmD hM10
      rw [hK]; linarith only [h1, h2, hsb, hfb, hcD, hD0]
    have h3 := (L8b1_point n3 (a := s - f) (c := c) (hr.trans (hreach l hl1' hlm hl1))
      (by rw [sub_self, abs_zero]; exact le_trans (abs_nonneg _) hcl)).1
    rw [hFS] at h3
    have hQl : C3 * Q l ≤ C3 * Q m := mul_le_mul_of_nonneg_left (hmono l hl1' hlm) hC30
    have hrc : |((s - f : ℤ) : ℝ) - c| ≤ 3 * η * (M1 + C3) * D := by
      have hl0 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      have h4 : |(((s - f : ℤ) : ℝ) - c) / (l + 1)| ≤ (M1 + C3) * Q m := by
        have h5 := abs_sub_abs_le_abs_sub ((((s - f : ℤ) : ℝ) - c) / (l + 1)) (-(f : ℝ))
        rw [abs_neg, abs_sub_comm ((((s - f : ℤ) : ℝ) - c) / (l + 1))] at h5
        linarith only [h3, h5, hQl, hfb]
      rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0] at h4
      have h6 : (l : ℝ) + 1 ≤ 3 * η * ((m : ℝ) + 1) := by linarith only [hl2, hηm, hη]
      have h7 := mul_le_mul_of_nonneg_left h6
        (show 0 ≤ (M1 + C3) * Q m from mul_nonneg (by linarith) hQm0.le)
      refine h4.trans (h7.trans (le_of_eq ?_))
      rw [hDm]; ring
    have hsc : |(s : ℝ) - c| ≤ η * (4 * M1 + 3 * C3) * D := by
      have h4 : (s : ℝ) - c = (((s - f : ℤ) : ℝ) - c) + f := by push_cast; ring
      rw [h4]
      refine (abs_add_le _ _).trans ?_
      have h5 := mul_le_mul_of_nonneg_left hQD hM10
      linarith only [hrc, hfb, h5]
    refine hsc.trans ?_
    have h6 := mul_le_mul_of_nonneg_left hC3L hη.le
    have h7 := mul_le_mul_of_nonneg_right h6 hD0.le
    refine h7.trans (le_of_eq ?_)
    rw [hL, hD]; ring
  · -- short portion on the left
    obtain ⟨l, hl⟩ : ∃ x : ℕ, x = m - k := ⟨_, rfl⟩
    have hl1' : 1 ≤ l := by omega
    have hlm : l ≤ m := by omega
    have hkm' : k ≤ m := by omega
    have h2l : m ≤ 2 * l := by
      have h1 : (k : ℝ) * 2 ≤ m := by
        have : η * m ≤ 1 / 4 * m := mul_le_mul_of_nonneg_right hη4 (by positivity)
        linarith
      have h2 : k * 2 ≤ m := by exact_mod_cast h1
      omega
    have hDl := hhalf l hl1' hlm h2l
    have hDl0 : 0 ≤ bigD Q l := by linarith
    have hH2l : 4 * S0 * bigD Q l ≤ H2 * t * bigD Q l := by
      rw [hH2]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) ht1) hDl0
    have hSl : ∀ x : ℝ, |x| ≤ S0 * D → |x - 0| ≤ H2 * t * bigD Q l := by
      intro x hx
      rw [sub_zero]
      refine hx.trans (le_trans ?_ hH2l)
      linarith only [mul_le_mul_of_nonneg_left hDl (show 0 ≤ S0 by linarith)]
    have h00 : |(0 : ℝ)| ≤ H2 * t * bigD Q l := by
      rw [abs_zero]; exact le_trans (by positivity) hH2l
    have P2 := hq2 n Q hS hQ2 l hl1' (hlm.trans hmn) θ (u + k) t 0 0 ht1 h00 h00
    rw [← hC2] at P2
    have hak : |(a : ℝ)| ≤ H3 * t * bigD Q k := by
      refine haD.trans (le_trans ?_ (hreach k hk hkm' hk1))
      exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hD0.le
    have P3 := hq3 n Q hS hQ3 k hk (hkm'.trans hmn) θ u t a a ht1 hak hak
    rw [← hC3] at P3
    refine hunion _ E1 _ _ ?_ P1 P2 P3
    filter_upwards [solve lam hlam, cut lam hlam] with ω hsol hcut hbad
    by_contra hcon
    rw [not_or, not_or] at hcon
    obtain ⟨n1, n2, n3⟩ := hcon
    apply not_lt.2 _ hbad
    have hc4 := hcut θ u k m hk hkm a c
    dsimp only at hc4
    obtain ⟨s, hs⟩ : ∃ x : ℤ, x = (cutInt lam θ ω u k m a c).1 := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ x : ℤ, x = (cutInt lam θ ω u k m a c).2 := ⟨_, rfl⟩
    rw [← hs, ← hf, ← hl] at hc4
    rw [← hs]
    try rw [← hf]
    obtain ⟨_, hH, hJ, hresp⟩ := hc4
    have hG : (resp lam θ ω u k a s).2 = (f : ℝ) := by
      rw [← (L8b1_respI _ _ _ _ _ _ _).2]; exact_mod_cast hH
    have hFS : (resp lam θ ω (u + k) l (s - f) c).1 = -(f : ℝ) := by
      rw [hH] at hJ
      rw [← (L8b1_respI _ _ _ _ _ _ _).1]
      have : (respI lam θ ω (u + k) l (s - f) c).1 = -f := by omega
      exact_mod_cast this
    have hGw : (resp lam θ ω u m a c).2 = (resp lam θ ω (u + k) l (s - f) c).2 := by
      rw [hresp]
    have hc0 : |(c : ℝ) - 0| ≤ H2 * t * bigD Q l :=
      hSl _ (hcD.trans (mul_le_mul_of_nonneg_right hAS0 hD0.le))
    have hQlm : Q l ≤ Q m := hmono l hl1' hlm
    have happ : ∀ v : ℤ, |(v : ℝ)| ≤ S0 * D →
        |(resp lam θ ω (u + k) l v c).2 - ((c : ℝ) - v) / (l + 1)| ≤ C2 * Q m := by
      intro v hv
      exact (L8b1_point n2 (a := v) (c := c) (hSl _ hv) hc0).2.trans
        (mul_le_mul_of_nonneg_left hQlm hC20)
    have hrb : |((s - f : ℤ) : ℝ)| ≤ S0 * D := by
      rw [hDm] at happ ⊢
      refine L8b1_trap (fun v => (resp lam θ ω (u + k) l v c).2) ((hsol θ (u + k) l).2.2.1 c)
        (s - f) c l m hlm (Q m) A S0 C2 (2 * A + C1) hQm hA hC20 (by positivity) (by rw [← hDm]; exact hcD)
        (by linarith) ?_ happ
      show |(resp lam θ ω (u + k) l (s - f) c).2| ≤ _
      rw [← hGw]; exact (hwhole ω n1).2
    have hfb : |(f : ℝ)| ≤ M1 * Q m := by
      have h1 := (L8b1_point n2 (a := s - f) (c := c) (hSl _ hrb) hc0).1
      rw [hFS] at h1
      have h2 : |(((s - f : ℤ) : ℝ) - c) / (l + 1)| ≤ 2 * (S0 + A) * Q m := by
        have hl0 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
        rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
        have h3 : |((s - f : ℤ) : ℝ) - c| ≤ (S0 + A) * D := by
          refine le_trans (abs_sub _ _) ?_
          linarith
        have h4 : (m : ℝ) + 1 ≤ 2 * ((l : ℝ) + 1) := by
          have : (m : ℝ) ≤ 2 * l := by exact_mod_cast h2l
          linarith
        have h5 : D ≤ 2 * Q m * ((l : ℝ) + 1) := by
          rw [hDm]; linarith only [mul_le_mul_of_nonneg_right h4 hQm0.le]
        have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ S0 + A by linarith)
        linarith only [h3, h6]
      have h3 := abs_sub_abs_le_abs_sub (-(f : ℝ)) ((((s - f : ℤ) : ℝ) - c) / (l + 1))
      rw [abs_neg] at h3
      have h4 := mul_le_mul_of_nonneg_left hQlm hC20
      rw [hM1]; linarith only [h1, h2, h3, h4]
    have hQmD : Q m ≤ D := by
      have : η * D ≤ 1 * D := mul_le_mul_of_nonneg_right hη1 hD0.le
      linarith
    have hsa : |(s : ℝ) - a| ≤ K * D := by
      have h1 : |(s : ℝ) - a| ≤ |((s - f : ℤ) : ℝ)| + |(f : ℝ)| + |(a : ℝ)| := by
        have h4 : (s : ℝ) - a = ((s - f : ℤ) : ℝ) + f - a := by push_cast; ring
        rw [h4]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have h2 := mul_le_mul_of_nonneg_left hQmD hM10
      rw [hK]; linarith only [h1, h2, hrb, hfb, haD, hD0]
    have h3 := (L8b1_point n3 (a := a) (c := s)
      (by rw [sub_self, abs_zero]; exact le_trans (abs_nonneg _) hak)
      (hsa.trans (hreach k hk hkm' hk1))).2
    rw [hG] at h3
    have hQk : C3 * Q k ≤ C3 * Q m := mul_le_mul_of_nonneg_left (hmono k hk hkm') hC30
    have hsa' : |(s : ℝ) - a| ≤ 3 * η * (M1 + C3) * D := by
      have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h4 : |((s : ℝ) - a) / (k + 1)| ≤ (M1 + C3) * Q m := by
        have h5 := abs_sub_abs_le_abs_sub (((s : ℝ) - a) / (k + 1)) (f : ℝ)
        rw [abs_sub_comm (((s : ℝ) - a) / (k + 1))] at h5
        linarith only [h3, h5, hQk, hfb]
      rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0] at h4
      have h6 : (k : ℝ) + 1 ≤ 3 * η * ((m : ℝ) + 1) := by linarith only [hk2, hηm, hη]
      have h7 := mul_le_mul_of_nonneg_left h6
        (show 0 ≤ (M1 + C3) * Q m from mul_nonneg (by linarith) hQm0.le)
      refine h4.trans (h7.trans (le_of_eq ?_))
      rw [hDm]; ring
    have hra : |((s - f : ℤ) : ℝ) - a| ≤ η * (4 * M1 + 3 * C3) * D := by
      have h4 : ((s - f : ℤ) : ℝ) - a = ((s : ℝ) - a) - f := by push_cast; ring
      rw [h4]
      refine (abs_sub _ _).trans ?_
      have h5 := mul_le_mul_of_nonneg_left hQD hM10
      linarith only [hsa', hfb, h5]
    refine hra.trans ?_
    have h6 := mul_le_mul_of_nonneg_left hC3L hη.le
    have h7 := mul_le_mul_of_nonneg_right h6 hD0.le
    refine h7.trans (le_of_eq ?_)
    rw [hL, hD]; ring

#print axioms L8b1_holds

end ArwHyper
