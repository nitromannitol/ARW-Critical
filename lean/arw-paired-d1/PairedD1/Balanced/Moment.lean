/-
The uniform exponential moments, lines 869-874: the inputs at the `K` cuts are bounded, the
residual is at most twice the sum of the largest residuals on the `K` intervals, these are
independent, then exponential Markov and integration of the tail.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import PairedD1.LimitFamily.Basics

open MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped ENNReal

namespace ArwHyper

/-- Exponential moment from a tail bound at the integers. No measurability is needed. -/
theorem MomentStmt_exp_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (hμ : μ Set.univ ≤ 1)
    (X : Ω → ℝ) {α β A : ℝ} (hα : 0 ≤ α) (hβ : α + 1 / 2 ≤ β) (hA : 0 ≤ A)
    (htail : ∀ k : ℕ, 1 ≤ k → μ {ω | (k : ℝ) < X ω} ≤ ENNReal.ofReal (A * Real.exp (-(β * k)))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α * X ω)) ∂μ
      ≤ ENNReal.ofReal (Real.exp α * (1 + 2 * A)) := by
  set S : ℕ → Set Ω := fun j => toMeasurable μ {ω | ((j + 1 : ℕ) : ℝ) < X ω} with hS
  set w : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (Real.exp (α * (((j + 1 : ℕ) : ℝ) + 1))) with hw
  have hSm : ∀ j, MeasurableSet (S j) := fun j => measurableSet_toMeasurable _ _
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (α * X ω))
      ≤ ENNReal.ofReal (Real.exp α) + ∑' j, (S j).indicator (fun _ => w j) ω := by
    intro ω
    rcases le_or_gt (X ω) 1 with h | h
    · refine le_add_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      exact mul_le_of_le_one_right hα h
    · refine le_add_left ?_
      have h2 : 2 ≤ ⌈X ω⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h)
      set j := ⌈X ω⌉₊ - 2 with hj
      have hjc : ((j + 1 : ℕ) : ℝ) + 1 = (⌈X ω⌉₊ : ℝ) := by
        have : j + 1 + 1 = ⌈X ω⌉₊ := by omega
        exact_mod_cast this
      have hmem : ω ∈ S j := by
        refine subset_toMeasurable _ _ ?_
        show ((j + 1 : ℕ) : ℝ) < X ω
        exact Nat.lt_ceil.1 (by omega)
      refine le_trans ?_ (ENNReal.le_tsum j)
      rw [Set.indicator_of_mem hmem]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hα))
      rw [hjc]
      exact Nat.le_ceil _
  set r : ℝ := Real.exp (-(1 / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr23 : r ≤ 2 / 3 := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    rw [hr, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hr1 : r < 1 := lt_of_le_of_lt hr23 (by norm_num)
  have hterm : ∀ j, ∫⁻ ω, (S j).indicator (fun _ => w j) ω ∂μ
      ≤ ENNReal.ofReal (Real.exp α * A * r * r ^ j) := by
    intro j
    rw [lintegral_indicator_const (hSm j), hS]
    simp only [measure_toMeasurable]
    refine (mul_le_mul' le_rfl (htail (j + 1) (by omega))).trans ?_
    rw [hw]
    simp only
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp α * A * r * r ^ j
        = A * (Real.exp α * Real.exp (-(1 / 2) * ((j + 1 : ℕ) : ℝ))) := by
      have : r * r ^ j = Real.exp (-(1 / 2) * ((j + 1 : ℕ) : ℝ)) := by
        rw [← pow_succ', hr, ← Real.exp_nat_mul]
        congr 1
        ring
      rw [← this]
      ring
    rw [e, mul_left_comm, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
    have hk : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hβ hk]
  have hsum : ∑' j, ENNReal.ofReal (Real.exp α * A * r * r ^ j)
      ≤ ENNReal.ofReal (Real.exp α * (2 * A)) := by
    have hc : 0 ≤ Real.exp α * A * r := mul_nonneg (mul_nonneg (Real.exp_pos _).le hA) hr0
    have hs : Summable fun j : ℕ => Real.exp α * A * r * r ^ j :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hc (pow_nonneg hr0 j)) hs,
      tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : r * (1 - r)⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith
    calc Real.exp α * A * r * (1 - r)⁻¹ = Real.exp α * A * (r * (1 - r)⁻¹) := by ring
      _ ≤ Real.exp α * A * 2 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.exp_pos _).le hA)
      _ = Real.exp α * (2 * A) := by ring
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (α * X ω)) ∂μ
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp α) + ∑' j, (S j).indicator (fun _ => w j) ω) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp α) * μ Set.univ
          + ∑' j, ∫⁻ ω, (S j).indicator (fun _ => w j) ω ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_tsum fun j => (measurable_const.indicator (hSm j)).aemeasurable]
    _ ≤ ENNReal.ofReal (Real.exp α) + ENNReal.ofReal (Real.exp α * (2 * A)) :=
        add_le_add ((mul_le_mul' le_rfl hμ).trans (mul_one _).le)
          ((ENNReal.tsum_le_tsum hterm).trans hsum)
    _ = ENNReal.ofReal (Real.exp α * (1 + 2 * A)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le
          (mul_nonneg (Real.exp_pos _).le (by linarith))]
        congr 1
        ring

theorem MomentStmt_holds (𝓜 : Set Model) : MomentStmt 𝓜 := by
  intro hga hres hshift hcut hgl hlin hloc hsup hind hbox hsolve lam b B P hlam hb hbB hB hP
  have hc : Consts 𝓜 lam b B := ⟨hlam, hb, hbB, hB⟩
  have : IsProbabilityMeasure (lawLeft lam) := inferInstance
  set p : ℝ := max P 1 with hp
  have hp1 : 1 ≤ p := le_max_right _ _
  have hp0 : 0 < p := by linarith
  obtain ⟨C3, hC3, hloc'⟩ := hloc hsolve hshift hcut hbox lam b B hc
  obtain ⟨C1, hC1, hsup'⟩ := hsup hshift hbox lam b B hc C3 hC3
  -- the number of pieces
  set E : ℝ := 16 * p * C1 with hE
  have hE0 : 0 < E := by positivity
  set K : ℕ := max 2 ⌈2 * E ^ (1 / b)⌉₊ with hKdef
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKb : (2 / (K : ℝ)) ^ b ≤ E⁻¹ := by
    have h1 : 2 * E ^ (1 / b) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have hEb : 0 < E ^ (1 / b) := Real.rpow_pos_of_pos hE0 _
    have h2 : 2 / (K : ℝ) ≤ (E ^ (1 / b))⁻¹ := by
      rw [div_le_iff₀ hK0, ← div_eq_inv_mul, le_div_iff₀ hEb]
      exact h1
    refine (Real.rpow_le_rpow (div_nonneg (by norm_num) hK0.le) h2 hb.le).trans (le_of_eq ?_)
    rw [Real.inv_rpow hEb.le, ← Real.rpow_mul hE0.le, one_div_mul_cancel hb.ne',
      Real.rpow_one]
  obtain ⟨Q1, hQ1⟩ := hloc' K hK2
  obtain ⟨Q2, hQ2⟩ := hsup' K hK2
  set L : ℝ := Real.log (2 + K) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  set D : ℝ := Real.exp (1 / 2) * 3 * Real.exp (L / 2) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨Real.exp p * (1 + 2 * (1 + D ^ K)), max Q1 Q2, 2 * K,
    fun n Q hsc hQ0 m hm hm1 hmn θ => ?_⟩
  have hQm : 0 < Q m := hsc.pos m hm1 hmn
  set s : ℕ → ℕ := fun i => i * m / K with hs
  set ℓ : ℕ → ℕ := fun i => (i + 1) * m / K - i * m / K with hℓ
  -- lengths of the pieces
  have hmK : 2 ≤ m / K := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hlen : ∀ i, m / K ≤ ℓ i ∧ ℓ i ≤ m / K + 1 := by
    intro i
    have h := Nat.add_div (a := i * m) (b := m) (c := K) (by omega)
    have e : (i + 1) * m = i * m + m := by ring
    simp only [hℓ, e]
    rw [h]
    split_ifs <;> omega
  have hstep : ∀ i, s i < s (i + 1) := by
    intro i
    have h := (hlen i).1
    simp only [hℓ] at h
    simp only [hs]
    omega
  have hℓ1 : ∀ i, 1 ≤ ℓ i := fun i => le_trans (by omega) (hlen i).1
  have hℓK : ∀ i, ℓ i * K ≤ 2 * m := by
    intro i
    have h1 : ℓ i ≤ 2 * (m / K) := le_trans (hlen i).2 (by omega)
    calc ℓ i * K ≤ 2 * (m / K) * K := Nat.mul_le_mul_right _ h1
      _ = 2 * (m / K * K) := by ring
      _ ≤ 2 * m := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hℓm : ∀ i, ℓ i ≤ m := by
    intro i
    have h1 : ℓ i * 2 ≤ ℓ i * K := Nat.mul_le_mul_left _ hK2
    have := hℓK i
    omega
  have hratio : ∀ i, Q (ℓ i) ≤ E⁻¹ * Q m := by
    intro i
    have h := (hsc.ratio (ℓ i) m (hℓ1 i) (hℓm i) hmn).2
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have h2 : (ℓ i : ℝ) / m ≤ 2 / K := by
      rw [div_le_div_iff₀ hm0 hK0]
      exact_mod_cast hℓK i
    have h3 := (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hm0.le) h2 hb.le).trans hKb
    exact (div_le_iff₀ hQm).1 (h.trans h3)
  have hQℓ : ∀ i, 0 < Q (ℓ i) := fun i => hsc.pos _ (hℓ1 i) ((hℓm i).trans hmn)
  -- the tail of the residual
  have htail : ∀ k : ℕ, 1 ≤ k → lawLeft lam {ω | (k : ℝ) < errZero lam θ ω m / Q m}
      ≤ ENNReal.ofReal ((1 + D ^ K) * Real.exp (-(3 * p * k))) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    set t : ℝ := 4 * p * k with ht
    have hpk : 1 ≤ p * k := one_le_mul_of_one_le_of_one_le hp1 hk1
    have ht1 : 1 ≤ t := by rw [ht]; nlinarith
    set R : ℝ := C3 * K ^ 3 * t * bigD Q m with hR
    set Z : Fin K → LineEnv → ℝ := fun i ω => boxSup lam θ ω (s i.1 : ℕ) (ℓ i.1) R with hZ
    obtain ⟨hZm, hZi⟩ := hind hshift lam hlam θ R m K
    set c : ℝ := 8 * p / Q m with hcdef
    have hg : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (c * z)) :=
      (Real.measurable_exp.comp (measurable_id.const_mul c)).ennreal_ofReal
    set F : Fin K → LineEnv → ℝ≥0∞ := fun i ω => ENNReal.ofReal (Real.exp (c * Z i ω)) with hF
    have hFm : ∀ i, Measurable (F i) := fun i => hg.comp (hZm i)
    have hFi : iIndepFun F (lawLeft lam) := hZi.comp (fun _ z => ENNReal.ofReal (Real.exp (c * z)))
      (fun _ => hg)
    -- one piece
    have hone : ∀ i : Fin K, ∫⁻ ω, F i ω ∂lawLeft lam
        ≤ ENNReal.ofReal (D * Real.exp (2 * p * k / K ^ 2)) := by
      intro i
      set q : ℝ := Q (ℓ i.1) with hq
      have hq0 : 0 < q := hQℓ i.1
      set a : ℝ := t / K ^ 2 + L with ha
      set Y : LineEnv → ℝ := fun ω => Z i ω / (C1 * q) - a with hY
      set μi : ℝ := c * (C1 * q) with hμi
      have hμ0 : 0 ≤ μi := by
        have : 0 ≤ c := by rw [hcdef]; exact div_nonneg (by linarith) hQm.le
        exact mul_nonneg this (mul_nonneg hC1.le hq0.le)
      have hμ12 : μi ≤ 1 / 2 := by
        have h1 := hratio i.1
        rw [← hq] at h1
        have h2 : μi ≤ 8 * p / Q m * (C1 * (E⁻¹ * Q m)) := by
          rw [hμi, hcdef]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC1.le)
            (div_nonneg (by linarith) hQm.le)
        refine h2.trans (le_of_eq ?_)
        rw [hE]
        field_simp
        ring
      have hYt : ∀ j : ℕ, 1 ≤ j → lawLeft lam {ω | (j : ℝ) < Y ω}
          ≤ ENNReal.ofReal (1 * Real.exp (-(1 * j))) := by
        intro j hj
        have hset : {ω | (j : ℝ) < Y ω} = {ω | C1 * q * ((j : ℝ) + t / K ^ 2 + L) < Z i ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq, hY]
          rw [lt_sub_iff_add_lt, lt_div_iff₀ (mul_pos hC1 hq0), mul_comm, ha, add_assoc]
        rw [hset, one_mul, one_mul]
        exact hQ2 n Q m hsc (le_trans (le_max_right _ _) hQ0) hm hmn θ t j ht1
          (by exact_mod_cast hj) i.1 i.2
      have hmom := MomentStmt_exp_tail (lawLeft lam) measure_univ.le Y hμ0
        (show μi + 1 / 2 ≤ 1 by linarith) zero_le_one hYt
      have hFY : ∀ ω, F i ω = ENNReal.ofReal (Real.exp (μi * a))
          * ENNReal.ofReal (Real.exp (μi * Y ω)) := by
        intro ω
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp only [hF]
        congr 2
        simp only [hY, hμi]
        field_simp
        ring
      rw [lintegral_congr hFY, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl hmom).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : μi * a ≤ 2 * p * k / K ^ 2 + L / 2 := by
        have h3 : μi * (t / K ^ 2) ≤ 1 / 2 * (t / K ^ 2) :=
          mul_le_mul_of_nonneg_right hμ12 (div_nonneg (by linarith) (by positivity))
        have h4 : μi * L ≤ 1 / 2 * L := mul_le_mul_of_nonneg_right hμ12 hL0
        have e : 1 / 2 * (t / K ^ 2) = 2 * p * k / K ^ 2 := by rw [ht]; ring
        rw [ha, mul_add]
        linarith
      have h2 : Real.exp μi ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hμ12
      calc Real.exp (μi * a) * (Real.exp μi * (1 + 2 * 1))
          ≤ Real.exp (2 * p * k / K ^ 2 + L / 2) * (Real.exp (1 / 2) * (1 + 2 * 1)) :=
            mul_le_mul (Real.exp_le_exp.2 h1) (mul_le_mul_of_nonneg_right h2 (by norm_num))
              (mul_nonneg (Real.exp_pos _).le (by norm_num)) (Real.exp_pos _).le
        _ = D * Real.exp (2 * p * k / K ^ 2) := by rw [hD, Real.exp_add]; ring
    -- all pieces
    have hprod : ∫⁻ ω, ∏ i, F i ω ∂lawLeft lam ≤ ENNReal.ofReal (D ^ K * Real.exp (p * k)) := by
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ F hFi hFm]
      refine (Finset.prod_le_prod fun i _ => hone i).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (mul_nonneg hD0.le (Real.exp_pos _).le), mul_pow,
        ← Real.exp_nat_mul]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (pow_nonneg hD0.le _))
      have e : (K : ℝ) * (2 * p * k / K ^ 2) = p * k * (2 / K) := by
        field_simp
      have h2 : (2 : ℝ) / K ≤ 1 := (div_le_one hK0).2 (by exact_mod_cast hK2)
      rw [e]
      exact mul_le_of_le_one_right (by positivity) h2
    have hMarkov : lawLeft lam {ω | ENNReal.ofReal (Real.exp t) ≤ ∏ i, F i ω}
        ≤ ENNReal.ofReal (D ^ K * Real.exp (-(3 * p * k))) := by
      have h := (mul_meas_ge_le_lintegral (μ := lawLeft lam)
        (Finset.measurable_prod Finset.univ fun i _ => hFm i)
        (ENNReal.ofReal (Real.exp t))).trans hprod
      have h2 : ENNReal.ofReal (D ^ K * Real.exp (p * k))
          = ENNReal.ofReal (Real.exp t) * ENNReal.ofReal (D ^ K * Real.exp (-(3 * p * k))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add, ht]
        congr 3
        ring
      rw [h2] at h
      exact (ENNReal.mul_le_mul_iff_right (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).1 h
    -- the event of the residual
    have hbad := hQ1 n Q m hsc (le_trans (le_max_left _ _) hQ0) hm hmn θ t ht1
    have hglue := hlin hga hres hcut hgl lam hlam
    set bad : Set LineEnv := {ω | ∃ i ≤ K, C3 * K ^ 3 * t * bigD Q m
        < |(cutC lam θ ω m 0 0 (i * m / K) : ℝ)|
          ∨ C3 * K ^ 3 * t * bigD Q m < |(cutA lam θ ω m 0 0 (i * m / K) : ℝ)|} with hbaddef
    have hsub : ∀ᵐ ω ∂lawLeft lam, (k : ℝ) < errZero lam θ ω m / Q m →
        ω ∈ bad ∪ {ω | ENNReal.ofReal (Real.exp t) ≤ ∏ i, F i ω} := by
      filter_upwards [hglue] with ω hω hk'
      by_cases hb' : ω ∈ bad
      · exact Or.inl hb'
      right
      have hbox' : ∀ i ≤ K, |(cutC lam θ ω m 0 0 (i * m / K) : ℝ)| ≤ R
          ∧ |(cutA lam θ ω m 0 0 (i * m / K) : ℝ)| ≤ R := by
        intro i hi
        constructor
        · exact not_lt.1 fun h => hb' ⟨i, hi, Or.inl h⟩
        · exact not_lt.1 fun h => hb' ⟨i, hi, Or.inr h⟩
      have hmem : ∀ x : ℤ, |(x : ℝ)| ≤ R → x ∈ Finset.Icc (-⌊R⌋) ⌊R⌋ := by
        intro x hx
        obtain ⟨h1, h2⟩ := abs_le.1 hx
        refine Finset.mem_Icc.2 ⟨?_, Int.le_floor.2 h2⟩
        have : -x ≤ ⌊R⌋ := Int.le_floor.2 (by push_cast; linarith)
        omega
      have h0 := hω θ m K s (by simp [hs])
        (by simp only [hs]; exact Nat.mul_div_cancel_left _ (by omega)) (fun i _ => hstep i) 0 0
      have herr : errZero lam θ ω m = resAt lam θ ω 0 m 0 0 := by
        simp [errZero, resAt]
      have hle : errZero lam θ ω m ≤ 2 * ∑ i : Fin K, Z i ω := by
        rw [herr, Fin.sum_univ_eq_sum_range (fun i => boxSup lam θ ω (s i : ℕ) (ℓ i) R) K]
        refine h0.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_)
          (by norm_num))
        have hi' : i < K := Finset.mem_range.1 hi
        unfold boxSup
        rw [Finset.le_fold_max]
        right
        refine ⟨(cutA lam θ ω m 0 0 (s i), cutC lam θ ω m 0 0 (s (i + 1))),
          Finset.mem_product.2 ⟨hmem _ (hbox' i hi'.le).2, hmem _ (hbox' (i + 1) hi').1⟩,
          le_rfl⟩
      simp only [Set.mem_ofPred_eq, hF]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
        ← Finset.mul_sum]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : (k : ℝ) * Q m < 2 * ∑ i : Fin K, Z i ω :=
        lt_of_lt_of_le ((lt_div_iff₀ hQm).1 hk') hle
      have e : c * ∑ i : Fin K, Z i ω = 4 * p * ((2 * ∑ i : Fin K, Z i ω) / Q m) := by
        rw [hcdef]; ring
      rw [e, ht]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hQm).2 h1.le) (by linarith)
    have hfirst : lawLeft lam bad ≤ ENNReal.ofReal (Real.exp (-(3 * p * k))) := by
      refine hbad.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      rw [ht]
      nlinarith
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hfirst hMarkov).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg hD0.le _) (Real.exp_pos _).le)]
    congr 1
    ring
  have hmain := MomentStmt_exp_tail (lawLeft lam) measure_univ.le
    (fun ω => errZero lam θ ω m / Q m) (α := p) (β := 3 * p) hp0.le (by linarith)
    (add_nonneg zero_le_one (pow_nonneg hD0.le K)) htail
  refine le_trans (lintegral_mono fun ω => ?_) hmain
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h0 : 0 ≤ errZero lam θ ω m := by
    unfold errZero bigger
    exact le_max_of_le_left (abs_nonneg _)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg h0 hQm.le)

end ArwHyper
