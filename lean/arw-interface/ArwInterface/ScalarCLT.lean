/-
The central limit theorem for the odometer at one site.

The noise which is made by the additions and by the first `m_j` signs is a sum of independent
bounded terms of total variance `1`, after division by `√v`. The odometer, centred and divided by
its standard deviation, differs from this sum by a term which tends to `0` in `L^2`.
-/
import ArwInterface.VarModel

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology NNReal

namespace ArwInterface

open Process

namespace ScalarPf

/-! ### Sums -/

lemma sum_fin_succ (n : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin n, f (j + 1) = ∑ j ∈ Finset.Icc 1 n, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j + 1))]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

lemma cast_mNat {n j : ℕ} (h : j ≤ n) : (mNat n j : ℝ) = m n j := by
  have h' : j ≤ n + 1 := by omega
  simp [mNat, m, Nat.cast_sub h']

lemma signCoef_eq_a (n i j : ℕ) : signCoef n i j = a n i j := by
  unfold signCoef a
  split_ifs <;> ring

/-! ### One index `n` -/

variable (Φ : Process) (n i : ℕ)

/-- The term of one of the independent variables, before the division by `√v`. -/
noncomputable def kern : Indep n → ℤ → ℝ
  | .inl _, z => G n i z.toNat - m n i / n
  | .inr q, z => a n i (q.1 + 1) * z

noncomputable def Z (q : Indep n) (ω : Φ.Ω n) : ℝ :=
  kern n i q (indepVar Φ n q ω) / Real.sqrt (varMain n i)

noncomputable def W (ω : Φ.Ω n) : ℝ := ∑ q, Z Φ n i q ω

noncomputable def T (ω : Φ.Ω n) : ℝ :=
  ((Φ.u n i ω : ℝ) - m n i) / Real.sqrt (variance (fun ω => (Φ.u n i ω : ℝ)) (Φ.P n))

variable {Φ n i}

lemma measurable_indepVar (hb : Basic Φ) (q : Indep n) : Measurable (indepVar Φ n q) := by
  cases q with
  | inl r => exact (measurable_of_countable (Nat.cast : ℕ → ℤ)).comp ((hb n).2.1 r).2.1
  | inr q => exact (hb n).2.2.1 _ _

lemma measurable_Z (hb : Basic Φ) (q : Indep n) : Measurable (Z Φ n i q) :=
  ((measurable_of_countable (kern n i q)).comp (measurable_indepVar hb q)).div_const _

lemma iIndepFun_Z (hind : Independence Φ) : iIndepFun (Z Φ n i) (Φ.P n) :=
  (hind n).1.comp (fun q z => kern n i q z / Real.sqrt (varMain n i))
    (fun _ => measurable_of_countable _)

/-! ### The laws of the terms -/

lemma integral_addition (hb : Basic Φ) (hind : Independence Φ) {r : ℕ} (hr : r < n)
    (g : ℕ → ℝ) :
    ∫ ω, g (Φ.X n r ω) ∂Φ.P n = (∑ j ∈ Finset.Icc 1 n, g j) / n := by
  have := (hb n).1
  have hX : Measurable (Φ.X n r) := ((hb n).2.1 r).2.1
  have hmeas : ∀ j, MeasurableSet {ω | Φ.X n r ω = j} :=
    fun j => hX (measurableSet_singleton j)
  have hae : (fun ω => g (Φ.X n r ω)) =ᵐ[Φ.P n] fun ω =>
      ∑ j ∈ Finset.Icc 1 n, Set.indicator {ω | Φ.X n r ω = j} (fun _ => g j) ω := by
    filter_upwards [(hb n).2.2.2] with ω hω
    have hmem := hω.2.2.1 r hr
    refine ((Finset.sum_eq_single_of_mem _ hmem fun j _ hj => ?_).trans ?_).symm
    · exact Set.indicator_of_notMem (s := {ω' | Φ.X n r ω' = j}) (fun h => hj (Eq.symm h)) _
    · exact Set.indicator_of_mem (s := {ω' | Φ.X n r ω' = Φ.X n r ω}) rfl _
  rw [integral_congr_ae hae, integral_finsetSum _ fun j _ =>
    (integrable_const (g j)).indicator (hmeas j), Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_indicator_const _ (hmeas j), measureReal_def, (hind n).2.1 r hr j hj,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, inv_mul_eq_div]

lemma ae_sig (hb : Basic Φ) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) (k : ℕ) :
    ∀ᵐ ω ∂Φ.P n, Φ.sig n j k ω = 1 ∨ Φ.sig n j k ω = -1 := by
  filter_upwards [(hb n).2.2.2] with ω hω
  exact hω.2.2.2 j hj k

lemma integral_sign (hb : Basic Φ) (hind : Independence Φ) {j k : ℕ}
    (hj : j ∈ Finset.Icc 1 n) (hk : k < mNat n j) :
    ∫ ω, (Φ.sig n j k ω : ℝ) ∂Φ.P n = 0 := by
  have := (hb n).1
  have hmeas : ∀ z : ℤ, MeasurableSet {ω | Φ.sig n j k ω = z} :=
    fun z => (hb n).2.2.1 j k (measurableSet_singleton z)
  have hae : (fun ω => (Φ.sig n j k ω : ℝ)) =ᵐ[Φ.P n] fun ω =>
      Set.indicator {ω | Φ.sig n j k ω = 1} (fun _ => (1 : ℝ)) ω
        - Set.indicator {ω | Φ.sig n j k ω = -1} (fun _ => (1 : ℝ)) ω := by
    filter_upwards [ae_sig hb hj k] with ω hω
    rcases hω with h | h <;> simp [h]
  have h1 := (hind n).2.2 j hj k hk
  rw [integral_congr_ae hae, integral_sub ((integrable_const _).indicator (hmeas 1))
    ((integrable_const _).indicator (hmeas (-1))), integral_indicator_const _ (hmeas 1),
    integral_indicator_const _ (hmeas (-1)), measureReal_def, measureReal_def, h1.1, h1.2,
    sub_self]

lemma Z_inl (r : Fin n) (ω : Φ.Ω n) :
    Z Φ n i (.inl r) ω = (G n i (Φ.X n r ω) - m n i / n) / Real.sqrt (varMain n i) := by
  simp [Z, kern, indepVar]

lemma integral_Z (hsums : VarSums) (hb : Basic Φ) (hind : Independence Φ)
    (hi : 1 ≤ n → i ∈ Finset.Icc 1 n) (q : Indep n) : ∫ ω, Z Φ n i q ω ∂Φ.P n = 0 := by
  cases q with
  | inl r =>
    have hn : 1 ≤ n := by have := r.2; omega
    have hi' := Finset.mem_Icc.1 (hi hn)
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hG : ∑ j ∈ Finset.Icc 1 n, G n i j = m n i := (hsums n i hi'.1 hi'.2).1
    simp_rw [Z_inl]
    rw [integral_addition hb hind r.2 fun j => (G n i j - m n i / n) / Real.sqrt (varMain n i),
      ← Finset.sum_div, Finset.sum_sub_distrib, hG, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_div_cancel₀ _ hn0, sub_self, zero_div, zero_div]
  | inr q =>
    have hj : (q.1 : ℕ) + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, q.1.2⟩
    change ∫ ω, a n i (q.1 + 1) * (Φ.sig n (q.1 + 1) q.2 ω : ℝ)
      / Real.sqrt (varMain n i) ∂Φ.P n = 0
    rw [integral_div, integral_const_mul, integral_sign hb hind hj q.2.2, mul_zero, zero_div]

lemma sum_integral_sq (hsums : VarSums) (hb : Basic Φ) (hind : Independence Φ)
    (hn : 1 ≤ n) (hi : i ∈ Finset.Icc 1 n) (hv : 0 < varMain n i) :
    ∑ q, ∫ ω, Z Φ n i q ω ^ 2 ∂Φ.P n = 1 := by
  have := (hb n).1
  have hi' := Finset.mem_Icc.1 hi
  obtain ⟨hG, hG2, ha⟩ := hsums n i hi'.1 hi'.2
  change ∑ j ∈ Finset.Icc 1 n, G n i j = m n i at hG
  change ∑ j ∈ Finset.Icc 1 n, G n i j ^ 2
    = (4 * m n i ^ 2 + 2 * m n i) / (3 * ((n : ℝ) + 1)) at hG2
  simp_rw [signCoef_eq_a] at ha
  change ∑ j ∈ Finset.Icc 1 n, a n i j ^ 2 * m n j
    = 8 * m n i ^ 2 / (3 * ((n : ℝ) + 1)) - 2 * m n i / (3 * ((n : ℝ) + 1)) - m n i at ha
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt (varMain n i) ^ 2 = varMain n i := Real.sq_sqrt hv.le
  have hadd : ∀ r : Fin n, ∫ ω, Z Φ n i (.inl r) ω ^ 2 ∂Φ.P n
      = (∑ j ∈ Finset.Icc 1 n, (G n i j - m n i / n) ^ 2) / n / varMain n i := by
    intro r
    simp_rw [Z_inl, div_pow, hs]
    rw [integral_div, integral_addition hb hind r.2 fun j => (G n i j - m n i / n) ^ 2]
  have hsign : ∀ q : Σ j : Fin n, Fin (mNat n (j + 1)),
      ∫ ω, Z Φ n i (.inr q) ω ^ 2 ∂Φ.P n = a n i (q.1 + 1) ^ 2 / varMain n i := by
    intro q
    have hj : (q.1 : ℕ) + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, q.1.2⟩
    have hae : (fun ω => Z Φ n i (.inr q) ω ^ 2) =ᵐ[Φ.P n]
        fun _ => a n i (q.1 + 1) ^ 2 / varMain n i := by
      filter_upwards [ae_sig hb hj q.2] with ω hω
      change (a n i (q.1 + 1) * (Φ.sig n (q.1 + 1) q.2 ω : ℝ)
        / Real.sqrt (varMain n i)) ^ 2 = _
      rw [div_pow, mul_pow, hs]
      rcases hω with h | h <;> simp [h]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hA : ∑ r : Fin n, ∫ ω, Z Φ n i (.inl r) ω ^ 2 ∂Φ.P n
      = (∑ j ∈ Finset.Icc 1 n, G n i j ^ 2 - m n i ^ 2 / n) / varMain n i := by
    simp_rw [hadd]
    have e : ∑ j ∈ Finset.Icc 1 n, (G n i j - m n i / n) ^ 2
        = ∑ j ∈ Finset.Icc 1 n, G n i j ^ 2 - m n i ^ 2 / n := by
      simp_rw [sub_sq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hG, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp
      ring
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e]
    field_simp
  have hB : ∑ q, ∫ ω, Z Φ n i (.inr q) ω ^ 2 ∂Φ.P n
      = (∑ j ∈ Finset.Icc 1 n, a n i j ^ 2 * m n j) / varMain n i := by
    simp_rw [hsign]
    rw [Fintype.sum_sigma, Finset.sum_div,
      ← sum_fin_succ n fun j => a n i j ^ 2 * m n j / varMain n i]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ∑ _k : Fin (mNat n (j + 1)), a n i (j + 1) ^ 2 / varMain n i = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      cast_mNat (show (j : ℕ) + 1 ≤ n from j.2)]
    ring
  rw [Fintype.sum_sum_type, hA, hB, ← add_div, div_eq_one_iff_eq hv.ne', hG2, ha]
  unfold varMain
  change _ = (4 / ((n : ℝ) + 1) - 1 / (n : ℝ)) * m n i ^ 2 - m n i
  field_simp
  ring

/-! ### The terms are small -/

lemma abs_Z_le (hbounds : VarBounds) (hb : Basic Φ) (hi : 1 ≤ n → i ∈ Finset.Icc 1 n)
    (h1 : n = 1 → varMain n i = 0) (q : Indep n) :
    ∀ᵐ ω ∂Φ.P n, |Z Φ n i q ω| ≤ 16 / Real.sqrt n := by
  have hn : 1 ≤ n := by
    cases q with
    | inl r => have := r.2; omega
    | inr q => have := q.1.2; omega
  rcases eq_or_lt_of_le hn with h | h2
  · refine ae_of_all _ fun ω => ?_
    rw [Z, h1 h.symm, Real.sqrt_zero, div_zero, abs_zero]
    positivity
  have hi' := Finset.mem_Icc.1 (hi hn)
  obtain ⟨hnm, hsm, hms, hG, ha, -, hlow⟩ := hbounds n i hi'.1 hi'.2
  change (n : ℝ) ≤ m n i at hnm
  change s n i * ((n : ℝ) + 1) / 2 ≤ m n i at hsm
  change m n i ≤ s n i * ((n : ℝ) + 1) at hms
  change ∀ j ∈ Finset.Icc 1 n, |G n i j| ≤ 2 * s n i at hG
  simp_rw [signCoef_eq_a] at ha
  have hv : 2 / 3 * m n i ^ 2 / n ≤ varMain n i := (hlow h2).1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : 0 < m n i := hn0.trans_le hnm
  have hr : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hr2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hsq : m n i / (2 * Real.sqrt n) ≤ Real.sqrt (varMain n i) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hv)
    rw [div_pow, mul_pow, hr2, div_le_div_iff₀ (by positivity) hn0]
    nlinarith [mul_nonneg (sq_nonneg (m n i)) hn0.le]
  have hsq0 : 0 < Real.sqrt (varMain n i) := lt_of_lt_of_le (by positivity) hsq
  have key : ∀ x c : ℝ, |x| ≤ c * m n i / (2 * n) → c ≤ 16 →
      |x / Real.sqrt (varMain n i)| ≤ 16 / Real.sqrt n := by
    intro x c hx hc
    rw [abs_div, abs_of_pos hsq0, div_le_iff₀ hsq0]
    refine le_trans hx (le_trans ?_ (mul_le_mul_of_nonneg_left hsq (by positivity)))
    have e : 16 / Real.sqrt n * (m n i / (2 * Real.sqrt n)) = 16 * m n i / (2 * n) := by
      rw [div_mul_div_comm, mul_left_comm (Real.sqrt n), ← sq, hr2]
    rw [e]
    gcongr
  cases q with
  | inl r =>
    filter_upwards [(hb n).2.2.2] with ω hω
    rw [Z_inl]
    refine key _ 16 ?_ le_rfl
    have hX := hω.2.2.1 r r.2
    have hsle : s n i ≤ 2 * m n i / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hmn : m n i / n ≤ 2 * s n i := by
      rw [div_le_iff₀ hn0]
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hs0 : 0 ≤ s n i := by
        have : (i : ℝ) ≤ n := by exact_mod_cast hi'.2
        exact le_min (by positivity) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h1n hs0]
    have hmn0 : 0 ≤ m n i / n := div_nonneg hm0.le hn0.le
    have h4 : |G n i (Φ.X n r ω) - m n i / n| ≤ 4 * s n i := by
      refine le_trans (abs_sub _ _) ?_
      rw [abs_of_nonneg hmn0]
      linarith [hG _ hX]
    have h5 : 2 * m n i / ((n : ℝ) + 1) ≤ 2 * m n i / n := by
      gcongr
      linarith
    have e : 16 * m n i / (2 * n) = 4 * (2 * m n i / n) := by ring
    rw [e]
    exact h4.trans (mul_le_mul_of_nonneg_left (hsle.trans h5) (by norm_num))
  | inr q =>
    have hj : (q.1 : ℕ) + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, q.1.2⟩
    filter_upwards [ae_sig hb hj q.2] with ω hω
    refine key (a n i (q.1 + 1) * (Φ.sig n (q.1 + 1) q.2 ω : ℝ)) 4 ?_ (by norm_num)
    have h2a : |a n i (q.1 + 1) * (Φ.sig n (q.1 + 1) q.2 ω : ℝ)| ≤ 2 := by
      have h1s : |(Φ.sig n (q.1 + 1) q.2 ω : ℝ)| = 1 := by rcases hω with h | h <;> simp [h]
      rw [abs_mul, h1s, mul_one]
      exact ha _ hj
    refine h2a.trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith

/-! ### The difference between the odometer and the sum -/

lemma sum_addition (n i : ℕ) (x : ℕ → ℕ) (hx : ∀ r < n, x r ∈ Finset.Icc 1 n) :
    ∑ j ∈ Finset.Icc 1 n, G n i j * (((Finset.range n).filter fun r => x r = j).card : ℝ)
      = ∑ r ∈ Finset.range n, G n i (x r) := by
  have h : ∀ j, G n i j * (((Finset.range n).filter fun r => x r = j).card : ℝ)
      = ∑ r ∈ Finset.range n, if x r = j then G n i j else 0 := by
    intro j
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (hx r (Finset.mem_range.1 hr))]

lemma W_eq (hsums : VarSums) (hn : 1 ≤ n) (hi : i ∈ Finset.Icc 1 n) (ω : Φ.Ω n)
    (hω : ∀ r < n, Φ.X n r ω ∈ Finset.Icc 1 n) :
    W Φ n i ω = (∑ j ∈ Finset.Icc 1 n, G n i j * ((Φ.H n j ω : ℝ) - 1)
      + ∑ j ∈ Finset.Icc 1 n, a n i j * (Φ.Mstar n j ω : ℝ)) / Real.sqrt (varMain n i) := by
  have hi' := Finset.mem_Icc.1 hi
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hG : ∑ j ∈ Finset.Icc 1 n, G n i j = m n i := (hsums n i hi'.1 hi'.2).1
  have hA : ∑ r : Fin n, (G n i (Φ.X n r ω) - m n i / n)
      = ∑ j ∈ Finset.Icc 1 n, G n i j * ((Φ.H n j ω : ℝ) - 1) := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hG, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn0,
      Fin.sum_univ_eq_sum_range (fun r => G n i (Φ.X n r ω)),
      ← sum_addition n i (fun r => Φ.X n r ω) hω]
    rfl
  have hJ : ∑ q : Σ j : Fin n, Fin (mNat n (j + 1)),
        a n i (q.1 + 1) * (Φ.sig n (q.1 + 1) q.2 ω : ℝ)
      = ∑ j ∈ Finset.Icc 1 n, a n i j * (Φ.Mstar n j ω : ℝ) := by
    rw [Fintype.sum_sigma, ← sum_fin_succ n fun j => a n i j * (Φ.Mstar n j ω : ℝ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ∑ k : Fin (mNat n (j + 1)), a n i (j + 1) * (Φ.sig n (j + 1) k ω : ℝ) = _
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (Φ.sig n (j + 1) k ω : ℝ)),
      Process.Mstar, Int.cast_sum]
  rw [← hA, ← hJ, add_div, Finset.sum_div, Finset.sum_div, W, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => Z_inl r ω) rfl

lemma memLp_Z (hb : Basic Φ) {q : Indep n} {c : ℝ} (h : ∀ᵐ ω ∂Φ.P n, |Z Φ n i q ω| ≤ c) :
    MemLp (Z Φ n i q) 2 (Φ.P n) := by
  have := (hb n).1
  exact MemLp.of_bound (measurable_Z hb q).aestronglyMeasurable c h

lemma integral_W_sq (hb : Basic Φ) (hind : Independence Φ)
    (hmem : ∀ q, MemLp (Z Φ n i q) 2 (Φ.P n))
    (h0 : ∀ q, ∫ ω, Z Φ n i q ω ∂Φ.P n = 0) :
    ∫ ω, W Φ n i ω ^ 2 ∂Φ.P n = ∑ q, ∫ ω, Z Φ n i q ω ^ 2 ∂Φ.P n := by
  have := (hb n).1
  have hsum : ∫ ω, W Φ n i ω ∂Φ.P n = 0 := by
    unfold W
    rw [integral_finsetSum _ fun q _ => (hmem q).integrable one_le_two]
    exact Finset.sum_eq_zero fun q _ => h0 q
  have hv := IndepFun.variance_sum (μ := Φ.P n) (X := Z Φ n i) (s := Finset.univ)
    (fun q _ => hmem q) (fun q _ q' _ h => (iIndepFun_Z hind).indepFun h)
  have e : (∑ q, Z Φ n i q) = W Φ n i := by
    ext ω
    simp [W]
  rw [e] at hv
  have hWm : AEMeasurable (W Φ n i) (Φ.P n) :=
    (Finset.measurable_sum _ fun q _ => measurable_Z hb q).aemeasurable
  rw [← variance_of_integral_eq_zero hWm hsum, hv]
  exact Finset.sum_congr rfl fun q _ =>
    variance_of_integral_eq_zero (measurable_Z hb q).aemeasurable (h0 q)

/-- The mean square of `(u - m) / √v - W`. -/
lemma integral_diff_le (hsums : VarSums) (hbounds : VarBounds) (hb : Basic Φ)
    {C C2 β : ℝ} (hn : 2 ≤ n) (hi : i ∈ Finset.Icc 1 n)
    (humem : MemLp (fun ω => (Φ.u n i ω : ℝ)) 2 (Φ.P n))
    (hclose : ∀ c : ℕ → ℝ,
      Integrable (fun ω =>
        (∑ j ∈ Finset.Icc 1 n, c j * ((Φ.M n j ω : ℝ) - Φ.Mstar n j ω)) ^ 2) (Φ.P n) ∧
      ∫ ω, (∑ j ∈ Finset.Icc 1 n, c j * ((Φ.M n j ω : ℝ) - Φ.Mstar n j ω)) ^ 2 ∂Φ.P n
        ≤ C / Real.sqrt n * ∑ j ∈ Finset.Icc 1 n, c j ^ 2 * m n j)
    (hRmem : MemLp (Φ.R n i) 2 (Φ.P n))
    (hR : eLpNorm (Φ.R n i) 2 (Φ.P n) ≤ ENNReal.ofReal (C2 * s n i * (n : ℝ) ^ β))
    (hW : MemLp (W Φ n i) 2 (Φ.P n)) :
    ∫ ω, (((Φ.u n i ω : ℝ) - m n i) / Real.sqrt (varMain n i) - W Φ n i ω) ^ 2 ∂Φ.P n
      ≤ 8 * |C| / Real.sqrt n + 12 * C2 ^ 2 * ((n : ℝ) ^ β) ^ 2 / n := by
  have := (hb n).1
  have hn1 : 1 ≤ n := by omega
  have hi' := Finset.mem_Icc.1 hi
  obtain ⟨hnm, hsm, -, -, -, -, hlow⟩ := hbounds n i hi'.1 hi'.2
  change (n : ℝ) ≤ m n i at hnm
  change s n i * ((n : ℝ) + 1) / 2 ≤ m n i at hsm
  obtain ⟨hv, ham⟩ := hlow hn
  change 2 / 3 * m n i ^ 2 / n ≤ varMain n i at hv
  simp_rw [signCoef_eq_a] at ham
  change ∑ j ∈ Finset.Icc 1 n, a n i j ^ 2 * m n j ≤ 4 * varMain n i at ham
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm0 : 0 < m n i := hn0.trans_le hnm
  have hv0 : 0 < varMain n i := lt_of_lt_of_le (by positivity) hv
  have hr : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  set D : Φ.Ω n → ℝ := fun ω =>
    ∑ j ∈ Finset.Icc 1 n, a n i j * ((Φ.M n j ω : ℝ) - Φ.Mstar n j ω) with hD
  have hDi : Integrable (fun ω => D ω ^ 2) (Φ.P n) := (hclose (a n i)).1
  have hRi : Integrable (fun ω => Φ.R n i ω ^ 2) (Φ.P n) := hRmem.integrable_sq
  have hDle : ∫ ω, D ω ^ 2 ∂Φ.P n ≤ |C| / Real.sqrt n * (4 * varMain n i) := by
    have h0 : 0 ≤ ∑ j ∈ Finset.Icc 1 n, a n i j ^ 2 * m n j := by
      refine Finset.sum_nonneg fun j hj => mul_nonneg (sq_nonneg _) ?_
      have : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hj).2
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    refine (hclose (a n i)).2.trans (mul_le_mul ?_ ham h0 (by positivity))
    gcongr
    exact le_abs_self C
  have hs0 : 0 ≤ s n i := by
    have : (i : ℝ) ≤ n := by exact_mod_cast hi'.2
    exact le_min (by positivity) (by linarith)
  have hRle : ∫ ω, Φ.R n i ω ^ 2 ∂Φ.P n ≤ (|C2| * s n i * (n : ℝ) ^ β) ^ 2 := by
    have hK : 0 ≤ |C2| * s n i * (n : ℝ) ^ β :=
      mul_nonneg (mul_nonneg (abs_nonneg _) hs0) (Real.rpow_nonneg hn0.le _)
    have h := hR.trans (ENNReal.ofReal_le_ofReal
      (show C2 * s n i * (n : ℝ) ^ β ≤ |C2| * s n i * (n : ℝ) ^ β by
        gcongr
        exact le_abs_self C2))
    rw [hRmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.ofReal_le_ofReal_iff hK] at h
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
    rw [← one_div, ← Real.sqrt_eq_rpow] at h
    exact (Real.sqrt_le_left hK).1 h
  have hae : ∀ᵐ ω ∂Φ.P n,
      (((Φ.u n i ω : ℝ) - m n i) / Real.sqrt (varMain n i) - W Φ n i ω) ^ 2
        ≤ 2 / varMain n i * (D ω ^ 2 + Φ.R n i ω ^ 2) := by
    filter_upwards [(hb n).2.2.2] with ω hω
    have e : ((Φ.u n i ω : ℝ) - m n i) / Real.sqrt (varMain n i) - W Φ n i ω
        = (D ω + Φ.R n i ω) / Real.sqrt (varMain n i) := by
      rw [W_eq hsums hn1 hi ω hω.2.2.1, ← sub_div]
      congr 1
      simp only [hD, Process.R, Process.Y, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e, div_pow, Real.sq_sqrt hv0.le, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right add_sq_le hv0.le
  have hL : Integrable (fun ω =>
      (((Φ.u n i ω : ℝ) - m n i) / Real.sqrt (varMain n i) - W Φ n i ω) ^ 2) (Φ.P n) := by
    have h := ((humem.sub (memLp_const (m n i))).const_mul (Real.sqrt (varMain n i))⁻¹).sub hW
    refine h.integrable_sq.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    rw [inv_mul_eq_div]
  refine (integral_mono_ae hL ((hDi.add hRi).const_mul _) hae).trans ?_
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hDi hRi]
  have hsv : s n i ^ 2 * n ≤ 6 * varMain n i := by
    have h1 : (s n i * ((n : ℝ) + 1) / 2) ^ 2 ≤ m n i ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsm 2
    have h2 : 2 * m n i ^ 2 ≤ 3 * varMain n i * n := by
      have := (div_le_iff₀ hn0).1 hv
      linarith
    have h3 : s n i ^ 2 * n * n ≤ 6 * varMain n i * n := by
      have h4 : s n i ^ 2 * (n : ℝ) ^ 2 ≤ s n i ^ 2 * ((n : ℝ) + 1) ^ 2 := by
        gcongr
        linarith
      nlinarith
    exact le_of_mul_le_mul_right h3 hn0
  have hR' : 2 / varMain n i * (|C2| * s n i * (n : ℝ) ^ β) ^ 2
      ≤ 12 * C2 ^ 2 * ((n : ℝ) ^ β) ^ 2 / n := by
    rw [mul_pow, mul_pow, sq_abs, div_mul_eq_mul_div, div_le_div_iff₀ hv0 hn0]
    have := mul_le_mul_of_nonneg_left hsv
      (show 0 ≤ 2 * C2 ^ 2 * ((n : ℝ) ^ β) ^ 2 by positivity)
    linarith
  have hD' : 2 / varMain n i * (|C| / Real.sqrt n * (4 * varMain n i))
      = 8 * |C| / Real.sqrt n := by
    field_simp
    ring
  rw [mul_add, ← hD']
  exact add_le_add (mul_le_mul_of_nonneg_left hDle (by positivity))
    ((mul_le_mul_of_nonneg_left hRle (by positivity)).trans hR')

/-- The mean square of `T - W` in terms of the ratio `c` of the two normalizations. -/
lemma integral_T_sub_W_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U W : Ω → ℝ} {c : ℝ}
    (hU : MemLp U 2 P) (hW : MemLp W 2 P) :
    ∫ ω, (c * U ω - W ω) ^ 2 ∂P
      ≤ 2 * c ^ 2 * ∫ ω, (U ω - W ω) ^ 2 ∂P + 2 * (c - 1) ^ 2 * ∫ ω, W ω ^ 2 ∂P := by
  have h1 : Integrable (fun ω => (U ω - W ω) ^ 2) P := (hU.sub hW).integrable_sq
  have h2 : Integrable (fun ω => W ω ^ 2) P := hW.integrable_sq
  have h3 : Integrable (fun ω => (c * U ω - W ω) ^ 2) P := ((hU.const_mul c).sub hW).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul _)
    (h2.const_mul _)]
  refine integral_mono h3 ((h1.const_mul _).add (h2.const_mul _)) fun ω => ?_
  have e : c * U ω - W ω = c * (U ω - W ω) + (c - 1) * W ω := by ring
  rw [e]
  refine add_sq_le.trans (le_of_eq ?_)
  ring

end ScalarPf

open ScalarPf

theorem scalarCLT_holds : ScalarCLT := by
  intro hsums hbounds _ hclt hslut Φ β hβ0 hβ hb _ hind hlp hverr hclose i hi
  have hprob : ∀ n, IsProbabilityMeasure (Φ.P n) := fun n => (hb n).1
  refine ⟨hprob, ?_⟩
  obtain ⟨Cv, hCv⟩ := hverr
  obtain ⟨C, hC⟩ := hclose
  obtain ⟨C2, hC2⟩ := hlp 2 one_le_two
  have h1 : ∀ n, n = 1 → varMain n (i n) = 0 := by
    rintro n rfl
    have h := Finset.mem_Icc.1 (hi 1 le_rfl)
    have e : i 1 = 1 := le_antisymm h.2 h.1
    rw [e]
    norm_num [varMain, meanOdo]
  have hvpos : ∀ n, 2 ≤ n → 0 < varMain n (i n) := by
    intro n hn
    have h := Finset.mem_Icc.1 (hi n (by omega))
    obtain ⟨hnm, -, -, -, -, -, hlow⟩ := hbounds n (i n) h.1 h.2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hm0 := hn0.trans_le hnm
    exact lt_of_lt_of_le (by positivity) (hlow hn).1
  have hsmall : ∀ n q, ∀ᵐ ω ∂Φ.P n, |Z Φ n (i n) q ω| ≤ 16 / Real.sqrt n :=
    fun n q => abs_Z_le hbounds hb (hi n) (h1 n) q
  have h0 : ∀ n q, ∫ ω, Z Φ n (i n) q ω ∂Φ.P n = 0 :=
    fun n q => integral_Z hsums hb hind (hi n) q
  have hsq : ∀ n, 2 ≤ n → ∑ q, ∫ ω, Z Φ n (i n) q ω ^ 2 ∂Φ.P n = 1 :=
    fun n hn => sum_integral_sq hsums hb hind (by omega) (hi n (by omega)) (hvpos n hn)
  have hroot : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hW : TendstoInDistribution (fun n => W Φ n (i n)) atTop id Φ.P (gaussianReal 0 1) := by
    refine hclt Φ.Ω Φ.P Indep (fun n q => Z Φ n (i n) q) (fun n => 16 / Real.sqrt n) 1
      (fun n q => measurable_Z hb q) (fun n => iIndepFun_Z hind) h0 hsmall
      (tendsto_const_nhds.div_atTop hroot) ?_
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [hsq n hn, NNReal.coe_one]
  have hTm : ∀ n, AEMeasurable (T Φ n (i n)) (Φ.P n) := fun n =>
    ((((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp ((hb n).2.1 (i n)).1).sub_const
      _).div_const _).aemeasurable
  refine hslut ℝ Φ.Ω Φ.P ℝ (gaussianReal 0 1) (fun n => W Φ n (i n)) (fun n => T Φ n (i n))
    (fun x => x) hW hTm fun ε hε => ?_
  set c : ℕ → ℝ := fun n => Real.sqrt (varMain n (i n))
    / Real.sqrt (variance (fun ω => (Φ.u n (i n) ω : ℝ)) (Φ.P n)) with hc
  have hratio : Tendsto (fun n => variance (fun ω => (Φ.u n (i n) ω : ℝ)) (Φ.P n)
      / varMain n (i n)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ => 3 / 2 * |Cv| * (n : ℝ) ^ (-(1 / 2 - β))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 - β by linarith)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using h.const_mul (3 / 2 * |Cv|)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' := hi n (by omega)
    have h := Finset.mem_Icc.1 hn'
    obtain ⟨-, -, -, -, -, -, hlow⟩ := hbounds n (i n) h.1 h.2
    have hv : 2 / 3 * m n (i n) ^ 2 / n ≤ varMain n (i n) := (hlow hn).1
    have hv0 := hvpos n hn
    rw [Real.norm_eq_abs, div_sub_one hv0.ne', abs_div, abs_of_pos hv0, div_le_iff₀ hv0]
    refine (hCv n (i n) hn').2.trans ?_
    have hp : 0 ≤ (n : ℝ) ^ (-(1 / 2 - β)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hle : m n (i n) ^ 2 / n ≤ 3 / 2 * varMain n (i n) := by
      rw [mul_div_assoc] at hv
      linarith
    have hm : 0 ≤ m n (i n) ^ 2 / n := by positivity
    calc Cv * (m n (i n) ^ 2 / n) * (n : ℝ) ^ (-(1 / 2 - β))
        ≤ |Cv| * (3 / 2 * varMain n (i n)) * (n : ℝ) ^ (-(1 / 2 - β)) := by
          refine mul_le_mul_of_nonneg_right ?_ hp
          exact mul_le_mul (le_abs_self _) hle hm (abs_nonneg _)
      _ = 3 / 2 * |Cv| * (n : ℝ) ^ (-(1 / 2 - β)) * varMain n (i n) := by ring
  have hclim : Tendsto c atTop (𝓝 1) := by
    have h := (hratio.sqrt).inv₀ (by rw [Real.sqrt_one]; exact one_ne_zero)
    rw [Real.sqrt_one, inv_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.sqrt_div' _ (hvpos n hn).le, inv_div]
  set e : ℕ → ℝ := fun n => 8 * |C| / Real.sqrt n + 12 * C2 ^ 2 * ((n : ℝ) ^ β) ^ 2 / n with he
  have helim : Tendsto e atTop (𝓝 0) := by
    have h1' : Tendsto (fun n : ℕ => 8 * |C| / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hroot
    have h2' : Tendsto (fun n : ℕ => 12 * C2 ^ 2 * (n : ℝ) ^ (-(1 - 2 * β))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - 2 * β by linarith)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using h.const_mul (12 * C2 ^ 2)
    have h := h1'.add h2'
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : (n : ℝ) ^ (-(1 - 2 * β)) = ((n : ℝ) ^ β) ^ 2 / n := by
      rw [neg_sub, Real.rpow_sub_one hn0.ne', mul_comm 2 β, Real.rpow_mul hn0.le,
        Real.rpow_two]
    rw [he]
    simp only
    rw [e1]
    ring
  have hbound : Tendsto (fun n => (2 * c n ^ 2 * e n + 2 * (c n - 1) ^ 2) / ε ^ 2)
      atTop (𝓝 0) := by
    have h := ((((hclim.pow 2).const_mul 2).mul helim).add
      (((hclim.sub_const 1).pow 2).const_mul 2)).div_const (ε ^ 2)
    simpa using h
  have hbound' := ENNReal.tendsto_ofReal hbound
  rw [ENNReal.ofReal_zero] at hbound'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have := hprob n
  have hn' := hi n (by omega)
  have humem := (hCv n (i n) hn').1
  have hmemZ : ∀ q, MemLp (Z Φ n (i n) q) 2 (Φ.P n) := fun q => memLp_Z hb (hsmall n q)
  have hWmem : MemLp (W Φ n (i n)) 2 (Φ.P n) := memLp_finsetSum _ fun q _ => hmemZ q
  have hWsq : ∫ ω, W Φ n (i n) ω ^ 2 ∂Φ.P n = 1 := by
    rw [integral_W_sq hb hind hmemZ (h0 n), hsq n hn]
  set U : Φ.Ω n → ℝ := fun ω =>
    ((Φ.u n (i n) ω : ℝ) - m n (i n)) / Real.sqrt (varMain n (i n)) with hU
  have hUmem : MemLp U 2 (Φ.P n) := by
    have h := (humem.sub (memLp_const (m n (i n)))).const_mul
      (Real.sqrt (varMain n (i n)))⁻¹
    refine h.ae_eq (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply, hU]
    rw [inv_mul_eq_div]
  have hTU : ∀ ω, T Φ n (i n) ω = c n * U ω := by
    intro ω
    have hs : Real.sqrt (varMain n (i n)) ≠ 0 := (Real.sqrt_pos.2 (hvpos n hn)).ne'
    simp only [T, hc, hU]
    rw [div_mul_div_comm, mul_comm (Real.sqrt (varMain n (i n))), mul_div_mul_right _ _ hs]
  have hdiff : ∫ ω, (U ω - W Φ n (i n) ω) ^ 2 ∂Φ.P n ≤ e n := by
    have hR := (hC2 n).2.2 (i n) hn'
    rw [ENNReal.ofReal_ofNat] at hR
    exact integral_diff_le hsums hbounds hb hn hn' humem (hC n) hR.1 hR.2 hWmem
  have hmain : ∫ ω, (T Φ n (i n) ω - W Φ n (i n) ω) ^ 2 ∂Φ.P n
      ≤ 2 * c n ^ 2 * e n + 2 * (c n - 1) ^ 2 := by
    simp_rw [hTU]
    refine (integral_T_sub_W_le hUmem hWmem).trans ?_
    rw [hWsq, mul_one]
    gcongr
  have hTmem : MemLp (T Φ n (i n)) 2 (Φ.P n) :=
    (hUmem.const_mul (c n)).ae_eq (ae_of_all _ fun ω => (hTU ω).symm)
  have hint : Integrable (fun ω => (T Φ n (i n) ω - W Φ n (i n) ω) ^ 2) (Φ.P n) :=
    (hTmem.sub hWmem).integrable_sq
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => sq_nonneg (T Φ n (i n) ω - W Φ n (i n) ω)) hint (ε ^ 2)
  have hsub : {ω | ε ≤ ‖T Φ n (i n) ω - W Φ n (i n) ω‖}
      ⊆ {ω | ε ^ 2 ≤ (T Φ n (i n) ω - W Φ n (i n) ω) ^ 2} := by
    intro ω (hω : ε ≤ ‖T Φ n (i n) ω - W Φ n (i n) ω‖)
    have h := pow_le_pow_left₀ hε.le hω 2
    rwa [Real.norm_eq_abs, sq_abs] at h
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg ε)).trans
    (hmarkov.trans hmain)

end ArwInterface
