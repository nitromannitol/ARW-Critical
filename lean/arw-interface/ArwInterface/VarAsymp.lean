/-
The asymptotics of the variance of the odometer. Write `u_i = m_i + (A_i + J_i) + R_i`. Since the
main noise `A_i + J_i` has second moment `v_i` and the remainder `R_i` is small in `L^2`, the
variance of `u_i` differs from `v_i` by at most a constant times `(m_i^2 / n) n^(-(1/2 - β))`.
From this follow the bound `E |u_i - m_i| ≤ C m_i / √n` and the limit `Var u_i / n → 3 i^2 - i`
at a fixed site.
-/
import ArwInterface.VarModel
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ArwInterface

/-- For `e k = 1` with `k > 0`: `|(w + r)^2 - w^2| ≤ e w^2 + (1 + k) r^2`. -/
private lemma sq_gap (w r e k : ℝ) (hk : 0 < k) (hek : e * k = 1) :
    |(w + r) ^ 2 - w ^ 2| ≤ e * w ^ 2 + (1 + k) * r ^ 2 := by
  have h1 : 0 ≤ k * (e * w + r) ^ 2 := mul_nonneg hk.le (sq_nonneg _)
  have h2 : 0 ≤ k * (e * w - r) ^ 2 := mul_nonneg hk.le (sq_nonneg _)
  have h3 : k * e * (e * w ^ 2) = e * w ^ 2 := by rw [mul_comm k e, hek, one_mul]
  have h4 : k * e * (w * r) = w * r := by rw [mul_comm k e, hek, one_mul]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg r]

/-- The second moment of `w + r` differs from that of `w` by at most
`e E w^2 + (1 + k) E r^2`, whenever `e k = 1` and `k > 0`. -/
private lemma gap_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w r : Ω → ℝ}
    (hw : MemLp w 2 μ) (hr : MemLp r 2 μ) {e k : ℝ} (hk : 0 < k) (hek : e * k = 1) :
    |∫ ω, (w ω + r ω) ^ 2 ∂μ - ∫ ω, w ω ^ 2 ∂μ|
      ≤ e * ∫ ω, w ω ^ 2 ∂μ + (1 + k) * ∫ ω, r ω ^ 2 ∂μ := by
  have hwr : Integrable (fun ω => (w ω + r ω) ^ 2) μ := (hw.add hr).integrable_sq
  have hw2 := hw.integrable_sq
  have hr2 := hr.integrable_sq
  rw [← integral_sub hwr hw2, ← integral_const_mul e, ← integral_const_mul (1 + k),
    ← integral_add (hw2.const_mul e) (hr2.const_mul (1 + k))]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (hwr.sub hw2).abs ((hw2.const_mul e).add (hr2.const_mul (1 + k)))
      fun ω => sq_gap (w ω) (r ω) e k hk hek)

/-- An `L^2` norm bound `‖f‖₂ ≤ K` gives `E f^2 ≤ K^2`. -/
private lemma sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    {K : ℝ} (hf : MemLp f 2 μ) (hK0 : 0 ≤ K) (hK : eLpNorm f 2 μ ≤ ENNReal.ofReal K) :
    ∫ ω, f ω ^ 2 ∂μ ≤ K ^ 2 := by
  have h0 : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.ofReal_le_ofReal_iff hK0] at hK
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] at hK
  have h2 := Real.rpow_inv_natCast_pow h0 (n := 2) two_ne_zero
  simp only [Nat.cast_ofNat] at h2
  calc ∫ ω, f ω ^ 2 ∂μ = ((∫ ω, f ω ^ 2 ∂μ) ^ (2⁻¹ : ℝ)) ^ 2 := h2.symm
    _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) hK 2

/-- On a probability space, `E |Y| ≤ (B + c^2) / (2 c)` whenever `E Y^2 ≤ B` and `c > 0`. -/
private lemma integral_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) {B c : ℝ} (hc : 0 < c)
    (hB : ∫ ω, Y ω ^ 2 ∂μ ≤ B) :
    ∫ ω, |Y ω| ∂μ ≤ (B + c ^ 2) / (2 * c) := by
  have h2 := hY.integrable_sq
  calc ∫ ω, |Y ω| ∂μ ≤ ∫ ω, (Y ω ^ 2 + c ^ 2) / (2 * c) ∂μ :=
        integral_mono (hY.integrable one_le_two).abs ((h2.add (integrable_const _)).div_const _)
          fun ω => by
            show |Y ω| ≤ (Y ω ^ 2 + c ^ 2) / (2 * c)
            rw [le_div_iff₀ (by linarith)]
            nlinarith [sq_nonneg (|Y ω| - c), sq_abs (Y ω)]
    _ = (∫ ω, Y ω ^ 2 ∂μ + c ^ 2) / (2 * c) := by
        rw [integral_div, integral_add h2 (integrable_const _)]
        simp
    _ ≤ (B + c ^ 2) / (2 * c) := div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- The powers of `n` which occur: with `e = n^(-(1/2 - β))` and `k = n^(1/2 - β)` we have
`0 < e ≤ 1`, `e k = 1` and `(n^β)^2 = e^2 n`. -/
private lemma pow_facts {β : ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ : β < 1 / 2) :
    0 < (n : ℝ) ^ (-(1 / 2 - β)) ∧ (n : ℝ) ^ (-(1 / 2 - β)) ≤ 1 ∧
      (n : ℝ) ^ (-(1 / 2 - β)) * (n : ℝ) ^ (1 / 2 - β) = 1 ∧
      ((n : ℝ) ^ β) ^ 2 = ((n : ℝ) ^ (-(1 / 2 - β))) ^ 2 * n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨Real.rpow_pos_of_pos hn0 _, Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith),
    by rw [Real.rpow_neg hn0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hn0 _).ne'], ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le,
    ← Real.rpow_add_one hn0.ne']
  congr 1
  push_cast
  ring

/-- The arithmetic of the variance bound: with `v ≤ 3 M^2 / n`, `S (n + 1) / 2 ≤ M`,
`e k = 1`, `e ≤ 1` and `K^2 = e^2 n`, the error `e v + (1 + k) (C S K)^2` is at most
`(3 + 8 C^2) (M^2 / n) e`. -/
private lemma arith {n v M S C e k K : ℝ} (hn : 1 ≤ n) (hS : 0 ≤ S) (hSM : S * (n + 1) / 2 ≤ M)
    (hv : v ≤ 3 * M ^ 2 / n) (he : 0 < e) (he1 : e ≤ 1) (hek : e * k = 1)
    (hK : K ^ 2 = e ^ 2 * n) :
    e * v + (1 + k) * (C * S * K) ^ 2 ≤ (3 + 8 * C ^ 2) * (M ^ 2 / n) * e := by
  have hn0 : 0 < n := by linarith
  have hn' : n ≠ 0 := hn0.ne'
  have hSn : S * n ≤ 2 * M := by nlinarith
  have hX0 : 0 ≤ (S * n) ^ 2 / n := div_nonneg (sq_nonneg _) hn0.le
  have hX : (S * n) ^ 2 / n ≤ 4 * (M ^ 2 / n) := by
    have h : (S * n) ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (mul_nonneg hS hn0.le) hSn 2
    calc (S * n) ^ 2 / n ≤ (2 * M) ^ 2 / n := div_le_div_of_nonneg_right h hn0.le
      _ = 4 * (M ^ 2 / n) := by ring
  have hsq : (C * S * K) ^ 2 = C ^ 2 * e ^ 2 * ((S * n) ^ 2 / n) := by
    rw [mul_pow, hK]
    field_simp
  have hv' : v ≤ 3 * (M ^ 2 / n) := by rw [← mul_div_assoc]; exact hv
  have hke : k * e ^ 2 = e := by rw [sq, ← mul_assoc, mul_comm k e, hek, one_mul]
  have h1 : (1 + k) * e ^ 2 ≤ 2 * e := by nlinarith [mul_le_mul_of_nonneg_left he1 he.le]
  rw [hsq]
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg C) hX0),
    mul_le_mul_of_nonneg_left hX (mul_nonneg he.le (sq_nonneg C)),
    mul_le_mul_of_nonneg_left hv' he.le]

/-- The remainder is in `L^2` with `E R_i^2 ≤ (C s_i n^β)^2`, for one constant `C`. -/
private lemma rem_sq {Φ : Process} {β : ℝ} (hLp : LpBounds Φ β) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ i ∈ Finset.Icc 1 n, MemLp (Φ.R n i) 2 (Φ.P n) ∧
      ∫ ω, Φ.R n i ω ^ 2 ∂Φ.P n ≤ (C * s n i * (n : ℝ) ^ β) ^ 2 := by
  obtain ⟨C, hC⟩ := hLp 2 one_le_two
  refine ⟨max C 0, fun n i hi => ?_⟩
  obtain ⟨hm, hb⟩ := (hC n).2.2 i hi
  rw [ENNReal.ofReal_ofNat] at hm hb
  have hin : (i : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hi).2
  have hs : 0 ≤ s n i := le_min (Nat.cast_nonneg _) (by linarith)
  have hp : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨hm, sq_integral_le hm (mul_nonneg (mul_nonneg (le_max_right _ _) hs) hp)
    (hb.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hs) hp)))⟩

/-- At a site `1 ≤ i ≤ n`: `u_i` is in `L^2`, its variance is `E (u_i - m_i)^2`, and it differs
from `v_i` by at most `(3 + 8 C^2) (m_i^2 / n) n^(-(1/2 - β))`. -/
private lemma site (hVB : VarBounds) {Φ : Process} {β C : ℝ} (hβ : β < 1 / 2) (hB : Basic Φ)
    (hCe : Centered Φ) (hE : Exact Φ)
    (hR : ∀ n : ℕ, ∀ i ∈ Finset.Icc 1 n, MemLp (Φ.R n i) 2 (Φ.P n) ∧
      ∫ ω, Φ.R n i ω ^ 2 ∂Φ.P n ≤ (C * s n i * (n : ℝ) ^ β) ^ 2)
    {n i : ℕ} (hi : i ∈ Finset.Icc 1 n) :
    MemLp (fun ω => (Φ.u n i ω : ℝ)) 2 (Φ.P n) ∧
      variance (fun ω => (Φ.u n i ω : ℝ)) (Φ.P n) = ∫ ω, ((Φ.u n i ω : ℝ) - m n i) ^ 2 ∂Φ.P n ∧
      |variance (fun ω => (Φ.u n i ω : ℝ)) (Φ.P n) - varMain n i|
        ≤ (3 + 8 * C ^ 2) * (m n i ^ 2 / n) * (n : ℝ) ^ (-(1 / 2 - β)) := by
  have := (hB n).1
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.1 hi
  obtain ⟨hW, -, hW2⟩ := hE n i hi
  obtain ⟨hRm, hR2⟩ := hR n i hi
  -- The decomposition `u_i - m_i = (A_i + J_i) + R_i` is the definition of `R_i`.
  have hY : ∀ ω, (Φ.u n i ω : ℝ) - m n i = (Φ.A n i ω + Φ.J n i ω) + Φ.R n i ω := by
    intro ω
    simp only [Process.R, Process.Y, Process.A, Process.J]
    ring
  have hmem : MemLp (fun ω => (Φ.u n i ω : ℝ)) 2 (Φ.P n) := by
    convert (memLp_const (m n i)).add (hW.add hRm) using 1
    funext ω
    simp only [Pi.add_apply]
    linarith [hY ω]
  have hvar : variance (fun ω => (Φ.u n i ω : ℝ)) (Φ.P n)
      = ∫ ω, ((Φ.u n i ω : ℝ) - m n i) ^ 2 ∂Φ.P n := by
    rw [variance_eq_integral hmem.aemeasurable]
    simp only [((hCe n).1 i hi).2.1]
  refine ⟨hmem, hvar, ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨he0, he1, hek, hK⟩ := pow_facts (le_trans hi1 hin) hβ
  obtain ⟨-, hsm, -, -, -, hv3, -⟩ := hVB n i hi1 hin
  have hin' : (i : ℝ) ≤ n := by exact_mod_cast hin
  have hs0 : 0 ≤ s n i := le_min (Nat.cast_nonneg _) (by linarith)
  have hgap := gap_integral hW hRm (Real.rpow_pos_of_pos hn0 (1 / 2 - β)) hek
  simp only [hW2] at hgap
  have h3 := mul_le_mul_of_nonneg_left hR2 (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ) ^ (1 / 2 - β))
  have h4 := arith (S := s n i) (M := m n i) (C := C)
    (by exact_mod_cast le_trans hi1 hin) hs0 hsm hv3 he0 he1 hek hK
  rw [hvar]
  simp only [hY]
  exact hgap.trans (by linarith [h3, h4])

/-- `E |u_i - m_i| ≤ C m_i / √n`, from `E (u_i - m_i)^2 = Var u_i ≤ C' m_i^2 / n`. -/
private lemma absDev (hVB : VarBounds) {Φ : Process} {β C1 : ℝ} (hβ : β < 1 / 2) (hB : Basic Φ)
    (hC1 : 0 ≤ C1)
    (hS : ∀ n : ℕ, ∀ i ∈ Finset.Icc 1 n, MemLp (fun ω => (Φ.u n i ω : ℝ)) 2 (Φ.P n) ∧
      variance (fun ω => (Φ.u n i ω : ℝ)) (Φ.P n) = ∫ ω, ((Φ.u n i ω : ℝ) - m n i) ^ 2 ∂Φ.P n ∧
      |variance (fun ω => (Φ.u n i ω : ℝ)) (Φ.P n) - varMain n i|
        ≤ C1 * (m n i ^ 2 / n) * (n : ℝ) ^ (-(1 / 2 - β))) : AbsDev Φ := by
  refine ⟨3 + C1, fun n i hi => ?_⟩
  have := (hB n).1
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.1 hi
  obtain ⟨hmem, hvar, hbd⟩ := hS n i hi
  have hY : MemLp (fun ω => (Φ.u n i ω : ℝ) - m n i) 2 (Φ.P n) := hmem.sub (memLp_const _)
  refine ⟨(hY.integrable one_le_two).abs, ?_⟩
  obtain ⟨-, he1, -, -⟩ := pow_facts (le_trans hi1 hin) hβ
  obtain ⟨hnm, -, -, -, -, hv3, -⟩ := hVB n i hi1 hin
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hm0 : 0 < m n i := lt_of_lt_of_le hn0 hnm
  have hQ0 : 0 ≤ m n i ^ 2 / n := by positivity
  have hv' : varMain n i ≤ 3 * (m n i ^ 2 / n) := by rw [← mul_div_assoc]; exact hv3
  have hVQ : ∫ ω, ((Φ.u n i ω : ℝ) - m n i) ^ 2 ∂Φ.P n ≤ (3 + C1) * (m n i ^ 2 / n) := by
    rw [← hvar]
    have := (abs_le.1 hbd).2
    nlinarith [mul_le_mul_of_nonneg_left he1 (mul_nonneg hC1 hQ0)]
  have hr0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have ht2 : (m n i / Real.sqrt n) ^ 2 = m n i ^ 2 / n := by
    rw [div_pow, Real.sq_sqrt hn0.le]
  have hc : 0 < (3 + C1) * (m n i / Real.sqrt n) := mul_pos (by linarith) (div_pos hm0 hr0)
  refine (integral_abs_le hY hc hVQ).trans ?_
  rw [div_le_iff₀ (by linarith), ← ht2]
  have hK : (1 : ℝ) ≤ 3 + C1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hK
    (mul_nonneg (by linarith : (0 : ℝ) ≤ 3 + C1) (sq_nonneg (m n i / Real.sqrt n)))]

/-- `v_i / n → 4 i^2 - i^2 - i = 3 i^2 - i` at a fixed site `i`. -/
private lemma mainLimit (i : ℕ) :
    Tendsto (fun n : ℕ => varMain n i / n) atTop (𝓝 (3 * (i : ℝ) ^ 2 - i)) := by
  have hx : Tendsto (fun n : ℕ => 1 + (1 - (i : ℝ)) / n) atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 - (i : ℝ))).const_add 1
    rwa [add_zero] at this
  have hy : Tendsto (fun n : ℕ => 1 - (i : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (i : ℝ)).const_sub 1
    rwa [mul_zero, sub_zero] at this
  have h := (((hx.const_mul (4 * (i : ℝ) ^ 2)).mul hy).sub
    ((hx.const_mul ((i : ℝ) ^ 2)).mul hx)).sub (hx.const_mul (i : ℝ))
  rw [show 3 * (i : ℝ) ^ 2 - i = 4 * i ^ 2 * 1 * 1 - i ^ 2 * 1 * 1 - i * 1 by ring]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [varMain, meanOdo]
  field_simp
  ring

/-- `Var u_i / n → 3 i^2 - i` at a fixed site, since the error over `n` is at most a constant
times `i^2 n^(-(1/2 - β))`. -/
private lemma fixed {Φ : Process} {β C1 : ℝ} (hβ : β < 1 / 2) (hC1 : 0 ≤ C1)
    (hS : ∀ n : ℕ, ∀ i ∈ Finset.Icc 1 n,
      |variance (fun ω => (Φ.u n i ω : ℝ)) (Φ.P n) - varMain n i|
        ≤ C1 * (m n i ^ 2 / n) * (n : ℝ) ^ (-(1 / 2 - β))) : FixedSite Φ := by
  intro i hi
  have herr : Tendsto (fun n : ℕ =>
      (variance (fun ω => (Φ.u n i ω : ℝ)) (Φ.P n) - varMain n i) / n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => C1 * 4 * (i : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 2 - β))) atTop
        (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 / 2 - β)).comp
        tendsto_natCast_atTop_atTop).const_mul (C1 * 4 * (i : ℝ) ^ 2)
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop i] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hi hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hin : (i : ℝ) ≤ n := by exact_mod_cast hn
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hm0 : 0 ≤ m n i := mul_nonneg hi0 (by linarith)
    have hm2 : m n i ≤ 2 * i * n := by
      show (i : ℝ) * ((n : ℝ) + 1 - i) ≤ 2 * i * n
      nlinarith [mul_nonneg hi0 (by linarith : (0 : ℝ) ≤ n - 1 + i)]
    have hQ : m n i ^ 2 / n ≤ 4 * i ^ 2 * n := by
      rw [div_le_iff₀ hn0]
      nlinarith [pow_le_pow_left₀ hm0 hm2 2]
    have he0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 - β)) := Real.rpow_nonneg hn0.le _
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, div_le_iff₀ hn0]
    calc _ ≤ C1 * (m n i ^ 2 / n) * (n : ℝ) ^ (-(1 / 2 - β)) :=
          hS n i (Finset.mem_Icc.2 ⟨hi, hn⟩)
      _ ≤ C1 * (4 * i ^ 2 * n) * (n : ℝ) ^ (-(1 / 2 - β)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hC1) he0
      _ = C1 * 4 * (i : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 2 - β)) * n := by ring
  have key : (fun n : ℕ => variance (fun ω => (Φ.u n i ω : ℝ)) (Φ.P n) / n)
      = fun n : ℕ => varMain n i / n
        + (variance (fun ω => (Φ.u n i ω : ℝ)) (Φ.P n) - varMain n i) / n := by
    funext n
    ring
  rw [key, ← add_zero (3 * (i : ℝ) ^ 2 - i)]
  exact (mainLimit i).add herr

/-- The variance of `u_i` is `v_i` up to a relative error
`O(n^(-(1/2 - β)))`, the mean absolute deviation is `O(m_i / √n)`, and at a fixed site
`Var u_i / n → 3 i^2 - i`. -/
theorem VarAsymp_holds : VarAsymp := by
  intro hVB Φ β _ hβ hB hCe hLp hE
  obtain ⟨C, hR⟩ := rem_sq hLp
  have hS := fun (n i : ℕ) (hi : i ∈ Finset.Icc 1 n) => site hVB hβ hB hCe hE hR hi
  have hC1 : (0 : ℝ) ≤ 3 + 8 * C ^ 2 := by positivity
  exact ⟨⟨3 + 8 * C ^ 2, fun n i hi => ⟨(hS n i hi).1, (hS n i hi).2.2⟩⟩,
    absDev hVB hβ hB hC1 hS, fixed hβ hC1 fun n i hi => (hS n i hi).2.2⟩

end ArwInterface
