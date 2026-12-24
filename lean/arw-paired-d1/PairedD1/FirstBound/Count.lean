/-
Activated random walk in dimension one: the number of sleepers under `π_n` is concentrated at the
scale `n ^ β` (lines 713-717).
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

theorem P1_Count_holds (𝓜 : Set Model) : P1_Count 𝓜 := by
  intro hSol _hPin hMeas hZero _hSam hRet hFin lam hlam β hβ hβ1
  obtain ⟨A, hA, hmom⟩ := hFin lam hlam β hβ hβ1
  -- the bound of `ReturnIneq` may be `0`, so it is raised to `1 / 2` before the logarithm
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = lam.bits.real {s | s 0 = false} := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact measureReal_nonneg
  have hp1 : p < 1 := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 lam.hole
    rw [hp]; simpa [measureReal_def] using h
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = max p (1 / 2) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq1 : q < 1 := by rw [hq]; exact max_lt hp1 (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = -Real.log q := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact neg_pos.2 (Real.log_neg hq0 hq1)
  have hqr : q = Real.exp (-r) := by rw [hr, neg_neg, Real.exp_log hq0]
  have hsol := (hSol lam hlam).1
  have hresp : ∀ n : ℕ, Measurable fun ω => respS 0 ω 0 n 0 0 := fun n => (hMeas 0 0 n 0 0).2.2
  have hbd : ∀ n : ℕ, ∀ᵐ ω ∂lawLeft lam, 0 ≤ (respS 0 ω 0 n 0 0).1 ∧ 0 ≤ (respS 0 ω 0 n 0 0).2 ∧
      (respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 ≤ n ∧
      (respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 = (cnt (termBits ω n) : ℝ) := by
    intro n
    filter_upwards [hsol] with ω hω
    obtain ⟨h1, h2, h3, h4⟩ := hZero ω hω 0 n
    exact ⟨h1, h2, h3, h4 rfl⟩
  have hiF : ∀ n : ℕ, Integrable (fun ω => (respS 0 ω 0 n 0 0).1) (lawLeft lam) ∧
      Integrable (fun ω => (respS 0 ω 0 n 0 0).2) (lawLeft lam) := by
    intro n
    constructor
    · refine Integrable.of_bound (hresp n).fst.aestronglyMeasurable n ?_
      filter_upwards [hbd n] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      linarith [h.2.1, h.2.2.1]
    · refine Integrable.of_bound (hresp n).snd.aestronglyMeasurable n ?_
      filter_upwards [hbd n] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg h.2.1]
      linarith [h.1, h.2.2.1]
  have hk : ∀ n : ℕ, 0 ≤ fmean lam n + gmean lam n ∧ fmean lam n + gmean lam n ≤ n := by
    intro n
    have e : fmean lam n + gmean lam n
        = ∫ ω, ((respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2) ∂lawLeft lam :=
      (integral_add (hiF n).1 (hiF n).2).symm
    rw [e]
    constructor
    · refine integral_nonneg_of_ae ?_
      filter_upwards [hbd n] with ω h
      exact add_nonneg h.1 h.2.1
    · have h := integral_mono_ae ((hiF n).1.add (hiF n).2) (integrable_const (n : ℝ))
        ((hbd n).mono fun _ h => h.2.2.1)
      rwa [integral_const, probReal_univ, one_smul] at h
  refine ⟨min (1 / (2 * A)) (r / 2), 4 + Real.exp (r / 2),
    lt_min (by positivity) (by positivity), by positivity,
    fun n => fmean lam n + gmean lam n, hk, fun n hn t ht => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (1 / (2 * A)) (r / 2) := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨k, hkn⟩ : ∃ k : ℝ, k = fmean lam n + gmean lam n := ⟨_, rfl⟩
  simp only [← hkn]
  obtain ⟨E, hE⟩ : ∃ E : Set (Fin n → Bool),
      E = {x | t * (n : ℝ) ^ β < |(cnt x : ℝ) - k|} := ⟨_, rfl⟩
  rw [← hE]
  have hC0 : 0 ≤ (4 + Real.exp (r / 2)) * Real.exp (-(c * t)) := by positivity
  rcases le_or_gt t ((n : ℝ) ^ (1 - β)) with htn | htn
  swap
  · have hbig : (n : ℝ) < t * (n : ℝ) ^ β := by
      have h := mul_lt_mul_of_pos_right htn (Real.rpow_pos_of_pos hn0 β)
      rwa [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one] at h
    have hempty : E = ∅ := by
      rw [hE]
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      have h1 : (cnt x : ℝ) ≤ n := by
        have : cnt x ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        exact_mod_cast this
      have h2 : |(cnt x : ℝ) - k| ≤ n := by
        rw [hkn]
        refine abs_le.2 ⟨?_, ?_⟩
        · have := (hk n).2
          have : (0 : ℝ) ≤ cnt x := Nat.cast_nonneg _
          linarith
        · have := (hk n).1
          linarith
      have h3 : t * (n : ℝ) ^ β < |(cnt x : ℝ) - k| := hx
      linarith
    have h0 : piFin lam n E = 0 := by
      rw [hempty]
      simp [piFin]
    rw [h0]; exact hC0
  · have htn' : t ≤ n := by
      refine htn.trans ?_
      have h := Real.rpow_le_rpow_of_exponent_le hnR (show 1 - β ≤ 1 by linarith)
      rwa [Real.rpow_one] at h
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Qs β A n := ⟨_, rfl⟩
    have hQe : Q = A * (n : ℝ) ^ β := hQ
    have hQ0 : 0 < Q := by
      rw [hQe]; exact mul_pos hA (Real.rpow_pos_of_pos hn0 _)
    obtain ⟨X, hX⟩ : ∃ X : LineEnv → ℝ, X = fun ω => errS lam ω 0 n 0 0 := ⟨_, rfl⟩
    have hXm : Measurable X := by
      rw [hX]
      have h1 := (hresp n).fst
      have h2 := (hresp n).snd
      unfold errS bigger residS
      exact ((continuous_abs.measurable.comp ((h1.sub_const _).sub_const _)).max
        (continuous_abs.measurable.comp ((h2.sub_const _).sub_const _)))
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = t * (n : ℝ) ^ β / 2 := ⟨_, rfl⟩
    have htail : (lawLeft lam).real {ω | s ≤ X ω} ≤ 2 * Real.exp (-(s / Q)) := by
      have hfm : Measurable fun ω => ENNReal.ofReal (Real.exp (X ω / Q)) :=
        (Real.measurable_exp.comp (hXm.div_const _)).ennreal_ofReal
      have hm : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / Q)) ∂lawLeft lam ≤ 2 := by
        have h := hmom n hn
        rw [← hQ] at h
        rw [hX]; exact h
      have hsub : {ω | s ≤ X ω} ⊆ {ω | ENNReal.ofReal (Real.exp (s / Q))
          ≤ ENNReal.ofReal (Real.exp (X ω / Q))} := fun ω h =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (div_le_div_of_nonneg_right h hQ0.le))
      have h := (measure_mono (μ := lawLeft lam) hsub).trans
        (meas_ge_le_lintegral_div hfm.aemeasurable
          (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top)
      have h' : lawLeft lam {ω | s ≤ X ω} ≤ ENNReal.ofReal (2 * Real.exp (-(s / Q))) := by
        refine h.trans ((ENNReal.div_le_div_right hm _).trans (le_of_eq ?_))
        rw [Real.exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (Real.exp_pos _),
          ENNReal.ofReal_ofNat]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h'
    have hinc : (lawLeft lam).real {ω | termBits ω n ∈ E} ≤ (lawLeft lam).real {ω | s ≤ X ω} := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hbd n] with ω h hω
      have h1 : t * (n : ℝ) ^ β < |(cnt (termBits ω n) : ℝ) - k| := by
        have : termBits ω n ∈ E := hω
        rw [hE] at this
        exact this
      have h2 : |(cnt (termBits ω n) : ℝ) - k| ≤ 2 * X ω := by
        have e : (cnt (termBits ω n) : ℝ) - k
            = ((respS 0 ω 0 n 0 0).1 - fmean lam n) + ((respS 0 ω 0 n 0 0).2 - gmean lam n) := by
          rw [← h.2.2.2, hkn]; ring
        have eX : X ω = max |(respS 0 ω 0 n 0 0).1 - fmean lam n|
            |(respS 0 ω 0 n 0 0).2 - gmean lam n| := by
          rw [hX]
          simp only [errS, bigger, residS, Prod.fst_sub, Prod.snd_sub, Int.cast_zero, sub_self,
            zero_div, sub_zero]
        rw [e, eX, two_mul]
        exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
      change s ≤ X ω
      rw [hs]; linarith
    have hfirst : Real.exp (-(s / Q)) ≤ Real.exp (-(c * t)) := by
      have e : s / Q = 1 / (2 * A) * t := by
        have hp : (n : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
        rw [hs, hQe]; field_simp
      rw [e, Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (by rw [hc]; exact min_le_left _ _) ht0
    have hsecond : q ^ (n / 2) ≤ Real.exp (r / 2) * Real.exp (-(c * t)) := by
      rw [hqr, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have h1 : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
        have : n ≤ 2 * (n / 2) + 1 := by omega
        have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have h2 : c * t ≤ r / 2 * n :=
        mul_le_mul (by rw [hc]; exact min_le_right _ _) htn' ht0 (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h1 hr0.le
      linarith
    have hmain := hRet lam hlam n hn E
    rw [← hp] at hmain
    have hpq : p ^ (n / 2) ≤ q ^ (n / 2) := pow_le_pow_left₀ hp0 (by rw [hq]; exact le_max_left _ _) _
    have h4 := hinc.trans (htail.trans (mul_le_mul_of_nonneg_left hfirst two_pos.le))
    linarith

end ArwHyper
