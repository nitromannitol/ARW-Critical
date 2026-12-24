/-
The covariance of the sum of the centred trials with a function of the bits after the drive
(lower.tex l.510-527). The mean is split by a new draw of the one bit which the `m`-th arrival at
a site reads; the two draws differ only in whether that site is then forced to jump. Summing over
`m` gives `eq:score`.
-/
import Hyperuniformity.ScoreBit

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys)

/-! ### One arrival -/

/-- The part of `eq:score` for the `m`-th arrival at `i`. -/
private lemma score_one [IsProbabilityMeasure S.law] (hGm : MeasurableSet S.net.Gev)
    (two : TwoChoices) (h : S.V → ℕ) (f : (S.V → Bool) → ℝ) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
    (i : S.V) (m : ℕ) (hm : 1 ≤ m) (hn : Measurable fun ω => S.arrivals h ω i) :
    ∫ ω, (if (m : ℤ) ≤ S.arrivals h ω i
        then (num (ω.2 i m) - S.s i) * f (S.finalBits h ω) else 0) ∂S.law
      = (1 - S.s i) * ∫ ω, (if S.arrivals h ω i = m
          then f (S.finalBits h ω) - f (S.forcedBits i (S.after h ω)) else 0) ∂S.law := by
  set H : Env S.A → ℝ := fun ω => if (m : ℤ) ≤ S.arrivals h ω i
    then (num (ω.2 i m) - S.s i) * f (S.finalBits h ω) else 0 with hH
  set G : Env S.A → ℝ := fun ω => if S.arrivals h ω i = m
    then f (S.finalBits h ω) - f (S.forcedBits i (S.after h ω)) else 0 with hG
  have hF : Measurable fun ω => f (S.finalBits h ω) :=
    (measurable_of_finite f).comp (S.measurable_finalBits h)
  have hF' : Measurable fun ω => f (S.forcedBits i (S.after h ω)) :=
    (measurable_of_finite f).comp
      ((S.score_measurable_forcedBits i).comp (S.score_measurable_after h))
  have hHm : Measurable H :=
    Measurable.ite (measurableSet_le measurable_const hn)
      ((((measurable_of_finite num).comp (S.score_measurable_bit i m)).sub_const _).mul hF)
      measurable_const
  have hGmm : Measurable G :=
    Measurable.ite ((measurableSet_singleton (m : ℤ)).preimage hn) (hF.sub hF') measurable_const
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => false)
  have hs0 := S.s_pos i
  have hs1 := S.s_lt i
  have hHC : ∀ ω, |H ω| ≤ C := by
    intro ω
    rw [hH]
    dsimp only
    split_ifs
    · rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hC _)
      rw [abs_le]
      unfold num
      constructor <;> split_ifs <;> linarith
    · simpa using hC0
  have hGC : ∀ ω, |G ω| ≤ C + C := by
    intro ω
    rw [hG]
    dsimp only
    split_ifs
    · exact (abs_sub _ _).trans (add_le_add (hC _) (hC _))
    · simpa using add_nonneg hC0 hC0
  have hlo : ∀ ω, G (S.setBit i m false ω) = 0 := by
    intro ω
    rw [hG]
    dsimp only
    split_ifs with h1
    · rw [S.score_forced_after_of_false h i _ (by rw [h1]; exact S.setBit_self i m false ω),
        sub_self]
    · rfl
  have hGs : ∫ ω, G ω ∂S.law = S.s i * ∫ ω, G (S.setBit i m true ω) ∂S.law := by
    rw [S.score_integral_split hGm i m hm G hGmm _ hGC]
    simp [hlo]
  have hpt : ∀ᵐ ω ∂S.law, S.s i * H (S.setBit i m true ω)
      + (1 - S.s i) * H (S.setBit i m false ω)
        = S.s i * (1 - S.s i) * G (S.setBit i m true ω) := by
    filter_upwards [two S h] with ω hω
    obtain ⟨h1, h2, h3⟩ := hω i m hm
    have et : num ((S.setBit i m true ω).2 i m) = 1 := by
      rw [S.setBit_self]
      rfl
    have ef : num ((S.setBit i m false ω).2 i m) = 0 := by
      rw [S.setBit_self]
      rfl
    simp only [hH, hG, et, ef]
    by_cases hle : (m : ℤ) ≤ S.arrivals h (S.setBit i m true ω) i
    · rw [ite_eq_left hle, ite_eq_left (h1.1 hle)]
      split_ifs with heq
      · rw [h3 heq]
        ring
      · rw [h2 heq]
        ring
    · have hne : S.arrivals h (S.setBit i m true ω) i ≠ m := fun heq => hle heq.ge
      rw [ite_eq_right hle, ite_eq_right (mt h1.2 hle), ite_eq_right hne]
      ring
  have hset : ∀ c, Measurable (S.setBit i m c) := fun c =>
    S.score_measurable_newBit i m _ measurable_const
  have hi : ∀ c, Integrable (fun ω => H (S.setBit i m c ω)) S.law := fun c =>
    Integrable.of_bound (hHm.comp (hset c)).aestronglyMeasurable C (ae_of_all _ fun ω => hHC _)
  rw [S.score_integral_split hGm i m hm H hHm C hHC, hGs, ← integral_const_mul,
    ← integral_const_mul,
    ← integral_add ((hi true).const_mul _) ((hi false).const_mul _), integral_congr_ae hpt,
    integral_const_mul]
  ring

/-! ### All arrivals at one site -/

private lemma sum_arrived (n : ℤ) (T : ℕ) (a : ℕ → ℝ) (F : ℝ) :
    ∑ k ∈ Finset.range T, (if ((k + 1 : ℕ) : ℤ) ≤ n then a k * F else 0)
      = (∑ k ∈ Finset.range (min n.toNat T), a k) * F := by
  rw [← Finset.sum_filter, Finset.sum_mul]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private lemma sum_last (n : ℤ) (T : ℕ) (D : ℝ) :
    ∑ k ∈ Finset.range T, (if n = ((k + 1 : ℕ) : ℤ) then D else 0)
      = if 0 < n ∧ n ≤ T then D else 0 := by
  induction T with
  | zero =>
    rw [Finset.sum_range_zero, ite_eq_right]
    omega
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : n = ((T + 1 : ℕ) : ℤ)
    · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left (by omega), zero_add]
    · rw [ite_eq_right h1, add_zero]
      exact if_congr (by omega) rfl rfl

/-- `eq:score` at one site. -/
private lemma score_site [IsProbabilityMeasure S.law] (hGm : MeasurableSet S.net.Gev)
    (two : TwoChoices) (h : S.V → ℕ) (f : (S.V → Bool) → ℝ) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
    (i : S.V) (hn : Measurable fun ω => S.arrivals h ω i)
    (hni : Integrable (fun ω => (S.arrivals h ω i : ℝ)) S.law) :
    let U : Env S.A → ℝ := fun ω => (∑ k ∈ Finset.range (S.arrivals h ω i).toNat,
      (num (ω.2 i ((k : ℤ) + 1)) - S.s i)) * f (S.finalBits h ω)
    Integrable U S.law ∧ ∫ ω, U ω ∂S.law = (1 - S.s i) * ∫ ω, (if 0 < S.arrivals h ω i
      then f (S.finalBits h ω) - f (S.forcedBits i (S.after h ω)) else 0) ∂S.law := by
  intro U
  set a : Env S.A → ℕ → ℝ := fun ω k => num (ω.2 i ((k + 1 : ℕ) : ℤ)) - S.s i with ha
  set n : Env S.A → ℤ := fun ω => S.arrivals h ω i with hn'
  set F : Env S.A → ℝ := fun ω => f (S.finalBits h ω) with hF'
  set D : Env S.A → ℝ := fun ω => F ω - f (S.forcedBits i (S.after h ω)) with hD
  set u : ℕ → Env S.A → ℝ := fun T ω => ∑ k ∈ Finset.range T,
    (if ((k + 1 : ℕ) : ℤ) ≤ n ω then a ω k * F ω else 0) with hu
  set v : ℕ → Env S.A → ℝ := fun T ω => ∑ k ∈ Finset.range T,
    (if n ω = ((k + 1 : ℕ) : ℤ) then D ω else 0) with hv
  have hF : Measurable F := (measurable_of_finite f).comp (S.measurable_finalBits h)
  have hDm : Measurable D := hF.sub
    ((measurable_of_finite f).comp
      ((S.score_measurable_forcedBits i).comp (S.score_measurable_after h)))
  have ham : ∀ k, Measurable fun ω => a ω k := fun k =>
    ((measurable_of_finite num).comp (S.score_measurable_bit i _)).sub_const _
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => false)
  have hs0 := S.s_pos i
  have hs1 := S.s_lt i
  have ha1 : ∀ ω k, |a ω k| ≤ 1 := by
    intro ω k
    rw [abs_le]
    simp only [ha, num]
    constructor <;> split_ifs <;> linarith
  have hDC : ∀ ω, |D ω| ≤ C + C := fun ω => (abs_sub _ _).trans (add_le_add (hC _) (hC _))
  have htm : ∀ k, Measurable fun ω => if ((k + 1 : ℕ) : ℤ) ≤ n ω then a ω k * F ω else 0 :=
    fun k => Measurable.ite (measurableSet_le measurable_const hn) ((ham k).mul hF)
      measurable_const
  have hsm : ∀ k, Measurable fun ω => if n ω = ((k + 1 : ℕ) : ℤ) then D ω else 0 :=
    fun k => Measurable.ite ((measurableSet_singleton (((k + 1 : ℕ)) : ℤ)).preimage hn) hDm
      measurable_const
  have hti : ∀ k, Integrable (fun ω => if ((k + 1 : ℕ) : ℤ) ≤ n ω then a ω k * F ω else 0)
      S.law := by
    intro k
    refine Integrable.of_bound (htm k).aestronglyMeasurable C (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha1 _ _)).trans (hC _)
    · simpa using hC0
  have hsi : ∀ k, Integrable (fun ω => if n ω = ((k + 1 : ℕ) : ℤ) then D ω else 0) S.law := by
    intro k
    refine Integrable.of_bound (hsm k).aestronglyMeasurable (C + C) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · exact hDC _
    · simpa using add_nonneg hC0 hC0
  have huv : ∀ T, ∫ ω, u T ω ∂S.law = (1 - S.s i) * ∫ ω, v T ω ∂S.law := by
    intro T
    simp only [hu, hv]
    rw [integral_finsetSum _ fun k _ => hti k, integral_finsetSum _ fun k _ => hsi k,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ =>
      S.score_one hGm two h f C hC i (k + 1) (by omega) hn
  have hum : ∀ T, AEStronglyMeasurable (u T) S.law := fun T =>
    (Finset.measurable_sum _ fun k _ => htm k).aestronglyMeasurable
  have hvm : ∀ T, AEStronglyMeasurable (v T) S.law := fun T =>
    (Finset.measurable_sum _ fun k _ => hsm k).aestronglyMeasurable
  have hub : ∀ T ω, ‖u T ω‖ ≤ C * |(n ω : ℝ)| := by
    intro T ω
    simp only [hu]
    rw [sum_arrived, Real.norm_eq_abs, abs_mul, mul_comm C]
    refine mul_le_mul ?_ (hC _) (abs_nonneg _) (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ => ha1 ω k).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← Int.cast_abs,
      ← Int.cast_natCast]
    refine Int.cast_le.2 ?_
    have := le_abs_self (n ω)
    have := abs_nonneg (n ω)
    omega
  have hUu : ∀ ω, ∀ T, (n ω).toNat ≤ T → u T ω = U ω := by
    intro ω T hT
    simp only [hu]
    rw [sum_arrived, min_eq_left hT]
    refine congrArg (· * F ω) (Finset.sum_congr rfl fun k _ => ?_)
    simp only [ha, Nat.cast_add, Nat.cast_one]
  have hut : ∀ ω, Tendsto (fun T => u T ω) atTop (𝓝 (U ω)) := fun ω =>
    tendsto_atTop_of_eventually_const (i₀ := (n ω).toNat) fun T hT => hUu ω T hT
  have hvt : ∀ ω, Tendsto (fun T => v T ω) atTop (𝓝 (if 0 < n ω then D ω else 0)) := by
    intro ω
    refine tendsto_atTop_of_eventually_const (i₀ := (n ω).toNat) fun T hT => ?_
    simp only [hv]
    rw [sum_last]
    exact if_congr (by omega) rfl rfl
  have hvb : ∀ T ω, ‖v T ω‖ ≤ C + C := by
    intro T ω
    simp only [hv]
    rw [sum_last, Real.norm_eq_abs]
    split_ifs
    · exact hDC _
    · simpa using add_nonneg hC0 hC0
  have hbound : Integrable (fun ω => C * |(n ω : ℝ)|) S.law := hni.abs.const_mul C
  have hU : Integrable U S.law := by
    refine hbound.mono' (aestronglyMeasurable_of_tendsto_ae atTop hum (ae_of_all _ hut))
      (ae_of_all _ fun ω => ?_)
    rw [← hUu ω _ le_rfl]
    exact hub _ _
  refine ⟨hU, ?_⟩
  have h1 := tendsto_integral_of_dominated_convergence _ hum hbound
    (fun T => ae_of_all _ (hub T)) (ae_of_all _ hut)
  have h2 := tendsto_integral_of_dominated_convergence (fun _ => C + C) hvm (integrable_const _)
    (fun T => ae_of_all _ (hvb T)) (ae_of_all _ hvt)
  simp only [huv] at h1
  exact tendsto_nhds_unique h1 (h2.const_mul _)

end Sys

open Sys

/-- C3, `eq:score`: the second moments of `eq:var` and the covariance with the final bits. -/
theorem pC3_holds : pC3 := by
  intro sh re cov two S h B f Z
  obtain ⟨hmem, hmean, hsq⟩ := cov S h B
  refine ⟨hmem, hmean, hsq, ?_⟩
  obtain ⟨hAM, _, _, _, _, _, _, _, hSel, _, _, _, _, _, _, _, _, hBLS, _⟩ :=
    sh.1 S (iidBits S.s)
  obtain ⟨_, _, hMJ, hAP, _⟩ := re S (iidBits S.s)
  have hstat : Stationary (iidBits S.s) := hBLS.1 S.s
  have hGm : MeasurableSet S.net.Gev := hAM.2.1
  have hzm : Measurable fun ω => S.net.zL ω (S.int h) := hAM.2.2.2.1 _
  have : IsProbabilityMeasure S.law := S.law_prob
  set C : ℝ := ∑ x, |f x| with hC'
  have hC : ∀ x, |f x| ≤ C := fun x =>
    Finset.single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  have hsite := fun i => S.score_site hGm two h f C hC i
    ((measurable_pi_apply i).comp hzm)
    (S.integral_arrivals h i hstat hMJ hAP hzm).1
  have e : (fun ω => Z ω * f (S.finalBits h ω))
      = fun ω => ∑ i ∈ B, (∑ k ∈ Finset.range (S.arrivals h ω i).toNat,
          (num (ω.2 i ((k : ℤ) + 1)) - S.s i)) * f (S.finalBits h ω) := by
    funext ω
    exact Finset.sum_mul _ _ _
  rw [e, integral_finsetSum _ fun i _ => (hsite i).1]
  exact Finset.sum_congr rfl fun i _ => (hsite i).2

end ArwLower
