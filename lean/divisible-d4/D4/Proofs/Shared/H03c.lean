-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Step H03c: `η(w₀ + Q q)` is a subsolution of the heat equation (l.857-885).

`a` gives the inequality for the mollified potential.  The left side passes to the
limit because the mollified potential converges at every point of finite
potential.  On the right side the mollifier is moved to the test function, and the
trace `b` identifies the limit, which is `≤ 0` by the sign condition.
-/
import D4.Proofs.Shared.HeatSteps
import D4.Proofs.Shared.HeatPot
import D4.Proofs.Shared.HeatSemigroup
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology ContDiff

namespace D4

/-! ### The smooth positive part -/

private lemma H03c_eta_zero {s : ℝ} (hs : s ≤ 0) : heatEta s = 0 := by
  unfold heatEta
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro u hu
    rw [Set.uIcc_of_ge hs] at hu
    exact Real.smoothTransition.zero_of_nonpos hu.2

private lemma H03c_eta_continuous : Continuous heatEta :=
  intervalIntegral.continuous_primitive
    (fun a b => Real.smoothTransition.continuous.intervalIntegrable a b) 0

private lemma H03c_eta_nonneg (s : ℝ) : 0 ≤ heatEta s := by
  rcases le_total s 0 with h | h
  · rw [H03c_eta_zero h]
  · exact intervalIntegral.integral_nonneg h fun u _ => Real.smoothTransition.nonneg u

private lemma H03c_eta_le {w0 : ℝ} (hw0 : w0 ≤ 0) (a : ℝ) : heatEta (w0 + a) ≤ |a| := by
  rcases le_total (w0 + a) 0 with h | h
  · rw [H03c_eta_zero h]
    exact abs_nonneg a
  · have h1 := intervalIntegral.integral_mono_on (μ := volume) h
      (Real.smoothTransition.continuous.intervalIntegrable 0 (w0 + a))
      (intervalIntegrable_const (c := (1 : ℝ)))
      fun u _ => Real.smoothTransition.le_one u
    have h2 : heatEta (w0 + a) ≤ w0 + a := by simpa [heatEta] using h1
    exact le_trans h2 (le_trans (by linarith) (le_abs_self a))

private lemma H03c_trans_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ,
    |Real.smoothTransition a - Real.smoothTransition b| ≤ L * |a - b| := by
  have h : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨K, hK⟩ := h.contDiffOn.exists_lipschitzOnWith (s := Set.Icc (0 : ℝ) 1) one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  refine ⟨K, K.2, fun a b => ?_⟩
  set P := Set.projIcc (0 : ℝ) 1 zero_le_one with hP
  have h1 := hK.dist_le_mul _ (P a).2 _ (P b).2
  rw [hP, Real.smoothTransition.projIcc, Real.smoothTransition.projIcc, Real.dist_eq,
    Real.dist_eq] at h1
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ K.2)
  have h2 := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul a b
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at h2
  exact h2

/-! ### The kernel -/

private lemma H03c_mass {ε : ℝ} (hε : 0 < ε) (x : E4) :
    ∫⁻ z : E4, ENNReal.ofReal (heatKernelBM 4 ε x z) = 1 := by
  have e : ∀ z : E4, heatKernelBM 4 ε x z
      = 4 / Real.pi ^ 2 * (ε ^ 2)⁻¹ * Real.exp (-(2 / ε) * ‖z - x‖ ^ 2) := by
    intro z
    rw [HeatPot_kernel_eq hε, norm_sub_rev]
    congr 2
    ring
  have h0 : (0 : ℝ) ≤ 4 / Real.pi ^ 2 * (ε ^ 2)⁻¹ := by positivity
  simp only [e, ENNReal.ofReal_mul h0]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heatSemi_gauss (by positivity),
    ← ENNReal.ofReal_mul h0]
  have h1 : 4 / Real.pi ^ 2 * (ε ^ 2)⁻¹ * (Real.pi / (2 / ε)) ^ 2 = 1 := by
    have := Real.pi_pos
    field_simp
    ring
  rw [h1, ENNReal.ofReal_one]

private lemma H03c_mass_left {ε : ℝ} (hε : 0 < ε) (y : E4) :
    ∫⁻ x : E4, ENNReal.ofReal (heatKernelBM 4 ε x y) = 1 := by
  have e : ∀ x : E4, heatKernelBM 4 ε x y = heatKernelBM 4 ε y x := by
    intro x
    unfold heatKernelBM
    rw [norm_sub_rev]
  simp only [e]
  exact H03c_mass hε y

private lemma H03c_first :
    ∫⁻ w : E4, ENNReal.ofReal (heatKernelBM 4 1 0 w) * ENNReal.ofReal ‖w‖ ≠ ⊤ := by
  have hle : ∀ w : E4, ENNReal.ofReal (heatKernelBM 4 1 0 w) * ENNReal.ofReal ‖w‖
      ≤ ENNReal.ofReal (4 / Real.pi ^ 2) * ENNReal.ofReal (Real.exp (-1 * ‖w - 0‖ ^ 2)) := by
    intro w
    rw [← ENNReal.ofReal_mul (HeatPot_kernel_nonneg zero_le_one _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [HeatPot_kernel_eq one_pos, zero_sub, norm_neg, sub_zero, one_pow, inv_one, mul_one,
      div_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : ‖w‖ ≤ Real.exp (‖w‖ ^ 2) := by
      have := Real.add_one_le_exp (‖w‖ ^ 2)
      nlinarith [sq_nonneg (‖w‖ - 1)]
    calc Real.exp (-(2 * ‖w‖ ^ 2)) * ‖w‖
        ≤ Real.exp (-(2 * ‖w‖ ^ 2)) * Real.exp (‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = Real.exp (-1 * ‖w‖ ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heatSemi_gauss one_pos]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private lemma H03c_moment : ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∀ x : E4,
    ∫⁻ z : E4, ENNReal.ofReal (heatKernelBM 4 ε x z) * ENNReal.ofReal ‖x - z‖
      ≤ ENNReal.ofReal (M * Real.sqrt ε) := by
  refine ⟨_, ENNReal.toReal_nonneg (a := ∫⁻ w : E4,
    ENNReal.ofReal (heatKernelBM 4 1 0 w) * ENNReal.ofReal ‖w‖), fun ε hε x => ?_⟩
  rw [heatSemi_rescale hε x (fun z => ENNReal.ofReal ‖x - z‖) (by fun_prop)]
  have e : ∀ w : E4, ‖x - (x + Real.sqrt ε • w)‖ = Real.sqrt ε * ‖w‖ := by
    intro w
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have e2 : ∀ w : E4, ENNReal.ofReal (heatKernelBM 4 1 0 w) *
        ENNReal.ofReal ‖x - (x + Real.sqrt ε • w)‖
      = ENNReal.ofReal (Real.sqrt ε) *
        (ENNReal.ofReal (heatKernelBM 4 1 0 w) * ENNReal.ofReal ‖w‖) := by
    intro w
    rw [e w, ENNReal.ofReal_mul (Real.sqrt_nonneg ε)]
    ring
  simp only [e2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal H03c_first, mul_comm]

private lemma H03c_far {s T R : ℝ} (hs : 0 < s) (hsT : s ≤ T) (hR : 1 ≤ R) {x y : E4}
    (hx : ‖x‖ ≤ R) (hy : 2 * R < ‖y‖) :
    heatKernelBM 4 s x y ≤ 8 / Real.pi ^ 2 * Real.exp (-((4 * T)⁻¹ * ‖y‖ ^ 2)) := by
  have hT : 0 < T := lt_of_lt_of_le hs hsT
  have hxy : ‖y‖ / 2 ≤ ‖x - y‖ := by
    have h := norm_sub_norm_le y x
    rw [norm_sub_rev] at h
    linarith
  have h1 : Real.exp (-(2 * ‖x - y‖ ^ 2 / s))
      ≤ Real.exp (-s⁻¹) * Real.exp (-((4 * T)⁻¹ * ‖y‖ ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hy2 : 2 ≤ ‖y‖ := by linarith
    have a1 : ‖y‖ ^ 2 / 2 ≤ 2 * ‖x - y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have a2 : 1 + ‖y‖ ^ 2 / 4 ≤ ‖y‖ ^ 2 / 2 := by nlinarith
    have a3 : (4 * T)⁻¹ * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 / 4 / s := by
      have e : ‖y‖ ^ 2 / 4 / s = (4 * s)⁻¹ * ‖y‖ ^ 2 := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by linarith)) (sq_nonneg _)
    have a4 : (1 + ‖y‖ ^ 2 / 4) / s ≤ 2 * ‖x - y‖ ^ 2 / s :=
      div_le_div_of_nonneg_right (le_trans a2 a1) hs.le
    rw [add_div, one_div] at a4
    linarith only [a3, a4]
  have h2 : (s ^ 2)⁻¹ * Real.exp (-s⁻¹) ≤ 2 := by
    have h := Real.quadratic_le_exp_of_nonneg (inv_nonneg.2 hs.le)
    rw [Real.exp_neg, ← inv_pow, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := inv_nonneg.2 hs.le
    linarith
  rw [HeatPot_kernel_eq hs]
  calc 4 / Real.pi ^ 2 * (s ^ 2)⁻¹ * Real.exp (-(2 * ‖x - y‖ ^ 2 / s))
      ≤ 4 / Real.pi ^ 2 * (s ^ 2)⁻¹ *
        (Real.exp (-s⁻¹) * Real.exp (-((4 * T)⁻¹ * ‖y‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4 / Real.pi ^ 2 * ((s ^ 2)⁻¹ * Real.exp (-s⁻¹)) *
        Real.exp (-((4 * T)⁻¹ * ‖y‖ ^ 2)) := by ring
    _ ≤ 4 / Real.pi ^ 2 * 2 * Real.exp (-((4 * T)⁻¹ * ‖y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
          (Real.exp_nonneg _)
    _ = _ := by ring

/-! ### Gaussian weights -/

/-- A Gaussian weight with any polynomial is integrable for a measure of polynomial growth. -/
private lemma H03c_gauss {μ : Measure E4} {C : ℝ} {k : ℕ}
    (hμ : ∀ R : ℝ, 1 ≤ R → μ (Metric.closedBall 0 R) ≤ ENNReal.ofReal (C * R ^ k))
    (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-(a * ‖y‖ ^ 2))) ∂μ < ⊤ := by
  set C' := max C 0 with hC'
  set A : ℕ → Set E4 := fun n => {y | (n : ℝ) ≤ ‖y‖ ∧ ‖y‖ < n + 1} with hA
  have hcover : (Set.univ : Set E4) ⊆ ⋃ n, A n := fun y _ => by
    refine Set.mem_iUnion.2 ⟨⌊‖y‖⌋₊, Nat.floor_le (norm_nonneg y), Nat.lt_floor_add_one _⟩
  set b : ℕ → ℝ := fun n =>
    2 ^ j * C' * (((n : ℝ) + 1) ^ (2 * j + k) * Real.exp (-a * n)) with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => by
    have : 0 ≤ C' := le_max_right _ _
    positivity
  have hbs : Summable b := by
    refine Summable.mul_left _ ?_
    have h1 := Real.summable_pow_mul_exp_neg_nat_mul (2 * j + k) ha
    have h2 := (summable_nat_add_iff 1).2 h1
    refine (h2.mul_left (Real.exp a)).congr fun n => ?_
    have e : Real.exp (-a * n) = Real.exp a * Real.exp (-a * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    push_cast
    ring
  have hterm : ∀ n, ∫⁻ y in A n,
      ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-(a * ‖y‖ ^ 2))) ∂μ ≤
        ENNReal.ofReal (b n) := by
    intro n
    set c : ℝ := 2 ^ j * ((n : ℝ) + 1) ^ (2 * j) * Real.exp (-a * n) with hc
    have hpt : ∀ y ∈ A n,
        ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-(a * ‖y‖ ^ 2))) ≤
          ENNReal.ofReal c := by
      intro y hy
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨h1, h2⟩ := hy
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h3 : (1 + ‖y‖ ^ 2) ^ j ≤ 2 ^ j * ((n : ℝ) + 1) ^ (2 * j) := by
        rw [pow_mul, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ j
        nlinarith [norm_nonneg y]
      have h4 : Real.exp (-(a * ‖y‖ ^ 2)) ≤ Real.exp (-a * n) := by
        refine Real.exp_le_exp.2 ?_
        have h5 : (n : ℝ) ≤ ‖y‖ ^ 2 := by
          have h6 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            exact_mod_cast Nat.le_self_pow two_ne_zero n
          exact h6.trans (pow_le_pow_left₀ hn h1 2)
        have := mul_le_mul_of_nonneg_left h5 ha.le
        linarith
      exact mul_le_mul h3 h4 (Real.exp_nonneg _) (by positivity)
    have hsub : A n ⊆ Metric.closedBall 0 ((n : ℝ) + 1) := fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hy.2.le
    calc _ ≤ ∫⁻ _ in A n, ENNReal.ofReal c ∂μ := by
          refine setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal c * μ (A n) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (C' * ((n : ℝ) + 1) ^ k) := by
          refine mul_le_mul' le_rfl ((measure_mono hsub).trans ?_)
          refine (hμ _ (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans
            (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = ENNReal.ofReal (b n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [hc, hb, pow_add]
          ring
  calc _ = ∫⁻ y in (Set.univ : Set E4),
        ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-(a * ‖y‖ ^ 2))) ∂μ := by
        rw [Measure.restrict_univ]
    _ ≤ ∫⁻ y in ⋃ n, A n,
        ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-(a * ‖y‖ ^ 2))) ∂μ :=
        lintegral_mono_set hcover
    _ ≤ ∑' n, ∫⁻ y in A n,
        ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-(a * ‖y‖ ^ 2))) ∂μ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' n, ENNReal.ofReal (b n) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' n, b n) := (ENNReal.ofReal_tsum_of_nonneg hb0 hbs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma H03c_weight_le (y : E4) (k : ℕ) :
    (1 + ‖y‖) ^ k ≤ 2 ^ k * (1 + ‖y‖ ^ 2) ^ k := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  nlinarith [norm_nonneg y, sq_nonneg (‖y‖ - 1)]

private noncomputable def H03c_G (μ : Measure E4) (k : ℕ) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ k * Real.exp (-((4 * T)⁻¹ * ‖y‖ ^ 2))) ∂μ

private lemma H03c_G_ne_top {μ : Measure E4} {C : ℝ} {m : ℕ}
    (hμ : ∀ R : ℝ, 1 ≤ R → μ (Metric.closedBall 0 R) ≤ ENNReal.ofReal (C * R ^ m))
    (k : ℕ) {T : ℝ} (hT : 0 < T) : H03c_G μ k T ≠ ⊤ := by
  have h := (H03c_gauss hμ k (a := (4 * T)⁻¹) (by positivity)).ne
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2 ^ k)) h) ?_
  unfold H03c_G
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (H03c_weight_le y k) (Real.exp_nonneg _)

/-! ### The weighted mass of the kernel -/

private noncomputable def H03c_in (μ : Measure E4) (k : ℕ) (s : ℝ) (x : E4) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 s x y * (1 + ‖y‖) ^ k) ∂μ

private noncomputable def H03c_Phi (μ : Measure E4) (k : ℕ) (S : ℝ) (x : E4) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioo 0 S, H03c_in μ k s x

private lemma H03c_in_meas (μ : Measure E4) [SFinite μ] (k : ℕ) :
    Measurable (fun p : ℝ × E4 => H03c_in μ k p.1 p.2) := by
  refine Measurable.lintegral_prod_right'
    (f := fun w : (ℝ × E4) × E4 =>
      ENNReal.ofReal (heatKernelBM 4 w.1.1 w.1.2 w.2 * (1 + ‖w.2‖) ^ k)) ?_
  refine Measurable.ennreal_ofReal (Measurable.mul ?_
    ((measurable_const.add measurable_snd.norm).pow_const k))
  exact heatSemi_kernel_meas.comp
    (f := fun w : (ℝ × E4) × E4 => (w.1.1, w.1.2, w.2)) (by fun_prop)

private lemma H03c_Phi_meas (μ : Measure E4) [SFinite μ] (k : ℕ) (S : ℝ) :
    Measurable (H03c_Phi μ k S) :=
  Measurable.lintegral_prod_left'
    (f := fun p : ℝ × E4 => H03c_in μ k p.1 p.2) (H03c_in_meas μ k)

private lemma H03c_Phi_ne_top {μ : Measure E4} {x : E4} (hx : FinitePot μ x) {S : ℝ}
    (hS : 0 < S) (k : ℕ) : H03c_Phi μ k S x ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2 ^ k)) (hx S hS k).ne) ?_
  unfold H03c_Phi H03c_in
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc heatKernelBM 4 s x y * (1 + ‖y‖) ^ k
      ≤ heatKernelBM 4 s x y * (2 ^ k * (1 + ‖y‖ ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_left (H03c_weight_le y k) (HeatPot_kernel_nonneg hs.1.le x y)
    _ = 2 ^ k * (heatKernelBM 4 s x y * (1 + ‖y‖ ^ 2) ^ k) := by ring

private lemma H03c_ball_in (μ : Measure E4) [IsLocallyFiniteMeasure μ] (k : ℕ) {s T R : ℝ}
    (hs : 0 < s) (hsT : s ≤ T) (hR : 1 ≤ R) :
    ∫⁻ x in Metric.closedBall (0 : E4) R, H03c_in μ k s x
      ≤ ENNReal.ofReal ((1 + 2 * R) ^ k) * μ (Metric.closedBall 0 (2 * R))
        + ENNReal.ofReal (8 / Real.pi ^ 2) * H03c_G μ k T
          * volume (Metric.closedBall (0 : E4) R) := by
  set B2 : Set E4 := Metric.closedBall 0 (2 * R) with hB2
  have hK : Measurable fun w : E4 × E4 => ENNReal.ofReal (heatKernelBM 4 s w.1 w.2) :=
    (heatSemi_kernel_meas.comp
      (f := fun w : E4 × E4 => (s, w.1, w.2)) (by fun_prop)).ennreal_ofReal
  have hsplit : ∀ x ∈ Metric.closedBall (0 : E4) R, H03c_in μ k s x
      ≤ ENNReal.ofReal ((1 + 2 * R) ^ k) *
          (∫⁻ y in B2, ENNReal.ofReal (heatKernelBM 4 s x y) ∂μ)
        + ENNReal.ofReal (8 / Real.pi ^ 2) * H03c_G μ k T := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    unfold H03c_in H03c_G
    rw [← lintegral_add_compl _ (measurableSet_closedBall : MeasurableSet B2),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add (setLIntegral_mono' measurableSet_closedBall fun y hy => ?_)
      (le_trans (setLIntegral_mono' measurableSet_closedBall.compl fun y hy => ?_)
        (setLIntegral_le_lintegral _ _))
    · rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm ((1 + 2 * R) ^ k)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) k)
        (HeatPot_kernel_nonneg hs.le x y))
    · rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc heatKernelBM 4 s x y * (1 + ‖y‖) ^ k
          ≤ 8 / Real.pi ^ 2 * Real.exp (-((4 * T)⁻¹ * ‖y‖ ^ 2)) * (1 + ‖y‖) ^ k :=
            mul_le_mul_of_nonneg_right (H03c_far hs hsT hR hx hy) (by positivity)
        _ = _ := by ring
  refine le_trans (setLIntegral_mono' measurableSet_closedBall hsplit) ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hK.aemeasurable]
  refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
  refine le_trans (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun y => ?_)
    (by rw [setLIntegral_one])
  exact le_trans (setLIntegral_le_lintegral _ _) (H03c_mass_left hs y).le

private lemma H03c_ball_in_ne_top (μ : Measure E4) [IsLocallyFiniteMeasure μ] {C : ℝ} {m : ℕ}
    (hμ : ∀ R : ℝ, 1 ≤ R → μ (Metric.closedBall 0 R) ≤ ENNReal.ofReal (C * R ^ m))
    (k : ℕ) {s R : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hR : 1 ≤ R) :
    ∫⁻ x in Metric.closedBall (0 : E4) R, H03c_in μ k s x ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (H03c_ball_in μ k hs hs1 hR)
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    measure_closedBall_lt_top.ne, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (H03c_G_ne_top hμ k one_pos)) measure_closedBall_lt_top.ne⟩

private lemma H03c_Phi_ball (μ : Measure E4) [IsLocallyFiniteMeasure μ] {C : ℝ} {m : ℕ}
    (hμ : ∀ R : ℝ, 1 ≤ R → μ (Metric.closedBall 0 R) ≤ ENNReal.ofReal (C * R ^ m))
    (k : ℕ) {S : ℝ} (hS : 0 < S) :
    ∃ A : ℝ, ∃ n : ℕ, ∀ R : ℝ, 1 ≤ R →
      ∫⁻ x in Metric.closedBall (0 : E4) R, H03c_Phi μ k S x ≤ ENNReal.ofReal (A * R ^ n) := by
  set G := H03c_G μ k S with hG
  have hGt : G ≠ ⊤ := H03c_G_ne_top hμ k hS
  set V := volume (Metric.ball (0 : E4) 1) with hV
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  set C' := max C 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  refine ⟨S * (3 ^ k * C' * 2 ^ m + 8 / Real.pi ^ 2 * G.toReal * V.toReal), k + m + 4,
    fun R hR => ?_⟩
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hswap : ∫⁻ x in Metric.closedBall (0 : E4) R, H03c_Phi μ k S x
      = ∫⁻ s in Set.Ioo 0 S, ∫⁻ x in Metric.closedBall (0 : E4) R, H03c_in μ k s x := by
    unfold H03c_Phi
    exact lintegral_lintegral_swap
      ((H03c_in_meas μ k).comp measurable_swap).aemeasurable
  have hvol : volume (Metric.closedBall (0 : E4) R) = ENNReal.ofReal (R ^ 4) * V := by
    rw [Measure.addHaar_closedBall volume (0 : E4) hR0, finrank_euclideanSpace_fin]
  have hμR : μ (Metric.closedBall 0 (2 * R)) ≤ ENNReal.ofReal (C' * (2 * R) ^ m) :=
    le_trans (hμ _ (by linarith)) (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  rw [hswap]
  refine le_trans (setLIntegral_mono' measurableSet_Ioo (g := fun _ =>
    ENNReal.ofReal ((1 + 2 * R) ^ k) * ENNReal.ofReal (C' * (2 * R) ^ m)
      + ENNReal.ofReal (8 / Real.pi ^ 2) * G * (ENNReal.ofReal (R ^ 4) * V))
    fun s hs => ?_) ?_
  · refine le_trans (H03c_ball_in μ k hs.1 hs.2.le hR) ?_
    rw [hvol]
    exact add_le_add (mul_le_mul' le_rfl hμR) le_rfl
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_toReal hGt, ← ENNReal.ofReal_toReal hVt,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have h1 : (1 + 2 * R) ^ k ≤ 3 ^ k * R ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have h2 : R ^ k * R ^ m ≤ R ^ (k + m + 4) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hR (by omega)
  have h3 : R ^ 4 ≤ R ^ (k + m + 4) := pow_le_pow_right₀ hR (by omega)
  have h4 : (1 + 2 * R) ^ k * (C' * (2 * R) ^ m)
      ≤ 3 ^ k * C' * 2 ^ m * R ^ (k + m + 4) := by
    calc (1 + 2 * R) ^ k * (C' * (2 * R) ^ m)
        ≤ 3 ^ k * R ^ k * (C' * (2 * R) ^ m) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 3 ^ k * C' * 2 ^ m * (R ^ k * R ^ m) := by
          rw [mul_pow]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : 8 / Real.pi ^ 2 * G.toReal * (R ^ 4 * V.toReal)
      ≤ 8 / Real.pi ^ 2 * G.toReal * V.toReal * R ^ (k + m + 4) := by
    calc 8 / Real.pi ^ 2 * G.toReal * (R ^ 4 * V.toReal)
        = 8 / Real.pi ^ 2 * G.toReal * V.toReal * R ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  calc _ ≤ (3 ^ k * C' * 2 ^ m * R ^ (k + m + 4)
        + 8 / Real.pi ^ 2 * G.toReal * V.toReal * R ^ (k + m + 4)) * S :=
        mul_le_mul_of_nonneg_right (add_le_add h4 h5) hS.le
    _ = _ := by ring

/-! ### The potentials -/

private lemma H03c_pt {μ : Measure E4} {q : ℝ → E4 → ℝ} {C0 : ℝ} {k : ℕ}
    (hC0 : ∀ r y, |q r y| ≤ C0 * (1 + ‖y‖) ^ k) (hC00 : 0 ≤ C0) {s : ℝ} (hs : 0 ≤ s)
    (r : ℝ) (x : E4) :
    ‖∫ y, heatKernelBM 4 s x y * q r y ∂μ‖ₑ ≤ ENNReal.ofReal C0 * H03c_in μ k s x := by
  refine le_trans (enorm_integral_le_lintegral_enorm _) ?_
  unfold H03c_in
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  have hK := HeatPot_kernel_nonneg hs x y
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC00, abs_mul, abs_of_nonneg hK]
  refine ENNReal.ofReal_le_ofReal ?_
  calc heatKernelBM 4 s x y * |q r y|
      ≤ heatKernelBM 4 s x y * (C0 * (1 + ‖y‖) ^ k) := mul_le_mul_of_nonneg_left (hC0 r y) hK
    _ = C0 * (heatKernelBM 4 s x y * (1 + ‖y‖) ^ k) := by ring

private lemma H03c_sub (g : ℝ → ℝ≥0∞) (c : ℝ) (A : Set ℝ) :
    ∫⁻ r in (fun r => c - r) ⁻¹' A, g (c - r) = ∫⁻ s in A, g s :=
  (Measure.measurePreserving_sub_left volume c).setLIntegral_comp_preimage_emb
    (Homeomorph.subLeft c).measurableEmbedding g A

private lemma H03c_piece {μ : Measure E4} {q : ℝ → E4 → ℝ} {C0 : ℝ} {k : ℕ}
    (hC0 : ∀ r y, |q r y| ≤ C0 * (1 + ‖y‖) ^ k) (hC00 : 0 ≤ C0) {c : ℝ} {I A : Set ℝ}
    (hI : MeasurableSet I) (hIc : ∀ r ∈ I, 0 ≤ c - r) (hIA : I ⊆ (fun r => c - r) ⁻¹' A)
    (x : E4) :
    ‖∫ r in I, ∫ y, heatKernelBM 4 (c - r) x y * q r y ∂μ‖ₑ
      ≤ ENNReal.ofReal C0 * ∫⁻ s in A, H03c_in μ k s x := by
  refine le_trans (enorm_integral_le_lintegral_enorm _) ?_
  refine le_trans (setLIntegral_mono' hI
    (g := fun r => ENNReal.ofReal C0 * H03c_in μ k (c - r) x)
    fun r hr => H03c_pt hC0 hC00 (hIc r hr) r x) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl (le_trans (lintegral_mono_set hIA) ?_)
  exact (H03c_sub (fun s => H03c_in μ k s x) c A).le

private lemma H03c_moll_eq (μ : Measure E4) (q : ℝ → E4 → ℝ) (ε t : ℝ) (x : E4) :
    potMoll μ q ε t x
      = ∫ r in Set.Ioo 0 t, ∫ y, heatKernelBM 4 (t + ε - r) x y * q r y ∂μ := by
  unfold potMoll
  simp only [sub_add_eq_add_sub]

private lemma H03c_moll_zero (μ : Measure E4) (q : ℝ → E4 → ℝ) (t : ℝ) (x : E4) :
    potMoll μ q 0 t x = potQ μ q t x := by
  unfold potMoll potQ
  simp only [add_zero]

private lemma H03c_moll_le {μ : Measure E4} {q : ℝ → E4 → ℝ} {C0 : ℝ} {k : ℕ}
    (hC0 : ∀ r y, |q r y| ≤ C0 * (1 + ‖y‖) ^ k) (hC00 : 0 ≤ C0) {ε t T : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (ht : t ≤ T) (x : E4) :
    ‖potMoll μ q ε t x‖ₑ ≤ ENNReal.ofReal C0 * H03c_Phi μ k (T + 1) x := by
  rw [H03c_moll_eq]
  refine le_trans (H03c_piece hC0 hC00 (c := t + ε) (A := Set.Ioo ε (t + ε)) measurableSet_Ioo
    (fun r hr => by linarith [hr.2]) (fun r hr => ?_) x) ?_
  · exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  · exact mul_le_mul' le_rfl (lintegral_mono_set (Set.Ioo_subset_Ioo hε (by linarith)))

private lemma H03c_moll_abs {μ : Measure E4} {q : ℝ → E4 → ℝ} {C0 : ℝ} {k : ℕ}
    (hC0 : ∀ r y, |q r y| ≤ C0 * (1 + ‖y‖) ^ k) (hC00 : 0 ≤ C0) {ε t T : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (ht : t ≤ T) {x : E4} (hx : H03c_Phi μ k (T + 1) x ≠ ⊤) :
    |potMoll μ q ε t x| ≤ C0 * (H03c_Phi μ k (T + 1) x).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)
    (H03c_moll_le hC0 hC00 hε hε1 ht x)
  rwa [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC00] at h

private lemma H03c_inner_meas (μ : Measure E4) [SFinite μ] {q : ℝ → E4 → ℝ}
    (hq : Measurable (Function.uncurry q)) (ε : ℝ) :
    StronglyMeasurable (fun z : (ℝ × E4) × ℝ =>
      ∫ y, heatKernelBM 4 (z.1.1 - z.2 + ε) z.1.2 y * q z.2 y ∂μ) := by
  refine StronglyMeasurable.integral_prod_right'
    (f := fun w : ((ℝ × E4) × ℝ) × E4 =>
      heatKernelBM 4 (w.1.1.1 - w.1.2 + ε) w.1.1.2 w.2 * q w.1.2 w.2) ?_
  refine Measurable.stronglyMeasurable (Measurable.mul ?_ ?_)
  · exact heatSemi_kernel_meas.comp
      (f := fun w : ((ℝ × E4) × ℝ) × E4 => (w.1.1.1 - w.1.2 + ε, w.1.1.2, w.2)) (by fun_prop)
  · exact hq.comp (f := fun w : ((ℝ × E4) × ℝ) × E4 => (w.1.2, w.2)) (by fun_prop)

private lemma H03c_moll_meas (μ : Measure E4) [SFinite μ] {q : ℝ → E4 → ℝ}
    (hq : Measurable (Function.uncurry q)) (ε : ℝ) :
    Measurable (fun p : ℝ × E4 => potMoll μ q ε p.1 p.2) := by
  have h1 := H03c_inner_meas μ hq ε
  have h2 : (fun p : ℝ × E4 => potMoll μ q ε p.1 p.2) = fun p => ∫ r,
      (Set.Ioo 0 p.1).indicator
        (fun r => ∫ y, heatKernelBM 4 (p.1 - r + ε) p.2 y * q r y ∂μ) r := by
    funext p
    rw [integral_indicator measurableSet_Ioo]
    rfl
  have hs : MeasurableSet {z : (ℝ × E4) × ℝ | 0 < z.2 ∧ z.2 < z.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.fst)
  rw [h2]
  refine (StronglyMeasurable.integral_prod_right'
    (f := fun z : (ℝ × E4) × ℝ => (Set.Ioo 0 z.1.1).indicator
      (fun r => ∫ y, heatKernelBM 4 (z.1.1 - r + ε) z.1.2 y * q r y ∂μ) z.2) ?_).measurable
  exact h1.indicator hs

private lemma H03c_potQ_meas (μ : Measure E4) [SFinite μ] {q : ℝ → E4 → ℝ}
    (hq : Measurable (Function.uncurry q)) :
    Measurable (fun p : ℝ × E4 => potQ μ q p.1 p.2) := by
  have h := H03c_moll_meas μ hq 0
  simpa only [H03c_moll_zero] using h

private lemma H03c_moll_tendsto {μ : Measure E4} [IsLocallyFiniteMeasure μ] {q : ℝ → E4 → ℝ}
    (hq : Measurable (Function.uncurry q)) {C0 : ℝ} {k : ℕ}
    (hC0 : ∀ r y, |q r y| ≤ C0 * (1 + ‖y‖) ^ k) (hC00 : 0 ≤ C0) {t : ℝ} (ht : 0 ≤ t) {x : E4}
    (hx : FinitePot μ x) :
    Tendsto (fun ε => potMoll μ q ε t x) (𝓝[>] 0) (𝓝 (potQ μ q t x)) := by
  set f : ℝ → ℝ → ℝ := fun c r => ∫ y, heatKernelBM 4 (c - r) x y * q r y ∂μ with hf
  have hint : ∀ c : ℝ, 0 < c → IntegrableOn (f c) (Set.Ioo 0 c) := by
    intro c hc
    have hm : StronglyMeasurable (f c) := by
      have h := (H03c_inner_meas μ hq 0).comp_measurable
        (measurable_prodMk_left : Measurable fun r : ℝ => ((c, x), r))
      simpa only [Function.comp_def, add_zero] using h
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo
      (g := fun r => ENNReal.ofReal C0 * H03c_in μ k (c - r) x)
      fun r hr => H03c_pt hC0 hC00 (by linarith [hr.2]) r x) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt ?_
      (H03c_Phi_ne_top hx hc k).lt_top)
    refine le_trans (lintegral_mono_set (t := (fun r => c - r) ⁻¹' Set.Ioo 0 c)
      fun r hr => ?_) (H03c_sub (fun s => H03c_in μ k s x) c (Set.Ioo 0 c)).le
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  set D : ℝ → Set ℝ := fun ε => Set.Ioo 0 (t + ε) \ Set.Ioo 0 t with hD
  have hsplit : ∀ ε : ℝ, 0 < ε →
      potQ μ q (t + ε) x - ∫ r in D ε, f (t + ε) r = potMoll μ q ε t x := by
    intro ε hε
    rw [H03c_moll_eq, hD, setIntegral_sdiff measurableSet_Ioo (hint _ (by linarith))
      (Set.Ioo_subset_Ioo le_rfl (by linarith))]
    change potQ μ q (t + ε) x - ((∫ r in Set.Ioo 0 (t + ε), f (t + ε) r)
      - ∫ r in Set.Ioo 0 t, f (t + ε) r) = ∫ r in Set.Ioo 0 t, f (t + ε) r
    have e : potQ μ q (t + ε) x = ∫ r in Set.Ioo 0 (t + ε), f (t + ε) r := rfl
    rw [e, sub_sub_cancel]
  have h1 : Tendsto (fun ε => potQ μ q (t + ε) x) (𝓝[>] 0) (𝓝 (potQ μ q t x)) := by
    have hc : Continuous fun s => potQ μ q s x := HeatPot_continuous hx hq hC0
    have h := (hc.comp (by fun_prop : Continuous fun s : ℝ => t + s)).tendsto 0
    simp only [Function.comp_def, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε => ∫ r in D ε, f (t + ε) r) (𝓝[>] 0) (𝓝 0) := by
    set ν : Measure ℝ := volume.restrict (Set.Ioo 0 1) with hν
    have htot : ∫⁻ s, H03c_in μ k s x ∂ν ≠ ⊤ := H03c_Phi_ne_top hx one_pos k
    have hsm : Tendsto (ν ∘ fun ε : ℝ => Set.Ioc 0 ε) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
        have h := (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
        rw [ENNReal.ofReal_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ => zero_le) fun ε => ?_
      refine le_trans (Measure.restrict_apply_le _ _) ?_
      rw [Real.volume_Ioc, sub_zero]
    have h3 := ENNReal.Tendsto.const_mul (tendsto_setLIntegral_zero htot hsm)
      (Or.inr (ENNReal.ofReal_ne_top (r := C0)))
    rw [mul_zero] at h3
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    rw [ENNReal.toReal_zero] at h4
    refine squeeze_zero_norm' ?_ h4
    have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ENNReal.ofReal C0 *
        (∫⁻ s in Set.Ioc 0 ε, H03c_in μ k s x ∂ν) < ⊤ :=
      h3.eventually_lt_const ENNReal.zero_lt_top
    filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ)), hlt] with ε hε hfin
    have hle : ‖∫ r in D ε, f (t + ε) r‖ₑ
        ≤ ENNReal.ofReal C0 * ∫⁻ s in Set.Ioc 0 ε, H03c_in μ k s x ∂ν := by
      have e : ν.restrict (Set.Ioc 0 ε) = volume.restrict (Set.Ioc 0 ε) := by
        rw [hν, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.2]
        exact fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hε.2⟩
      rw [e]
      have hr : ∀ r ∈ D ε, 0 < t + ε - r ∧ t + ε - r ≤ ε := by
        intro r hr
        obtain ⟨⟨hr0, hr1⟩, hr2⟩ := hr
        have : t ≤ r := by
          by_contra h
          exact hr2 ⟨hr0, not_le.1 h⟩
        exact ⟨by linarith, by linarith⟩
      exact H03c_piece hC0 hC00 (c := t + ε) (A := Set.Ioc 0 ε)
        (measurableSet_Ioo.diff measurableSet_Ioo) (fun r h => (hr r h).1.le) (fun r h => hr r h) x
    have h5 := ENNReal.toReal_mono hfin.ne hle
    rwa [toReal_enorm] at h5
  have h := h1.sub h2
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hsplit ε hε

/-! ### Test functions -/

private lemma H03c_backOp {ψ : ℝ × E4 → ℝ} (hψ : HeatTest ψ) :
    Continuous (backOp ψ) ∧ ∀ p, p ∉ tsupport ψ → backOp ψ p = 0 := by
  set e := EuclideanSpace.basisFun (Fin 4) ℝ with he
  set D : Fin 4 → ℝ × E4 → ℝ := fun i w => fderiv ℝ ψ w (0, e i) with hD
  have hDs : ∀ i, ContDiff ℝ ∞ (D i) := fun i =>
    (hψ.smooth.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hpart : ∀ f : ℝ × E4 → ℝ, Differentiable ℝ f → ∀ (p : ℝ × E4) (v : E4),
      fderiv ℝ (fun z => f (p.1, z)) p.2 v = fderiv ℝ f p (0, v) := by
    intro f hf p v
    have hin : HasFDerivAt (fun z : E4 => (p.1, z)) (ContinuousLinearMap.inr ℝ ℝ E4) p.2 :=
      hasFDerivAt_prodMk_right p.1 p.2
    have h := ((hf (p.1, p.2)).hasFDerivAt.comp p.2 hin).fderiv
    rw [Function.comp_def] at h
    rw [h]
    rfl
  have hdψ : Differentiable ℝ ψ := hψ.smooth.differentiable (by simp)
  have ht : ∀ p : ℝ × E4, deriv (fun s => ψ (s, p.2)) p.1 = fderiv ℝ ψ p (1, 0) := by
    intro p
    have hin : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : E4)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hdψ (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.1 hin).deriv
  have hL : ∀ p : ℝ × E4, Laplacian.laplacian (fun z => ψ (p.1, z)) p.2
      = ∑ i, fderiv ℝ (D i) p (0, e i) := by
    intro p
    set g : E4 → ℝ := fun z => ψ (p.1, z) with hg
    have hgs : ContDiff ℝ ∞ g := hψ.smooth.comp (contDiff_const.prodMk contDiff_id)
    have hdg : Differentiable ℝ (fderiv ℝ g) :=
      (hgs.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : (fun y => fderiv ℝ g y (e i)) = fun y => D i (p.1, y) := by
      funext y
      exact hpart ψ hdψ (p.1, y) (e i)
    have h2 : fderiv ℝ (fun y => fderiv ℝ g y (e i)) p.2 (e i)
        = fderiv ℝ (fderiv ℝ g) p.2 (e i) (e i) := by
      rw [((hdg p.2).hasFDerivAt.clm_apply (hasFDerivAt_const (e i) p.2)).fderiv]
      simp
    rw [← h2, h1]
    exact hpart (D i) ((hDs i).differentiable (by simp)) p (e i)
  have hform : backOp ψ = fun p => -(fderiv ℝ ψ p (1, 0))
      - (∑ i, fderiv ℝ (D i) p (0, e i)) / 8 := by
    funext p
    unfold backOp
    rw [ht p, hL p]
  refine ⟨?_, fun p hp => ?_⟩
  · rw [hform]
    refine ((hψ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).neg.sub
      (Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _)
    exact ((hDs i).continuous_fderiv (by simp)).clm_apply continuous_const
  · have h1 : fderiv ℝ ψ p = 0 := fderiv_of_notMem_tsupport ℝ hp
    have h2 : ∀ i, fderiv ℝ (D i) p = 0 := fun i =>
      fderiv_of_notMem_tsupport ℝ fun h => hp (tsupport_fderiv_apply_subset ℝ _ h)
    simp [hform, h1, h2]

private lemma H03c_test {ψ : ℝ × E4 → ℝ} (hψ : HeatTest ψ) :
    ∃ B L ρ : ℝ, 1 ≤ ρ ∧ 0 ≤ B ∧ 0 ≤ L ∧ (∀ p, |ψ p| ≤ B) ∧ (∀ p, |backOp ψ p| ≤ B) ∧
      (∀ p : ℝ × E4, ρ < ‖p.2‖ → ψ p = 0 ∧ backOp ψ p = 0) ∧
      (∀ t x y, |ψ (t, x) - ψ (t, y)| ≤ L * ‖x - y‖) := by
  obtain ⟨hc, h0⟩ := H03c_backOp hψ
  have hcs : HasCompactSupport (backOp ψ) := HasCompactSupport.intro hψ.compact h0
  obtain ⟨B1, hB1⟩ := hc.bounded_above_of_compact_support hcs
  obtain ⟨B2, hB2⟩ := hψ.smooth.continuous.bounded_above_of_compact_support hψ.compact
  obtain ⟨ρ0, hρ0⟩ := hψ.compact.isBounded.exists_norm_le
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψ.compact hψ.smooth (by simp)
  refine ⟨max (max B1 B2) 0, L, max ρ0 1, le_max_right _ _, le_max_right _ _, L.2,
    fun p => ?_, fun p => ?_, fun p hp => ?_, fun t x y => ?_⟩
  · exact le_trans (hB2 p) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (hB1 p) (le_trans (le_max_left _ _) (le_max_left _ _))
  · have hn : p ∉ tsupport ψ := fun h =>
      (lt_irrefl ‖p.2‖) (lt_of_le_of_lt
        (le_trans (norm_snd_le p) (le_trans (hρ0 p h) (le_max_left _ _))) hp)
    exact ⟨image_eq_zero_of_notMem_tsupport hn, h0 p hn⟩
  · have h := hL.dist_le_mul (t, x) (t, y)
    rwa [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h

/-! ### The step -/

-- One long proof: the default number of heartbeats is not enough for it.
set_option maxHeartbeats 2000000 in
theorem H03c_proof (h01 : H01_finitePoints) (a : H03a_mollified) (b : H03b_trace) :
    H03c_subsolution := by
  intro μ hμ q hq w0 hw0 T hT hsign
  have := hμ.1
  obtain ⟨Cμ, m, hgrow⟩ := hμ.2.1
  obtain ⟨C1, k, hC1⟩ := hq.growth
  set C0 := max C1 0 with hC0def
  have hC00 : 0 ≤ C0 := le_max_right _ _
  have hC0 : ∀ r y, |q r y| ≤ C0 * (1 + ‖y‖) ^ k := fun r y =>
    (hC1 r y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨hfinv, hfinμ⟩ := h01 μ hμ
  have hqm := hq.measurable
  have hQm := H03c_potQ_meas μ hqm
  have hηm : Measurable (fun p : ℝ × E4 => heatEta (w0 + potQ μ q p.1 p.2)) :=
    H03c_eta_continuous.measurable.comp (measurable_const.add hQm)
  obtain ⟨A, n, hA⟩ := H03c_Phi_ball μ hgrow k (S := T + 1) (by linarith)
  have hΦm := H03c_Phi_meas μ k (T + 1)
  refine ⟨hηm, ⟨T * C0 * A, n, fun R hR => ?_⟩, fun ψ hψ hψT => ?_⟩
  · have hle : ∀ p ∈ Set.Ioo (0 : ℝ) T ×ˢ Metric.closedBall (0 : E4) R,
        ENNReal.ofReal (heatEta (w0 + potQ μ q p.1 p.2))
          ≤ ENNReal.ofReal C0 * H03c_Phi μ k (T + 1) p.2 := by
      intro p hp
      refine le_trans (ENNReal.ofReal_le_ofReal (H03c_eta_le hw0 _)) ?_
      rw [← Real.enorm_eq_ofReal_abs, ← H03c_moll_zero]
      exact H03c_moll_le hC0 hC00 le_rfl zero_le_one hp.1.2.le p.2
    refine le_trans (setLIntegral_mono'
      (measurableSet_Ioo.prod measurableSet_closedBall) hle) ?_
    have hm : Measurable fun p : ℝ × E4 => ENNReal.ofReal C0 * H03c_Phi μ k (T + 1) p.2 :=
      measurable_const.mul (hΦm.comp measurable_snd)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
    simp only
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (mul_le_mul' (mul_le_mul' le_rfl (hA R hR)) le_rfl) (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hC00, mul_comm, ← ENNReal.ofReal_mul hT.le]
    congr 1
    ring
  obtain ⟨B, L, ρ, hρ, hB, hL, hψB, hbB, hfar, hψL⟩ := H03c_test hψ
  obtain ⟨Lt, hLt, htr⟩ := H03c_trans_lipschitz
  obtain ⟨M, hM, hmom⟩ := H03c_moment
  obtain ⟨hbc, hb0⟩ := H03c_backOp hψ
  have hρ0 : 0 ≤ ρ := le_trans zero_le_one hρ
  set Bρ : Set E4 := Metric.closedBall 0 ρ with hBρ
  have hmemρ : ∀ x : E4, x ∈ Bρ ↔ ‖x‖ ≤ ρ := fun x => by
    rw [hBρ, Metric.mem_closedBall, dist_zero_right]
  have hψc : Continuous ψ := hψ.smooth.continuous
  have htrm : ∀ ε : ℝ, Measurable (fun p : ℝ × E4 =>
      Real.smoothTransition (w0 + potMoll μ q ε p.1 p.2)) := fun ε =>
    Real.smoothTransition.continuous.measurable.comp
      (measurable_const.add (H03c_moll_meas μ hqm ε))
  have htr1 : ∀ s, |Real.smoothTransition s| ≤ 1 := fun s => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg s)]
    exact Real.smoothTransition.le_one s
  have hVt : volume Bρ ≠ ⊤ := measure_closedBall_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  -- the left side
  have hbT : ∀ p : ℝ × E4, T < p.1 → backOp ψ p = 0 := by
    intro p hp
    refine hb0 p (notMem_tsupport_iff_eventuallyEq.2 ?_)
    have ho : IsOpen {z : ℝ × E4 | T < z.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [ho.mem_nhds hp] with z hz
    exact hψT z (le_of_lt hz)
  have hΦint : Integrable (fun x => (H03c_Phi μ k (T + 1) x).toReal) (volume.restrict Bρ) :=
    integrable_toReal_of_lintegral_ne_top hΦm.aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hA ρ hρ))
  have hLHS : Tendsto (fun ε => ∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4),
      heatEta (w0 + potMoll μ q ε p.1 p.2) * backOp ψ p) (𝓝[>] 0)
      (𝓝 (∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4),
        heatEta (w0 + potQ μ q p.1 p.2) * backOp ψ p)) := by
    set bd : ℝ × E4 → ℝ := (Set.Icc (0 : ℝ) T ×ˢ Bρ).indicator
      (fun p => C0 * (H03c_Phi μ k (T + 1) p.2).toReal * B) with hbd
    have hbdint : Integrable bd := by
      refine (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_closedBall)).2 ?_
      unfold IntegrableOn
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact ((hΦint.const_mul C0).mul_const B).comp_snd _
    have hfin2 : ∀ᵐ p : ℝ × E4 ∂volume.restrict (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4)),
        FinitePot μ p.2 ∧ 0 ≤ p.1 := by
      have h1 : ∀ᵐ p : ℝ × E4, FinitePot μ p.2 := by
        rw [Measure.volume_eq_prod]
        exact Measure.quasiMeasurePreserving_snd.ae hfinv
      filter_upwards [ae_restrict_of_ae h1,
        ae_restrict_mem (measurableSet_Ici.prod MeasurableSet.univ)] with p hp hm
      exact ⟨hp, hm.1⟩
    refine tendsto_integral_filter_of_dominated_convergence bd
      (Eventually.of_forall fun ε => ?_) ?_ hbdint.restrict ?_
    · exact ((H03c_eta_continuous.measurable.comp (measurable_const.add
        (H03c_moll_meas μ hqm ε))).mul hbc.measurable).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with ε hε
      filter_upwards [hfin2] with p hp
      by_cases hm : p ∈ Set.Icc (0 : ℝ) T ×ˢ Bρ
      · rw [hbd, Set.indicator_of_mem hm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (H03c_eta_nonneg _)]
        refine mul_le_mul ?_ (hbB p) (abs_nonneg _) (by positivity)
        exact le_trans (H03c_eta_le hw0 _) (H03c_moll_abs hC0 hC00 hε.1.le hε.2.le hm.1.2
          (H03c_Phi_ne_top hp.1 (by linarith) k))
      · have h0 : backOp ψ p = 0 := by
          by_cases h1 : T < p.1
          · exact hbT p h1
          · refine (hfar p (not_le.1 fun h2 => hm ⟨⟨hp.2, not_lt.1 h1⟩, ?_⟩)).2
            exact (hmemρ _).2 h2
        rw [h0, mul_zero, norm_zero, hbd, Set.indicator_of_notMem hm]
    · filter_upwards [hfin2] with p hp
      exact ((H03c_eta_continuous.tendsto _).comp (tendsto_const_nhds.add
        (H03c_moll_tendsto hqm hC0 hC00 hp.2 hp.1))).mul_const _
  -- the right side
  set G : ℝ → ℝ × E4 → ℝ := fun ε z => ∫ x, heatKernelBM 4 ε x z.2 *
    (ψ (z.1, x) * Real.smoothTransition (w0 + potMoll μ q ε z.1 x)) with hG
  have hGm : ∀ ε, StronglyMeasurable (G ε) := by
    intro ε
    refine StronglyMeasurable.integral_prod_right'
      (f := fun w : (ℝ × E4) × E4 => heatKernelBM 4 ε w.2 w.1.2 *
        (ψ (w.1.1, w.2) * Real.smoothTransition (w0 + potMoll μ q ε w.1.1 w.2))) ?_
    refine Measurable.stronglyMeasurable (Measurable.mul ?_ (Measurable.mul ?_ ?_))
    · exact heatSemi_kernel_meas.comp
        (f := fun w : (ℝ × E4) × E4 => (ε, w.2, w.1.2)) (by fun_prop)
    · exact hψc.measurable.comp (f := fun w : (ℝ × E4) × E4 => (w.1.1, w.2)) (by fun_prop)
    · exact (htrm ε).comp (f := fun w : (ℝ × E4) × E4 => (w.1.1, w.2)) (by fun_prop)
  set V : ℝ := (volume Bρ).toReal with hV
  set g : E4 → ℝ := fun y => (Metric.closedBall (0 : E4) (2 * ρ)).indicator (fun _ => B) y
    + B * V * (8 / Real.pi ^ 2) * Real.exp (-((4 * 1)⁻¹ * ‖y‖ ^ 2)) with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => by
    refine add_nonneg (Set.indicator_nonneg (fun _ _ => hB) y) ?_
    have : 0 ≤ V := ENNReal.toReal_nonneg
    positivity
  have hψtr : ∀ (ε t : ℝ) (x : E4),
      |ψ (t, x) * Real.smoothTransition (w0 + potMoll μ q ε t x)| ≤ Bρ.indicator (fun _ => B) x :=
          by
    intro ε t x
    by_cases hx : x ∈ Bρ
    · rw [Set.indicator_of_mem hx, abs_mul]
      exact le_trans (mul_le_mul (hψB _) (htr1 _) (abs_nonneg _) hB) (mul_one _).le
    · rw [Set.indicator_of_notMem hx,
        (hfar (t, x) (not_le.1 fun h => hx ((hmemρ _).2 h))).1, zero_mul, abs_zero]
  have hGbd : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z, |G ε z| ≤ g z.2 := by
    intro ε hε hε1 z
    have hle : ‖G ε z‖ₑ ≤ ∫⁻ x, ENNReal.ofReal (heatKernelBM 4 ε x z.2) *
        Bρ.indicator (fun _ => ENNReal.ofReal B) x := by
      refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun x => ?_)
      have hK := HeatPot_kernel_nonneg hε.le x z.2
      rw [enorm_mul, Real.enorm_of_nonneg hK, Real.enorm_eq_ofReal_abs]
      refine mul_le_mul' le_rfl ?_
      refine le_trans (ENNReal.ofReal_le_ofReal (hψtr ε z.1 x)) (le_of_eq ?_)
      by_cases hx : x ∈ Bρ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
    have key : ‖G ε z‖ₑ ≤ ENNReal.ofReal (g z.2) := by
      refine le_trans hle ?_
      by_cases hy : z.2 ∈ Metric.closedBall (0 : E4) (2 * ρ)
      · have h1 : ∫⁻ x, ENNReal.ofReal (heatKernelBM 4 ε x z.2) *
              Bρ.indicator (fun _ => ENNReal.ofReal B) x
            ≤ ∫⁻ x, ENNReal.ofReal (heatKernelBM 4 ε x z.2) * ENNReal.ofReal B :=
          lintegral_mono fun x => mul_le_mul' le_rfl
            (Set.indicator_le_self' (fun _ _ => zero_le) x)
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, H03c_mass_left hε, one_mul] at h1
        refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
        simp only [hg, Set.indicator_of_mem hy]
        have : 0 ≤ V := ENNReal.toReal_nonneg
        exact le_add_of_nonneg_right (by positivity)
      · have hy' : 2 * ρ < ‖z.2‖ := by
          rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hy
        set c : ℝ := 8 / Real.pi ^ 2 * Real.exp (-((4 * 1)⁻¹ * ‖z.2‖ ^ 2)) with hc
        have h1 : ∫⁻ x, ENNReal.ofReal (heatKernelBM 4 ε x z.2) *
              Bρ.indicator (fun _ => ENNReal.ofReal B) x
            ≤ ∫⁻ x, Bρ.indicator (fun _ => ENNReal.ofReal c * ENNReal.ofReal B) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Bρ
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal
              (H03c_far hε hε1 hρ ((hmemρ _).1 hx) hy')) le_rfl
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
        rw [lintegral_indicator_const (measurableSet_closedBall : MeasurableSet Bρ)] at h1
        refine le_trans h1 ?_
        have hc0 : 0 ≤ c := by positivity
        rw [← ENNReal.ofReal_toReal hVt, ← hV, ← ENNReal.ofReal_mul hc0,
          ← ENNReal.ofReal_mul (mul_nonneg hc0 hB)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        simp only [hg, Set.indicator_of_notMem hy, zero_add, hc]
        ring
    rw [Real.enorm_eq_ofReal_abs] at key
    exact (ENNReal.ofReal_le_ofReal_iff (hg0 _)).1 key
  set ν : Measure (ℝ × E4) := (volume.restrict (Set.Ioo (0 : ℝ) T)).prod μ with hν
  have hgint : Integrable (fun y => (1 + ‖y‖) ^ k * g y) μ := by
    have h1 : Integrable (fun y => (1 + ‖y‖) ^ k *
        (Metric.closedBall (0 : E4) (2 * ρ)).indicator (fun _ => B) y) μ := by
      have h2 : IntegrableOn (fun y : E4 => (1 + ‖y‖) ^ k * B)
          (Metric.closedBall 0 (2 * ρ)) μ :=
        ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
      refine (h2.integrable_indicator measurableSet_closedBall).congr
        (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Metric.closedBall (0 : E4) (2 * ρ)
      · simp only [Set.indicator_of_mem hy]
      · simp only [Set.indicator_of_notMem hy, mul_zero]
    have h3 : Integrable (fun y : E4 => (1 + ‖y‖) ^ k *
        Real.exp (-((4 * 1)⁻¹ * ‖y‖ ^ 2))) μ := by
      refine ⟨(by fun_prop : Continuous fun y : E4 => (1 + ‖y‖) ^ k *
        Real.exp (-((4 * 1)⁻¹ * ‖y‖ ^ 2))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => by positivity)]
      exact (H03c_G_ne_top hgrow k one_pos).lt_top
    refine (h1.add (h3.const_mul (B * V * (8 / Real.pi ^ 2)))).congr
      (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, hg]
    ring
  have hdom : Integrable (fun z : ℝ × E4 => C0 * ((1 + ‖z.2‖) ^ k * g z.2)) ν :=
    (hgint.const_mul C0).comp_snd _
  have hqG : ∀ (ε : ℝ) (z : ℝ × E4) (u : ℝ), |u| ≤ g z.2 →
      ‖q z.1 z.2 * u‖ ≤ C0 * ((1 + ‖z.2‖) ^ k * g z.2) := by
    intro ε z u hu
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul (hC0 _ _) hu (abs_nonneg _) (by positivity)
  have hqm' : Measurable (fun z : ℝ × E4 => q z.1 z.2) := hqm
  have hqGm : ∀ ε, AEStronglyMeasurable (fun z => q z.1 z.2 * G ε z) ν := fun ε =>
    hqm'.aestronglyMeasurable.mul (hGm ε).aestronglyMeasurable
  have hRHSeq : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4),
        ψ p * (Real.smoothTransition (w0 + potMoll μ q ε p.1 p.2) * fluxMoll μ q ε p.1 p.2)
      = ∫ z, q z.1 z.2 * G ε z ∂ν := by
    intro ε hε hε1
    set P : ℝ × E4 → ℝ := fun p =>
      ψ p * (Real.smoothTransition (w0 + potMoll μ q ε p.1 p.2) * fluxMoll μ q ε p.1 p.2) with hP
    have hfluxm : StronglyMeasurable (fun p : ℝ × E4 => fluxMoll μ q ε p.1 p.2) := by
      refine StronglyMeasurable.integral_prod_right'
        (f := fun w : (ℝ × E4) × E4 => heatKernelBM 4 ε w.1.2 w.2 * q w.1.1 w.2) ?_
      refine Measurable.stronglyMeasurable (Measurable.mul ?_ ?_)
      · exact heatSemi_kernel_meas.comp
          (f := fun w : (ℝ × E4) × E4 => (ε, w.1.2, w.2)) (by fun_prop)
      · exact hqm.comp (f := fun w : (ℝ × E4) × E4 => (w.1.1, w.2)) (by fun_prop)
    have hPm : StronglyMeasurable P :=
      hψc.stronglyMeasurable.mul ((htrm ε).stronglyMeasurable.mul hfluxm)
    have hinm : Measurable (H03c_in μ k ε) :=
      (H03c_in_meas μ k).comp (measurable_const.prodMk measurable_id)
    have hintot := H03c_ball_in_ne_top μ hgrow k hε hε1 hρ
    have hinint : Integrable (fun x => (H03c_in μ k ε x).toReal) (volume.restrict Bρ) :=
      integrable_toReal_of_lintegral_ne_top hinm.aemeasurable hintot
    have hinfin : ∀ᵐ x : E4, x ∈ Bρ → H03c_in μ k ε x ≠ ⊤ := by
      have h := ae_lt_top hinm hintot
      rw [ae_restrict_iff' measurableSet_closedBall] at h
      filter_upwards [h] with x hx hm
      exact (hx hm).ne
    have hPint : Integrable P ((volume.restrict (Set.Ioo (0 : ℝ) T)).prod volume) := by
      have hbd : Integrable (fun p : ℝ × E4 => B * C0 *
          Bρ.indicator (fun x => (H03c_in μ k ε x).toReal) p.2)
          ((volume.restrict (Set.Ioo (0 : ℝ) T)).prod volume) :=
        (((integrable_indicator_iff measurableSet_closedBall).2 hinint).const_mul
          (B * C0)).comp_snd _
      refine hbd.mono' hPm.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hinfin] with p hp
      by_cases hx : p.2 ∈ Bρ
      · have hfl : |fluxMoll μ q ε p.1 p.2| ≤ C0 * (H03c_in μ k ε p.2).toReal := by
          have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp hx))
            (H03c_pt (μ := μ) hC0 hC00 hε.le p.1 p.2)
          rwa [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal hC00] at h
        rw [Set.indicator_of_mem hx]
        simp only [hP, norm_mul, Real.norm_eq_abs]
        calc |ψ p| * (|Real.smoothTransition (w0 + potMoll μ q ε p.1 p.2)| *
              |fluxMoll μ q ε p.1 p.2|)
            ≤ B * (1 * (C0 * (H03c_in μ k ε p.2).toReal)) :=
              mul_le_mul (hψB p) (mul_le_mul (htr1 _) hfl (abs_nonneg _) zero_le_one)
                (by positivity) hB
          _ = _ := by ring
      · rw [Set.indicator_of_notMem hx, mul_zero]
        simp only [hP]
        rw [(hfar p (not_le.1 fun h => hx ((hmemρ _).2 h))).1, zero_mul, norm_zero]
    have hF : ∀ t : ℝ, Integrable (fun w : E4 × E4 => ψ (t, w.1) *
        Real.smoothTransition (w0 + potMoll μ q ε t w.1) *
        (heatKernelBM 4 ε w.1 w.2 * q t w.2)) (volume.prod μ) := by
      intro t
      have hKm : Measurable fun w : E4 × E4 => heatKernelBM 4 ε w.1 w.2 :=
        heatSemi_kernel_meas.comp (f := fun w : E4 × E4 => (ε, w.1, w.2)) (by fun_prop)
      have hKqm : Measurable fun w : E4 × E4 =>
          heatKernelBM 4 ε w.1 w.2 * (1 + ‖w.2‖) ^ k :=
        hKm.mul ((measurable_const.add measurable_snd.norm).pow_const k)
      have hmaj : Integrable (fun w : E4 × E4 => Bρ.indicator (fun _ => (1 : ℝ)) w.1 *
          (heatKernelBM 4 ε w.1 w.2 * (1 + ‖w.2‖) ^ k)) (volume.prod μ) := by
        have hm : Measurable fun w : E4 × E4 => Bρ.indicator (fun _ => (1 : ℝ)) w.1 *
            (heatKernelBM 4 ε w.1 w.2 * (1 + ‖w.2‖) ^ k) :=
          ((measurable_const.indicator measurableSet_closedBall).comp measurable_fst).mul hKqm
        refine ⟨hm.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w =>
          mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
            (mul_nonneg (HeatPot_kernel_nonneg hε.le _ _) (by positivity))),
          lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
        have e : ∀ x : E4, ∫⁻ y, ENNReal.ofReal (Bρ.indicator (fun _ => (1 : ℝ)) x *
              (heatKernelBM 4 ε x y * (1 + ‖y‖) ^ k)) ∂μ
            = Bρ.indicator (H03c_in μ k ε) x := by
          intro x
          by_cases hx : x ∈ Bρ
          · simp only [Set.indicator_of_mem hx, one_mul]
            rfl
          · simp only [Set.indicator_of_notMem hx, zero_mul, ENNReal.ofReal_zero, lintegral_zero]
        simp only [e]
        rw [lintegral_indicator measurableSet_closedBall]
        exact hintot.lt_top
      refine (hmaj.const_mul (B * C0)).mono' ?_ (Eventually.of_forall fun w => ?_)
      · refine Measurable.aestronglyMeasurable (Measurable.mul (Measurable.mul ?_ ?_)
          (hKm.mul ?_))
        · exact hψc.measurable.comp (f := fun w : E4 × E4 => (t, w.1)) (by fun_prop)
        · exact (htrm ε).comp (f := fun w : E4 × E4 => (t, w.1)) (by fun_prop)
        · exact hqm.comp (f := fun w : E4 × E4 => (t, w.2)) (by fun_prop)
      have hK := HeatPot_kernel_nonneg hε.le w.1 w.2
      rw [norm_mul, norm_mul (heatKernelBM 4 ε w.1 w.2), Real.norm_of_nonneg hK]
      have h1 := hψtr ε t w.1
      rw [← Real.norm_eq_abs] at h1
      have h2 : heatKernelBM 4 ε w.1 w.2 * ‖q t w.2‖
          ≤ heatKernelBM 4 ε w.1 w.2 * (C0 * (1 + ‖w.2‖) ^ k) :=
        mul_le_mul_of_nonneg_left (hC0 _ _) hK
      refine le_trans (mul_le_mul h1 h2 (mul_nonneg hK (norm_nonneg _))
        (Set.indicator_nonneg (fun _ _ => hB) _)) (le_of_eq ?_)
      by_cases hx : w.1 ∈ Bρ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
        ring
    have h1 : ∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4), P p
        = ∫ p in Set.Ico (0 : ℝ) T ×ˢ (Set.univ : Set E4), P p := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ici.prod MeasurableSet.univ)
        (Set.prod_mono Set.Ico_subset_Ici_self Set.Subset.rfl) fun p hp => ?_
      have hpT : T ≤ p.1 := by
        by_contra h
        exact hp.2 ⟨⟨hp.1.1, not_le.1 h⟩, Set.mem_univ _⟩
      simp only [hP, hψT p hpT, zero_mul]
    have h2 : ∫ p in Set.Ico (0 : ℝ) T ×ˢ (Set.univ : Set E4), P p
        = ∫ p, P p ∂((volume.restrict (Set.Ioo (0 : ℝ) T)).prod volume) := by
      have e : (Set.Ico (0 : ℝ) T ×ˢ (Set.univ : Set E4) : Set (ℝ × E4))
          =ᵐ[volume] (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set E4) : Set (ℝ × E4)) := by
        rw [Measure.volume_eq_prod]
        exact Measure.set_prod_ae_eq Ioo_ae_eq_Ico.symm (ae_eq_refl _)
      rw [setIntegral_congr_set e, Measure.volume_eq_prod, ← Measure.prod_restrict,
        Measure.restrict_univ]
    have h3 : ∀ t : ℝ, ∫ x, P (t, x) = ∫ y, q t y * G ε (t, y) ∂μ := by
      intro t
      have e1 : ∀ x : E4, P (t, x) = ∫ y, ψ (t, x) *
          Real.smoothTransition (w0 + potMoll μ q ε t x) *
          (heatKernelBM 4 ε x y * q t y) ∂μ := by
        intro x
        rw [integral_const_mul]
        simp only [hP, fluxMoll]
        rw [mul_assoc]
      simp only [e1]
      rw [integral_integral_swap (hF t)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hG]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    have h4 : Integrable (fun z => q z.1 z.2 * G ε z) ν :=
      hdom.mono' (hqGm ε) (Eventually.of_forall fun z => hqG ε z _ (hGbd ε hε hε1 z))
    rw [h1, h2, integral_prod _ hPint, integral_prod _ h4]
    exact integral_congr_ae (Eventually.of_forall h3)
  have hGlim : ∀ z : ℝ × E4, 0 ≤ z.1 → FinitePot μ z.2 →
      Tendsto (fun ε => G ε z) (𝓝[>] 0)
        (𝓝 (ψ z * Real.smoothTransition (w0 + potQ μ q z.1 z.2))) := by
    rintro ⟨t, y⟩ ht hy
    simp only at ht hy ⊢
    set c : ℝ := ψ (t, y) * Real.smoothTransition (w0 + potQ μ q t y) with hc
    have htrace := (b μ hμ q hq y hy).2 t ht
    set I : ℝ → ℝ≥0∞ := fun ε => ∫⁻ x, ENNReal.ofReal
      (heatKernelBM 4 ε y x * |potMoll μ q ε t x - potQ μ q t y|) with hI
    set bnd : ℝ → ℝ≥0∞ := fun ε =>
      ENNReal.ofReal L * ENNReal.ofReal (M * Real.sqrt ε) + ENNReal.ofReal (B * Lt) * I ε with hbnd
    have hbnd0 : Tendsto bnd (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (M * Real.sqrt ε)) (𝓝[>] 0) (𝓝 0) := by
        have h : Continuous fun ε : ℝ => ENNReal.ofReal (M * Real.sqrt ε) :=
          ENNReal.continuous_ofReal.comp (continuous_const.mul Real.continuous_sqrt)
        have h' := h.tendsto 0
        rw [Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero] at h'
        exact h'.mono_left nhdsWithin_le_nhds
      have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofReal_ne_top (r := L)))
      have h3 := ENNReal.Tendsto.const_mul htrace (Or.inr (ENNReal.ofReal_ne_top (r := B * Lt)))
      have h4 := h2.add h3
      rwa [mul_zero, mul_zero, add_zero] at h4
    have hle : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖G ε (t, y) - c‖ₑ ≤ bnd ε := by
      intro ε hε hε1
      have esym : ∀ x : E4, heatKernelBM 4 ε x y = heatKernelBM 4 ε y x := fun x => by
        unfold heatKernelBM
        rw [norm_sub_rev]
      have hK0 : ∀ x, 0 ≤ heatKernelBM 4 ε y x := fun x => HeatPot_kernel_nonneg hε.le y x
      have hKm : Measurable fun x : E4 => heatKernelBM 4 ε y x :=
        heatSemi_kernel_meas.comp (f := fun x : E4 => (ε, y, x)) (by fun_prop)
      have hKint : Integrable fun x : E4 => heatKernelBM 4 ε y x := by
        refine ⟨hKm.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hK0), H03c_mass hε]
        exact ENNReal.one_lt_top
      have hKone : ∫ x : E4, heatKernelBM 4 ε y x = 1 := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hK0)
          hKm.aestronglyMeasurable, H03c_mass hε, ENNReal.toReal_one]
      set h : E4 → ℝ := fun x =>
        ψ (t, x) * Real.smoothTransition (w0 + potMoll μ q ε t x) with hh
      have hhm : Measurable h :=
        (hψc.measurable.comp (f := fun x : E4 => (t, x)) (by fun_prop)).mul
          ((htrm ε).comp (f := fun x : E4 => (t, x)) (by fun_prop))
      have hKh : Integrable fun x => heatKernelBM 4 ε y x * h x := by
        refine (hKint.mul_const B).mono' (hKm.mul hhm).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul, Real.norm_of_nonneg (hK0 x), Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left (le_trans (hψtr ε t x) ?_) (hK0 x)
        exact Set.indicator_le_self' (fun _ _ => hB) x
      have e : G ε (t, y) - c = ∫ x, heatKernelBM 4 ε y x * (h x - c) := by
        have e1 : G ε (t, y) = ∫ x, heatKernelBM 4 ε y x * h x := by
          simp only [hG, hh, esym]
        simp only [mul_sub]
        rw [integral_sub hKh (hKint.mul_const c), integral_mul_const, hKone, one_mul, e1]
      have hpt : ∀ x, ‖heatKernelBM 4 ε y x * (h x - c)‖ₑ
          ≤ ENNReal.ofReal L * (ENNReal.ofReal (heatKernelBM 4 ε y x) * ENNReal.ofReal ‖y - x‖)
            + ENNReal.ofReal (B * Lt) * ENNReal.ofReal
              (heatKernelBM 4 ε y x * |potMoll μ q ε t x - potQ μ q t y|) := by
        intro x
        have hd : |h x - c| ≤ L * ‖y - x‖ + B * Lt * |potMoll μ q ε t x - potQ μ q t y| := by
          have e2 : h x - c = (ψ (t, x) - ψ (t, y)) *
                Real.smoothTransition (w0 + potMoll μ q ε t x)
              + ψ (t, y) * (Real.smoothTransition (w0 + potMoll μ q ε t x)
                - Real.smoothTransition (w0 + potQ μ q t y)) := by
            simp only [hh, hc]
            ring
          rw [e2]
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · rw [abs_mul, norm_sub_rev]
            exact le_trans (mul_le_mul (hψL t x y) (htr1 _) (abs_nonneg _) (by positivity))
              (mul_one _).le
          · rw [abs_mul, mul_assoc]
            refine mul_le_mul (hψB _) ?_ (abs_nonneg _) hB
            have h5 := htr (w0 + potMoll μ q ε t x) (w0 + potQ μ q t y)
            rwa [add_sub_add_left_eq_sub] at h5
        rw [enorm_mul, Real.enorm_of_nonneg (hK0 x), Real.enorm_eq_ofReal_abs,
          ← ENNReal.ofReal_mul (hK0 x), ← ENNReal.ofReal_mul (hK0 x), ← ENNReal.ofReal_mul hL,
          ← ENNReal.ofReal_mul (mul_nonneg hB hLt), ← ENNReal.ofReal_add
          (mul_nonneg hL (mul_nonneg (hK0 x) (norm_nonneg _)))
          (mul_nonneg (mul_nonneg hB hLt) (mul_nonneg (hK0 x) (abs_nonneg _)))]
        refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left hd (hK0 x))
          (le_of_eq ?_))
        ring
      rw [e]
      refine le_trans (enorm_integral_le_lintegral_enorm _) (le_trans (lintegral_mono hpt) ?_)
      have hm1 : Measurable fun x : E4 => ENNReal.ofReal L *
          (ENNReal.ofReal (heatKernelBM 4 ε y x) * ENNReal.ofReal ‖y - x‖) :=
        measurable_const.mul (hKm.ennreal_ofReal.mul (by fun_prop))
      rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add (mul_le_mul' le_rfl (hmom ε hε y)) le_rfl
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbnd0
    rw [ENNReal.toReal_zero] at h4
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h4
    filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ)),
      hbnd0.eventually_lt_const ENNReal.zero_lt_top] with ε hε hfin
    have h5 := ENNReal.toReal_mono hfin.ne (hle ε hε.1 hε.2.le)
    rwa [toReal_enorm] at h5
  set Z : ℝ := ∫ z, q z.1 z.2 * (ψ z * Real.smoothTransition (w0 + potQ μ q z.1 z.2)) ∂ν with hZ
  have hRHS : Tendsto (fun ε => ∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4),
      ψ p * (Real.smoothTransition (w0 + potMoll μ q ε p.1 p.2) * fluxMoll μ q ε p.1 p.2))
      (𝓝[>] 0) (𝓝 Z) := by
    have h1 : Tendsto (fun ε => ∫ z, q z.1 z.2 * G ε z ∂ν) (𝓝[>] 0) (𝓝 Z) := by
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall hqGm) ?_ hdom ?_
      · filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with ε hε
        exact Eventually.of_forall fun z => hqG ε z _ (hGbd ε hε.1 hε.2.le z)
      · have h2 : ∀ᵐ z ∂ν, z.1 ∈ Set.Ioo (0 : ℝ) T :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
        have h3 : ∀ᵐ z ∂ν, FinitePot μ z.2 := Measure.quasiMeasurePreserving_snd.ae hfinμ
        filter_upwards [h2, h3] with z hz2 hz3
        exact (hGlim z hz2.1.le hz3).const_mul _
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with ε hε
    exact (hRHSeq ε hε.1 hε.2.le).symm
  have hZ0 : Z ≤ 0 := by
    by_cases hi : Integrable
        (fun z => q z.1 z.2 * (ψ z * Real.smoothTransition (w0 + potQ μ q z.1 z.2))) ν
    · rw [hZ, integral_prod _ hi]
      refine integral_nonpos_of_ae ?_
      filter_upwards [hsign] with r hr
      refine integral_nonpos_of_ae ?_
      filter_upwards [hr] with y hy
      simp only [Pi.zero_apply]
      rcases le_or_gt (w0 + potQ μ q r y) 0 with h | h
      · rw [Real.smoothTransition.zero_of_nonpos h, mul_zero, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hy h)
          (mul_nonneg (hψ.nonneg _) (Real.smoothTransition.nonneg _))
    · rw [hZ, integral_undef hi]
  refine le_trans (le_of_tendsto_of_tendsto hLHS hRHS ?_) hZ0
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (a μ hμ q hq ε hε w0 hw0).2 ψ hψ

end D4
