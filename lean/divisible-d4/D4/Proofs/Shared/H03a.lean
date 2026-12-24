-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Step 1 of the comparison of §5 (lem:heat, l.839-851): the mollified potential, and the
differential inequality for a smooth convex function of it, tested against nonnegative
functions that may reach time zero.

The potential with the aged kernel is written as one integral over (time, place) of the
source.  It is differentiated twice along the coordinate lines and once in time; the
inequality follows from the chain rule in time, two integrations by parts in space and
the monotonicity of the derivative of the convex function.
-/
import D4.Proofs.Shared.HeatSteps
import D4.Proofs.Shared.HeatSemigroup

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology ContDiff

namespace D4

/-! ### The kernel as a function of age and displacement -/

private noncomputable def H03a_K (s : ℝ) (z : E4) : ℝ :=
  4 / Real.pi ^ 2 * (s ^ 2)⁻¹ * Real.exp (-(2 * ‖z‖ ^ 2 / s))

/-- The derivative of the kernel along the `i`th coordinate. -/
private noncomputable def H03a_K1 (i : Fin 4) (s : ℝ) (z : E4) : ℝ :=
  H03a_K s z * (-(4 * z i / s))

/-- The second derivative of the kernel along the `i`th coordinate. -/
private noncomputable def H03a_K2 (i : Fin 4) (s : ℝ) (z : E4) : ℝ :=
  H03a_K s z * ((4 * z i / s) ^ 2 - 4 / s)

/-- The derivative of the kernel in its age. -/
private noncomputable def H03a_Ks (s : ℝ) (z : E4) : ℝ :=
  H03a_K s z * (2 * ‖z‖ ^ 2 / s ^ 2 - 2 / s)

private noncomputable def H03a_e (i : Fin 4) : E4 := EuclideanSpace.single i 1

private lemma H03a_K_pos {s : ℝ} (hs : 0 < s) (z : E4) : 0 < H03a_K s z := by
  have := Real.pi_pos
  unfold H03a_K
  positivity

private lemma H03a_K_eq {s : ℝ} (hs : 0 < s) (x y : E4) :
    heatKernelBM 4 s x y = H03a_K s (x - y) := HeatPot_kernel_eq hs x y

private lemma H03a_K2_sum (s : ℝ) (z : E4) : ∑ i, H03a_K2 i s z = 8 * H03a_Ks s z := by
  have h : ∑ i, ((4 * z i / s) ^ 2 - 4 / s) = 8 * (2 * ‖z‖ ^ 2 / s ^ 2 - 2 / s) := by
    have h1 : ∀ i, (4 * z i / s) ^ 2 - 4 / s = 16 / s ^ 2 * (z i) ^ 2 - 4 / s := fun i => by
      ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  unfold H03a_K2 H03a_Ks
  rw [← Finset.mul_sum, h]
  ring

private lemma H03a_norm_line (z : E4) (i : Fin 4) (τ : ℝ) :
    ‖z + τ • H03a_e i‖ ^ 2 = ‖z‖ ^ 2 + 2 * τ * z i + τ ^ 2 := by
  have h1 : inner ℝ z (τ • H03a_e i) = τ * z i := by
    simp [H03a_e, inner_smul_right, EuclideanSpace.inner_single_right]
  have h2 : ‖τ • H03a_e i‖ ^ 2 = τ ^ 2 := by
    simp [H03a_e, norm_smul]
  rw [norm_add_sq_real, h1, h2]
  ring

private lemma H03a_coord_line (z : E4) (i : Fin 4) (τ : ℝ) :
    (z + τ • H03a_e i) i = z i + τ := by
  simp [H03a_e]

private lemma H03a_K_line {s : ℝ} (i : Fin 4) (z : E4) (τ : ℝ) :
    HasDerivAt (fun τ => H03a_K s (z + τ • H03a_e i)) (H03a_K1 i s (z + τ • H03a_e i)) τ := by
  have hn : HasDerivAt (fun τ => ‖z + τ • H03a_e i‖ ^ 2) (2 * z i + 2 * τ) τ := by
    simp_rw [H03a_norm_line]
    have := (((hasDerivAt_id τ).const_mul 2).mul_const (z i)).const_add (‖z‖ ^ 2)
    have h := this.add (hasDerivAt_pow 2 τ)
    refine h.congr_deriv ?_
    push_cast
    ring
  have h := (((hn.const_mul 2).div_const s).neg.exp).const_mul (4 / Real.pi ^ 2 * (s ^ 2)⁻¹)
  refine h.congr_deriv ?_
  unfold H03a_K1 H03a_K
  rw [H03a_coord_line]
  try simp only [Pi.neg_apply]
  ring

private lemma H03a_K1_line {s : ℝ} (i : Fin 4) (z : E4) (τ : ℝ) :
    HasDerivAt (fun τ => H03a_K1 i s (z + τ • H03a_e i)) (H03a_K2 i s (z + τ • H03a_e i)) τ := by
  have hc : HasDerivAt (fun τ : ℝ => -(4 * (z i + τ) / s)) (-(4 / s)) τ := by
    have h := ((((hasDerivAt_id τ).const_add (z i)).const_mul 4).div_const s).neg
    refine h.congr_deriv ?_
    ring
  have h := (H03a_K_line (s := s) i z τ).mul hc
  have e : (fun τ => H03a_K1 i s (z + τ • H03a_e i))
      = fun τ => H03a_K s (z + τ • H03a_e i) * -(4 * (z i + τ) / s) := by
    funext σ
    unfold H03a_K1
    rw [H03a_coord_line]
  rw [e]
  refine h.congr_deriv ?_
  unfold H03a_K2 H03a_K1
  rw [H03a_coord_line]
  ring

private lemma H03a_K_age {s : ℝ} (hs : 0 < s) (z : E4) :
    HasDerivAt (fun σ => H03a_K σ z) (H03a_Ks s z) s := by
  have h1 : HasDerivAt (fun σ : ℝ => (σ ^ 2)⁻¹) (-(2 * s) / (s ^ 2) ^ 2) s := by
    have h := (hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs.ne')
    refine h.congr_deriv ?_
    push_cast
    ring
  have h2 : HasDerivAt (fun σ : ℝ => -(2 * ‖z‖ ^ 2 / σ)) (2 * ‖z‖ ^ 2 / s ^ 2) s := by
    have h := ((hasDerivAt_inv hs.ne').const_mul (2 * ‖z‖ ^ 2)).neg
    have e : (fun σ : ℝ => -(2 * ‖z‖ ^ 2 / σ)) = fun σ => -(2 * ‖z‖ ^ 2 * σ⁻¹) := by
      funext σ
      rw [div_eq_mul_inv]
    rw [e]
    refine h.congr_deriv ?_
    ring
  have h := (h1.const_mul (4 / Real.pi ^ 2)).mul h2.exp
  refine h.congr_deriv ?_
  unfold H03a_Ks H03a_K
  field_simp
  ring

/-! ### The two integrals of the kernel, from the shared heat kernel facts -/

private lemma H03a_K_total {s : ℝ} (hs : 0 < s) (x : E4) : ∫ z : E4, H03a_K s (x - z) = 1 := by
  have hπ := Real.pi_pos
  have e : ∀ z : E4, H03a_K s (x - z)
      = 4 / Real.pi ^ 2 * (s ^ 2)⁻¹ * Real.exp (-(2 / s) * ‖z - x‖ ^ 2) := by
    intro z
    unfold H03a_K
    rw [norm_sub_rev]
    ring_nf
  have h1 : ∫ z : E4, Real.exp (-(2 / s) * ‖z - x‖ ^ 2) = (Real.pi / (2 / s)) ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Real.exp_nonneg _)
      (by fun_prop : Continuous fun z : E4 =>
        Real.exp (-(2 / s) * ‖z - x‖ ^ 2)).aestronglyMeasurable,
      heatSemi_gauss (by positivity : 0 < 2 / s), ENNReal.toReal_ofReal (by positivity)]
  simp only [e]
  rw [integral_const_mul, h1]
  field_simp
  ring

private lemma H03a_K_semigroup {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : E4) :
    ∫ z : E4, H03a_K a (x - z) * H03a_K b (z - y) = H03a_K (a + b) (x - y) := by
  have hm : Measurable fun z : E4 => H03a_K a (x - z) * H03a_K b (z - y) := by
    unfold H03a_K
    fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z =>
      mul_nonneg (H03a_K_pos ha _).le (H03a_K_pos hb _).le) hm.aestronglyMeasurable]
  simp only [← H03a_K_eq ha, ← H03a_K_eq hb]
  rw [heatSemi_semigroup ha hb, H03a_K_eq (add_pos ha hb),
    ENNReal.toReal_ofReal (H03a_K_pos (add_pos ha hb) _).le]

/-! ### Domination -/

/-- Gaussian weights with polynomial factors are integrable for a measure of polynomial
growth. -/
private lemma H03a_weight {μ : Measure E4} (hμ : GoodMeasure μ) (m : ℕ) {S : ℝ} (hS : 0 < S) :
    Integrable (fun y : E4 => (1 + ‖y‖) ^ m * Real.exp (-(‖y‖ ^ 2 / S))) μ := by
  obtain ⟨_, ⟨C0, k, hC0⟩, _⟩ := hμ
  set C := max C0 0 with hC
  have hC' : 0 ≤ C := le_max_right _ _
  set c : ℕ → ℝ := fun n => ((n : ℝ) + 2) ^ m * Real.exp (-((n : ℝ) / S)) with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => by positivity
  have hsum : Summable fun n : ℕ => c n * (C * ((n : ℝ) + 1) ^ k) := by
    have h0 := Real.summable_pow_mul_exp_neg_nat_mul (m + k) (inv_pos.2 hS)
    have h1 := ((summable_nat_add_iff 2).2 h0).mul_left (C * Real.exp (2 / S))
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hc0 n) (by positivity)) (fun n => ?_) h1
    have e : C * Real.exp (2 / S) * ((((n + 2 : ℕ)) : ℝ) ^ (m + k)
          * Real.exp (-S⁻¹ * ((n + 2 : ℕ) : ℝ)))
        = c n * (C * ((n : ℝ) + 2) ^ k) := by
      have hexp : Real.exp (2 / S) * Real.exp (-S⁻¹ * ((n + 2 : ℕ) : ℝ))
          = Real.exp (-((n : ℝ) / S)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      simp only [hc, ← hexp]
      push_cast
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC') (hc0 n)
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  refine ⟨(by fun_prop : Continuous fun y : E4 =>
      (1 + ‖y‖) ^ m * Real.exp (-(‖y‖ ^ 2 / S))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => by positivity)]
  have hpt : ∀ y : E4, ENNReal.ofReal ((1 + ‖y‖) ^ m * Real.exp (-(‖y‖ ^ 2 / S)))
      ≤ ∑' n : ℕ, (Metric.closedBall (0 : E4) ((n : ℝ) + 1)).indicator
          (fun _ => ENNReal.ofReal (c n)) y := by
    intro y
    set n := ⌊‖y‖⌋₊ with hn
    have h1 : (n : ℝ) ≤ ‖y‖ := Nat.floor_le (norm_nonneg y)
    have h2 : ‖y‖ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    refine le_trans ?_ (ENNReal.le_tsum n)
    rw [Set.indicator_of_mem (by simpa using h2.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (n : ℝ) ≤ ‖y‖ ^ 2 := by
      have h4 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
      exact h4.trans (pow_le_pow_left₀ (by positivity) h1 2)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) m)
      (Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right h3 hS.le)))
      (Real.exp_nonneg _) (by positivity)
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_tsum fun n =>
    (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).aemeasurable]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun n : ℕ =>
    ENNReal.ofReal (c n * (C * ((n : ℝ) + 1) ^ k))) fun n => ?_) (by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (hc0 n) (mul_nonneg hC' (by positivity))) hsum]
    exact ENNReal.ofReal_lt_top)
  rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet,
    ENNReal.ofReal_mul (hc0 n)]
  refine mul_le_mul' le_rfl ((hC0 _ (by have := n.cast_nonneg (α := ℝ); linarith)).trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- A kernel with a Gaussian bound, up to polynomial factors, at ages bounded from below. -/
private structure H03a_Ker (Φ : ℝ → E4 → ℝ) : Prop where
  meas : Measurable (Function.uncurry Φ)
  bound : ∀ ε : ℝ, 0 < ε → ∃ (A : ℝ), 0 ≤ A ∧ ∀ s, ε ≤ s → ∀ z : E4,
    |Φ s z| ≤ A * (1 + ‖z‖) ^ 2 * Real.exp (-(2 * ‖z‖ ^ 2 / s))

private lemma H03a_ker_mul (P : ℝ → E4 → ℝ) (hPm : Measurable (Function.uncurry P))
    (hP : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ε ≤ s → ∀ z : E4,
      |P s z| ≤ B * (1 + ‖z‖) ^ 2) :
    H03a_Ker (fun s z => H03a_K s z * P s z) := by
  refine ⟨?_, fun ε hε => ?_⟩
  · have hK : Measurable (Function.uncurry H03a_K) := by
      unfold Function.uncurry H03a_K
      fun_prop
    exact hK.mul hPm
  · obtain ⟨B, hB, h⟩ := hP ε hε
    have hπ := Real.pi_pos
    refine ⟨4 / Real.pi ^ 2 * (ε ^ 2)⁻¹ * B, by positivity, fun s hs z => ?_⟩
    have hs0 : 0 < s := hε.trans_le hs
    have hK : H03a_K s z
        ≤ 4 / Real.pi ^ 2 * (ε ^ 2)⁻¹ * Real.exp (-(2 * ‖z‖ ^ 2 / s)) := by
      unfold H03a_K
      gcongr
    rw [abs_mul, abs_of_pos (H03a_K_pos hs0 z)]
    refine (mul_le_mul hK (h s hs z) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring

private lemma H03a_coord_le (z : E4) (i : Fin 4) {ε s : ℝ} (hε : 0 < ε) (hs : ε ≤ s) :
    |4 * z i / s| ≤ 4 / ε * ‖z‖ := by
  have hs0 : 0 < s := hε.trans_le hs
  have hz : |z i| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le z i
  rw [abs_div, abs_mul, abs_of_pos hs0, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc 4 * |z i| / s ≤ 4 * ‖z‖ / ε := by gcongr
    _ = 4 / ε * ‖z‖ := by ring

private lemma H03a_ker_K : H03a_Ker H03a_K := by
  have h := H03a_ker_mul (fun _ _ => 1) measurable_const fun ε _ =>
    ⟨1, zero_le_one, fun s _ z => by
      rw [abs_one, one_mul]
      exact one_le_pow₀ (by linarith [norm_nonneg z])⟩
  simpa only [mul_one] using h

private lemma H03a_ker_K1 (i : Fin 4) : H03a_Ker (H03a_K1 i) := by
  refine H03a_ker_mul (fun s z => -(4 * z i / s)) ?_ fun ε hε => ⟨4 / ε, by positivity,
    fun s hs z => ?_⟩
  · unfold Function.uncurry
    fun_prop
  · rw [abs_neg]
    refine (H03a_coord_le z i hε hs).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [norm_nonneg z]

private lemma H03a_ker_K2 (i : Fin 4) : H03a_Ker (H03a_K2 i) := by
  refine H03a_ker_mul (fun s z => (4 * z i / s) ^ 2 - 4 / s) ?_ fun ε hε =>
    ⟨(4 / ε) ^ 2 + 4 / ε, by positivity, fun s hs z => ?_⟩
  · unfold Function.uncurry
    fun_prop
  · have hs0 : 0 < s := hε.trans_le hs
    have h1 : (4 * z i / s) ^ 2 ≤ (4 / ε) ^ 2 * ‖z‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (H03a_coord_le z i hε hs) 2
    have h2 : 4 / s ≤ 4 / ε := by gcongr
    have h3 : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg z])
    have h4 : ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) (by linarith) 2
    have h5 : 0 ≤ 4 / s := by positivity
    have h6 : |(4 * z i / s) ^ 2 - 4 / s| ≤ (4 * z i / s) ^ 2 + 4 / s := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (4 * z i / s)]
    refine h6.trans ?_
    rw [add_mul]
    refine add_le_add (h1.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))) (h2.trans ?_)
    exact le_mul_of_one_le_right (by positivity) h3

private lemma H03a_ker_Ks : H03a_Ker H03a_Ks := by
  refine H03a_ker_mul (fun s z => 2 * ‖z‖ ^ 2 / s ^ 2 - 2 / s) ?_ fun ε hε =>
    ⟨2 / ε ^ 2 + 2 / ε, by positivity, fun s hs z => ?_⟩
  · unfold Function.uncurry
    fun_prop
  · have hs0 : 0 < s := hε.trans_le hs
    have h1 : 2 * ‖z‖ ^ 2 / s ^ 2 ≤ 2 / ε ^ 2 * ‖z‖ ^ 2 := by
      rw [div_mul_eq_mul_div]
      gcongr
    have h2 : 2 / s ≤ 2 / ε := by gcongr
    have h3 : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg z])
    have h4 : ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) (by linarith) 2
    have h5 : 0 ≤ 2 / s := by positivity
    have h7 : 0 ≤ 2 * ‖z‖ ^ 2 / s ^ 2 := by positivity
    have h6 : |2 * ‖z‖ ^ 2 / s ^ 2 - 2 / s| ≤ 2 * ‖z‖ ^ 2 / s ^ 2 + 2 / s := by
      rw [abs_le]
      constructor <;> linarith
    refine h6.trans ?_
    rw [add_mul]
    refine add_le_add (h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (h2.trans ?_)
    exact le_mul_of_one_le_right (by positivity) h3

private lemma H03a_dom {μ : Measure E4} (hμ : GoodMeasure μ) {q : ℝ → E4 → ℝ}
    (hq : PolyDensity q) {Φ : ℝ → E4 → ℝ} (hΦ : H03a_Ker Φ) {ε : ℝ} (hε : 0 < ε) (S R : ℝ) :
    ∃ G : E4 → ℝ, Integrable G μ ∧ (∀ y, 0 ≤ G y) ∧
      ∀ s ∈ Set.Icc ε S, ∀ x : E4, ‖x‖ ≤ R → ∀ (r : ℝ) (y : E4),
        |Φ s (x - y) * q r y| ≤ G y := by
  obtain ⟨A, hA, hb⟩ := hΦ.bound ε hε
  obtain ⟨C0, k, hC0⟩ := hq.growth
  set C := max C0 0 with hC
  have hC' : 0 ≤ C := le_max_right _ _
  set S' := max S ε with hS'
  have hS0 : 0 < S' := lt_max_of_lt_right hε
  set R' := max R 0 with hR'
  have hR0 : 0 ≤ R' := le_max_right _ _
  set B := A * (1 + R') ^ 2 * C * Real.exp (2 * R' ^ 2 / S') with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨fun y => B * ((1 + ‖y‖) ^ (2 + k) * Real.exp (-(‖y‖ ^ 2 / S'))),
    (H03a_weight hμ (2 + k) hS0).const_mul B, fun y => by positivity, ?_⟩
  intro s hs x hx r y
  have hs0 : 0 < s := hε.trans_le hs.1
  have hxR : ‖x‖ ≤ R' := hx.trans (le_max_left _ _)
  have h1 : (1 + ‖x - y‖) ^ 2 ≤ (1 + R') ^ 2 * (1 + ‖y‖) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    nlinarith [norm_sub_le x y, norm_nonneg y, mul_nonneg hR0 (norm_nonneg y)]
  have h2 : Real.exp (-(2 * ‖x - y‖ ^ 2 / s))
      ≤ Real.exp (2 * R' ^ 2 / S') * Real.exp (-(‖y‖ ^ 2 / S')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hy : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      have := norm_sub_le x (x - y)
      rwa [sub_sub_cancel] at this
    have h3 : ‖y‖ ^ 2 - 2 * R' ^ 2 ≤ 2 * ‖x - y‖ ^ 2 := by
      have h4 : ‖y‖ ^ 2 ≤ (R' + ‖x - y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg y) (by linarith) 2
      nlinarith [sq_nonneg (R' - ‖x - y‖)]
    have h5 : (‖y‖ ^ 2 - 2 * R' ^ 2) / S' ≤ 2 * ‖x - y‖ ^ 2 / s :=
      calc (‖y‖ ^ 2 - 2 * R' ^ 2) / S' ≤ 2 * ‖x - y‖ ^ 2 / S' :=
            div_le_div_of_nonneg_right h3 hS0.le
        _ ≤ 2 * ‖x - y‖ ^ 2 / s :=
            div_le_div_of_nonneg_left (by positivity) hs0 (hs.2.trans (le_max_left _ _))
    rw [sub_div] at h5
    linarith
  have h6 : |q r y| ≤ C * (1 + ‖y‖) ^ k :=
    (hC0 r y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h7 : |Φ s (x - y)| ≤ A * ((1 + R') ^ 2 * (1 + ‖y‖) ^ 2)
      * (Real.exp (2 * R' ^ 2 / S') * Real.exp (-(‖y‖ ^ 2 / S'))) :=
    (hb s hs.1 (x - y)).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) h2
      (Real.exp_nonneg _) (by positivity))
  rw [abs_mul]
  refine (mul_le_mul h7 h6 (abs_nonneg _) (by positivity)).trans_eq ?_
  simp only [hB, pow_add]
  ring

/-! ### Potentials of a kernel -/

private noncomputable def H03a_I (μ : Measure E4) (q : ℝ → E4 → ℝ) (ε : ℝ)
    (Φ : ℝ → E4 → ℝ) (t : ℝ) (x : E4) : ℝ :=
  ∫ a : ℝ × E4, Φ (t - a.1 + ε) (x - a.2) * q a.1 a.2 ∂((volume.restrict (Set.Ioo 0 t)).prod μ)

private noncomputable def H03a_J (μ : Measure E4) (q : ℝ → E4 → ℝ) (ε : ℝ)
    (Φ : ℝ → E4 → ℝ) (t : ℝ) (x : E4) : ℝ :=
  ∫ y, Φ ε (x - y) * q t y ∂μ

private lemma H03a_meas_integrand {q : ℝ → E4 → ℝ} (hq : PolyDensity q) {Φ : ℝ → E4 → ℝ}
    (hΦ : H03a_Ker Φ) (ε t : ℝ) (x : E4) :
    Measurable (fun a : ℝ × E4 => Φ (t - a.1 + ε) (x - a.2) * q a.1 a.2) := by
  have h1 : Measurable (fun a : ℝ × E4 => Φ (t - a.1 + ε) (x - a.2)) :=
    hΦ.meas.comp (f := fun a : ℝ × E4 => (t - a.1 + ε, x - a.2)) (by fun_prop)
  exact h1.mul hq.measurable

private lemma H03a_ae_time {μ : Measure E4} [SFinite μ] (t : ℝ) :
    ∀ᵐ a ∂((volume.restrict (Set.Ioo 0 t)).prod μ), a.1 ∈ Set.Ioo 0 t :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)

private lemma H03a_integrable {μ : Measure E4} [SFinite μ] {q : ℝ → E4 → ℝ} (hq : PolyDensity q)
    {Φ : ℝ → E4 → ℝ} (hΦ : H03a_Ker Φ) {ε : ℝ} {x : E4} {t : ℝ} {G : E4 → ℝ}
    (hG : Integrable G μ)
    (hb : ∀ s ∈ Set.Icc ε (t + ε), ∀ (r : ℝ) (y : E4), |Φ s (x - y) * q r y| ≤ G y) :
    Integrable (fun a : ℝ × E4 => Φ (t - a.1 + ε) (x - a.2) * q a.1 a.2)
      ((volume.restrict (Set.Ioo 0 t)).prod μ) := by
  refine Integrable.mono' (hG.comp_snd _)
    (H03a_meas_integrand hq hΦ ε t x).aestronglyMeasurable ?_
  filter_upwards [H03a_ae_time (μ := μ) t] with a ha
  rw [Real.norm_eq_abs]
  exact hb _ ⟨by linarith [ha.2], by linarith [ha.1]⟩ _ _

/-- Uniform bounds for the potential and for the flux of a kernel on a box. -/
private lemma H03a_box_bound {μ : Measure E4} (hμ : GoodMeasure μ) {q : ℝ → E4 → ℝ}
    (hq : PolyDensity q) {Φ : ℝ → E4 → ℝ} (hΦ : H03a_Ker Φ) {ε : ℝ} (hε : 0 < ε) {T : ℝ}
    (hT : 0 ≤ T) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (x : E4), 0 ≤ t → t ≤ T → ‖x‖ ≤ R →
      |H03a_I μ q ε Φ t x| ≤ M ∧ |H03a_J μ q ε Φ t x| ≤ M := by
  have := hμ.1
  obtain ⟨G, hG, hG0, hb⟩ := H03a_dom hμ hq hΦ hε (T + ε) R
  have hI0 : 0 ≤ ∫ y, G y ∂μ := integral_nonneg hG0
  refine ⟨(T + 1) * ∫ y, G y ∂μ, mul_nonneg (by linarith) hI0, fun t x ht htT hx => ⟨?_, ?_⟩⟩
  · have h1 : |H03a_I μ q ε Φ t x|
        ≤ ∫ a, G a.2 ∂((volume.restrict (Set.Ioo 0 t)).prod μ) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hG.comp_snd _) ?_
      filter_upwards [H03a_ae_time (μ := μ) t] with a ha
      rw [Real.norm_eq_abs]
      exact hb _ ⟨by linarith [ha.2], by linarith [ha.1]⟩ x hx _ _
    rw [integral_fun_snd, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le ht,
      smul_eq_mul, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hI0)
  · have h1 : |H03a_J μ q ε Φ t x| ≤ ∫ y, G y ∂μ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hG (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs]
      exact hb ε ⟨le_rfl, by linarith⟩ x hx _ _
    exact h1.trans (le_mul_of_one_le_left hI0 (by linarith))

private lemma H03a_I_measurable {μ : Measure E4} [SFinite μ] {q : ℝ → E4 → ℝ} (hq : PolyDensity q)
    {Φ : ℝ → E4 → ℝ} (hΦ : H03a_Ker Φ) (ε : ℝ) :
    Measurable (fun p : ℝ × E4 => H03a_I μ q ε Φ p.1 p.2) := by
  set F : (ℝ × E4) × (ℝ × E4) → ℝ :=
    {w : (ℝ × E4) × (ℝ × E4) | 0 < w.2.1 ∧ w.2.1 < w.1.1}.indicator
      (fun w => Φ (w.1.1 - w.2.1 + ε) (w.1.2 - w.2.2) * q w.2.1 w.2.2) with hF
  have hFm : Measurable F := by
    refine Measurable.indicator ?_ ?_
    · have h1 : Measurable (fun w : (ℝ × E4) × (ℝ × E4) =>
          Φ (w.1.1 - w.2.1 + ε) (w.1.2 - w.2.2)) :=
        hΦ.meas.comp (f := fun w : (ℝ × E4) × (ℝ × E4) =>
          (w.1.1 - w.2.1 + ε, w.1.2 - w.2.2)) (by fun_prop)
      exact h1.mul (hq.measurable.comp measurable_snd)
    · exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt (measurable_fst.comp measurable_snd)
          (measurable_fst.comp measurable_fst))
  have h := (hFm.stronglyMeasurable.integral_prod_right' (ν := volume.prod μ)).measurable
  have e : (fun p : ℝ × E4 => H03a_I μ q ε Φ p.1 p.2)
      = fun p => ∫ a, F (p, a) ∂(volume.prod μ) := by
    funext p
    unfold H03a_I
    rw [Measure.restrict_prod_eq_prod_univ, ← integral_indicator
      (measurableSet_Ioo.prod MeasurableSet.univ)]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [hF, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioo,
      Set.mem_univ, and_true]
  rw [e]
  exact h

private lemma H03a_J_measurable {μ : Measure E4} [SFinite μ] {q : ℝ → E4 → ℝ} (hq : PolyDensity q)
    {Φ : ℝ → E4 → ℝ} (hΦ : H03a_Ker Φ) (ε : ℝ) :
    Measurable (fun p : ℝ × E4 => H03a_J μ q ε Φ p.1 p.2) := by
  have h1 : Measurable (fun w : (ℝ × E4) × E4 => Φ ε (w.1.2 - w.2) * q w.1.1 w.2) := by
    have h2 : Measurable (fun w : (ℝ × E4) × E4 => Φ ε (w.1.2 - w.2)) :=
      hΦ.meas.comp (f := fun w : (ℝ × E4) × E4 => (ε, w.1.2 - w.2)) (by fun_prop)
    exact h2.mul (hq.measurable.comp (f := fun w : (ℝ × E4) × E4 => (w.1.1, w.2)) (by fun_prop))
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- Differentiation of a potential along a coordinate line. -/
private lemma H03a_I_line {μ : Measure E4} (hμ : GoodMeasure μ) {q : ℝ → E4 → ℝ}
    (hq : PolyDensity q) {Φ Φ' : ℝ → E4 → ℝ} (hΦ : H03a_Ker Φ) (hΦ' : H03a_Ker Φ') {ε : ℝ}
    (hε : 0 < ε) (i : Fin 4)
    (hd : ∀ (s : ℝ) (z : E4) (τ : ℝ),
      HasDerivAt (fun τ => Φ s (z + τ • H03a_e i)) (Φ' s (z + τ • H03a_e i)) τ)
    (t : ℝ) (x : E4) :
    HasDerivAt (fun τ : ℝ => H03a_I μ q ε Φ t (x + τ • H03a_e i)) (H03a_I μ q ε Φ' t x) 0 := by
  have := hμ.1
  obtain ⟨G, hG, _, hb⟩ := H03a_dom hμ hq hΦ hε (t + ε) (‖x‖ + 1)
  obtain ⟨G', hG', _, hb'⟩ := H03a_dom hμ hq hΦ' hε (t + ε) (‖x‖ + 1)
  have hnorm : ∀ τ ∈ Metric.ball (0 : ℝ) 1, ‖x + τ • H03a_e i‖ ≤ ‖x‖ + 1 := by
    intro τ hτ
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul]
    have h1 : ‖τ‖ < 1 := by simpa using hτ
    have h2 : ‖H03a_e i‖ = 1 := by simp [H03a_e]
    rw [h2, mul_one]
    exact h1.le
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume.restrict (Set.Ioo 0 t)).prod μ) (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1)
    (F := fun τ a => Φ (t - a.1 + ε) (x + τ • H03a_e i - a.2) * q a.1 a.2)
    (F' := fun τ a => Φ' (t - a.1 + ε) (x + τ • H03a_e i - a.2) * q a.1 a.2)
    (bound := fun a => G' a.2) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun τ =>
      (H03a_meas_integrand hq hΦ ε t (x + τ • H03a_e i)).aestronglyMeasurable)
    (by
      simp only [zero_smul, add_zero]
      exact H03a_integrable hq hΦ hG fun s hs r y => hb s hs x (by linarith) r y)
    (H03a_meas_integrand hq hΦ' ε t (x + (0 : ℝ) • H03a_e i)).aestronglyMeasurable
    (by
      filter_upwards [H03a_ae_time (μ := μ) t] with a ha τ hτ
      rw [Real.norm_eq_abs]
      exact hb' _ ⟨by linarith [ha.2], by linarith [ha.1]⟩ _ (hnorm τ hτ) _ _)
    (hG'.comp_snd _)
    (by
      refine Eventually.of_forall fun a τ _ => ?_
      have e : ∀ σ : ℝ, x + σ • H03a_e i - a.2 = (x - a.2) + σ • H03a_e i := fun σ => by abel
      simp only [e]
      exact (hd _ _ τ).mul_const _)
  have h2 := h.2
  simp only [zero_smul, add_zero] at h2
  exact h2

/-- The potential is the time integral of its derivative in the age and of the flux. -/
private lemma H03a_time {μ : Measure E4} (hμ : GoodMeasure μ) {q : ℝ → E4 → ℝ}
    (hq : PolyDensity q) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) (x : E4) :
    IntegrableOn (fun s => H03a_I μ q ε H03a_Ks s x) (Set.Ioo 0 t) ∧
    IntegrableOn (fun s => H03a_J μ q ε H03a_K s x) (Set.Ioo 0 t) ∧
    H03a_I μ q ε H03a_K t x
      = (∫ s in Set.Ioo 0 t, H03a_I μ q ε H03a_Ks s x)
        + ∫ s in Set.Ioo 0 t, H03a_J μ q ε H03a_K s x := by
  have := hμ.1
  obtain ⟨G, hG, hG0, hb⟩ := H03a_dom hμ hq H03a_ker_K hε (t + ε) ‖x‖
  obtain ⟨Gs, hGs, hGs0, hbs⟩ := H03a_dom hμ hq H03a_ker_Ks hε (t + ε) ‖x‖
  set ν := (volume.restrict (Set.Ioo 0 t)).prod μ with hν
  set H : ℝ → ℝ × E4 → ℝ := fun s a =>
    {w : ℝ × (ℝ × E4) | w.2.1 < w.1}.indicator
      (fun w => H03a_Ks (w.1 - w.2.1 + ε) (x - w.2.2) * q w.2.1 w.2.2) (s, a) with hH
  have hHm : Measurable (Function.uncurry H) := by
    refine Measurable.indicator ?_ (measurableSet_lt (measurable_fst.comp measurable_snd)
      measurable_fst)
    have h1 : Measurable (fun w : ℝ × (ℝ × E4) => H03a_Ks (w.1 - w.2.1 + ε) (x - w.2.2)) :=
      H03a_ker_Ks.meas.comp (f := fun w : ℝ × (ℝ × E4) => (w.1 - w.2.1 + ε, x - w.2.2))
        (by fun_prop)
    exact h1.mul (hq.measurable.comp measurable_snd)
  have hHi : Integrable (Function.uncurry H) ((volume.restrict (Set.Ioo 0 t)).prod ν) := by
    refine Integrable.mono' ((hGs.comp_snd (volume.restrict (Set.Ioo 0 t))).comp_snd _)
      hHm.aestronglyMeasurable ?_
    have h1 : ∀ᵐ w ∂(volume.restrict (Set.Ioo 0 t)).prod ν, w.1 ∈ Set.Ioo 0 t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have h2 : ∀ᵐ w ∂(volume.restrict (Set.Ioo 0 t)).prod ν, w.2.1 ∈ Set.Ioo 0 t :=
      Measure.quasiMeasurePreserving_snd.ae (H03a_ae_time (μ := μ) t)
    filter_upwards [h1, h2] with w hw1 hw2
    rw [Real.norm_eq_abs]
    simp only [Function.uncurry, hH, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h
    · exact hbs _ ⟨by linarith, by linarith [hw1.2, hw2.1]⟩ x le_rfl _ _
    · rw [abs_zero]
      exact hGs0 _
  -- the potential of the derivative in the age, at a time below `t`
  have hIs : ∀ s ∈ Set.Ioo 0 t, H03a_I μ q ε H03a_Ks s x = ∫ a, H s a ∂ν := by
    intro s hs
    unfold H03a_I
    have e : (volume.restrict (Set.Ioo 0 s)).prod μ = ν.restrict (Set.Iio s ×ˢ Set.univ) := by
      rw [hν, ← Measure.prod_restrict, Measure.restrict_univ,
        Measure.restrict_restrict measurableSet_Iio]
      congr 2
      ext r
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      constructor
      · exact fun h => ⟨h.2, h.1, h.2.trans hs.2⟩
      · exact fun h => ⟨h.2.1, h.1⟩
    rw [e, ← integral_indicator (measurableSet_Iio.prod MeasurableSet.univ)]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [hH, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iio,
      Set.mem_univ, and_true]
  -- integrating out the time first
  have hinner : ∀ᵐ a ∂ν, ∫ s in Set.Ioo 0 t, H s a
      = H03a_K (t - a.1 + ε) (x - a.2) * q a.1 a.2 - H03a_K ε (x - a.2) * q a.1 a.2 := by
    filter_upwards [H03a_ae_time (μ := μ) t] with a ha
    have e : (fun s => H s a) = (Set.Ioi a.1).indicator
        (fun s => H03a_Ks (s - a.1 + ε) (x - a.2) * q a.1 a.2) := by
      funext s
      simp only [hH, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi]
    have e2 : Set.Ioo 0 t ∩ Set.Ioi a.1 = Set.Ioo a.1 t := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
      constructor
      · exact fun h => ⟨h.2, h.1.2⟩
      · exact fun h => ⟨⟨ha.1.trans h.1, h.2⟩, h.1⟩
    rw [e, setIntegral_indicator measurableSet_Ioi, e2, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ha.2.le, intervalIntegral.integral_mul_const]
    have hpos : ∀ s ∈ Set.uIcc a.1 t, 0 < s - a.1 + ε := fun s hs => by
      rw [Set.uIcc_of_le ha.2.le] at hs
      linarith [hs.1]
    have hftc : ∫ s in a.1..t, H03a_Ks (s - a.1 + ε) (x - a.2)
        = H03a_K (t - a.1 + ε) (x - a.2) - H03a_K (a.1 - a.1 + ε) (x - a.2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => H03a_K (s - a.1 + ε) (x - a.2)) (fun s hs => ?_) ?_
      · exact (H03a_K_age (hpos s hs) (x - a.2)).comp s
          (((hasDerivAt_id s).sub_const a.1).add_const ε) |>.congr_deriv (mul_one _)
      · refine ContinuousOn.intervalIntegrable fun s hs => ?_
        have h0 := (hpos s hs).ne'
        have hc : ContinuousAt (fun σ : ℝ => H03a_Ks σ (x - a.2)) (s - a.1 + ε) := by
          unfold H03a_Ks H03a_K
          fun_prop (disch := first | assumption | exact pow_ne_zero 2 h0)
        exact (hc.comp (f := fun s => s - a.1 + ε) (by fun_prop)).continuousWithinAt
    rw [hftc, sub_self, zero_add, sub_mul]
  have hIi : Integrable (fun a : ℝ × E4 => H03a_K (t - a.1 + ε) (x - a.2) * q a.1 a.2) ν :=
    H03a_integrable hq H03a_ker_K hG fun s hs r y => hb s hs x le_rfl r y
  have hJi : Integrable (fun a : ℝ × E4 => H03a_K ε (x - a.2) * q a.1 a.2) ν := by
    refine Integrable.mono' (hG.comp_snd _) ?_ (Eventually.of_forall fun a => ?_)
    · have h1 : Measurable (fun a : ℝ × E4 => H03a_K ε (x - a.2)) :=
        H03a_ker_K.meas.comp (f := fun a : ℝ × E4 => (ε, x - a.2)) (by fun_prop)
      exact (h1.mul hq.measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hb ε ⟨le_rfl, by linarith⟩ x le_rfl _ _
  have hsI : IntegrableOn (fun s => H03a_I μ q ε H03a_Ks s x) (Set.Ioo 0 t) := by
    refine hHi.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hIs s hs).symm
  have hsJ : IntegrableOn (fun s => H03a_J μ q ε H03a_K s x) (Set.Ioo 0 t) :=
    hJi.integral_prod_left
  refine ⟨hsI, hsJ, ?_⟩
  have h1 : ∫ s in Set.Ioo 0 t, H03a_I μ q ε H03a_Ks s x
      = ∫ a, (∫ s in Set.Ioo 0 t, H s a) ∂ν := by
    rw [setIntegral_congr_fun measurableSet_Ioo hIs]
    exact integral_integral_swap hHi
  have h2 : ∫ s in Set.Ioo 0 t, H03a_J μ q ε H03a_K s x
      = ∫ a, H03a_K ε (x - a.2) * q a.1 a.2 ∂ν := (integral_prod _ hJi).symm
  rw [h1, h2, integral_congr_ae hinner, integral_sub hIi hJi, sub_add_cancel]
  rfl

/-! ### The convex function -/

private lemma H03a_eta_deriv (s : ℝ) : HasDerivAt heatEta (Real.smoothTransition s) s :=
  Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 s |>.hasDerivAt

private lemma H03a_eta_lipschitz : LipschitzWith 1 heatEta := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun s => (H03a_eta_deriv s).differentiableAt)
    fun s => ?_
  rw [(H03a_eta_deriv s).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg s)]
  exact Real.smoothTransition.le_one s

private lemma H03a_eta_zero {s : ℝ} (hs : s ≤ 0) : heatEta s = 0 := by
  unfold heatEta
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro u hu
  rw [Set.uIcc_of_ge hs] at hu
  exact Real.smoothTransition.zero_of_nonpos hu.2

private lemma H03a_eta_abs (s : ℝ) : |heatEta s| ≤ |s| := by
  have h := H03a_eta_lipschitz.dist_le_mul s 0
  rw [H03a_eta_zero le_rfl, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, NNReal.coe_one,
    one_mul] at h
  exact h

private lemma H03a_eta_continuous : Continuous heatEta := H03a_eta_lipschitz.continuous

/-! ### Integration by parts -/

/-- In time, at a fixed place. -/
private lemma H03a_time_parts {μ : Measure E4} (hμ : GoodMeasure μ) {q : ℝ → E4 → ℝ}
    (hq : PolyDensity q) {ε : ℝ} (hε : 0 < ε) {w0 : ℝ} (hw0 : w0 ≤ 0) (x : E4)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {T : ℝ} (hT : 0 < T) (hφ0 : ∀ t, T ≤ t → φ t = 0)
    (hφ1 : ∀ t, T ≤ t → deriv φ t = 0) :
    ∫ t in Set.Ioi 0, heatEta (w0 + H03a_I μ q ε H03a_K t x) * -(deriv φ t)
      = ∫ t in Set.Ioi 0, φ t * (Real.smoothTransition (w0 + H03a_I μ q ε H03a_K t x)
          * (H03a_I μ q ε H03a_Ks t x + H03a_J μ q ε H03a_K t x)) := by
  set g : ℝ → ℝ := fun s => H03a_I μ q ε H03a_Ks s x + H03a_J μ q ε H03a_K s x with hg
  obtain ⟨hIs, hJs, _⟩ := H03a_time hμ hq hε hT.le x
  have hgi : IntervalIntegrable g volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact hIs.add hJs
  have hF : ∀ t ∈ Set.Icc 0 T, H03a_I μ q ε H03a_K t x = ∫ s in (0 : ℝ)..t, g s := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := H03a_time hμ hq hε ht.1 x
    rw [h3, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      ← integral_add h1 h2]
  set U : ℝ → ℝ := fun t => heatEta (w0 + ∫ s in (0 : ℝ)..t, g s) with hU
  have hUac : AbsolutelyContinuousOnInterval U 0 T := by
    have h1 := hgi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
    have h2 : LipschitzWith 1 (fun v => heatEta (w0 + v)) := by
      have := H03a_eta_lipschitz.comp (LipschitzWith.of_dist_le_mul (K := 1)
        (f := fun v : ℝ => w0 + v) fun a b => by rw [dist_add_left, NNReal.coe_one, one_mul])
      rwa [one_mul] at this
    exact h2.comp_absolutelyContinuousOnInterval h1
  have hφac : AbsolutelyContinuousOnInterval φ 0 T := hφ.contDiffOn.absolutelyContinuousOnInterval
  have h := hUac.integral_deriv_mul_eq_sub hφac
  have hUT : φ T = 0 := hφ0 T le_rfl
  have hU0 : U 0 = 0 := by
    simp only [hU, intervalIntegral.integral_same, add_zero]
    exact H03a_eta_zero hw0
  rw [hUT, hU0, mul_zero, zero_mul, sub_zero] at h
  have hderiv : ∀ᵐ s, s ∈ Set.uIoc 0 T → deriv U s * φ s + U s * deriv φ s
      = Real.smoothTransition (w0 + ∫ r in (0 : ℝ)..s, g r) * g s * φ s + U s * deriv φ s := by
    filter_upwards [hgi.ae_hasDerivAt_integral] with s hs hsm
    have h1 := hs (Set.uIoc_subset_uIcc hsm) 0 Set.left_mem_uIcc
    have h2 : HasDerivAt U (Real.smoothTransition (w0 + ∫ r in (0 : ℝ)..s, g r) * g s) s :=
      (H03a_eta_deriv _).comp s (h1.const_add w0)
    rw [h2.deriv]
  rw [intervalIntegral.integral_congr_ae hderiv] at h
  have hUc : ContinuousOn U (Set.uIcc 0 T) := hUac.continuousOn
  have hi2 : IntervalIntegrable (fun s => U s * deriv φ s) volume 0 T :=
    (hUc.mul (hφ.continuous_deriv le_rfl).continuousOn).intervalIntegrable
  have hi1 : IntervalIntegrable
      (fun s => Real.smoothTransition (w0 + ∫ r in (0 : ℝ)..s, g r) * g s * φ s) volume 0 T := by
    have hc : ContinuousOn (fun s => Real.smoothTransition (w0 + ∫ r in (0 : ℝ)..s, g r))
        (Set.uIcc 0 T) :=
      Real.smoothTransition.continuous.comp_continuousOn (continuousOn_const.add
        (intervalIntegral.continuousOn_primitive_interval' hgi Set.left_mem_uIcc))
    exact (hgi.continuousOn_mul hc).mul_continuousOn hφ.continuous.continuousOn
  rw [intervalIntegral.integral_add hi1 hi2] at h
  -- back to the half line
  have hcut : ∀ f : ℝ → ℝ, (∀ t, T < t → f t = 0) →
      ∫ t in Set.Ioi 0, f t = ∫ t in (0 : ℝ)..T, f t := by
    intro f hf
    rw [intervalIntegral.integral_of_le hT.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self fun t ht => hf t ?_
    exact not_le.1 fun hle => ht.2 ⟨ht.1, hle⟩
  rw [hcut _ fun t ht => by rw [hφ1 t ht.le, neg_zero, mul_zero],
    hcut _ fun t ht => by rw [hφ0 t ht.le, zero_mul]]
  have e1 : ∫ t in (0 : ℝ)..T, heatEta (w0 + H03a_I μ q ε H03a_K t x) * -(deriv φ t)
      = -∫ t in (0 : ℝ)..T, U t * deriv φ t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT.le] at ht
    simp only [hU, ← hF t ht, mul_neg]
  have e2 : ∫ t in (0 : ℝ)..T, φ t * (Real.smoothTransition (w0 + H03a_I μ q ε H03a_K t x)
        * (H03a_I μ q ε H03a_Ks t x + H03a_J μ q ε H03a_K t x))
      = ∫ t in (0 : ℝ)..T,
          Real.smoothTransition (w0 + ∫ r in (0 : ℝ)..t, g r) * g t * φ t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT.le] at ht
    rw [← hF t ht]
    simp only [hg]
    ring
  rw [e1, e2]
  linarith

/-- A measurable function bounded on a ball times a continuous function supported in it. -/
private lemma H03a_int_mul {f g : E4 → ℝ} (hf : Measurable f) (hg : Continuous g) {R M : ℝ}
    (hfM : ∀ x, ‖x‖ ≤ R → |f x| ≤ M) (hg0 : ∀ x, R < ‖x‖ → g x = 0) :
    Integrable (fun x => f x * g x) := by
  have hgi : Integrable g := by
    refine hg.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : E4) R) fun x hx => hg0 x ?_)
    simpa using hx
  refine Integrable.mono' (hgi.norm.const_mul M)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  by_cases hx : ‖x‖ ≤ R
  · exact mul_le_mul_of_nonneg_right (hfM x hx) (norm_nonneg _)
  · rw [hg0 x (not_le.1 hx), norm_zero, mul_zero, mul_zero]

/-- In space, at a fixed time. -/
private lemma H03a_space_parts {μ : Measure E4} (hμ : GoodMeasure μ) {q : ℝ → E4 → ℝ}
    (hq : PolyDensity q) {ε : ℝ} (hε : 0 < ε) (w0 : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {φ : E4 → ℝ} {φ1 φ2 : Fin 4 → E4 → ℝ} (hφc : Continuous φ) (hφ1c : ∀ i, Continuous (φ1 i))
    (hφ2c : ∀ i, Continuous (φ2 i)) (hφ0 : ∀ x, 0 ≤ φ x)
    (hd1 : ∀ i x, HasLineDerivAt ℝ φ (φ1 i x) x (H03a_e i))
    (hd2 : ∀ i x, HasLineDerivAt ℝ (φ1 i) (φ2 i x) x (H03a_e i))
    {R : ℝ} (hR : ∀ x, R < ‖x‖ → φ x = 0 ∧ (∀ i, φ1 i x = 0) ∧ ∀ i, φ2 i x = 0) :
    ∫ x, φ x * (Real.smoothTransition (w0 + H03a_I μ q ε H03a_K t x)
          * (8 * H03a_I μ q ε H03a_Ks t x))
      ≤ ∫ x, heatEta (w0 + H03a_I μ q ε H03a_K t x) * ∑ i, φ2 i x := by
  have := hμ.1
  set u : E4 → ℝ := fun x => w0 + H03a_I μ q ε H03a_K t x with hu
  have hmI : ∀ Φ : ℝ → E4 → ℝ, H03a_Ker Φ → Measurable (fun x => H03a_I μ q ε Φ t x) :=
    fun Φ hΦ => (H03a_I_measurable hq hΦ ε).comp (f := fun x : E4 => (t, x)) (by fun_prop)
  have hum : Measurable u := measurable_const.add (hmI _ H03a_ker_K)
  have hbI : ∀ Φ : ℝ → E4 → ℝ, H03a_Ker Φ →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E4, ‖x‖ ≤ R → |H03a_I μ q ε Φ t x| ≤ M := by
    intro Φ hΦ
    obtain ⟨M, hM, h⟩ := H03a_box_bound hμ hq hΦ hε ht R
    exact ⟨M, hM, fun x hx => (h t x ht le_rfl hx).1⟩
  obtain ⟨M0, hM0, h0⟩ := hbI _ H03a_ker_K
  have hub : ∀ x : E4, ‖x‖ ≤ R → |u x| ≤ |w0| + M0 := fun x hx =>
    (abs_add_le _ _).trans (add_le_add le_rfl (h0 x hx))
  set h : E4 → ℝ := fun x => heatEta (u x) with hh
  set h1 : Fin 4 → E4 → ℝ := fun i x =>
    Real.smoothTransition (u x) * H03a_I μ q ε (H03a_K1 i) t x with hh1
  set h2 : Fin 4 → E4 → ℝ := fun i x =>
    deriv Real.smoothTransition (u x) * H03a_I μ q ε (H03a_K1 i) t x
        * H03a_I μ q ε (H03a_K1 i) t x
      + Real.smoothTransition (u x) * H03a_I μ q ε (H03a_K2 i) t x with hh2
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hsd : Differentiable ℝ Real.smoothTransition := hsm.differentiable (by simp)
  have hsdc : Continuous (deriv Real.smoothTransition) := hsm.continuous_deriv (by simp)
  have hline_u : ∀ (i : Fin 4) (x : E4), HasDerivAt (fun τ : ℝ => u (x + τ • H03a_e i))
      (H03a_I μ q ε (H03a_K1 i) t x) 0 := fun i x =>
    (H03a_I_line hμ hq H03a_ker_K (H03a_ker_K1 i) hε i
      (fun s z τ => H03a_K_line i z τ) t x).const_add w0
  have hdh : ∀ i x, HasLineDerivAt ℝ h (h1 i x) x (H03a_e i) := by
    intro i x
    have h3 := H03a_eta_deriv (u (x + (0 : ℝ) • H03a_e i))
    have h4 := h3.comp (0 : ℝ) (hline_u i x)
    simp only [zero_smul, add_zero] at h4
    exact h4
  have hdh1 : ∀ i x, HasLineDerivAt ℝ (h1 i) (h2 i x) x (H03a_e i) := by
    intro i x
    have h3 := (hsd (u (x + (0 : ℝ) • H03a_e i))).hasDerivAt
    have h4 := h3.comp (0 : ℝ) (hline_u i x)
    have h5 := H03a_I_line hμ hq (H03a_ker_K1 i) (H03a_ker_K2 i) hε i
      (fun s z τ => H03a_K1_line i z τ) t x
    have h6 := h4.mul h5
    simp only [zero_smul, add_zero, Function.comp_apply] at h6
    exact h6
  have hhm : Measurable h := H03a_eta_continuous.measurable.comp hum
  have hsm' : Measurable (fun x => Real.smoothTransition (u x)) :=
    Real.smoothTransition.continuous.measurable.comp hum
  have hh1m : ∀ i, Measurable (h1 i) := fun i => hsm'.mul (hmI _ (H03a_ker_K1 i))
  have hh2m : ∀ i, Measurable (h2 i) := fun i =>
    (((hsdc.measurable.comp hum).mul (hmI _ (H03a_ker_K1 i))).mul (hmI _ (H03a_ker_K1 i))).add
      (hsm'.mul (hmI _ (H03a_ker_K2 i)))
  have hhb : ∀ x, ‖x‖ ≤ R → |h x| ≤ |w0| + M0 := fun x hx => (H03a_eta_abs _).trans (hub x hx)
  have hsb : ∀ v, |Real.smoothTransition v| ≤ 1 := fun v => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg v)]
    exact Real.smoothTransition.le_one v
  have hh1b : ∀ i, ∃ M, ∀ x, ‖x‖ ≤ R → |h1 i x| ≤ M := by
    intro i
    obtain ⟨M1, _, h3⟩ := hbI _ (H03a_ker_K1 i)
    refine ⟨1 * M1, fun x hx => ?_⟩
    simp only [hh1, abs_mul]
    exact mul_le_mul (hsb _) (h3 x hx) (abs_nonneg _) zero_le_one
  have hh2b : ∀ i, ∃ M, ∀ x, ‖x‖ ≤ R → |h2 i x| ≤ M := by
    intro i
    obtain ⟨M1, hM1, h3⟩ := hbI _ (H03a_ker_K1 i)
    obtain ⟨M2, _, h4⟩ := hbI _ (H03a_ker_K2 i)
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := -(|w0| + M0)) (b :=
        |w0| + M0)).exists_bound_of_continuousOn
      hsdc.continuousOn
    refine ⟨max D 0 * M1 * M1 + 1 * M2, fun x hx => ?_⟩
    have h5 : |deriv Real.smoothTransition (u x)| ≤ max D 0 := by
      have h6 := hD (u x) (abs_le.1 (hub x hx))
      rw [Real.norm_eq_abs] at h6
      exact h6.trans (le_max_left _ _)
    simp only [hh2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul h5 (h3 x hx) (abs_nonneg _) (le_max_right _ _)) (h3 x hx)
        (abs_nonneg _) (mul_nonneg (le_max_right _ _) hM1)
    · rw [abs_mul]
      exact mul_le_mul (hsb _) (h4 x hx) (abs_nonneg _) zero_le_one
  have hi_h2 : ∀ i, Integrable (fun x => h x * φ2 i x) := fun i =>
    H03a_int_mul hhm (hφ2c i) hhb fun x hx => (hR x hx).2.2 i
  have hi_2 : ∀ i, Integrable (fun x => h2 i x * φ x) := fun i => by
    obtain ⟨M, hM⟩ := hh2b i
    exact H03a_int_mul (hh2m i) hφc hM fun x hx => (hR x hx).1
  have hstep : ∀ i, ∫ x, h x * φ2 i x = ∫ x, h2 i x * φ x := by
    intro i
    obtain ⟨M1, hM1⟩ := hh1b i
    have hA : Integrable (fun x => h1 i x * φ1 i x) :=
      H03a_int_mul (hh1m i) (hφ1c i) hM1 fun x hx => (hR x hx).2.1 i
    have hB : Integrable (fun x => h x * φ1 i x) :=
      H03a_int_mul hhm (hφ1c i) hhb fun x hx => (hR x hx).2.1 i
    have hC : Integrable (fun x => h1 i x * φ x) :=
      H03a_int_mul (hh1m i) hφc hM1 fun x hx => (hR x hx).1
    have p1 : ∫ x, h x * φ2 i x = -∫ x, h1 i x * φ1 i x :=
      integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
        (f := h) (f' := h1 i) (g := φ1 i) (g' := φ2 i) (v := H03a_e i)
        (B := ContinuousLinearMap.mul ℝ ℝ) hA (hi_h2 i) hB
        (fun x _ => hdh i x) (fun x _ => hd2 i x)
    have p2 : ∫ x, h1 i x * φ1 i x = -∫ x, h2 i x * φ x :=
      integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
        (f := h1 i) (f' := h2 i) (g := φ) (g' := φ1 i) (v := H03a_e i)
        (B := ContinuousLinearMap.mul ℝ ℝ) (hi_2 i) hA hC
        (fun x _ => hdh1 i x) (fun x _ => hd1 i x)
    rw [p1, p2, neg_neg]
  have hlow : ∀ i, Integrable (fun x => φ x
      * (Real.smoothTransition (u x) * H03a_I μ q ε (H03a_K2 i) t x)) := fun i => by
    obtain ⟨M2, _, h4⟩ := hbI _ (H03a_ker_K2 i)
    have h5 : Integrable (fun x =>
        (Real.smoothTransition (u x) * H03a_I μ q ε (H03a_K2 i) t x) * φ x) := by
      refine H03a_int_mul (hsm'.mul (hmI _ (H03a_ker_K2 i))) hφc (M := 1 * M2) (R := R)
        (fun x hx => ?_) fun x hx => (hR x hx).1
      rw [abs_mul]
      exact mul_le_mul (hsb _) (h4 x hx) (abs_nonneg _) zero_le_one
    exact h5.congr (Eventually.of_forall fun x => mul_comm _ _)
  have hmono : ∀ i, ∫ x, φ x * (Real.smoothTransition (u x) * H03a_I μ q ε (H03a_K2 i) t x)
      ≤ ∫ x, h2 i x * φ x := by
    intro i
    refine integral_mono (hlow i) (hi_2 i) fun x => ?_
    have h3 : 0 ≤ deriv Real.smoothTransition (u x) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have h4 : 0 ≤ deriv Real.smoothTransition (u x) * H03a_I μ q ε (H03a_K1 i) t x
        * H03a_I μ q ε (H03a_K1 i) t x := by
      rw [mul_assoc]
      exact mul_nonneg h3 (mul_self_nonneg _)
    simp only [hh2]
    rw [mul_comm _ (φ x)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h4) (hφ0 x)
  -- the sum of the second derivatives of the kernel
  have hsum : ∀ x : E4, ‖x‖ ≤ R → ∑ i, H03a_I μ q ε (H03a_K2 i) t x
      = 8 * H03a_I μ q ε H03a_Ks t x := by
    intro x hx
    have hint : ∀ i : Fin 4, Integrable
        (fun a : ℝ × E4 => H03a_K2 i (t - a.1 + ε) (x - a.2) * q a.1 a.2)
        ((volume.restrict (Set.Ioo 0 t)).prod μ) := fun i => by
      obtain ⟨G, hG, _, hb⟩ := H03a_dom hμ hq (H03a_ker_K2 i) hε (t + ε) ‖x‖
      exact H03a_integrable hq (H03a_ker_K2 i) hG fun s hs r y => hb s hs x le_rfl r y
    unfold H03a_I
    rw [← integral_finsetSum _ fun i _ => hint i, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [← Finset.sum_mul, H03a_K2_sum, mul_assoc]
  have hL : ∫ x, φ x * (Real.smoothTransition (u x) * (8 * H03a_I μ q ε H03a_Ks t x))
      = ∑ i, ∫ x, φ x * (Real.smoothTransition (u x) * H03a_I μ q ε (H03a_K2 i) t x) := by
    rw [← integral_finsetSum _ fun i _ => hlow i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : ‖x‖ ≤ R
    · simp only [← hsum x hx, Finset.mul_sum]
    · simp only [(hR x (not_le.1 hx)).1, zero_mul, Finset.sum_const_zero]
  have hRr : ∫ x, h x * ∑ i, φ2 i x = ∑ i, ∫ x, h x * φ2 i x := by
    rw [← integral_finsetSum _ fun i _ => hi_h2 i]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Finset.mul_sum])
  rw [hL, hRr]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hstep i]
  exact hmono i

/-! ### The test function -/

private lemma H03a_deriv_time {ψ : ℝ × E4 → ℝ} (hψ : Differentiable ℝ ψ) (t : ℝ) (x : E4) :
    HasDerivAt (fun s => ψ (s, x)) (fderiv ℝ ψ (t, x) (1, 0)) t :=
  (hψ (t, x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private lemma H03a_deriv_space {ψ : ℝ × E4 → ℝ} (hψ : Differentiable ℝ ψ) (t : ℝ) (x v : E4) :
    HasLineDerivAt ℝ (fun y => ψ (t, y)) (fderiv ℝ ψ (t, x) (0, v)) x v := by
  have h1 : HasDerivAt (fun τ : ℝ => (t, x + τ • v)) ((0 : ℝ), v) 0 := by
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    rw [one_smul] at h2
    exact (hasDerivAt_const (0 : ℝ) t).prodMk h2
  have h3 : HasFDerivAt ψ (fderiv ℝ ψ (t, x)) (t, x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (hψ (t, x)).hasFDerivAt
  exact h3.comp_hasDerivAt (0 : ℝ) h1

private lemma H03a_laplacian {φ : E4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : E4) :
    Laplacian.laplacian φ x
      = ∑ i, fderiv ℝ (fun y => fderiv ℝ φ y (H03a_e i)) x (H03a_e i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 4) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiable
      (by simp)) x
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp [H03a_e, EuclideanSpace.basisFun_apply]

/-! ### The step -/

theorem H03a_proof : H03a_mollified := by
  intro μ hμ q hq ε hε w0 hw0
  have := hμ.1
  have hmoll : ∀ (t : ℝ) (x : E4), potMoll μ q ε t x = H03a_I μ q ε H03a_K t x := by
    intro t x
    obtain ⟨G, hG, _, hb⟩ := H03a_dom hμ hq H03a_ker_K hε (t + ε) ‖x‖
    have hi := H03a_integrable (μ := μ) (t := t) (x := x) hq H03a_ker_K hG
      fun s hs r y => hb s hs x le_rfl r y
    unfold potMoll H03a_I
    rw [integral_prod _ hi]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [H03a_K_eq (show 0 < t - r + ε by linarith [hr.2])]
  constructor
  · -- the mollification of `w`
    intro t ht x
    set ν := (volume.restrict (Set.Ioo 0 t)).prod μ with hν
    set F : E4 → ℝ × E4 → ℝ := fun z a =>
      H03a_K ε (x - z) * (H03a_K (t - a.1) (z - a.2) * q a.1 a.2) with hF
    have hKm : Measurable (Function.uncurry H03a_K) := H03a_ker_K.meas
    have hFm : Measurable (Function.uncurry F) := by
      have h1 : Measurable (fun w : E4 × (ℝ × E4) => H03a_K ε (x - w.1)) :=
        hKm.comp (f := fun w : E4 × (ℝ × E4) => (ε, x - w.1)) (by fun_prop)
      have h2 : Measurable (fun w : E4 × (ℝ × E4) => H03a_K (t - w.2.1) (w.1 - w.2.2)) :=
        hKm.comp (f := fun w : E4 × (ℝ × E4) => (t - w.2.1, w.1 - w.2.2)) (by fun_prop)
      exact h1.mul (h2.mul (hq.measurable.comp measurable_snd))
    have hsemi : ∀ a : ℝ × E4, a.1 ∈ Set.Ioo 0 t →
        ∫ z, H03a_K ε (x - z) * H03a_K (t - a.1) (z - a.2)
          = H03a_K (t - a.1 + ε) (x - a.2) := by
      intro a ha
      rw [H03a_K_semigroup hε (sub_pos.2 ha.2), add_comm]
    have hzint : ∀ a : ℝ × E4, a.1 ∈ Set.Ioo 0 t →
        Integrable (fun z => H03a_K ε (x - z) * H03a_K (t - a.1) (z - a.2)) := by
      intro a ha
      refine Integrable.of_integral_ne_zero ?_
      rw [hsemi a ha]
      exact (H03a_K_pos (by linarith [ha.2]) _).ne'
    have hinner : ∀ a : ℝ × E4, a.1 ∈ Set.Ioo 0 t →
        ∫ z, F z a = H03a_K (t - a.1 + ε) (x - a.2) * q a.1 a.2 := by
      intro a ha
      simp only [hF, ← mul_assoc]
      rw [integral_mul_const, hsemi a ha]
    have hFi : Integrable (Function.uncurry F) (volume.prod ν) := by
      rw [integrable_prod_iff' hFm.aestronglyMeasurable]
      constructor
      · filter_upwards [H03a_ae_time (μ := μ) t] with a ha
        refine ((hzint a ha).mul_const (q a.1 a.2)).congr (Eventually.of_forall fun z => ?_)
        simp only [Function.uncurry, hF, mul_assoc]
      · obtain ⟨G, hG, _, hb⟩ := H03a_dom hμ hq H03a_ker_K hε (t + ε) ‖x‖
        have hi := H03a_integrable (μ := μ) (t := t) (x := x) hq H03a_ker_K hG
          fun s hs r y => hb s hs x le_rfl r y
        refine hi.norm.congr ?_
        filter_upwards [H03a_ae_time (μ := μ) t] with a ha
        have e : (fun z => ‖Function.uncurry F (z, a)‖)
            = fun z => H03a_K ε (x - z) * H03a_K (t - a.1) (z - a.2) * |q a.1 a.2| := by
          funext z
          simp only [Function.uncurry, hF, norm_mul, Real.norm_eq_abs,
            abs_of_pos (H03a_K_pos hε _), abs_of_pos (H03a_K_pos (sub_pos.2 ha.2) _), mul_assoc]
        rw [e, integral_mul_const, hsemi a ha, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (H03a_K_pos (by linarith [ha.2]) _)]
    have hswap : ∫ z, (∫ a, F z a ∂ν) = H03a_I μ q ε H03a_K t x := by
      rw [integral_integral_swap hFi]
      refine integral_congr_ae ?_
      filter_upwards [H03a_ae_time (μ := μ) t] with a ha
      exact hinner a ha
    have hae : ∀ᵐ z : E4, H03a_K ε (x - z) * potQ μ q t z = ∫ a, F z a ∂ν := by
      filter_upwards [hFi.prod_right_ae] with z hz
      have h1 : Integrable (fun a : ℝ × E4 => H03a_K (t - a.1) (z - a.2) * q a.1 a.2) ν := by
        have h2 := hz.const_mul (H03a_K ε (x - z))⁻¹
        refine h2.congr (Eventually.of_forall fun a => ?_)
        simp only [Function.uncurry, hF, ← mul_assoc]
        rw [inv_mul_cancel₀ (H03a_K_pos hε _).ne', one_mul]
      have h3 : potQ μ q t z = ∫ a, H03a_K (t - a.1) (z - a.2) * q a.1 a.2 ∂ν := by
        unfold potQ
        rw [integral_prod _ h1]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [H03a_K_eq (sub_pos.2 hr.2)]
      rw [h3, ← integral_const_mul]
    have hK1 : Integrable (fun z : E4 => H03a_K ε (x - z)) :=
      Integrable.of_integral_ne_zero (by rw [H03a_K_total hε]; exact one_ne_zero)
    have e : ∫ z : E4, heatKernelBM 4 ε x z * (w0 + potQ μ q t z)
        = ∫ z : E4, (H03a_K ε (x - z) * w0 + ∫ a, F z a ∂ν) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with z hz
      rw [H03a_K_eq hε, mul_add, hz]
    have hFl : Integrable (fun z => ∫ a, F z a ∂ν) := hFi.integral_prod_left
    rw [e, integral_add (hK1.mul_const w0) hFl, integral_mul_const, H03a_K_total hε, one_mul,
      hswap, hmoll]
  · -- the differential inequality
    intro ψ hψ
    have hψd : Differentiable ℝ ψ := hψ.smooth.differentiable (by simp)
    set D0 : ℝ × E4 → ℝ := fun p => fderiv ℝ ψ p (1, 0) with hD0
    set D1 : Fin 4 → ℝ × E4 → ℝ := fun i p => fderiv ℝ ψ p (0, H03a_e i) with hD1
    set D2 : Fin 4 → ℝ × E4 → ℝ := fun i p => fderiv ℝ (D1 i) p (0, H03a_e i) with hD2
    have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq rfl
    have hD1s : ∀ i, ContDiff ℝ ∞ (D1 i) := fun i =>
      (hψ.smooth.fderiv_right hle).clm_apply contDiff_const
    have hD0c : Continuous D0 := ((hψ.smooth.fderiv_right hle).clm_apply contDiff_const).continuous
    have hD1c : ∀ i, Continuous (D1 i) := fun i => (hD1s i).continuous
    have hD2c : ∀ i, Continuous (D2 i) := fun i =>
      (((hD1s i).fderiv_right hle).clm_apply contDiff_const).continuous
    -- the support
    obtain ⟨R0, hR0⟩ := hψ.compact.isCompact.isBounded.exists_norm_le
    set R := max R0 0 + 1 with hR
    have hR1 : 0 < R := by positivity
    have hout : ∀ p : ℝ × E4, R ≤ |p.1| ∨ R ≤ ‖p.2‖ → p ∉ tsupport ψ := by
      intro p hp hmem
      have h1 := hR0 p hmem
      have h2 : |p.1| ≤ ‖p‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_fst_le p
      have h3 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
      have h4 : R0 < R := by
        rw [hR]
        linarith [le_max_left R0 0]
      rcases hp with hp | hp <;> linarith
    have hzero : ∀ p, p ∉ tsupport ψ → ψ p = 0 ∧ D0 p = 0 ∧ (∀ i, D1 i p = 0) ∧
        ∀ i, D2 i p = 0 := by
      intro p hp
      have h1 : ψ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.1 hp
      have h2 : ∀ᶠ p' in 𝓝 p, fderiv ℝ ψ p' = 0 := by
        filter_upwards [h1.eventuallyEq_nhds] with p' hp'
        rw [hp'.fderiv_eq]
        simp
      refine ⟨h1.self_of_nhds, ?_, fun i => ?_, fun i => ?_⟩
      · simp only [hD0, h2.self_of_nhds, zero_apply]
      · simp only [hD1, h2.self_of_nhds, zero_apply]
      · have h3 : D1 i =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
          filter_upwards [h2] with p' hp'
          simp only [hD1, hp', zero_apply]
        simp only [hD2]
        rw [h3.fderiv_eq]
        simp
    have hback : ∀ p : ℝ × E4, backOp ψ p = -(D0 p) - (∑ i, D2 i p) / 8 := by
      intro p
      unfold backOp
      have h1 : deriv (fun s => ψ (s, p.2)) p.1 = D0 p := (H03a_deriv_time hψd p.1 p.2).deriv
      have hφs : ContDiff ℝ ∞ (fun z : E4 => ψ (p.1, z)) :=
        hψ.smooth.comp (contDiff_prodMk_right p.1)
      have h2 : Laplacian.laplacian (fun z => ψ (p.1, z)) p.2 = ∑ i, D2 i p := by
        rw [H03a_laplacian hφs]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h3 : (fun y : E4 => fderiv ℝ (fun z => ψ (p.1, z)) y (H03a_e i))
            = fun y => D1 i (p.1, y) := by
          funext y
          have h4 : DifferentiableAt ℝ (fun z => ψ (p.1, z)) y :=
            (hφs.differentiable (by simp)) y
          rw [← h4.lineDeriv_eq_fderiv]
          exact (H03a_deriv_space hψd p.1 y (H03a_e i)).lineDeriv
        rw [h3]
        have h5 : DifferentiableAt ℝ (fun y => D1 i (p.1, y)) p.2 :=
          (((hD1s i).comp (contDiff_prodMk_right p.1)).differentiable (by simp)) p.2
        rw [← h5.lineDeriv_eq_fderiv]
        exact (H03a_deriv_space ((hD1s i).differentiable (by simp)) p.1 p.2 (H03a_e i)).lineDeriv
      rw [h1, h2]
    -- the functions on time and space
    set u : ℝ × E4 → ℝ := fun p => w0 + H03a_I μ q ε H03a_K p.1 p.2 with hu
    set IKs : ℝ × E4 → ℝ := fun p => H03a_I μ q ε H03a_Ks p.1 p.2 with hIKs
    set JK : ℝ × E4 → ℝ := fun p => H03a_J μ q ε H03a_K p.1 p.2 with hJK
    have hum : Measurable u := measurable_const.add (H03a_I_measurable hq H03a_ker_K ε)
    have hIm : Measurable IKs := H03a_I_measurable hq H03a_ker_Ks ε
    have hJm : Measurable JK := H03a_J_measurable hq H03a_ker_K ε
    obtain ⟨M0, hM0, hb0⟩ := H03a_box_bound hμ hq H03a_ker_K hε hR1.le R
    obtain ⟨Ms, hMs, hbs⟩ := H03a_box_bound hμ hq H03a_ker_Ks hε hR1.le R
    set m : Measure (ℝ × E4) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume with hm
    have hmeq : volume.restrict (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4)) = m := by
      rw [hm, restrict_Ioi_eq_restrict_Ici, Measure.volume_eq_prod,
        ← Measure.prod_restrict, Measure.restrict_univ]
    have hbox : ∀ f : ℝ × E4 → ℝ, Measurable f → ∀ M : ℝ,
        (∀ p : ℝ × E4, 0 ≤ p.1 → p.1 ≤ R → ‖p.2‖ ≤ R → |f p| ≤ M) →
        (∀ p : ℝ × E4, R < p.1 ∨ R < ‖p.2‖ → f p = 0) → Integrable f m := by
      intro f hf M hM h0
      set B : Set (ℝ × E4) := Set.Icc 0 R ×ˢ Metric.closedBall 0 R with hB
      have hBm : MeasurableSet B :=
        measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
      have hBf : m B ≠ ⊤ := by
        rw [← hmeq]
        refine ne_top_of_le_ne_top ?_ (Measure.restrict_apply_le _ _)
        exact (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top.ne
      have hi : Integrable (B.indicator fun _ => M) m :=
        (integrable_indicator_iff hBm).2 (integrableOn_const hBf)
      refine Integrable.mono' hi hf.aestronglyMeasurable ?_
      have hpos : ∀ᵐ p ∂m, p.1 ∈ Set.Ioi (0 : ℝ) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hpos] with p hp
      rw [Real.norm_eq_abs]
      by_cases hpB : p ∈ B
      · rw [Set.indicator_of_mem hpB]
        exact hM p hpB.1.1 hpB.1.2 (by simpa using hpB.2)
      · rw [Set.indicator_of_notMem hpB, h0 p, abs_zero]
        by_contra hc
        rw [not_or, not_lt, not_lt] at hc
        exact hpB ⟨⟨(Set.mem_Ioi.1 hp).le, hc.1⟩, by simpa using hc.2⟩
    have hfar : ∀ p : ℝ × E4, R < p.1 ∨ R < ‖p.2‖ → p ∉ tsupport ψ := by
      intro p hp
      refine hout p (hp.imp (fun h => ?_) fun h => h.le)
      exact h.le.trans (le_abs_self _)
    have hub : ∀ p : ℝ × E4, 0 ≤ p.1 → p.1 ≤ R → ‖p.2‖ ≤ R → |u p| ≤ |w0| + M0 :=
      fun p h1 h2 h3 => (abs_add_le _ _).trans (add_le_add le_rfl (hb0 _ _ h1 h2 h3).1)
    have hηb : ∀ p : ℝ × E4, 0 ≤ p.1 → p.1 ≤ R → ‖p.2‖ ≤ R → |heatEta (u p)| ≤ |w0| + M0 :=
      fun p h1 h2 h3 => (H03a_eta_abs _).trans (hub p h1 h2 h3)
    have hsb : ∀ v, |Real.smoothTransition v| ≤ 1 := fun v => by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg v)]
      exact Real.smoothTransition.le_one v
    have hηm : Measurable fun p => heatEta (u p) := H03a_eta_continuous.measurable.comp hum
    have hsm : Measurable fun p => Real.smoothTransition (u p) :=
      Real.smoothTransition.continuous.measurable.comp hum
    have hbounded : ∀ g : ℝ × E4 → ℝ, Continuous g → (∀ p, p ∉ tsupport ψ → g p = 0) →
        ∃ N : ℝ, 0 ≤ N ∧ ∀ p, |g p| ≤ N := by
      intro g hg hg0
      have hc : HasCompactSupport g := HasCompactSupport.intro hψ.compact.isCompact hg0
      obtain ⟨N, hN⟩ := hc.exists_bound_of_continuous hg
      exact ⟨max N 0, le_max_right _ _, fun p => by
        rw [← Real.norm_eq_abs]; exact (hN p).trans (le_max_left _ _)⟩
    obtain ⟨N0, hN0, hN0b⟩ := hbounded D0 hD0c fun p hp => (hzero p hp).2.1
    obtain ⟨N, hN, hNb⟩ := hbounded ψ hψ.smooth.continuous fun p hp => (hzero p hp).1
    obtain ⟨N2, hN2, hN2b⟩ := hbounded (fun p => ∑ i, D2 i p)
      (continuous_finsetSum _ fun i _ => hD2c i)
      fun p hp => Finset.sum_eq_zero fun i _ => (hzero p hp).2.2.2 i
    set F1 : ℝ × E4 → ℝ := fun p => heatEta (u p) * -(D0 p) with hF1
    set F2 : ℝ × E4 → ℝ := fun p => heatEta (u p) * -((∑ i, D2 i p) / 8) with hF2
    set F4 : ℝ × E4 → ℝ := fun p => ψ p * (Real.smoothTransition (u p) * IKs p) with hF4
    set F5 : ℝ × E4 → ℝ := fun p => ψ p * (Real.smoothTransition (u p) * JK p) with hF5
    have hi1 : Integrable F1 m := by
      refine hbox F1 (hηm.mul hD0c.measurable.neg) ((|w0| + M0) * N0) (fun p h1 h2 h3 => ?_)
        fun p hp => ?_
      · simp only [hF1, abs_mul, abs_neg]
        exact mul_le_mul (hηb p h1 h2 h3) (hN0b p) (abs_nonneg _) (by positivity)
      · simp only [hF1, (hzero p (hfar p hp)).2.1, neg_zero, mul_zero]
    have hi2 : Integrable F2 m := by
      refine hbox F2 (hηm.mul ((continuous_finsetSum _ fun i _ =>
          hD2c i).measurable.div_const 8).neg)
        ((|w0| + M0) * (N2 / 8)) (fun p h1 h2 h3 => ?_) fun p hp => ?_
      · simp only [hF2, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        exact mul_le_mul (hηb p h1 h2 h3) (div_le_div_of_nonneg_right (hN2b p) (by norm_num))
          (by positivity) (by positivity)
      · have h4 : ∑ i, D2 i p = 0 :=
          Finset.sum_eq_zero fun i _ => (hzero p (hfar p hp)).2.2.2 i
        simp only [hF2, h4, zero_div, neg_zero, mul_zero]
    have hψK : ∀ g : ℝ × E4 → ℝ, Measurable g → ∀ Mg : ℝ, 0 ≤ Mg →
        (∀ p : ℝ × E4, 0 ≤ p.1 → p.1 ≤ R → ‖p.2‖ ≤ R → |g p| ≤ Mg) →
        Integrable (fun p => ψ p * (Real.smoothTransition (u p) * g p)) m := by
      intro g hg Mg hMg hgb
      refine hbox _ (hψ.smooth.continuous.measurable.mul (hsm.mul hg)) (N * (1 * Mg))
        (fun p h1 h2 h3 => ?_) fun p hp => ?_
      · rw [abs_mul, abs_mul]
        exact mul_le_mul (hNb p) (mul_le_mul (hsb _) (hgb p h1 h2 h3) (abs_nonneg _) zero_le_one)
          (by positivity) hN
      · rw [(hzero p (hfar p hp)).1, zero_mul]
    have hi4 : Integrable F4 m := hψK IKs hIm Ms hMs fun p h1 h2 h3 => (hbs _ _ h1 h2 h3).1
    have hi5 : Integrable F5 m := hψK JK hJm M0 hM0 fun p h1 h2 h3 => (hb0 _ _ h1 h2 h3).2
    -- the time derivative
    have h1 : ∫ p, F1 p ∂m = (∫ p, F4 p ∂m) + ∫ p, F5 p ∂m := by
      rw [← integral_add hi4 hi5, integral_prod_symm _ hi1,
          integral_prod_symm (fun p => F4 p + F5 p) (hi4.add hi5)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hφ : ContDiff ℝ 1 (fun t => ψ (t, x)) :=
        (hψ.smooth.comp (contDiff_prodMk_left x)).of_le (by exact WithTop.coe_le_coe.2 le_top)
      have hdv : ∀ t, deriv (fun s => ψ (s, x)) t = D0 (t, x) := fun t =>
        (H03a_deriv_time hψd t x).deriv
      have hfar' : ∀ t : ℝ, R ≤ t → (t, x) ∉ tsupport ψ := fun t ht =>
        hout (t, x) (Or.inl (ht.trans (le_abs_self _)))
      have h := H03a_time_parts hμ hq hε hw0 x hφ hR1
        (fun t ht => (hzero _ (hfar' t ht)).1)
        (fun t ht => by rw [hdv]; exact (hzero _ (hfar' t ht)).2.1)
      simp only [hdv] at h
      simp only [hF1, hF4, hF5, hu, hIKs, hJK]
      rw [h]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      ring
    -- the space derivative
    have h2 : ∫ p, F2 p ∂m ≤ -∫ p, F4 p ∂m := by
      rw [← integral_neg, integral_prod _ hi2, integral_prod (fun p => -F4 p) hi4.neg]
      refine integral_mono_ae hi2.integral_prod_left hi4.neg.integral_prod_left ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := (Set.mem_Ioi.1 ht).le
      have hfar' : ∀ x : E4, R < ‖x‖ → (t, x) ∉ tsupport ψ := fun x hx =>
        hout (t, x) (Or.inr hx.le)
      have h := H03a_space_parts hμ hq hε w0 ht0 (φ := fun x => ψ (t, x))
        (φ1 := fun i x => D1 i (t, x)) (φ2 := fun i x => D2 i (t, x))
        (hψ.smooth.continuous.comp (by fun_prop)) (fun i => (hD1c i).comp (by fun_prop))
        (fun i => (hD2c i).comp (by fun_prop)) (fun x => hψ.nonneg _)
        (fun i x => H03a_deriv_space hψd t x (H03a_e i))
        (fun i x => H03a_deriv_space ((hD1s i).differentiable (by simp)) t x (H03a_e i))
        (R := R) (fun x hx => ⟨(hzero _ (hfar' x hx)).1, (hzero _ (hfar' x hx)).2.2.1,
          (hzero _ (hfar' x hx)).2.2.2⟩)
      have e1 : ∫ x, F2 (t, x)
          = -(1 / 8) * ∫ x, heatEta (w0 + H03a_I μ q ε H03a_K t x) * ∑ i, D2 i (t, x) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hF2, hu]
        ring
      have e2 : ∫ x, -F4 (t, x)
          = -(1 / 8) * ∫ x, ψ (t, x) * (Real.smoothTransition (w0 + H03a_I μ q ε H03a_K t x)
              * (8 * H03a_I μ q ε H03a_Ks t x)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hF4, hu, hIKs]
        ring
      rw [e1, e2]
      exact mul_le_mul_of_nonpos_left h (by norm_num)
    have hL : ∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4),
          heatEta (w0 + potMoll μ q ε p.1 p.2) * backOp ψ p
        = (∫ p, F1 p ∂m) + ∫ p, F2 p ∂m := by
      rw [hmeq, ← integral_add hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [hF1, hF2, hu, hmoll, hback]
      ring
    have hRr : ∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4),
          ψ p * (Real.smoothTransition (w0 + potMoll μ q ε p.1 p.2) * fluxMoll μ q ε p.1 p.2)
        = ∫ p, F5 p ∂m := by
      rw [hmeq]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have hf : fluxMoll μ q ε p.1 p.2 = JK p := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [H03a_K_eq hε]
      simp only [hF5, hu, hmoll, hf]
    rw [hL, hRr, h1]
    linarith

end D4
