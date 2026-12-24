-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
R06: removal of the barrier (l.1412-1436).
-/
import D4.Pieces.Removal
import D4.Pieces.Walk
import D4.Pieces.Scales
import D4.Pieces.Heat
import D4.Proofs.Shared.HeatSemigroup
import Sandpile.External.MaxDisplacementProved
import LatticeProb.Graph.WalkAverage
import D4.Proofs.Shared.MaxMoment

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Two facts on the heat kernel and a measure of polynomial growth -/

/-- A Gaussian weight with any polynomial is integrable for a measure of polynomial growth. -/
private lemma R06_removeBarrier_h01_gauss {μ : Measure E4} {C : ℝ} {k : ℕ}
    (hμ : ∀ R : ℝ, 1 ≤ R → μ (Metric.closedBall 0 R) ≤ ENNReal.ofReal (C * R ^ k))
    (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-(a * ‖y‖ ^ 2))) ∂μ < ∞ := by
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
    _ < ∞ := ENNReal.ofReal_lt_top

/-- The kernel far from the origin (Gaussian tail). -/
private lemma R06_removeBarrier_h01_far {T r : ℝ} (hr : 0 < r) (hrT : r ≤ T) {x y : E4}
    (hy : 2 ≤ ‖y‖)
    (hxy : 2 * ‖x‖ ≤ ‖y‖) :
    heatKernelBM 4 r x y ≤ 4 * Real.exp (-((4 * T)⁻¹ * ‖y‖ ^ 2)) := by
  have hT : 0 < T := hr.trans_le hrT
  have hπ : 4 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hdist : ‖y‖ / 2 ≤ ‖x - y‖ := by
    have h1 := norm_sub_norm_le y x
    rw [norm_sub_rev] at h1
    linarith
  have h2 : ‖y‖ ^ 2 / 4 ≤ ‖x - y‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hdist 2
    nlinarith
  have h4 : 4 ≤ ‖y‖ ^ 2 := by nlinarith
  have hexp : Real.exp (-(2 * ‖x - y‖ ^ 2 / r)) ≤
      Real.exp (-r⁻¹) * Real.exp (-((4 * T)⁻¹ * ‖y‖ ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 : r⁻¹ + (4 * T)⁻¹ * ‖y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 / r := by
      have h6 : (4 * T)⁻¹ * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 / 4 / r := by
        have e : (4 * T)⁻¹ * ‖y‖ ^ 2 = ‖y‖ ^ 2 / 4 / T := by
          field_simp
        rw [e]
        exact div_le_div_of_nonneg_left (by positivity) hr hrT
      have h7 : r⁻¹ ≤ ‖y‖ ^ 2 / 4 / r := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith) hr.le
      have h8 : ‖y‖ ^ 2 / 4 / r + ‖y‖ ^ 2 / 4 / r ≤ 2 * ‖x - y‖ ^ 2 / r := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hr.le
      linarith
    linarith
  have hpoly : (r ^ 2)⁻¹ * Real.exp (-r⁻¹) ≤ 4 := by
    have h1 : r⁻¹ / 2 ≤ Real.exp (r⁻¹ / 2) := by
      have := Real.add_one_le_exp (r⁻¹ / 2)
      linarith
    have h3 : (r⁻¹ / 2) ^ 2 ≤ Real.exp r⁻¹ := by
      have e : Real.exp r⁻¹ = Real.exp (r⁻¹ / 2) ^ 2 := by
        rw [sq, ← Real.exp_add, add_halves]
      rw [e]
      exact pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← inv_pow]
    nlinarith
  rw [HeatPot_kernel_eq hr, mul_assoc]
  refine (mul_le_of_le_one_left (by positivity) hπ).trans ?_
  refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)

/-! ### The walk up to a finite time -/

private lemma R06_removeBarrier_stop_int (x : Z4) (j : ℕ) (H : Z4 → ℝ) (τ : (ℕ → Z4) → ℕ)
    (hτ : Sandpile.IsWalkStopping τ) (hle : ∀ X, τ X ≤ j) :
    Integrable (fun X => H (X (τ X))) (Sandpile.walkLaw 4 x) := by
  have := MaxMoment_walkProb x
  set r : (ℕ → Z4) → (Fin (j + 1) → Z4) := fun X i => X i with hr
  set e : (Fin (j + 1) → Z4) → (ℕ → Z4) :=
    fun p k => p ⟨min k j, Nat.lt_succ_of_le (min_le_right _ _)⟩ with he
  have hfac : (fun X : ℕ → Z4 => H (X (τ X))) = (fun p => H (e p (τ (e p)))) ∘ r := by
    funext X
    have hag : ∀ k ≤ j, X k = e (r X) k := fun k hk => by
      simp [he, hr, min_eq_left hk]
    have ht : τ (e (r X)) = τ X :=
      hτ (τ X) X (e (r X)) (fun k hk => hag k (hk.trans (hle X))) rfl
    simp only [Function.comp_apply, ht, ← hag (τ X) (hle X)]
  have hm : Measurable fun X : ℕ → Z4 => H (X (τ X)) := by
    rw [hfac]
    exact (measurable_of_countable _).comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  refine Integrable.mono' (integrable_const (∑ z ∈ MaxMoment_box x j, |H z|))
    hm.aestronglyMeasurable ?_
  filter_upwards [MaxMoment_walk_box x j] with X hX
  rw [Real.norm_eq_abs]
  exact MaxMoment_abs_le (hX _ (hle X)) H

attribute [local irreducible] MaxMoment_mx

/-! ### The stopping value -/

private def R06_removeBarrier_set (H : Z4 → ℝ) (j : ℕ) (x : Z4) : Set ℝ :=
  {a | ∃ τ : (ℕ → Z4) → ℕ, Sandpile.IsWalkStopping τ ∧ (∀ X, τ X ≤ j) ∧
    a = ∫ X, H (X (τ X)) ∂(Sandpile.walkLaw 4 x)}

private lemma R06_removeBarrier_sval_eq (H : Z4 → ℝ) (j : ℕ) (x : Z4) :
    Sval H j x = sSup (R06_removeBarrier_set H j x) := rfl

private lemma R06_removeBarrier_set_ne (H : Z4 → ℝ) (j : ℕ) (x : Z4) :
    (R06_removeBarrier_set H j x).Nonempty :=
  ⟨_, fun _ => 0, fun _ _ _ _ h => h, fun _ => Nat.zero_le _, rfl⟩

private lemma R06_removeBarrier_set_le (H : Z4 → ℝ) (j : ℕ) (x : Z4) :
    ∀ a ∈ R06_removeBarrier_set H j x,
      a ≤ ∫ X, MaxMoment_mx j H X ∂(Sandpile.walkLaw 4 x) := by
  rintro a ⟨τ, hτ, hle, rfl⟩
  exact integral_mono (R06_removeBarrier_stop_int x j H τ hτ hle)
    (MaxMoment_mx_int x j H) fun X => MaxMoment_le_mx (hle X) H X

private lemma R06_removeBarrier_set_bdd (H : Z4 → ℝ) (j : ℕ) (x : Z4) :
    BddAbove (R06_removeBarrier_set H j x) :=
  ⟨_, R06_removeBarrier_set_le H j x⟩

private lemma R06_removeBarrier_sval_le_mx (H : Z4 → ℝ) (j : ℕ) (x : Z4) :
    Sval H j x ≤ ∫ X, MaxMoment_mx j H X ∂(Sandpile.walkLaw 4 x) :=
  csSup_le (R06_removeBarrier_set_ne H j x) (R06_removeBarrier_set_le H j x)

private lemma R06_removeBarrier_sval_nonneg {H : Z4 → ℝ} (h : ∀ y, 0 ≤ H y) (j : ℕ)
    (x : Z4) : 0 ≤ Sval H j x :=
  le_csSup_of_le (R06_removeBarrier_set_bdd H j x)
    ⟨fun _ => 0, fun _ _ _ _ h => h, fun _ => Nat.zero_le _, rfl⟩
    (integral_nonneg fun _ => h _)

private lemma R06_removeBarrier_sval_mono {H1 H2 : Z4 → ℝ} (h : ∀ y, H1 y ≤ H2 y) (j : ℕ)
    (x : Z4) : Sval H1 j x ≤ Sval H2 j x := by
  refine csSup_le (R06_removeBarrier_set_ne H1 j x) ?_
  rintro a ⟨τ, hτ, hle, rfl⟩
  exact le_csSup_of_le (R06_removeBarrier_set_bdd H2 j x) ⟨τ, hτ, hle, rfl⟩
    (integral_mono (R06_removeBarrier_stop_int x j H1 τ hτ hle)
      (R06_removeBarrier_stop_int x j H2 τ hτ hle) fun X => h _)

private lemma R06_removeBarrier_sval_diff (H1 H2 : Z4 → ℝ) (j : ℕ) (x : Z4) :
    Sval H1 j x ≤ Sval H2 j x + ∫ X,
      MaxMoment_mx j (fun y => max (H1 y - H2 y) 0) X ∂(Sandpile.walkLaw 4 x) := by
  refine csSup_le (R06_removeBarrier_set_ne H1 j x) ?_
  rintro a ⟨τ, hτ, hle, rfl⟩
  have i1 := R06_removeBarrier_stop_int x j H1 τ hτ hle
  have i2 := R06_removeBarrier_stop_int x j H2 τ hτ hle
  have i3 := MaxMoment_mx_int x j fun y => max (H1 y - H2 y) 0
  have h2 : ∫ X, H2 (X (τ X)) ∂(Sandpile.walkLaw 4 x) ≤ Sval H2 j x :=
    le_csSup (R06_removeBarrier_set_bdd H2 j x) ⟨τ, hτ, hle, rfl⟩
  have h1 : ∫ X, H1 (X (τ X)) ∂(Sandpile.walkLaw 4 x) ≤ ∫ X, (H2 (X (τ X))
      + MaxMoment_mx j (fun y => max (H1 y - H2 y) 0) X)
      ∂(Sandpile.walkLaw 4 x) := by
    refine integral_mono i1 (i2.add i3) fun X => ?_
    have := MaxMoment_le_mx (hle X) (fun y => max (H1 y - H2 y) 0) X
    have := le_max_left (H1 (X (τ X)) - H2 (X (τ X))) 0
    linarith
  rw [integral_add i2 i3] at h1
  linarith

private lemma R06_removeBarrier_sval_lip (H1 H2 : Z4 → ℝ) (j : ℕ) (x : Z4) :
    Sval H1 j x - Sval H2 j x ≤ ∑ y ∈ MaxMoment_box x j, |H1 y - H2 y| := by
  have := MaxMoment_walkProb x
  have h1 := R06_removeBarrier_sval_diff H1 H2 j x
  have h2 : ∫ X, MaxMoment_mx j (fun y => max (H1 y - H2 y) 0) X
      ∂(Sandpile.walkLaw 4 x) ≤ ∫ _, (∑ y ∈ MaxMoment_box x j, |H1 y - H2 y|)
      ∂(Sandpile.walkLaw 4 x) := by
    refine integral_mono_ae (MaxMoment_mx_int _ _ _) (integrable_const _) ?_
    filter_upwards [MaxMoment_walk_box x j] with X hX
    refine MaxMoment_mx_le fun i hi => max_le ?_ ?_
    · exact (le_abs_self _).trans
        (MaxMoment_abs_le (hX i hi) fun y => H1 y - H2 y)
    · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [integral_const, probReal_univ, one_smul] at h2
  linarith

attribute [local irreducible] Sval

/-- Values on a finite set, extended by zero. -/
private def R06_removeBarrier_ext (B : Finset Z4) (v : B → ℝ) : Z4 → ℝ :=
  fun y => if hy : y ∈ B then v ⟨y, hy⟩ else 0

private lemma R06_removeBarrier_ext_of (B : Finset Z4) (v : B → ℝ) {y : Z4} (hy : y ∈ B) :
    R06_removeBarrier_ext B v y = v ⟨y, hy⟩ := by
  unfold R06_removeBarrier_ext
  exact dite_eq_left hy

private lemma R06_removeBarrier_sval_meas {Ω : Type*} [MeasurableSpace Ω] (H : Ω → Z4 → ℝ)
    (hH : ∀ y, Measurable fun ω => H ω y) (j : ℕ) (x : Z4) :
    Measurable fun ω => Sval (H ω) j x := by
  have hlip : ∀ v w : MaxMoment_box x j → ℝ,
      Sval (R06_removeBarrier_ext _ v) j x - Sval (R06_removeBarrier_ext _ w) j x
        ≤ (MaxMoment_box x j).card * dist v w := by
    intro v w
    refine (R06_removeBarrier_sval_lip (R06_removeBarrier_ext _ v)
      (R06_removeBarrier_ext _ w) j x).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
    rw [R06_removeBarrier_ext_of _ v hy, R06_removeBarrier_ext_of _ w hy, ← Real.dist_eq]
    exact dist_le_pi_dist v w ⟨y, hy⟩
  have hc : Continuous fun v : MaxMoment_box x j → ℝ =>
      Sval (R06_removeBarrier_ext _ v) j x := by
    refine (LipschitzWith.of_dist_le_mul
      (K := ((MaxMoment_box x j).card : ℝ≥0)) fun v w => ?_).continuous
    rw [Real.dist_eq, abs_sub_le_iff, NNReal.coe_natCast]
    refine ⟨hlip v w, ?_⟩
    rw [dist_comm]
    exact hlip w v
  have key : ∀ H1 H2 : Z4 → ℝ, (∀ y ∈ MaxMoment_box x j, H1 y = H2 y) →
      Sval H1 j x ≤ Sval H2 j x := by
    intro H1 H2 h
    have h1 := R06_removeBarrier_sval_lip H1 H2 j x
    have h0 : ∑ y ∈ MaxMoment_box x j, |H1 y - H2 y| = 0 :=
      Finset.sum_eq_zero fun y hy => by rw [h y hy, sub_self, abs_zero]
    rw [h0] at h1
    linarith
  have e : (fun ω => Sval (H ω) j x)
      = (fun v : MaxMoment_box x j → ℝ => Sval (R06_removeBarrier_ext _ v) j x)
        ∘ fun ω y => H ω y.1 := by
    funext ω
    exact le_antisymm
      (key _ _ fun y hy => (R06_removeBarrier_ext_of _ (fun z => H ω z.1) hy).symm)
      (key _ _ fun y hy => R06_removeBarrier_ext_of _ (fun z => H ω z.1) hy)
  rw [e]
  exact hc.measurable.comp (measurable_pi_iff.2 fun y => hH y.1)

/-! ### The pairing of a lattice field with a test -/

private lemma R06_removeBarrier_cell_meas (N : ℝ) : Measurable (cell N : E4 → Z4) :=
  measurable_pi_iff.2 fun i => Int.measurable_floor.comp
    (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)

private lemma R06_removeBarrier_cell_norm {N : ℝ} (hN : 1 ≤ N) (z : E4) :
    ‖toE (cell N z)‖ ≤ N * (‖z‖ + 2) := by
  have h1 : ‖toE (cell N z) - N • z‖ ≤ 2 := by
    rw [EuclideanSpace.norm_eq]
    have h0 : ∀ i, ‖(toE (cell N z) - N • z) i‖ ^ 2 ≤ 1 := by
      intro i
      have e : (toE (cell N z) - N • z) i = (⌊N * z i⌋ : ℝ) - N * z i := by
        simp [toE, cell]
      rw [e, Real.norm_eq_abs, sq_abs]
      have h2 := Int.floor_le (N * z i)
      have h3 := Int.lt_floor_add_one (N * z i)
      nlinarith
    have h4 : ∑ i, ‖(toE (cell N z) - N • z) i‖ ^ 2 ≤ 2 ^ 2 :=
      (Finset.sum_le_sum fun i _ => h0 i).trans (by norm_num)
    exact (Real.sqrt_le_sqrt h4).trans_eq (Real.sqrt_sq (by norm_num))
  have h4 := norm_le_norm_add_norm_sub' (toE (cell N z)) (N • z)
  rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h4
  nlinarith [norm_nonneg z]

private lemma R06_removeBarrier_coord (y : Z4) (m : Fin 4) : |(y m : ℝ)| ≤ ‖toE y‖ := by
  have h := PiLp.norm_apply_le (toE y) m
  simpa [toE] using h

private lemma R06_removeBarrier_pair_int (N : ℝ) (hN : 1 ≤ N) (f : Z4 → ℝ) (φ : E4 → ℝ)
    (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    Integrable (fun z => f (cell N z) * φ z) := by
  obtain ⟨R, hR⟩ := (hφs.isCompact.image continuous_norm).bddAbove
  set m : ℕ := ⌈N * (R + 2)⌉₊ with hm
  set S : Finset Z4 := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(m : ℤ)) m with hS
  refine Integrable.mono' (((hφc.integrable_of_hasCompactSupport hφs).norm).const_mul
    (∑ y ∈ S, |f y|))
    (((measurable_of_countable f).comp
      (R06_removeBarrier_cell_meas N)).aestronglyMeasurable.mul
      hφc.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  rcases eq_or_ne (φ z) 0 with h0 | h0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hz : ‖z‖ ≤ R := hR ⟨z, subset_tsupport φ h0, rfl⟩
  have hc : cell N z ∈ S := by
    rw [hS, Fintype.mem_piFinset]
    intro i
    have h1 : |((cell N z i : ℤ) : ℝ)| ≤ (m : ℝ) := by
      refine (R06_removeBarrier_coord _ i).trans
        ((R06_removeBarrier_cell_norm hN z).trans (le_trans ?_ (Nat.le_ceil _)))
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : |cell N z i| ≤ (m : ℤ) := by exact_mod_cast h1
    rw [Finset.mem_Icc]
    exact abs_le.1 h2
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _) hc

private lemma R06_removeBarrier_pair_meas {Ω : Type*} [MeasurableSpace Ω] (N : ℝ)
    (f : Ω → Z4 → ℝ) (hf : ∀ y, Measurable fun ω => f ω y) (φ : E4 → ℝ) (hφ : Continuous φ) :
    StronglyMeasurable fun ω => latticePairing N (f ω) φ := by
  have h1 : Measurable fun q : Ω × Z4 => f q.1 q.2 :=
    measurable_from_prod_countable_left fun y => hf y
  have h2 : Measurable fun q : Ω × E4 => f q.1 (cell N q.2) :=
    h1.comp (measurable_fst.prodMk ((R06_removeBarrier_cell_meas N).comp measurable_snd))
  exact (h2.mul (hφ.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'

private lemma R06_removeBarrier_pair_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] (N : ℝ) (hN : 1 ≤ N) (f g : Ω → Z4 → ℝ) (hf : ∀ y, Measurable fun ω => f ω y)
    (hg : ∀ y, Measurable fun ω => g ω y) (φ : E4 → ℝ) (hφc : Continuous φ)
    (hφs : HasCompactSupport φ) (c : ℝ≥0∞)
    (hc : ∀ z, φ z ≠ 0 → ∫⁻ ω, ‖f ω (cell N z) - g ω (cell N z)‖ₑ ∂P ≤ c) :
    ∫⁻ ω, ‖latticePairing N (f ω) φ - latticePairing N (g ω) φ‖ₑ ∂P
      ≤ c * ∫⁻ z, ‖φ z‖ₑ := by
  have hm : ∀ u : Ω → Z4 → ℝ, (∀ y, Measurable fun ω => u ω y) →
      Measurable fun q : Ω × E4 => u q.1 (cell N q.2) := fun u hu => by
    have h1 : Measurable fun q : Ω × Z4 => u q.1 q.2 :=
      measurable_from_prod_countable_left fun y => hu y
    exact h1.comp (measurable_fst.prodMk ((R06_removeBarrier_cell_meas N).comp measurable_snd))
  have hF : Measurable fun q : Ω × E4 =>
      ‖f q.1 (cell N q.2) - g q.1 (cell N q.2)‖ₑ * ‖φ q.2‖ₑ :=
    ((hm f hf).sub (hm g hg)).enorm.mul (hφc.measurable.comp measurable_snd).enorm
  have h1 : ∀ ω, ‖latticePairing N (f ω) φ - latticePairing N (g ω) φ‖ₑ
      ≤ ∫⁻ z, ‖f ω (cell N z) - g ω (cell N z)‖ₑ * ‖φ z‖ₑ := by
    intro ω
    have e : latticePairing N (f ω) φ - latticePairing N (g ω) φ
        = ∫ z, (f ω (cell N z) - g ω (cell N z)) * φ z := by
      have e1 : latticePairing N (f ω) φ = ∫ z, f ω (cell N z) * φ z := rfl
      have e2 : latticePairing N (g ω) φ = ∫ z, g ω (cell N z) * φ z := rfl
      rw [e1, e2, ← integral_sub (R06_removeBarrier_pair_int N hN _ φ hφc hφs)
        (R06_removeBarrier_pair_int N hN _ φ hφc hφs)]
      simp_rw [sub_mul]
    rw [e]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    simp_rw [enorm_mul]
  calc _ ≤ ∫⁻ ω, ∫⁻ z, ‖f ω (cell N z) - g ω (cell N z)‖ₑ * ‖φ z‖ₑ ∂volume ∂P :=
        lintegral_mono h1
    _ = ∫⁻ z, ∫⁻ ω, ‖f ω (cell N z) - g ω (cell N z)‖ₑ * ‖φ z‖ₑ ∂P :=
        lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ z, c * ‖φ z‖ₑ := by
        refine lintegral_mono fun z => ?_
        dsimp only
        rw [lintegral_mul_const' _ _ (by simp)]
        rcases eq_or_ne (φ z) 0 with h0 | h0
        · simp [h0]
        · exact mul_le_mul' (hc z h0) le_rfl
    _ = c * ∫⁻ z, ‖φ z‖ₑ := lintegral_const_mul _ hφc.measurable.enorm

/-! ### Moments from an exponential tail -/

/-! ### The estimate on the lattice -/

/-- The stopping value with the barrier and the unclipped `F_N`. -/
private noncomputable def R06_removeBarrier_vb {Ω : Type} (χ : ℝ → ℝ) (N A b : ℝ)
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) (ω : Ω) (j : ℕ) (x : Z4) : ℝ :=
  Sval (fun y => payoff (Vsc χ N) b (A + Fl y ω) h ω y) j x

private lemma R06_removeBarrier_below_meas {Ω : Type} [MeasurableSpace Ω] (n b : ℝ)
    (h : ℝ → Z4 → Ω → ℝ) (x : Z4) (hm : ∀ s, Measurable (h s x))
    (hc : ∀ ω, Continuous fun s => h s x ω) : MeasurableSet {ω | Below n b h ω x} := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ) n)
  have e : {ω | Below n b h ω x}
      = ⋂ s ∈ Q, {ω | h (s : ℝ) x ω - slope n * (s : ℝ) ≤ b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hB s _
      exact hB _ s.2
    · intro hQ s hs
      have hcl : IsClosed {s : Set.Icc (0 : ℝ) n | h (s : ℝ) x ω - slope n * (s : ℝ) ≤ b} :=
        isClosed_le (((hc ω).comp continuous_subtype_val).sub
          (continuous_const.mul continuous_subtype_val)) continuous_const
      exact hcl.closure_subset_iff.2 (fun s hs => hQ s hs) (hQd ⟨s, hs⟩)
  rw [e]
  exact MeasurableSet.biInter hQc fun s _ =>
    measurableSet_le ((hm _).sub_const _) measurable_const

private lemma R06_removeBarrier_vna_meas {Ω : Type} [MeasurableSpace Ω] {χ : ℝ → ℝ} {N : ℝ}
    {P : Measure Ω} {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ} (hI : IsLatticeInput χ N P h Fl)
    (A : ℝ) (j : ℕ) (x : Z4) : Measurable fun ω => VNA χ N A h Fl ω j x :=
  R06_removeBarrier_sval_meas
    (fun ω y => max (YN χ N h Fl ω y - mlat (Vsc χ N) + A) 0)
    (fun y => ((((hI.measurable_h _ y).add (hI.measurable_F y)).sub_const _).add_const _).max
      measurable_const) j x

private lemma R06_removeBarrier_vb_meas {Ω : Type} [MeasurableSpace Ω] {χ : ℝ → ℝ} {N : ℝ}
    {P : Measure Ω} {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ} (hI : IsLatticeInput χ N P h Fl)
    (A b : ℝ) (j : ℕ) (x : Z4) :
    Measurable fun ω => R06_removeBarrier_vb χ N A b h Fl ω j x := by
  classical
  refine R06_removeBarrier_sval_meas
    (fun ω y => payoff (Vsc χ N) b (A + Fl y ω) h ω y) (fun y => ?_) j x
  unfold payoff
  exact Measurable.ite (R06_removeBarrier_below_meas _ _ h y (fun s => hI.measurable_h s y)
      (fun ω => hI.continuous y ω))
    (((hI.measurable_h _ y).sub_const _).add ((hI.measurable_F y).const_add A)
      |>.max measurable_const) measurable_const

private lemma R06_removeBarrier_payoff_le {Ω : Type} (χ : ℝ → ℝ) (N A b : ℝ)
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) (ω : Ω) (y : Z4) :
    0 ≤ payoff (Vsc χ N) b (A + Fl y ω) h ω y ∧
      payoff (Vsc χ N) b (A + Fl y ω) h ω y
        ≤ max (YN χ N h Fl ω y - mlat (Vsc χ N) + A) 0 := by
  unfold payoff YN
  split_ifs
  · refine ⟨le_max_right _ _, le_of_eq ?_⟩
    congr 1
    ring
  · exact ⟨le_rfl, le_max_right _ _⟩

private lemma R06_removeBarrier_vb_le {Ω : Type} (χ : ℝ → ℝ) (N A b : ℝ)
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) (ω : Ω) (j : ℕ) (x : Z4) :
    0 ≤ R06_removeBarrier_vb χ N A b h Fl ω j x ∧
      R06_removeBarrier_vb χ N A b h Fl ω j x ≤ VNA χ N A h Fl ω j x :=
  ⟨R06_removeBarrier_sval_nonneg
      (fun y => (R06_removeBarrier_payoff_le χ N A b h Fl ω y).1) j x,
    R06_removeBarrier_sval_mono
      (fun y => (R06_removeBarrier_payoff_le χ N A b h Fl ω y).2) j x⟩

/-- The value without barrier is integrable at every scale. -/
private lemma R06_removeBarrier_vna_int {Ω : Type} [MeasurableSpace Ω] {χ : ℝ → ℝ} {N : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}
    (hI : IsLatticeInput χ N P h Fl) (A : ℝ) (j : ℕ) (x : Z4) :
    Integrable (fun ω => VNA χ N A h Fl ω j x) P := by
  set n := Vsc χ N with hn
  have hih : ∀ y, Integrable (h n y) P := fun y =>
    (hI.gaussian.hasGaussianLaw_eval (Sum.inl (n, y))).integrable
  have hiF : ∀ y, Integrable (Fl y) P := fun y =>
    (hI.gaussian.hasGaussianLaw_eval (Sum.inr y)).integrable
  have hsum : Integrable (fun ω => ∑ y ∈ MaxMoment_box x j,
      (|h n y ω| + |Fl y ω| + (|mlat n| + |A|))) P :=
    integrable_finsetSum _ fun y _ =>
      ((hih y).abs.add (hiF y).abs).add (integrable_const _)
  refine Integrable.mono' hsum
    (R06_removeBarrier_vna_meas hI A j x).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  set H : Z4 → ℝ := fun y => max (YN χ N h Fl ω y - mlat n + A) 0 with hH
  have hH0 : ∀ y, 0 ≤ H y := fun y => le_max_right _ _
  have h0 : ∀ y, |H y - (fun _ => (0 : ℝ)) y| ≤ |h n y ω| + |Fl y ω| + (|mlat n| + |A|) := by
    intro y
    rw [sub_zero, abs_of_nonneg (hH0 y)]
    refine max_le ?_ (by positivity)
    have e : YN χ N h Fl ω y = h n y ω + Fl y ω := rfl
    have := le_abs_self (h n y ω)
    have := le_abs_self (Fl y ω)
    have := neg_le_abs (mlat n)
    have := le_abs_self A
    linarith
  have h1 := R06_removeBarrier_sval_lip H (fun _ => 0) j x
  have h2 : Sval (fun _ => 0) j x ≤ 0 := by
    refine (R06_removeBarrier_sval_le_mx _ j x).trans (le_of_eq ?_)
    have e : MaxMoment_mx j (fun _ => (0 : ℝ)) = fun _ => 0 := by
      funext X
      exact le_antisymm (MaxMoment_mx_le fun _ _ => le_rfl)
        (MaxMoment_le_mx (Nat.zero_le j) (fun _ => (0 : ℝ)) X)
    rw [e, integral_zero]
  have h3 := h1.trans (Finset.sum_le_sum fun y _ => h0 y)
  have h4 : 0 ≤ Sval H j x := R06_removeBarrier_sval_nonneg hH0 j x
  have e : VNA χ N A h Fl ω j x = Sval H j x := rfl
  rw [Real.norm_eq_abs, e, abs_of_nonneg h4]
  linarith

-- One long proof: the default number of heartbeats is not enough for it.
set_option maxHeartbeats 1000000 in
private lemma R06_removeBarrier_main (h7 : W07_walkmax) (h9 : W09_walkcut)
    (h12 : S12_pinnedGrowthLattice) (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (A : ℕ) (T : ℝ)
    (hT : 0 < T) (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ K : ℝ, 0 ≤ K ∧
    (∀ᶠ N : ℝ in atTop, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ),
      IsLatticeInput χ N P h Fl → ∀ x : Z4, ‖toE x‖ ≤ C0 * N →
        ∫⁻ ω, ‖VNA χ N A h Fl ω ⌊T * N ^ 2⌋₊ x‖ₑ ∂P ≤ ENNReal.ofReal K) ∧
    ∀ ε : ℝ, 0 < ε → ∃ b0 : ℝ, ∀ b : ℝ, b0 ≤ b → ∀ᶠ N : ℝ in atTop,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      ∀ x : Z4, ‖toE x‖ ≤ C0 * N →
        ∫⁻ ω, ‖VNA χ N A h Fl ω ⌊T * N ^ 2⌋₊ x
          - R06_removeBarrier_vb χ N A b h Fl ω ⌊T * N ^ 2⌋₊ x‖ₑ ∂P ≤ ENNReal.ofReal ε := by
  obtain ⟨Cw, cw, hcw, hw⟩ := h7 χ hχ T hT
  obtain ⟨Cp, hCp⟩ := h12 χ hχ
  obtain ⟨Cm, cm, hCm, hcm, hmax⟩ := Sandpile.External.maxDisplacement 4 (by norm_num)
  obtain ⟨KZ, hKZ0, hKZ⟩ := MaxMoment_moment Cw cw hcw 2
  obtain ⟨KD, hKD0, hKD⟩ := MaxMoment_moment Cm (cm / (T + 1))
    (div_pos hcm (by linarith)) 4
  set K0 : ℝ := Real.log (2 + C0) with hK0
  have hK00 : 0 ≤ K0 := Real.log_nonneg (by linarith)
  set KG : ℝ := max (Cp 4) 0 / 2 + 4 * K0 ^ 4 + 4 * KD with hKG
  have hKG0 : 0 ≤ KG := by
    have := le_max_right (Cp 4) 0
    positivity
  set K2 : ℝ := 3 * (KZ + (A : ℝ) ^ 2 + KG) with hK2
  have hK20 : 0 ≤ K2 := by positivity
  -- the two maxima and their second moments
  have key : ∀ᶠ N : ℝ in atTop, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ),
      IsLatticeInput χ N P h Fl → ∀ x : Z4, ‖toE x‖ ≤ C0 * N →
      ∃ Z G : (ℕ → Z4) × Ω → ℝ,
        Z = (fun p => MaxMoment_mx ⌊T * N ^ 2⌋₊
          (fun y => max (h (Vsc χ N) y p.2 - mlat (Vsc χ N)) 0) p.1) ∧
        G = (fun p => MaxMoment_mx ⌊T * N ^ 2⌋₊ (fun y => |Fl y p.2|) p.1) ∧
        Measurable Z ∧ Measurable G ∧
        ∫⁻ p, ENNReal.ofReal ((Z p + A + G p) ^ 2) ∂(jointLaw x P) ≤ ENNReal.ofReal K2 ∧
        ∫⁻ p, ENNReal.ofReal (G p ^ 2) ∂(jointLaw x P) ≤ ENNReal.ofReal KG := by
    filter_upwards [hw, eventually_ge_atTop (1 : ℝ)] with N hwN hN1 Ω _ P _ h Fl hI x hx
    have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
    have := MaxMoment_walkProb x
    have hjp : IsProbabilityMeasure (jointLaw x P) := by
      unfold jointLaw
      infer_instance
    set J := ⌊T * N ^ 2⌋₊ with hJ
    set n := Vsc χ N with hn
    set Z : (ℕ → Z4) × Ω → ℝ := fun p =>
      MaxMoment_mx J (fun y => max (h n y p.2 - mlat n) 0) p.1 with hZ
    set G : (ℕ → Z4) × Ω → ℝ := fun p =>
      MaxMoment_mx J (fun y => |Fl y p.2|) p.1 with hG
    have hZm : Measurable Z := MaxMoment_mx_meas2 J
      (fun y ω => max (h n y ω - mlat n) 0)
      (fun y => ((hI.measurable_h _ y).sub_const _).max measurable_const)
    have hGm : Measurable G := MaxMoment_mx_meas2 J (fun y ω => |Fl y ω|)
      (fun y => (hI.measurable_F y).abs)
    have hZ0 : ∀ p, 0 ≤ Z p := fun p => le_trans (le_max_right _ _)
      (MaxMoment_le_mx (Nat.zero_le J) (fun y => max (h n y p.2 - mlat n) 0) p.1)
    have hG0 : ∀ p, 0 ≤ G p := fun p => le_trans (abs_nonneg _)
      (MaxMoment_le_mx (Nat.zero_le J) (fun y => |Fl y p.2|) p.1)
    -- the maximum of the field
    have hZ2 : ∫⁻ p, ENNReal.ofReal (Z p ^ 2) ∂(jointLaw x P) ≤ ENNReal.ofReal KZ := by
      refine hKZ _ (jointLaw x P) Z hZ0 (fun B hB => ?_) hZm
      refine (measure_mono fun p hp => ?_).trans (hwN Ω P h Fl hI x B hB).2
      obtain ⟨i, hi, h1⟩ := MaxMoment_lt_mx (show B < Z p from hp)
      refine ⟨i, hi, ?_⟩
      rcases lt_max_iff.1 h1 with h2 | h2
      · exact h2
      · linarith
    -- the maximum of the pinned field
    set D : (ℕ → Z4) → ℝ := fun X =>
      MaxMoment_mx J (fun y => Sandpile.External.latticeDist y x) X / N with hD
    have hDm : Measurable D := (MaxMoment_mx_meas J _).div_const N
    have hD0 : ∀ X, 0 ≤ D X := fun X => div_nonneg (le_trans (Real.sqrt_nonneg _)
      (MaxMoment_le_mx (Nat.zero_le J)
        (fun y => Sandpile.External.latticeDist y x) X)) hN0.le
    have hD4 : ∫⁻ X, ENNReal.ofReal (D X ^ 4) ∂(Sandpile.walkLaw 4 x)
        ≤ ENNReal.ofReal KD := by
      refine hKD _ (Sandpile.walkLaw 4 x) D hD0 (fun B hB => ?_) hDm
      have hR : 1 ≤ B * N := one_le_mul_of_one_le_of_one_le hB hN1
      have hsub : {X : ℕ → Z4 | B < D X} ⊆
          {X | ∃ k ≤ J + 1, B * N ≤ Sandpile.External.latticeDist (X k) x} := by
        intro X hX
        have h1 : B * N < MaxMoment_mx J
            (fun y => Sandpile.External.latticeDist y x) X := (lt_div_iff₀ hN0).1 hX
        obtain ⟨i, hi, h2⟩ := MaxMoment_lt_mx h1
        exact ⟨i, hi.trans (Nat.le_succ J), h2.le⟩
      refine (measure_mono hsub).trans
        ((hmax (J + 1) (B * N) (Nat.succ_le_succ (Nat.zero_le J)) hR x).trans
          (ENNReal.ofReal_le_ofReal ?_))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCm.le
      have hn1 : ((J + 1 : ℕ) : ℝ) ≤ (T + 1) * N ^ 2 := by
        push_cast
        have h1 : (J : ℝ) ≤ T * N ^ 2 := Nat.floor_le (by positivity)
        nlinarith
      have hpos : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) := by positivity
      have h2 : B / (T + 1) ≤ (B * N) ^ 2 / ((J + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) hpos]
        calc B * ((J + 1 : ℕ) : ℝ) ≤ B * ((T + 1) * N ^ 2) :=
              mul_le_mul_of_nonneg_left hn1 (by linarith)
          _ ≤ B * ((T + 1) * N ^ 2) * B := le_mul_of_one_le_right (by positivity) hB
          _ = (B * N) ^ 2 * (T + 1) := by ring
      have h3 := mul_le_mul_of_nonneg_left h2 hcm.le
      have e1 : -cm * (B * N) ^ 2 / ((J + 1 : ℕ) : ℝ)
          = -(cm * ((B * N) ^ 2 / ((J + 1 : ℕ) : ℝ))) := by ring
      have e2 : -(cm / (T + 1)) * B = -(cm * (B / (T + 1))) := by ring
      rw [e1, e2]
      exact neg_le_neg h3
    obtain ⟨CN, hCN, hCNp⟩ := hCp N hN1 Ω P h Fl hI
    have hCN4 := hCNp 4 (by norm_num)
    have hCNa : AEMeasurable CN P := hCN4.1.aestronglyMeasurable.aemeasurable
    set c : Ω → ℝ := hCNa.mk CN with hc
    have hcm' : Measurable c := hCNa.measurable_mk
    have hc4 : ∫⁻ ω, ENNReal.ofReal (c ω ^ 4) ∂P ≤ ENNReal.ofReal (max (Cp 4) 0) := by
      have hint : Integrable (fun ω => |CN ω| ^ 4) P := by
        have := hCN4.1.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
        simpa only [Real.norm_eq_abs] using this
      have e : ∫⁻ ω, ENNReal.ofReal (c ω ^ 4) ∂P
          = ∫⁻ ω, ENNReal.ofReal (|CN ω| ^ 4) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hCNa.ae_eq_mk] with ω hω
        rw [pow_abs, abs_of_nonneg (by positivity), hc, ← hω]
      rw [e, ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun ω => by positivity)]
      exact ENNReal.ofReal_le_ofReal (hCN4.2.trans (le_max_left _ _))
    have hFc : ∀ᵐ ω ∂P, ∀ y : Z4, |Fl y ω| ≤ c ω * Real.log (2 + ‖toE y‖ / N) := by
      filter_upwards [hCN, hCNa.ae_eq_mk] with ω h1 h2 y
      rw [hc, ← h2]
      exact h1 y
    have hGle : ∀ᵐ p ∂(jointLaw x P),
        G p ^ 2 ≤ c p.2 ^ 4 / 2 + 4 * K0 ^ 4 + 4 * D p.1 ^ 4 := by
      have h1 : ∀ᵐ p ∂(jointLaw x P), ∀ y : Z4,
          |Fl y p.2| ≤ c p.2 * Real.log (2 + ‖toE y‖ / N) :=
        Measure.quasiMeasurePreserving_snd.ae hFc
      filter_upwards [h1] with p hp
      have hDp := hD0 p.1
      have h2 : G p ≤ |c p.2| * (K0 + D p.1) := by
        refine MaxMoment_mx_le fun i hi => (hp _).trans ?_
        set y := p.1 i with hy
        have hdist : Sandpile.External.latticeDist y x = ‖toE y - toE x‖ := by
          unfold Sandpile.External.latticeDist
          rw [EuclideanSpace.norm_eq]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          simp [toE]
        have h3 : Sandpile.External.latticeDist y x / N ≤ D p.1 :=
          div_le_div_of_nonneg_right (MaxMoment_le_mx hi
            (fun y => Sandpile.External.latticeDist y x) p.1) hN0.le
        have h4 : ‖toE y‖ / N ≤ C0 + D p.1 := by
          have h5 := norm_le_norm_add_norm_sub' (toE y) (toE x)
          rw [← hdist] at h5
          have h6 : ‖toE y‖ / N ≤ (C0 * N + Sandpile.External.latticeDist y x) / N :=
            div_le_div_of_nonneg_right (h5.trans (add_le_add hx le_rfl)) hN0.le
          rw [add_div, mul_div_cancel_right₀ _ hN0.ne'] at h6
          linarith
        have h7' : 0 ≤ ‖toE y‖ / N := div_nonneg (norm_nonneg _) hN0.le
        have h8 : Real.log (2 + ‖toE y‖ / N) ≤ K0 + D p.1 := by
          have h9 : (0 : ℝ) < 2 + C0 := by linarith
          have h10 : Real.log (2 + C0 + D p.1) ≤ K0 + D p.1 := by
            have e : 2 + C0 + D p.1 = (2 + C0) * (1 + D p.1 / (2 + C0)) := by
              field_simp
            have h11 : (0 : ℝ) ≤ D p.1 / (2 + C0) := div_nonneg hDp h9.le
            rw [e, Real.log_mul h9.ne' (by linarith), ← hK0]
            have h12' := Real.log_le_sub_one_of_pos
              (show (0 : ℝ) < 1 + D p.1 / (2 + C0) by linarith)
            have h13 : D p.1 / (2 + C0) ≤ D p.1 := div_le_self hDp (by linarith)
            linarith
          exact (Real.log_le_log (by linarith) (by linarith)).trans h10
        have h14 : 0 ≤ Real.log (2 + ‖toE y‖ / N) := Real.log_nonneg (by linarith)
        exact mul_le_mul (le_abs_self _) h8 h14 (abs_nonneg _)
      have h3 : G p ^ 2 ≤ (|c p.2| * (K0 + D p.1)) ^ 2 := pow_le_pow_left₀ (hG0 p) h2 2
      rw [mul_pow, sq_abs] at h3
      have h4 : c p.2 ^ 2 * (K0 + D p.1) ^ 2
          ≤ (c p.2 ^ 4 + (K0 + D p.1) ^ 4) / 2 := by
        nlinarith [sq_nonneg (c p.2 ^ 2 - (K0 + D p.1) ^ 2)]
      have h5 : (K0 + D p.1) ^ 4 ≤ 8 * (K0 ^ 4 + D p.1 ^ 4) := by
        have h6 : (K0 + D p.1) ^ 2 ≤ 2 * (K0 ^ 2 + D p.1 ^ 2) := by
          nlinarith [sq_nonneg (K0 - D p.1)]
        have h7'' := pow_le_pow_left₀ (sq_nonneg _) h6 2
        nlinarith [sq_nonneg (K0 ^ 2 - D p.1 ^ 2)]
      linarith
    have hm1 : Measurable fun p : (ℕ → Z4) × Ω => ENNReal.ofReal (c p.2 ^ 4 / 2) :=
      (((hcm'.comp measurable_snd).pow_const 4).div_const 2).ennreal_ofReal
    have hm2 : Measurable fun p : (ℕ → Z4) × Ω => ENNReal.ofReal (4 * D p.1 ^ 4) :=
      (((hDm.comp measurable_fst).pow_const 4).const_mul 4).ennreal_ofReal
    have hI1 : ∫⁻ p, ENNReal.ofReal (c p.2 ^ 4 / 2) ∂(jointLaw x P)
        ≤ ENNReal.ofReal (max (Cp 4) 0 / 2) := by
      unfold jointLaw
      rw [lintegral_prod_symm' _ hm1]
      simp only [lintegral_const, measure_univ, mul_one]
      have e : ∀ ω, ENNReal.ofReal (c ω ^ 4 / 2)
          = ENNReal.ofReal (c ω ^ 4) * ENNReal.ofReal (1 / 2) := fun ω => by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      simp_rw [e]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        show max (Cp 4) 0 / 2 = max (Cp 4) 0 * (1 / 2) by ring,
        ENNReal.ofReal_mul (le_max_right _ _)]
      exact mul_le_mul' hc4 le_rfl
    have hI2 : ∫⁻ p, ENNReal.ofReal (4 * D p.1 ^ 4) ∂(jointLaw x P)
        ≤ ENNReal.ofReal (4 * KD) := by
      unfold jointLaw
      rw [lintegral_prod _ hm2.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl hD4
    have hG2 : ∫⁻ p, ENNReal.ofReal (G p ^ 2) ∂(jointLaw x P) ≤ ENNReal.ofReal KG := by
      have h1 : ∀ᵐ p ∂(jointLaw x P), ENNReal.ofReal (G p ^ 2)
          ≤ ENNReal.ofReal (c p.2 ^ 4 / 2) + ENNReal.ofReal (4 * K0 ^ 4)
            + ENNReal.ofReal (4 * D p.1 ^ 4) := by
        filter_upwards [hGle] with p hp
        have hp1 : 0 ≤ c p.2 ^ 4 / 2 := by positivity
        have hp2 : 0 ≤ 4 * K0 ^ 4 := by positivity
        have hDp := hD0 p.1
        rw [← ENNReal.ofReal_add hp1 hp2,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hp
      refine (lintegral_mono_ae h1).trans ?_
      rw [lintegral_add_right _ hm2, lintegral_add_right _ measurable_const, lintegral_const,
        measure_univ, mul_one]
      refine (add_le_add (add_le_add hI1 le_rfl) hI2).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by have := le_max_right (Cp 4) 0; positivity)
          (by positivity),
        ← ENNReal.ofReal_add (by have := le_max_right (Cp 4) 0; positivity) (by positivity)]
    refine ⟨Z, G, rfl, rfl, hZm, hGm, ?_, hG2⟩
    have h1 : ∀ p, ENNReal.ofReal ((Z p + A + G p) ^ 2)
        ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (Z p ^ 2) + ENNReal.ofReal ((A : ℝ) ^ 2)
          + ENNReal.ofReal (G p ^ 2)) := by
      intro p
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (sq_nonneg _),
        ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_nonneg (Z p - A), sq_nonneg (Z p - G p), sq_nonneg ((A : ℝ) - G p)]
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_right _ (hGm.pow_const 2).ennreal_ofReal,
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, hK2,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_add (by positivity) hKG0, ENNReal.ofReal_add hKZ0 (sq_nonneg _)]
    exact mul_le_mul' le_rfl (add_le_add (add_le_add hZ2 le_rfl) hG2)
  -- the value without barrier and the difference are below maxima along the walk
  have lift : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (x : Z4) (j : ℕ) (H : Ω → Z4 → ℝ) (W : (ℕ → Z4) × Ω → ℝ≥0∞), Measurable W →
      (∀ ω y, 0 ≤ H ω y) → ∀ Y : (ℕ → Z4) × Ω → ℝ, Measurable Y →
      (∀ X ω, MaxMoment_mx j (H ω) X ≤ Y (X, ω)) →
      (∀ ω, Integrable (fun X => Y (X, ω)) (Sandpile.walkLaw 4 x)) →
      (∀ X ω, ENNReal.ofReal (MaxMoment_mx j (H ω) X) ≤ W (X, ω)) →
      ∀ u : Ω → ℝ, (∀ ω, 0 ≤ u ω) →
      (∀ ω, u ω ≤ ∫ X, MaxMoment_mx j (H ω) X ∂(Sandpile.walkLaw 4 x)) →
      ∫⁻ ω, ‖u ω‖ₑ ∂P ≤ ∫⁻ p, W p ∂(jointLaw x P) := by
    intro Ω _ P _ x j H W hW hH _ _ _ _ hle u hu0 hu
    have := MaxMoment_walkProb x
    unfold jointLaw
    rw [lintegral_prod_symm' _ hW]
    refine lintegral_mono fun ω => ?_
    rw [Real.enorm_of_nonneg (hu0 ω)]
    refine (ENNReal.ofReal_le_ofReal (hu ω)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (MaxMoment_mx_int x j (H ω))
      (Eventually.of_forall fun X => le_trans (hH ω _)
        (MaxMoment_le_mx (Nat.zero_le j) (H ω) X))]
    exact lintegral_mono fun X => hle X ω
  have hHle : ∀ (Ω : Type) (N : ℝ) (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) (ω : Ω) (y : Z4),
      max (YN χ N h Fl ω y - mlat (Vsc χ N) + A) 0
        ≤ max (h (Vsc χ N) y ω - mlat (Vsc χ N)) 0 + A + |Fl y ω| := by
    intro Ω N h Fl ω y
    have e : YN χ N h Fl ω y = h (Vsc χ N) y ω + Fl y ω := rfl
    have h1 := le_max_left (h (Vsc χ N) y ω - mlat (Vsc χ N)) 0
    have h2 := le_max_right (h (Vsc χ N) y ω - mlat (Vsc χ N)) 0
    have h3 := le_abs_self (Fl y ω)
    have h4 := abs_nonneg (Fl y ω)
    have h5 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    exact max_le (by linarith) (by linarith)
  refine ⟨(1 + K2) / 2, by positivity, ?_, ?_⟩
  · filter_upwards [key] with N hN Ω _ P _ h Fl hI x hx
    obtain ⟨Z, G, hZ, hG, hZm, hGm, hY2, -⟩ := hN Ω P h Fl hI x hx
    have := MaxMoment_walkProb x
    have hjp : IsProbabilityMeasure (jointLaw x P) := by
      unfold jointLaw
      infer_instance
    set J := ⌊T * N ^ 2⌋₊ with hJ
    set H : Ω → Z4 → ℝ := fun ω y => max (YN χ N h Fl ω y - mlat (Vsc χ N) + A) 0 with hH
    have hmx : ∀ X ω, MaxMoment_mx J (H ω) X ≤ Z (X, ω) + A + G (X, ω) := by
      intro X ω
      refine MaxMoment_mx_le fun i hi => (hHle Ω N h Fl ω (X i)).trans ?_
      rw [hZ, hG]
      exact add_le_add (add_le_add (MaxMoment_le_mx hi
        (fun y => max (h (Vsc χ N) y ω - mlat (Vsc χ N)) 0) X) le_rfl)
        (MaxMoment_le_mx hi (fun y => |Fl y ω|) X)
    have hbound : ∫⁻ ω, ‖VNA χ N A h Fl ω J x‖ₑ ∂P
        ≤ ∫⁻ p, ENNReal.ofReal (Z p + A + G p) ∂(jointLaw x P) := by
      refine lift Ω P x J H _ ((hZm.add_const _).add hGm).ennreal_ofReal
        (fun ω y => le_max_right _ _) (fun p => Z p + A + G p)
        ((hZm.add_const _).add hGm) hmx (fun ω => ?_)
        (fun X ω => ENNReal.ofReal_le_ofReal (hmx X ω)) _
        (fun ω => R06_removeBarrier_sval_nonneg (fun y => le_max_right _ _) J x)
        (fun ω => R06_removeBarrier_sval_le_mx (H ω) J x)
      rw [hZ, hG]
      exact ((MaxMoment_mx_int x J
          (fun y => max (h (Vsc χ N) y ω - mlat (Vsc χ N)) 0)).add
        (integrable_const (A : ℝ))).add (MaxMoment_mx_int x J (fun y => |Fl y ω|))
    refine hbound.trans ?_
    have h1 : ∀ p, ENNReal.ofReal (Z p + A + G p)
        ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)
          * ENNReal.ofReal ((Z p + A + G p) ^ 2) := by
      intro p
      rw [← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_nonneg (Z p + A + G p - 1)]
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add le_rfl (mul_le_mul' le_rfl hY2)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num)
      (by positivity)]
    congr 1
    ring
  · intro ε hε
    set δ : ℝ := ε / (K2 + 1) with hδ
    have hδ0 : 0 < δ := div_pos hε (by linarith)
    have hεδ : 0 < ε * δ := mul_pos hε hδ0
    set B : ℝ := 1 + 2 * KG / (ε * δ) with hB
    have hB1 : 1 ≤ B := le_add_of_nonneg_right (div_nonneg (by linarith) hεδ.le)
    obtain ⟨b0, hb0⟩ := h9 χ hχ T (A + B) hT
      (by have : (0 : ℝ) ≤ A := Nat.cast_nonneg A; linarith) (ε * δ / 2) (by linarith)
    refine ⟨b0, fun b hb => ?_⟩
    filter_upwards [key, hb0 b hb] with N hN hcut Ω _ P _ h Fl hI x hx
    obtain ⟨Z, G, hZ, hG, hZm, hGm, hY2, hG2⟩ := hN Ω P h Fl hI x hx
    have := MaxMoment_walkProb x
    have hjp : IsProbabilityMeasure (jointLaw x P) := by
      unfold jointLaw
      infer_instance
    set J := ⌊T * N ^ 2⌋₊ with hJ
    set H1 : Ω → Z4 → ℝ := fun ω y => max (YN χ N h Fl ω y - mlat (Vsc χ N) + A) 0 with hH1
    set H2 : Ω → Z4 → ℝ := fun ω y => payoff (Vsc χ N) b (A + Fl y ω) h ω y with hH2
    set H : Ω → Z4 → ℝ := fun ω y => max (H1 ω y - H2 ω y) 0 with hH
    set E : Set ((ℕ → Z4) × Ω) := {p | B < G p} ∪ {p | ∃ i ≤ J,
      mlat (Vsc χ N) - (A + B) ≤ h (Vsc χ N) (p.1 i) p.2 ∧
        ¬ Below (Vsc χ N) b h p.2 (p.1 i)} with hE
    set Y : (ℕ → Z4) × Ω → ℝ := fun p => Z p + A + G p with hY
    have hYm : Measurable Y := (hZm.add_const _).add hGm
    have hY0 : ∀ p, 0 ≤ Y p := by
      intro p
      have h1 : 0 ≤ Z p := by
        rw [hZ]
        exact le_trans (le_max_right _ _) (MaxMoment_le_mx (Nat.zero_le J)
          (fun y => max (h (Vsc χ N) y p.2 - mlat (Vsc χ N)) 0) p.1)
      have h2 : 0 ≤ G p := by
        rw [hG]
        exact le_trans (abs_nonneg _) (MaxMoment_le_mx (Nat.zero_le J)
          (fun y => |Fl y p.2|) p.1)
      have h3 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
      show 0 ≤ Z p + A + G p
      linarith
    -- at each time the difference vanishes off the bad set
    have hpt : ∀ X ω, ∀ i ≤ J, H ω (X i) ≤ Y (X, ω) ∧ (H ω (X i) ≠ 0 → (X, ω) ∈ E) := by
      intro X ω i hi
      set y := X i with hy
      have hZi : max (h (Vsc χ N) y ω - mlat (Vsc χ N)) 0 ≤ Z (X, ω) := by
        rw [hZ]
        exact MaxMoment_le_mx hi
          (fun y => max (h (Vsc χ N) y ω - mlat (Vsc χ N)) 0) X
      have hGi : |Fl y ω| ≤ G (X, ω) := by
        rw [hG]
        exact MaxMoment_le_mx hi (fun y => |Fl y ω|) X
      have hle : H1 ω y ≤ Y (X, ω) :=
        (hHle Ω N h Fl ω y).trans (add_le_add (add_le_add hZi le_rfl) hGi)
      have h20 : 0 ≤ H2 ω y := (R06_removeBarrier_payoff_le χ N A b h Fl ω y).1
      refine ⟨max_le (by linarith) (hY0 _), fun hne => ?_⟩
      have hbelow : ¬ Below (Vsc χ N) b h ω y := by
        intro hbel
        apply hne
        have e : H2 ω y = H1 ω y := by
          have e1 : H2 ω y = max (h (Vsc χ N) y ω - mlat (Vsc χ N) + (A + Fl y ω)) 0 := by
            simp only [hH2, payoff]
            rw [ite_eq_left hbel]
          rw [e1]
          show _ = max (h (Vsc χ N) y ω + Fl y ω - mlat (Vsc χ N) + A) 0
          congr 1
          ring
        simp only [hH, e, sub_self, max_self]
      have hpos : 0 < h (Vsc χ N) y ω + Fl y ω - mlat (Vsc χ N) + A := by
        by_contra hcon
        apply hne
        have e : H1 ω y = 0 := max_eq_right (not_lt.1 hcon)
        simp only [hH, e, zero_sub]
        exact max_eq_right (neg_nonpos.2 h20)
      rcases lt_or_ge B (G (X, ω)) with hBG | hBG
      · exact Or.inl hBG
      · refine Or.inr ⟨i, hi, ?_, hbelow⟩
        have h1 := le_abs_self (Fl y ω)
        show mlat (Vsc χ N) - (A + B) ≤ h (Vsc χ N) y ω
        linarith
    set W : (ℕ → Z4) × Ω → ℝ≥0∞ := fun p => ENNReal.ofReal
      (MaxMoment_mx J (H p.2) p.1) with hW
    have hWm : Measurable W := by
      refine (MaxMoment_mx_meas2 J (fun y ω => H ω y) fun y => ?_).ennreal_ofReal
      have h1 : Measurable fun ω => H1 ω y :=
        ((((hI.measurable_h _ y).add (hI.measurable_F y)).sub_const _).add_const _).max
          measurable_const
      have h2 : Measurable fun ω => H2 ω y := by
        classical
        simp only [hH2, payoff]
        exact Measurable.ite (R06_removeBarrier_below_meas _ _ h y
            (fun s => hI.measurable_h s y) (fun ω => hI.continuous y ω))
          (((hI.measurable_h _ y).sub_const _).add ((hI.measurable_F y).const_add (A : ℝ))
            |>.max measurable_const) measurable_const
      exact (h1.sub h2).max measurable_const
    have hbound : ∫⁻ ω, ‖VNA χ N A h Fl ω J x - R06_removeBarrier_vb χ N A b h Fl ω J x‖ₑ ∂P
        ≤ ∫⁻ p, W p ∂(jointLaw x P) := by
      refine lift Ω P x J H W hWm (fun ω y => le_max_right _ _) Y hYm
        (fun X ω => MaxMoment_mx_le fun i hi => (hpt X ω i hi).1) (fun ω => ?_)
        (fun X ω => le_rfl) _ (fun ω => ?_) (fun ω => ?_)
      · simp only [hY]
        rw [hZ, hG]
        exact ((MaxMoment_mx_int x J
            (fun y => max (h (Vsc χ N) y ω - mlat (Vsc χ N)) 0)).add
          (integrable_const (A : ℝ))).add (MaxMoment_mx_int x J (fun y => |Fl y ω|))
      · exact sub_nonneg.2 (R06_removeBarrier_vb_le χ N A b h Fl ω J x).2
      · have h1 := R06_removeBarrier_sval_diff (H1 ω) (H2 ω) J x
        have e1 : VNA χ N A h Fl ω J x = Sval (H1 ω) J x := rfl
        have e2 : R06_removeBarrier_vb χ N A b h Fl ω J x = Sval (H2 ω) J x := rfl
        rw [e1, e2]
        simp only [hH]
        linarith
    refine hbound.trans ?_
    have h1 : ∀ p, W p ≤ ENNReal.ofReal (δ / 2) * ENNReal.ofReal (Y p ^ 2)
        + E.indicator (fun _ => ENNReal.ofReal (1 / (2 * δ))) p := by
      intro p
      have hW0 : MaxMoment_mx J (H p.2) p.1 ≤ Y p :=
        MaxMoment_mx_le fun i hi => (hpt p.1 p.2 i hi).1
      by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal (hW0.trans ?_)
        have e : δ / 2 * Y p ^ 2 + 1 / (2 * δ) - Y p = (δ * Y p - 1) ^ 2 / (2 * δ) := by
          field_simp
          ring
        have : 0 ≤ (δ * Y p - 1) ^ 2 / (2 * δ) := by positivity
        linarith
      · have h0 : MaxMoment_mx J (H p.2) p.1 ≤ 0 := by
          refine MaxMoment_mx_le fun i hi => le_of_eq ?_
          by_contra hne
          exact hp ((hpt p.1 p.2 i hi).2 hne)
        simp only [hW, ENNReal.ofReal_of_nonpos h0]
        exact zero_le
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_left ((hYm.pow_const 2).ennreal_ofReal.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hμE : jointLaw x P E ≤ ENNReal.ofReal (ε * δ) := by
      have hBG : jointLaw x P {p | B < G p} ≤ ENNReal.ofReal (ε * δ / 2) := by
        have hB0 : 0 < B := lt_of_lt_of_le one_pos hB1
        have h2 := mul_meas_ge_le_lintegral₀ (μ := jointLaw x P)
          (hGm.pow_const 2).ennreal_ofReal.aemeasurable (ENNReal.ofReal (B ^ 2))
        have h3 : jointLaw x P {p | B < G p}
            ≤ jointLaw x P {p | ENNReal.ofReal (B ^ 2) ≤ ENNReal.ofReal (G p ^ 2)} :=
          measure_mono fun p hp => ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ hB0.le (le_of_lt hp) 2)
        have h4 : ENNReal.ofReal (B ^ 2) * jointLaw x P {p | B < G p}
            ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (ε * δ / 2) := by
          refine (mul_le_mul' le_rfl h3).trans (h2.trans (hG2.trans ?_))
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 : 2 * KG / (ε * δ) ≤ B ^ 2 := by
            have h6 : B ≤ B ^ 2 := by
              rw [sq]
              exact le_mul_of_one_le_left hB0.le hB1
            exact le_trans (by rw [hB]; linarith) h6
          rw [div_le_iff₀ hεδ] at h5
          nlinarith
        exact (ENNReal.mul_le_mul_iff_right
          (ENNReal.ofReal_pos.2 (pow_pos hB0 2)).ne' ENNReal.ofReal_ne_top).1 h4
      refine (measure_union_le _ _).trans ((add_le_add hBG (hcut Ω P h Fl hI x)).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    refine (add_le_add (mul_le_mul' le_rfl hY2)
      ((lintegral_indicator_const_le _ _).trans (mul_le_mul' le_rfl hμE))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : δ / 2 * K2 ≤ ε / 2 := by
      have h3 : δ * (K2 + 1) = ε := div_mul_cancel₀ ε (by linarith : K2 + 1 ≠ 0)
      nlinarith
    have h4 : 1 / (2 * δ) * (ε * δ) = ε / 2 := by
      field_simp
    linarith

/-! ### Sources and potentials -/

private lemma R06_removeBarrier_source (J : ℝ → ℝ) (hc : Continuous J) (hm : Monotone J)
    (h0 : ∀ z, 0 ≤ J z) (Ji : ℝ) (hle : ∀ z, J z ≤ Ji) (b A : ℝ) (f : E4 → ℝ)
    (hf : Continuous f) (Cf : ℝ) (hfb : ∀ x, |f x| ≤ Cf * Real.log (2 + ‖x‖)) :
    IsSource (cutSource J b A f) := by
  have hcont : Continuous fun p : E4 × ℝ => cutSource J b A f p.1 p.2 := by
    unfold cutSource
    fun_prop
  refine ⟨hcont.measurable, fun y => ?_, fun y => ?_, fun y v _ => ?_, ?_⟩
  · exact (hcont.comp (continuous_const.prodMk continuous_id)).continuousOn
  · intro v _ w _ hvw
    unfold cutSource
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hm (by linarith)) (h0 _)
      (Real.exp_nonneg _)
  · exact mul_nonneg (Real.exp_nonneg _) (h0 _)
  · set Cf' := max Cf 0 with hCf'
    set k : ℕ := ⌈2 * Cf'⌉₊ with hk
    have hJi : 0 ≤ Ji := (h0 0).trans (hle 0)
    refine ⟨Real.exp (2 * A) * Ji * 2 ^ k, k, fun y v hv => ?_⟩
    have h2y : (0 : ℝ) < 2 + ‖y‖ := by positivity
    have hlog : 0 ≤ Real.log (2 + ‖y‖) := Real.log_nonneg (by linarith [norm_nonneg y])
    have h1 : f y ≤ Cf' * Real.log (2 + ‖y‖) :=
      (le_abs_self _).trans ((hfb y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog))
    have h2 : Real.exp (2 * (A + f y - v)) ≤ Real.exp (2 * A) * (2 + ‖y‖) ^ k := by
      have e : (2 + ‖y‖) ^ k = Real.exp (k * Real.log (2 + ‖y‖)) := by
        rw [Real.exp_nat_mul, Real.exp_log h2y]
      rw [e, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : 2 * Cf' * Real.log (2 + ‖y‖) ≤ k * Real.log (2 + ‖y‖) :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlog
      nlinarith
    have h4 : (2 + ‖y‖) ^ k ≤ 2 ^ k * (1 + ‖y‖) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ h2y.le (by linarith [norm_nonneg y]) k
    unfold cutSource
    calc _ ≤ Real.exp (2 * A) * (2 ^ k * (1 + ‖y‖) ^ k) * Ji :=
          mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg _))) (hle _)
            (h0 _) (by positivity)
      _ = _ := by ring

attribute [local irreducible] heatKernelBM

/-- A potential is integrable on compact sets of space. -/
private lemma R06_removeBarrier_loc (μ : Measure E4) (hμ : GoodMeasure μ) (g : E4 → ℝ → ℝ)
    (hg : IsSource g) (v : ℝ → E4 → ℝ≥0∞) (hv : Solves μ g v) (T : ℝ) (hT : 0 < T)
    (K : Set E4) (hK : IsCompact K) : ∫⁻ x in K, v T x < ∞ := by
  have : IsLocallyFiniteMeasure μ := hμ.1
  obtain ⟨Cμ, kμ, hgrow⟩ := hμ.2.1
  obtain ⟨C, k, hC⟩ := hg.growth
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
  set R0 := max 2 (2 * ρ) with hR0
  set a : ℝ := (4 * T)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set M : ℝ≥0∞ := ∫⁻ w : E4, ENNReal.ofReal (heatKernelBM 4 1 0 w) with hM
  have hMtop : M ≠ ∞ := heatSemi_total_ne_top
  set c1 : ℝ≥0∞ := M * ENNReal.ofReal (Real.exp (a * R0 ^ 2)) + 4 * volume K with hc1
  have hc1top : c1 ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hMtop ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (by norm_num) hK.measure_lt_top.ne⟩
  have hsymm : ∀ (s : ℝ) (x y : E4), heatKernelBM 4 s x y = heatKernelBM 4 s y x := by
    intro s x y
    unfold heatKernelBM
    rw [norm_sub_rev]
  have hmass : ∀ s : ℝ, 0 < s → ∀ y : E4,
      ∫⁻ x, ENNReal.ofReal (heatKernelBM 4 s x y) = M := by
    intro s hs y
    have h1 := heatSemi_rescale hs y (fun _ => 1) measurable_const
    simp only [mul_one] at h1
    rw [hM, ← h1]
    exact lintegral_congr fun x => by rw [hsymm]
  have hker : ∀ s : ℝ, 0 < s → s ≤ T → ∀ y : E4,
      ∫⁻ x in K, ENNReal.ofReal (heatKernelBM 4 s x y)
        ≤ c1 * ENNReal.ofReal (Real.exp (-(a * ‖y‖ ^ 2))) := by
    intro s hs hsT y
    rcases lt_or_ge ‖y‖ R0 with hy | hy
    · have h1 : 1 ≤ Real.exp (a * R0 ^ 2) * Real.exp (-(a * ‖y‖ ^ 2)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have h2 : ‖y‖ ^ 2 ≤ R0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy.le 2
        have := mul_le_mul_of_nonneg_left h2 ha0.le
        linarith
      calc _ ≤ M := (setLIntegral_le_lintegral _ _).trans_eq (hmass s hs y)
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * ENNReal.ofReal (Real.exp (a * R0 ^ 2) * Real.exp (-(a * ‖y‖ ^ 2))) :=
            mul_le_mul' le_rfl (ENNReal.one_le_ofReal.2 h1)
        _ = M * ENNReal.ofReal (Real.exp (a * R0 ^ 2))
              * ENNReal.ofReal (Real.exp (-(a * ‖y‖ ^ 2))) := by
            rw [ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
        _ ≤ _ := mul_le_mul' (le_self_add) le_rfl
    · have h2y : 2 ≤ ‖y‖ := (le_max_left _ _).trans hy
      have h1 : ∀ x ∈ K, ENNReal.ofReal (heatKernelBM 4 s x y)
          ≤ ENNReal.ofReal (4 * Real.exp (-(a * ‖y‖ ^ 2))) := by
        intro x hx
        have h3 : ‖x‖ ≤ ρ := by simpa using hρ hx
        have h4 : 2 * ρ ≤ ‖y‖ := (le_max_right _ _).trans hy
        exact ENNReal.ofReal_le_ofReal
          (R06_removeBarrier_h01_far hs hsT h2y (by linarith))
      calc _ ≤ ∫⁻ _ in K, ENNReal.ofReal (4 * Real.exp (-(a * ‖y‖ ^ 2))) :=
            setLIntegral_mono measurable_const h1
        _ = 4 * volume K * ENNReal.ofReal (Real.exp (-(a * ‖y‖ ^ 2))) := by
            rw [setLIntegral_const, ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat]
            ring
        _ ≤ _ := mul_le_mul' (le_add_self) le_rfl
  set w : E4 → ℝ≥0∞ := fun y => ENNReal.ofReal (C' * (1 + ‖y‖) ^ k) with hw
  have hwm : Measurable w :=
    (measurable_const.mul ((measurable_const.add measurable_norm).pow_const k)).ennreal_ofReal
  have hpm : ∀ t : ℝ, Measurable fun q : (E4 × ℝ) × E4 =>
      ENNReal.ofReal (heatKernelBM 4 (t - q.1.2) q.1.1 q.2) := fun t =>
    (heatSemi_kernel_meas.comp ((measurable_const.sub
      (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal
  have h1 : ∀ x, v T x ≤ ∫⁻ r in Set.Ioo 0 T, ∫⁻ y,
      ENNReal.ofReal (heatKernelBM 4 (T - r) x y) * w y ∂μ := by
    intro x
    rw [hv.2 T x]
    refine lintegral_mono fun r => lintegral_mono fun y => mul_le_mul' le_rfl ?_
    unfold srcVal
    split_ifs
    · exact zero_le
    · refine ENNReal.ofReal_le_ofReal ((hC y _ ENNReal.toReal_nonneg).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h2 : ∫⁻ x in K, (∫⁻ r in Set.Ioo 0 T, ∫⁻ y,
        ENNReal.ofReal (heatKernelBM 4 (T - r) x y) * w y ∂μ)
      = ∫⁻ r in Set.Ioo 0 T, ∫⁻ y, w y *
        (∫⁻ x in K, ENNReal.ofReal (heatKernelBM 4 (T - r) x y)) ∂μ := by
    have hA : Measurable fun q : (E4 × ℝ) × E4 =>
        ENNReal.ofReal (heatKernelBM 4 (T - q.1.2) q.1.1 q.2) * w q.2 :=
      (hpm T).mul (hwm.comp measurable_snd)
    have hB : Measurable fun q : E4 × ℝ => ∫⁻ y,
        ENNReal.ofReal (heatKernelBM 4 (T - q.2) q.1 y) * w y ∂μ :=
      hA.lintegral_prod_right'
    rw [lintegral_lintegral_swap hB.aemeasurable]
    refine lintegral_congr fun r => ?_
    have hC1 : Measurable fun q : E4 × E4 =>
        ENNReal.ofReal (heatKernelBM 4 (T - r) q.1 q.2) * w q.2 :=
      hA.comp (f := fun q : E4 × E4 => ((q.1, r), q.2))
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    rw [lintegral_lintegral_swap hC1.aemeasurable]
    refine lintegral_congr fun y => ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  have h3 : ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ k * Real.exp (-(a * ‖y‖ ^ 2))) ∂μ < ∞ :=
    R06_removeBarrier_h01_gauss hgrow k ha0
  set I : ℝ≥0∞ := ∫⁻ y, w y * (c1 * ENNReal.ofReal (Real.exp (-(a * ‖y‖ ^ 2)))) ∂μ with hI
  have hItop : I < ∞ := by
    have h4 : ∀ y : E4, w y * (c1 * ENNReal.ofReal (Real.exp (-(a * ‖y‖ ^ 2))))
        ≤ c1 * ENNReal.ofReal (C' * 2 ^ k)
          * ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ k * Real.exp (-(a * ‖y‖ ^ 2))) := by
      intro y
      have h5 : (1 + ‖y‖) ^ k ≤ 2 ^ k * (1 + ‖y‖ ^ 2) ^ k := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ k
        nlinarith [sq_nonneg (‖y‖ - 1)]
      have h6 : w y ≤ ENNReal.ofReal (C' * 2 ^ k) * ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ k) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h5 hC'0)
      rw [ENNReal.ofReal_mul (p := (1 + ‖y‖ ^ 2) ^ k) (by positivity)]
      refine (mul_le_mul' h6 le_rfl).trans_eq ?_
      ring
    refine lt_of_le_of_lt (lintegral_mono h4) ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hc1top ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hc1top.lt_top ENNReal.ofReal_lt_top) h3
  refine lt_of_le_of_lt (lintegral_mono h1) ?_
  rw [h2]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => I) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    refine lintegral_mono fun y => mul_le_mul' le_rfl (hker _ ?_ ?_ y)
    · linarith [hr.2]
    · linarith [hr.1]
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top hItop measure_Ioo_lt_top

/-! ### The theorem -/

theorem R06_removeBarrier_holds (h7 : W07_walkmax) (h9 : W09_walkcut)
    (h12 : S12_pinnedGrowthLattice) (h13 : S13_pinnedGrowth) (h3 : H03_comparison)
    (h1 : H01_finitePoints) (hR4 : R04_finite) (hE12 : E12_evolutionLimit)
    (hC26 : C26_chargeLimit) : R06_removeBarrier := by
  intro χ hχ J Jlim hJ hPE Ω _ P _ Nk h Fl X F Xlim D hC A v hv T hT
  have hcp := hC.coupling
  obtain ⟨Ji, -, hJit⟩ := hR4 χ hχ J Jlim hJ
    (hE12 χ hχ J Jlim hJ (hC26 χ hχ J Jlim hJ))
  have hJnn : ∀ z, 0 ≤ Jlim z := fun z =>
    ge_of_tendsto ((hJ.lim_uniform |z|).tendsto_at (x := z) (abs_le.1 le_rfl))
      (Eventually.of_forall fun k => hJ.nonneg _ Nat.one_le_two_pow z)
  have hJle : ∀ z, Jlim z ≤ Ji := fun z => hJ.lim_monotone.ge_of_tendsto hJit z
  -- the facts that hold for almost every `ω`
  have hae : ∀ᵐ ω ∂P, (∀ b : ℕ, GoodMeasure (D (b + 1) ω)) ∧
      (∀ b : ℕ, D (b + 1) ω ≤ D (b + 1 + 1) ω) ∧
      (∀ b : ℕ, Solves (D (b + 1) ω) (cutSource Jlim ((b + 1 : ℕ) : ℝ) A fun x => F x ω)
        (v (b + 1) ω)) ∧
      (∀ b : ℕ, IsSource (cutSource Jlim ((b + 1 : ℕ) : ℝ) A fun x => F x ω)) := by
    have hsol : ∀ᵐ ω ∂P, ∀ b : ℕ, Solves (D (b + 1) ω)
        (cutSource Jlim ((b + 1 : ℕ) : ℝ) A fun x => F x ω) (v (b + 1) ω) :=
      ae_all_iff.2 fun b => (hv (b + 1) (by omega)).2
    filter_upwards [hC.good, hC.mono, hsol, h13 χ hχ Ω P X F hcp.input] with ω hg hm hs hF
    obtain ⟨Cf, hCf⟩ := hF
    exact ⟨fun b => hg _ (by omega), fun b => hm _ _ (by omega) (by omega), hs,
      fun b => R06_removeBarrier_source Jlim hJ.lim_continuous hJ.lim_monotone hJnn Ji hJle
        _ _ _ (hcp.input.pinned.continuous ω) Cf hCf⟩
  have hmono : ∀ᵐ ω ∂P, ∀ᵐ x : E4, ∀ t, Monotone fun b => v (b + 1) ω t x := by
    filter_upwards [hae] with ω hω
    obtain ⟨hg, hm, hs, hsrc⟩ := hω
    have hfp : ∀ᵐ x : E4, ∀ b : ℕ, FinitePot (D (b + 1 + 1) ω) x :=
      ae_all_iff.2 fun b => (h1 _ (hg (b + 1))).1
    filter_upwards [hfp] with x hx t
    refine monotone_nat_of_le_succ fun b => ?_
    have h4 := h3 (D (b + 1) ω) (D (b + 1 + 1) ω) (hg b) (hg (b + 1)) (hm b) _ _
      (hsrc b) (hsrc (b + 1)) 0 le_rfl (fun y w _ => by
        rw [add_zero]
        unfold cutSource
        refine mul_le_mul_of_nonneg_left (hJ.lim_monotone ?_) (Real.exp_nonneg _)
        push_cast
        linarith) t _ _ ((solves_iff_upTo _ _ _).1 (hs b) t)
      ((solves_iff_upTo _ _ _).1 (hs (b + 1)) t) t le_rfl x (hx b)
    simpa using h4
  have hvm : ∀ b : ℕ, Measurable fun q : Ω × E4 => v (b + 1) q.1 T q.2 := fun b =>
    ((hv (b + 1) (by omega)).1).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  set W : Ω → E4 → ℝ≥0∞ := fun ω x => ⨆ b : ℕ, v (b + 1) ω T x with hW
  have hWm : Measurable fun q : Ω × E4 => W q.1 q.2 := Measurable.iSup hvm
  have hvx : ∀ (b : ℕ) (ω : Ω), Measurable fun x => v (b + 1) ω T x := fun b ω =>
    (hvm b).comp measurable_prodMk_left
  have hloc : ∀ᵐ ω ∂P, ∀ b : ℕ, ∀ K : Set E4, IsCompact K →
      ∫⁻ x in K, v (b + 1) ω T x < ∞ := by
    filter_upwards [hae] with ω hω b K hK
    obtain ⟨hg, -, hs, hsrc⟩ := hω
    exact R06_removeBarrier_loc _ (hg b) _ (hsrc b) _ (hs b) T hT K hK
  -- the pairings of the lattice values
  have hN1 : ∀ k, 1 ≤ Nk k := hcp.one_le
  set VN : ℕ → Ω → Z4 → ℝ := fun k ω => VNA χ (Nk k) A (h k) (Fl k) ω ⌊T * Nk k ^ 2⌋₊ with hVN
  set Vb : ℕ → ℕ → Ω → Z4 → ℝ := fun b k ω =>
    R06_removeBarrier_vb χ (Nk k) A ((b + 1 : ℕ) : ℝ) (h k) (Fl k) ω ⌊T * Nk k ^ 2⌋₊ with hVb
  have hVNm : ∀ k y, Measurable fun ω => VN k ω y := fun k y =>
    R06_removeBarrier_vna_meas (hcp.lattice k) _ _ y
  have hVbm : ∀ b k y, Measurable fun ω => Vb b k ω y := fun b k y =>
    R06_removeBarrier_vb_meas (hcp.lattice k) _ _ _ y
  have hL1 : ∀ b : ℕ, ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → TendstoL1 P
      (fun k ω => latticePairing (Nk k) (Vb b k ω) φ)
      (fun ω => ∫ x, (v (b + 1) ω T x).toReal * φ x) := fun b φ hφ =>
    hPE Ω P Nk h Fl X F Xlim D hC A v hv T hT (b + 1) (by omega) φ hφ
  -- the limit is integrable on balls
  have hball : ∀ r : ℝ, 0 ≤ r → ∃ Cb : ℝ≥0∞, Cb ≠ ∞ ∧
      ∫⁻ ω, (∫⁻ x in Metric.closedBall (0 : E4) r, W ω x) ∂P ≤ Cb := by
    intro r hr
    let φ : ContDiffBump (0 : E4) := ⟨r + 1, r + 2, by linarith, by linarith⟩
    have hφc : Continuous (φ : E4 → ℝ) := φ.continuous
    have hφs : HasCompactSupport (φ : E4 → ℝ) := φ.hasCompactSupport
    have hφt : IsTestFn Set.univ (φ : E4 → ℝ) := ⟨φ.contDiff, hφs, Set.subset_univ _⟩
    obtain ⟨K, -, hK, -⟩ := R06_removeBarrier_main h7 h9 h12 χ hχ A T hT (r + 4) (by linarith)
    set Cb : ℝ≥0∞ := ENNReal.ofReal K * ∫⁻ z, ‖(φ : E4 → ℝ) z‖ₑ with hCb
    have hCbtop : Cb ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hφc.integrable_of_hasCompactSupport hφs).hasFiniteIntegral.ne
    have hb : ∀ b : ℕ, ∫⁻ ω, (∫⁻ x in Metric.closedBall (0 : E4) r, v (b + 1) ω T x) ∂P
        ≤ Cb := by
      intro b
      have hT1 := hL1 b φ hφt
      set g : Ω → ℝ := fun ω => ∫ x, (v (b + 1) ω T x).toReal * φ x with hg
      have h2 : ∫⁻ ω, ‖g ω‖ₑ ∂P ≤ Cb := by
        have h3 : ∀ᶠ k in atTop, ∫⁻ ω, ‖g ω‖ₑ ∂P ≤ Cb +
            eLpNorm (fun ω => latticePairing (Nk k) (Vb b k ω) φ - g ω) 1 P := by
          filter_upwards [hcp.large.eventually hK] with k hk
          have hfm : StronglyMeasurable fun ω => latticePairing (Nk k) (Vb b k ω) φ :=
            R06_removeBarrier_pair_meas _ _ (hVbm b k) _ hφc
          have hdm : AEStronglyMeasurable
              (fun ω => latticePairing (Nk k) (Vb b k ω) φ - g ω) P :=
            hfm.aestronglyMeasurable.sub hT1.2.1.aestronglyMeasurable
          have h4 : ∫⁻ ω, ‖latticePairing (Nk k) (Vb b k ω) φ‖ₑ ∂P ≤ Cb := by
            have h5 := R06_removeBarrier_pair_le P (Nk k) (hN1 k) (Vb b k) (fun _ _ => 0)
              (hVbm b k) (fun _ => measurable_const) φ hφc hφs (ENNReal.ofReal K)
              (fun z hz => by
                have hzr : ‖z‖ ≤ r + 2 := by
                  have h6 : z ∈ Function.support (φ : E4 → ℝ) := hz
                  rw [φ.support_eq, Metric.mem_ball, dist_zero_right] at h6
                  exact h6.le
                have hx : ‖toE (cell (Nk k) z)‖ ≤ (r + 4) * Nk k := by
                  refine (R06_removeBarrier_cell_norm (hN1 k) z).trans ?_
                  rw [mul_comm]
                  exact mul_le_mul_of_nonneg_right (by linarith)
                    (zero_le_one.trans (hN1 k))
                refine le_trans (lintegral_mono fun ω => ?_)
                  (hk Ω P (h k) (Fl k) (hcp.lattice k) _ hx)
                rw [sub_zero]
                have h7' := R06_removeBarrier_vb_le χ (Nk k) A ((b + 1 : ℕ) : ℝ) (h k) (Fl k)
                  ω ⌊T * Nk k ^ 2⌋₊ (cell (Nk k) z)
                rw [hVb, Real.enorm_of_nonneg h7'.1,
                  Real.enorm_of_nonneg (h7'.1.trans h7'.2)]
                exact ENNReal.ofReal_le_ofReal h7'.2)
            have h0 : latticePairing (Nk k) (fun _ : Z4 => (0 : ℝ)) φ = 0 := by
              simp [latticePairing, embed]
            simpa only [h0, sub_zero] using h5
          rw [eLpNorm_one_eq_lintegral_enorm hdm]
          refine le_trans (lintegral_mono (g := fun ω => ‖latticePairing (Nk k) (Vb b k ω) φ‖ₑ
            + ‖latticePairing (Nk k) (Vb b k ω) φ - g ω‖ₑ) fun ω => ?_) ?_
          · have h8 := enorm_sub_le (a := latticePairing (Nk k) (Vb b k ω) φ)
              (b := latticePairing (Nk k) (Vb b k ω) φ - g ω)
            rwa [sub_sub_cancel] at h8
          · rw [lintegral_add_left hfm.enorm]
            exact add_le_add h4 le_rfl
        have h9' : Tendsto (fun k => Cb +
            eLpNorm (fun ω => latticePairing (Nk k) (Vb b k ω) φ - g ω) 1 P) atTop (𝓝 Cb) := by
          simpa using (tendsto_const_nhds (x := Cb)).add hT1.2.2
        exact ge_of_tendsto h9' h3
      refine le_trans (lintegral_mono_ae ?_) h2
      filter_upwards [hloc] with ω hω
      have hvf : ∀ K : Set E4, IsCompact K →
          Integrable (fun x => (v (b + 1) ω T x).toReal) (volume.restrict K) := fun K hK' =>
        integrable_toReal_of_lintegral_ne_top (hvx b ω).aemeasurable (hω b K hK').ne
      have hint : Integrable (fun x => (v (b + 1) ω T x).toReal * φ x) := by
        have hsup : Function.support (fun x => (v (b + 1) ω T x).toReal * φ x)
            ⊆ Metric.closedBall 0 (r + 2) := by
          intro x hx
          have h1' : x ∈ Function.support (φ : E4 → ℝ) := right_ne_zero_of_mul hx
          rw [φ.support_eq] at h1'
          exact Metric.ball_subset_closedBall h1'
        refine (integrableOn_iff_integrable_of_support_subset hsup).1 ?_
        refine Integrable.mono' (hvf _ (isCompact_closedBall _ _))
          (((hvx b ω).ennreal_toReal.mul hφc.measurable).aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          Real.norm_of_nonneg φ.nonneg]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg φ.le_one
      have hfin : ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : E4) r)),
          v (b + 1) ω T x < ∞ :=
        ae_lt_top (hvx b ω) (hω b _ (isCompact_closedBall _ _)).ne
      have h1' : ∫⁻ x in Metric.closedBall (0 : E4) r, v (b + 1) ω T x
          = ∫⁻ x in Metric.closedBall (0 : E4) r,
              ENNReal.ofReal ((v (b + 1) ω T x).toReal * φ x) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfin, ae_restrict_mem measurableSet_closedBall] with x hx hxr
        have hone : (φ : E4 → ℝ) x = 1 :=
          φ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
            (show r ≤ r + 1 by linarith) hxr)
        rw [hone, mul_one, ENNReal.ofReal_toReal hx.ne]
      have hnn : 0 ≤ᵐ[volume] fun x => (v (b + 1) ω T x).toReal * φ x :=
        Eventually.of_forall fun x => mul_nonneg ENNReal.toReal_nonneg φ.nonneg
      rw [h1']
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        Real.enorm_of_nonneg (integral_nonneg_of_ae hnn)]
    refine ⟨Cb, hCbtop, ?_⟩
    have h1' : ∀ᵐ ω ∂P, ∫⁻ x in Metric.closedBall (0 : E4) r, W ω x
        = ⨆ b : ℕ, ∫⁻ x in Metric.closedBall (0 : E4) r, v (b + 1) ω T x := by
      filter_upwards [hmono] with ω hω
      refine lintegral_iSup' (fun b => (hvx b ω).aemeasurable) ?_
      filter_upwards [ae_restrict_of_ae hω] with x hx
      exact hx T
    rw [lintegral_congr_ae h1', lintegral_iSup' (fun b =>
      ((hvm b).lintegral_prod_right').aemeasurable)]
    · exact iSup_le hb
    · filter_upwards [hmono] with ω hω
      refine fun b b' hbb => lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae hω] with x hx
      exact hx T hbb
  refine ⟨hmono, fun K hK => ?_, fun φ hφ => ?_⟩
  · obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨Cb, hCb, h2⟩ := hball (max ρ 0) (le_max_right _ _)
    refine ⟨Cb, hCb, le_trans (lintegral_mono fun ω => ?_) h2⟩
    exact lintegral_mono_set (hρ.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  have hφc : Continuous φ := hφ.1.continuous
  have hφs : HasCompactSupport φ := hφ.2.1
  obtain ⟨r0, hr0⟩ := hφs.isCompact.isBounded.subset_closedBall 0
  set r := max r0 0 with hr
  have hr00 : 0 ≤ r := le_max_right _ _
  have hsupp : ∀ z, φ z ≠ 0 → z ∈ Metric.closedBall (0 : E4) r := fun z hz =>
    Metric.closedBall_subset_closedBall (le_max_left _ _) (hr0 (subset_tsupport φ hz))
  obtain ⟨Mφ, hMφ⟩ := hφs.exists_bound_of_continuous hφc
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  obtain ⟨K, hK0, hK, hdiff⟩ :=
    R06_removeBarrier_main h7 h9 h12 χ hχ A T hT (r + 2) (by linarith)
  obtain ⟨Cb, hCb, hW1⟩ := hball r hr00
  set Kc : Set E4 := Metric.closedBall (0 : E4) r with hKc
  set ν : Measure (Ω × E4) := P.prod (volume.restrict Kc) with hν
  have hfinKc : IsFiniteMeasure (volume.restrict Kc) :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall _ _).measure_lt_top.ne
  have hWint : ∫⁻ q, W q.1 q.2 ∂ν ≠ ∞ := by
    rw [hν, lintegral_prod _ hWm.aemeasurable]
    exact ne_top_of_le_ne_top hCb hW1
  have hmonoν : ∀ᵐ q ∂ν, Monotone fun b => v (b + 1) q.1 T q.2 := by
    have hms : MeasurableSet {q : Ω × E4 | Monotone fun b => v (b + 1) q.1 T q.2} := by
      have e : {q : Ω × E4 | Monotone fun b => v (b + 1) q.1 T q.2}
          = ⋂ b : ℕ, {q | v (b + 1) q.1 T q.2 ≤ v (b + 1 + 1) q.1 T q.2} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h b => h (Nat.le_succ b), fun h => monotone_nat_of_le_succ h⟩
      rw [e]
      exact MeasurableSet.iInter fun b => measurableSet_le (hvm b) (hvm (b + 1))
    rw [hν, Measure.ae_prod_iff_ae_ae hms]
    filter_upwards [hmono] with ω hω
    filter_upwards [ae_restrict_of_ae hω] with x hx
    exact hx T
  have hWae : ∀ᵐ q ∂ν, W q.1 q.2 < ∞ := ae_lt_top hWm hWint
  have hδ : Tendsto (fun b : ℕ => ∫⁻ q, (W q.1 q.2 - v (b + 1) q.1 T q.2) ∂ν)
      atTop (𝓝 0) := by
    have h2 := tendsto_lintegral_of_dominated_convergence'
      (μ := ν) (F := fun b q => W q.1 q.2 - v (b + 1) q.1 T q.2) (f := fun _ => 0)
      (fun q => W q.1 q.2) (fun b => (hWm.sub (hvm b)).aemeasurable)
      (fun b => Eventually.of_forall fun q => tsub_le_self) hWint (by
        filter_upwards [hmonoν, hWae] with q hq hqW
        have h3 : Tendsto (fun b => v (b + 1) q.1 T q.2) atTop (𝓝 (W q.1 q.2)) :=
          tendsto_atTop_iSup hq
        have h4 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := W q.1 q.2)) h3
          (Or.inl hqW.ne)
        rwa [tsub_self] at h4)
    simpa using h2
  set g : Ω → ℝ := fun ω => ∫ x, (W ω x).toReal * φ x with hg
  have hgm : StronglyMeasurable g :=
    (hWm.ennreal_toReal.mul (hφc.measurable.comp measurable_snd)).stronglyMeasurable
      |>.integral_prod_right'
  have hres : ∀ u : E4 → ℝ, ∫ x, u x * φ x = ∫ x in Kc, u x * φ x := fun u =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have : φ x = 0 := by
        by_contra h0
        exact hx (hsupp x h0)
      rw [this, mul_zero]).symm
  have hφb : ∀ x, ‖φ x‖ ≤ Mφ := hMφ
  have hgint : Integrable g P := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    have h2 : ∀ ω, ‖g ω‖ₑ ≤ ENNReal.ofReal Mφ * ∫⁻ x in Kc, W ω x := by
      intro ω
      simp only [hg]
      rw [hres]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      rw [enorm_mul, mul_comm]
      refine mul_le_mul' ?_ ?_
      · rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hφb x)
      · rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
    refine lt_of_le_of_lt (lintegral_mono h2) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt hW1 hCb.lt_top)
  have hfm : ∀ k, StronglyMeasurable fun ω => latticePairing (Nk k) (VN k ω) φ := fun k =>
    R06_removeBarrier_pair_meas _ _ (hVNm k) _ hφc
  have hfint : ∀ k, Integrable (fun ω => latticePairing (Nk k) (VN k ω) φ) P := by
    intro k
    refine ⟨(hfm k).aestronglyMeasurable, ?_⟩
    set S : Finset Z4 := Fintype.piFinset fun _ : Fin 4 =>
      Finset.Icc (-(⌈Nk k * (r + 2)⌉₊ : ℤ)) ⌈Nk k * (r + 2)⌉₊ with hS
    set c : ℝ≥0∞ := ∑ y ∈ S, ∫⁻ ω, ‖VN k ω y‖ₑ ∂P with hc
    have hctop : c ≠ ∞ := ENNReal.sum_ne_top.2 fun y _ =>
      (R06_removeBarrier_vna_int (hcp.lattice k) _ _ y).hasFiniteIntegral.ne
    have h2 := R06_removeBarrier_pair_le P (Nk k) (hN1 k) (VN k) (fun _ _ => 0)
      (hVNm k) (fun _ => measurable_const) φ hφc hφs c (fun z hz => by
        have hzr : ‖z‖ ≤ r := by simpa [hKc] using hsupp z hz
        have hmem : cell (Nk k) z ∈ S := by
          rw [hS, Fintype.mem_piFinset]
          intro i
          have h3 : |((cell (Nk k) z i : ℤ) : ℝ)| ≤ (⌈Nk k * (r + 2)⌉₊ : ℝ) := by
            refine (R06_removeBarrier_coord _ i).trans
              ((R06_removeBarrier_cell_norm (hN1 k) z).trans
                (le_trans ?_ (Nat.le_ceil _)))
            exact mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans (hN1 k))
          have h4 : |cell (Nk k) z i| ≤ (⌈Nk k * (r + 2)⌉₊ : ℤ) := by exact_mod_cast h3
          rw [Finset.mem_Icc]
          exact abs_le.1 h4
        simp only [sub_zero]
        exact Finset.single_le_sum (f := fun y => ∫⁻ ω, ‖VN k ω y‖ₑ ∂P)
          (fun _ _ => zero_le) hmem)
    have h0 : latticePairing (Nk k) (fun _ : Z4 => (0 : ℝ)) φ = 0 := by
      simp [latticePairing, embed]
    simp only [h0, sub_zero] at h2
    exact lt_of_le_of_lt h2 (ENNReal.mul_lt_top hctop.lt_top
      (hφc.integrable_of_hasCompactSupport hφs).hasFiniteIntegral)
  refine ⟨hfint, hgint, ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  have h3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' (by norm_num)).ne'
  have h3t : ε / 3 ≠ ∞ := ENNReal.div_ne_top hεt (by norm_num)
  set Iφ : ℝ≥0∞ := ∫⁻ z, ‖φ z‖ₑ with hIφ
  have hIφt : Iφ ≠ ∞ := (hφc.integrable_of_hasCompactSupport hφs).hasFiniteIntegral.ne
  -- the choice of the barrier
  have h4 : ∃ ε1 : ℝ, 0 < ε1 ∧ ENNReal.ofReal ε1 * Iφ ≤ ε / 3 := by
    have h5 : Tendsto (fun t : ℝ => ENNReal.ofReal t * Iφ) (𝓝[>] 0) (𝓝 0) := by
      have h6 : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
        simpa using (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
          nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const h6 (Or.inr hIφt)
    obtain ⟨t, ht1, ht2⟩ :=
      ((h5.eventually (gt_mem_nhds (pos_iff_ne_zero.2 h3))).and self_mem_nhdsWithin).exists
    exact ⟨t, ht2, ht1.le⟩
  obtain ⟨ε1, hε1, hε1'⟩ := h4
  obtain ⟨b0, hb0⟩ := hdiff ε1 hε1
  have h5 : ∀ᶠ b : ℕ in atTop, ENNReal.ofReal Mφ *
      (∫⁻ q, (W q.1 q.2 - v (b + 1) q.1 T q.2) ∂ν) ≤ ε / 3 := by
    have h6 := ENNReal.Tendsto.const_mul hδ (Or.inr (ENNReal.ofReal_ne_top (r := Mφ)))
    rw [mul_zero] at h6
    exact (h6.eventually (gt_mem_nhds (pos_iff_ne_zero.2 h3))).mono fun _ h => h.le
  obtain ⟨b, hbν, hbb⟩ := (h5.and (eventually_ge_atTop ⌈b0⌉₊)).exists
  have hbb0 : b0 ≤ ((b + 1 : ℕ) : ℝ) := by
    refine (Nat.le_ceil b0).trans ?_
    exact_mod_cast Nat.le_succ_of_le hbb
  set gb : Ω → ℝ := fun ω => ∫ x, (v (b + 1) ω T x).toReal * φ x with hgb
  have hTb := hL1 b φ hφ
  -- the third difference
  have hthird : ∫⁻ ω, ‖gb ω - g ω‖ₑ ∂P ≤ ε / 3 := by
    refine le_trans ?_ hbν
    rw [hν, lintegral_prod (fun q : Ω × E4 => W q.1 q.2 - v (b + 1) q.1 T q.2)
      (hWm.sub (hvm b)).aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hWω : ∀ᵐ ω ∂P, ∫⁻ x in Kc, W ω x < ∞ :=
      ae_lt_top hWm.lintegral_prod_right' (ne_top_of_le_ne_top hCb hW1)
    refine lintegral_mono_ae ?_
    filter_upwards [hWω, hmono] with ω hω hωm
    have hWx : Measurable fun x => W ω x := hWm.comp measurable_prodMk_left
    have hle : ∀ x, v (b + 1) ω T x ≤ W ω x := fun x =>
      le_iSup (fun b => v (b + 1) ω T x) b
    have hvfin : ∫⁻ x in Kc, v (b + 1) ω T x ≠ ∞ :=
      (lt_of_le_of_lt (lintegral_mono hle) hω).ne
    have hint : ∀ u : E4 → ℝ≥0∞, Measurable u → ∫⁻ x in Kc, u x ≠ ∞ →
        Integrable (fun x => (u x).toReal * φ x) (volume.restrict Kc) := by
      intro u hu hfin
      refine Integrable.mono' ((integrable_toReal_of_lintegral_ne_top hu.aemeasurable
        hfin).const_mul Mφ) (hu.ennreal_toReal.mul hφc.measurable).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hφb x) ENNReal.toReal_nonneg
    simp only [hgb, hg]
    rw [hres, hres, ← integral_sub (hint _ (hvx b ω) hvfin) (hint _ hWx hω.ne)]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_lt_top hWx hω.ne] with x hx
    have hvx' : v (b + 1) ω T x ≠ ∞ := ((hle x).trans_lt hx).ne
    rw [← sub_mul, enorm_mul, mul_comm]
    refine mul_le_mul' ?_ (le_of_eq ?_)
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hφb x)
    · have h7' := ENNReal.toReal_mono hx.ne (hle x)
      rw [← enorm_neg, neg_sub, Real.enorm_of_nonneg (sub_nonneg.2 h7'),
        ← ENNReal.toReal_sub_of_le (hle x) hx.ne,
        ENNReal.ofReal_toReal (ENNReal.sub_ne_top hx.ne)]
  -- the two others
  have hsecond : ∀ᶠ k in atTop,
      eLpNorm (fun ω => latticePairing (Nk k) (Vb b k ω) φ - gb ω) 1 P < ε / 3 :=
    hTb.2.2.eventually (gt_mem_nhds (pos_iff_ne_zero.2 h3))
  filter_upwards [hsecond, hcp.large.eventually (hb0 _ hbb0)] with k hk2 hk1
  have hfbm : StronglyMeasurable fun ω => latticePairing (Nk k) (Vb b k ω) φ :=
    R06_removeBarrier_pair_meas _ _ (hVbm b k) _ hφc
  have hfirst : ∫⁻ ω, ‖latticePairing (Nk k) (VN k ω) φ
      - latticePairing (Nk k) (Vb b k ω) φ‖ₑ ∂P ≤ ε / 3 := by
    refine le_trans (R06_removeBarrier_pair_le P (Nk k) (hN1 k) (VN k) (Vb b k)
      (hVNm k) (hVbm b k) φ hφc hφs (ENNReal.ofReal ε1) (fun z hz => ?_)) hε1'
    have hzr : ‖z‖ ≤ r := by simpa [hKc] using hsupp z hz
    have hx : ‖toE (cell (Nk k) z)‖ ≤ (r + 2) * Nk k := by
      refine (R06_removeBarrier_cell_norm (hN1 k) z).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (hN1 k))
    exact hk1 Ω P (h k) (Fl k) (hcp.lattice k) _ hx
  have hdm : AEStronglyMeasurable (fun ω => latticePairing (Nk k) (VN k ω) φ - g ω) P :=
    (hfm k).aestronglyMeasurable.sub hgm.aestronglyMeasurable
  have hdm2 : AEStronglyMeasurable (fun ω => latticePairing (Nk k) (Vb b k ω) φ - gb ω) P :=
    hfbm.aestronglyMeasurable.sub hTb.2.1.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm hdm2] at hk2
  rw [eLpNorm_one_eq_lintegral_enorm hdm]
  have htri : ∀ ω, ‖latticePairing (Nk k) (VN k ω) φ - g ω‖ₑ
      ≤ ‖latticePairing (Nk k) (VN k ω) φ - latticePairing (Nk k) (Vb b k ω) φ‖ₑ
        + ‖latticePairing (Nk k) (Vb b k ω) φ - gb ω‖ₑ + ‖gb ω - g ω‖ₑ := by
    intro ω
    have e : latticePairing (Nk k) (VN k ω) φ - g ω
        = (latticePairing (Nk k) (VN k ω) φ - latticePairing (Nk k) (Vb b k ω) φ)
          + (latticePairing (Nk k) (Vb b k ω) φ - gb ω) + (gb ω - g ω) := by ring
    rw [e]
    exact (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)
  refine (lintegral_mono htri).trans ?_
  have hm1 : Measurable fun ω => ‖latticePairing (Nk k) (VN k ω) φ
      - latticePairing (Nk k) (Vb b k ω) φ‖ₑ := ((hfm k).sub hfbm).enorm
  have hgbm : AEStronglyMeasurable gb P := hTb.2.1.aestronglyMeasurable
  have hm3 : AEMeasurable (fun ω => ‖gb ω - g ω‖ₑ) P :=
    (hgbm.sub hgm.aestronglyMeasurable).enorm
  rw [lintegral_add_right' _ hm3, lintegral_add_left hm1]
  refine (add_le_add (add_le_add hfirst hk2.le) hthird).trans (le_of_eq ?_)
  exact ENNReal.add_thirds ε


end D4
