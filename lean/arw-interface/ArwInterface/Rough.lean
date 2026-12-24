/-
The limit process is almost surely nowhere `1/2`-Hoelder: proof of `LimitRough`.

The integral of the bridge and the pinning term are Lipschitz, so it is enough that
`x ↦ W₁ (x² / 2 - x³ / 3)` is not `1/2`-Hoelder on any fixed interval `[p, q] ⊆ (0, 1)`. Its
increments over `m` equal pieces are independent Gaussians of variance at least a constant times the
length of a piece, so the chance that all of them obey the bound is at most `θ ^ m` with `θ < 1`.
-/
import ArwInterface.Limit

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal unitInterval Topology

namespace ArwInterface

/-- The time change as a function on the whole line. -/
noncomputable def clockR (s : ℝ) : ℝ≥0 := (s ^ 2 / 2 - s ^ 3 / 3).toNNReal

private lemma coe_clockR {s : ℝ} (h1 : s ≤ 1) :
    (clockR s : ℝ) = s ^ 2 / 2 - s ^ 3 / 3 := by
  refine Real.coe_toNNReal _ ?_
  nlinarith [mul_nonneg (sq_nonneg s) (by linarith : (0 : ℝ) ≤ 3 - 2 * s)]

/-- The time change grows at rate at least `p (1 - q)` on `[p, q]`. -/
private lemma clockGap {p q x y : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hx : p ≤ x) (hxy : x ≤ y)
    (hy : y ≤ q) :
    p * (1 - q) * (y - x) ≤ (y ^ 2 / 2 - y ^ 3 / 3) - (x ^ 2 / 2 - x ^ 3 / 3) := by
  have key : ∀ t : ℝ, p ≤ t → t ≤ q → p * (1 - q) ≤ t * (1 - t) := fun t h1 h2 =>
    mul_le_mul h1 (by linarith) (by linarith) (by linarith)
  have hx' := key x hx (hxy.trans hy)
  have hy' := key y (hx.trans hxy) hy
  have hm := key ((x + y) / 2) (by linarith) (by linarith)
  have simpson : (y ^ 2 / 2 - y ^ 3 / 3) - (x ^ 2 / 2 - x ^ 3 / 3) =
      (y - x) * ((x * (1 - x) + 4 * ((x + y) / 2 * (1 - (x + y) / 2)) + y * (1 - y)) / 6) := by
    ring
  rw [simpson, mul_comm (p * (1 - q))]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- A centred Gaussian of variance at least `κ h` is in `[-K √h, K √h]` with probability at most
that of a standard Gaussian being in `[-K / √κ, K / √κ]`. -/
private lemma smallBall {κ h K : ℝ} (hκ : 0 < κ) (hh : 0 < h) {v : ℝ≥0} (hv : κ * h ≤ v) :
    gaussianReal 0 v {z | |z| ≤ K * √h} ≤ gaussianReal 0 1 {z | |z| ≤ K / √κ} := by
  have hmap : (gaussianReal 0 1).map (√(v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.sq_sqrt v.coe_nonneg]
  rw [← hmap, Measure.map_apply (by fun_prop)
    (measurableSet_le (by fun_prop) measurable_const)]
  refine measure_mono fun z (hz : |√(v : ℝ) * z| ≤ K * √h) => ?_
  show |z| ≤ K / √κ
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hz
  have h1 : √κ * √h * |z| ≤ K * √h := by
    rw [← Real.sqrt_mul hκ.le]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hv) (abs_nonneg z)).trans hz
  rw [le_div_iff₀ (Real.sqrt_pos.2 hκ)]
  refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 hh)
  linarith [show |z| * √κ * √h = √κ * √h * |z| by ring]

private lemma ball_lt_one (R : ℝ) : gaussianReal 0 1 {z | |z| ≤ R} < 1 := by
  refine lt_of_le_of_ne prob_le_one fun h => ?_
  have hc := (prob_compl_eq_zero_iff
    (measurableSet_le (by fun_prop) measurable_const)).2 h
  have h0 : gaussianReal 0 1 (Ioi R) = 0 :=
    measure_mono_null (fun z (hz : R < z) =>
      show ¬ |z| ≤ R from not_le.2 (hz.trans_le (le_abs_self z))) hc
  have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h0
  simp at this

/-- On a fixed interval the time-changed motion does not obey a `1/2`-Hoelder bound with a fixed
constant. -/
private lemma clockHolder_null (D : Driver) {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (K : ℝ) :
    D.P {ω | ∀ x ∈ Icc p q, ∀ y ∈ Icc p q,
      |D.W₁ (clockR x) ω - D.W₁ (clockR y) ω| ≤ K * √|x - y|} = 0 := by
  set κ : ℝ := p * (1 - q) with hκdef
  have hκ : 0 < κ := mul_pos hp (by linarith)
  set θ : ℝ≥0∞ := gaussianReal 0 1 {z | |z| ≤ K / √κ}
  have hpow : ∀ m : ℕ, 0 < m → D.P {ω | ∀ x ∈ Icc p q, ∀ y ∈ Icc p q,
      |D.W₁ (clockR x) ω - D.W₁ (clockR y) ω| ≤ K * √|x - y|} ≤ θ ^ m := by
    intro m hm
    set h : ℝ := (q - p) / m with hhdef
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hh : 0 < h := div_pos (by linarith) hm'
    have hmh : (m : ℝ) * h = q - p := by rw [hhdef]; field_simp
    set x : ℕ → ℝ := fun i => p + (min i m : ℕ) * h with hxdef
    have hxI : ∀ i, x i ∈ Icc p q := by
      intro i
      have h1 : ((min i m : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_right i m
      have h2 : ((min i m : ℕ) : ℝ) * h ≤ m * h := mul_le_mul_of_nonneg_right h1 hh.le
      have h3 : (0 : ℝ) ≤ (min i m : ℕ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
      exact ⟨by simp only [hxdef]; linarith, by simp only [hxdef]; linarith⟩
    have hxmono : Monotone x := by
      intro i j hij
      have h1 : ((min i m : ℕ) : ℝ) ≤ (min j m : ℕ) := by
        exact_mod_cast min_le_min_right m hij
      have := mul_le_mul_of_nonneg_right h1 hh.le
      simp only [hxdef]; linarith
    have hcoe : ∀ i, (clockR (x i) : ℝ) = x i ^ 2 / 2 - x i ^ 3 / 3 := fun i =>
      coe_clockR ((hxI i).2.trans hq.le)
    have hgap : ∀ i j, i ≤ j → κ * (x j - x i) ≤ (clockR (x j) : ℝ) - clockR (x i) := by
      intro i j hij
      rw [hcoe, hcoe]
      exact clockGap hp.le hq.le (hxI i).1 (hxmono hij) (hxI j).2
    have htmono : Monotone fun i => clockR (x i) := by
      intro i j hij
      have h1 := hgap i j hij
      have h2 : 0 ≤ κ * (x j - x i) := mul_nonneg hκ.le (sub_nonneg.2 (hxmono hij))
      exact NNReal.coe_le_coe.1 (by linarith)
    set f : ℕ → D.Ω → ℝ := fun i ω => D.W₁ (clockR (x (i + 1))) ω - D.W₁ (clockR (x i)) ω
      with hfdef
    have hindep : iIndepFun f D.P :=
      D.brownian₁.toIsPreBrownianReal.hasIndepIncrements.nat htmono
    set S : Set ℝ := {z | |z| ≤ K * √h}
    have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
    have hstep : ∀ i ∈ Finset.range m, x (i + 1) - x i = h := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      simp only [hxdef, min_eq_left (Nat.succ_le_of_lt hi'), min_eq_left hi'.le]
      push_cast; ring
    have hsub : {ω | ∀ x ∈ Icc p q, ∀ y ∈ Icc p q,
        |D.W₁ (clockR x) ω - D.W₁ (clockR y) ω| ≤ K * √|x - y|} ⊆
          ⋂ i ∈ Finset.range m, f i ⁻¹' S := by
      intro ω hω
      refine mem_iInter₂.2 fun i hi => ?_
      have := hω _ (hxI (i + 1)) _ (hxI i)
      rwa [hstep i hi, abs_of_pos hh] at this
    have hone : ∀ i ∈ Finset.range m, D.P (f i ⁻¹' S) ≤ θ := by
      intro i hi
      have hlaw := D.brownian₁.toIsPreBrownianReal.hasLaw_sub (clockR (x (i + 1))) (clockR (x i))
      have hf : f i = D.W₁ (clockR (x (i + 1))) - D.W₁ (clockR (x i)) := rfl
      rw [← hf] at hlaw
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS, hlaw.map_eq]
      refine smallBall hκ hh ?_
      rw [coe_nndist, Real.dist_eq]
      have h1 := hgap i (i + 1) (Nat.le_succ i)
      rw [hstep i hi] at h1
      exact h1.trans (le_abs_self _)
    refine (measure_mono hsub).trans ?_
    rw [hindep.measure_inter_preimage_eq_mul (Finset.range m) (sets := fun _ => S) fun _ _ => hS]
    exact (Finset.prod_le_prod hone).trans_eq (by simp)
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ball_lt_one (K / √κ))) ?_)
  filter_upwards [eventually_gt_atTop 0] with m hm using hpow m hm

/-- **Almost surely the limit is `1/2`-Hoelder on no nontrivial interval.** -/
theorem limitRough : LimitRough := by
  intro D
  have hnull : ∀ᵐ ω ∂D.P, ∀ r : ℚ × ℚ × ℕ, (0 : ℝ) < r.1 → (r.1 : ℝ) < r.2.1 → (r.2.1 : ℝ) < 1 →
      ¬ ∀ x ∈ Icc (r.1 : ℝ) r.2.1, ∀ y ∈ Icc (r.1 : ℝ) r.2.1,
        |D.W₁ (clockR x) ω - D.W₁ (clockR y) ω| ≤ r.2.2 * √|x - y| := by
    refine ae_all_iff.2 fun r => ?_
    by_cases h : (0 : ℝ) < r.1 ∧ (r.1 : ℝ) < r.2.1 ∧ (r.2.1 : ℝ) < 1
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (clockHolder_null D h.1 h.2.1 h.2.2 r.2.2)] with ω hω _ _ _ using hω
    · exact Eventually.of_forall fun ω h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim
  filter_upwards [hnull] with ω hω a b hab C hC
  obtain ⟨p, hap, hpb⟩ := exists_rat_btwn (Subtype.coe_lt_coe.2 hab)
  obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
  have hp0 : (0 : ℝ) < p := lt_of_le_of_lt a.2.1 hap
  have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le hqb b.2.2
  have hbc : Continuous fun t : ℝ => D.bridge t ω := by
    unfold Driver.bridge
    exact ((D.continuous₂ ω).comp continuous_real_toNNReal).sub
      (continuous_id.mul continuous_const)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hbc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  set e : ℝ := D.W₁ (clockR 1) ω - ∫ t in (0 : ℝ)..1, D.bridge t ω with hedef
  have hlim : ∀ z : I, D.limit ω z = 2 * (D.W₁ (clockR z) ω
      - (∫ t in (0 : ℝ)..(z : ℝ), D.bridge t ω) - z * e) := by
    intro z
    simp [Driver.limit, pinEnd, clock, clockR, hedef]
  obtain ⟨K, hK⟩ := exists_nat_ge ((C : ℝ) / 2 + M + |e|)
  refine hω (p, q, K) hp0 hpq hq1 fun x hx y hy => ?_
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hp0.le.trans hx.1, hx.2.trans hq1.le⟩
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hp0.le.trans hy.1, hy.2.trans hq1.le⟩
  have hmem : ∀ z ∈ Icc (p : ℝ) q, ∀ hz : z ∈ Icc (0 : ℝ) 1, (⟨z, hz⟩ : I) ∈ Icc a b :=
    fun z h _ => ⟨Subtype.coe_le_coe.1 (hap.le.trans h.1), Subtype.coe_le_coe.1 (h.2.trans hqb.le)⟩
  have hH := hC.dist_le (hmem x hx hxI) (hmem y hy hyI)
  rw [hlim, hlim, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hH
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf, ← Real.sqrt_eq_rpow] at hH
  simp only at hH
  have hd1 : |x - y| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hxI.2, hyI.1],
    by linarith [hyI.2, hxI.1]⟩
  have hds : |x - y| ≤ √|x - y| :=
    Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg (x - y)])
  have hint : |(∫ t in (0 : ℝ)..x, D.bridge t ω) - ∫ t in (0 : ℝ)..y, D.bridge t ω|
      ≤ M * |x - y| := by
    rw [intervalIntegral.integral_interval_sub_left (hbc.intervalIntegrable _ _)
      (hbc.intervalIntegrable _ _)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => hM t ?_
    exact uIcc_subset_Icc hyI hxI (uIoc_subset_uIcc ht)
  have he : |x * e - y * e| = |e| * |x - y| := by rw [← sub_mul, abs_mul, mul_comm]
  rw [← mul_sub, abs_mul, abs_two] at hH
  have htri : |D.W₁ (clockR x) ω - D.W₁ (clockR y) ω| ≤
      |(D.W₁ (clockR x) ω - (∫ t in (0 : ℝ)..x, D.bridge t ω) - x * e)
        - (D.W₁ (clockR y) ω - (∫ t in (0 : ℝ)..y, D.bridge t ω) - y * e)|
      + |(∫ t in (0 : ℝ)..x, D.bridge t ω) - ∫ t in (0 : ℝ)..y, D.bridge t ω|
      + |x * e - y * e| := by
    refine le_of_eq_of_le (congrArg _ ?_) (abs_add_three _ _ _)
    ring
  have h1 : (M + |e|) * |x - y| ≤ (M + |e|) * √|x - y| :=
    mul_le_mul_of_nonneg_left hds (add_nonneg hM0 (abs_nonneg e))
  have h2 := mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg |x - y|)
  nlinarith

end ArwInterface
