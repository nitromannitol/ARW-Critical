-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
import D4.Proofs.Shared.Barrier

/-!
M02: the energy bound uniform in `k` (l.504-520).  For two points at distance
`r > 0` both densities are stopped at `q = min k (log⁺ (R / r))`; the later
increments are independent.  Up to `q` the Gaussian tilts of l.428-454 and the
killed density give `e^{2q} (1 + q)^{-3/2}`, which is integrable against `r⁻²`.
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- `e^{2L} (1 + L)^{-3/2}` at `L = log⁺ (R / r)`. -/
private noncomputable def M02_energy_weight (R r : ℝ) : ℝ :=
  (max 1 (R / r)) ^ 2 * ((Real.sqrt (1 + Real.log (max 1 (R / r)))) ^ 3)⁻¹

private lemma M02_energy_weight_nonneg (R r : ℝ) : 0 ≤ M02_energy_weight R r := by
  unfold M02_energy_weight
  positivity

private lemma M02_energy_mono {q L : ℝ} (hq : 0 ≤ q) (hqL : q ≤ L) :
    Real.exp (2 * q) * ((Real.sqrt (1 + q)) ^ 3)⁻¹
      ≤ Real.exp (2 * L) * ((Real.sqrt (1 + L)) ^ 3)⁻¹ := by
  have h1 : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < Real.sqrt (1 + L) := Real.sqrt_pos.2 (by linarith)
  have hle : Real.sqrt (1 + L) ≤ Real.sqrt (1 + q) * Real.exp ((L - q) / 2) := by
    have h : 1 + L ≤ (1 + q) * Real.exp (L - q) := by
      have h3 := Real.add_one_le_exp (L - q)
      nlinarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + q by linarith),
        mul_nonneg hq (sub_nonneg.2 hqL)]
    calc Real.sqrt (1 + L) ≤ Real.sqrt ((1 + q) * Real.exp (L - q)) := Real.sqrt_le_sqrt h
      _ = Real.sqrt (1 + q) * Real.exp ((L - q) / 2) := by
          rw [Real.sqrt_mul (by linarith), Real.exp_half]
  have hcube : (Real.sqrt (1 + L)) ^ 3 ≤ (Real.sqrt (1 + q)) ^ 3 * Real.exp (2 * (L - q)) := by
    calc (Real.sqrt (1 + L)) ^ 3 ≤ (Real.sqrt (1 + q) * Real.exp ((L - q) / 2)) ^ 3 :=
          pow_le_pow_left₀ h2.le hle 3
      _ = (Real.sqrt (1 + q)) ^ 3 * Real.exp (3 * ((L - q) / 2)) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          norm_num
      _ ≤ (Real.sqrt (1 + q)) ^ 3 * Real.exp (2 * (L - q)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc Real.exp (2 * q) * (Real.sqrt (1 + L)) ^ 3
      ≤ Real.exp (2 * q) * ((Real.sqrt (1 + q)) ^ 3 * Real.exp (2 * (L - q))) :=
        mul_le_mul_of_nonneg_left hcube (Real.exp_pos _).le
    _ = Real.exp (2 * L) * (Real.sqrt (1 + q)) ^ 3 := by
        rw [show (2 : ℝ) * L = 2 * q + 2 * (L - q) by ring, Real.exp_add]
        ring

private lemma M02_energy_rpow {q : ℝ} (hq : 1 ≤ q) :
    q ^ (-(3 : ℝ) / 2) ≤ 3 * ((Real.sqrt (1 + q)) ^ 3)⁻¹ := by
  have hq0 : 0 ≤ q := by linarith
  have h1 : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.2 (by linarith)
  have e : q ^ (-(3 : ℝ) / 2) = ((Real.sqrt q) ^ 3)⁻¹ := by
    rw [neg_div, Real.rpow_neg hq0, Real.rpow_div_two_eq_sqrt _ hq0, Real.rpow_ofNat]
  have h3 : Real.sqrt (1 + q) ≤ Real.sqrt 2 * Real.sqrt q := by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by linarith)
  have h4 : (Real.sqrt 2) ^ 3 ≤ 3 := by
    have h5 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    have h6 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    rw [pow_succ, h6]
    linarith
  have h7 : (Real.sqrt (1 + q)) ^ 3 ≤ 3 * (Real.sqrt q) ^ 3 :=
    calc (Real.sqrt (1 + q)) ^ 3 ≤ (Real.sqrt 2 * Real.sqrt q) ^ 3 :=
          pow_le_pow_left₀ h2.le h3 3
      _ = (Real.sqrt 2) ^ 3 * (Real.sqrt q) ^ 3 := mul_pow _ _ _
      _ ≤ 3 * (Real.sqrt q) ^ 3 := mul_le_mul_of_nonneg_right h4 (by positivity)
  rw [e, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact h7

/-- The killed Brownian path, weighted by `(1 + d)² e^{-2d}` at its end point. -/
private lemma M02_energy_path (h1 : P03_killed) (h9 : P09_killedBound) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hBm : ∀ l, Measurable (B l))
    (hBc : ∀ ω, Continuous fun l => B l ω) (q : ℝ≥0) (β : ℝ) (hβ : 0 < β) :
    ∫⁻ ω, {ω | ∀ n, B (barrierTimes q n) ω ≤ β}.indicator
        (fun ω => ENNReal.ofReal ((1 + (β - B q ω)) ^ 2 * Real.exp (-2 * (β - B q ω)))) ω ∂P
      ≤ ENNReal.ofReal (max 3 (18 * Real.sqrt (2 / Real.pi) * β)
          * ((Real.sqrt (1 + q)) ^ 3)⁻¹) := by
  set E : Set Ω := {ω | ∀ n, B (barrierTimes q n) ω ≤ β} with hE
  have hEm : MeasurableSet E := by
    rw [show E = ⋂ n, {ω | B (barrierTimes q n) ω ≤ β} by ext ω; simp [hE]]
    exact MeasurableSet.iInter fun n => measurableSet_le (hBm _) measurable_const
  have hEeq : E = {ω | ∀ s ≤ q, B s ω - 0 * (s : ℝ) ≤ β} := by
    ext ω
    simp only [zero_mul, sub_zero]
    exact (barrier_countable_iff (hBc ω) q β).symm
  have h3pos : 0 < (Real.sqrt (1 + q)) ^ 3 :=
    pow_pos (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos q.coe_nonneg)) 3
  rcases le_total (q : ℝ) 1 with hq | hq
  · have hle : ∀ ω, E.indicator
        (fun ω => ENNReal.ofReal ((1 + (β - B q ω)) ^ 2 * Real.exp (-2 * (β - B q ω)))) ω
        ≤ 1 := by
      intro ω
      by_cases h : ω ∈ E
      · rw [Set.indicator_of_mem h]
        have hd : 0 ≤ β - B q ω := sub_nonneg.2 (h 0)
        set d := β - B q ω
        have h2 : (1 + d) ^ 2 ≤ Real.exp (2 * d) := by
          rw [show (2 : ℝ) * d = ((2 : ℕ) : ℝ) * d by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp d]) 2
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (1 + d) ^ 2 * Real.exp (-2 * d) ≤ Real.exp (2 * d) * Real.exp (-2 * d) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = 1 := by
              rw [← Real.exp_add, show 2 * d + -2 * d = 0 by ring, Real.exp_zero]
      · rw [Set.indicator_of_notMem h]
        exact zero_le
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_one, measure_univ, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (Real.sqrt (1 + q)) ^ 3 ≤ 3 := by
      have h5 : Real.sqrt (1 + q) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
      have h6 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
      have h8 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 3).trans ?_
      rw [pow_succ, h8]
      linarith
    calc (1 : ℝ) ≤ 3 * ((Real.sqrt (1 + q)) ^ 3)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ h3pos, one_mul]
          exact h3
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 h3pos.le)
  · have hq0 : 0 < q := by
      have : (0 : ℝ) < q := lt_of_lt_of_le one_pos hq
      exact_mod_cast this
    set g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((1 + r) ^ 2 * Real.exp (-2 * r)) with hg
    have hgm : Measurable g := by
      refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
      fun_prop
    have hkill := h1 Ω P B hB 0 β q hβ hq0 g hgm
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
      sub_zero, add_zero, Real.exp_zero, one_mul] at hkill
    have e : ∫⁻ ω, E.indicator
        (fun ω => ENNReal.ofReal ((1 + (β - B q ω)) ^ 2 * Real.exp (-2 * (β - B q ω)))) ω ∂P
        = ∫⁻ ω in E, g (β - B q ω) ∂P := by
      rw [lintegral_indicator hEm]
    rw [e, hEeq]
    simp only [zero_mul, sub_zero]
    rw [hkill]
    set K : ℝ := Real.sqrt (2 / Real.pi) * β * (q : ℝ) ^ (-(3 : ℝ) / 2) with hK
    have hK0 : 0 ≤ K := by
      rw [hK]
      have := Real.rpow_nonneg q.coe_nonneg (-(3 : ℝ) / 2)
      positivity
    have hpt : ∀ r ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (killedDensity q β r) * g r
        ≤ ENNReal.ofReal (6 * K) * ENNReal.ofReal (Real.exp (-r)) := by
      intro r hr
      have hr0 : (0 : ℝ) < r := hr
      have hk := (h9.1 q β r (NNReal.coe_pos.2 hq0) hβ.le hr0.le)
      have hk2 : killedDensity q β r ≤ K * r := by
        refine hk.2.trans_eq ?_
        rw [hK]
        ring
      have hpoly : r * (1 + r) ^ 2 ≤ 6 * Real.exp r := by
        have h := Real.sum_le_exp_of_nonneg hr0.le 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
          Nat.cast_one, pow_zero, pow_one] at h
        norm_num at h
        nlinarith [sq_nonneg r, sq_nonneg (r - 1)]
      have hreal : killedDensity q β r * ((1 + r) ^ 2 * Real.exp (-2 * r))
          ≤ 6 * K * Real.exp (-r) := by
        calc killedDensity q β r * ((1 + r) ^ 2 * Real.exp (-2 * r))
            ≤ K * r * ((1 + r) ^ 2 * Real.exp (-2 * r)) :=
              mul_le_mul_of_nonneg_right hk2 (by positivity)
          _ = K * (r * (1 + r) ^ 2) * Real.exp (-2 * r) := by ring
          _ ≤ K * (6 * Real.exp r) * Real.exp (-2 * r) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hK0) (Real.exp_pos _).le
          _ = 6 * K * Real.exp (-r) := by
              rw [show -r = r + -2 * r by ring, Real.exp_add]
              ring
      rw [hg]
      rw [← ENNReal.ofReal_mul hk.1, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal
    refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
    rw [lintegral_const_mul _ (show Measurable fun r : ℝ => ENNReal.ofReal (Real.exp (-r)) from
      (Real.measurable_exp.comp measurable_neg).ennreal_ofReal)]
    have hexp : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
        (Eventually.of_forall fun r => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero,
        ENNReal.ofReal_one]
    rw [hexp, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := M02_energy_rpow hq
    calc 6 * K = (6 * Real.sqrt (2 / Real.pi) * β) * (q : ℝ) ^ (-(3 : ℝ) / 2) := by
          rw [hK]; ring
      _ ≤ (6 * Real.sqrt (2 / Real.pi) * β) * (3 * ((Real.sqrt (1 + q)) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 18 * Real.sqrt (2 / Real.pi) * β * ((Real.sqrt (1 + q)) ^ 3)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.2 h3pos.le)

/-- The two-point function at the time `q` up to which the two points are correlated. -/
private lemma M02_energy_atq (h1 : P03_killed) (h3 : P08_tilt) (h9 : P09_killedBound)
    {χ : ℝ → ℝ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (hX : IsScaleField χ P X) (hκc : Continuous (kappa χ))
    (hκ0 : kappa χ 0 = 1) (b : ℕ) (hb : 1 ≤ b) (A : ℝ) (hA : 0 ≤ A) (q : ℝ≥0) (x y : E4)
    (hδ0 : ∀ s : ℝ, 0 ≤ 1 - kappa χ (Real.exp s • (x - y)))
    (hδA : ∀ l : ℝ≥0, l ≤ q → ∫ s in (0 : ℝ)..l, (1 - kappa χ (Real.exp s • (x - y))) ≤ A) :
    ∫⁻ ω, barrierDens X b q x ω * barrierDens X b q y ω ∂P
      ≤ ENNReal.ofReal (2 * max 3 (18 * Real.sqrt (2 / Real.pi) * (b + 3 * A)) * (1 + 2 * A)
          * Real.exp (2 * b + 21 * A)
          * (Real.exp (2 * q) * ((Real.sqrt (1 + q)) ^ 3)⁻¹)) := by
  set δ : ℝ≥0 → ℝ := fun l => ∫ s in (0 : ℝ)..l, (1 - kappa χ (Real.exp s • (x - y)))
    with hδ
  have hδnn : ∀ l, 0 ≤ δ l := fun l =>
    intervalIntegral.integral_nonneg l.coe_nonneg fun s _ => hδ0 s
  have hc : Continuous fun s : ℝ => kappa χ (Real.exp s • (x - y)) :=
    hκc.comp (Real.continuous_exp.smul continuous_const)
  have hκint : ∀ l : ℝ≥0,
      ∫ s in (0 : ℝ)..l, kappa χ (Real.exp s • (x - y)) = (l : ℝ) - δ l := by
    intro l
    simp only [hδ]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const]
    simp
  have heven : ∀ z : E4, kappa χ (-z) = kappa χ z := by
    intro z
    simp only [kappa, inner_neg_left, Real.cos_neg]
  have hL2 := barrier_memLp hX
  have hXm := hX.measurable
  set c := barrierTimes q with hcdef
  have hc0 : c 0 = q := rfl
  have hcq : ∀ n, c n ≤ q := barrierTimes_le q
  have covxx : ∀ l : ℝ≥0, l ≤ q → cov[X l x, X q x; P] = l := fun l hl => by
    rw [barrier_cov_same hX hκ0, min_eq_left hl]
  have covyy : cov[X q y, X q y; P] = q := by
    rw [barrier_cov_same hX hκ0, min_self]
  have covxy : ∀ l : ℝ≥0, l ≤ q → cov[X l x, X q y; P] = (l : ℝ) - δ l := fun l hl => by
    rw [barrier_cov hX, min_eq_left hl, hκint]
  have covyx : ∀ l : ℝ≥0, l ≤ q → cov[X l y, X q x; P] = (l : ℝ) - δ l := fun l hl => by
    rw [barrier_cov hX, min_eq_left hl, ← hκint]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← heven, ← smul_neg, neg_sub]
  have hsurv : ∀ (z : E4) (ω : Ω), (∀ l : ℝ≥0, l ≤ q → X l z ω - 2 * (l : ℝ) ≤ b)
      ↔ ∀ n, X (c n) z ω - 2 * (c n : ℝ) ≤ b := fun z ω =>
    barrier_countable_iff (f := fun l : ℝ≥0 => X l z ω - 2 * (l : ℝ))
      ((barrier_pathCont hX.continuous z ω).sub (NNReal.continuous_coe.const_mul 2)) q b
  -- the first family and the first tilt
  set Y : ℕ ⊕ ℕ → Ω → ℝ := Sum.elim (fun n => X (c n) x) (fun n => X (c n) y) with hY
  have hYX : ∀ i : ℕ ⊕ ℕ, ∃ (l : ℝ≥0) (z : E4), Y i = X l z := by
    rintro (n | n)
    · exact ⟨c n, x, rfl⟩
    · exact ⟨c n, y, rfl⟩
  have hYg : IsGaussianProcess Y P := by
    classical
    refine hX.gaussian.of_isGaussianProcess fun i => ?_
    obtain ⟨l, z, e⟩ := hYX i
    refine ⟨{(l, z)}, ContinuousLinearMap.proj (R := ℝ) ⟨(l, z), Finset.mem_singleton_self _⟩,
      fun ω => ?_⟩
    rw [e]
    rfl
  have hYm : ∀ i, Measurable (Y i) := fun i => by
    obtain ⟨l, z, e⟩ := hYX i
    rw [e]
    exact hXm l z
  have hY0 : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i => by
    obtain ⟨l, z, e⟩ := hYX i
    rw [e]
    exact hX.centred l z
  set G : (ℕ ⊕ ℕ → ℝ) → ℝ≥0∞ :=
    Set.indicator {v : ℕ ⊕ ℕ → ℝ | (∀ n, v (Sum.inl n) - 2 * (c n : ℝ) ≤ b)
        ∧ (∀ n, v (Sum.inr n) - 2 * (c n : ℝ) ≤ b)}
      (fun v => ENNReal.ofReal ((b + 2 * (q : ℝ) - v (Sum.inl 0))
        * (b + 2 * (q : ℝ) - v (Sum.inr 0)) * Real.exp (2 * v (Sum.inr 0) - 2 * q))) with hG
  have hGm : Measurable G := by
    have e0 : Measurable fun v : ℕ ⊕ ℕ → ℝ => v (Sum.inl 0) := measurable_pi_apply _
    have e1 : Measurable fun v : ℕ ⊕ ℕ → ℝ => v (Sum.inr 0) := measurable_pi_apply _
    refine Measurable.indicator (((measurable_const.sub e0).mul (measurable_const.sub e1)).mul
      ((e1.const_mul 2).sub_const _).exp).ennreal_ofReal ?_
    rw [show {v : ℕ ⊕ ℕ → ℝ | (∀ n, v (Sum.inl n) - 2 * (c n : ℝ) ≤ b)
          ∧ (∀ n, v (Sum.inr n) - 2 * (c n : ℝ) ≤ b)}
        = (⋂ n, {v : ℕ ⊕ ℕ → ℝ | v (Sum.inl n) - 2 * (c n : ℝ) ≤ b})
          ∩ ⋂ n, {v : ℕ ⊕ ℕ → ℝ | v (Sum.inr n) - 2 * (c n : ℝ) ≤ b} by
      ext v
      rw [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iInter]
      rfl]
    exact (MeasurableSet.iInter fun n =>
        measurableSet_le ((measurable_pi_apply _).sub_const _) measurable_const).inter
      (MeasurableSet.iInter fun n =>
        measurableSet_le ((measurable_pi_apply _).sub_const _) measurable_const)
  have hvar : variance (Y (Sum.inl 0)) P = q := by
    rw [← covariance_self (hYm _).aemeasurable]
    exact covxx q le_rfl
  have hsplit : ∀ ω, barrierDens X b q x ω * barrierDens X b q y ω
      = G (fun i => Y i ω) * ENNReal.ofReal
          (Real.exp (2 * Y (Sum.inl 0) ω - 2 ^ 2 * variance (Y (Sum.inl 0)) P / 2)) := by
    intro ω
    have ew : (2 : ℝ) * Y (Sum.inl 0) ω - 2 ^ 2 * variance (Y (Sum.inl 0)) P / 2
        = 2 * X q x ω - 2 * q := by
      rw [hvar, show Y (Sum.inl 0) ω = X q x ω from rfl]
      ring
    rw [ew, barrierDens_now, barrierDens_now]
    by_cases hx : ω ∈ barrierSurv X b q x
    swap
    · rw [Set.indicator_of_notMem hx, zero_mul, zero_mul, hG, Set.indicator_of_notMem, zero_mul]
      exact fun h => hx ((hsurv x ω).2 h.1)
    by_cases hy : ω ∈ barrierSurv X b q y
    swap
    · rw [Set.indicator_of_notMem hy, zero_mul, mul_zero, hG, Set.indicator_of_notMem, zero_mul]
      exact fun h => hy ((hsurv y ω).2 h.2)
    have hmem : (fun i => Y i ω) ∈ {v : ℕ ⊕ ℕ → ℝ | (∀ n, v (Sum.inl n) - 2 * (c n : ℝ) ≤ b)
        ∧ (∀ n, v (Sum.inr n) - 2 * (c n : ℝ) ≤ b)} :=
      ⟨(hsurv x ω).1 hx, (hsurv y ω).1 hy⟩
    have gx : 0 ≤ (b : ℝ) + 2 * (q : ℝ) - X q x ω := barrier_gap_nonneg hx
    have gy : 0 ≤ (b : ℝ) + 2 * (q : ℝ) - X q y ω := barrier_gap_nonneg hy
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, hG, Set.indicator_of_mem hmem]
    unfold barrierGap
    dsimp only
    rw [show Y (Sum.inl 0) ω = X q x ω from rfl, show Y (Sum.inr 0) ω = X q y ω from rfl,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le gx),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg gx gy) (Real.exp_pos _).le)]
    congr 1
    ring
  rw [lintegral_congr hsplit, h3 Ω P (ℕ ⊕ ℕ) Y hYg hYm hY0 (Sum.inl 0) 2 G hGm]
  -- the second family
  set Z : Ω → ℝ := fun ω => X q y ω - X q x ω with hZ
  set W : Option ℕ → Ω → ℝ := fun o => o.elim Z (fun n => X (c n) x) with hW
  have hWg : IsGaussianProcess W P := by
    classical
    refine hX.gaussian.of_isGaussianProcess fun o => ?_
    cases o with
    | none =>
      exact ⟨{(q, y), (q, x)},
        ContinuousLinearMap.proj (R := ℝ) ⟨_, Finset.mem_insert_self _ _⟩
          - ContinuousLinearMap.proj (R := ℝ)
            ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, fun ω => rfl⟩
    | some n =>
      exact ⟨{(c n, x)},
        ContinuousLinearMap.proj (R := ℝ) ⟨(c n, x), Finset.mem_singleton_self _⟩, fun ω => rfl⟩
  have hZm : Measurable Z := (hXm _ _).sub (hXm _ _)
  have hWm : ∀ o, Measurable (W o) := fun o => by
    cases o with
    | none => exact hZm
    | some n => exact hXm _ _
  have hW0 : ∀ o, ∫ ω, W o ω ∂P = 0 := fun o => by
    cases o with
    | none =>
      show ∫ ω, X q y ω - X q x ω ∂P = 0
      rw [integral_sub ((hL2 _ _).integrable one_le_two) ((hL2 _ _).integrable one_le_two),
        hX.centred, hX.centred, sub_zero]
    | some n => exact hX.centred _ _
  have eZ : Z = X q y - X q x := rfl
  have hvarZ : variance Z P = 2 * δ q := by
    rw [← covariance_self hZm.aemeasurable, eZ,
      covariance_sub_left (hL2 _ _) (hL2 _ _) ((hL2 _ _).sub (hL2 _ _)),
      covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _),
      covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _), covyy, covyx q le_rfl,
      covxy q le_rfl, covxx q le_rfl]
    ring
  have covWZ : ∀ n, cov[X (c n) x, Z; P] = -δ (c n) := by
    intro n
    rw [eZ, covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _), covxy _ (hcq n),
      covxx _ (hcq n)]
    ring
  set G2 : (Option ℕ → ℝ) → ℝ≥0∞ :=
    Set.indicator {v : Option ℕ → ℝ | ∀ n, v (some n) ≤ b}
      (fun v => ENNReal.ofReal ((1 + ((b : ℝ) - v (some 0))) ^ 2
        * Real.exp (-2 * ((b : ℝ) - v (some 0))))) with hG2
  have hG2m : Measurable G2 := by
    have e0 : Measurable fun v : Option ℕ → ℝ => (b : ℝ) - v (some 0) :=
      measurable_const.sub (measurable_pi_apply _)
    refine Measurable.indicator
      (((e0.const_add 1).pow_const 2).mul (e0.const_mul (-2)).exp).ennreal_ofReal ?_
    rw [show {v : Option ℕ → ℝ | ∀ n, v (some n) ≤ b}
        = ⋂ n, {v : Option ℕ → ℝ | v (some n) ≤ b} by
      ext v; rw [Set.mem_iInter]; rfl]
    exact MeasurableSet.iInter fun n => measurableSet_le (measurable_pi_apply _) measurable_const
  set K1 : ℝ := Real.exp (2 * b + 2 * q) * (1 + 2 * A) with hK1
  have hK10 : 0 ≤ K1 := mul_nonneg (Real.exp_pos _).le (by linarith)
  have hpt : ∀ ω, G (fun i => Y i ω + 2 * cov[Y i, Y (Sum.inl 0); P])
      ≤ ENNReal.ofReal K1 *
        (G2 (fun o => W o ω) * ENNReal.ofReal (Real.exp (3 * Z ω))
          + G2 (fun o => W o ω) * ENNReal.ofReal (Real.exp (-3 * Z ω))) := by
    intro ω
    have el : ∀ n, Y (Sum.inl n) ω + 2 * cov[Y (Sum.inl n), Y (Sum.inl 0); P]
        = X (c n) x ω + 2 * c n := by
      intro n
      have h : cov[Y (Sum.inl n), Y (Sum.inl 0); P] = c n := covxx _ (hcq n)
      rw [h]
      rfl
    have er : ∀ n, Y (Sum.inr n) ω + 2 * cov[Y (Sum.inr n), Y (Sum.inl 0); P]
        = X (c n) y ω + 2 * ((c n : ℝ) - δ (c n)) := by
      intro n
      have h : cov[Y (Sum.inr n), Y (Sum.inl 0); P] = (c n : ℝ) - δ (c n) :=
        covyx _ (hcq n)
      rw [h]
      rfl
    by_cases h : (fun i => Y i ω + 2 * cov[Y i, Y (Sum.inl 0); P]) ∈
        {v : ℕ ⊕ ℕ → ℝ | (∀ n, v (Sum.inl n) - 2 * (c n : ℝ) ≤ b)
          ∧ (∀ n, v (Sum.inr n) - 2 * (c n : ℝ) ≤ b)}
    swap
    · rw [hG, Set.indicator_of_notMem h]
      exact zero_le
    have hx : ∀ n, X (c n) x ω ≤ b := by
      intro n
      have h' := h.1 n
      dsimp only at h'
      rw [el] at h'
      linarith
    have hy : ∀ n, X (c n) y ω - 2 * δ (c n) ≤ b := by
      intro n
      have h' := h.2 n
      dsimp only at h'
      rw [er] at h'
      linarith
    set d : ℝ := (b : ℝ) - X q x ω with hd
    have hd0 : 0 ≤ d := sub_nonneg.2 (hx 0)
    have hgy : 0 ≤ d - Z ω + 2 * δ q := by
      have h' : X q y ω - 2 * δ q ≤ b := hy 0
      simp only [hd, hZ]
      linarith
    have hG2v : G2 (fun o => W o ω)
        = ENNReal.ofReal ((1 + d) ^ 2 * Real.exp (-2 * d)) := by
      rw [hG2, Set.indicator_of_mem (show (fun o => W o ω) ∈
        {v : Option ℕ → ℝ | ∀ n, v (some n) ≤ b} from hx)]
      rfl
    have e1 : (b : ℝ) + 2 * q - (X q x ω + 2 * q) = d := by
      rw [hd]; ring
    have e2 : (b : ℝ) + 2 * q - (X q y ω + 2 * ((q : ℝ) - δ q)) = d - Z ω + 2 * δ q := by
      simp only [hd, hZ]; ring
    have e3 : 2 * (X q y ω + 2 * ((q : ℝ) - δ q)) - 2 * q
        = (2 * b + 2 * q) + (-2 * d) + 2 * Z ω - 4 * δ q := by
      simp only [hd, hZ]; ring
    have hreal : d * (d - Z ω + 2 * δ q)
          * Real.exp ((2 * b + 2 * q) + (-2 * d) + 2 * Z ω - 4 * δ q)
        ≤ K1 * ((1 + d) ^ 2 * Real.exp (-2 * d) * Real.exp (3 * Z ω)
          + (1 + d) ^ 2 * Real.exp (-2 * d) * Real.exp (-3 * Z ω)) := by
      have hZa : d - Z ω + 2 * δ q ≤ (1 + d) * (1 + 2 * A) * Real.exp |Z ω| := by
        have h1' : -Z ω ≤ |Z ω| := neg_le_abs _
        have h2' : δ q ≤ A := hδA q le_rfl
        have h3' : d - Z ω + 2 * δ q ≤ (1 + d) * (1 + 2 * A) * (1 + |Z ω|) := by
          have h5 := abs_nonneg (Z ω)
          nlinarith [mul_nonneg hd0 h5, mul_nonneg hd0 hA, mul_nonneg h5 hA,
            mul_nonneg (mul_nonneg hd0 h5) hA]
        refine h3'.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (by linarith)))
        linarith [Real.add_one_le_exp |Z ω|]
      have hdd : d * (d - Z ω + 2 * δ q) ≤ (1 + d) ^ 2 * (1 + 2 * A) * Real.exp |Z ω| := by
        refine (mul_le_mul (show d ≤ 1 + d by linarith) hZa hgy (by linarith)).trans_eq ?_
        ring
      have hexp : Real.exp ((2 * b + 2 * q) + (-2 * d) + 2 * Z ω - 4 * δ q)
          ≤ Real.exp (2 * b + 2 * q) * Real.exp (-2 * d) * Real.exp (2 * Z ω) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [hδnn q])
      have h3Z : Real.exp |Z ω| * Real.exp (2 * Z ω)
          ≤ Real.exp (3 * Z ω) + Real.exp (-3 * Z ω) := by
        rw [← Real.exp_add]
        rcases le_total 0 (Z ω) with hz | hz
        · rw [abs_of_nonneg hz, show Z ω + 2 * Z ω = 3 * Z ω by ring]
          linarith [Real.exp_pos (-3 * Z ω)]
        · rw [abs_of_nonpos hz, show -Z ω + 2 * Z ω = Z ω by ring]
          have : Real.exp (Z ω) ≤ Real.exp (-3 * Z ω) := Real.exp_le_exp.2 (by linarith)
          linarith [Real.exp_pos (3 * Z ω)]
      calc d * (d - Z ω + 2 * δ q)
            * Real.exp ((2 * b + 2 * q) + (-2 * d) + 2 * Z ω - 4 * δ q)
          ≤ ((1 + d) ^ 2 * (1 + 2 * A) * Real.exp |Z ω|)
              * (Real.exp (2 * b + 2 * q) * Real.exp (-2 * d) * Real.exp (2 * Z ω)) :=
            mul_le_mul hdd hexp (Real.exp_pos _).le
              (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (Real.exp_pos _).le)
        _ = K1 * ((1 + d) ^ 2 * Real.exp (-2 * d))
              * (Real.exp |Z ω| * Real.exp (2 * Z ω)) := by rw [hK1]; ring
        _ ≤ K1 * ((1 + d) ^ 2 * Real.exp (-2 * d))
              * (Real.exp (3 * Z ω) + Real.exp (-3 * Z ω)) :=
            mul_le_mul_of_nonneg_left h3Z
              (mul_nonneg hK10 (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
        _ = _ := by ring
    have hP : 0 ≤ (1 + d) ^ 2 * Real.exp (-2 * d) :=
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [hG, Set.indicator_of_mem h, hG2v]
    dsimp only
    rw [el, er, hc0, e1, e2, e3, ← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_mul hP,
      ← ENNReal.ofReal_add (mul_nonneg hP (Real.exp_pos _).le)
        (mul_nonneg hP (Real.exp_pos _).le), ← ENNReal.ofReal_mul hK10]
    exact ENNReal.ofReal_le_ofReal hreal
  -- the second tilt and the killed path
  set β : ℝ := b + 3 * A with hβ
  have hβ0 : 0 < β := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    rw [hβ]; linarith
  set H3 : Ω → ℝ≥0∞ := {ω | ∀ n, X (c n) x ω ≤ β}.indicator
    (fun ω => ENNReal.ofReal ((1 + (β - X q x ω)) ^ 2 * Real.exp (-2 * (β - X q x ω))))
    with hH3
  have hH3m : Measurable H3 := by
    have e0 : Measurable fun ω => β - X q x ω := measurable_const.sub (hXm _ _)
    refine Measurable.indicator
      (((e0.const_add 1).pow_const 2).mul (e0.const_mul (-2)).exp).ennreal_ofReal ?_
    rw [show {ω | ∀ n, X (c n) x ω ≤ β} = ⋂ n, {ω | X (c n) x ω ≤ β} by
      ext ω; rw [Set.mem_iInter]; rfl]
    exact MeasurableSet.iInter fun n => measurableSet_le (hXm _ _) measurable_const
  have htilt2 : ∀ lam : ℝ, |lam| = 3 →
      ∫⁻ ω, G2 (fun o => W o ω) * ENNReal.ofReal (Real.exp (lam * Z ω)) ∂P
        ≤ ENNReal.ofReal (Real.exp (9 * A) * Real.exp (12 * A)) * ∫⁻ ω, H3 ω ∂P := by
    intro lam hlam
    have hsq : lam ^ 2 = 9 := by
      rw [← sq_abs, hlam]; norm_num
    have e : ∀ ω, G2 (fun o => W o ω) * ENNReal.ofReal (Real.exp (lam * Z ω))
        = ENNReal.ofReal (Real.exp (lam ^ 2 * variance Z P / 2))
          * (G2 (fun o => W o ω)
            * ENNReal.ofReal (Real.exp (lam * W none ω - lam ^ 2 * variance (W none) P / 2))) := by
      intro ω
      rw [show W none = Z from rfl, mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      congr 3
      ring
    rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      h3 Ω P (Option ℕ) W hWg hWm hW0 none lam G2 hG2m,
      ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) ?_
    · rw [hsq, hvarZ]
      have : δ q ≤ A := hδA q le_rfl
      linarith
    rw [← lintegral_const_mul _ hH3m]
    refine lintegral_mono fun ω => ?_
    have es : ∀ n, W (some n) ω + lam * cov[W (some n), W none; P]
        = X (c n) x ω - lam * δ (c n) := by
      intro n
      have h : cov[W (some n), W none; P] = -δ (c n) := covWZ n
      rw [h, show W (some n) ω = X (c n) x ω from rfl]
      ring
    have hlδ : ∀ n, |lam * δ (c n)| ≤ 3 * A := by
      intro n
      rw [abs_mul, hlam, abs_of_nonneg (hδnn _)]
      exact mul_le_mul_of_nonneg_left (hδA _ (hcq n)) (by norm_num)
    by_cases h : (fun o => W o ω + lam * cov[W o, W none; P]) ∈
        {v : Option ℕ → ℝ | ∀ n, v (some n) ≤ b}
    swap
    · rw [hG2, Set.indicator_of_notMem h]
      exact zero_le
    have hx : ∀ n, X (c n) x ω ≤ β := by
      intro n
      have h' : W (some n) ω + lam * cov[W (some n), W none; P] ≤ b := h n
      rw [es] at h'
      have := (abs_le.1 (hlδ n)).2
      rw [hβ]; linarith
    have h0 : X q x ω - lam * δ q ≤ b := by
      have h' : W (some 0) ω + lam * cov[W (some 0), W none; P] ≤ b := h 0
      rw [es] at h'
      exact h'
    rw [hG2, Set.indicator_of_mem h, hH3,
      Set.indicator_of_mem (show ω ∈ {ω | ∀ n, X (c n) x ω ≤ β} from hx),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only
    rw [es, hc0]
    set D : ℝ := β - X q x ω with hD
    set d' : ℝ := (b : ℝ) - (X q x ω - lam * δ q) with hd'
    have hd'0 : 0 ≤ d' := sub_nonneg.2 h0
    have hl : |lam * δ q| ≤ 3 * A := hlδ 0
    have h1' : d' ≤ D := by
      have := (abs_le.1 hl).2
      simp only [hd', hD, hβ]; linarith
    have h2' : D - 6 * A ≤ d' := by
      have := (abs_le.1 hl).1
      simp only [hd', hD, hβ]; linarith
    have h3' : Real.exp (-2 * d') ≤ Real.exp (12 * A) * Real.exp (-2 * D) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h4' : (1 + d') ^ 2 ≤ (1 + D) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc (1 + d') ^ 2 * Real.exp (-2 * d')
        ≤ (1 + D) ^ 2 * (Real.exp (12 * A) * Real.exp (-2 * D)) :=
          mul_le_mul h4' h3' (Real.exp_pos _).le (sq_nonneg _)
      _ = Real.exp (12 * A) * ((1 + D) ^ 2 * Real.exp (-2 * D)) := by ring
  have hBM : IsBrownianReal (fun l ω => X l x ω) P := by
    have hg : IsGaussianProcess (fun l ω => X l x ω) P := by
      classical
      refine hX.gaussian.of_isGaussianProcess fun l => ?_
      exact ⟨{(l, x)}, ContinuousLinearMap.proj (R := ℝ) ⟨(l, x), Finset.mem_singleton_self _⟩,
        fun ω => rfl⟩
    exact
      { toIsPreBrownianReal := hg.isPreBrownianReal_of_covariance (fun l => hX.centred l x)
          fun s u hsu => by
            show cov[X s x, X u x; P] = s
            rw [barrier_cov_same hX hκ0, min_eq_left hsu]
        cont := Eventually.of_forall fun ω => barrier_pathCont hX.continuous x ω }
  have hpath := M02_energy_path h1 h9 P (fun l ω => X l x ω) hBM (fun l => hXm l x)
    (fun ω => barrier_pathCont hX.continuous x ω) q β hβ0
  change ∫⁻ ω, H3 ω ∂P ≤ _ at hpath
  set M : ℝ := max 3 (18 * Real.sqrt (2 / Real.pi) * β)
  have hM0 : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hGW : Measurable fun ω => G2 (fun o => W o ω) := hG2m.comp (Measurable.of_eval hWm)
  have hm1 : ∀ lam : ℝ, Measurable fun ω =>
      G2 (fun o => W o ω) * ENNReal.ofReal (Real.exp (lam * Z ω)) := fun lam =>
    hGW.mul (hZm.const_mul lam).exp.ennreal_ofReal
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hm1 3)]
  refine (mul_le_mul' le_rfl (add_le_add
    ((htilt2 3 (by norm_num)).trans (mul_le_mul' le_rfl hpath))
    ((htilt2 (-3) (by norm_num)).trans (mul_le_mul' le_rfl hpath)))).trans_eq ?_
  have hS : 0 ≤ M * ((Real.sqrt (1 + q)) ^ 3)⁻¹ :=
    mul_nonneg hM0 (inv_nonneg.2 (pow_nonneg (Real.sqrt_nonneg _) 3))
  have hE : 0 ≤ Real.exp (9 * A) * Real.exp (12 * A) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  rw [← ENNReal.ofReal_mul hE, ← ENNReal.ofReal_add (mul_nonneg hE hS) (mul_nonneg hE hS),
    ← ENNReal.ofReal_mul hK10]
  congr 1
  have ee : Real.exp (2 * b + 2 * q) * (Real.exp (9 * A) * Real.exp (12 * A))
      = Real.exp (2 * b + 21 * A) * Real.exp (2 * q) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hK1]
  linear_combination (2 * M * (1 + 2 * A) * ((Real.sqrt (1 + q)) ^ 3)⁻¹) * ee

/-- The two densities at time `k` can be replaced by those at a time `q` after which
the covariance of the two points does not grow. -/
private lemma M02_energy_stop (h1 : P03_killed) (h3 : P08_tilt) {χ : ℝ → ℝ} {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (hX : IsScaleField χ P X) (hκ0 : kappa χ 0 = 1) (b : ℝ)
    (q s : ℝ≥0) (x y : E4)
    (hfar : ∀ r : ℝ, (q : ℝ) < r → r ≤ (q : ℝ) + s → kappa χ (Real.exp r • (x - y)) = 0)
    (hκc : Continuous (kappa χ)) :
    ∫⁻ ω, barrierDens X b (q + s) x ω * barrierDens X b (q + s) y ω ∂P
      = ∫⁻ ω, barrierDens X b q x ω * barrierDens X b q y ω ∂P := by
  have hL2 := barrier_memLp hX
  have hXm := hX.measurable
  set Vx : Ω → ℕ → ℝ := barrierIncr X q s x with hVx
  set Vy : Ω → ℕ → ℝ := barrierIncr X q s y with hVy
  have hVxm : Measurable Vx := barrierIncr_measurable hX q s x
  have hVym : Measurable Vy := barrierIncr_measurable hX q s y
  -- the increments at the two points are independent
  have hVxy : IndepFun Vx Vy P := by
    set V : (ℕ ⊕ ℕ) → Ω → ℝ := Sum.elim (fun n ω => Vx ω n) (fun n ω => Vy ω n) with hV
    have hVe : ∀ n : ℕ ⊕ ℕ, ∃ (z : E4) (c : ℝ≥0), V n = X (q + c) z - X q z := by
      rintro (n | n)
      · exact ⟨x, barrierTimes s n, rfl⟩
      · exact ⟨y, barrierTimes s n, rfl⟩
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero
      (X := fun (n : ℕ) ω => Vx ω n) (Y := fun (n : ℕ) ω => Vy ω n) ?_
      (fun n => ((measurable_pi_apply n).comp hVxm).aemeasurable)
      (fun n => ((measurable_pi_apply n).comp hVym).aemeasurable) fun n m => ?_
    · classical
      refine hX.gaussian.of_isGaussianProcess fun n => ?_
      have key : ∀ (z : E4) (c : ℝ≥0), ∃ I : Finset (ℝ≥0 × E4),
          ∃ L : (I → ℝ) →L[ℝ] ℝ, ∀ ω,
            X (q + c) z ω - X q z ω = L (I.restrict fun p : ℝ≥0 × E4 => X p.1 p.2 ω) :=
        fun z c => ⟨{(q + c, z), (q, z)},
          ContinuousLinearMap.proj (R := ℝ) ⟨_, Finset.mem_insert_self _ _⟩
            - ContinuousLinearMap.proj (R := ℝ)
              ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, fun ω => rfl⟩
      rcases n with n | n
      · exact key x (barrierTimes s n)
      · exact key y (barrierTimes s n)
    · set cn := barrierTimes s n with hcn
      set cm := barrierTimes s m with hcm
      have ex : (fun ω => Vx ω n) = X (q + cn) x - X q x := rfl
      have ey : (fun ω => Vy ω m) = X (q + cm) y - X q y := rfl
      have hc : Continuous fun r : ℝ => kappa χ (Real.exp r • (x - y)) :=
        hκc.comp (Real.continuous_exp.smul continuous_const)
      have hmin : ∫ r in (0 : ℝ)..((q + min cn cm : ℝ≥0) : ℝ), kappa χ (Real.exp r • (x - y))
          = ∫ r in (0 : ℝ)..(q : ℝ), kappa χ (Real.exp r • (x - y)) := by
        have hz : ∫ r in (q : ℝ)..((q + min cn cm : ℝ≥0) : ℝ),
            kappa χ (Real.exp r • (x - y)) = 0 := by
          refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun r hr => ?_)
          have hle : (q : ℝ) ≤ ((q + min cn cm : ℝ≥0) : ℝ) :=
            NNReal.coe_le_coe.2 (le_add_of_nonneg_right zero_le)
          rw [Set.uIoc_of_le hle] at hr
          refine hfar r hr.1 (hr.2.trans ?_)
          rw [NNReal.coe_add]
          exact add_le_add le_rfl (NNReal.coe_le_coe.2
            ((min_le_left _ _).trans (barrierTimes_le s n)))
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 (q : ℝ)) (hc.intervalIntegrable _ _), hz, add_zero]
      rw [ex, ey, covariance_sub_left (hL2 _ _) (hL2 _ _) ((hL2 _ _).sub (hL2 _ _)),
        covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _),
        covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _), barrier_cov hX, barrier_cov hX,
        barrier_cov hX, barrier_cov hX, min_add_add_left,
        min_eq_right (le_add_of_nonneg_right (zero_le : 0 ≤ cn)),
        min_eq_left (le_add_of_nonneg_right (zero_le : 0 ≤ cm)), min_self, hmin]
      ring
  set Sx := barrierSurv X b q x with hSx
  set Sy := barrierSurv X b q y with hSy
  set wt : Ω → ℝ≥0∞ := fun ω =>
    Sx.indicator (fun ω => ENNReal.ofReal (Real.exp (2 * X q x ω - 2 * (q : ℝ)))) ω
      * Sy.indicator (fun ω => ENNReal.ofReal (Real.exp (2 * X q y ω - 2 * (q : ℝ)))) ω with hwt
  set gx : Ω → ℝ := barrierGap X b q x with hgx
  set gy : Ω → ℝ := barrierGap X b q y with hgy
  have hwtF : Measurable[barrierPast X q] wt := by
    refine Measurable.mul ?_ ?_
    · exact Measurable.indicator
        (((barrier_past_meas X le_rfl x).const_mul 2).sub_const _).exp.ennreal_ofReal
        (barrier_surv_meas hX.continuous b q x)
    · exact Measurable.indicator
        (((barrier_past_meas X le_rfl y).const_mul 2).sub_const _).exp.ennreal_ofReal
        (barrier_surv_meas hX.continuous b q y)
  have hgxF : Measurable[barrierPast X q] gx := barrier_gap_meas X b q x
  have hgyF : Measurable[barrierPast X q] gy := barrier_gap_meas X b q y
  have hle := barrier_past_le (mΩ := ‹MeasurableSpace Ω›) hXm q
  have hY : Measurable fun ω => (wt ω, gx ω, gy ω) :=
    (hwtF.mono hle le_rfl).prodMk ((hgxF.mono hle le_rfl).prodMk (hgyF.mono hle le_rfl))
  have hYF : Measurable[barrierPast X q] fun ω => (wt ω, gx ω, gy ω) :=
    hwtF.prodMk (hgxF.prodMk hgyF)
  have hV : Measurable fun ω => (Vx ω, Vy ω) := hVxm.prodMk hVym
  have hindep : IndepFun (fun ω => (wt ω, gx ω, gy ω)) (fun ω => (Vx ω, Vy ω)) P := by
    have h := barrier_indep_past hX q s x y
    rw [IndepFun_iff_Indep]
    rw [IndepFun_iff_Indep] at h
    exact indep_of_indep_of_le_left h hYF.comap_le
  have hΦ : Measurable fun p : (ℝ≥0∞ × ℝ × ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) =>
      p.1.1 * (barrierFuture s (p.1.2.1, p.2.1) * barrierFuture s (p.1.2.2, p.2.2)) := by
    refine (measurable_fst.comp measurable_fst).mul
      (((barrierFuture_measurable s).comp ?_).mul ((barrierFuture_measurable s).comp ?_))
    · exact (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_fst.comp measurable_snd)
    · exact (measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd)
  have hlater : ∀ ω, barrierDens X b (q + s) x ω * barrierDens X b (q + s) y ω
      = wt ω * (barrierFuture s (gx ω, Vx ω) * barrierFuture s (gy ω, Vy ω)) := by
    intro ω
    rw [barrierDens_later hX.continuous b q s x ω, barrierDens_later hX.continuous b q s y ω]
    exact mul_mul_mul_comm _ _ _ _
  have hnow : ∀ ω, barrierDens X b q x ω * barrierDens X b q y ω
      = wt ω * (ENNReal.ofReal (gx ω) * ENNReal.ofReal (gy ω)) := by
    intro ω
    rw [barrierDens_now X b q x ω, barrierDens_now X b q y ω]
    exact mul_mul_mul_comm _ _ _ _
  rw [lintegral_congr hlater, lintegral_congr hnow,
    barrier_lintegral_indep P hY hV hindep hΦ]
  refine lintegral_congr fun ω => ?_
  dsimp only
  have hmx : ∀ d : ℝ, Measurable fun v : ℕ → ℝ => barrierFuture s (d, v) := fun d =>
    (barrierFuture_measurable s).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul (wt ω) (show Measurable fun ω' =>
      barrierFuture s (gx ω, Vx ω') * barrierFuture s (gy ω, Vy ω') from
    ((hmx _).comp hVxm).mul ((hmx _).comp hVym))]
  by_cases h : ω ∈ Sx ∧ ω ∈ Sy
  swap
  · have h0 : wt ω = 0 := by
      rw [hwt]
      dsimp only
      rcases not_and_or.1 h with h' | h'
      · rw [Set.indicator_of_notMem h', zero_mul]
      · rw [Set.indicator_of_notMem h', mul_zero]
    rw [h0, zero_mul, zero_mul]
  have hmean : ∀ (z : E4) (d : ℝ), 0 ≤ d →
      ∫⁻ ω', barrierFuture s (d, barrierIncr X q s z ω') ∂P = ENNReal.ofReal d := by
    intro z d hd
    exact barrier_future_mean h1 h3 P (fun u ω => X (q + u) z ω - X q z ω)
      (barrier_brownian hX hκ0 q z) (fun u => (hXm _ _).sub (hXm _ _))
      (fun ω => ((barrier_pathCont hX.continuous z ω).comp
        (continuous_const.add continuous_id)).sub continuous_const) s d hd
  have hprod : ∫⁻ ω', barrierFuture s (gx ω, Vx ω') * barrierFuture s (gy ω, Vy ω') ∂P
      = (∫⁻ ω', barrierFuture s (gx ω, Vx ω') ∂P)
        * ∫⁻ ω', barrierFuture s (gy ω, Vy ω') ∂P :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun ((hmx _).comp hVxm)
      ((hmx _).comp hVym) (hVxy.comp (hmx _) (hmx _))
  rw [hprod, hVx, hVy, hmean x (gx ω) (barrier_gap_nonneg h.1),
    hmean y (gy ω) (barrier_gap_nonneg h.2)]

/-- `r⁻²` times the weight is integrable near the origin in dimension four. -/
private lemma M02_energy_integrable (R : ℝ) (hR : 1 ≤ R) (ρ : ℝ) :
    ∫⁻ z in Metric.ball (0 : E4) ρ,
      ENNReal.ofReal ((‖z‖ ^ 2)⁻¹ * M02_energy_weight R ‖z‖) < ∞ := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hint : IntegrableOn (fun z : E4 => (‖z‖ ^ 2)⁻¹ * M02_energy_weight R ‖z‖)
      (Metric.ball 0 ρ) := by
    refine (integrableOn_fun_norm_addHaar volume
      (f := fun y => (y ^ 2)⁻¹ * M02_energy_weight R y) (r := ρ)).2 ?_
    rw [finrank_euclideanSpace_fin]
    have hsmall : IntegrableOn (fun y : ℝ => y ^ (4 - 1) • ((y ^ 2)⁻¹ * M02_energy_weight R y))
        (Set.Ioc 0 R) := by
      set g : ℝ → ℝ := fun y => if y ≤ 0 then 0 else
        2 * (Real.sqrt (1 + (Real.log R - Real.log y)))⁻¹ with hg
      set g' : ℝ → ℝ := fun y => y⁻¹ * ((Real.sqrt (1 + (Real.log R - Real.log y))) ^ 3)⁻¹
        with hg'
      have hu : ∀ y, 0 < y → y ≤ R → 1 ≤ 1 + (Real.log R - Real.log y) := by
        intro y hy hyR
        have := Real.log_le_log hy hyR
        linarith
      have hgpos : ∀ y, 0 < y → g y = 2 * (Real.sqrt (1 + (Real.log R - Real.log y)))⁻¹ :=
        fun y hy => by
          rw [hg]
          exact ite_eq_right (not_le.2 hy)
      have hderiv : ∀ y ∈ Set.Ioo 0 R, HasDerivAt g (g' y) y := by
        intro y hy
        have hu1 := hu y hy.1 hy.2.le
        have hupos : 0 < 1 + (Real.log R - Real.log y) := by linarith
        have hs : Real.sqrt (1 + (Real.log R - Real.log y)) ≠ 0 :=
          (Real.sqrt_pos.2 hupos).ne'
        have d1 := ((Real.hasDerivAt_log hy.1.ne').const_sub (Real.log R)).const_add 1
        have d2 := ((d1.sqrt hupos.ne').inv hs).const_mul 2
        have d3 : HasDerivAt g (2 * (-(-y⁻¹ / (2 * Real.sqrt (1 + (Real.log R - Real.log y))))
            / Real.sqrt (1 + (Real.log R - Real.log y)) ^ 2)) y := by
          refine d2.congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hy.1] with z hz
          exact hgpos z hz
        refine d3.congr_deriv ?_
        rw [hg']
        dsimp only
        field_simp
      have hcont : ContinuousOn g (Set.Icc 0 R) := by
        intro y hy
        rcases hy.1.eq_or_lt with h | h
        · subst h
          refine continuousWithinAt_sdiff_self.1 ?_
          have hsub : Set.Icc (0 : ℝ) R \ {0} ⊆ Set.Ioi 0 := fun z hz =>
            lt_of_le_of_ne hz.1.1 (Ne.symm hz.2)
          refine ContinuousWithinAt.mono ?_ hsub
          have hlog : Tendsto (fun z => 1 + (Real.log R - Real.log z)) (𝓝[>] 0) atTop := by
            refine tendsto_atTop_add_const_left _ 1 ?_
            refine tendsto_atTop_add_const_left _ (Real.log R) ?_
            exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
          have h0 := ((Real.tendsto_sqrt_atTop.comp hlog).inv_tendsto_atTop).const_mul (2 : ℝ)
          rw [mul_zero] at h0
          have e0 : g 0 = 0 := by
            rw [hg]
            exact ite_eq_left le_rfl
          unfold ContinuousWithinAt
          rw [e0]
          refine h0.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact (hgpos z hz).symm
        · have hupos : 0 < 1 + (Real.log R - Real.log y) := by linarith [hu y h hy.2]
          have hc : ContinuousAt
              (fun z => 2 * (Real.sqrt (1 + (Real.log R - Real.log z)))⁻¹) y :=
            (((continuousAt_const.add (continuousAt_const.sub
              (Real.continuousAt_log h.ne'))).sqrt).inv₀ (Real.sqrt_pos.2 hupos).ne').const_mul 2
          refine (hc.congr ?_).continuousWithinAt
          filter_upwards [Ioi_mem_nhds h] with z hz
          exact (hgpos z hz).symm
      have hg'int : IntegrableOn g' (Set.Ioc 0 R) :=
        intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv fun y hy =>
          mul_nonneg (inv_nonneg.2 hy.1.le) (inv_nonneg.2 (pow_nonneg (Real.sqrt_nonneg _) 3))
      have hR2 : IntegrableOn (fun y => R ^ 2 * g' y) (Set.Ioc 0 R) := hg'int.const_mul (R ^ 2)
      refine hR2.congr_fun (fun y hy => ?_) measurableSet_Ioc
      have hy0 : 0 < y := hy.1
      have hm : max 1 (R / y) = R / y := max_eq_right ((one_le_div hy0).2 hy.2)
      rw [hg']
      dsimp only
      rw [M02_energy_weight, hm, Real.log_div hR0.ne' hy0.ne', smul_eq_mul]
      field_simp
    have hbig : IntegrableOn (fun y : ℝ => y ^ (4 - 1) • ((y ^ 2)⁻¹ * M02_energy_weight R y))
        (Set.Icc R ρ) := by
      have h : IntegrableOn (fun y : ℝ => y) (Set.Icc R ρ) :=
        continuous_id.continuousOn.integrableOn_compact isCompact_Icc
      refine h.congr_fun (fun y hy => ?_) measurableSet_Icc
      have hy0 : 0 < y := lt_of_lt_of_le hR0 hy.1
      have hm : max 1 (R / y) = 1 := max_eq_left ((div_le_one hy0).2 hy.1)
      dsimp only
      rw [M02_energy_weight, hm, Real.log_one, add_zero, Real.sqrt_one, smul_eq_mul]
      field_simp
    refine (hsmall.union hbig).mono_set fun y hy => ?_
    rcases le_total y R with h | h
    · exact Or.inl ⟨hy.1, h⟩
    · exact Or.inr ⟨h, hy.2.le⟩
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
    mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (M02_energy_weight_nonneg _ _))).1
    hint.hasFiniteIntegral

theorem M02_energy_holds (h1 : P03_killed) (h2 : S02_range) (h3 : P08_tilt)
    (h7 : S07_kappa) (h9 : P09_killedBound) : M02_energy := by
  intro χ hχ Ω _ P _ X F hin b hb ρ
  have hX := hin.scale
  obtain ⟨R, hR1, -, hRκ⟩ := h2 χ hχ
  obtain ⟨hκc, hκ0, Cκ, hCκ⟩ := h7 χ hχ
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  set A : ℝ := max Cκ 0 * R ^ 2 with hA
  have hA0 : 0 ≤ A := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  set C2 : ℝ := 2 * max 3 (18 * Real.sqrt (2 / Real.pi) * (b + 3 * A)) * (1 + 2 * A)
    * Real.exp (2 * b + 21 * A) with hC2
  have hC20 : 0 ≤ C2 := by
    have : (0 : ℝ) ≤ max 3 (18 * Real.sqrt (2 / Real.pi) * (b + 3 * A)) :=
      le_trans (by norm_num) (le_max_left _ _)
    refine mul_nonneg (mul_nonneg (mul_nonneg zero_le_two this) (by linarith))
      (Real.exp_pos _).le
  -- the two-point bound
  have htwo : ∀ (k : ℕ) (x y : E4), x ≠ y →
      ∫⁻ ω, barrierDens X b k x ω * barrierDens X b k y ω ∂P
        ≤ ENNReal.ofReal (C2 * M02_energy_weight R ‖x - y‖) := by
    intro k x y hxy
    set r : ℝ := ‖x - y‖ with hr
    have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    set L : ℝ := Real.log (max 1 (R / r)) with hL
    have hm1 : (1 : ℝ) ≤ max 1 (R / r) := le_max_left _ _
    have hL0 : 0 ≤ L := Real.log_nonneg hm1
    have heL : Real.exp L = max 1 (R / r) := Real.exp_log (lt_of_lt_of_le one_pos hm1)
    set q : ℝ≥0 := min (k : ℝ≥0) L.toNNReal with hq
    have hqk : q ≤ (k : ℝ≥0) := min_le_left _ _
    have hqL : (q : ℝ) ≤ L := by
      have h : q ≤ L.toNNReal := min_le_right _ _
      have h' := NNReal.coe_le_coe.2 h
      rwa [Real.coe_toNNReal _ hL0] at h'
    have hsum : q + ((k : ℝ≥0) - q) = k := add_tsub_cancel_of_le hqk
    have hfar : ∀ u : ℝ, (q : ℝ) < u → u ≤ (q : ℝ) + ((k : ℝ≥0) - q : ℝ≥0) →
        kappa χ (Real.exp u • (x - y)) = 0 := by
      intro u hu1 hu2
      have hqk' : q < (k : ℝ≥0) := by
        rw [← NNReal.coe_add, hsum] at hu2
        exact NNReal.coe_lt_coe.1 (hu1.trans_le hu2)
      have hqeq : (q : ℝ) = L := by
        have h : q = L.toNNReal := by
          rcases min_choice (k : ℝ≥0) L.toNNReal with h | h
          · exact absurd (hq.trans h) hqk'.ne
          · exact hq.trans h
        rw [h, Real.coe_toNNReal _ hL0]
      refine hRκ _ ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← hr]
      have h4 : R / r < Real.exp u := by
        refine lt_of_le_of_lt (le_max_right 1 (R / r)) ?_
        rw [← heL]
        exact Real.exp_lt_exp.2 (hqeq ▸ hu1)
      exact (div_lt_iff₀ hr0).1 h4
    have hstop := M02_energy_stop h1 h3 P X hX hκ0 b q ((k : ℝ≥0) - q) x y hfar hκc
    rw [hsum] at hstop
    rw [hstop]
    have hδ0 : ∀ s : ℝ, 0 ≤ 1 - kappa χ (Real.exp s • (x - y)) := fun s => (hCκ _).1
    have hδA : ∀ l : ℝ≥0, l ≤ q →
        ∫ s in (0 : ℝ)..l, (1 - kappa χ (Real.exp s • (x - y))) ≤ A := by
      intro l hl
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ l) with h | h
      · rw [← h, NNReal.coe_zero, intervalIntegral.integral_same]
        exact hA0
      have hlL : (l : ℝ) ≤ L := (NNReal.coe_le_coe.2 hl).trans hqL
      have hLpos : 0 < L := lt_of_lt_of_le (NNReal.coe_pos.2 h) hlL
      have hRr : max 1 (R / r) = R / r := by
        refine max_eq_right (le_of_not_gt fun hlt => ?_)
        rw [hL, max_eq_left hlt.le, Real.log_one] at hLpos
        exact lt_irrefl _ hLpos
      have hle : ∀ s : ℝ, 1 - kappa χ (Real.exp s • (x - y))
          ≤ max Cκ 0 * r ^ 2 * Real.exp (2 * s) := by
        intro s
        refine (hCκ _).2.trans ?_
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← hr, mul_pow,
          ← Real.exp_nat_mul]
        calc Cκ * (Real.exp ((2 : ℕ) * s) * r ^ 2)
            ≤ max Cκ 0 * (Real.exp ((2 : ℕ) * s) * r ^ 2) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          _ = max Cκ 0 * r ^ 2 * Real.exp (2 * s) := by
              push_cast
              ring
      have hc : Continuous fun s : ℝ => 1 - kappa χ (Real.exp s • (x - y)) :=
        continuous_const.sub (hκc.comp (Real.continuous_exp.smul continuous_const))
      have hc2 : Continuous fun s : ℝ => max Cκ 0 * r ^ 2 * Real.exp (2 * s) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      refine (intervalIntegral.integral_mono_on l.coe_nonneg (hc.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _) fun s _ => hle s).trans ?_
      have hexp : ∫ s in (0 : ℝ)..l, Real.exp (2 * s) = (Real.exp (2 * l) - 1) / 2 := by
        rw [intervalIntegral.integral_comp_mul_left (fun u => Real.exp u) two_ne_zero,
          integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
        ring
      rw [intervalIntegral.integral_const_mul, hexp]
      have h5 : Real.exp (2 * l) ≤ (R / r) ^ 2 := by
        rw [← hRr, ← heL, ← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
      have h6 : r ^ 2 * (R / r) ^ 2 = R ^ 2 := by
        rw [← mul_pow, mul_div_cancel₀ _ hr0.ne']
      have h7' : (Real.exp (2 * l) - 1) / 2 ≤ (R / r) ^ 2 := by
        nlinarith [sq_nonneg (R / r), Real.exp_pos (2 * (l : ℝ))]
      calc max Cκ 0 * r ^ 2 * ((Real.exp (2 * l) - 1) / 2)
          ≤ max Cκ 0 * r ^ 2 * (R / r) ^ 2 :=
            mul_le_mul_of_nonneg_left h7' (mul_nonneg (le_max_right _ _) (sq_nonneg _))
        _ = A := by rw [hA, mul_assoc, h6]
    refine (M02_energy_atq h1 h3 h9 P X hX hκc hκ0 b hb A hA0 q x y hδ0 hδA).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← hC2]
    refine mul_le_mul_of_nonneg_left ?_ hC20
    refine (M02_energy_mono q.coe_nonneg hqL).trans_eq ?_
    rw [M02_energy_weight, ← hL, ← heL, ← Real.exp_nat_mul]
    norm_num
  -- the integral over the two balls
  set S : Set E4 := Metric.closedBall 0 ρ with hS
  set h : E4 → ℝ≥0∞ := fun z => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹ * M02_energy_weight R ‖z‖) with hh
  set ρ' : ℝ := 2 * |ρ| + 1 with hρ'
  set I : ℝ≥0∞ := ∫⁻ z in Metric.ball (0 : E4) ρ', h z with hI
  have hItop : I < ∞ := M02_energy_integrable R hR1 ρ'
  have hhm : Measurable h := by
    have hm : Measurable fun z : E4 => max 1 (R / ‖z‖) :=
      measurable_const.max (measurable_const.div measurable_norm)
    exact (((measurable_norm.pow_const 2).inv).mul
      ((hm.pow_const 2).mul
        ((((hm.log.const_add 1).sqrt).pow_const 3).inv))).ennreal_ofReal
  set J : ℝ≥0∞ := ENNReal.ofReal C2 * I * volume S with hJ
  have hJtop : J ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hItop.ne)
      (measure_closedBall_lt_top).ne
  refine ⟨J.toReal, fun k => ?_⟩
  rw [ENNReal.ofReal_toReal hJtop]
  set w : E4 → E4 → ℝ≥0∞ := fun x y => (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ with hw
  have hwm : Measurable fun p : E4 × E4 => w p.1 p.2 :=
    (((measurable_fst.sub measurable_snd).norm.pow_const 2).ennreal_ofReal).inv
  set d : E4 → Ω → ℝ≥0∞ := fun x ω => barrierDens X b k x ω with hd
  have hdm : Measurable fun p : E4 × Ω => d p.1 p.2 :=
    barrierDens_measurable hX.continuous b k fun l _ x => hX.measurable l x
  have hdx : ∀ ω, Measurable fun x => d x ω := fun ω => hdm.comp measurable_prodMk_right
  have hdω : ∀ x, Measurable fun ω => d x ω := fun x => hdm.comp measurable_prodMk_left
  have hinner : ∀ ω, ∫⁻ x in S, ∫⁻ y in S, w x y ∂approxMeasure X b k ω
        ∂approxMeasure X b k ω
      = ∫⁻ x in S, ∫⁻ y in S, d x ω * (d y ω * w x y) := by
    intro ω
    rw [barrier_approxMeasure]
    have e : ∀ x, ∫⁻ y in S, w x y ∂(volume.withDensity fun x => barrierDens X b k x ω)
        = ∫⁻ y in S, d y ω * w x y := fun x =>
      setLIntegral_withDensity_eq_setLIntegral_mul volume (hdx ω)
        (hwm.comp measurable_prodMk_left) measurableSet_closedBall
    simp_rw [e]
    have hm : Measurable fun p : E4 × E4 => d p.2 ω * w p.1 p.2 :=
      ((hdx ω).comp measurable_snd).mul hwm
    have hg : Measurable fun x => ∫⁻ y in S, d y ω * w x y := hm.lintegral_prod_right'
    refine (setLIntegral_withDensity_eq_setLIntegral_mul volume (hdx ω) hg
      measurableSet_closedBall).trans (lintegral_congr fun x => ?_)
    exact (lintegral_const_mul (d x ω) (hm.comp measurable_prodMk_left)).symm
  rw [lintegral_congr hinner]
  have hF : Measurable fun p : (Ω × E4) × E4 =>
      d p.1.2 p.1.1 * (d p.2 p.1.1 * w p.1.2 p.2) := by
    have h1' : Measurable fun p : (Ω × E4) × E4 => d p.1.2 p.1.1 :=
      Measurable.comp (g := fun q : E4 × Ω => d q.1 q.2)
        (f := fun p : (Ω × E4) × E4 => (p.1.2, p.1.1)) hdm (by fun_prop)
    have h2' : Measurable fun p : (Ω × E4) × E4 => d p.2 p.1.1 :=
      Measurable.comp (g := fun q : E4 × Ω => d q.1 q.2)
        (f := fun p : (Ω × E4) × E4 => (p.2, p.1.1)) hdm (by fun_prop)
    have h3' : Measurable fun p : (Ω × E4) × E4 => w p.1.2 p.2 :=
      Measurable.comp (g := fun q : E4 × E4 => w q.1 q.2)
        (f := fun p : (Ω × E4) × E4 => (p.1.2, p.2)) hwm (by fun_prop)
    exact h1'.mul (h2'.mul h3')
  have hF1 : Measurable fun p : Ω × E4 => ∫⁻ y in S, d p.2 p.1 * (d y p.1 * w p.2 y) :=
    hF.lintegral_prod_right'
  rw [lintegral_lintegral_swap (μ := P) (ν := volume.restrict S)
    (f := fun ω x => ∫⁻ y in S, d x ω * (d y ω * w x y)) hF1.aemeasurable]
  have hbound : ∀ x ∈ S, ∫⁻ ω, (∫⁻ y in S, d x ω * (d y ω * w x y)) ∂P
      ≤ ENNReal.ofReal C2 * I := by
    intro x hx
    have hF2 : Measurable fun p : Ω × E4 => d x p.1 * (d p.2 p.1 * w x p.2) :=
      ((hdω x).comp measurable_fst).mul
        ((hdm.comp (measurable_snd.prodMk measurable_fst)).mul
          ((hwm.comp measurable_prodMk_left).comp measurable_snd))
    rw [lintegral_lintegral_swap (μ := P) (ν := volume.restrict S)
      (f := fun ω y => d x ω * (d y ω * w x y)) hF2.aemeasurable]
    have hle : ∀ᵐ y ∂volume.restrict S, ∫⁻ ω, d x ω * (d y ω * w x y) ∂P
        ≤ ENNReal.ofReal C2 * (Metric.ball (0 : E4) ρ').indicator h (x - y) := by
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume x),
        ae_restrict_mem measurableSet_closedBall] with y hy hyS
      have hr0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy))
      have hmem : x - y ∈ Metric.ball (0 : E4) ρ' := by
        rw [mem_ball_zero_iff]
        have hx' : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.1 hx
        have hy' : ‖y‖ ≤ ρ := mem_closedBall_zero_iff.1 hyS
        have := norm_sub_le x y
        have := le_abs_self ρ
        rw [hρ']; linarith
      have e : ∀ ω, d x ω * (d y ω * w x y) = (d x ω * d y ω) * w x y := fun ω =>
        (mul_assoc _ _ _).symm
      have hm : Measurable fun ω => d x ω * d y ω := (hdω x).mul (hdω y)
      rw [lintegral_congr e, lintegral_mul_const _ hm, Set.indicator_of_mem hmem]
      refine (mul_le_mul' (htwo k x y (Ne.symm hy)) le_rfl).trans_eq ?_
      simp only [hw, hh]
      rw [← ENNReal.ofReal_inv_of_pos (pow_pos hr0 2),
        ← ENNReal.ofReal_mul (mul_nonneg hC20 (M02_energy_weight_nonneg _ _)),
        ← ENNReal.ofReal_mul hC20]
      congr 1
      ring
    refine (lintegral_mono_ae hle).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    have hind : Measurable ((Metric.ball (0 : E4) ρ').indicator h) :=
      hhm.indicator measurableSet_ball
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_sub_left_eq_self ((Metric.ball (0 : E4) ρ').indicator h) x,
      lintegral_indicator measurableSet_ball, hI]
  refine (setLIntegral_mono' measurableSet_closedBall hbound).trans_eq ?_
  rw [setLIntegral_const, hJ]

end D4
