-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Chaining under the tilt (l.981-997).

The difference of the paths at `y` and at `x` is a centred Gaussian process with
independent increments, and its variance `v` is Lipschitz.  Its dyadic grid is
taken in the clock `v`.  The tilt by `h_n(x)` removes the drift, a second tilt
by each edge of the grid costs the factor `exp (-θ² / (2 w))`, and the barrier
probability of Brownian motion is read from the killed density.
-/
import D4.Pieces.Charge
import D4.Pieces.Scales
import LatticeProb.Prob.BrownianPathLaws.BrownianMotionExistsHolds

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

namespace C12

/-! ### Laws of centred Gaussian families -/

section Laws

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private lemma mean_lin {Ξ I : Type*} [MeasurableSpace Ξ] [Fintype I] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (L : StrongDual ℝ (I → ℝ)) (c : I → ℝ)
    (hL : ∀ v : I → ℝ, L v = ∑ i, c i * v i) (Z : I → Ξ → ℝ) (hZ : ∀ i, MemLp (Z i) 2 ν)
    (hZ0 : ∀ i, ∫ ω, Z i ω ∂ν = 0) : ∫ v, L v ∂(ν.map (fun ω i => Z i ω)) = 0 := by
  have hm : AEMeasurable (fun ω i => Z i ω) ν :=
    AEMeasurable.of_eval fun i => (hZ i).aestronglyMeasurable.aemeasurable
  rw [integral_map hm L.continuous.aestronglyMeasurable]
  simp only [hL]
  rw [integral_finsetSum _ fun i _ => ((hZ i).integrable (by norm_num)).const_mul _]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hZ0 i, mul_zero]

private lemma var_lin {Ξ I : Type*} [MeasurableSpace Ξ] [Fintype I] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (L : StrongDual ℝ (I → ℝ)) (c : I → ℝ)
    (hL : ∀ v : I → ℝ, L v = ∑ i, c i * v i) (Z : I → Ξ → ℝ) (hZ : ∀ i, MemLp (Z i) 2 ν) :
    Var[L; ν.map (fun ω i => Z i ω)] = ∑ i, ∑ j, c i * (c j * cov[Z i, Z j; ν]) := by
  have hm : AEMeasurable (fun ω i => Z i ω) ν :=
    AEMeasurable.of_eval fun i => (hZ i).aestronglyMeasurable.aemeasurable
  rw [variance_map L.continuous.aemeasurable hm]
  have : (L ∘ fun ω i => Z i ω) = fun ω => ∑ i, c i * Z i ω := by
    funext ω; simp [hL]
  rw [this, variance_fun_sum fun i => (hZ i).const_mul (c i)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]

private lemma map_eq_fin {I : Type*} [Fintype I] (X : I → Ω → ℝ) (Y : I → Ω' → ℝ)
    (hX : HasGaussianLaw (fun ω i => X i ω) P) (hY : HasGaussianLaw (fun ω i => Y i ω) Q)
    (hX2 : ∀ i, MemLp (X i) 2 P) (hY2 : ∀ i, MemLp (Y i) 2 Q)
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hY0 : ∀ i, ∫ ω, Y i ω ∂Q = 0)
    (hc : ∀ i j, cov[X i, X j; P] = cov[Y i, Y j; Q]) :
    P.map (fun ω i => X i ω) = Q.map (fun ω i => Y i ω) := by
  classical
  have := hX.isGaussian_map
  have := hY.isGaussian_map
  apply Measure.ext_of_charFunDual
  ext L
  set c : I → ℝ := fun i => L (fun j => if i = j then 1 else 0) with hcdef
  have hL : ∀ v : I → ℝ, L v = ∑ i, c i * v i := by
    intro v
    have h1 := LinearMap.pi_apply_eq_sum_univ (L : (I → ℝ) →ₗ[ℝ] ℝ) v
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, integral_complex_ofReal,
    integral_complex_ofReal, mean_lin P L c hL X hX2 hX0, mean_lin Q L c hL Y hY2 hY0,
    var_lin P L c hL X hX2, var_lin Q L c hL Y hY2]
  simp only [hc]

private lemma map_eq_process {T : Type*} (X : T → Ω → ℝ) (Y : T → Ω' → ℝ)
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y Q)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, AEMeasurable (Y t) Q)
    (hX2 : ∀ t, MemLp (X t) 2 P) (hY2 : ∀ t, MemLp (Y t) 2 Q)
    (hX0 : ∀ t, ∫ ω, X t ω ∂P = 0) (hY0 : ∀ t, ∫ ω, Y t ω ∂Q = 0)
    (hc : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; Q]) [Countable T] :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) := by
  have h1 := isProjectiveLimit_map (P := P) (X := X)
    (AEMeasurable.of_eval fun t => (hXm t).aemeasurable)
  have h2 := isProjectiveLimit_map (P := Q) (X := Y) (AEMeasurable.of_eval hYm)
  have h3 : (fun I : Finset T => P.map (fun ω => I.restrict (X · ω))) =
      fun I : Finset T => Q.map (fun ω => I.restrict (Y · ω)) := by
    funext I
    exact map_eq_fin (fun i : I => X i) (fun i : I => Y i) (hX.hasGaussianLaw I)
      (hY.hasGaussianLaw I) (fun i => hX2 _) (fun i => hY2 _) (fun i => hX0 _) (fun i => hY0 _)
      (fun i j => hc _ _)
  rw [h3] at h1
  exact h1.unique h2

end Laws

/-! ### Elementary facts -/

/-- A continuous function bounded at the rationals of `[0,1]` is bounded on `[0,1]`. -/
private lemma le_of_rat {φ : ℝ → ℝ} (hφ : Continuous φ) {c : ℝ}
    (h : ∀ q : Set.Icc (0 : ℚ) 1, φ ((q : ℚ) : ℝ) ≤ c) : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≤ c := by
  have h1 : Set.Ioo (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ) ⊆ {t | φ t ≤ c} := by
    rintro t ⟨ht, q, rfl⟩
    have h0 : (0 : ℚ) ≤ q := by exact_mod_cast ht.1.le
    have h1 : q ≤ 1 := by exact_mod_cast ht.2.le
    exact h ⟨q, h0, h1⟩
  have h2 : Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1 ∩ Set.range ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
  have h3 : closure (Set.Ioo (0 : ℝ) 1) ⊆ {t | φ t ≤ c} :=
    closure_minimal (h2.trans (closure_minimal h1 (isClosed_le hφ continuous_const)))
      (isClosed_le hφ continuous_const)
  rw [closure_Ioo zero_ne_one] at h3
  exact fun t ht => h3 ht

/-- Dyadic chaining: bounds on all edges bound the values at the dyadic points. -/
private lemma chain (f : ℝ → ℝ) (V c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) (h0 : f 0 = 0)
    (he : ∀ i k : ℕ, k < 2 ^ i →
      |f (((k : ℝ) + 1) * V / 2 ^ i) - f ((k : ℝ) * V / 2 ^ i)| ≤ c * r ^ i) :
    ∀ m k : ℕ, k ≤ 2 ^ m → |f ((k : ℝ) * V / 2 ^ m)| ≤ c * ∑ i ∈ Finset.range (m + 1), r ^ i := by
  intro m
  induction m with
  | zero =>
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by simpa using hk) with rfl | rfl
    · simpa [h0] using hc
    · simpa [h0] using he 0 0 (by simp)
  | succ m ih =>
    intro k hk
    have hhalf : ∀ j : ℕ, ((2 * j : ℕ) : ℝ) * V / 2 ^ (m + 1) = (j : ℝ) * V / 2 ^ m := by
      intro j
      rw [pow_succ]; push_cast; field_simp
    have hmono : c * ∑ i ∈ Finset.range (m + 1), r ^ i ≤
        c * ∑ i ∈ Finset.range (m + 1 + 1), r ^ i := by
      rw [Finset.sum_range_succ _ (m + 1), mul_add]
      exact le_add_of_nonneg_right (mul_nonneg hc (pow_nonneg hr _))
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hj : j ≤ 2 ^ m := by rw [pow_succ] at hk; omega
      rw [hhalf]
      exact (ih j hj).trans hmono
    · have hj : j ≤ 2 ^ m := by rw [pow_succ] at hk; omega
      have hj' : 2 * j < 2 ^ (m + 1) := by omega
      have e1 := he (m + 1) (2 * j) hj'
      have e2 := ih j hj
      rw [← hhalf j] at e2
      have e3 : ((2 * j + 1 : ℕ) : ℝ) = ((2 * j : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e3, Finset.sum_range_succ _ (m + 1), mul_add]
      have e4 := abs_sub_abs_le_abs_sub (f ((((2 * j : ℕ) : ℝ) + 1) * V / 2 ^ (m + 1)))
        (f (((2 * j : ℕ) : ℝ) * V / 2 ^ (m + 1)))
      linarith

/-- The sum over the levels of the grid. -/
private lemma tsum_tail {A ρ : ℝ} (hA : 10 ≤ A) (hρ : 7 / 5 ≤ ρ) :
    ∑' i : ℕ, ENNReal.ofReal (2 ^ i * 2 * Real.exp (-(A * ρ ^ i))) ≤
      ENNReal.ofReal (4 * Real.exp (-A)) := by
  have hterm : ∀ i : ℕ, 2 ^ i * 2 * Real.exp (-(A * ρ ^ i)) ≤
      2 * Real.exp (-A) * (1 / 2) ^ i := by
    intro i
    have h1 : 1 + (i : ℝ) * (2 / 5) ≤ ρ ^ i := by
      have h2 := one_add_mul_le_pow (a := (2 / 5 : ℝ)) (by norm_num) i
      exact h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) i)
    have h3 : Real.exp (-(A * ρ ^ i)) ≤ Real.exp (-A) * (1 / 4) ^ i := by
      have h4 : -(A * ρ ^ i) ≤ -A + (i : ℝ) * (-4) := by
        have h5 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ A)
        have h6 : (0 : ℝ) ≤ (i : ℝ) * (A - 10) := mul_nonneg (Nat.cast_nonneg i) (by linarith)
        nlinarith
      have h7 : Real.exp (-4) ≤ 1 / 4 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (4 : ℝ)])
      calc Real.exp (-(A * ρ ^ i)) ≤ Real.exp (-A + (i : ℝ) * (-4)) := Real.exp_le_exp.2 h4
        _ = Real.exp (-A) * Real.exp (-4) ^ i := by rw [Real.exp_add, Real.exp_nat_mul]
        _ ≤ Real.exp (-A) * (1 / 4) ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h7 i) (Real.exp_pos _).le
    calc 2 ^ i * 2 * Real.exp (-(A * ρ ^ i)) ≤ 2 ^ i * 2 * (Real.exp (-A) * (1 / 4) ^ i) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * Real.exp (-A) * (2 * (1 / 4)) ^ i := by rw [mul_pow]; ring
      _ = 2 * Real.exp (-A) * (1 / 2) ^ i := by norm_num
  have hs : Summable fun i : ℕ => 2 * Real.exp (-A) * (1 / 2 : ℝ) ^ i :=
    summable_geometric_two.mul_left _
  calc ∑' i : ℕ, ENNReal.ofReal (2 ^ i * 2 * Real.exp (-(A * ρ ^ i)))
      ≤ ∑' i : ℕ, ENNReal.ofReal (2 * Real.exp (-A) * (1 / 2) ^ i) :=
        ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (hterm i)
    _ = ENNReal.ofReal (∑' i : ℕ, 2 * Real.exp (-A) * (1 / 2) ^ i) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs).symm
    _ = ENNReal.ofReal (4 * Real.exp (-A)) := by
        rw [tsum_mul_left, tsum_geometric_two]; ring_nf

/-! ### The barrier probability -/

private lemma density_le {t b r : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    killedDensity t b r ≤ b * r * t ^ (-(3 : ℝ) / 2) := by
  have hexp : Real.exp (-(b - r) ^ 2 / (2 * t)) - Real.exp (-(b + r) ^ 2 / (2 * t)) ≤
      2 * b * r / t := by
    set u := (b - r) ^ 2 / (2 * t) with hu
    set d := 2 * b * r / t with hd
    have h1 : -(b - r) ^ 2 / (2 * t) = -u := by rw [hu]; ring
    have h2 : -(b + r) ^ 2 / (2 * t) = -u + -d := by rw [hu, hd]; field_simp; ring
    have hu0 : 0 ≤ u := by positivity
    have hd0 : 0 ≤ d := by positivity
    rw [h1, h2, Real.exp_add]
    have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : 1 - d ≤ Real.exp (-d) := by
      have := Real.add_one_le_exp (-d); linarith
    have h5 : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [Real.exp_pos (-u)]
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h2pi : 2 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hpow : t ^ (-(3 : ℝ) / 2) = (t * Real.sqrt t)⁻¹ := by
    rw [neg_div, Real.rpow_neg ht.le]
    congr 1
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  unfold killedDensity
  rw [hpow, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) t, mul_inv]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹ *
        (Real.exp (-(b - r) ^ 2 / (2 * t)) - Real.exp (-(b + r) ^ 2 / (2 * t)))
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹ * (2 * b * r / t) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ (2 : ℝ)⁻¹ * (Real.sqrt t)⁻¹ * (2 * b * r / t) := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2pi
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity))
          (by positivity)
    _ = b * r * (t * Real.sqrt t)⁻¹ := by field_simp

/-- `eq:killed` for a Brownian motion, without drift: below `b` up to time `t`
and ending above `-d`. -/
private lemma brownian_barrier (h4 : P03_killed) {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (b d : ℝ) (hb : 0 < b)
    (t : ℝ≥0) (ht : 0 < t) (E : Set Ω)
    (hE : ∀ᵐ ω ∂Q, ω ∈ E → (∀ s ≤ t, B s ω ≤ b) ∧ -d ≤ B t ω) :
    Q E ≤ ENNReal.ofReal (b * (max (b + d) 0) ^ 2 * (t : ℝ) ^ (-(3 : ℝ) / 2)) := by
  set g : ℝ → ℝ≥0∞ := (Set.Iic (b + d)).indicator 1 with hg
  have hgm : Measurable g := measurable_const.indicator measurableSet_Iic
  set F : Set Ω := {ω | ∀ s ≤ t, B s ω - 0 * (s : ℝ) ≤ b} with hF
  have hBm : AEMeasurable (fun ω => g (b + 0 * (t : ℝ) - B t ω)) (Q.restrict F) :=
    hgm.comp_aemeasurable
      ((aemeasurable_const.sub (hB.toIsPreBrownianReal.aemeasurable t)).restrict)
  have h1 : Q E ≤ ∫⁻ ω in F, g (b + 0 * (t : ℝ) - B t ω) ∂Q := by
    have h2 : Q E ≤ Q.restrict F {ω | 1 ≤ g (b + 0 * (t : ℝ) - B t ω)} := by
      refine le_trans (measure_mono_ae ?_) (Measure.le_restrict_apply _ _)
      filter_upwards [hE] with ω hω
      intro hωE
      have h3 := hω hωE
      refine ⟨?_, ?_⟩
      · have h5 : b + 0 * (t : ℝ) - B t ω ∈ Set.Iic (b + d) := by
          simp only [Set.mem_Iic, zero_mul, add_zero]
          linarith [h3.2]
        show 1 ≤ g (b + 0 * (t : ℝ) - B t ω)
        rw [hg, Set.indicator_of_mem h5]
        simp
      · intro s hs
        simpa using h3.1 s hs
    refine h2.trans ?_
    have := mul_meas_ge_le_lintegral₀ hBm 1
    rwa [one_mul] at this
  rw [h4 Ω Q B hB 0 b t hb ht g hgm] at h1
  refine h1.trans ?_
  set M := max (b + d) 0 with hM
  set K := b * M * (t : ℝ) ^ (-(3 : ℝ) / 2) with hK
  have htr : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hK0 : 0 ≤ K := by
    have : 0 ≤ M := le_max_right _ _
    positivity
  have h6 : ∫⁻ r in Set.Ioi 0, ENNReal.ofReal
        (Real.exp (0 * (r - b) - 0 ^ 2 * (t : ℝ) / 2) * killedDensity t b r) * g r
      ≤ ∫⁻ r in Set.Ioi 0, (Set.Iic (b + d)).indicator (fun _ => ENNReal.ofReal K) r := by
    refine setLIntegral_mono (measurable_const.indicator measurableSet_Iic) fun r hr => ?_
    by_cases hrd : r ∈ Set.Iic (b + d)
    · rw [hg, Set.indicator_of_mem hrd, Set.indicator_of_mem hrd]
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        sub_zero, Real.exp_zero, one_mul, Pi.one_apply, mul_one]
      refine ENNReal.ofReal_le_ofReal ((density_le htr hb.le (le_of_lt hr)).trans ?_)
      have hrM : r ≤ M := le_trans hrd (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrM hb.le) (by positivity)
    · rw [hg, Set.indicator_of_notMem hrd, mul_zero]
      exact zero_le
  refine h6.trans ?_
  rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  have h7 : volume (Set.Iic (b + d) ∩ Set.Ioi 0) ≤ ENNReal.ofReal M := by
    rw [Set.inter_comm, Set.Ioi_inter_Iic, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  refine (mul_le_mul_right h7 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hK0]
  congr 1
  rw [hK]; ring

/-! ### The lattice field -/

/-- The rationals of `[0,1]`, used as a countable set of times. -/
private abbrev D := Set.Icc (0 : ℚ) 1

private def one : D := ⟨1, by norm_num⟩

/-- The barrier below `b` at the times `n q` and the endpoint above `-d`. -/
private def bar {Ω : Type} (h : ℝ → Z4 → Ω → ℝ) (x : Z4) (n b d : ℝ) : Set Ω :=
  {ω | (∀ q : D, h (n * ((q : ℚ) : ℝ)) x ω ≤ b) ∧ -d ≤ h n x ω}

private lemma time_mem {n : ℝ} (hn : 0 ≤ n) (q : D) : n * ((q : ℚ) : ℝ) ∈ Set.Icc 0 n := by
  have h0 : (0 : ℝ) ≤ ((q : ℚ) : ℝ) := by exact_mod_cast q.2.1
  have h1 : ((q : ℚ) : ℝ) ≤ 1 := by exact_mod_cast q.2.2
  exact ⟨mul_nonneg hn h0, mul_le_of_le_one_right hn h1⟩

section Field

variable {χ : 𝓢(ℝ, ℝ)} {N : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private lemma memLp_h (hin : IsLatticeInput χ N P h Fl) (s : ℝ) (z : Z4) : MemLp (h s z) 2 P :=
  (hin.gaussian.hasGaussianLaw_eval (Sum.inl (s, z))).memLp_two

omit [IsProbabilityMeasure P] in
private lemma gauss_h (hin : IsLatticeInput χ N P h Fl) :
    IsGaussianProcess (fun p : ℝ × Z4 => h p.1 p.2) P :=
  hin.gaussian.comp_right Sum.inl

private lemma cov_hh (hin : IsLatticeInput χ N P h Fl) {s r : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N))
    (hr : r ∈ Set.Icc 0 (Vsc χ N)) (z w : Z4) :
    cov[h s z, h r w; P] = covH χ N s r z w := by
  rw [covariance_eq_sub (memLp_h hin s z) (memLp_h hin r w), hin.centred_h, zero_mul, sub_zero]
  exact hin.cov_h s hs r hr z w

private lemma cov_diag (h3 : P02_brownian) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) {s r : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N))
    (hr : r ∈ Set.Icc 0 (Vsc χ N)) (z : Z4) : cov[h s z, h r z; P] = min s r := by
  rw [cov_hh hin hs hr]
  exact h3 χ hχ N hN z s hs r hr

omit [IsProbabilityMeasure P] in
private lemma memLp_diff (hin : IsLatticeInput χ N P h Fl) (s : ℝ) (x y : Z4) :
    MemLp (fun ω => h s y ω - h s x ω) 2 P :=
  (memLp_h hin s y).sub (memLp_h hin s x)

private lemma int_diff (hin : IsLatticeInput χ N P h Fl) (s : ℝ) (x y : Z4) :
    ∫ ω, (h s y ω - h s x ω) ∂P = 0 := by
  rw [integral_sub ((memLp_h hin s y).integrable (by norm_num))
    ((memLp_h hin s x).integrable (by norm_num)), hin.centred_h, hin.centred_h, sub_zero]

/-- The variance clock of the difference. -/
private noncomputable def clock (P : Measure Ω) (h : ℝ → Z4 → Ω → ℝ) (x y : Z4) (s : ℝ) : ℝ :=
  Var[fun ω => h s y ω - h s x ω; P]

private lemma cov_diff_x (h3 : P02_brownian) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) {s r : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N))
    (hr : r ∈ Set.Icc 0 (Vsc χ N)) :
    cov[fun ω => h s y ω - h s x ω, h r x; P] =
      covH χ N (min s r) (min s r) y x - min s r := by
  rw [covariance_fun_sub_left (memLp_h hin s y) (memLp_h hin s x) (memLp_h hin r x),
    cov_hh hin hs hr, cov_diag h3 hχ hN hin hs hr]
  simp only [covH, min_self]

private lemma cov_diff (h3 : P02_brownian) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) {s r : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N))
    (hr : r ∈ Set.Icc 0 (Vsc χ N)) :
    cov[fun ω => h s y ω - h s x ω, fun ω => h r y ω - h r x ω; P] =
      2 * min s r - 2 * covH χ N (min s r) (min s r) y x := by
  have hm : min s r ∈ Set.Icc 0 (Vsc χ N) :=
    ⟨le_min hs.1 hr.1, (min_le_left _ _).trans hs.2⟩
  have hsym : covH χ N (min s r) (min s r) x y = covH χ N (min s r) (min s r) y x := by
    rw [← cov_hh hin hm hm, ← cov_hh hin hm hm, covariance_comm]
  have h1 : cov[fun ω => h s y ω - h s x ω, h r y; P] =
      min s r - covH χ N (min s r) (min s r) y x := by
    rw [covariance_fun_sub_left (memLp_h hin s y) (memLp_h hin s x) (memLp_h hin r y),
      cov_hh hin hs hr x y, cov_diag h3 hχ hN hin hs hr, ← hsym]
    simp only [covH, min_self]
  rw [covariance_fun_sub_right (memLp_diff hin s x y) (memLp_h hin r y) (memLp_h hin r x), h1,
    cov_diff_x h3 hχ hN hin x y hs hr]
  ring

private lemma clock_eq (h3 : P02_brownian) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) {s : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N)) :
    clock P h x y s = 2 * s - 2 * covH χ N s s y x := by
  rw [clock, ← covariance_self (memLp_diff hin s x y).aestronglyMeasurable.aemeasurable,
    cov_diff h3 hχ hN hin x y hs hs, min_self]

private lemma cov_diff_clock (h3 : P02_brownian) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) {s r : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N))
    (hr : r ∈ Set.Icc 0 (Vsc χ N)) :
    cov[fun ω => h s y ω - h s x ω, fun ω => h r y ω - h r x ω; P] =
      clock P h x y (min s r) := by
  have hm : min s r ∈ Set.Icc 0 (Vsc χ N) :=
    ⟨le_min hs.1 hr.1, (min_le_left _ _).trans hs.2⟩
  rw [cov_diff h3 hχ hN hin x y hs hr, clock_eq h3 hχ hN hin x y hm]

private lemma cov_x_clock (h3 : P02_brownian) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) {s r : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N))
    (hr : r ∈ Set.Icc 0 (Vsc χ N)) :
    cov[fun ω => h s y ω - h s x ω, h r x; P] = -(clock P h x y (min s r)) / 2 := by
  have hm : min s r ∈ Set.Icc 0 (Vsc χ N) :=
    ⟨le_min hs.1 hr.1, (min_le_left _ _).trans hs.2⟩
  rw [cov_diff_x h3 hχ hN hin x y hs hr, clock_eq h3 hχ hN hin x y hm]
  ring

/-- The increments of the difference have variance equal to the increment of the clock. -/
private lemma var_incr (h3 : P02_brownian) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) {s r : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N))
    (hr : r ∈ Set.Icc 0 (Vsc χ N)) (hsr : s ≤ r) :
    Var[fun ω => (h r y ω - h r x ω) - (h s y ω - h s x ω); P] =
      clock P h x y r - clock P h x y s := by
  rw [variance_fun_sub (memLp_diff hin r x y) (memLp_diff hin s x y),
    cov_diff_clock h3 hχ hN hin x y hr hs, min_eq_right hsr]
  unfold clock
  ring

private lemma clock_mono (h3 : P02_brownian) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) {s r : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N))
    (hr : r ∈ Set.Icc 0 (Vsc χ N)) (hsr : s ≤ r) : clock P h x y s ≤ clock P h x y r := by
  have h1 := var_incr h3 hχ hN hin x y hs hr hsr
  have h2 := variance_nonneg (fun ω => (h r y ω - h r x ω) - (h s y ω - h s x ω)) P
  linarith

private lemma var_incr_abs (h3 : P02_brownian) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) {s r : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N))
    (hr : r ∈ Set.Icc 0 (Vsc χ N)) :
    Var[fun ω => (h r y ω - h r x ω) - (h s y ω - h s x ω); P] =
      |clock P h x y r - clock P h x y s| := by
  rcases le_total s r with hsr | hrs
  · rw [var_incr h3 hχ hN hin x y hs hr hsr,
      abs_of_nonneg (sub_nonneg.2 (clock_mono h3 hχ hN hin x y hs hr hsr))]
  · have h1 : (fun ω => (h r y ω - h r x ω) - (h s y ω - h s x ω)) =
        -fun ω => (h s y ω - h s x ω) - (h r y ω - h r x ω) := by
      funext ω; simp only [Pi.neg_apply]; ring
    rw [h1, variance_neg, var_incr h3 hχ hN hin x y hr hs hrs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (clock_mono h3 hχ hN hin x y hr hs hrs))]

private lemma var_sub_le {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Var[fun ω => X ω - Y ω; P] ≤ 2 * Var[X; P] + 2 * Var[Y; P] := by
  have h1 := variance_fun_sub hX hY
  have h2 := variance_fun_add hX hY
  have h3 := variance_nonneg (fun ω => X ω + Y ω) P
  linarith

private lemma var_h_incr (h3 : P02_brownian) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (z : Z4) {s r : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N))
    (hr : r ∈ Set.Icc 0 (Vsc χ N)) (hsr : s ≤ r) :
    Var[fun ω => h r z ω - h s z ω; P] = r - s := by
  rw [variance_fun_sub (memLp_h hin r z) (memLp_h hin s z),
    ← covariance_self (memLp_h hin r z).aestronglyMeasurable.aemeasurable,
    ← covariance_self (memLp_h hin s z).aestronglyMeasurable.aemeasurable,
    cov_diag h3 hχ hN hin hr hr, cov_diag h3 hχ hN hin hs hs, cov_diag h3 hχ hN hin hr hs,
    min_self, min_self, min_eq_right hsr]
  ring

private lemma clock_lip (h3 : P02_brownian) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) {s r : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N))
    (hr : r ∈ Set.Icc 0 (Vsc χ N)) (hsr : s ≤ r) :
    clock P h x y r - clock P h x y s ≤ 4 * (r - s) := by
  rw [← var_incr h3 hχ hN hin x y hs hr hsr]
  have h1 : (fun ω => (h r y ω - h r x ω) - (h s y ω - h s x ω)) =
      fun ω => (h r y ω - h s y ω) - (h r x ω - h s x ω) := by
    funext ω; ring
  rw [h1]
  have h2 := var_sub_le (P := P) (X := fun ω => h r y ω - h s y ω)
    (Y := fun ω => h r x ω - h s x ω) ((memLp_h hin r y).sub (memLp_h hin s y))
    ((memLp_h hin r x).sub (memLp_h hin s x))
  rw [var_h_incr h3 hχ hN hin y hs hr hsr, var_h_incr h3 hχ hN hin x hs hr hsr] at h2
  linarith

private lemma clock_zero (h3 : P02_brownian) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) (hn : 0 ≤ Vsc χ N) : clock P h x y 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (Vsc χ N) := ⟨le_rfl, hn⟩
  have h1 : ∀ z : Z4, Var[h 0 z; P] = 0 := by
    intro z
    rw [← covariance_self (memLp_h hin 0 z).aestronglyMeasurable.aemeasurable,
      cov_diag h3 hχ hN hin h0 h0, min_self]
  have h2 := var_sub_le (P := P) (memLp_h hin 0 y) (memLp_h hin 0 x)
  rw [h1, h1] at h2
  have h3' := variance_nonneg (fun ω => h 0 y ω - h 0 x ω) P
  unfold clock
  linarith

omit [IsProbabilityMeasure P] in
/-- The square of a centred difference integrates to its variance. -/
private lemma lintegral_sq {X : Ω → ℝ} (hX : MemLp X 2 P) (h0 : ∫ ω, X ω ∂P = 0) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P = ENNReal.ofReal (Var[X; P]) := by
  rw [variance_of_integral_eq_zero hX.aestronglyMeasurable.aemeasurable h0]
  exact (ofReal_integral_eq_lintegral_ofReal hX.integrable_sq
    (Eventually.of_forall fun ω => sq_nonneg _)).symm

omit [IsProbabilityMeasure P] in
private lemma measurableSet_bar (hin : IsLatticeInput χ N P h Fl) (x : Z4) (n b d : ℝ) :
    MeasurableSet (bar h x n b d) := by
  have h1 : bar h x n b d =
      (⋂ q : D, {ω | h (n * ((q : ℚ) : ℝ)) x ω ≤ b}) ∩ {ω | -d ≤ h n x ω} := by
    ext ω; simp [bar]
  rw [h1]
  exact (MeasurableSet.iInter fun q => measurableSet_le (hin.measurable_h _ _)
      measurable_const).inter
    (measurableSet_le measurable_const (hin.measurable_h _ _))

/-- The barrier probability for the field, `O(n^{-3/2})`. -/
private lemma bar_le (h3 : P02_brownian) (h4 : P03_killed) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x : Z4) {n : ℝ} (hn : n = Vsc χ N) (hn1 : 1 ≤ n)
    (b d : ℝ) (hb : 0 < b) :
    P (bar h x n b d) ≤ ENNReal.ofReal (b * (max (b + d) 0) ^ 2 * n ^ (-(3 : ℝ) / 2)) := by
  have hn0 : 0 ≤ n := by linarith
  obtain ⟨Ω', _, Q, B, hQ, hB⟩ := LatticeProb.brownianMotionExists_holds
  have htime : ∀ q : D, n * ((q : ℚ) : ℝ) ∈ Set.Icc 0 (Vsc χ N) := fun q => by
    rw [← hn]; exact time_mem hn0 q
  set X : D → Ω → ℝ := fun q ω => h (n * ((q : ℚ) : ℝ)) x ω with hX
  set Y : D → Ω' → ℝ := fun q ω => B (n * ((q : ℚ) : ℝ)).toNNReal ω with hY
  have hXg : IsGaussianProcess X P :=
    (gauss_h hin).comp_right (fun q : D => (n * ((q : ℚ) : ℝ), x))
  have hYg : IsGaussianProcess Y Q :=
    hB.toIsPreBrownianReal.isGaussianProcess.comp_right
      (fun q : D => (n * ((q : ℚ) : ℝ)).toNNReal)
  have hlaw : P.map (fun ω q => X q ω) = Q.map (fun ω q => Y q ω) := by
    refine map_eq_process X Y hXg hYg (fun q => hin.measurable_h _ _)
      (fun q => hB.toIsPreBrownianReal.aemeasurable _) (fun q => memLp_h hin _ _)
      (fun q => (hYg.hasGaussianLaw_eval q).memLp_two) (fun q => hin.centred_h _ _)
      (fun q => hB.toIsPreBrownianReal.integral_eval _) (fun q q' => ?_)
    rw [show cov[X q, X q'; P] = min (n * ((q : ℚ) : ℝ)) (n * ((q' : ℚ) : ℝ)) from
      cov_diag h3 hχ hN hin (htime q) (htime q') x]
    rw [show cov[Y q, Y q'; Q] =
      ((min (n * ((q : ℚ) : ℝ)).toNNReal (n * ((q' : ℚ) : ℝ)).toNNReal : ℝ≥0) : ℝ) from
      hB.toIsPreBrownianReal.covariance_eval _ _]
    rw [NNReal.coe_min, Real.coe_toNNReal _ (htime q).1, Real.coe_toNNReal _ (htime q').1]
  set S : Set (D → ℝ) := {z | (∀ q, z q ≤ b) ∧ -d ≤ z one} with hS
  have hSm : MeasurableSet S := by
    have h1 : S = (⋂ q : D, {z | z q ≤ b}) ∩ {z | -d ≤ z one} := by
      ext z; simp [hS]
    rw [h1]
    exact (MeasurableSet.iInter fun q => measurableSet_le (measurable_pi_apply q)
      measurable_const).inter (measurableSet_le measurable_const (measurable_pi_apply one))
  have hone : n * (((one : D) : ℚ) : ℝ) = n := by simp [one]
  have h5 : bar h x n b d = (fun ω q => X q ω) ⁻¹' S := by
    ext ω
    simp only [bar, hS, hX, Set.mem_ofPred_eq, Set.mem_preimage, hone]
  have h6 : P (bar h x n b d) = Q ((fun ω q => Y q ω) ⁻¹' S) := by
    rw [h5, ← Measure.map_apply_of_aemeasurable
      (AEMeasurable.of_eval fun q => (hin.measurable_h _ _).aemeasurable) hSm, hlaw,
      Measure.map_apply_of_aemeasurable
        (AEMeasurable.of_eval fun q => hB.toIsPreBrownianReal.aemeasurable _) hSm]
  rw [h6]
  set t : ℝ≥0 := n.toNNReal with ht
  have htn : (t : ℝ) = n := Real.coe_toNNReal _ hn0
  have ht0 : 0 < t := by rw [ht]; exact Real.toNNReal_pos.2 (by linarith)
  have h7 := brownian_barrier h4 Q B hB b d hb t ht0 ((fun ω q => Y q ω) ⁻¹' S) (by
    filter_upwards [hB.cont] with ω hω
    intro hmem
    simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq, hY] at hmem
    refine ⟨fun s hs => ?_, ?_⟩
    · have hφ : Continuous fun u : ℝ => B (n * u).toNNReal ω :=
        hω.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))
      have hsn : (s : ℝ) ≤ n := htn ▸ NNReal.coe_le_coe.2 hs
      have hu : (s : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg s.2 hn0, (div_le_one (by linarith)).2 hsn⟩
      have h8 := le_of_rat hφ hmem.1 _ hu
      have h9 : (n * ((s : ℝ) / n)).toNNReal = s := by
        rw [mul_div_cancel₀ _ (by linarith : n ≠ 0), Real.toNNReal_coe]
      rwa [h9] at h8
    · have h10 := hmem.2
      rwa [hone] at h10)
  rwa [htn] at h7

/-- The cost of one edge `e = σ (Δ_r - Δ_s)` of the grid under the barrier. -/
private lemma edge_le (h3 : P02_brownian) (h5 : P08_tilt) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) {n : ℝ} (hn : n = Vsc χ N) (hn0 : 0 ≤ n)
    (b d : ℝ) {s r : ℝ} (hs : s ∈ Set.Icc 0 n) (hr : r ∈ Set.Icc 0 n) (hsr : s ≤ r)
    {w θ σ : ℝ} (hw : clock P h x y r - clock P h x y s = w) (hw0 : 0 < w) (hθ : 0 < θ)
    (hσ : σ ^ 2 = 1) :
    P (bar h x n b d ∩
        {ω | θ < σ * ((h r y ω - h r x ω) - (h s y ω - h s x ω))}) ≤
      ENNReal.ofReal (Real.exp (-(θ ^ 2 / (2 * w)))) * P (bar h x n (b + θ / 2) (d + θ / 2)) := by
  have hsV : s ∈ Set.Icc 0 (Vsc χ N) := hn ▸ hs
  have hrV : r ∈ Set.Icc 0 (Vsc χ N) := hn ▸ hr
  set e : Ω → ℝ := fun ω => σ * ((h r y ω - h r x ω) - (h s y ω - h s x ω)) with he
  have hem : Measurable e :=
    measurable_const.mul (((hin.measurable_h _ _).sub (hin.measurable_h _ _)).sub
      ((hin.measurable_h _ _).sub (hin.measurable_h _ _)))
  have heL : MemLp e 2 P :=
    ((memLp_diff hin r x y).sub (memLp_diff hin s x y)).const_mul σ
  have he0 : ∫ ω, e ω ∂P = 0 := by
    rw [he, integral_const_mul,
      integral_sub ((memLp_diff hin r x y).integrable (by norm_num))
        ((memLp_diff hin s x y).integrable (by norm_num)), int_diff hin, int_diff hin, sub_zero,
      mul_zero]
  have hevar : Var[e; P] = w := by
    rw [he, variance_const_mul, hσ, one_mul, var_incr h3 hχ hN hin x y hsV hrV hsr, hw]
  set Y : (ℝ × Z4) ⊕ Unit → Ω → ℝ := Sum.elim (fun p => h p.1 p.2) (fun _ => e) with hY
  have hYg : IsGaussianProcess Y P := by
    refine (gauss_h hin).of_isGaussianProcess fun i => ?_
    rcases i with p | u
    · exact ⟨{p},
        { toFun := fun v => v ⟨p, Finset.mem_singleton_self _⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          cont := continuous_apply _ }, fun ω => rfl⟩
    · classical
      set I : Finset (ℝ × Z4) := {(r, y), (r, x), (s, y), (s, x)} with hI
      have m1 : (r, y) ∈ I := by simp [hI]
      have m2 : (r, x) ∈ I := by simp [hI]
      have m3 : (s, y) ∈ I := by simp [hI]
      have m4 : (s, x) ∈ I := by simp [hI]
      refine ⟨I, σ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨_, m1⟩ -
          ContinuousLinearMap.proj ⟨_, m2⟩) -
        (ContinuousLinearMap.proj ⟨_, m3⟩ - ContinuousLinearMap.proj ⟨_, m4⟩)), fun ω => ?_⟩
      simp [hY, he, Finset.restrict_def]
  have hYm : ∀ i, Measurable (Y i) := by
    rintro (p | u)
    · exact hin.measurable_h _ _
    · exact hem
  have hY0 : ∀ i, ∫ ω, Y i ω ∂P = 0 := by
    rintro (p | u)
    · exact hin.centred_h _ _
    · exact he0
  set lam : ℝ := θ / w with hlam
  set G : ((ℝ × Z4) ⊕ Unit → ℝ) → ℝ≥0∞ :=
    Set.indicator {z | (∀ q : D, z (Sum.inl (n * ((q : ℚ) : ℝ), x)) ≤ b) ∧
      -d ≤ z (Sum.inl (n, x))} 1 with hG
  have hGm : Measurable G := by
    refine measurable_const.indicator ?_
    have h1 : {z : (ℝ × Z4) ⊕ Unit → ℝ | (∀ q : D, z (Sum.inl (n * ((q : ℚ) : ℝ), x)) ≤ b) ∧
          -d ≤ z (Sum.inl (n, x))} =
        (⋂ q : D, {z | z (Sum.inl (n * ((q : ℚ) : ℝ), x)) ≤ b}) ∩
          {z | -d ≤ z (Sum.inl (n, x))} := by
      ext z; simp
    rw [h1]
    exact (MeasurableSet.iInter fun q => measurableSet_le (measurable_pi_apply _)
      measurable_const).inter (measurableSet_le measurable_const (measurable_pi_apply _))
  have htilt := h5 Ω P _ Y hYg hYm hY0 (Sum.inr ()) lam G hGm
  have hvar0 : variance (Y (Sum.inr ())) P = w := hevar
  rw [hvar0] at htilt
  -- the covariance of the field with the edge
  have hcov : ∀ u ∈ Set.Icc 0 n, |lam * covariance (Y (Sum.inl (u, x))) (Y (Sum.inr ())) P| ≤
      θ / 2 := by
    intro u hu
    have huV : u ∈ Set.Icc 0 (Vsc χ N) := hn ▸ hu
    have h1 : covariance (Y (Sum.inl (u, x))) (Y (Sum.inr ())) P =
        σ * (-(clock P h x y (min r u) - clock P h x y (min s u)) / 2) := by
      show cov[h u x, e; P] = _
      rw [covariance_comm, he, covariance_const_mul_left,
        covariance_fun_sub_left (memLp_diff hin r x y) (memLp_diff hin s x y) (memLp_h hin u x),
        cov_x_clock h3 hχ hN hin x y hrV huV, cov_x_clock h3 hχ hN hin x y hsV huV]
      ring
    have hmin : ∀ a ∈ Set.Icc 0 (Vsc χ N), min a u ∈ Set.Icc 0 (Vsc χ N) := fun a ha =>
      ⟨le_min ha.1 huV.1, (min_le_left _ _).trans ha.2⟩
    have h2 : clock P h x y (min s u) ≤ clock P h x y (min r u) :=
      clock_mono h3 hχ hN hin x y (hmin s hsV) (hmin r hrV) (min_le_min_right _ hsr)
    have h3' : clock P h x y (min r u) - clock P h x y (min s u) ≤ w := by
      rw [← hw]
      rcases le_total u s with hus | hsu
      · rw [min_eq_right hus, min_eq_right (hus.trans hsr), sub_self]
        exact sub_nonneg.2 (clock_mono h3 hχ hN hin x y hsV hrV hsr)
      · rw [min_eq_left hsu]
        have := clock_mono h3 hχ hN hin x y (hmin r hrV) hrV (min_le_left r u)
        linarith
    have hσ1 : |σ| = 1 := by
      have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
      nlinarith [abs_nonneg σ]
    have hlam0 : 0 ≤ lam := div_nonneg hθ.le hw0.le
    rw [h1, abs_mul, abs_mul, hσ1, one_mul, abs_of_nonneg hlam0, abs_div, abs_neg,
      abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc lam * ((clock P h x y (min r u) - clock P h x y (min s u)) / 2)
        ≤ lam * (w / 2) := mul_le_mul_of_nonneg_left (by linarith) hlam0
      _ = θ / 2 := by rw [hlam]; field_simp
  -- upper bound for the tilted side
  have hupper : ∫⁻ ω, G (fun i => Y i ω + lam * covariance (Y i) (Y (Sum.inr ())) P) ∂P ≤
      P (bar h x n (b + θ / 2) (d + θ / 2)) := by
    rw [← lintegral_indicator_one (measurableSet_bar hin x n (b + θ / 2) (d + θ / 2))]
    refine lintegral_mono fun ω => ?_
    by_cases hmem : (fun i => Y i ω + lam * covariance (Y i) (Y (Sum.inr ())) P) ∈
        {z : (ℝ × Z4) ⊕ Unit → ℝ | (∀ q : D, z (Sum.inl (n * ((q : ℚ) : ℝ), x)) ≤ b) ∧
          -d ≤ z (Sum.inl (n, x))}
    · have hbar : ω ∈ bar h x n (b + θ / 2) (d + θ / 2) := by
        obtain ⟨m1, m2⟩ := hmem
        refine ⟨fun q => ?_, ?_⟩
        · have a1 := m1 q
          have a2 := abs_le.1 (hcov _ (time_mem hn0 q))
          change h (n * ((q : ℚ) : ℝ)) x ω + lam * covariance (Y (Sum.inl (_, x)))
            (Y (Sum.inr ())) P ≤ b at a1
          linarith [a2.1]
        · have a2 := abs_le.1 (hcov n ⟨hn0, le_rfl⟩)
          change -d ≤ h n x ω + lam * covariance (Y (Sum.inl (n, x))) (Y (Sum.inr ())) P at m2
          linarith [a2.2]
      rw [Set.indicator_of_mem hbar, hG]
      exact Set.indicator_le_self' (fun _ _ => zero_le) _
    · rw [hG, Set.indicator_of_notMem hmem]
      exact zero_le
  -- lower bound for the weighted side
  set E : Set Ω := bar h x n b d ∩
    {ω | θ < σ * ((h r y ω - h r x ω) - (h s y ω - h s x ω))} with hE
  have hEm : MeasurableSet E :=
    (measurableSet_bar hin x n b d).inter (measurableSet_lt measurable_const hem)
  have hlower : ENNReal.ofReal (Real.exp (θ ^ 2 / (2 * w))) * P E ≤
      ∫⁻ ω, G (fun i => Y i ω) *
        ENNReal.ofReal (Real.exp (lam * Y (Sum.inr ()) ω - lam ^ 2 * w / 2)) ∂P := by
    rw [← lintegral_indicator_const hEm]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ E
    · have h1 : (fun i => Y i ω) ∈
          {z : (ℝ × Z4) ⊕ Unit → ℝ | (∀ q : D, z (Sum.inl (n * ((q : ℚ) : ℝ), x)) ≤ b) ∧
            -d ≤ z (Sum.inl (n, x))} := hω.1
      have h2 : θ < e ω := hω.2
      have hlam0 : 0 ≤ lam := div_nonneg hθ.le hw0.le
      rw [Set.indicator_of_mem hω, hG, Set.indicator_of_mem h1]
      simp only [Pi.one_apply, one_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h3' : lam * θ ≤ lam * e ω := mul_le_mul_of_nonneg_left h2.le hlam0
      have h4' : θ ^ 2 / (2 * w) = lam * θ - lam ^ 2 * w / 2 := by
        rw [hlam]; field_simp; ring
      show θ ^ 2 / (2 * w) ≤ lam * e ω - lam ^ 2 * w / 2
      linarith
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
  have hfin := hlower.trans (htilt.le.trans hupper)
  calc P E = ENNReal.ofReal (Real.exp (-(θ ^ 2 / (2 * w)))) *
        (ENNReal.ofReal (Real.exp (θ ^ 2 / (2 * w))) * P E) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_right hfin _

/-- Undoing the tilt by `h_n(x)`: the drift leaves, at the price `e^{ad - a²n/2}`. -/
private lemma untilt_le (h3 : P02_brownian) (h5 : P08_tilt) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) {n : ℝ} (hn : n = Vsc χ N) (hn0 : 0 ≤ n)
    (a b d ε T : ℝ) (ha : 0 ≤ a) (hT0 : 0 ≤ T) (hTn : T ≤ n)
    (hsmall : ∀ q : D, a * clock P h x y (T * ((q : ℚ) : ℝ)) / 2 ≤ ε / 2) :
    P {ω | (∀ q : D, h (n * ((q : ℚ) : ℝ)) x ω - a * (n * ((q : ℚ) : ℝ)) ≤ b) ∧
        a * n - d ≤ h n x ω ∧
        ∃ q : D, ε < |h (T * ((q : ℚ) : ℝ)) y ω - h (T * ((q : ℚ) : ℝ)) x ω|} ≤
      ENNReal.ofReal (Real.exp (a * d - a ^ 2 * n / 2)) *
        P (bar h x n b d ∩
          {ω | ∃ q : D, ε / 2 < |h (T * ((q : ℚ) : ℝ)) y ω - h (T * ((q : ℚ) : ℝ)) x ω|}) := by
  have hnV : n ∈ Set.Icc 0 (Vsc χ N) := by rw [← hn]; exact ⟨hn0, le_rfl⟩
  set Y : ℝ × Z4 → Ω → ℝ := fun p => h p.1 p.2 with hY
  set A : Set (ℝ × Z4 → ℝ) := {z |
    (∀ q : D, z (n * ((q : ℚ) : ℝ), x) - a * (n * ((q : ℚ) : ℝ)) ≤ b) ∧
    a * n - d ≤ z (n, x) ∧
    ∃ q : D, ε < |z (T * ((q : ℚ) : ℝ), y) - z (T * ((q : ℚ) : ℝ), x)|} with hA
  have hAm : MeasurableSet A := by
    have h1 : A = (⋂ q : D, {z | z (n * ((q : ℚ) : ℝ), x) - a * (n * ((q : ℚ) : ℝ)) ≤ b}) ∩
        ({z | a * n - d ≤ z (n, x)} ∩
          ⋃ q : D, {z | ε < |z (T * ((q : ℚ) : ℝ), y) - z (T * ((q : ℚ) : ℝ), x)|}) := by
      ext z; simp [hA]
    rw [h1]
    refine (MeasurableSet.iInter fun q => measurableSet_le
      ((measurable_pi_apply _).sub measurable_const) measurable_const).inter
      ((measurableSet_le measurable_const (measurable_pi_apply _)).inter
        (MeasurableSet.iUnion fun q => measurableSet_lt measurable_const ?_))
    exact Measurable.abs (Measurable.sub (measurable_pi_apply (T * ((q : ℚ) : ℝ), y))
      (measurable_pi_apply (T * ((q : ℚ) : ℝ), x)))
  set G : (ℝ × Z4 → ℝ) → ℝ≥0∞ :=
    A.indicator fun z => ENNReal.ofReal (Real.exp (-a * z (n, x) + a ^ 2 * n / 2)) with hG
  have hGm : Measurable G :=
    (((measurable_const.mul (measurable_pi_apply _)).add_const _).exp.ennreal_ofReal).indicator hAm
  have htilt := h5 Ω P _ Y (gauss_h hin) (fun p => hin.measurable_h _ _)
    (fun p => hin.centred_h _ _) (n, x) a G hGm
  have hvar : variance (Y (n, x)) P = n := by
    show Var[h n x; P] = n
    rw [← covariance_self (memLp_h hin n x).aestronglyMeasurable.aemeasurable,
      cov_diag h3 hχ hN hin hnV hnV, min_self]
  rw [hvar] at htilt
  have hcx : ∀ u ∈ Set.Icc 0 n, covariance (Y (u, x)) (Y (n, x)) P = u := by
    intro u hu
    show cov[h u x, h n x; P] = u
    rw [cov_diag h3 hχ hN hin (hn ▸ hu) hnV, min_eq_left hu.2]
  have hcd : ∀ u ∈ Set.Icc 0 n, covariance (Y (u, y)) (Y (n, x)) P -
      covariance (Y (u, x)) (Y (n, x)) P = -(clock P h x y u) / 2 := by
    intro u hu
    have h1 := cov_x_clock h3 hχ hN hin x y (hn ▸ hu : u ∈ Set.Icc 0 (Vsc χ N)) hnV
    rw [covariance_fun_sub_left (memLp_h hin u y) (memLp_h hin u x) (memLp_h hin n x),
      min_eq_left hu.2] at h1
    exact h1
  -- the left side is the probability of the event
  have hL : ∫⁻ ω, G (fun i => Y i ω) *
        ENNReal.ofReal (Real.exp (a * Y (n, x) ω - a ^ 2 * n / 2)) ∂P =
      P {ω | (∀ q : D, h (n * ((q : ℚ) : ℝ)) x ω - a * (n * ((q : ℚ) : ℝ)) ≤ b) ∧
        a * n - d ≤ h n x ω ∧
        ∃ q : D, ε < |h (T * ((q : ℚ) : ℝ)) y ω - h (T * ((q : ℚ) : ℝ)) x ω|} := by
    have hm : MeasurableSet ((fun ω i => Y i ω) ⁻¹' A) :=
      (Measurable.of_eval fun p => hin.measurable_h _ _) hAm
    have h1 : ∀ ω, G (fun i => Y i ω) *
          ENNReal.ofReal (Real.exp (a * Y (n, x) ω - a ^ 2 * n / 2)) =
        ((fun ω i => Y i ω) ⁻¹' A).indicator 1 ω := by
      intro ω
      by_cases hω : (fun i => Y i ω) ∈ A
      · rw [hG, Set.indicator_of_mem hω,
          Set.indicator_of_mem (show ω ∈ (fun ω i => Y i ω) ⁻¹' A from hω),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        have : -a * Y (n, x) ω + a ^ 2 * n / 2 + (a * Y (n, x) ω - a ^ 2 * n / 2) = 0 := by ring
        rw [this, Real.exp_zero, ENNReal.ofReal_one, Pi.one_apply]
      · rw [hG, Set.indicator_of_notMem hω,
          Set.indicator_of_notMem (show ω ∉ (fun ω i => Y i ω) ⁻¹' A from hω), zero_mul]
    rw [lintegral_congr h1, lintegral_indicator_one hm]
    rfl
  rw [hL] at htilt
  rw [htilt]
  set E : Set Ω := bar h x n b d ∩
    {ω | ∃ q : D, ε / 2 < |h (T * ((q : ℚ) : ℝ)) y ω - h (T * ((q : ℚ) : ℝ)) x ω|} with hE
  have hEm : MeasurableSet E := by
    refine (measurableSet_bar hin x n b d).inter ?_
    have h1 : {ω | ∃ q : D, ε / 2 < |h (T * ((q : ℚ) : ℝ)) y ω - h (T * ((q : ℚ) : ℝ)) x ω|} =
        ⋃ q : D, {ω | ε / 2 < |h (T * ((q : ℚ) : ℝ)) y ω - h (T * ((q : ℚ) : ℝ)) x ω|} := by
      ext ω; simp
    rw [h1]
    exact MeasurableSet.iUnion fun q => measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hin.measurable_h _ _).sub (hin.measurable_h _ _)))
  rw [← lintegral_indicator_const hEm]
  refine lintegral_mono fun ω => ?_
  by_cases hω : (fun i => Y i ω + a * covariance (Y i) (Y (n, x)) P) ∈ A
  · have hω' := hω
    obtain ⟨m1, m2, q, m3⟩ := hω'
    have hnx : Y (n, x) ω + a * covariance (Y (n, x)) (Y (n, x)) P = h n x ω + a * n := by
      rw [hcx n ⟨hn0, le_rfl⟩]
    have hEmem : ω ∈ E := by
      refine ⟨⟨fun q' => ?_, ?_⟩, q, ?_⟩
      · have a1 := m1 q'
        dsimp only at a1
        rw [hcx _ (time_mem hn0 q')] at a1
        change h (n * ((q' : ℚ) : ℝ)) x ω + a * (n * ((q' : ℚ) : ℝ)) -
          a * (n * ((q' : ℚ) : ℝ)) ≤ b at a1
        linarith
      · dsimp only at m2
        rw [hnx] at m2
        linarith
      · have hu : T * ((q : ℚ) : ℝ) ∈ Set.Icc 0 n :=
          ⟨(time_mem hT0 q).1, (time_mem hT0 q).2.trans hTn⟩
        have h1 := hcd _ hu
        have h2 : (Y (T * ((q : ℚ) : ℝ), y) ω +
              a * covariance (Y (T * ((q : ℚ) : ℝ), y)) (Y (n, x)) P) -
            (Y (T * ((q : ℚ) : ℝ), x) ω +
              a * covariance (Y (T * ((q : ℚ) : ℝ), x)) (Y (n, x)) P) =
            (h (T * ((q : ℚ) : ℝ)) y ω - h (T * ((q : ℚ) : ℝ)) x ω) -
              a * clock P h x y (T * ((q : ℚ) : ℝ)) / 2 := by
          have h3' : covariance (Y (T * ((q : ℚ) : ℝ), y)) (Y (n, x)) P =
              covariance (Y (T * ((q : ℚ) : ℝ), x)) (Y (n, x)) P -
                clock P h x y (T * ((q : ℚ) : ℝ)) / 2 := by linarith
          rw [h3']
          simp only [hY]
          ring
        rw [h2] at m3
        have h4 := hsmall q
        have h5' : 0 ≤ a * clock P h x y (T * ((q : ℚ) : ℝ)) / 2 :=
          div_nonneg (mul_nonneg ha (variance_nonneg _ _)) (by norm_num)
        have h6 := abs_sub (h (T * ((q : ℚ) : ℝ)) y ω - h (T * ((q : ℚ) : ℝ)) x ω)
          (a * clock P h x y (T * ((q : ℚ) : ℝ)) / 2)
        rw [abs_of_nonneg h5'] at h6
        linarith
    rw [Set.indicator_of_mem hEmem, hG, Set.indicator_of_mem hω]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    dsimp only at m2 ⊢
    rw [hnx]
    rw [hnx] at m2
    have h7 : a * (-d) ≤ a * h n x ω := mul_le_mul_of_nonneg_left (by linarith) ha
    nlinarith
  · rw [hG, Set.indicator_of_notMem hω]
    exact zero_le

/-- The chaining bound: the difference leaves `[-ε/2, ε/2]` under the barrier with
probability at most `4 e^{-A}` times the barrier probability. -/
private lemma chaining_le (h3 : P02_brownian) (h5 : P08_tilt) (hχ : Admissible χ) (hN : 1 ≤ N)
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) {n : ℝ} (hn : n = Vsc χ N) (hn0 : 0 ≤ n)
    (b d ε T W r : ℝ) (hε : 0 < ε) (hT0 : 0 ≤ T) (hTn : T ≤ n) (hW : clock P h x y T ≤ W)
    (_hW0 : 0 < W) (hr0 : 0 < r) (hr1 : r < 1) (hρ : 7 / 5 ≤ 2 * r ^ 2)
    (hA : 10 ≤ ((1 - r) * ε / 2) ^ 2 / (2 * W)) :
    P (bar h x n b d ∩
        {ω | ∃ q : D, ε / 2 < |h (T * ((q : ℚ) : ℝ)) y ω - h (T * ((q : ℚ) : ℝ)) x ω|}) ≤
      ENNReal.ofReal (4 * Real.exp (-(((1 - r) * ε / 2) ^ 2 / (2 * W)))) *
        P (bar h x n (b + ε) (d + ε)) := by
  set v : ℝ → ℝ := clock P h x y with hv
  set c : ℝ := (1 - r) * ε / 2 with hc
  set A : ℝ := c ^ 2 / (2 * W) with hAdef
  set V : ℝ := v T with hV
  have hc0 : 0 < c := by rw [hc]; have := sub_pos.2 hr1; positivity
  have hcε : c ≤ ε / 2 := by
    rw [hc]
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - r ≤ 1) hε.le
    linarith
  have hsub : ∀ s ∈ Set.Icc 0 T, s ∈ Set.Icc 0 (Vsc χ N) :=
    fun s hs => ⟨hs.1, hs.2.trans (hn ▸ hTn)⟩
  have hTmem : T ∈ Set.Icc 0 T := ⟨hT0, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT0⟩
  have hv0 : v 0 = 0 := clock_zero h3 hχ hN hin x y (hn ▸ hn0)
  have hmono : ∀ s ∈ Set.Icc 0 T, ∀ s' ∈ Set.Icc 0 T, s ≤ s' → v s ≤ v s' :=
    fun s hs s' hs' hss => clock_mono h3 hχ hN hin x y (hsub s hs) (hsub s' hs') hss
  have hqT : ∀ q : D, T * ((q : ℚ) : ℝ) ∈ Set.Icc 0 T := fun q => time_mem hT0 q
  have hV0 : 0 ≤ V := variance_nonneg _ _
  set Δ : ℝ → Ω → ℝ := fun s ω => h s y ω - h s x ω with hΔ
  have hsq : ∀ s ∈ Set.Icc 0 T, ∀ s' ∈ Set.Icc 0 T,
      ∫⁻ ω, ENNReal.ofReal ((Δ s ω - Δ s' ω) ^ 2) ∂P = ENNReal.ofReal |v s - v s'| := by
    intro s hs s' hs'
    rw [lintegral_sq (P := P) (X := fun ω => Δ s ω - Δ s' ω)
      ((memLp_diff hin s x y).sub (memLp_diff hin s' x y))
      (by
        show ∫ ω, ((h s y ω - h s x ω) - (h s' y ω - h s' x ω)) ∂P = 0
        rw [integral_sub ((memLp_diff hin s x y).integrable (by norm_num))
          ((memLp_diff hin s' x y).integrable (by norm_num)), int_diff hin, int_diff hin,
          sub_zero])]
    exact congrArg _ (var_incr_abs h3 hχ hN hin x y (hsub s' hs') (hsub s hs))
  have hzero : ∀ s ∈ Set.Icc 0 T, v s = 0 → ∀ᵐ ω ∂P, Δ s ω = 0 := by
    intro s hs hvs
    have h1 := lintegral_sq (P := P) (X := Δ s) (memLp_diff hin s x y) (int_diff hin s x y)
    rw [show Var[Δ s; P] = v s from rfl, hvs, ENNReal.ofReal_zero,
      lintegral_eq_zero_iff' ((memLp_diff hin s x y).aestronglyMeasurable.aemeasurable.pow_const
        2).ennreal_ofReal] at h1
    filter_upwards [h1] with ω hω
    have h2 : Δ s ω ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
  rcases hV0.eq_or_lt with hVz | hVpos
  · -- the clock does not move
    have h1 : ∀ᵐ ω ∂P, ∀ q : D, Δ (T * ((q : ℚ) : ℝ)) ω = 0 := by
      rw [ae_all_iff]
      intro q
      refine hzero _ (hqT q) (le_antisymm ?_ (variance_nonneg _ _))
      rw [hVz]
      exact hmono _ (hqT q) _ hTmem (hqT q).2
    have h2 : P (bar h x n b d ∩
        {ω | ∃ q : D, ε / 2 < |Δ (T * ((q : ℚ) : ℝ)) ω|}) = 0 := by
      refine measure_mono_null (t := {ω | ¬∀ q : D, Δ (T * ((q : ℚ) : ℝ)) ω = 0}) ?_ (ae_iff.1 h1)
      rintro ω ⟨_, q, hq⟩ hall
      rw [hall q, abs_zero] at hq
      linarith
    exact h2.le.trans (zero_le)
  -- the inverse of the clock
  have hcont : ContinuousOn v (Set.Icc 0 T) := by
    have h1 : LipschitzOnWith 4 v (Set.Icc 0 T) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total s s' with h | h
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono s hs s' hs' h)), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h)]
        exact_mod_cast clock_lip h3 hχ hN hin x y (hsub s hs) (hsub s' hs') h
      · rw [abs_of_nonneg (sub_nonneg.2 (hmono s' hs' s hs h)), abs_of_nonneg (sub_nonneg.2 h)]
        exact_mod_cast clock_lip h3 hχ hN hin x y (hsub s' hs') (hsub s hs) h
    exact h1.continuousOn
  have hivt : ∀ u ∈ Set.Icc 0 V, ∃ s ∈ Set.Icc 0 T, v s = u := by
    intro u hu
    have h1 := intermediate_value_Icc hT0 hcont
    rw [hv0] at h1
    exact h1 hu
  choose! g hgmem hgv using hivt
  have hpt : ∀ i k : ℕ, k ≤ 2 ^ i → (k : ℝ) * V / 2 ^ i ∈ Set.Icc 0 V := by
    intro i k hk
    have h1 : (k : ℝ) ≤ 2 ^ i := by exact_mod_cast hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity), mul_comm V]
    exact mul_le_mul_of_nonneg_right h1 hV0
  set f : ℝ → Ω → ℝ := fun u ω => Δ (g u) ω with hf
  -- approximation of the difference by the grid
  have happ : ∀ q : D, ∀ᵐ ω ∂P, Tendsto
      (fun m : ℕ => f ((⌊v (T * ((q : ℚ) : ℝ)) * 2 ^ m / V⌋₊ : ℝ) * V / 2 ^ m) ω) atTop
      (𝓝 (Δ (T * ((q : ℚ) : ℝ)) ω)) := by
    intro q
    set s := T * ((q : ℚ) : ℝ) with hs
    have hsT : s ∈ Set.Icc 0 T := hqT q
    have hvs0 : 0 ≤ v s := variance_nonneg _ _
    have hvsV : v s ≤ V := hmono s hsT T hTmem hsT.2
    set k : ℕ → ℕ := fun m => ⌊v s * 2 ^ m / V⌋₊ with hk
    set u : ℕ → ℝ := fun m => (k m : ℝ) * V / 2 ^ m with hu
    have hkle : ∀ m, (k m : ℝ) ≤ v s * 2 ^ m / V := fun m => Nat.floor_le (by positivity)
    have hklt : ∀ m, v s * 2 ^ m / V < (k m : ℝ) + 1 := fun m => Nat.lt_floor_add_one _
    have hk2 : ∀ m, k m ≤ 2 ^ m := by
      intro m
      have h1 : v s * 2 ^ m / V ≤ 2 ^ m := by
        rw [div_le_iff₀ hVpos, mul_comm (2 ^ m : ℝ)]
        exact mul_le_mul_of_nonneg_right hvsV (by positivity)
      have h2 : (k m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
        push_cast; exact (hkle m).trans h1
      exact_mod_cast h2
    have humem : ∀ m, u m ∈ Set.Icc 0 V := fun m => hpt m (k m) (hk2 m)
    have hule : ∀ m, u m ≤ v s := by
      intro m
      have h1 := (le_div_iff₀ hVpos).1 (hkle m)
      exact (div_le_iff₀ (by positivity)).2 h1
    have huge : ∀ m, v s - u m ≤ V / 2 ^ m := by
      intro m
      have h1 := (div_lt_iff₀ hVpos).1 (hklt m)
      have h2 : v s ≤ ((k m : ℝ) + 1) * V / 2 ^ m := (le_div_iff₀ (by positivity)).2 h1.le
      have h3' : ((k m : ℝ) + 1) * V / 2 ^ m = u m + V / 2 ^ m := by
        simp only [hu]; ring
      linarith
    have hmeas : ∀ m, AEMeasurable (fun ω => ENNReal.ofReal ((Δ s ω - f (u m) ω) ^ 2)) P :=
      fun m => (((hin.measurable_h _ _).sub (hin.measurable_h _ _)).sub
        ((hin.measurable_h _ _).sub (hin.measurable_h _ _))).pow_const 2
        |>.ennreal_ofReal.aemeasurable
    have hsum : ∫⁻ ω, ∑' m, ENNReal.ofReal ((Δ s ω - f (u m) ω) ^ 2) ∂P ≠ ∞ := by
      rw [lintegral_tsum hmeas]
      have h1 : ∀ m, ∫⁻ ω, ENNReal.ofReal ((Δ s ω - f (u m) ω) ^ 2) ∂P ≤
          ENNReal.ofReal (V * (1 / 2) ^ m) := by
        intro m
        rw [show (∫⁻ ω, ENNReal.ofReal ((Δ s ω - f (u m) ω) ^ 2) ∂P) =
            ENNReal.ofReal |v s - v (g (u m))| from hsq s hsT _ (hgmem _ (humem m)),
          hgv _ (humem m), abs_of_nonneg (sub_nonneg.2 (hule m))]
        refine ENNReal.ofReal_le_ofReal ((huge m).trans (le_of_eq ?_))
        rw [one_div, inv_pow, div_eq_mul_inv]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
        (summable_geometric_two.mul_left _)]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hsum] with ω hω
    have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    have h3' : Tendsto (fun m => (Δ s ω - f (u m) ω) ^ 2) atTop (𝓝 0) := by
      refine h2.congr fun m => ?_
      exact ENNReal.toReal_ofReal (sq_nonneg _)
    have h4 := (Real.continuous_sqrt.tendsto _).comp h3'
    rw [Real.sqrt_zero] at h4
    have h5' : Tendsto (fun m => |Δ s ω - f (u m) ω|) atTop (𝓝 0) :=
      h4.congr fun m => Real.sqrt_sq_eq_abs _
    have h6 := (tendsto_zero_iff_abs_tendsto_zero _).2 h5'
    have h7 := (tendsto_const_nhds (x := Δ s ω)).sub h6
    rw [sub_zero] at h7
    exact h7.congr fun m => by ring
  -- the edges
  set e : ℕ → ℕ → Ω → ℝ := fun i k ω =>
    f (((k : ℝ) + 1) * V / 2 ^ i) ω - f ((k : ℝ) * V / 2 ^ i) ω with he
  set S : ℕ → ℕ → ℝ → Set Ω := fun i k σ => bar h x n b d ∩ {ω | c * r ^ i < σ * e i k ω} with hS
  have hcover : (bar h x n b d ∩
        {ω | ∃ q : D, ε / 2 < |Δ (T * ((q : ℚ) : ℝ)) ω|} : Set Ω) ≤ᵐ[P]
      (⋃ i : ℕ, ⋃ k ∈ Finset.range (2 ^ i), S i k 1 ∪ S i k (-1) : Set Ω) := by
    have hg0 : (0 : ℝ) ∈ Set.Icc 0 V := ⟨le_rfl, hV0⟩
    have h00 : ∀ᵐ ω ∂P, f 0 ω = 0 := hzero _ (hgmem 0 hg0) (hgv 0 hg0)
    filter_upwards [ae_all_iff.2 happ, h00] with ω happω h0ω
    rintro ⟨hbar, q, hq⟩
    by_contra hcon
    have hedge : ∀ i k : ℕ, k < 2 ^ i → |e i k ω| ≤ c * r ^ i := by
      intro i k hk
      rw [abs_le]
      constructor
      · by_contra hlt
        push Not at hlt
        refine hcon (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2
          ⟨k, Finset.mem_range.2 hk, Or.inr ⟨hbar, ?_⟩⟩⟩)
        show c * r ^ i < -1 * e i k ω
        linarith
      · by_contra hlt
        push Not at hlt
        refine hcon (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2
          ⟨k, Finset.mem_range.2 hk, Or.inl ⟨hbar, ?_⟩⟩⟩)
        show c * r ^ i < 1 * e i k ω
        rwa [one_mul]
    have hch := chain (fun u => f u ω) V c r hc0.le hr0.le h0ω hedge
    have hbound : ∀ m : ℕ, |f ((⌊v (T * ((q : ℚ) : ℝ)) * 2 ^ m / V⌋₊ : ℝ) * V / 2 ^ m) ω| ≤
        ε / 2 := by
      intro m
      have hkm : ⌊v (T * ((q : ℚ) : ℝ)) * 2 ^ m / V⌋₊ ≤ 2 ^ m := by
        have h1 : v (T * ((q : ℚ) : ℝ)) * 2 ^ m / V ≤ ((2 ^ m : ℕ) : ℝ) := by
          push_cast
          rw [div_le_iff₀ hVpos, mul_comm (2 ^ m : ℝ)]
          exact mul_le_mul_of_nonneg_right (hmono _ (hqT q) T hTmem (hqT q).2) (by positivity)
        exact Nat.floor_le_of_le h1
      refine (hch m _ hkm).trans ?_
      have h2 : ∑ i ∈ Finset.range (m + 1), r ^ i ≤ (1 - r)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hr0.le hr1]
        exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ fun i _ => pow_nonneg hr0.le i
      refine (mul_le_mul_of_nonneg_left h2 hc0.le).trans (le_of_eq ?_)
      have h3' : 1 - r ≠ 0 := (sub_pos.2 hr1).ne'
      rw [hc]; field_simp
    have hlim := le_of_tendsto' ((happω q).abs) hbound
    exact absurd hq (not_lt.2 hlim)
  -- one edge
  set B : ℝ≥0∞ := P (bar h x n (b + ε) (d + ε)) with hB
  have hone : ∀ i k : ℕ, k < 2 ^ i → ∀ σ : ℝ, σ ^ 2 = 1 →
      P (S i k σ) ≤ ENNReal.ofReal (Real.exp (-(A * (2 * r ^ 2) ^ i))) * B := by
    intro i k hk σ hσ
    have hk1 : ((k : ℝ) + 1) * V / 2 ^ i ∈ Set.Icc 0 V := by
      have := hpt i (k + 1) hk
      push_cast at this
      exact this
    have hk0 : (k : ℝ) * V / 2 ^ i ∈ Set.Icc 0 V := hpt i k hk.le
    set s1 := g ((k : ℝ) * V / 2 ^ i) with hs1
    set s2 := g (((k : ℝ) + 1) * V / 2 ^ i) with hs2
    have hs1m : s1 ∈ Set.Icc 0 T := hgmem _ hk0
    have hs2m : s2 ∈ Set.Icc 0 T := hgmem _ hk1
    have hw : v s2 - v s1 = V / 2 ^ i := by
      rw [hgv _ hk1, hgv _ hk0]; ring
    have hw0 : 0 < V / 2 ^ i := by positivity
    have h12 : s1 ≤ s2 := by
      by_contra hcon
      have := hmono _ hs2m _ hs1m (le_of_not_ge hcon)
      linarith
    have hθ : 0 < c * r ^ i := by positivity
    have hθc : c * r ^ i ≤ c := mul_le_of_le_one_right hc0.le (pow_le_one₀ hr0.le hr1.le)
    have h1 := edge_le (P := P) h3 h5 hχ hN hin x y hn hn0 b d
      (s := s1) (r := s2) ⟨hs1m.1, hs1m.2.trans hTn⟩ ⟨hs2m.1, hs2m.2.trans hTn⟩ h12
      (w := V / 2 ^ i) (θ := c * r ^ i) (σ := σ) hw hw0 hθ hσ
    refine h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
      (measure_mono ?_))
    · have h2 : (c * r ^ i) ^ 2 / (2 * (V / 2 ^ i)) = c ^ 2 / (2 * V) * (2 * r ^ 2) ^ i := by
        rw [mul_pow (2 : ℝ), mul_pow c, ← pow_mul, ← pow_mul, mul_comm i 2]
        field_simp
      rw [h2, hAdef]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    · rintro ω ⟨m1, m2⟩
      have h3' : c * r ^ i / 2 ≤ ε := by linarith
      exact ⟨fun q => (m1 q).trans (by linarith), le_trans (by linarith) m2⟩
  -- the sum
  have hlevel : ∀ i : ℕ, P (⋃ k ∈ Finset.range (2 ^ i), S i k 1 ∪ S i k (-1)) ≤
      ENNReal.ofReal (2 ^ i * 2 * Real.exp (-(A * (2 * r ^ 2) ^ i))) * B := by
    intro i
    refine (measure_biUnion_finset_le _ _).trans ?_
    have h1 : ∀ k ∈ Finset.range (2 ^ i), P (S i k 1 ∪ S i k (-1)) ≤
        2 * (ENNReal.ofReal (Real.exp (-(A * (2 * r ^ 2) ^ i))) * B) := by
      intro k hk
      rw [two_mul]
      exact (measure_union_le _ _).trans (add_le_add
        (hone i k (Finset.mem_range.1 hk) 1 (by norm_num))
        (hone i k (Finset.mem_range.1 hk) (-1) (by norm_num)))
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ i * 2),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ i), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
    push_cast
    ring
  refine (measure_mono_ae hcover).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum hlevel).trans ?_))
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (tsum_tail hA hρ) _

end Field

end C12

open C12 in
/-- C12, from C11, P01, P02, P03, P08 and S08. -/
theorem C12_chaining_holds (h1 : C11_replacedVariance) (h2 : P01_normalization)
    (h3 : P02_brownian) (h4 : P03_killed) (h5 : P08_tilt) (h6 : S08_variance) : C12_chaining := by
  intro χ hχ M hM b d ε η hb hε hη
  obtain ⟨C, L1, h11⟩ := h1 χ hχ M hM
  set C1 := max C 1 with hC1
  have hC10 : 0 < C1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set r : ℝ := Real.sqrt (Real.sqrt (1 / 2)) with hr
  have hr2 : r ^ 2 = Real.sqrt (1 / 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr0 : 0 < r := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have hρ : 7 / 5 ≤ 2 * r ^ 2 := by
    rw [hr2]
    have : (7 : ℝ) / 10 ≤ Real.sqrt (1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hr1 : r < 1 := by
    have h7 : Real.sqrt (1 / 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; norm_num
    rw [hr, Real.sqrt_lt' one_pos, one_pow]
    exact h7
  set c : ℝ := (1 - r) * ε / 2 with hc
  have hc0 : 0 < c := by rw [hc]; have := sub_pos.2 hr1; positivity
  set W : ℝ → ℝ := fun L => C1 * Real.exp (-2 * L) with hW
  set A : ℝ → ℝ := fun L => c ^ 2 / (2 * W L) with hA
  set K : ℝ := Real.exp (-2 * cstar χ) + 1 with hK
  set K0 : ℝ := Real.exp (2 * |d|) * 4 * ((b + ε) * (max (b + ε + (d + ε)) 0) ^ 2) * K with hK0
  have hAeq : ∀ L, A L = c ^ 2 / (2 * C1) * Real.exp (2 * L) := by
    intro L
    have : Real.exp (-2 * L) = (Real.exp (2 * L))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    simp only [hA, hW, this]
    field_simp
  have hAtop : Tendsto A atTop atTop := by
    have h7 : Tendsto (fun L : ℝ => Real.exp (2 * L)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)
    have h8 := h7.const_mul_atTop (show 0 < c ^ 2 / (2 * C1) by positivity)
    exact h8.congr fun L => (hAeq L).symm
  have hWz : Tendsto W atTop (𝓝 0) := by
    have h7 : Tendsto (fun L : ℝ => Real.exp (-2 * L)) atTop (𝓝 0) := by
      have h8 : Tendsto (fun L : ℝ => Real.exp (-(2 * L))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
      exact h8.congr fun L => by ring_nf
    simpa [hW] using h7.const_mul C1
  have hsmallK : Tendsto (fun L => K0 * Real.exp (-(A L))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hAtop).const_mul K0
    simpa using this
  have hL : ∀ᶠ L in atTop, L1 ≤ L ∧ 0 ≤ L ∧ W L ≤ ε / 2 ∧ 10 ≤ A L ∧
      K0 * Real.exp (-(A L)) < η := by
    filter_upwards [eventually_ge_atTop L1, eventually_ge_atTop (0 : ℝ),
      hWz.eventually_le_const (show (0 : ℝ) < ε / 2 by positivity),
      hAtop.eventually_ge_atTop 10, hsmallK.eventually_lt_const hη] with L a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 hL
  refine ⟨L0, fun L hLL => ?_⟩
  obtain ⟨hL1, hLpos, hWε, hA10, hηL⟩ := hL0 L hLL
  have htop : Tendsto (Vsc χ) atTop atTop := (h6 χ hχ).2.2.2.1
  have hP1 : ∀ᶠ N : ℝ in atTop, N ^ 2 * Real.exp (-(slope (Vsc χ N)) ^ 2 * Vsc χ N / 2) *
      Vsc χ N ^ (-(3 : ℝ) / 2) ≤ K :=
    (h2 χ hχ).eventually_le_const (by rw [hK]; linarith)
  filter_upwards [h11 L hL1, eventually_ge_atTop (1 : ℝ), htop.eventually_ge_atTop (max 1 L), hP1]
    with N h11N hN hnL hPN
  intro Ω _ P _ h Fl hin x y hy
  dsimp only
  set n := Vsc χ N with hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hnL
  have hn0 : 0 ≤ n := by linarith
  have hnpos : 0 < n := by linarith
  set T := n - L with hT
  have hT0 : 0 ≤ T := by rw [hT]; exact sub_nonneg.2 (le_trans (le_max_right _ _) hnL)
  have hTn : T ≤ n := by rw [hT]; linarith
  set a := slope n with ha
  have han : a * n = mlat n := by
    rw [ha, slope]; field_simp
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hnpos).trans (by linarith)
  have ha0 : 0 ≤ a := by
    rw [ha, slope, mlat]; exact div_nonneg (by linarith) hn0
  have ha2 : a ≤ 2 := by
    rw [ha, slope, mlat, div_le_iff₀ hnpos]; linarith
  have hclock : ∀ s ∈ Set.Icc 0 T, clock P h x y s ≤ W L := by
    intro s hs
    have h7 := h11N Ω P h Fl hin x y hy s hs
    have h8 : clock P h x y s = ∫ ω, (h s y ω - h s x ω) ^ 2 ∂P :=
      variance_of_integral_eq_zero (memLp_diff hin s x y).aestronglyMeasurable.aemeasurable
        (int_diff hin s x y)
    rw [h8]
    exact h7.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  -- the event, at countably many times
  have hevent : {ω | Below n b h ω x ∧ mlat n - d ≤ h n x ω ∧
        ∃ s ∈ Set.Icc 0 T, ε < |h s y ω - h s x ω|} ⊆
      {ω | (∀ q : D, h (n * ((q : ℚ) : ℝ)) x ω - a * (n * ((q : ℚ) : ℝ)) ≤ b) ∧
        a * n - d ≤ h n x ω ∧
        ∃ q : D, ε < |h (T * ((q : ℚ) : ℝ)) y ω - h (T * ((q : ℚ) : ℝ)) x ω|} := by
    rintro ω ⟨m1, m2, s, hs, m3⟩
    refine ⟨fun q => m1 _ (time_mem hn0 q), by rw [han]; exact m2, ?_⟩
    by_contra hcon
    push Not at hcon
    have hφ : Continuous fun t : ℝ => |h (T * t) y ω - h (T * t) x ω| :=
      (((hin.continuous y ω).comp (continuous_const.mul continuous_id)).sub
        ((hin.continuous x ω).comp (continuous_const.mul continuous_id))).abs
    rcases hT0.eq_or_lt with hTz | hTpos
    · have h7 := hcon one
      have h8 : s = 0 := le_antisymm (hs.2.trans hTz.symm.le) hs.1
      rw [← hTz, zero_mul] at h7
      rw [h8] at m3
      linarith
    · have hu : s / T ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 hT0, (div_le_one hTpos).2 hs.2⟩
      have h7 := le_of_rat hφ hcon _ hu
      rw [mul_div_cancel₀ _ hTpos.ne'] at h7
      linarith
  have hsmall : ∀ q : D, a * clock P h x y (T * ((q : ℚ) : ℝ)) / 2 ≤ ε / 2 := by
    intro q
    have h7 := hclock _ (time_mem hT0 q)
    have h8 : a * clock P h x y (T * ((q : ℚ) : ℝ)) ≤ 2 * W L :=
      mul_le_mul ha2 h7 (variance_nonneg _ _) (by norm_num)
    linarith
  have hu := untilt_le (P := P) h3 h5 hχ hN hin x y hn hn0 a b d ε T ha0 hT0 hTn hsmall
  have hch := chaining_le (P := P) h3 h5 hχ hN hin x y hn hn0 b d ε T (W L) r hε hT0 hTn
    (hclock T ⟨hT0, le_rfl⟩) (mul_pos hC10 (Real.exp_pos _)) hr0 hr1 hρ hA10
  have hbar := bar_le (P := P) h3 h4 hχ hN hin x hn hn1 (b + ε) (d + ε) (by linarith)
  set R : ℝ := Real.exp (a * d - a ^ 2 * n / 2) * (4 * Real.exp (-(A L))) *
    ((b + ε) * (max (b + ε + (d + ε)) 0) ^ 2 * n ^ (-(3 : ℝ) / 2)) with hR
  have hR0 : 0 ≤ R := by
    have : 0 ≤ b + ε := by linarith
    positivity
  have htot : P {ω | Below n b h ω x ∧ mlat n - d ≤ h n x ω ∧
      ∃ s ∈ Set.Icc 0 T, ε < |h s y ω - h s x ω|} ≤ ENNReal.ofReal R := by
    refine (measure_mono hevent).trans (hu.trans ?_)
    refine (mul_le_mul_right (hch.trans (mul_le_mul_right hbar _)) _).trans (le_of_eq ?_)
    rw [hR, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity)]
  have hreal := ENNReal.toReal_le_of_le_ofReal hR0 htot
  refine (mul_le_mul_of_nonneg_left hreal (sq_nonneg N)).trans ?_
  have had : Real.exp (a * d - a ^ 2 * n / 2) ≤
      Real.exp (2 * |d|) * Real.exp (-a ^ 2 * n / 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h7 : a * d ≤ 2 * |d| :=
      (mul_le_mul_of_nonneg_left (le_abs_self d) ha0).trans
        (mul_le_mul_of_nonneg_right ha2 (abs_nonneg d))
    have h8 : -a ^ 2 * n / 2 = -(a ^ 2 * n / 2) := by ring
    linarith
  set Z := N ^ 2 * Real.exp (-a ^ 2 * n / 2) * n ^ (-(3 : ℝ) / 2) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set m3 : ℝ := (b + ε) * (max (b + ε + (d + ε)) 0) ^ 2 with hm3
  have hm30 : 0 ≤ m3 := by
    have : 0 ≤ b + ε := by linarith
    positivity
  calc N ^ 2 * R
      ≤ N ^ 2 * (Real.exp (2 * |d|) * Real.exp (-a ^ 2 * n / 2) * (4 * Real.exp (-(A L))) *
          (m3 * n ^ (-(3 : ℝ) / 2))) := by
        rw [hR]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right had (by positivity)) (by positivity)) (sq_nonneg N)
    _ = Real.exp (2 * |d|) * 4 * m3 * Real.exp (-(A L)) * Z := by rw [hZ]; ring
    _ ≤ Real.exp (2 * |d|) * 4 * m3 * Real.exp (-(A L)) * K :=
        mul_le_mul_of_nonneg_left hPN (by positivity)
    _ = K0 * Real.exp (-(A L)) := by rw [hK0, hm3]; ring
    _ ≤ η := hηL.le

end D4
