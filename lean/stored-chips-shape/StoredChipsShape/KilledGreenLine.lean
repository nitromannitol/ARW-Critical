import StoredChipsShape.Claims
import StoredChipsThreshold.KilledWalkGreenBounds
import ArwStacks.NetExt
import ArwPoint.DiscreteMax

/-!
The Green function of the killing box on the line (S l.365-369). The function `(L - |x|)_+` solves
the discrete equation with a unit mass at the origin, so it is the Green function of the box. Two
integrations by parts on each side of the origin show that `(J - |x|)_+` is a Dirichlet Green
function of the interval. The scaled discrete function differs from it by at most `1 / n`.
-/

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (centred)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

/-! ### The discrete Green function -/

/-- `(L - |y|)_+` on the sites of the line. -/
private noncomputable def tent (L : ℕ) (y : Site 1) : ℝ := max ((L : ℝ) - |(y 0 : ℝ)|) 0

private lemma tent_in {L : ℕ} {y : Site 1} (h : |y 0| ≤ L) : tent L y = L - |(y 0 : ℝ)| :=
  max_eq_left (sub_nonneg.2 (by exact_mod_cast h))

private lemma nbrAvg_line (f : Site 1 → ℝ) (y : Site 1) :
    nbrAvg f y = (f (nbr y (0, true)) + f (nbr y (0, false))) / 2 := by
  simp [nbrAvg, Fintype.sum_prod_type]

private lemma tent_lap {L : ℕ} {y : Site 1} (h : |y 0| < L) :
    tent L y - nbrAvg (tent L) y = if y = 0 then 1 else 0 := by
  have e1 : nbr y (0, true) 0 = y 0 + 1 := by simp [nbr]
  have e2 : nbr y (0, false) 0 = y 0 - 1 := by simp [nbr, sub_eq_add_neg]
  have a1 : |nbr y (0, true) 0| ≤ L := by
    rw [e1]
    rcases abs_cases (y 0) with b | b <;> rcases abs_cases (y 0 + 1) with c | c <;> omega
  have a2 : |nbr y (0, false) 0| ≤ L := by
    rw [e2]
    rcases abs_cases (y 0) with b | b <;> rcases abs_cases (y 0 - 1) with c | c <;> omega
  rw [nbrAvg_line, tent_in h.le, tent_in a1, tent_in a2, e1, e2]
  push_cast
  rcases lt_trichotomy (y 0) 0 with h0 | h0 | h0
  · have hy : y ≠ 0 := fun h1 => by
      rw [h1] at h0
      exact lt_irrefl _ h0
    have h1 : (y 0 : ℝ) ≤ -1 := by exact_mod_cast (by omega : y 0 ≤ -1)
    rw [ite_eq_right hy, abs_of_nonpos (by linarith : (y 0 : ℝ) ≤ 0),
      abs_of_nonpos (by linarith : (y 0 : ℝ) + 1 ≤ 0),
      abs_of_nonpos (by linarith : (y 0 : ℝ) - 1 ≤ 0)]
    ring
  · have hy : y = 0 := funext fun i => by
      rw [Subsingleton.elim i 0, h0]
      rfl
    rw [ite_eq_left hy, h0]
    norm_num
  · have hy : y ≠ 0 := fun h1 => by
      rw [h1] at h0
      exact lt_irrefl _ h0
    have h1 : (1 : ℝ) ≤ y 0 := by exact_mod_cast (by omega : 1 ≤ y 0)
    rw [ite_eq_right hy, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y 0),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (y 0 : ℝ) + 1),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (y 0 : ℝ) - 1)]
    ring

private lemma mem_line {L : ℕ} {x : Site 1} : x ∈ centred 0 L ↔ |x 0| < L := by
  simp only [centred, Fintype.mem_piFinset, Finset.mem_Ioo, abs_lt, Pi.zero_apply]
  constructor
  · intro h
    have := h 0
    omega
  · intro h i
    rw [Subsingleton.elim i 0]
    omega

/-- Two functions that agree off `V` and have the same Laplacian on `V` satisfy one inequality. -/
private lemma le_of_lap {V : Finset (Site 1)} {f g : Site 1 → ℝ} (h0 : ∀ x ∉ V, f x = g x)
    (h : ∀ x ∈ V, f x - nbrAvg f x = g x - nbrAvg g x) {x : Site 1} (hx : x ∈ V) : f x ≤ g x := by
  have h1 : f x - g x ≤ 0 := by
    refine ArwPoint.DiscreteMax_holds 1 V (fun u => f u - g u) 0 (fun y hy => ?_)
      (fun y _ p hp => (sub_eq_zero.2 (h0 _ hp)).le) x hx
    have h2 := h y hy
    rw [nbrAvg_line] at h2 ⊢
    rw [nbrAvg_line] at h2
    linarith
  linarith

private lemma gpot_lap (V : Finset (Site 1)) (f : Site 1 → ℝ) (y : Site 1) (hy : y ∈ V) :
    gpot V f y - nbrAvg (gpot V f) y = f y := by
  have e : gpot V f = ext0 V (pot 1 V fun i => f i) := rfl
  rw [e]
  exact NetExt.ext0_lap V (fun i => f i) y hy

private lemma green_line (L : ℕ) (x : Site 1) : greenAt 1 (centred 0 L) 0 x = tent L x := by
  by_cases hx : x ∈ centred 0 L
  swap
  · have h1 : greenAt 1 (centred 0 L) 0 x = 0 := dite_eq_right fun h => hx h.2
    rw [mem_line, not_lt] at hx
    have h2 : (L : ℝ) ≤ |(x 0 : ℝ)| := by exact_mod_cast hx
    rw [h1, tent, max_eq_right (by linarith)]
  have h0 : (0 : Site 1) ∈ centred 0 L := by
    rw [mem_line] at hx ⊢
    rw [Pi.zero_apply, abs_zero]
    exact (abs_nonneg _).trans_lt hx
  obtain ⟨u, hu⟩ : ∃ u, u = gpot (centred 0 L) (fun y : Site 1 => if y = 0 then (1 : ℝ) else 0) :=
    ⟨_, rfl⟩
  have h1 : u x = greenAt 1 (centred 0 L) 0 x := by
    rw [hu, gpot_eq_sum _ _ hx, greenAt_symm _ 0 x]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' _ (0 : Site 1), ite_eq_left h0]
  have hout : ∀ y ∉ centred (0 : Site 1) L, u y = tent L y := fun y hy => by
    have h2 : u y = 0 := by
      rw [hu]
      unfold gpot ext0
      exact dite_eq_right hy
    rw [mem_line, not_lt] at hy
    have h3 : (L : ℝ) ≤ |(y 0 : ℝ)| := by exact_mod_cast hy
    rw [h2, tent, max_eq_right (by linarith)]
  have hin : ∀ y ∈ centred (0 : Site 1) L,
      u y - nbrAvg u y = tent L y - nbrAvg (tent L) y := fun y hy => by
    rw [tent_lap (mem_line.1 hy), hu]
    exact gpot_lap _ _ y hy
  rw [← h1]
  exact le_antisymm (le_of_lap hout hin hx)
    (le_of_lap (fun y hy => (hout y hy).symm) (fun y hy => (hin y hy).symm) hx)

/-! ### The Green function of the interval -/

/-- A real number as a point of `ℝ^1`. -/
private def ln (s : ℝ) : Pt 1 := WithLp.toLp 2 fun _ => s

/-- `(J - |x|)_+`. -/
private noncomputable def roof (J : ℕ) (x : Pt 1) : ℝ := max ((J : ℝ) - |x 0|) 0

private lemma roof_cont (J : ℕ) : Continuous (roof J) := by
  have h : Continuous fun x : Pt 1 => x 0 := by fun_prop
  exact (continuous_const.sub h.abs).max continuous_const

private lemma mem_big {J : ℕ} {x : Pt 1} : x ∈ bigCube 1 J ↔ |x 0| < J := by
  rw [abs_lt]
  constructor
  · intro h
    have h1 : -(J : ℝ) < x 0 ∧ x 0 < -(J : ℝ) + 2 * J := h 0
    exact ⟨h1.1, by linarith [h1.2]⟩
  · intro h i
    rw [Subsingleton.elim i 0]
    exact ⟨h.1, by linarith [h.2]⟩

private lemma roof_out {J : ℕ} {x : Pt 1} (h : (J : ℝ) ≤ |x 0|) : roof J x = 0 :=
  max_eq_right (by linarith)

private lemma norm_line (x : Pt 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma roof_integrable (J : ℕ) : Integrable (roof J) := by
  refine (roof_cont J).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Pt 1) J) fun x hx => roof_out ?_)
  rw [mem_closedBall_zero_iff, norm_line, not_le] at hx
  exact hx.le

/-- The two integrations by parts. -/
private lemma two_parts
    (h : ∀ p φ : ℝ → ℝ, ContDiff ℝ 2 p → ContDiff ℝ 2 φ → ∀ a b : ℝ,
      ∫ s in a..b, p s * deriv (deriv φ) s
        = p b * deriv φ b - p a * deriv φ a - (deriv p b * φ b - deriv p a * φ a)
          + ∫ s in a..b, deriv (deriv p) s * φ s)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {J : ℝ} (hJ : 0 ≤ J) (h1 : ψ J = 0) (h2 : ψ (-J) = 0) :
    ∫ s : ℝ, max (J - |s|) 0 * deriv (deriv ψ) s = -(2 * ψ 0) := by
  have hψ2 : ContDiff ℝ 2 ψ := by exact_mod_cast contDiff_infty.1 hψ 2
  have hc : Continuous fun s : ℝ => max (J - |s|) 0 * deriv (deriv ψ) s :=
    ((continuous_const.sub continuous_abs).max continuous_const).mul
      (ContDiff.iterate_deriv 2 hψ).continuous
  have hs : Function.support (fun s : ℝ => max (J - |s|) 0 * deriv (deriv ψ) s)
      ⊆ Set.Ioc (-J) J := fun s hs => by
    by_contra h3
    refine hs ?_
    have h4 : J ≤ |s| := by
      by_contra h5
      have h6 := abs_lt.1 (not_le.1 h5)
      exact h3 ⟨h6.1, h6.2.le⟩
    change max (J - |s|) 0 * deriv (deriv ψ) s = 0
    rw [max_eq_right (by linarith), zero_mul]
  have d1 : deriv (fun s : ℝ => J + s) = fun _ => 1 := funext fun s =>
    ((hasDerivAt_id s).const_add J).deriv
  have d2 : deriv (fun s : ℝ => J - s) = fun _ => -1 := funext fun s =>
    ((hasDerivAt_id s).const_sub J).deriv
  have hl : ∫ s in (-J)..0, max (J - |s|) 0 * deriv (deriv ψ) s = J * deriv ψ 0 - ψ 0 := by
    have e : ∫ s in (-J)..0, max (J - |s|) 0 * deriv (deriv ψ) s
        = ∫ s in (-J)..0, (J + s) * deriv (deriv ψ) s := by
      refine intervalIntegral.integral_congr fun s hs' => ?_
      rw [Set.uIcc_of_le (by linarith)] at hs'
      rw [abs_of_nonpos hs'.2, sub_neg_eq_add, max_eq_left (by linarith [hs'.1])]
    rw [e, h (fun s => J + s) ψ (contDiff_const.add contDiff_id) hψ2, d1, h2]
    simp
  have hr : ∫ s in (0 : ℝ)..J, max (J - |s|) 0 * deriv (deriv ψ) s = -(J * deriv ψ 0) - ψ 0 := by
    have e : ∫ s in (0 : ℝ)..J, max (J - |s|) 0 * deriv (deriv ψ) s
        = ∫ s in (0 : ℝ)..J, (J - s) * deriv (deriv ψ) s := by
      refine intervalIntegral.integral_congr fun s hs' => ?_
      rw [Set.uIcc_of_le hJ] at hs'
      rw [abs_of_nonneg hs'.1, max_eq_left (by linarith [hs'.2])]
    rw [e, h (fun s => J - s) ψ (contDiff_const.sub contDiff_id) hψ2, d2, h1]
    simp
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-J) 0)
      (hc.intervalIntegrable 0 J), hl, hr]
  ring

private lemma roof_solves (h0b : CompactnessAndLine) {J : ℕ} (_hJ : 1 ≤ J) :
    PoleGreen 1 J (roof J) := by
  obtain ⟨-, -, h1, h2, h3⟩ := h0b
  have h1' : ∀ f : Pt 1 → ℝ, ∫ x, f x = ∫ s : ℝ, f (ln s) := h1
  have h2' : ∀ φ : Pt 1 → ℝ, ContDiff ℝ 2 φ → ∀ s : ℝ,
      Laplacian.laplacian φ (ln s) = deriv (deriv fun s => φ (ln s)) s := h2
  have hout : ∀ x ∉ bigCube 1 J, roof J x = 0 := fun x hx =>
    roof_out (not_lt.1 fun h => hx (mem_big.2 h))
  refine ⟨(roof_cont J).continuousOn, hout, (roof_integrable J).integrableOn,
    fun φ hφ _ hsupp => ?_⟩
  have hφ0 : ∀ x ∉ bigCube 1 J, φ x = 0 := fun x hx => by
    by_contra h
    exact hx (hsupp (subset_tsupport φ h))
  have hln : ContDiff ℝ ∞ ln := contDiff_euclidean.2 fun _ => contDiff_id
  have hψ : ContDiff ℝ ∞ fun s => φ (ln s) := hφ.comp hln
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.1 hφ 2
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have b1 : φ (ln J) = 0 := hφ0 _ fun h => by
    have h4 : |(J : ℝ)| < J := mem_big.1 h
    exact absurd h4 (not_lt.2 (le_abs_self _))
  have b2 : φ (ln (-J)) = 0 := hφ0 _ fun h => by
    have h4 : |-(J : ℝ)| < J := mem_big.1 h
    rw [abs_neg] at h4
    exact absurd h4 (not_lt.2 (le_abs_self _))
  have e : ∫ x in bigCube 1 J, roof J x * Laplacian.laplacian φ x = -(2 * φ (ln 0)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hout x hx, zero_mul],
      h1', ← two_parts h3 hψ hJ0 b1 b2]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change roof J (ln s) * Laplacian.laplacian φ (ln s) = _
    rw [h2' φ hφ2 s]
    rfl
  have e0 : ln 0 = 0 := rfl
  rw [e, e0, Nat.cast_one]
  ring

/-! ### Convergence -/

private lemma scale_one (n : ℕ) : scale 1 n = n := by
  simp [scale]

private lemma box_side (J n : ℕ) : ⌈(J : ℝ) * scale 1 n⌉₊ = J * n := by
  rw [scale_one, ← Nat.cast_mul, Nat.ceil_natCast]

/-- The scaled function at a point. -/
private lemma scaled_eq (J : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : Pt 1) :
    scaledGreen 1 J n x = max ((J : ℝ) - |(⌊(n : ℝ) * x 0⌋ : ℝ)| / n) 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : cellOf (n : ℝ) x 0 = ⌊(n : ℝ) * x 0⌋ := rfl
  unfold scaledGreen greenS killBox
  rw [box_side, green_line, scale_one, tent, e, mul_max_of_nonneg _ _ (by positivity), mul_zero]
  congr 1
  push_cast
  field_simp

private lemma floor_near {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    abs (|(⌊(n : ℝ) * t⌋ : ℝ)| / n - abs t) ≤ 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : |(⌊(n : ℝ) * t⌋ : ℝ)| / n - |t| = (|(⌊(n : ℝ) * t⌋ : ℝ)| - |(n : ℝ) * t|) / n := by
    rw [abs_mul, abs_of_pos hn0]
    field_simp
  rw [e, abs_div, abs_of_pos hn0]
  refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_) hn0.le
  rw [abs_le]
  exact ⟨by linarith [Int.lt_floor_add_one ((n : ℝ) * t)],
    by linarith [Int.floor_le ((n : ℝ) * t)]⟩

private lemma scaled_near (J : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : Pt 1) :
    |scaledGreen 1 J n x - roof J x| ≤ 1 / n := by
  rw [scaled_eq J hn, roof]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact floor_near hn (x 0)

/-- Off the ball of radius `J + 1` both functions are `0`. -/
private lemma scaled_far (J : ℕ) {n : ℕ} (hn : 1 ≤ n) {x : Pt 1}
    (hx : x ∉ Metric.closedBall (0 : Pt 1) (J + 1)) : scaledGreen 1 J n x - roof J x = 0 := by
  rw [mem_closedBall_zero_iff, norm_line, not_le] at hx
  have h1 := abs_le.1 (floor_near hn (x 0))
  have h2 : (1 : ℝ) / n ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hn)]
    exact_mod_cast hn
  rw [scaled_eq J hn, roof_out (by linarith), max_eq_right (by linarith [h1.1]), sub_zero]

private lemma scaled_conv (J : ℕ) : ConvModes (scaledGreen 1 J) (roof J) := by
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hu : TendstoUniformly (scaledGreen 1 J) (roof J) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [eventually_ge_atTop 1, h0.eventually_lt_const hε] with n hn h1 x
    rw [dist_comm, Real.dist_eq]
    exact (scaled_near J hn x).trans_lt h1
  refine ⟨?_, hu.tendstoLocallyUniformly.tendstoLocallyUniformlyOn, fun _ => hu⟩
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / n)
      * volume (Metric.closedBall (0 : Pt 1) (J + 1))) atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h0)
      (Or.inr (measure_closedBall_lt_top (μ := volume) (x := (0 : Pt 1)) (r := J + 1)).ne)
    rwa [ENNReal.ofReal_zero, zero_mul] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Metric.closedBall (0 : Pt 1) (J + 1)
  · rw [Set.indicator_of_mem hx]
    exact ENNReal.ofReal_le_ofReal (scaled_near J hn x)
  · rw [Set.indicator_of_notMem hx, scaled_far J hn hx, abs_zero, ENNReal.ofReal_zero]

/-- `KilledGreenLine`. The premise `CellsAndLaplacian` in `ShapeFromClaims.lean` is not used. -/
theorem killedGreenLine_holds : CompactnessAndLine → KilledGreenLine := fun h0b J hJ =>
  ⟨fun _ x => green_line _ x, roof_cont J, roof_solves h0b hJ, scaled_conv J⟩

end HeightStacks.Shape
