/-
The equation of a limit of good windows (paired.tex l.344): `-½ U'' = p + q_* - h` on `(a, b)`,
`LimEquation`.  The balance of the windows is summed against `f(k/R)`.  The Poisson term is
controlled by the potential test through the Green function, the direction errors by the dense test
functions, step levels taken from `U`, and the oscillation and square tests.
-/
import PairedD1.Density.LimitStatements

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

/-- The discrete Laplacian `v(k) - (v(k-1) + v(k+1))/2`. -/
private noncomputable def lap (v : ℤ → ℝ) (k : ℤ) : ℝ := v k - (v (k - 1) + v (k + 1)) / 2

private lemma summable_fin {F : ℤ → ℝ} (S : Finset ℤ) (h : ∀ k, k ∉ S → F k = 0) : Summable F :=
  summable_of_ne_finset_zero h

private lemma tsum_shift (F : ℤ → ℝ) (d : ℤ) : ∑' k, F (k + d) = ∑' k, F k :=
  (Equiv.addRight d).tsum_eq F

private lemma shift_sums {g : ℤ → ℝ} (S : Finset ℤ) (hg : ∀ k, k ∉ S → g k = 0) (v : ℤ → ℝ) :
    Summable (fun k => g k * v (k - 1)) ∧ Summable (fun k => g k * v (k + 1)) ∧
      ∑' k, g k * v (k - 1) = ∑' k, g (k + 1) * v k ∧
      ∑' k, g k * v (k + 1) = ∑' k, g (k - 1) * v k := by
  refine ⟨summable_fin S fun k hk => by simp [hg k hk],
    summable_fin S fun k hk => by simp [hg k hk], ?_, ?_⟩
  · rw [← tsum_shift (fun k => g k * v (k - 1)) 1]
    simp only [add_sub_cancel_right]
  · rw [← tsum_shift (fun k => g k * v (k + 1)) (-1)]
    simp only [← sub_eq_add_neg, sub_add_cancel]

private lemma summable_shifted {g : ℤ → ℝ} (S : Finset ℤ) (hg : ∀ k, k ∉ S → g k = 0)
    (v : ℤ → ℝ) (d : ℤ) : Summable (fun k => g (k + d) * v k) := by
  refine summable_fin (S.image fun k => k - d) fun k hk => ?_
  rw [hg (k + d) fun h => hk (Finset.mem_image.2 ⟨k + d, h, by ring⟩), zero_mul]

/-- Summation by parts for the Laplacian. -/
private lemma tsum_mul_lap {g : ℤ → ℝ} (S : Finset ℤ) (hg : ∀ k, k ∉ S → g k = 0) (v : ℤ → ℝ) :
    ∑' k, g k * lap v k = ∑' k, lap g k * v k := by
  obtain ⟨h1, h2, e1, e2⟩ := shift_sums S hg v
  have h0 : Summable fun k => g k * v k := summable_fin S fun k hk => by simp [hg k hk]
  have h3 : Summable fun k => g (k + 1) * v k := summable_shifted S hg v 1
  have h4 : Summable fun k => g (k - 1) * v k := by
    simpa only [← sub_eq_add_neg] using summable_shifted S hg v (-1)
  have l : ∑' k, g k * lap v k
      = ∑' k, g k * v k - (∑' k, g k * v (k - 1) + ∑' k, g k * v (k + 1)) / 2 := by
    rw [← h1.tsum_add h2, ← tsum_div_const, ← h0.tsum_sub ((h1.add h2).div_const 2)]
    exact tsum_congr fun k => by unfold lap; ring
  have r : ∑' k, lap g k * v k
      = ∑' k, g k * v k - (∑' k, g (k - 1) * v k + ∑' k, g (k + 1) * v k) / 2 := by
    rw [← h4.tsum_add h3, ← tsum_div_const, ← h0.tsum_sub ((h4.add h3).div_const 2)]
    exact tsum_congr fun k => by unfold lap; ring
  rw [l, r, e1, e2]
  ring

/-- Summation by parts for the divergence of the direction errors. -/
private lemma tsum_mul_div {g : ℤ → ℝ} (S : Finset ℤ) (hg : ∀ k, k ∉ S → g k = 0) (v : ℤ → ℝ) :
    ∑' k, g k * (v (k - 1) - v (k + 1)) = ∑' k, v k * (g (k + 1) - g (k - 1)) := by
  obtain ⟨h1, h2, e1, e2⟩ := shift_sums S hg v
  have h3 : Summable fun k => g (k + 1) * v k := summable_shifted S hg v 1
  have h4 : Summable fun k => g (k - 1) * v k := by
    simpa only [← sub_eq_add_neg] using summable_shifted S hg v (-1)
  have l : ∑' k, g k * (v (k - 1) - v (k + 1))
      = ∑' k, g k * v (k - 1) - ∑' k, g k * v (k + 1) := by
    rw [← h1.tsum_sub h2]
    exact tsum_congr fun k => by ring
  have r : ∑' k, v k * (g (k + 1) - g (k - 1))
      = ∑' k, g (k + 1) * v k - ∑' k, g (k - 1) * v k := by
    rw [← h3.tsum_sub h4]
    exact tsum_congr fun k => by ring
  rw [l, r, e1, e2]

/-- `greenI a b · z` is the Green function: its Laplacian on `[a, b]` is the point mass at `z`. -/
private lemma lap_greenI {a b x z : ℤ} (hx : x ∈ Finset.Icc a b) (hz : z ∈ Finset.Icc a b) :
    lap (fun y => greenI a b y z) x = if x = z then 1 else 0 := by
  rw [Finset.mem_Icc] at hx hz
  have key : ∀ y : ℤ, a - 1 ≤ y → y ≤ b + 1 → greenI a b y z
      = 2 * ((min y z - a + 1 : ℤ) : ℝ) * ((b - max y z + 1 : ℤ) : ℝ) / ((b - a + 2 : ℤ) : ℝ) := by
    intro y h1 h2
    unfold greenI
    split_ifs with h
    · rfl
    · rw [Finset.mem_Icc, Finset.mem_Icc] at h
      rcases (show y = a - 1 ∨ y = b + 1 by omega) with rfl | rfl
      · rw [show min (a - 1) z - a + 1 = 0 by omega]
        simp
      · rw [show b - max (b + 1) z + 1 = 0 by omega]
        simp
  have hN : ((b - a + 2 : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (show (b - a + 2 : ℤ) ≠ 0 by omega)
  unfold lap
  simp only
  rw [key x (by omega) (by omega), key (x - 1) (by omega) (by omega),
    key (x + 1) (by omega) (by omega)]
  rcases lt_trichotomy x z with h | h | h
  · rw [ite_eq_right h.ne, min_eq_left h.le, max_eq_right h.le,
      min_eq_left (show x - 1 ≤ z by omega), max_eq_right (show x - 1 ≤ z by omega),
      min_eq_left (show x + 1 ≤ z by omega), max_eq_right (show x + 1 ≤ z by omega)]
    push_cast
    ring
  · subst h
    rw [ite_eq_left rfl, min_self, max_self,
      min_eq_left (show x - 1 ≤ x by omega), max_eq_right (show x - 1 ≤ x by omega),
      min_eq_right (show x ≤ x + 1 by omega), max_eq_left (show x ≤ x + 1 by omega)]
    push_cast at hN ⊢
    field_simp
    ring
  · rw [ite_eq_right h.ne', min_eq_right h.le, max_eq_left h.le,
      min_eq_right (show z ≤ x - 1 by omega), max_eq_left (show z ≤ x - 1 by omega),
      min_eq_right (show z ≤ x + 1 by omega), max_eq_left (show z ≤ x + 1 by omega)]
    push_cast
    ring

private lemma lap_potential {a b x : ℤ} (hx : x ∈ Finset.Icc a b) (ξ : ℤ → ℝ) :
    lap (fun y => ∑ z ∈ Finset.Icc a b, greenI a b y z * ξ z) x = ξ x := by
  have e : lap (fun y => ∑ z ∈ Finset.Icc a b, greenI a b y z * ξ z) x
      = ∑ z ∈ Finset.Icc a b, lap (fun y => greenI a b y z) x * ξ z := by
    unfold lap
    simp only
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e, Finset.sum_congr rfl fun z hz => by rw [lap_greenI hx hz]]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left hx]

/-- Riemann sums of a continuous function of compact support. -/
private lemma riemann (F : ℝ → ℝ) (hF : Continuous F) (hc : HasCompactSupport F) (R : ℕ → ℕ)
    (hR1 : ∀ j, 1 ≤ R j) (hR : Tendsto R atTop atTop) :
    Tendsto (fun j => (∑' k : ℤ, F ((k : ℝ) / R j)) / R j) atTop (𝓝 (∫ x, F x)) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x, F x ≠ 0 → |x| ≤ B := by
    obtain ⟨B, hB⟩ := hc.isCompact.isBounded.exists_norm_le
    exact ⟨B, fun x hx => hB x (subset_tsupport _ hx)⟩
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hF
  have key : ∀ r : ℕ, 1 ≤ r →
      (∑' k : ℤ, F ((k : ℝ) / r)) / r = ∫ x, F ((⌊(r : ℝ) * x⌋ : ℝ) / r) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    set G : ℤ → ℝ := fun k => F ((k : ℝ) / r) with hG
    set S : Finset ℤ := Finset.Icc (-⌈B * r⌉) ⌈B * r⌉ with hS
    have hG0 : ∀ k, k ∉ S → G k = 0 := by
      intro k hk
      by_contra h
      refine hk ?_
      have h1 := hB _ h
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0] at h1
      have h2 : |(k : ℝ)| ≤ (⌈B * r⌉ : ℝ) := h1.trans (Int.le_ceil _)
      have h3 : |k| ≤ ⌈B * r⌉ := by exact_mod_cast h2
      rw [hS, Finset.mem_Icc]
      exact abs_le.1 h3
    have step : ∀ y : ℝ, G ⌊y⌋
        = ∑ k ∈ S, (Set.Ico (k : ℝ) (k + 1)).indicator (fun _ => G k) y := by
      intro y
      have e : ∀ k : ℤ, (Set.Ico (k : ℝ) (k + 1)).indicator (fun _ => G k) y
          = if ⌊y⌋ = k then G k else 0 := by
        intro k
        rw [Set.indicator_apply]
        exact if_congr (by rw [Set.mem_Ico, Int.floor_eq_iff]) rfl rfl
      rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · exact hG0 _ h
    have hint : ∫ y : ℝ, G ⌊y⌋ = ∑' k, G k := by
      rw [tsum_eq_sum hG0]
      simp_rw [step]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_indicator_const _ measurableSet_Ico]
        simp
      · intro k _
        exact (integrable_indicator_iff measurableSet_Ico).2
          (integrableOn_const (by simp))
    have h := Measure.integral_comp_mul_left (fun y : ℝ => G ⌊y⌋) (r : ℝ)
    rw [hint, abs_of_pos (inv_pos.2 hr0), smul_eq_mul] at h
    rw [show (∫ x, F ((⌊(r : ℝ) * x⌋ : ℝ) / r)) = ∫ x, G ⌊(r : ℝ) * x⌋ from rfl, h,
      div_eq_inv_mul]
  have hlim : Tendsto (fun j => ∫ x, F ((⌊(R j : ℝ) * x⌋ : ℝ) / R j)) atTop (𝓝 (∫ x, F x)) := by
    refine tendsto_integral_of_dominated_convergence
      ((Set.Icc (-(B + 1)) (B + 1)).indicator fun _ => C) (fun j => ?_) ?_ (fun j => ?_) ?_
    · exact (hF.measurable.comp ((measurable_of_countable fun k : ℤ => (k : ℝ) / R j).comp
        (measurable_const_mul (R j : ℝ)).floor)).aestronglyMeasurable
    · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    · refine Eventually.of_forall fun x => ?_
      have hr0 : (0 : ℝ) < R j := by exact_mod_cast hR1 j
      by_cases h : F ((⌊(R j : ℝ) * x⌋ : ℝ) / R j) = 0
      · rw [h, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => (norm_nonneg _).trans (hC 0)) _
      have h1 := abs_le.1 (hB _ h)
      have h2 : (⌊(R j : ℝ) * x⌋ : ℝ) / R j ≤ x := by
        rw [div_le_iff₀ hr0, mul_comm]
        exact Int.floor_le _
      have h3 : x ≤ (⌊(R j : ℝ) * x⌋ : ℝ) / R j + 1 := by
        rw [div_add_one hr0.ne', le_div_iff₀ hr0]
        have := Int.lt_floor_add_one ((R j : ℝ) * x)
        have h1r : (1 : ℝ) ≤ R j := by exact_mod_cast hR1 j
        nlinarith
      rw [Set.indicator_of_mem (by constructor <;> linarith [h1.1, h1.2])]
      exact hC _
    · refine Eventually.of_forall fun x => (hF.tendsto x).comp ?_
      have h0 : Tendsto (fun j => (1 : ℝ) / R j) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hR)
      have h1 : Tendsto (fun j => x - (1 : ℝ) / R j) atTop (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).sub h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun j => ?_)
        (fun j => ?_)
      · have hr0 : (0 : ℝ) < R j := by exact_mod_cast hR1 j
        show x - 1 / (R j : ℝ) ≤ (⌊(R j : ℝ) * x⌋ : ℝ) / R j
        rw [le_div_iff₀ hr0, sub_mul, one_div_mul_cancel hr0.ne', mul_comm]
        exact (Int.sub_one_lt_floor _).le
      · have hr0 : (0 : ℝ) < R j := by exact_mod_cast hR1 j
        show (⌊(R j : ℝ) * x⌋ : ℝ) / R j ≤ x
        rw [div_le_iff₀ hr0, mul_comm]
        exact Int.floor_le _
  exact hlim.congr fun j => (key (R j) (hR1 j)).symm

private lemma lipschitz_of_deriv {F : ℝ → ℝ} (hd : Differentiable ℝ F) {C : ℝ}
    (hC : ∀ x, |deriv F x| ≤ C) (u v : ℝ) : |F u - F v| ≤ C * |u - v| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := F) (C := C)
    (fun x _ => hd x) (fun x _ => by simpa using hC x) convex_univ (Set.mem_univ v)
    (Set.mem_univ u)
  simpa only [Real.norm_eq_abs] using h

/-- The second difference of a `C²` function. -/
private lemma second_diff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x t η : ℝ} (ht : 0 ≤ t)
    (h : ∀ y, |y - x| ≤ t → |deriv (deriv f) y - deriv (deriv f) x| ≤ η) :
    |f (x + t) + f (x - t) - 2 * f x - deriv (deriv f) x * t ^ 2| ≤ 2 * η * t ^ 2 := by
  have h2 : ContDiff ℝ (1 + 1) f := by rwa [one_add_one_eq_two]
  have hd : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hd1 : Differentiable ℝ (deriv f) :=
    (contDiff_succ_iff_deriv.1 h2).2.2.differentiable one_ne_zero
  have hη : 0 ≤ η := (abs_nonneg _).trans (h x (by simpa using ht))
  set c := deriv (deriv f) x with hc
  set χ : ℝ → ℝ := fun s => deriv f (x + s) - deriv f (x - s) - 2 * c * s with hχ
  set ψ : ℝ → ℝ := fun s => f (x + s) + f (x - s) - 2 * f x - c * s ^ 2 with hψ
  have dχ : ∀ s, HasDerivAt χ (deriv (deriv f) (x + s) + deriv (deriv f) (x - s) - 2 * c) s := by
    intro s
    have a := (hd1 (x + s)).hasDerivAt.comp_const_add x s
    have b := (hd1 (x - s)).hasDerivAt.comp_const_sub x s
    have e := (a.sub b).sub ((hasDerivAt_id s).const_mul (2 * c))
    exact e.congr_deriv (by ring)
  have dψ : ∀ s, HasDerivAt ψ (χ s) s := by
    intro s
    have a := (hd (x + s)).hasDerivAt.comp_const_add x s
    have b := (hd (x - s)).hasDerivAt.comp_const_sub x s
    have e := ((a.add b).sub_const (2 * f x)).sub ((hasDerivAt_pow 2 s).const_mul c)
    exact e.congr_deriv (by simp only [hχ, Nat.cast_ofNat]; ring)
  have mem0 : (0 : ℝ) ∈ Set.Icc 0 t := Set.left_mem_Icc.2 ht
  have bχ : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖χ s‖ ≤ 2 * η * t := by
    intro s hs
    have l := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * η)
      (fun y _ => (dχ y).hasDerivWithinAt) (s := Set.Icc 0 t) (fun y hy => by
        have h1 := h (x + y) (by rw [add_sub_cancel_left, abs_of_nonneg hy.1]; exact hy.2)
        have h3 := h (x - y) (by
          rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hy.1]; exact hy.2)
        rw [Real.norm_eq_abs, show deriv (deriv f) (x + y) + deriv (deriv f) (x - y) - 2 * c
          = (deriv (deriv f) (x + y) - c) + (deriv (deriv f) (x - y) - c) by ring]
        exact (abs_add_le _ _).trans (by linarith)) (convex_Icc 0 t) mem0 hs
    have e0 : χ 0 = 0 := by simp [hχ]
    rw [e0, sub_zero, sub_zero, Real.norm_eq_abs s, abs_of_nonneg hs.1] at l
    exact l.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  have l := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * η * t)
    (fun y _ => (dψ y).hasDerivWithinAt) (s := Set.Icc 0 t) bχ (convex_Icc 0 t) mem0
    (Set.right_mem_Icc.2 ht)
  have e0 : ψ 0 = 0 := by simp [hψ, two_mul]
  rw [e0, sub_zero, sub_zero, Real.norm_eq_abs t, abs_of_nonneg ht, Real.norm_eq_abs] at l
  calc _ = |ψ t| := by rw [hψ]
    _ ≤ 2 * η * t * t := l
    _ = 2 * η * t ^ 2 := by ring

private lemma card_line (A R : ℕ) (hA : 1 ≤ A) (hR : 1 ≤ R) :
    ((Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R)).card : ℝ) ≤ 3 * A * R := by
  have h1 : (Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R)).card = 2 * (A * R) + 1 := by
    rw [Int.card_Icc]
    have e : (A : ℤ) * R = ((A * R : ℕ) : ℤ) := by push_cast; ring
    omega
  have h2 : (1 : ℝ) ≤ A * R := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_pos hA hR).ne'
  rw [h1]
  push_cast
  nlinarith

private lemma abs_sum_line (A R : ℕ) (hA : 1 ≤ A) (hR : 1 ≤ R) (F : ℤ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ k ∈ Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R), |F k| ≤ c) :
    |∑ k ∈ Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R), F k| ≤ 3 * A * R * c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_line A R hA hR) hc

/-- The side of the odometer: `∑ lap g · u / R → -½ ∫ U f''`. -/
private lemma lap_limit (A M : ℕ) (hA : 1 ≤ A) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (hsuppA : tsupport f ⊆ Set.Ioo (-(A : ℝ)) A)
    (κ : ℝ) (hκ : 0 < κ) (hκf : ∀ x ∈ tsupport f, |x| ≤ A - 2 * κ)
    (B2 : ℝ) (hB20 : 0 ≤ B2) (U : ℝ → ℝ) (hUc0 : ContinuousOn U (Set.Ioo (-(A : ℝ)) A))
    (hUb : ∀ x ∈ Set.Ioo (-(A : ℝ)) A, 0 ≤ U x ∧ U x ≤ M)
    (R : ℕ → ℕ) (hR1 : ∀ j, 1 ≤ R j) (hR : Tendsto R atTop atTop) (v : ℕ → ℤ → ℕ)
    (hun : ∀ κ : ℝ, 0 < κ → ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
      ∀ x ∈ Set.Icc (-((A : ℝ) - κ)) ((A : ℝ) - κ),
        |(v j ⌊(R j : ℝ) * x⌋ : ℝ) / (R j : ℝ) ^ 2 - U x| ≤ η)
    (lapI : ∀ᶠ j in atTop, ∀ k, k ∉ Finset.Icc (-((A : ℤ) * R j)) ((A : ℤ) * R j) →
      lap (fun i : ℤ => f ((i : ℝ) / R j)) k = 0)
    (lapb : ∀ᶠ j in atTop, ∀ k : ℤ,
      |(R j : ℝ) ^ 2 * lap (fun i : ℤ => f ((i : ℝ) / R j)) k| ≤ B2 + 1)
    (lapf : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ k : ℤ,
      |(R j : ℝ) ^ 2 * lap (fun i : ℤ => f ((i : ℝ) / R j)) k
        + deriv (deriv f) ((k : ℝ) / R j) / 2| ≤ η) :
    Tendsto (fun j => (∑' k, lap (fun i : ℤ => f ((i : ℝ) / R j)) k * (v j k : ℝ)) / R j) atTop
      (𝓝 (∫ x, -(1 / 2) * (U x * deriv (deriv f) x))) := by
  have hf2 : ContDiff ℝ (1 + 1) f := by rwa [one_add_one_eq_two]
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf2).2.2
  have hf''c : Continuous (deriv (deriv f)) := hf1.continuous_deriv le_rfl
  have hf''s : HasCompactSupport (deriv (deriv f)) := hfc.deriv.deriv
  have htsf : tsupport (deriv (deriv f)) ⊆ tsupport f :=
    (tsupport_deriv_subset (𝕜 := ℝ)).trans (tsupport_deriv_subset (𝕜 := ℝ))
  have hRinv : Tendsto (fun j => (1 : ℝ) / R j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hR)
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hA0 : (0 : ℝ) < A := by linarith
  have hfout : ∀ x : ℝ, A - 2 * κ < |x| → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => absurd (hκf x h) (not_le.2 hx)
  set g : ℕ → ℤ → ℝ := fun j k => f ((k : ℝ) / R j) with hgdef
  set u : ℕ → ℤ → ℝ := fun j k => (v j k : ℝ) with hudef
  set I : ℕ → Finset ℤ := fun j => Finset.Icc (-((A : ℤ) * R j)) ((A : ℤ) * R j) with hIdef
  have sumI : ∀ (j : ℕ) (F : ℤ → ℝ) (c : ℝ), 0 ≤ c → (∀ k ∈ I j, |F k| ≤ c) →
      |∑ k ∈ I j, F k| ≤ 3 * A * R j * c := fun j F c hc h =>
    abs_sum_line A (R j) hA (hR1 j) F c hc h
  -- the left side
  set F : ℝ → ℝ := fun x => -(1 / 2) * (U x * deriv (deriv f) x) with hFdef
  have hFc : Continuous F := by
    refine continuous_const.mul (continuous_iff_continuousAt.2 fun x => ?_)
    by_cases hx : x ∈ tsupport f
    · exact (hUc0.continuousAt (Ioo_mem_nhds (hsuppA hx).1 (hsuppA hx).2)).mul
        hf''c.continuousAt
    · have h0 : deriv (deriv f) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h => hx (htsf h)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [h0] with y hy
      rw [hy]
      simp
  have hFs : HasCompactSupport F :=
    (HasCompactSupport.mul_left (f := U) hf''s).mul_left
  change Tendsto (fun j => (∑' k, lap (g j) k * u j k) / R j) atTop (𝓝 (∫ x, F x))
  have main := riemann F hFc hFs R hR1 hR
  have diff : Tendsto (fun j => (∑' k, lap (g j) k * u j k) / R j
      - (∑' k : ℤ, F ((k : ℝ) / R j)) / R j) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set η : ℝ := ε / (6 * A * (B2 + 1 + M)) with hη
    have hden : (0 : ℝ) < 6 * A * (B2 + 1 + M) := by
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      have : (0 : ℝ) < B2 + 1 + M := by linarith
      positivity
    have hη0 : 0 < η := div_pos hε hden
    filter_upwards [lapI, lapb, lapf η hη0, hRinv.eventually (gt_mem_nhds hκ),
      hun κ hκ η hη0] with j hI hb hlf hk hunj
    have hr0 : (0 : ℝ) < R j := by exact_mod_cast hR1 j
    have Fz : ∀ k : ℤ, A - 2 * κ < |(k : ℝ) / R j| → F ((k : ℝ) / R j) = 0 := by
      intro k h
      have : (k : ℝ) / R j ∉ tsupport (deriv (deriv f)) := fun hm =>
        absurd (hκf _ (htsf hm)) (not_le.2 h)
      simp only [hFdef, image_eq_zero_of_notMem_tsupport this, mul_zero]
    have FI : ∀ k, k ∉ I j → F ((k : ℝ) / R j) = 0 := by
      intro k hk'
      apply Fz
      have h1 : ¬ |k| ≤ (A : ℤ) * R j := fun h => hk' (Finset.mem_Icc.2 (abs_le.1 h))
      have h2 : (A : ℝ) * R j < |(k : ℝ)| := by exact_mod_cast not_le.1 h1
      rw [abs_div, abs_of_pos hr0, lt_div_iff₀ hr0]
      nlinarith
    have term : ∀ k ∈ I j, |lap (g j) k * u j k - F ((k : ℝ) / R j)|
        ≤ η * (B2 + 1) + M * η := by
      intro k _
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      by_cases hx : |(k : ℝ) / R j| ≤ A - κ
      swap
      · rw [not_le] at hx
        have z : ∀ i : ℤ, k - 1 ≤ i → i ≤ k + 1 → g j i = 0 := by
          intro i h1 h2
          apply hfout
          have h3 : |(k : ℝ) - i| ≤ 1 := by
            have a : (i : ℝ) ≤ k + 1 := by exact_mod_cast h2
            have b : (k : ℝ) - 1 ≤ i := by exact_mod_cast h1
            rw [abs_le]
            constructor <;> linarith
          have h4 : |(k : ℝ) / R j - (i : ℝ) / R j| ≤ 1 / R j := by
            rw [div_sub_div_same, abs_div, abs_of_pos hr0]
            gcongr
          have h5 := abs_sub_abs_le_abs_sub ((k : ℝ) / R j) ((i : ℝ) / R j)
          linarith
        have l0 : lap (g j) k = 0 := by
          unfold lap
          rw [z k (by omega) (by omega), z (k - 1) le_rfl (by omega),
            z (k + 1) (by omega) le_rfl]
          ring
        rw [l0, Fz k (by linarith), zero_mul, sub_zero, abs_zero]
        positivity
      have hxm : (k : ℝ) / R j ∈ Set.Icc (-((A : ℝ) - κ)) ((A : ℝ) - κ) := abs_le.1 hx
      have h1 := hunj _ hxm
      rw [mul_div_cancel₀ _ hr0.ne', Int.floor_intCast] at h1
      change |u j k / (R j : ℝ) ^ 2 - U ((k : ℝ) / R j)| ≤ η at h1
      have h2 := U ((k : ℝ) / R j)
      have hxA : (k : ℝ) / R j ∈ Set.Ioo (-(A : ℝ)) A :=
        ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
      obtain ⟨U0, UM⟩ := hUb _ hxA
      have e : lap (g j) k * u j k - F ((k : ℝ) / R j)
          = (u j k / (R j : ℝ) ^ 2 - U ((k : ℝ) / R j)) * ((R j : ℝ) ^ 2 * lap (g j) k)
            + U ((k : ℝ) / R j)
              * ((R j : ℝ) ^ 2 * lap (g j) k + deriv (deriv f) ((k : ℝ) / R j) / 2) := by
        simp only [hFdef]
        field_simp
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (u j k / (R j : ℝ) ^ 2 - U ((k : ℝ) / R j)),
        abs_mul (U ((k : ℝ) / R j)), abs_of_nonneg U0]
      exact add_le_add (mul_le_mul h1 (hb k) (abs_nonneg _) hη0.le)
        (mul_le_mul UM (hlf k) (abs_nonneg _) hM0)
    have e : (∑' k, lap (g j) k * u j k) - (∑' k : ℤ, F ((k : ℝ) / R j))
        = ∑ k ∈ I j, (lap (g j) k * u j k - F ((k : ℝ) / R j)) := by
      rw [tsum_eq_sum (s := I j) (fun k hk' => by rw [hI k hk', zero_mul]),
        tsum_eq_sum (s := I j) FI, Finset.sum_sub_distrib]
    rw [Real.dist_eq, sub_zero, div_sub_div_same, e, abs_div, abs_of_pos hr0, div_lt_iff₀ hr0]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    refine (sumI j _ _ (by positivity) term).trans_lt ?_
    have e2 : 3 * (A : ℝ) * R j * (η * (B2 + 1) + M * η) = ε / 2 * R j := by
      have hne : (B2 + 1 + M : ℝ) ≠ 0 := by
        have : (0 : ℝ) < B2 + 1 + M := by linarith
        exact this.ne'
      rw [hη]
      field_simp
      ring
    rw [e2]
    exact mul_lt_mul_of_pos_right (by linarith) hr0
  have := diff.add main
  rw [zero_add] at this
  exact this.congr fun j => sub_add_cancel _ _

set_option maxHeartbeats 1000000 in
-- the three approximations of the direction errors share the blocks and levels
/-- The direction errors tested against `f(·/R)` are `o(R)`. -/
private lemma dir_limit (A M : ℕ) (hA : 1 ≤ A) (K K' : ℝ) (Φ : ℕ → ℝ → ℝ) (hΦ : DenseIn A Φ)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hsuppA : tsupport f ⊆ Set.Ioo (-(A : ℝ)) A)
    (κ : ℝ) (hκ : 0 < κ) (hκf : ∀ x ∈ tsupport f, |x| ≤ A - 2 * κ)
    (B1 : ℝ) (hB10 : 0 ≤ B1) (hB1 : ∀ x, ‖deriv f x‖ ≤ B1)
    (U : ℝ → ℝ) (hUc0 : ContinuousOn U (Set.Ioo (-(A : ℝ)) A))
    (hU0' : ∀ x ∈ Set.Ioo (-(A : ℝ)) A, 0 ≤ U x)
    (R : ℕ → ℕ) (hR1 : ∀ j, 1 ≤ R j) (hR : Tendsto R atTop atTop) (ω : ℕ → SStacks 1)
    (v : ℕ → ℤ → ℕ) (hodo : ∀ j y, v j y ≤ M * R j ^ 2)
    (hun : ∀ κ : ℝ, 0 < κ → ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
      ∀ x ∈ Set.Icc (-((A : ℝ) - κ)) ((A : ℝ) - κ),
        |(v j ⌊(R j : ℝ) * x⌋ : ℝ) / (R j : ℝ) ^ 2 - U x| ≤ η)
    (hsq : ∀ᶠ j in atTop, SquaresOK K A M (R j) (ω j))
    (hweak : ∀ (i N : ℕ) (c : List ℕ) (n : ℕ), 1 ≤ N → ∀ᶠ j in atTop,
      WeakDirOK (Φ i) A M N c (1 / (n + 1)) (R j) (ω j))
    (hosc : ∀ (N : ℕ) (c : List ℕ) (n : ℕ), 1 ≤ N → ∀ᶠ j in atTop,
      OscOK K' (1 / (n + 1)) A M N c (R j) (ω j)) :
    Tendsto (fun j => (∑ y ∈ Finset.Icc (-((A : ℤ) * R j)) ((A : ℤ) * R j),
        dirErr (ω j) y (v j y)
          * (f ((((y + 1 : ℤ)) : ℝ) / R j) - f ((((y - 1 : ℤ)) : ℝ) / R j))) / R j)
      atTop (𝓝 0) := by
  have hfd : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hRr : Tendsto (fun j => (R j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  have hRinv : Tendsto (fun j => (1 : ℝ) / R j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hRr
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hA0 : (0 : ℝ) < A := by linarith
  set g : ℕ → ℤ → ℝ := fun j k => f ((k : ℝ) / R j) with hgdef
  set u : ℕ → ℤ → ℝ := fun j k => (v j k : ℝ) with hudef
  set D : ℕ → ℤ → ℝ := fun j y => dirErr (ω j) y (v j y) with hDdef
  set I : ℕ → Finset ℤ := fun j => Finset.Icc (-((A : ℤ) * R j)) ((A : ℤ) * R j) with hIdef
  have hcard : ∀ j, ((I j).card : ℝ) ≤ 3 * A * R j := fun j => card_line A (R j) hA (hR1 j)
  change Tendsto (fun j => (∑ y ∈ I j, D j y * (g j (y + 1) - g j (y - 1))) / R j) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set S : ℝ := Real.sqrt (3 * A * |K|) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set δ : ℝ := min 1 (ε / (6 * (S + 1))) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hta : 2 * δ * S ≤ ε / 3 := by
    have h1 : δ * (6 * (S + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith only [h1, hδ0]
  set τ : ℝ := ε / (6 * (B1 + 1) * (|K'| + 1)) with hτdef
  have hτ0 : 0 < τ := div_pos hε (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (show 0 < ε / 4 by linarith) (pow_pos hτ0 2))
  set h : ℝ := 1 / ((n : ℝ) + 1) with hhdef
  have hh0 : 0 < h := by positivity
  have hhε : h < ε / 4 := hn.trans_le (min_le_left _ _)
  have htb : 2 * (B1 + 1) * (|K'| * Real.sqrt h) ≤ ε / 3 := by
    have h1 : Real.sqrt h ≤ τ := by
      rw [← Real.sqrt_sq hτ0.le]
      exact Real.sqrt_le_sqrt (hn.le.trans (min_le_right _ _))
    have h2 : τ * (6 * (B1 + 1) * (|K'| + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    have h3 : |K'| * Real.sqrt h ≤ (|K'| + 1) * τ :=
      mul_le_mul (by linarith) h1 (Real.sqrt_nonneg _) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * (B1 + 1) by linarith only [hB10])
    nlinarith only [h2, h4]
  obtain ⟨i, hψsupp, hψ⟩ := hΦ.2 f ⟨hf, hfc, hsuppA⟩ (-((A : ℝ) - κ)) (A - κ)
    (fun x hx => abs_lt.1 (lt_of_le_of_lt (hκf x hx) (by linarith))) δ hδ0
  set ψ := Φ i with hψdef
  have hψd : Differentiable ℝ ψ := (hΦ.1 i).1.differentiable two_ne_zero
  have hψ' : ∀ x, |deriv ψ x| ≤ B1 + 1 := by
    intro x
    have h1 := abs_le.1 (hψ x).2
    have h2 := abs_le.1 (hB1 x)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hfψ : ∀ a b : ℝ, |(f a - ψ a) - (f b - ψ b)| ≤ δ * |a - b| := fun a b =>
    lipschitz_of_deriv (F := fun x => f x - ψ x) (hfd.sub hψd) (fun x => by
      rw [show (fun x => f x - ψ x) = f - ψ from rfl, deriv_sub (hfd x) (hψd x), abs_sub_comm]
      exact (hψ x).2) a b
  -- blocks and levels
  have hUc : ContinuousOn U (Set.Icc (-((A : ℝ) - κ / 4)) (A - κ / 4)) :=
    hUc0.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨δU, hδU, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hUc) (h / 4) (by linarith)
  obtain ⟨Nb, hNb⟩ := exists_nat_one_div_lt
    (lt_min (lt_min (show 0 < h / 4 by linarith) (show 0 < κ / 4 by linarith)) hδU)
  set N : ℕ := Nb + 1 with hNdef
  have hN0 : (0 : ℝ) < N := by positivity
  have hNinv : (1 : ℝ) / N < min (min (h / 4) (κ / 4)) δU := by
    simpa only [hNdef, Nat.cast_add, Nat.cast_one] using hNb
  have hN1 : (1 : ℝ) / N < h / 4 := hNinv.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hN2 : (1 : ℝ) / N < κ / 4 := hNinv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hN3 : (1 : ℝ) / N < δU := hNinv.trans_le (min_le_right _ _)
  set c : List ℕ := (List.range (2 * A * N + 1)).map
    (fun i : ℕ => ⌊(N : ℝ) * U (-(A : ℝ) + i / N)⌋₊) with hcdef
  filter_upwards [hsq, hweak i N c n (Nat.succ_le_succ (Nat.zero_le _)),
    hosc N c n (Nat.succ_le_succ (Nat.zero_le _)),
    hRinv.eventually (gt_mem_nhds (show 0 < κ / 2 by linarith)),
    hun (κ / 2) (by linarith) (h / 4) (by linarith),
    hRr.eventually_ge_atTop (4 / h + 1), eventually_ge_atTop 0] with j hs hwk hos hk hunj hbig _
  have hr0 : (0 : ℝ) < R j := by exact_mod_cast hR1 j
  have hr1 : (1 : ℝ) ≤ R j := by exact_mod_cast hR1 j
  set L : ℤ → ℕ := fun y => stepLevel A M N c (R j) y with hLdef
  set Dl : ℤ → ℝ := fun y => dirErr (ω j) y (L y) with hDl
  set dg : ℤ → ℝ := fun y => g j (y + 1) - g j (y - 1) with hdg
  set dψ : ℤ → ℝ := fun y => ψ (((y : ℝ) + 1) / R j) - ψ (((y : ℝ) - 1) / R j) with hdψ
  have split : ∑ y ∈ I j, D j y * dg y = (∑ y ∈ I j, D j y * (dg y - dψ y))
      + (∑ y ∈ I j, (D j y - Dl y) * dψ y) + ∑ y ∈ I j, Dl y * dψ y := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  -- the approximation of the test function
  have Ta : |∑ y ∈ I j, D j y * (dg y - dψ y)| ≤ 2 * δ * S * R j := by
    have hm0 : ∀ y : ℤ, 0 ≤ maxErr (ω j) y (M * R j ^ 2) := fun y =>
      (abs_nonneg _).trans (Finset.le_sup' (fun m => |dirErr (ω j) y m|)
        (Finset.mem_range.2 (Nat.succ_pos _)))
    have hD : ∀ y, |D j y| ≤ maxErr (ω j) y (M * R j ^ 2) := fun y =>
      Finset.le_sup' (fun m => |dirErr (ω j) y m|)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (hodo j y)))
    have hd : ∀ y : ℤ, |dg y - dψ y| ≤ δ * (2 / R j) := by
      intro y
      have h1 := hfψ (((y : ℝ) + 1) / R j) (((y : ℝ) - 1) / R j)
      have e1 : dg y - dψ y
          = (f (((y : ℝ) + 1) / R j) - ψ (((y : ℝ) + 1) / R j))
            - (f (((y : ℝ) - 1) / R j) - ψ (((y : ℝ) - 1) / R j)) := by
        simp only [hdg, hdψ, hgdef]
        push_cast
        ring
      have e2 : ((y : ℝ) + 1) / R j - ((y : ℝ) - 1) / R j = 2 / R j := by ring
      rw [e2, abs_of_nonneg (show (0 : ℝ) ≤ 2 / R j by positivity), ← e1] at h1
      exact h1
    have hsum : ∑ y ∈ I j, maxErr (ω j) y (M * R j ^ 2) ≤ S * (R j : ℝ) ^ 2 := by
      have h0 : 0 ≤ ∑ y ∈ I j, maxErr (ω j) y (M * R j ^ 2) :=
        Finset.sum_nonneg fun y _ => hm0 y
      have h1 := sq_sum_le_card_mul_sum_sq (s := I j)
        (f := fun y => maxErr (ω j) y (M * R j ^ 2))
      have h2 : ∑ y ∈ I j, maxErr (ω j) y (M * R j ^ 2) ^ 2 ≤ |K| * (R j : ℝ) ^ 3 :=
        le_trans hs (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
      have h3 : (∑ y ∈ I j, maxErr (ω j) y (M * R j ^ 2)) ^ 2
          ≤ (S * (R j : ℝ) ^ 2) ^ 2 := by
        refine h1.trans ?_
        have e : (S * (R j : ℝ) ^ 2) ^ 2 = (3 * A * R j) * (|K| * (R j : ℝ) ^ 3) := by
          rw [mul_pow, hSdef, Real.sq_sqrt (by positivity)]
          ring
        rw [e]
        exact mul_le_mul (hcard j) h2 (Finset.sum_nonneg fun y _ => sq_nonneg _)
          (by positivity)
      exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 h3
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ y ∈ I j, |D j y * (dg y - dψ y)|
        ≤ (∑ y ∈ I j, maxErr (ω j) y (M * R j ^ 2)) * (δ * (2 / R j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hD y) (hd y) (abs_nonneg _) (hm0 y)
    refine h1.trans ((mul_le_mul_of_nonneg_right hsum (by positivity)).trans (le_of_eq ?_))
    field_simp
  -- the step levels
  have Tb : |∑ y ∈ I j, (D j y - Dl y) * dψ y| ≤ 2 * (B1 + 1) * (|K'| * Real.sqrt h) * R j := by
    set osc : ℤ → ℝ := fun y => oscErr (ω j) y (M * R j ^ 2) (L y) (h * (R j : ℝ) ^ 2)
      with hoscdef
    have ho0 : ∀ y, 0 ≤ osc y := by
      intro y
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_range.2 (Nat.succ_pos (M * R j ^ 2))))
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    have hdψb : ∀ y, |dψ y| ≤ (B1 + 1) * (2 / R j) := by
      intro y
      have h1 := lipschitz_of_deriv hψd hψ' (((y : ℝ) + 1) / R j) (((y : ℝ) - 1) / R j)
      have e2 : ((y : ℝ) + 1) / R j - ((y : ℝ) - 1) / R j = 2 / R j := by ring
      rwa [e2, abs_of_nonneg (show (0 : ℝ) ≤ 2 / R j by positivity)] at h1
    have term : ∀ y ∈ I j, |(D j y - Dl y) * dψ y| ≤ osc y * ((B1 + 1) * (2 / R j)) := by
      intro y hy
      by_cases h0 : dψ y = 0
      · rw [h0, mul_zero, abs_zero]
        exact mul_nonneg (ho0 y) (mul_nonneg (by linarith) (by positivity))
      set x : ℝ := (y : ℝ) / R j with hxdef
      have hx : |x| < A - κ / 2 := by
        have h1 : ψ (((y : ℝ) + 1) / R j) ≠ 0 ∨ ψ (((y : ℝ) - 1) / R j) ≠ 0 := by
          by_contra h2
          push Not at h2
          exact h0 (by simp only [hdψ, h2.1, h2.2, sub_self])
        have e1 : ((y : ℝ) + 1) / R j = x + 1 / R j := by rw [hxdef]; ring
        have e2 : ((y : ℝ) - 1) / R j = x - 1 / R j := by rw [hxdef]; ring
        have hpos : (0 : ℝ) < 1 / R j := by positivity
        rw [abs_lt]
        rcases h1 with h1 | h1
        · have h2 := hψsupp (subset_tsupport _ h1)
          rw [e1] at h2
          constructor <;> linarith [h2.1, h2.2]
        · have h2 := hψsupp (subset_tsupport _ h1)
          rw [e2] at h2
          constructor <;> linarith [h2.1, h2.2]
      have hxx := abs_lt.1 hx
      have hxm : x ∈ Set.Icc (-((A : ℝ) - κ / 2)) ((A : ℝ) - κ / 2) :=
        ⟨hxx.1.le, hxx.2.le⟩
      -- the block of `y`
      have hyI := Finset.mem_Icc.1 hy
      have hylt : -((A : ℤ) * R j) < y ∧ y < (A : ℤ) * R j := by
        have h1 : |(y : ℝ)| < A * R j := by
          have h2 : |x| < A := by linarith
          rw [hxdef, abs_div, abs_of_pos hr0, div_lt_iff₀ hr0] at h2
          exact h2
        have h3 : |y| < (A : ℤ) * R j := by exact_mod_cast h1
        exact abs_lt.1 h3
      set z : ℤ := (y + (A : ℤ) * R j) * N / (R j : ℤ) with hzdef
      have hRz : (0 : ℤ) < R j := by exact_mod_cast hR1 j
      have hNz : (0 : ℤ) < N := by exact_mod_cast Nat.succ_pos Nb
      have hz0 : 0 ≤ z := Int.ediv_nonneg (mul_nonneg (by omega) hNz.le) hRz.le
      have hz1 : z * (R j : ℤ) ≤ (y + (A : ℤ) * R j) * N := Int.ediv_mul_le _ hRz.ne'
      have hz2 : (y + (A : ℤ) * R j) * N < (z + 1) * (R j : ℤ) :=
        Int.lt_ediv_add_one_mul_self _ hRz
      set m : ℕ := z.toNat with hmdef
      have hmz : (m : ℤ) = z := Int.toNat_of_nonneg hz0
      have hm : m < 2 * A * N + 1 := by
        have h1 : z * (R j : ℤ) < (2 * A * N : ℤ) * (R j : ℤ) := by
          refine lt_of_le_of_lt hz1 ?_
          have h2 := mul_lt_mul_of_pos_right
            (show y + (A : ℤ) * R j < 2 * ((A : ℤ) * R j) by omega) hNz
          calc _ < 2 * ((A : ℤ) * R j) * N := h2
            _ = _ := by ring
        have h3 : z < (2 * A * N : ℤ) := lt_of_mul_lt_mul_right h1 hRz.le
        have h4 : (m : ℤ) < ((2 * A * N : ℕ) : ℤ) := by rw [hmz]; push_cast; exact h3
        have h5 : m < 2 * A * N := by exact_mod_cast h4
        omega
      set t : ℝ := -(A : ℝ) + m / N with htdef
      have ht1 : t ≤ x ∧ x < t + 1 / N := by
        have c1 : (m : ℝ) * R j ≤ ((y : ℝ) + A * R j) * N := by
          have : (m : ℤ) * R j ≤ (y + (A : ℤ) * R j) * N := by rw [hmz]; exact hz1
          exact_mod_cast this
        have c2 : ((y : ℝ) + A * R j) * N < ((m : ℝ) + 1) * R j := by
          have : (y + (A : ℤ) * R j) * N < ((m : ℤ) + 1) * R j := by rw [hmz]; exact hz2
          exact_mod_cast this
        have e1 : t = ((m : ℝ) - A * N) / N := by rw [htdef]; field_simp; ring
        have e2 : t + 1 / N = ((m : ℝ) + 1 - A * N) / N := by rw [htdef]; field_simp; ring
        rw [e2, e1, hxdef, div_le_div_iff₀ hN0 hr0, div_lt_div_iff₀ hr0 hN0]
        exact ⟨by linarith only [c1], by linarith only [c2]⟩
      have hxI : x ∈ Set.Icc (-((A : ℝ) - κ / 4)) ((A : ℝ) - κ / 4) :=
        ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
      have htI : t ∈ Set.Icc (-((A : ℝ) - κ / 4)) ((A : ℝ) - κ / 4) :=
        ⟨by linarith [ht1.2, hxm.1], by linarith [ht1.1, hxm.2]⟩
      have hUt : |U x - U t| ≤ h / 4 := by
        have : dist x t < δU := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [ht1.1])]
          linarith [ht1.2]
        exact (huc x hxI t htI this).le
      have htA : t ∈ Set.Ioo (-(A : ℝ)) A := ⟨by linarith [htI.1], by linarith [htI.2]⟩
      have hU0 : 0 ≤ U t := (hU0' t htA)
      -- the level
      set cm : ℕ := ⌊(N : ℝ) * U t⌋₊ with hcm
      have hget : c.getD m 0 = cm := by
        rw [hcdef, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hm]
        rfl
      have hL : L y = min (M * R j ^ 2) (cm * R j ^ 2 / N) := by
        simp only [hLdef, stepLevel]
        rw [← hzdef, ← hmdef, hget]
      set a : ℕ := cm * R j ^ 2 / N with hadef
      have ha : (a : ℝ) ≤ cm * (R j : ℝ) ^ 2 / N ∧ cm * (R j : ℝ) ^ 2 / N < a + 1 := by
        have e : a = ⌊((cm * R j ^ 2 : ℕ) : ℝ) / (N : ℝ)⌋₊ := (Nat.floor_div_eq_div _ _).symm
        have e2 : ((cm * R j ^ 2 : ℕ) : ℝ) = cm * (R j : ℝ) ^ 2 := by push_cast; ring
        rw [e, e2]
        exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
      have hcm1 : (cm : ℝ) / N ≤ U t ∧ U t - 1 / N < (cm : ℝ) / N := by
        have c1 : (cm : ℝ) ≤ N * U t := Nat.floor_le (by positivity)
        have c2 : (N : ℝ) * U t < cm + 1 := Nat.lt_floor_add_one _
        constructor
        · rw [div_le_iff₀ hN0]; linarith
        · rw [lt_div_iff₀ hN0, sub_mul, one_div_mul_cancel hN0.ne']; linarith
      have haU : |(a : ℝ) - U t * (R j : ℝ) ^ 2| ≤ h / 4 * (R j : ℝ) ^ 2 + 1 := by
        have e : cm * (R j : ℝ) ^ 2 / N = (cm : ℝ) / N * (R j : ℝ) ^ 2 := by ring
        rw [e] at ha
        have hr2 : (0 : ℝ) ≤ (R j : ℝ) ^ 2 := by positivity
        have c1 := mul_le_mul_of_nonneg_right hcm1.1 hr2
        have c2 := mul_le_mul_of_nonneg_right
          (show U t - h / 4 ≤ (cm : ℝ) / N by linarith [hcm1.2]) hr2
        rw [abs_le]
        constructor <;> linarith only [ha.1, ha.2, c1, c2]
      have huU : |u j y - U x * (R j : ℝ) ^ 2| ≤ h / 4 * (R j : ℝ) ^ 2 := by
        have h1 := hunj _ hxm
        rw [hxdef, mul_div_cancel₀ _ hr0.ne', Int.floor_intCast, ← hxdef] at h1
        change |u j y / (R j : ℝ) ^ 2 - U x| ≤ h / 4 at h1
        have hr2 : (0 : ℝ) < (R j : ℝ) ^ 2 := by positivity
        have e : u j y - U x * (R j : ℝ) ^ 2
            = (u j y / (R j : ℝ) ^ 2 - U x) * (R j : ℝ) ^ 2 := by
          field_simp
        rw [e, abs_mul, abs_of_pos hr2]
        exact mul_le_mul_of_nonneg_right h1 hr2.le
      have hone : (1 : ℝ) ≤ h / 4 * (R j : ℝ) ^ 2 := by
        have h1 : 4 / h ≤ (R j : ℝ) := by linarith
        have h2 : 4 ≤ (R j : ℝ) * h := (div_le_iff₀ hh0).1 h1
        have h3 : (R j : ℝ) ≤ (R j : ℝ) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_left hr0.le hr1
        nlinarith only [h2, mul_le_mul_of_nonneg_left h3 hh0.le]
      have hua : |u j y - (a : ℝ)| ≤ h * (R j : ℝ) ^ 2 := by
        have hr2 : (0 : ℝ) ≤ (R j : ℝ) ^ 2 := by positivity
        have h1 := abs_le.1 huU
        have h2 := abs_le.1 haU
        have h3 := abs_le.1 hUt
        have c1 := mul_le_mul_of_nonneg_right h3.1 hr2
        have c2 := mul_le_mul_of_nonneg_right h3.2 hr2
        rw [abs_le]
        constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, c1, c2, hone]
      have huL : |u j y - (L y : ℝ)| ≤ h * (R j : ℝ) ^ 2 := by
        rw [hL]
        rcases le_total (M * R j ^ 2) a with hle | hle
        · rw [min_eq_left hle]
          have c1 : u j y ≤ ((M * R j ^ 2 : ℕ) : ℝ) := by
            simp only [hudef]
            exact_mod_cast hodo j y
          have c2 : ((M * R j ^ 2 : ℕ) : ℝ) ≤ a := by exact_mod_cast hle
          have h1 := abs_le.1 hua
          rw [abs_le]
          constructor <;> linarith [h1.1, h1.2]
        · rwa [min_eq_right hle]
      have hDosc : |D j y - Dl y| ≤ osc y := by
        have h1 := Finset.le_sup' (s := Finset.range (M * R j ^ 2 + 1))
          (fun m' : ℕ => if |(m' : ℝ) - (L y : ℝ)| ≤ h * (R j : ℝ) ^ 2
            then |dirErr (ω j) y m' - dirErr (ω j) y (L y)| else 0)
          (Finset.mem_range.2 (Nat.lt_succ_of_le (hodo j y)))
        rw [ite_eq_left (by exact huL)] at h1
        exact h1
      rw [abs_mul]
      exact mul_le_mul hDosc (hdψb y) (abs_nonneg _) (ho0 y)
    have hsum : ∑ y ∈ I j, osc y ≤ |K'| * Real.sqrt h * (R j : ℝ) ^ 2 :=
      le_trans hos (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self K') (Real.sqrt_nonneg _)) (by positivity))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum term).trans ?_)
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hsum
      (mul_nonneg (by linarith) (by positivity))).trans (le_of_eq ?_)
    field_simp
  have Tc : |∑ y ∈ I j, Dl y * dψ y| ≤ h * R j := hwk
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hr0, div_lt_iff₀ hr0, split]
  refine (abs_add_three _ _ _).trans_lt ((add_le_add (add_le_add Ta Tb) Tc).trans_lt ?_)
  have e : 2 * δ * S * R j + 2 * (B1 + 1) * (|K'| * Real.sqrt h) * R j + h * R j
      = (2 * δ * S + 2 * (B1 + 1) * (|K'| * Real.sqrt h) + h) * R j := by ring
  rw [e]
  exact mul_lt_mul_of_pos_right (by linarith) hr0

set_option maxHeartbeats 1000000 in
-- the six terms of the balance share the windows and the test function
theorem LimEquation_holds : LimEquation := by
  intro hWB hO hB p A M hA hM K K' Φ hΦ s l hl hsq hpot hweak hosc f hf hfc hfs
  -- the windows of the subsequence
  set R : ℕ → ℕ := fun j => s.R (l.φ j) with hRdef
  set w : ℕ → Win := fun j => s.w (l.φ j) with hwdef
  set ω : ℕ → SStacks 1 := fun j => s.ω (l.φ j) with hωdef
  have hφ : Tendsto l.φ atTop atTop := hl.mono.tendsto_atTop
  have hR1 : ∀ j, 1 ≤ R j := fun j => s.R_pos _
  have hR : Tendsto R atTop atTop := s.R_top.comp hφ
  have hRr : Tendsto (fun j => (R j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  have hRinv : Tendsto (fun j => (1 : ℝ) / R j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hRr
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hA0 : (0 : ℝ) < A := by linarith
  -- the test function
  have hf2 : ContDiff ℝ (1 + 1) f := by rwa [one_add_one_eq_two]
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf2).2.2
  have hfd : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hfcont : Continuous f := hf.continuous
  have hf''c : Continuous (deriv (deriv f)) := hf1.continuous_deriv le_rfl
  have hf''s : HasCompactSupport (deriv (deriv f)) := hfc.deriv.deriv
  have htsf : tsupport (deriv (deriv f)) ⊆ tsupport f :=
    (tsupport_deriv_subset (𝕜 := ℝ)).trans (tsupport_deriv_subset (𝕜 := ℝ))
  obtain ⟨B1, hB1⟩ := hfc.deriv.exists_bound_of_continuous hf1.continuous
  obtain ⟨B2, hB2⟩ := hf''s.exists_bound_of_continuous hf''c
  have hB10 : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0)
  have hB20 : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0)
  have hsuppA : tsupport f ⊆ Set.Ioo (-(A : ℝ)) A := fun x hx =>
    ⟨lt_of_le_of_lt hl.ends.1 (hfs hx).1, lt_of_lt_of_le (hfs hx).2 hl.ends.2.2.2⟩
  obtain ⟨κ, hκ, hκf⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ tsupport f, |x| ≤ A - 2 * κ := by
    obtain ⟨m, hm, hmax⟩ := (hfc.isCompact.insert 0).exists_isMaxOn (Set.insert_nonempty _ _)
      continuous_abs.continuousOn
    have hmA : |m| < A := by
      rcases hm with rfl | hm
      · simpa using hA0
      · exact abs_lt.2 (hsuppA hm)
    refine ⟨(A - |m|) / 2, by linarith, fun x hx => ?_⟩
    have : |x| ≤ |m| := hmax (Set.mem_insert_of_mem _ hx)
    linarith
  obtain ⟨σ, hσ, hσf⟩ : ∃ σ : ℝ, 0 < σ ∧ ∀ x ∈ tsupport f, l.a + σ ≤ x ∧ x ≤ l.b - σ := by
    rcases (tsupport f).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by simp [h] at hx⟩
    obtain ⟨m, hm, hmin⟩ := hfc.isCompact.exists_isMinOn h continuous_id.continuousOn
    obtain ⟨n, hn, hmax⟩ := hfc.isCompact.exists_isMaxOn h continuous_id.continuousOn
    refine ⟨min (m - l.a) (l.b - n), lt_min (by linarith [(hfs hm).1]) (by linarith [(hfs hn).2]),
      fun x hx => ?_⟩
    have h1 : m ≤ x := hmin hx
    have h2 : x ≤ n := hmax hx
    have h3 := min_le_left (m - l.a) (l.b - n)
    have h4 := min_le_right (m - l.a) (l.b - n)
    exact ⟨by linarith, by linarith⟩
  have hfout : ∀ x : ℝ, A - 2 * κ < |x| → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => absurd (hκf x h) (not_le.2 hx)
  -- the functions on the lattice
  set g : ℕ → ℤ → ℝ := fun j k => f ((k : ℝ) / R j) with hgdef
  set u : ℕ → ℤ → ℝ := fun j k => ((w j).odo (ω j) k : ℝ) with hudef
  set D : ℕ → ℤ → ℝ := fun j y => dirErr (ω j) y ((w j).odo (ω j) y) with hDdef
  set oc : ℕ → ℤ → ℝ := fun j k => ((w j).occ (ω j) k : ℝ) with hocdef
  set ξ : ℕ → ℤ → ℝ := fun j k => (((ω j).1 (pt k) : ℕ) : ℝ) - (p : ℝ) with hξdef
  set q : ℕ → ℤ → ℝ := fun j k =>
    if k ∈ Finset.Ico (w j).qlo ((w j).qlo + (w j).qlen) then 2 else 0 with hqdef
  set I : ℕ → Finset ℤ := fun j => Finset.Icc (-((A : ℤ) * R j)) ((A : ℤ) * R j) with hIdef
  have hodo : ∀ j k, (w j).odo (ω j) k ≤ M * R j ^ 2 := by
    intro j k
    have h := s.bdd (l.φ j) (pt k)
    exact ENat.toNat_le_of_le_natCast h
  have hfin : ∀ j v, sOdoV 1 (w j).sites ((w j).data (ω j)) v ≠ ⊤ := fun j v =>
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (s.bdd (l.φ j) v)
  have hcard : ∀ j, ((I j).card : ℝ) ≤ 3 * A * R j := fun j => card_line A (R j) hA (hR1 j)
  have sumI : ∀ (j : ℕ) (F : ℤ → ℝ) (c : ℝ), 0 ≤ c → (∀ k ∈ I j, |F k| ≤ c) →
      |∑ k ∈ I j, F k| ≤ 3 * A * R j * c := fun j F c hc h =>
    abs_sum_line A (R j) hA (hR1 j) F c hc h
  -- far enough along, `g` is supported well inside the window
  have geo : ∀ᶠ j in atTop, ∀ k, g j k ≠ 0 → (w j).lo + 2 ≤ k ∧ k ≤ (w j).hi - 2 := by
    filter_upwards [hl.lo_lim.eventually (gt_mem_nhds (show l.a < l.a + σ / 2 by linarith)),
      hl.hi_lim.eventually (lt_mem_nhds (show l.b - σ / 2 < l.b by linarith)),
      hRr.eventually_ge_atTop (4 / σ)] with j h1 h2 h3 k hk
    have hr0 : (0 : ℝ) < R j := by exact_mod_cast hR1 j
    have hk' := hσf _ (subset_tsupport _ hk)
    have h4 : (4 : ℝ) ≤ R j * σ := (div_le_iff₀ hσ).1 h3
    change ((w j).lo : ℝ) / R j < l.a + σ / 2 at h1
    change l.b - σ / 2 < ((w j).hi : ℝ) / R j at h2
    rw [div_lt_iff₀ hr0] at h1
    rw [lt_div_iff₀ hr0] at h2
    rw [le_div_iff₀ hr0, div_le_iff₀ hr0] at hk'
    have a : ((w j).lo : ℝ) + 2 ≤ k := by linarith [hk'.1]
    have b : (k : ℝ) + 2 ≤ (w j).hi := by linarith [hk'.2]
    have a' : (w j).lo + 2 ≤ k := by exact_mod_cast a
    have b' : k + 2 ≤ (w j).hi := by exact_mod_cast b
    exact ⟨a', by omega⟩
  have geoI : ∀ᶠ j in atTop, ∀ k, g j k ≠ 0 →
      -((A : ℤ) * R j) + 3 ≤ k ∧ k ≤ (A : ℤ) * R j - 3 := by
    filter_upwards [geo] with j hj k hk
    obtain ⟨h1, h2⟩ := hj k hk
    obtain ⟨o1, -, -, o4, -⟩ := s.ok (l.φ j)
    change -radius A (R j) ≤ (w j).lo at o1
    change (w j).hi ≤ radius A (R j) at o4
    unfold radius at o1 o4
    omega
  have gI : ∀ᶠ j in atTop, ∀ k, k ∉ I j → g j k = 0 := by
    filter_upwards [geoI] with j hj k hk
    by_contra h
    have := hj k h
    exact hk (Finset.mem_Icc.2 (by omega))
  have lapI : ∀ᶠ j in atTop, ∀ k, k ∉ I j → lap (g j) k = 0 := by
    filter_upwards [geoI] with j hj k hk
    have hk' : ¬ (-((A : ℤ) * R j) ≤ k ∧ k ≤ (A : ℤ) * R j) := fun h => hk (Finset.mem_Icc.2 h)
    have z : ∀ i, k - 1 ≤ i → i ≤ k + 1 → g j i = 0 := by
      intro i h1 h2
      by_contra h
      have := hj i h
      omega
    unfold lap
    rw [z k (by omega) (by omega), z (k - 1) le_rfl (by omega), z (k + 1) (by omega) le_rfl]
    ring
  -- the second differences
  have lapf : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ k : ℤ,
      |(R j : ℝ) ^ 2 * lap (g j) k + deriv (deriv f) ((k : ℝ) / R j) / 2| ≤ η := by
    intro η hη
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1
      (hf''s.uniformContinuous_of_continuous hf''c) η hη
    filter_upwards [hRinv.eventually (gt_mem_nhds hδ)] with j hj k
    have hr0 : (0 : ℝ) < R j := by exact_mod_cast hR1 j
    set x : ℝ := (k : ℝ) / R j with hx
    set t : ℝ := 1 / (R j : ℝ) with ht
    have ht0 : 0 < t := by positivity
    have h := second_diff hf (x := x) (t := t) (η := η) ht0.le fun y hy => by
      have : dist y x < δ := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt hy hj
      exact (huc this).le
    have e1 : (((k - 1 : ℤ)) : ℝ) / R j = x - t := by rw [hx, ht]; push_cast; ring
    have e2 : (((k + 1 : ℤ)) : ℝ) / R j = x + t := by rw [hx, ht]; push_cast; ring
    have e : (R j : ℝ) ^ 2 * lap (g j) k + deriv (deriv f) x / 2
        = -(f (x + t) + f (x - t) - 2 * f x - deriv (deriv f) x * t ^ 2) / (2 * t ^ 2) := by
      unfold lap
      simp only [hgdef]
      rw [e1, e2, ← hx, ht]
      field_simp
      ring
    rw [e, abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 2 * t ^ 2 by positivity),
      div_le_iff₀ (by positivity)]
    linarith
  have lapb : ∀ᶠ j in atTop, ∀ k : ℤ, |(R j : ℝ) ^ 2 * lap (g j) k| ≤ B2 + 1 := by
    filter_upwards [lapf 1 one_pos] with j hj k
    have h1 := abs_le.1 (hj k)
    have h2 := abs_le.1 (hB2 ((k : ℝ) / R j))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the identity
  have ident : ∀ᶠ j in atTop,
      (∑' k, lap (g j) k * u j k) / R j
        = (∑' k, g j k * ξ j k) / R j + p * ((∑' k, g j k) / R j)
          + (∑' k, g j k * q j k) / R j - (∑' k, g j k * oc j k) / R j
          + (∑' y, D j y * (g j (y + 1) - g j (y - 1))) / R j := by
    filter_upwards [geo, gI] with j hj hg
    have S : ∀ F : ℤ → ℝ, Summable fun k => g j k * F k := fun F =>
      summable_fin (I j) fun k hk => by rw [hg k hk, zero_mul]
    have Sg : Summable (g j) := summable_fin (I j) hg
    have pointwise : ∀ k, g j k * lap (u j) k
        = g j k * ξ j k + p * g j k + g j k * q j k - g j k * oc j k
          + g j k * (D j (k - 1) - D j (k + 1)) := by
      intro k
      by_cases hk : g j k = 0
      · simp [hk]
      obtain ⟨h1, h2⟩ := hj k hk
      have bal := (hWB hO hB (w j) (ω j) (hfin j) k (by omega) (by omega)).2
      have data : ((((w j).data (ω j)).1 (pt k) : ℕ) : ℝ) = ξ j k + p + q j k := by
        have pinj : ∀ a b : ℤ, pt a = pt b ↔ a = b :=
          fun a b => ⟨fun h => congrFun h 0, fun h => by rw [h]⟩
        have hmem : pt k ∈ lineIcc (w j).qlo ((w j).qlo + (w j).qlen - 1)
            ↔ k ∈ Finset.Ico (w j).qlo ((w j).qlo + (w j).qlen) := by
          simp only [lineIcc, Finset.mem_image, pinj, exists_eq_right, Finset.mem_Icc,
            Finset.mem_Ico]
          omega
        simp only [Win.data, addTwo, hξdef, hqdef, pinj, hmem]
        rw [ite_eq_right (show k ≠ (w j).lo by omega), ite_eq_right (show k ≠ (w j).hi by omega)]
        push_cast
        ring
      have e : lap (u j) k = ξ j k + p + q j k - oc j k + (D j (k - 1) - D j (k + 1)) := by
        rw [← data]
        exact bal
      rw [e]
      ring
    have s1 := S (ξ j)
    have s2 := Sg.mul_left (p : ℝ)
    have s3 := S (q j)
    have s4 := S (oc j)
    have s5 := S (fun k => D j (k - 1) - D j (k + 1))
    have total : ∑' k, lap (g j) k * u j k
        = (∑' k, g j k * ξ j k) + p * (∑' k, g j k) + (∑' k, g j k * q j k)
          - (∑' k, g j k * oc j k) + ∑' y, D j y * (g j (y + 1) - g j (y - 1)) := by
      rw [← tsum_mul_lap (I j) hg, tsum_congr pointwise,
        (((s1.add s2).add s3).sub s4).tsum_add s5, ((s1.add s2).add s3).tsum_sub s4,
        (s1.add s2).tsum_add s3, s1.tsum_add s2, tsum_mul_left, tsum_mul_div (I j) hg]
    rw [total]
    ring
  -- the left side
  set F : ℝ → ℝ := fun x => -(1 / 2) * (l.U x * deriv (deriv f) x) with hFdef
  have L1 : Tendsto (fun j => (∑' k, lap (g j) k * u j k) / R j) atTop (𝓝 (∫ x, F x)) :=
    lap_limit A M hA f hf hfc hsuppA κ hκ hκf B2 hB20 l.U hl.cont hl.bounds R hR1 hR
      (fun j k => (w j).odo (ω j) k) (fun κ' h1 η h2 => hl.unif κ' h1 η h2) lapI lapb lapf
  -- the Poisson term
  have L2 : Tendsto (fun j => (∑' k, g j k * ξ j k) / R j) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hden : (0 : ℝ) < 3 * A * (B2 + 1) := by
      have : (0 : ℝ) < B2 + 1 := by linarith
      positivity
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hε hden)
    filter_upwards [geoI, gI, lapI, lapb, hφ.eventually (hpot n)] with j hj hg hI hb hp
    have hr0 : (0 : ℝ) < R j := by exact_mod_cast hR1 j
    set e0 : ℝ := 1 / ((n : ℝ) + 1) with he0
    have he00 : 0 < e0 := by positivity
    set V : ℤ → ℝ := fun x => ∑ z ∈ I j, greenI (-((A : ℤ) * R j)) ((A : ℤ) * R j) x z * ξ j z
      with hVdef
    have hV : ∀ x, |V x| ≤ e0 * (R j : ℝ) ^ 2 := fun x => hp x
    have e : ∑' k, g j k * ξ j k = ∑ k ∈ I j, lap (g j) k * V k := by
      have h1 : ∑' k, g j k * ξ j k = ∑' k, g j k * lap V k := by
        refine tsum_congr fun k => ?_
        by_cases hk : g j k = 0
        · simp [hk]
        have := hj k hk
        have hkI : k ∈ Finset.Icc (-((A : ℤ) * R j)) ((A : ℤ) * R j) :=
          Finset.mem_Icc.2 (by omega)
        rw [hVdef]
        simp only [hIdef]
        rw [lap_potential hkI]
      rw [h1, tsum_mul_lap (I j) hg]
      exact tsum_eq_sum fun k hk => by rw [hI k hk, zero_mul]
    have term : ∀ k ∈ I j, |lap (g j) k * V k| ≤ (B2 + 1) * e0 := by
      intro k _
      have h1 : lap (g j) k * V k = ((R j : ℝ) ^ 2 * lap (g j) k) * (V k / (R j : ℝ) ^ 2) := by
        field_simp
      rw [h1, abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < (R j : ℝ) ^ 2 by positivity)]
      exact mul_le_mul (hb k) ((div_le_iff₀ (by positivity)).2 (hV k)) (by positivity)
        (by linarith)
    rw [Real.dist_eq, sub_zero, e, abs_div, abs_of_pos hr0, div_lt_iff₀ hr0]
    refine (sumI j _ _ (mul_nonneg (by linarith) he00.le) term).trans_lt ?_
    have h2 : e0 * (3 * A * (B2 + 1)) < ε := (lt_div_iff₀ hden).1 hn
    calc 3 * (A : ℝ) * R j * ((B2 + 1) * e0) = e0 * (3 * A * (B2 + 1)) * R j := by ring
      _ < ε * R j := mul_lt_mul_of_pos_right h2 hr0
  -- the three remaining densities
  have L3 : Tendsto (fun j => (p : ℝ) * ((∑' k, g j k) / R j)) atTop (𝓝 (p * ∫ x, f x)) :=
    (riemann f hfcont hfc R hR1 hR).const_mul _
  have L4 : Tendsto (fun j => (∑' k, g j k * q j k) / R j) atTop
      (𝓝 (∫ x, qstar l.qa l.qb x * f x)) := by
    refine (hl.q_lim f hfcont hfc).congr fun j => ?_
    change (∑ k ∈ Finset.Ico (w j).qlo ((w j).qlo + (w j).qlen), 2 * g j k) / (R j : ℝ) = _
    congr 1
    rw [tsum_eq_sum (s := Finset.Ico (w j).qlo ((w j).qlo + (w j).qlen))
      (fun k hk => by simp only [hqdef, ite_eq_right hk, mul_zero])]
    exact Finset.sum_congr rfl fun k hk => by simp only [hqdef, ite_eq_left hk, mul_comm]
  have L5 : Tendsto (fun j => (∑' k, g j k * oc j k) / R j) atTop
      (𝓝 (∫ x in Set.Ioo l.a l.b, l.h x * f x)) := by
    refine (hl.occ_lim f hfcont hfc).congr' ?_
    filter_upwards [geo] with j hj
    change (∑ k ∈ Finset.Icc (w j).lo (w j).hi, oc j k * g j k) / (R j : ℝ) = _
    congr 1
    rw [tsum_eq_sum (s := Finset.Icc (w j).lo (w j).hi) (fun k hk => by
      have : g j k = 0 := by
        by_contra h
        have := hj k h
        exact hk (Finset.mem_Icc.2 (by omega))
      rw [this, zero_mul])]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  -- the direction errors
  have L6 : Tendsto (fun j => (∑' y, D j y * (g j (y + 1) - g j (y - 1))) / R j) atTop (𝓝 0) := by
    have main : Tendsto (fun j => (∑ y ∈ I j, D j y * (g j (y + 1) - g j (y - 1))) / R j)
        atTop (𝓝 0) :=
      dir_limit A M hA K K' Φ hΦ f hf hfc hsuppA κ hκ hκf B1 hB10 hB1 l.U hl.cont
        (fun x hx => (hl.bounds x hx).1) R hR1 hR ω (fun j k => (w j).odo (ω j) k) hodo
        (fun κ' h1 η h2 => hl.unif κ' h1 η h2) (hφ.eventually hsq)
        (fun i N c n hN => hφ.eventually (hweak i N c n hN))
        (fun N c n hN => hφ.eventually (hosc N c n hN))
    refine main.congr' ?_
    filter_upwards [geoI] with j hgI
    congr 1
    refine (tsum_eq_sum fun y hy => ?_).symm
    have z : ∀ i : ℤ, i = y + 1 ∨ i = y - 1 → g j i = 0 := by
      intro i hi
      by_contra hne
      have h1 := hgI i hne
      exact hy (Finset.mem_Icc.2 (by omega))
    rw [z (y + 1) (Or.inl rfl), z (y - 1) (Or.inr rfl), sub_self, mul_zero]
  -- the limit of the identity
  have rhs := (((L2.add L3).add L4).sub L5).add L6
  have lim := tendsto_nhds_unique (L1.congr' ident) rhs
  have eF : ∫ x, F x = -(1 / 2) * ∫ x, l.U x * deriv (deriv f) x := by
    simp only [hFdef]
    exact integral_const_mul _ _
  have eh : ∫ x in Set.Ioo l.a l.b, l.h x * f x = ∫ x, l.h x * f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hfs h), mul_zero]
  have hfi : Integrable f := hfcont.integrable_of_hasCompactSupport hfc
  have hqi : Integrable fun x => qstar l.qa l.qb x * f x :=
    hfi.bdd_mul (c := 2) (measurable_qstar _ _).aestronglyMeasurable
      (Eventually.of_forall fun x => by unfold qstar; split_ifs <;> simp)
  have hhi : Integrable fun x => l.h x * f x :=
    hfi.bdd_mul (c := 1) hl.meas.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hl.dens x).1]
      exact (hl.dens x).2)
  have eR : ∫ x, ((p : ℝ) + qstar l.qa l.qb x - l.h x) * f x
      = p * (∫ x, f x) + (∫ x, qstar l.qa l.qb x * f x) - ∫ x, l.h x * f x := by
    have i1 : Integrable fun x => (p : ℝ) * f x := hfi.const_mul _
    have i2 : Integrable fun x => (p : ℝ) * f x + qstar l.qa l.qb x * f x := i1.add hqi
    rw [← integral_const_mul, ← integral_add i1 hqi, ← integral_sub i2 hhi]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [← eF, lim, eh, eR]
  ring

end ArwPaired

