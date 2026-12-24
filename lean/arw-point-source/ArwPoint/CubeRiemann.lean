/-
Sums over the lattice points of growing cubes: they tend to the integral over the limit box.
-/
import ArwPoint.CubeRamps

open MeasureTheory Filter ArwDensity ArwMonotonicity
open scoped Topology

namespace ArwPoint

open CubeRamp

theorem CubeRiemann_holds : CubeRiemann := by
  classical
  intro hRS d A hA S R lo hi hR hF g hg hgc hsupp
  have hsum : ∀ f : E d → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ openCube d A →
      Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * R k⌉₊, f (scaled (R k) y)) / (R k : ℝ) ^ d)
        atTop (𝓝 (∫ x, f x)) :=
    fun f h1 h2 h3 => (hRS d A hA f h1 h2 h3).comp hR
  rcases hF with ⟨huniv, hlo, hhi⟩ | ⟨z, n, hcube, hface⟩
  · have hB : limitBox lo hi = Set.univ := by
      ext x
      simp [limitBox, hlo, hhi]
    rw [hB, Set.indicator_univ]
    refine (hsum g hg hgc hsupp).congr fun k => ?_
    refine congrArg (· / (R k : ℝ) ^ d) (Finset.sum_congr rfl fun y _ => ?_)
    have : y ∈ S k := by
      have h : (S k : Set (Site d)) = Set.univ := huniv k
      rw [← Finset.mem_coe, h]
      trivial
    rw [ite_eq_left this]
  set B : ℝ := A + 1 with hBdef
  have hB : 0 ≤ B := by linarith
  set a : Fin d → ℝ := fun i => clamp B (lo i) with ha
  set b : Fin d → ℝ := fun i => clamp B (hi i) with hb
  set α : ℕ → Fin d → ℝ := fun k i => max (min ((z k i : ℝ) / R k) B) (-B) with hα
  set β : ℕ → Fin d → ℝ := fun k i => max (min (((z k i : ℝ) + n k) / R k) B) (-B) with hβ
  have hαa : ∀ i, Tendsto (fun k => α k i) atTop (𝓝 (a i)) := fun i =>
    tendsto_clamp (hface i).1
  have hβb : ∀ i, Tendsto (fun k => β k i) atTop (𝓝 (b i)) := fun i =>
    tendsto_clamp (hface i).2
  have hcubeA : ∀ x : E d, g x ≠ 0 → ∀ i, |x i| < B := by
    intro x hx i
    have : |x i| < A := hsupp (subset_tsupport g hx) i
    linarith
  -- the three integrals
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  set δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hδ
  have hδ0 : ∀ j, 0 < δ j := fun j => by positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdiv : ∀ c : ℝ, 0 < c → Tendsto (fun j => c / δ j) atTop atTop := by
    intro c hc
    have e : (fun j => c / δ j) = fun j : ℕ => c * ((j : ℝ) + 1) := by
      funext j
      rw [hδ]
      field_simp
    rw [e]
    exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hI : Tendsto (fun j => ∫ x, inside a b (δ j) x * g x) atTop
      (𝓝 (∫ x, (limitBox lo hi).indicator g x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |g x|)
      (fun j => ((continuous_inside a b _).mul hg).aestronglyMeasurable) hgi.abs
      (fun j => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (inside_mem _ _ _ _).1, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (inside_mem _ _ _ _).2
    · by_cases hx : g x = 0
      · have e : (limitBox lo hi).indicator g x = 0 := by
          rw [Set.indicator_apply_eq_zero]
          exact fun _ => hx
        simp [hx, e]
      have hbox : x ∈ limitBox lo hi ↔ ∀ i, 0 < depth (a i) (b i) (x i) := by
        refine forall_congr' fun i => ?_
        rw [depth, lt_min_iff, sub_pos, sub_pos, (lt_clamp_iff (hcubeA x hx i) (lo i)).1,
          (lt_clamp_iff (hcubeA x hx i) (hi i)).2]
      by_cases hin : x ∈ limitBox lo hi
      · rw [Set.indicator_of_mem hin]
        refine tendsto_const_nhds.congr' ?_
        have : ∀ᶠ j in atTop, ∀ i, 1 ≤ depth (a i) (b i) (x i) / δ j :=
          eventually_all.mpr fun i => (hdiv _ (hbox.mp hin i)).eventually_ge_atTop 1
        filter_upwards [this] with j hj
        rw [inside, Finset.prod_eq_one fun i _ => ramp_of_one_le (hj i), one_mul]
      · rw [Set.indicator_of_notMem hin]
        rw [hbox] at hin
        push Not at hin
        obtain ⟨i, hi'⟩ := hin
        refine tendsto_const_nhds.congr fun j => ?_
        rw [inside, Finset.prod_eq_zero (Finset.mem_univ i)
          (ramp_of_nonpos (div_nonpos_of_nonpos_of_nonneg hi' (hδ0 j).le)), zero_mul]
  have hJ : Tendsto (fun j => ∫ x, near a b (δ j) x * |g x|) atTop (𝓝 0) := by
    have hface0 : ∀ᵐ x : E d, ∀ i, depth (a i) (b i) (x i) ≠ 0 := by
      refine eventually_all.mpr fun i => ?_
      have hne : ∀ c : ℝ, ∀ᵐ x : E d, x i ≠ c := by
        intro c
        have h1 : ∀ᵐ y : Fin d → ℝ, y i ≠ c := by
          rw [volume_pi]
          exact Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) i c
        exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae h1
      filter_upwards [hne (a i), hne (b i)] with x h1 h2
      intro h
      rcases min_choice (x i - a i) (b i - x i) with h' | h' <;> rw [depth, h'] at h
      · exact h1 (by linarith)
      · exact h2 (by linarith)
    have h0 : (0 : ℝ) = ∫ _ : E d, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => d * |g x|)
      (fun j => ((continuous_near a b _).mul hg.abs).aestronglyMeasurable) (hgi.abs.const_mul _)
      (fun j => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (near_mem _ _ _ _).1, Real.norm_eq_abs, abs_abs]
      exact mul_le_mul_of_nonneg_right (near_mem _ _ _ _).2 (abs_nonneg _)
    · filter_upwards [hface0] with x hx
      refine tendsto_const_nhds.congr' ?_
      have : ∀ᶠ j in atTop, ∀ i, 2 ≤ |depth (a i) (b i) (x i)| / δ j :=
        eventually_all.mpr fun i => (hdiv _ (abs_pos.mpr (hx i))).eventually_ge_atTop 2
      filter_upwards [this] with j hj
      rw [near, Finset.sum_eq_zero fun i _ => ramp_of_nonpos (by linarith [hj i]), zero_mul]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := (Metric.tendsto_atTop.mp hI) (ε / 4) (by positivity)
  have h2 := (Metric.tendsto_atTop.mp hJ) (ε / 4) (by positivity)
  obtain ⟨j1, h1⟩ := h1
  obtain ⟨j2, h2⟩ := h2
  set j := max j1 j2 with hj
  have h1' := h1 j (le_max_left _ _)
  have h2' := h2 j (le_max_right _ _)
  rw [Real.dist_eq] at h1' h2'
  rw [sub_zero] at h2'
  have hsub : ∀ f : E d → ℝ, tsupport (fun x => f x * g x) ⊆ openCube d A := fun f =>
    (closure_mono (Function.support_mul_subset_right f g)).trans hsupp
  have hsub' : ∀ f : E d → ℝ, tsupport (fun x => f x * |g x|) ⊆ openCube d A := by
    intro f
    refine (closure_mono fun x hx => ?_).trans hsupp
    exact abs_ne_zero.mp (right_ne_zero_of_mul hx)
  have hgabs : HasCompactSupport fun x => |g x| := hgc.comp_left abs_zero
  have hv := hsum (fun x => inside a b (δ j) x * g x) ((continuous_inside a b _).mul hg)
    hgc.mul_left (hsub _)
  have hw := hsum (fun x => near a b (δ j) x * |g x|) ((continuous_near a b _).mul hg.abs)
    hgabs.mul_left (hsub' _)
  have h3 := (Metric.tendsto_atTop.mp hv) (ε / 4) (by positivity)
  have h4 := (Metric.tendsto_atTop.mp hw) (ε / 4) (by positivity)
  have h5 : ∀ᶠ k in atTop, (∀ i, |α k i - a i| < δ j / 2) ∧ (∀ i, |β k i - b i| < δ j / 2) ∧
      (0 : ℝ) < R k := by
    have hhalf : 0 < δ j / 2 := half_pos (hδ0 j)
    refine (eventually_all.mpr fun i => ?_).and ((eventually_all.mpr fun i => ?_).and ?_)
    · exact (Metric.tendsto_nhds.mp (hαa i)) _ hhalf
    · exact (Metric.tendsto_nhds.mp (hβb i)) _ hhalf
    · filter_upwards [hR.eventually_ge_atTop 1] with k hk
      exact_mod_cast hk
  obtain ⟨k3, h3⟩ := h3
  obtain ⟨k4, h4⟩ := h4
  obtain ⟨k5, h5⟩ := eventually_atTop.mp h5
  refine ⟨max k3 (max k4 k5), fun k hk => ?_⟩
  have h3' := h3 k (le_trans (le_max_left _ _) hk)
  have h4' := h4 k (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hk)
  obtain ⟨hα', hβ', hRk⟩ := h5 k (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hk)
  rw [Real.dist_eq] at h3' h4' ⊢
  set u := (∑ y ∈ nbox (0 : Site d) ⌈A * R k⌉₊,
    if y ∈ S k then g (scaled (R k) y) else 0) / (R k : ℝ) ^ d with hu
  set v := (∑ y ∈ nbox (0 : Site d) ⌈A * R k⌉₊,
    inside a b (δ j) (scaled (R k) y) * g (scaled (R k) y)) / (R k : ℝ) ^ d with hv'
  set w := (∑ y ∈ nbox (0 : Site d) ⌈A * R k⌉₊,
    near a b (δ j) (scaled (R k) y) * |g (scaled (R k) y)|) / (R k : ℝ) ^ d with hw'
  have huv : |u - v| ≤ w := by
    have hpow : (0 : ℝ) < (R k : ℝ) ^ d := pow_pos hRk d
    rw [hu, hv', hw', ← sub_div, abs_div, abs_of_pos hpow, ← Finset.sum_sub_distrib]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun y _ => ?_)) hpow.le
    set x := scaled (R k) y with hx
    by_cases hgx : g x = 0
    · simp [hgx]
    have hy : ∀ i, |(y i : ℝ) / R k| < B := fun i => hcubeA x hgx i
    have hmem : y ∈ S k ↔ ∀ i, α k i ≤ x i ∧ x i < β k i := by
      have h := (hcube k).2
      rw [Finset.coe_inj] at h
      rw [h]
      exact mem_shift_iff hRk (z k) y hy
    have e : (if y ∈ S k then g x else 0)
        = (if ∀ i, α k i ≤ x i ∧ x i < β k i then (1 : ℝ) else 0) * g x := by
      rw [ite_mul, one_mul, zero_mul]
      exact ite_cond_congr (propext hmem)
    rw [e, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (error_le (hδ0 j) hα' hβ' x) (abs_nonneg _)
  have t1 := abs_sub_le u v (∫ x, (limitBox lo hi).indicator g x)
  have t2 := abs_sub_le v (∫ x, inside a b (δ j) x * g x) (∫ x, (limitBox lo hi).indicator g x)
  have t3 := (abs_lt.mp h4').2
  have t4 := (abs_lt.mp h2').2
  linarith

end ArwPoint
