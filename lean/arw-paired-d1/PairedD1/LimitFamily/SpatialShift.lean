/-
Invariance of the limit under rational spatial translation.

The interval translated by `s` differs from the interval moved by the integer `⌊n s⌋` by `o(n)`
sites. Moving by an integer is a change of the phase, and the limit does not depend on the phases.
So the same discrete laws converge to both limits.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

private theorem shiftSpace_floor {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (a : ℝ) :
    Tendsto (fun j => (⌊t j * a⌋ : ℝ) / t j) atTop (𝓝 a) := by
  have h0 : Tendsto (fun j => a - (t j)⁻¹) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub ht.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [ht.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, inv_mul_cancel₀ hj.ne', mul_comm]
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [ht.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, mul_comm a]
    exact Int.floor_le _

/-- Variables that are close in probability have the same limits of bounded Lipschitz
functions. -/
private theorem shiftSpace_diff {K : ℕ} (μ : Measure LineEnv) [IsProbabilityMeasure μ]
    (A B : ℕ → LineEnv → Fin K → ℝ × ℝ) (hA : ∀ j, Measurable (A j))
    (hB : ∀ j, Measurable (B j))
    (h : ∀ η : ℝ, 0 < η → Tendsto (fun j => μ {ω | η < dist (A j ω) (B j ω)}) atTop (𝓝 0))
    (F : (Fin K → ℝ × ℝ) → ℝ) (C : ℝ) (hC : ∀ x y, dist (F x) (F y) ≤ C) (L : ℝ≥0)
    (hL : LipschitzWith L F) :
    Tendsto (fun j => ∫ ω, F (A j ω) ∂μ - ∫ ω, F (B j ω) ∂μ) atTop (𝓝 0) := by
  have hF : Measurable F := hL.continuous.measurable
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC 0 0)
  have hi : ∀ g : LineEnv → Fin K → ℝ × ℝ, Measurable g → Integrable (fun ω => F (g ω)) μ := by
    intro g hg
    refine Integrable.of_bound (hF.comp hg).aestronglyMeasurable (|F 0| + C)
      (ae_of_all _ fun ω => ?_)
    have h1 := hC (g ω) 0
    rw [Real.dist_eq] at h1
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (F (g ω)) (F 0)]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set η : ℝ := ε / (2 * (L + 1)) with hη
  set ε₂ : ℝ := ε / (2 * (C + 1)) with hε₂
  have hη0 : 0 < η := div_pos hε (by positivity)
  have hε₂0 : 0 < ε₂ := div_pos hε (by positivity)
  filter_upwards [(h η hη0).eventually_le_const (ENNReal.ofReal_pos.2 hε₂0)] with j hbad
  set Bd : Set LineEnv := {ω | η < dist (A j ω) (B j ω)} with hBd
  have hBm : MeasurableSet Bd := measurableSet_lt measurable_const ((hA j).dist (hB j))
  have hpt : ∀ ω, |F (A j ω) - F (B j ω)| ≤ L * η + Bd.indicator (fun _ => C) ω := by
    intro ω
    by_cases h : ω ∈ Bd
    · rw [Set.indicator_of_mem h]
      have h1 := hC (A j ω) (B j ω)
      rw [Real.dist_eq] at h1
      linarith [mul_nonneg L.coe_nonneg hη0.le]
    · rw [Set.indicator_of_notMem h, add_zero]
      have h1 := hL.dist_le_mul (A j ω) (B j ω)
      rw [Real.dist_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (not_lt.1 h) L.coe_nonneg)
  have h1 := hi (A j) (hA j)
  have h2 := hi (B j) (hB j)
  rw [dist_zero_right, Real.norm_eq_abs, ← integral_sub h1 h2]
  have h3 : μ.real Bd ≤ ε₂ := ENNReal.toReal_le_of_le_ofReal hε₂0.le hbad
  have h4 : (L : ℝ) * η < ε / 2 := by
    rw [hη, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h5 : ε₂ * C ≤ ε / 2 := by
    rw [hε₂, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  calc |∫ ω, (F (A j ω) - F (B j ω)) ∂μ|
      ≤ ∫ ω, |F (A j ω) - F (B j ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (L * η + Bd.indicator (fun _ => C) ω) ∂μ :=
      integral_mono (h1.sub h2).abs
        ((integrable_const _).add ((integrable_const C).indicator hBm)) hpt
    _ = L * η + μ.real Bd * C := by
      rw [integral_add (integrable_const _) ((integrable_const C).indicator hBm),
        integral_const, integral_indicator_const _ hBm]
      simp
    _ < ε := by
      have h6 := mul_le_mul_of_nonneg_right h3 hC0
      linarith

theorem ShiftSpaceStmt_holds (𝓜 : Set Model) (hshift : LineShiftStmt 𝓜) (_hpts : PointsStmt 𝓜) (hany : AnyPhaseStmt 𝓜)
    (hstr : StretchStmt 𝓜) : ShiftSpaceStmt 𝓜 := by
  intro lam b B κ q S hS φ hφ r s K e
  obtain ⟨hmeas, htr, hsh⟩ := hshift lam hS.lam_mem
  set ρ : ℝ := lam.rho with hρ
  set e' : Fin K → Eval := fun i => ⟨(e i).x + s, (e i).y + s,
    add_lt_add_left (e i).hxy s, (e i).a, (e i).c⟩ with he'
  change r.P.map (fun ω i => val (limF r) (limG r) (e' i) ω)
    = r.P.map (fun ω i => val (limF r) (limG r) (e i) ω)
  have hVm : ∀ d : Fin K → Eval, Measurable fun ω i => val (limF r) (limG r) (d i) ω := by
    intro d
    have hFm : ∀ (x y : ℚ) (a c : ℝ), Measurable fun ω => limF r x y a c ω :=
      fun x y a c => Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limF r x y z.1.1 z.1.2 z.2)
        (f := fun ω => ((a, c), ω)) (measurable_limF r x y) measurable_prodMk_left
    have hGm : ∀ (x y : ℚ) (a c : ℝ), Measurable fun ω => limG r x y a c ω :=
      fun x y a c => Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limG r x y z.1.1 z.1.2 z.2)
        (f := fun ω => ((a, c), ω)) (measurable_limG r x y) measurable_prodMk_left
    exact Measurable.of_eval fun i => Measurable.prodMk (hFm _ _ _ _) (hGm _ _ _ _)
  have hdm : ∀ (ϑ : ℝ) (j : ℕ) (d : Fin K → Eval),
      Measurable fun ω i => disc lam ϑ S j (d i) ω := by
    intro ϑ j d
    refine Measurable.of_eval fun i => ?_
    exact ((hmeas _ _ _ _ _).fst.div_const _).prodMk ((hmeas _ _ _ _ _).snd.div_const _)
  -- the integer part of the translation
  set t : ℕ → ℤ := fun j => ⌊(S.n j : ℚ) * s⌋ with ht
  set θ₂ : ℕ → ℝ := fun j => S.θ j + t j * ρ with hθ₂
  have hsame : ∀ (j : ℕ) (x : ℤ) (m : ℕ) (a c : ℤ) (ω : LineEnv),
      resp lam (S.θ j) ω (x + t j) m a c = resp lam (θ₂ j) (trans (t j) ω) x m a c := by
    intro j x m a c ω
    have htt : trans x (trans (t j) ω) = trans (x + t j) ω := by
      unfold ArwHyper.trans
      congr 1 <;> funext i k <;> dsimp only <;> ring_nf
    rw [hsh (S.θ j) ω (x + t j), hsh (θ₂ j) (trans (t j) ω) x, htt]
    congr 1
    simp only [hθ₂]
    push_cast
    ring
  set A : ℕ → LineEnv → Fin K → ℝ × ℝ := fun j ω i => disc lam (S.θ j) S j (e' i) ω with hA
  set B₀ : ℕ → LineEnv → Fin K → ℝ × ℝ := fun j ω i => disc lam (θ₂ j) S j (e i) ω with hB₀
  set Bt : ℕ → LineEnv → Fin K → ℝ × ℝ := fun j ω => B₀ j (trans (t j) ω) with hBt
  have hAm : ∀ j, Measurable (A j) := fun j => hdm _ j e'
  have hB₀m : ∀ j, Measurable (B₀ j) := fun j => hdm _ j e
  have hBm : ∀ j, Measurable (Bt j) := fun j => (hB₀m j).comp (htr _).measurable
  -- the two discrete intervals differ by `o(n)` sites
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.n_top
  have hU0 : ∀ᶠ j in atTop, 0 < S.unit j := by
    filter_upwards [hS.n_top.eventually_ge_atTop 1] with j hj
    exact hS.pos j _ hj
  have hfl : ∀ x : ℚ, Tendsto (fun j => (⌊(S.n j : ℚ) * x⌋ : ℝ) / S.n j) atTop (𝓝 (x : ℝ)) := by
    intro x
    refine (shiftSpace_floor hn (x : ℝ)).congr fun j => ?_
    rw [← Rat.floor_cast (α := ℝ)]
    push_cast
    rfl
  set len : ℚ → ℚ → ℕ → ℕ := fun x y j =>
    (⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋).toNat with hlendef
  have hlen : ∀ x y : ℚ, x < y →
      Tendsto (fun j => (len x y j : ℝ) / S.n j) atTop (𝓝 ((y : ℝ) - x)) := by
    intro x y hxy
    refine ((hfl y).sub (hfl x)).congr fun j => ?_
    have h : ⌊(S.n j : ℚ) * x⌋ ≤ ⌊(S.n j : ℚ) * y⌋ :=
      Int.floor_le_floor (mul_le_mul_of_nonneg_left hxy.le (Nat.cast_nonneg _))
    have h1 : (len x y j : ℤ) = ⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋ := by
      simp only [hlendef]
      omega
    have h2 : (len x y j : ℝ)
        = (⌊(S.n j : ℚ) * y⌋ : ℝ) - (⌊(S.n j : ℚ) * x⌋ : ℝ) := by exact_mod_cast h1
    rw [h2, sub_div]
  have hclose : ∀ η : ℝ, 0 < η →
      Tendsto (fun j => lawLeft lam {ω | η < dist (A j ω) (Bt j ω)}) atTop (𝓝 0) := by
    intro η hη
    have hone : ∀ i : Fin K, Tendsto (fun j => lawLeft lam {ω | η / 2 < bigger
        (resp lam (S.θ j) ω ⌊(S.n j : ℚ) * ((e i).x + s)⌋ (len ((e i).x + s) ((e i).y + s) j)
            ⌊S.inUnit j * (e i).a⌋ ⌊S.inUnit j * (e i).c⌋
          - resp lam (S.θ j) ω (⌊(S.n j : ℚ) * (e i).x⌋ + t j) (len (e i).x (e i).y j)
            ⌊S.inUnit j * (e i).a⌋ ⌊S.inUnit j * (e i).c⌋) / S.unit j}) atTop (𝓝 0) := by
      intro i
      have hl0 : (0 : ℝ) < ((e i).y : ℝ) - (e i).x := sub_pos.2 (by exact_mod_cast (e i).hxy)
      refine hstr lam b B κ q S hS (e i).a (e i).c
        (fun j => ⌊(S.n j : ℚ) * (e i).x⌋ + t j)
        (fun j => ⌊(S.n j : ℚ) * ((e i).x + s)⌋)
        (len (e i).x (e i).y) (len ((e i).x + s) ((e i).y + s)) _ hl0
        (hlen _ _ (e i).hxy) ?_ ?_ S.θ (η / 2) (half_pos hη)
      · have h := (hfl ((e i).x + s)).sub ((hfl (e i).x).add (hfl s))
        rw [Rat.cast_add, sub_self] at h
        refine h.congr fun j => ?_
        simp only [ht]
        push_cast
        ring
      · have h := (hlen _ _ (add_lt_add_left (e i).hxy s)).sub (hlen _ _ (e i).hxy)
        have h0 : ((((e i).y + s : ℚ) : ℝ) - (((e i).x + s : ℚ) : ℝ))
            - (((e i).y : ℝ) - (e i).x) = 0 := by
          push_cast
          ring
        rw [h0] at h
        exact h.congr fun j => (sub_div _ _ _).symm
    have hsum := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => hone i
    rw [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hU0] with j hj
    refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
    intro ω hω
    by_contra h'
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_lt] at h' hω
    refine not_le.2 hω ((dist_pi_le_iff hη.le).2 fun i => ?_)
    have h := h' i
    rw [hsame, div_le_iff₀ hj] at h
    have h1 := (le_max_left _ _).trans h
    have h2 := (le_max_right _ _).trans h
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
    have hhalf : η / 2 * S.unit j ≤ η * S.unit j :=
      mul_le_mul_of_nonneg_right (by linarith) hj.le
    simp only [hA, hBt, hB₀, he', disc, discAt, Prod.dist_eq, Real.dist_eq, div_sub_div_same,
      abs_div, abs_of_pos hj]
    exact max_le ((div_le_iff₀ hj).2 (h1.trans hhalf)) ((div_le_iff₀ hj).2 (h2.trans hhalf))
  -- one sequence of laws, two limits
  have h1 : Tendsto (β := ProbabilityMeasure (Fin K → ℝ × ℝ))
      (fun j => ⟨(lawLeft lam).map (A (φ j)),
        inferInstance⟩) atTop
      (𝓝 ⟨r.P.map fun ω i => val (limF r) (limG r) (e' i) ω,
        inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    simp only [ProbabilityMeasure.coe_mk]
    rw [integral_map (hVm e').aemeasurable f.continuous.aestronglyMeasurable]
    refine (hany lam b B κ q S hS φ hφ r S.θ K e' f).congr fun j => ?_
    exact (integral_map (hAm (φ j)).aemeasurable f.continuous.aestronglyMeasurable).symm
  have h2 : Tendsto (β := ProbabilityMeasure (Fin K → ℝ × ℝ))
      (fun j => ⟨(lawLeft lam).map (A (φ j)),
        inferInstance⟩) atTop
      (𝓝 ⟨r.P.map fun ω i => val (limF r) (limG r) (e i) ω,
        inferInstance⟩) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_
    rintro F ⟨C, hC⟩ ⟨L, hL⟩
    have hF : Measurable F := hL.continuous.measurable
    simp only [ProbabilityMeasure.coe_mk]
    rw [integral_map (hVm e).aemeasurable hF.aestronglyMeasurable]
    have hB := hany lam b B κ q S hS φ hφ r θ₂ K e ⟨⟨F, hL.continuous⟩, ⟨C, hC⟩⟩
    have hd := (shiftSpace_diff (lawLeft lam) A Bt hAm hBm hclose F C hC L hL).comp
      hφ.tendsto_atTop
    have h := hd.add hB
    rw [zero_add] at h
    refine h.congr fun j => ?_
    have h3 : ∫ ω, F (Bt (φ j) ω) ∂lawLeft lam = ∫ ω, F (B₀ (φ j) ω) ∂lawLeft lam := by
      have h4 := integral_map (μ := lawLeft lam) (htr (t (φ j))).measurable.aemeasurable
        (f := fun ω => F (B₀ (φ j) ω)) (hF.comp (hB₀m _)).aestronglyMeasurable
      rw [(htr (t (φ j))).map_eq] at h4
      exact h4.symm
    simp only [Function.comp_apply]
    rw [integral_map (hAm (φ j)).aemeasurable hF.aestronglyMeasurable, h3]
    exact sub_add_cancel _ _
  exact congrArg (fun μ : ProbabilityMeasure (Fin K → ℝ × ℝ) => (μ : Measure (Fin K → ℝ × ℝ)))
    (tendsto_nhds_unique h1 h2)

end ArwHyper
