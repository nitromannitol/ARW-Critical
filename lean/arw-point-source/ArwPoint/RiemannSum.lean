/-
Riemann sums over the lattice `R⁻¹ ℤ^d` of a continuous function with compact support in an open
cube. The normalised sum is the integral of a step function, and dominated convergence applies.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology

namespace ArwPoint

theorem RiemannSum_holds : RiemannSum := by
  intro d A hA g hg hsupp hsub
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hg
  set fl : ℕ → E d → Site d := fun R x i => ⌊(R : ℝ) * x i⌋ with hfl
  set F : ℕ → E d → ℝ := fun R x =>
    if fl R x ∈ nbox (0 : Site d) ⌈A * R⌉₊ then g (scaled R (fl R x)) else 0 with hF
  have hcell : ∀ R : ℕ, 1 ≤ R → ∀ y : Site d,
      MeasurableSet {x : E d | fl R x = y} ∧
        volume.real {x : E d | fl R x = y} = ((R : ℝ) ^ d)⁻¹ := by
    intro R hR y
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    have hpre : (WithLp.toLp 2) ⁻¹' {x : E d | fl R x = y}
        = Set.univ.pi fun i => Set.Ico ((y i : ℝ) / R) (((y i : ℝ) + 1) / R) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
        Set.mem_Ico, hfl, funext_iff]
      refine forall_congr' fun i => ?_
      rw [Int.floor_eq_iff, div_le_iff₀ hR0, lt_div_iff₀ hR0, mul_comm (z i)]
    have hmeas : MeasurableSet {x : E d | fl R x = y} := by
      have : {x : E d | fl R x = y} = ⋂ i, (fun x : E d => ⌊(R : ℝ) * x i⌋) ⁻¹' {y i} := by
        ext x
        simp [hfl, funext_iff]
      rw [this]
      refine MeasurableSet.iInter fun i => ?_
      exact (measurable_const.mul (PiLp.continuous_apply 2 _ i).measurable).floor
        (measurableSet_singleton _)
    refine ⟨hmeas, ?_⟩
    rw [measureReal_def, ← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      hmeas.nullMeasurableSet, hpre, Real.volume_pi_Ico_toReal]
    · rw [Finset.prod_congr rfl fun i _ => show ((y i : ℝ) + 1) / R - (y i : ℝ) / R = (R : ℝ)⁻¹ by
        field_simp
        ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    · exact fun i => div_le_div_of_nonneg_right (by linarith) hR0.le
  have hsum : ∀ R : ℕ, F R = fun x => ∑ y ∈ nbox (0 : Site d) ⌈A * R⌉₊,
      {x : E d | fl R x = y}.indicator (fun _ => g (scaled R y)) x := by
    intro R
    funext x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_ite_eq, hF]
  have hint : ∀ R : ℕ, 1 ≤ R → Integrable (F R) ∧
      ∫ x, F R x = (∑ y ∈ nbox (0 : Site d) ⌈A * R⌉₊, g (scaled R y)) / (R : ℝ) ^ d := by
    intro R hR
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    have hi : ∀ y : Site d, Integrable
        ({x : E d | fl R x = y}.indicator fun _ => g (scaled R y)) := by
      intro y
      refine (integrable_indicator_iff (hcell R hR y).1).2 (integrableOn_const fun htop => ?_)
      have h := (hcell R hR y).2
      rw [measureReal_def, htop, ENNReal.toReal_top] at h
      exact (inv_pos.2 (pow_pos hR0 d)).ne h
    rw [hsum]
    refine ⟨integrable_finsetSum _ fun y _ => hi y, ?_⟩
    rw [integral_finsetSum _ fun y _ => hi y, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_indicator_const _ (hcell R hR y).1, (hcell R hR y).2, smul_eq_mul,
      div_eq_inv_mul]
  have hlim : ∀ x : E d, Tendsto (fun R : ℕ => scaled R (fl R x)) atTop (𝓝 x) := by
    intro x
    have h1 : Tendsto (fun R : ℕ => fun i => (fl R x i : ℝ) / R) atTop (𝓝 x.ofLp) := by
      refine tendsto_pi_nhds.2 fun i => ?_
      have hlow : Tendsto (fun R : ℕ => x i - 1 / (R : ℝ)) atTop (𝓝 (x i)) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with R hR
        have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
        have h := Int.sub_one_lt_floor ((R : ℝ) * x i)
        rw [le_div_iff₀ hR0, sub_mul, one_div_mul_cancel hR0.ne', mul_comm]
        exact h.le
      · filter_upwards [eventually_ge_atTop 1] with R hR
        have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
        rw [div_le_iff₀ hR0, mul_comm (x i)]
        exact Int.floor_le _
    have h2 := ((PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).tendsto x.ofLp).comp h1
    rwa [WithLp.toLp_ofLp] at h2
  set K : Set (E d) := (WithLp.toLp 2) '' Set.univ.pi fun _ : Fin d => Set.Icc (-(A + 1)) (A + 1)
    with hK
  have hKc : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  have hbound : Integrable (K.indicator fun _ => C) :=
    (integrable_indicator_iff hKc.measurableSet).2 (integrableOn_const hKc.measure_lt_top.ne)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hconv : Tendsto (fun R => ∫ x, F R x) atTop (𝓝 (∫ x, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => C) ?_ ?_
      hbound (Eventually.of_forall fun x => ?_)
    · filter_upwards [eventually_ge_atTop 1] with R hR
      exact (hint R hR).1.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with R hR
      refine Eventually.of_forall fun x => ?_
      have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
      by_cases h0 : F R x = 0
      · rw [h0, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hC0) _
      have hg0 : g (scaled R (fl R x)) ≠ 0 := by
        intro h
        exact h0 (by simp [hF, h])
      have hxK : x ∈ K := by
        refine ⟨x.ofLp, fun i _ => ?_, WithLp.toLp_ofLp _ _⟩
        have h1 : |(fl R x i : ℝ) / R| < A := hsub (subset_tsupport g hg0) i
        have h2 := abs_lt.1 h1
        rw [lt_div_iff₀ hR0, div_lt_iff₀ hR0] at h2
        have h3 := Int.floor_le ((R : ℝ) * x i)
        have h4 := Int.lt_floor_add_one ((R : ℝ) * x i)
        have h5 : (1 : ℝ) ≤ R := by exact_mod_cast hR
        constructor <;> nlinarith [h2.1, h2.2]
      rw [Set.indicator_of_mem hxK]
      simp only [hF]
      split_ifs
      · exact hC _
      · simpa using hC0
    · by_cases hx : x ∈ openCube d A
      · refine Tendsto.congr (fun R => ?_) ((hg.tendsto x).comp (hlim x))
        have hmem : fl R x ∈ nbox (0 : Site d) ⌈A * R⌉₊ := by
          simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_sub,
            zero_add]
          intro i
          have h := abs_lt.1 (hx i)
          have hceil : A * R ≤ (⌈A * R⌉₊ : ℝ) := Nat.le_ceil _
          have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
          constructor
          · refine Int.le_floor.2 ?_
            push_cast
            nlinarith [h.1]
          · refine Int.floor_le_iff.2 ?_
            push_cast
            nlinarith [h.2]
        simp only [hF, ite_eq_left hmem, Function.comp]
      · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)
        rw [hgx]
        refine squeeze_zero_norm (fun R => ?_)
          (by simpa [hgx] using ((hg.tendsto x).comp (hlim x)).norm)
        simp only [hF]
        split_ifs
        · exact le_rfl
        · simp
  refine hconv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  exact (hint R hR).2

end ArwPoint
