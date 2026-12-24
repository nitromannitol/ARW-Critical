/-
The balance of particles, tested against a smooth function and rescaled: the limit odometer solves
the equation with the limit density on the right, inside the limit box.
-/
import ArwPoint.CutIdentity
import ArwPoint.SmallSum

open MeasureTheory Filter ArwDensity ArwMonotonicity ArwStacks
open scoped Topology ContDiff

namespace ArwPoint

theorem DistPde_holds : DistPde := by
  classical
  intro hI hL hP hRS hT hSI hCR d _ hd m A M p hA hM hp s hb h3 U hU hUc lo hi hF qs hqs ηb hηm hη01
    hocc φ hφ hφc hsupp
  obtain ⟨hR, hR1, hst, -, hT2⟩ := hb
  have hsuppA : tsupport φ ⊆ openCube d A := hsupp.trans Set.inter_subset_left
  have hopen : IsOpen (openCube d A) := by
    have : openCube d A = ⋂ i, {x : E d | |x i| < A} := by
      ext x
      simp [openCube]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const
  have hd0 : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  obtain ⟨⟨hΔs, hΔc⟩, hΔsub⟩ := Moll.test_laplacian (ψ := φ) ⟨hφ, hφc⟩
  set Δ : E d → ℝ := Laplacian.laplacian φ with hΔ
  obtain ⟨B, hB⟩ := hΔc.exists_bound_of_continuous hΔs.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨C, hC⟩ := hT d (by omega) φ hφ hφc
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hC 1 le_rfl 0)
    simpa using h
  set g : ℕ → Site d → ℝ := fun k y => φ (scaled (s.R k) y) with hg
  have hRpos : ∀ k, (0 : ℝ) < s.R k := fun k => by exact_mod_cast hR1 k
  have hRreal : Tendsto (fun k => (s.R k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hR
  -- far enough along, the test function lives deep inside the domains
  have hin : ∀ᶠ k in atTop, 2 ≤ ⌈A * s.R k⌉₊ ∧ ∀ y, g k y ≠ 0 →
      y ∈ nbox (0 : Site d) (⌈A * s.R k⌉₊ - 2) ∧ y ∈ (s.t k).V := by
    have h2 := hSI d A hA (fun k => (s.t k).V) s.R lo hi hR hF (tsupport φ) hφc hsupp
    filter_upwards [h2, hRreal.eventually_ge_atTop (2 / A)] with k hk hk2
    refine ⟨?_, fun y hy => ?_⟩
    · have h4 : (2 : ℝ) ≤ A * s.R k := by
        rw [div_le_iff₀ hA] at hk2
        linarith
      exact_mod_cast h4.trans (Nat.le_ceil _)
    · have := hk y (subset_tsupport φ hy)
      exact ⟨this.1, this.2.1⟩
  have hmono : ∀ N M' : ℕ, N ≤ M' → nbox (0 : Site d) N ⊆ nbox (0 : Site d) M' := by
    intro N M' h y hy
    rw [nbox, Fintype.mem_piFinset] at hy ⊢
    intro i
    have h1 := Finset.mem_Icc.mp (hy i)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  -- the lattice Laplacian of the test function
  have hlapg : ∀ k y, |lapR (g k) y + Δ (scaled (s.R k) y) / (2 * d * (s.R k : ℝ) ^ 2)|
      ≤ C / (s.R k : ℝ) ^ 3 := fun k y => hC (s.R k) (hR1 k) y
  have hCR3 : ∀ ε : ℝ, 0 < ε → ∀ K : ℝ, ∀ᶠ k in atTop, K / (s.R k : ℝ) < ε := fun ε hε K =>
    (hRreal.const_div_atTop K).eventually_lt_const hε
  -- the left side
  have hlhs : Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
      ((s.t k).u y : ℝ) * lapR (g k) y) / (s.R k : ℝ) ^ d) atTop
      (𝓝 (-(1 / (2 * d)) * ∫ x, U x * Δ x)) := by
    have hu0 : ∀ k y, ((s.t k).u y : ℝ) / (s.R k : ℝ) ^ 2 = s.U k (scaled (s.R k) y) := by
      intro k y
      unfold Seq.U
      rw [(hI d _ (s.R k) (hR1 k)).2.1]
    have h1 : Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
        (((s.t k).u y : ℝ) * lapR (g k) y
          + ((s.t k).u y : ℝ) / (s.R k : ℝ) ^ 2 * Δ (scaled (s.R k) y) / (2 * d)))
          / (s.R k : ℝ) ^ d) atTop (𝓝 0) := by
      refine small_sum d hA hR1 _ fun ε hε => ?_
      filter_upwards [hCR3 ε hε (M * C)] with k hk y hy
      have hR0 := (hRpos k).ne'
      have hcap := (hst k).cap y (hmono _ _ (Nat.le_succ _) hy)
      have e : ((s.t k).u y : ℝ) * lapR (g k) y
          + ((s.t k).u y : ℝ) / (s.R k : ℝ) ^ 2 * Δ (scaled (s.R k) y) / (2 * d)
          = ((s.t k).u y : ℝ)
            * (lapR (g k) y + Δ (scaled (s.R k) y) / (2 * d * (s.R k : ℝ) ^ 2)) := by
        field_simp
      rw [e, abs_mul, Nat.abs_cast]
      refine (mul_le_mul hcap (hlapg k y) (abs_nonneg _)
        (mul_nonneg (by linarith) (sq_nonneg _))).trans ?_
      have e2 : M * (s.R k : ℝ) ^ 2 * (C / (s.R k : ℝ) ^ 3) = M * C / s.R k := by
        field_simp
      rw [e2]
      exact hk.le
    have h2 : Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
        (s.U k (scaled (s.R k) y) - U (scaled (s.R k) y)) * Δ (scaled (s.R k) y))
          / (s.R k : ℝ) ^ d) atTop (𝓝 0) := by
      refine small_sum d hA hR1 _ fun ε hε => ?_
      have hun := (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mp hU (tsupport φ)
        hsuppA hφc
      have hB1 : 0 < B + 1 := by linarith
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hun (ε / (B + 1)) (div_pos hε hB1)]
        with k hk y _
      by_cases hy : scaled (s.R k) y ∈ tsupport φ
      · have h4 := (hk _ hy).le
        rw [dist_comm, Real.dist_eq] at h4
        rw [abs_mul]
        refine (mul_le_mul h4 (le_trans (hB _) (le_add_of_nonneg_right zero_le_one))
          (abs_nonneg _) (div_pos hε hB1).le).trans_eq ?_
        field_simp
      · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hΔsub h), mul_zero, abs_zero]
        exact hε.le
    have h3' : Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
        U (scaled (s.R k) y) * Δ (scaled (s.R k) y)) / (s.R k : ℝ) ^ d) atTop
        (𝓝 (∫ x, U x * Δ x)) := by
      have hsub : tsupport (fun x => U x * Δ x) ⊆ openCube d A :=
        (closure_mono (Function.support_mul_subset_right U Δ)).trans (hΔsub.trans hsuppA)
      have hcont : Continuous fun x => U x * Δ x :=
        (hUc.mul hΔs.continuous.continuousOn).continuous_of_tsupport_subset hopen hsub
      exact (hRS d A hA _ hcont hΔc.mul_left hsub).comp hR
    have h5 := h1.sub ((h2.add h3').const_mul (1 / (2 * d) : ℝ))
    rw [zero_add, zero_sub, ← neg_mul] at h5
    refine h5.congr fun k => ?_
    rw [← add_div, ← Finset.sum_add_distrib, ← mul_div_assoc, ← sub_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine congrArg (· / (s.R k : ℝ) ^ d) (Finset.sum_congr rfl fun y _ => ?_)
    rw [← hu0 k y]
    ring
  -- the noise of the input
  have hnoise : Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
      ((s.ν0 k y : ℝ) - p) * g k y) / (s.R k : ℝ) ^ d) atTop (𝓝 0) := by
    set W : ℕ → Site d → ℝ := fun k y =>
      ext0 (nbox (0 : Site d) ⌈A * s.R k⌉₊)
        (pot d (nbox (0 : Site d) ⌈A * s.R k⌉₊) fun z => (s.ν0 k z : ℝ) - p) y with hW
    have h1 : Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
        W k y * lapR (g k) y) / (s.R k : ℝ) ^ d) atTop (𝓝 0) := by
      refine small_sum d hA hR1 _ fun ε hε => ?_
      have hCB : 0 < C + B + 1 := by linarith
      filter_upwards [hT2 (ε / (C + B + 1)) (div_pos hε hCB)] with k hk y hy
      have hR0 := hRpos k
      have hR1' : (1 : ℝ) ≤ s.R k := by exact_mod_cast hR1 k
      have hWy : |W k y| ≤ ε / (C + B + 1) * (s.R k : ℝ) ^ 2 := by
        simp only [hW, ext0, dite_eq_left hy]
        exact hk _
      have hl : |lapR (g k) y| ≤ (C + B) / (s.R k : ℝ) ^ 2 := by
        have h4 : |Δ (scaled (s.R k) y) / (2 * d * (s.R k : ℝ) ^ 2)| ≤ B / (s.R k : ℝ) ^ 2 := by
          rw [abs_div, abs_of_pos (mul_pos hd0 (pow_pos hR0 2))]
          refine div_le_div₀ hB0 (hB _) (pow_pos hR0 2) (le_mul_of_one_le_left (sq_nonneg _) ?_)
          have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
          linarith
        have h5 : C / (s.R k : ℝ) ^ 3 ≤ C / (s.R k : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left hC0 (pow_pos hR0 2) (pow_le_pow_right₀ hR1' (by norm_num))
        have h6 := abs_sub_le (lapR (g k) y)
          (-(Δ (scaled (s.R k) y) / (2 * d * (s.R k : ℝ) ^ 2))) 0
        rw [sub_zero, sub_zero, sub_neg_eq_add, abs_neg] at h6
        rw [add_div]
        exact h6.trans (add_le_add ((hlapg k y).trans h5) h4)
      rw [abs_mul]
      refine (mul_le_mul hWy hl (abs_nonneg _)
        (mul_nonneg (div_pos hε hCB).le (sq_nonneg _))).trans ?_
      have e : ε / (C + B + 1) * (s.R k : ℝ) ^ 2 * ((C + B) / (s.R k : ℝ) ^ 2)
          = ε * ((C + B) / (C + B + 1)) := by
        have := hR0.ne'
        field_simp
      rw [e]
      exact mul_le_of_le_one_right hε.le ((div_le_one hCB).mpr (by linarith))
    refine h1.congr' ?_
    filter_upwards [hin] with k hk
    refine congrArg (· / (s.R k : ℝ) ^ d) ?_
    have h := hP d (nbox (0 : Site d) ⌈A * s.R k⌉₊) (fun z => (s.ν0 k z : ℝ) - p) (g k) (by
      intro y hy
      by_contra h
      exact hy (hmono _ _ (Nat.sub_le _ _) (hk.2 y h).1))
    rw [← Finset.sum_coe_sort (nbox (0 : Site d) ⌈A * s.R k⌉₊)
      (fun y => ((s.ν0 k y : ℝ) - p) * g k y), h,
      ← Finset.sum_coe_sort (nbox (0 : Site d) ⌈A * s.R k⌉₊) (fun y => W k y * lapR (g k) y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hW, ext0, dite_eq_left x.2, Subtype.coe_eta]
  -- the constant part of the input, the seed and the occupation
  have hconst := ((hRS d A hA φ hφ.continuous hφc hsuppA).comp hR).const_mul p
  have hseed : Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
      if y ∈ (s.t k).S then g k y else 0) / (s.R k : ℝ) ^ d) atTop
      (𝓝 ((∫ x, qs x * φ x) / 2)) := by
    rcases hqs with ⟨h0, hq⟩ | ⟨lo', hi', hF', hq⟩
    · have : (∫ x, qs x * φ x) / 2 = 0 := by simp [hq]
      rw [this]
      refine tendsto_const_nhds.congr fun k => ?_
      have h : (s.t k).S = ∅ := h0 k
      simp [h]
    · have : (∫ x, qs x * φ x) / 2 = ∫ x, (limitBox lo' hi').indicator φ x := by
        have e : (fun x => qs x * φ x) = fun x => 2 * (limitBox lo' hi').indicator φ x := by
          funext x
          by_cases hx : x ∈ limitBox lo' hi' <;> simp [hq, hx]
        rw [e, integral_const_mul]
        ring
      rw [this]
      exact hCR hRS d A hA (fun k => (s.t k).S) s.R lo' hi' hR hF' φ hφ.continuous hφc hsuppA
  have hocc' := hocc φ hφ.continuous hφc hsuppA
  have hrhs := (((hnoise.add hconst).add (hseed.const_mul 2)).sub hocc').add (h3 φ ⟨hφ, hφc, hsuppA⟩)
  have heq : -(1 / (2 * d)) * ∫ x, U x * Δ x
      = 0 + p * (∫ x, φ x) + 2 * ((∫ x, qs x * φ x) / 2) - (∫ x, ηb x * φ x) + 0 := by
    refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
    filter_upwards [hin] with k hk
    have hg0 : ∀ y ∉ nbox (0 : Site d) (⌈A * s.R k⌉₊ - 2), g k y = 0 := by
      intro y hy
      by_contra h
      exact hy (hk.2 y h).1
    have hbp := hL d (by omega) (m.arrow (s.ω k)) (s.t k).u _ hk.1 (g k) hg0
    have hbal : ∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊, lap (s.t k).u y * g k y
        = ∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
          (((s.ν0 k y : ℝ) - p) * g k y + p * g k y
            + 2 * (if y ∈ (s.t k).S then g k y else 0)
            - (if (s.t k).η y then (1 : ℝ) else 0) * g k y
            + divE (m.arrow (s.ω k)) (s.t k).u y * g k y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : g k y = 0
      · simp [hy]
      have h := hk.2 y hy
      rw [(hst k).balance y (hmono _ _ (by omega) h.1) h.2, input]
      push_cast
      split_ifs <;> ring
    have hstep : ∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
        divE (m.arrow (s.ω k)) (s.t k).u y * g k y
        = stepSum (m.arrow (s.ω k)) ⌈A * s.R k⌉₊ (s.R k) (s.t k).u φ * (s.R k : ℝ) ^ d := by
      rw [hbp.2, stepSum, div_mul_cancel₀ _ (pow_pos (hRpos k) d).ne']
    have hR0 : (s.R k : ℝ) ^ d ≠ 0 := (pow_pos (hRpos k) d).ne'
    rw [← hbp.1, hbal]
    simp only [Function.comp_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hstep]
    simp only [hg]
    field_simp
  -- collect the integrals
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hηi : Integrable fun x => ηb x * φ x :=
    hφi.bdd_mul (c := 1) hηm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hη01 x).1]
      exact (hη01 x).2)
  have hqi : Integrable fun x => qs x * φ x := by
    rcases hqs with ⟨-, hq⟩ | ⟨lo', hi', -, hq⟩
    · simp [hq]
    · have hopen' : IsOpen (limitBox lo' hi') := by
        have : limitBox lo' hi' = ⋂ i, {x : E d | lo' i < ((x i : ℝ) : EReal)}
            ∩ {x : E d | ((x i : ℝ) : EReal) < hi' i} := by
          ext x
          simp [limitBox]
        rw [this]
        refine isOpen_iInter_of_finite fun i => ?_
        have hc : Continuous fun x : E d => ((x i : ℝ) : EReal) :=
          continuous_coe_real_ereal.comp (PiLp.continuous_apply 2 _ i)
        exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
      refine hφi.bdd_mul (c := 2) ?_ (Eventually.of_forall fun x => ?_)
      · rw [hq]
        exact (measurable_const.indicator hopen'.measurableSet).aestronglyMeasurable
      · by_cases hx : x ∈ limitBox lo' hi' <;> simp [hq, hx]
  have hsplit : ∫ x, (p + qs x - ηb x) * φ x
      = p * (∫ x, φ x) + (∫ x, qs x * φ x) - ∫ x, ηb x * φ x := by
    have e : (fun x => (p + qs x - ηb x) * φ x)
        = fun x => p * φ x + qs x * φ x - ηb x * φ x := by
      funext x
      ring
    rw [e, integral_sub ((hφi.const_mul p).fun_add hqi) hηi, integral_add (hφi.const_mul p) hqi,
      integral_const_mul]
  rw [heq, hsplit]
  ring

end ArwPoint
