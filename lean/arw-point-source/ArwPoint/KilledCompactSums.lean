/-
Occupation sums of test functions: the convergence away from the origin, glued from single boxes by a
partition of unity, implies the convergence for every test function.
-/
import ArwPoint.PiecesB

open Filter MeasureTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology

namespace ArwPoint

variable {d : ℕ}

/-- The occupation sums of a test function which vanishes near the origin. -/
lemma tendsto_off_zero (B : ℕ → Set (E d)) (hB : ∀ j, IsOpen (B j))
    (hcov : ∀ x : E d, x ≠ 0 → ∃ j, x ∈ B j) (s : ℕ → Finset (Site d)) (c : ℕ → Site d → ℝ)
    (p : ℕ → Site d → E d) (N : ℕ → ℝ) (ηb : E d → ℝ) (ηj : ℕ → E d → ℝ)
    (hηm : Measurable ηb) (hη : ∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1)
    (hae : ∀ j, ∀ᵐ x : E d, x ∈ B j → ηj j x = ηb x)
    (hlim : ∀ j (φ : E d → ℝ), Continuous φ → HasCompactSupport φ → tsupport φ ⊆ B j →
      Tendsto (fun k => (∑ y ∈ s k, c k y * φ (p k y)) / N k) atTop (𝓝 (∫ x, ηj j x * φ x)))
    (ψ : E d → ℝ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (h0 : (0 : E d) ∉ tsupport ψ) :
    Tendsto (fun k => (∑ y ∈ s k, c k y * ψ (p k y)) / N k) atTop (𝓝 (∫ x, ηb x * ψ x)) := by
  have hcover : tsupport ψ ⊆ ⋃ j, B j := fun x hx =>
    Set.mem_iUnion.2 (hcov x fun h => h0 (h ▸ hx))
  obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover hψc B hB hcover
  set n := t.sup id + 1 with hn
  have ht' : tsupport ψ ⊆ ⋃ i : Fin n, B i := by
    refine ht.trans (Set.iUnion₂_subset fun j hj => ?_)
    exact Set.subset_iUnion_of_subset ⟨j, Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩ subset_rfl
  obtain ⟨f, hfs, hf1, _, _⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun i : Fin n => B i) (fun i => hB i) hψc ht'
  set g : Fin n → E d → ℝ := fun i x => f i x * ψ x with hg
  have hgc : ∀ i, Continuous (g i) := fun i => (f i).continuous.mul hψ
  have hgs : ∀ i, HasCompactSupport (g i) := fun i => hψc.mul_left
  have hgB : ∀ i, tsupport (g i) ⊆ B i := fun i => (tsupport_mul_subset_left).trans (hfs i)
  have hsum : ∀ x, ψ x = ∑ i, g i x := by
    intro x
    simp only [hg, ← Finset.sum_mul]
    by_cases hx : x ∈ tsupport ψ
    · have h := hf1 hx
      rw [Finset.sum_apply, Pi.one_apply] at h
      rw [h, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hint : ∀ i, Integrable fun x => ηb x * g i x := fun i => by
    refine ((hgc i).integrable_of_hasCompactSupport (hgs i)).bdd_mul (c := 1)
      hηm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hη x).1]
    exact (hη x).2
  have h1 : (fun k => (∑ y ∈ s k, c k y * ψ (p k y)) / N k)
      = fun k => ∑ i, (∑ y ∈ s k, c k y * g i (p k y)) / N k := by
    funext k
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, ← hsum]
  have h2 : ∫ x, ηb x * ψ x = ∑ i : Fin n, ∫ x, ηj i x * g i x := by
    have h3 : ∀ x, ηb x * ψ x = ∑ i, ηb x * g i x := fun x => by rw [← Finset.mul_sum, ← hsum]
    simp only [h3]
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [hae i] with x hx
    by_cases h : x ∈ B i
    · rw [hx h]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => h (hgB i h'), mul_zero, mul_zero]
  rw [h1, h2]
  exact tendsto_finsetSum _ fun i _ => hlim i (g i) (hgc i) (hgs i) (hgB i)

/-- The part of an occupation sum near the origin is small. -/
private lemma sum_near_zero {b R M : ℝ} (hb : 0 < b) (hR : 0 < R) (hbR : 1 ≤ b * R) (hM : 0 ≤ M)
    (R' : ℕ) (hR' : (R' : ℝ) = R) (s : Finset (Site d)) (c : Site d → ℝ) (hc : ∀ y, |c y| ≤ 1)
    (g : E d → ℝ) (hg : ∀ x, |g x| ≤ M) (hg0 : ∀ x, 2 * b ≤ ‖x‖ → g x = 0) :
    |(∑ y ∈ s, c y * g (scaled R' y)) / R ^ d| ≤ M * (5 * b) ^ d := by
  set n := ⌊2 * b * R⌋₊ with hn
  have h1 : ∀ y ∈ s, |c y * g (scaled R' y)| ≤ if y ∈ box d n then M else 0 := by
    intro y _
    by_cases h : 2 * b ≤ ‖scaled R' y‖
    · rw [hg0 _ h, mul_zero, abs_zero]
      split_ifs <;> linarith
    have hy : y ∈ box d n := by
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
      have h2 := (PiLp.norm_apply_le (scaled R' y) i).trans_lt (not_le.1 h)
      have h3 : |(y i : ℝ)| / |(R : ℝ)| < 2 * b := by
        simpa [scaled, hR', Real.norm_eq_abs] using h2
      rw [abs_of_pos hR, div_lt_iff₀ hR] at h3
      have h4 : (y i).natAbs ≤ n := Nat.le_floor (by
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact h3.le)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h4
    rw [ite_eq_left hy, abs_mul]
    exact (mul_le_mul (hc y) (hg _) (abs_nonneg _) zero_le_one).trans (one_mul M).le
  have h2 : |∑ y ∈ s, c y * g (scaled R' y)| ≤ (box d n).card * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hM
  have h3 : ((box d n).card : ℝ) ≤ (5 * b * R) ^ d := by
    have hc : (box d n).card = (2 * n + 1) ^ d := by
      rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      congr 1
      omega
    rw [hc, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
    have h4 : (n : ℝ) ≤ 2 * b * R := Nat.floor_le (by positivity)
    push_cast
    linarith
  rw [abs_div, abs_of_pos (pow_pos hR d), div_le_iff₀ (pow_pos hR d), mul_assoc, ← mul_pow,
    mul_comm M]
  exact h2.trans (mul_le_mul_of_nonneg_right h3 hM)

/-- The occupation sums of every test function converge once they do off the origin. -/
lemma tendsto_all_of_tendsto_off_zero [NeZero d] (R : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (s : ℕ → Finset (Site d)) (c : ℕ → Site d → ℝ) (hc : ∀ k y, |c k y| ≤ 1) (ηb : E d → ℝ)
    (hηm : Measurable ηb) (hη : ∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1)
    (hoff : ∀ ψ : E d → ℝ, Continuous ψ → HasCompactSupport ψ → (0 : E d) ∉ tsupport ψ →
      Tendsto (fun k => (∑ y ∈ s k, c k y * ψ (scaled (R k) y)) / (R k : ℝ) ^ d) atTop
        (𝓝 (∫ x, ηb x * ψ x)))
    (φ : E d → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun k => (∑ y ∈ s k, c k y * φ (scaled (R k) y)) / (R k : ℝ) ^ d) atTop
      (𝓝 (∫ x, ηb x * φ x)) := by
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hφc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set V := volume.real (Metric.ball (0 : E d) 1) with hV
  refine Metric.tendsto_atTop.2 fun ε hε => eventually_atTop.1 ?_
  obtain ⟨b, hbε, hb⟩ : ∃ b : ℝ, M * (5 * b) ^ d + M * ((2 * b) ^ d * V) < ε / 2 ∧ 0 < b := by
    have h : ∀ᶠ b : ℝ in 𝓝 0, M * (5 * b) ^ d + M * ((2 * b) ^ d * V) < ε / 2 := by
      have hc : Continuous fun b : ℝ => M * (5 * b) ^ d + M * ((2 * b) ^ d * V) := by fun_prop
      refine hc.continuousAt.eventually_lt_const ?_
      simp [zero_pow (NeZero.ne d), half_pos hε]
    exact ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  set χ : E d → ℝ := fun x => max 0 (min 1 (‖x‖ / b - 1)) with hχ
  have hχc : Continuous χ := by
    rw [hχ]
    fun_prop
  have hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  set ψ : E d → ℝ := fun x => χ x * φ x with hψ
  have hψc : Continuous ψ := hχc.mul hφ
  have hψs : HasCompactSupport ψ := hφc.mul_left
  have hψ0 : (0 : E d) ∉ tsupport ψ := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [Metric.ball_mem_nhds (0 : E d) hb] with x hx
    have h1 : ‖x‖ / b - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hb]
      exact (mem_ball_zero_iff.1 hx).le
    simp only [hψ, hχ, max_eq_left ((min_le_right _ _).trans h1), zero_mul, Pi.zero_apply]
  have hd1 : ∀ x, |φ x - ψ x| ≤ M := fun x => by
    have h1 : φ x - ψ x = (1 - χ x) * φ x := by
      simp only [hψ]
      ring
    rw [h1, abs_mul, abs_of_nonneg (sub_nonneg.2 (hχ01 x).2)]
    exact (mul_le_mul (sub_le_self 1 (hχ01 x).1) (hM x) (abs_nonneg _) zero_le_one).trans
      (one_mul M).le
  have hd0 : ∀ x : E d, 2 * b ≤ ‖x‖ → φ x - ψ x = 0 := fun x hx => by
    have h1 : 1 ≤ ‖x‖ / b - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hb]
      linarith
    simp only [hψ, hχ, min_eq_left h1, max_eq_right zero_le_one, one_mul, sub_self]
  have hint : ∀ g : E d → ℝ, Continuous g → HasCompactSupport g →
      Integrable fun x => ηb x * g x := fun g hg hgs => by
    refine (hg.integrable_of_hasCompactSupport hgs).bdd_mul (c := 1) hηm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hη x).1]
    exact (hη x).2
  have hI : |(∫ x, ηb x * φ x) - ∫ x, ηb x * ψ x| ≤ M * ((2 * b) ^ d * V) := by
    rw [← integral_sub (hint φ hφ hφc) (hint ψ hψc hψs)]
    have h1 : ∀ x, ‖ηb x * φ x - ηb x * ψ x‖
        ≤ (Metric.ball (0 : E d) (2 * b)).indicator (fun _ => M) x := by
      intro x
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hη x).1, Real.norm_eq_abs]
      by_cases hx : x ∈ Metric.ball (0 : E d) (2 * b)
      · rw [Set.indicator_of_mem hx]
        exact (mul_le_mul (hη x).2 (hd1 x) (abs_nonneg _) zero_le_one).trans (one_mul M).le
      · rw [Set.indicator_of_notMem hx, hd0 x (by simpa using hx), abs_zero, mul_zero]
    have h2 : Integrable ((Metric.ball (0 : E d) (2 * b)).indicator fun _ => M) :=
      (integrable_indicator_iff measurableSet_ball).2
        (integrableOn_const measure_ball_lt_top.ne)
    refine (norm_integral_le_of_norm_le h2 (ae_of_all _ h1)).trans (le_of_eq ?_)
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_comm, hV, measureReal_def,
      measureReal_def, Measure.addHaar_ball volume (0 : E d) (by positivity : (0 : ℝ) ≤ 2 * b),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  have hlim := Metric.tendsto_nhds.1 (hoff ψ hψc hψs hψ0) (ε / 2) (half_pos hε)
  have hRr : Tendsto (fun k => (R k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  filter_upwards [hlim, hRr.eventually_ge_atTop (1 / b)] with k hk hRk
  rw [div_le_iff₀ hb] at hRk
  have hR0 : (0 : ℝ) < R k := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hb.le
    linarith
  have h1 := sum_near_zero (d := d) hb hR0 (by linarith) hM0 (R k) rfl (s k) (c k) (hc k)
    (fun x => φ x - ψ x) hd1 hd0
  have h2 : (∑ y ∈ s k, c k y * (φ (scaled (R k) y) - ψ (scaled (R k) y))) / (R k : ℝ) ^ d
      = (∑ y ∈ s k, c k y * φ (scaled (R k) y)) / (R k : ℝ) ^ d
        - (∑ y ∈ s k, c k y * ψ (scaled (R k) y)) / (R k : ℝ) ^ d := by
    simp only [mul_sub, Finset.sum_sub_distrib, sub_div]
  rw [h2] at h1
  rw [Real.dist_eq] at hk ⊢
  rw [abs_le] at h1 hI
  rw [abs_lt] at hk ⊢
  constructor <;> linarith [h1.1, h1.2, hI.1, hI.2, hk.1, hk.2]

end ArwPoint
