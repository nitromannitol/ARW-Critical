-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
E10: on a space where the lattice sources converge, the limit is the source of the
equation with the measure as source (l.1306-1316).
-/
import D4.Pieces.Evolution
import D4.Pieces.Heat
import D4.Proofs.Shared.EvolutionBasics
import D4.Proofs.Shared.LatticeLaw

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Countably many tests -/

/-- A continuous cut-off: `1` on the ball of radius `R`, `0` outside radius `R + 1`. -/
private noncomputable def E10_identify_bump (R : ℝ) (y : E4) : ℝ := max 0 (min 1 (R + 1 - ‖y‖))

private lemma E10_identify_bump_props (R : ℝ) :
    Continuous (E10_identify_bump R) ∧ HasCompactSupport (E10_identify_bump R) ∧
      (∀ y, 0 ≤ E10_identify_bump R y) ∧ (∀ y, E10_identify_bump R y ≤ 1) ∧
      (∀ y, ‖y‖ ≤ R → E10_identify_bump R y = 1) ∧
      Function.support (E10_identify_bump R) ⊆ Metric.closedBall 0 (R + 1) := by
  have hz : ∀ y : E4, y ∉ Metric.closedBall (0 : E4) (R + 1) → E10_identify_bump R y = 0 := by
    intro y hy
    have h1 : R + 1 < ‖y‖ := by simpa using hy
    exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
  refine ⟨by unfold E10_identify_bump; fun_prop,
    HasCompactSupport.intro (isCompact_closedBall _ _) hz, fun y => le_max_left _ _,
    fun y => max_le zero_le_one (min_le_left _ _), fun y hy => ?_, fun y hy => ?_⟩
  · have h1 : min 1 (R + 1 - ‖y‖) = 1 := min_eq_left (by linarith)
    simp [E10_identify_bump, h1]
  · by_contra h
    exact hy (hz y h)

/-- A dense sequence of continuous functions is uniformly close to any continuous function
on any compact set. -/
private lemma E10_identify_dense {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] (g : C(X, ℝ)) (K : Set X) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ∀ x ∈ K, |TopologicalSpace.denseSeq C(X, ℝ) n x - g x| ≤ ε := by
  have ho : IsOpen ((fun f : C(X, ℝ) => f - g) ⁻¹'
      {f : C(X, ℝ) | Set.MapsTo f K (Metric.ball 0 ε)}) :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hK Metric.isOpen_ball).preimage
      (continuous_id.sub continuous_const)
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq C(X, ℝ)).exists_mem_open ho
    ⟨g, fun x _ => by simpa using hε⟩
  refine ⟨n, fun x hx => ?_⟩
  have h := hn hx
  rw [mem_ball_zero_iff, ContinuousMap.sub_apply, Real.norm_eq_abs] at h
  exact h.le

/-- Countably many tests determine the measures carried by `(0, T) × ℝ⁴`. -/
private lemma E10_identify_tests (T : ℝ) (hT : 0 < T) :
    ∃ Φ : ℕ → ℝ × E4 → ℝ,
      (∀ i, Continuous (Φ i) ∧ ∃ η : ℝ, ∃ K : Set E4, 0 < η ∧ η < T ∧ IsCompact K ∧
        Function.support (Φ i) ⊆ Set.Icc η T ×ˢ K) ∧
      ∀ μ ν : Measure (ℝ × E4), IsLocallyFiniteMeasure μ → IsLocallyFiniteMeasure ν →
        μ (Set.Ioo 0 T ×ˢ Set.univ)ᶜ = 0 → ν (Set.Ioo 0 T ×ˢ Set.univ)ᶜ = 0 →
        (∀ i, ∫ q, Φ i q ∂μ = ∫ q, Φ i q ∂ν) → μ = ν := by
  set d := TopologicalSpace.denseSeq C(ℝ × E4, ℝ) with hd
  set w : ℕ → ℝ → ℝ := fun m t =>
    max 0 (min 1 (min ((m + 2) * t / T - 1) ((m + 2) * (T - t) / T - 1))) with hw
  set χ : ℕ → ℝ × E4 → ℝ := fun m q => w m q.1 * E10_identify_bump m q.2 with hχ
  have hwc : ∀ m, Continuous (w m) := fun m => by
    simp only [hw]; fun_prop
  have hχc : ∀ m, Continuous (χ m) := fun m =>
    ((hwc m).comp continuous_fst).mul
      ((E10_identify_bump_props m).1.comp continuous_snd)
  have hw01 : ∀ m t, 0 ≤ w m t ∧ w m t ≤ 1 := fun m t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ01 : ∀ m q, 0 ≤ χ m q ∧ χ m q ≤ 1 := fun m q => by
    have hb := E10_identify_bump_props m
    exact ⟨mul_nonneg (hw01 _ _).1 (hb.2.2.1 _),
      (mul_le_of_le_one_left (hb.2.2.1 _) (hw01 _ _).2).trans (hb.2.2.2.1 _)⟩
  have hsupp : ∀ m : ℕ, Function.support (χ m) ⊆
      Set.Icc (T / (m + 2)) T ×ˢ Metric.closedBall (0 : E4) (m + 1) := by
    intro m q hq
    have hm : (0 : ℝ) < m + 2 := by positivity
    have h1 : w m q.1 ≠ 0 := left_ne_zero_of_mul hq
    have h2 : E10_identify_bump m q.2 ≠ 0 := right_ne_zero_of_mul hq
    refine ⟨?_, (E10_identify_bump_props m).2.2.2.2.2 h2⟩
    have h3 : 0 < min ((m + 2) * q.1 / T - 1) ((m + 2) * (T - q.1) / T - 1) := by
      by_contra h
      exact h1 (max_eq_left (le_trans (min_le_right _ _) (not_lt.1 h)))
    obtain ⟨h4, h5⟩ := lt_min_iff.1 h3
    rw [sub_pos, one_lt_div hT] at h4 h5
    constructor
    · rw [div_le_iff₀ hm, mul_comm]; exact h4.le
    · by_contra h
      have : (m + 2 : ℝ) * (T - q.1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hm.le (by linarith [not_le.1 h])
      linarith
  have hχs : ∀ m, HasCompactSupport (χ m) := fun m =>
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod (isCompact_closedBall _ _)) (hsupp m)
  -- the countable family
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ)
  refine ⟨fun i q => d (e i).1 q * χ (e i).2 q, fun i => ?_, ?_⟩
  · set m := (e i).2 with hm
    refine ⟨(d (e i).1).continuous.mul (hχc m), T / (m + 2), Metric.closedBall (0 : E4) (m + 1),
      by positivity, ?_, isCompact_closedBall _ _, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    · exact (Function.support_mul_subset_right _ _).trans (hsupp m)
  intro μ ν hμ hν hμ0 hν0 h
  -- the tests with a cut-off
  have hcut : ∀ (g : C(ℝ × E4, ℝ)) (m : ℕ), ∫ q, g q * χ m q ∂μ = ∫ q, g q * χ m q ∂ν := by
    intro g m
    set Iμ := ∫ q, χ m q ∂μ with hIμ
    set Iν := ∫ q, χ m q ∂ν with hIν
    have hI0 : 0 ≤ Iμ + Iν :=
      add_nonneg (integral_nonneg fun q => (hχ01 m q).1) (integral_nonneg fun q => (hχ01 m q).1)
    refine eq_of_forall_dist_le fun ε hε => ?_
    set ε' := ε / (Iμ + Iν + 1) with hε'
    have hε'0 : 0 < ε' := div_pos hε (by linarith)
    obtain ⟨n, hn⟩ := E10_identify_dense g _ (hχs m) ε' hε'0
    obtain ⟨i, hi⟩ := he (n, m)
    have htest := h i
    simp only [hi] at htest
    have hclose : ∀ (ρ : Measure (ℝ × E4)) [IsLocallyFiniteMeasure ρ],
        |(∫ q, g q * χ m q ∂ρ) - ∫ q, d n q * χ m q ∂ρ| ≤ ε' * ∫ q, χ m q ∂ρ := by
      intro ρ _
      have h1 : Integrable (fun q => g q * χ m q) ρ :=
        (g.continuous.mul (hχc m)).integrable_of_hasCompactSupport (hχs m).mul_left
      have h2 : Integrable (fun q => d n q * χ m q) ρ :=
        ((d n).continuous.mul (hχc m)).integrable_of_hasCompactSupport (hχs m).mul_left
      have h3 : Integrable (χ m) ρ := (hχc m).integrable_of_hasCompactSupport (hχs m)
      rw [← integral_sub h1 h2, ← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (h3.const_mul _) (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hχ01 m q).1]
      by_cases hq : χ m q = 0
      · rw [hq, mul_zero, mul_zero]
      refine mul_le_mul_of_nonneg_right ?_ (hχ01 m q).1
      rw [abs_sub_comm]
      exact hn q (subset_tsupport _ hq)
    have h1 := hclose μ
    have h2 := hclose ν
    rw [← htest, abs_sub_comm] at h2
    have h3 := abs_sub_le (∫ q, g q * χ m q ∂μ) (∫ q, d n q * χ m q ∂μ)
      (∫ q, g q * χ m q ∂ν)
    have h4 : ε' * (Iμ + Iν) ≤ ε := by
      have e1 : ε' * (Iμ + Iν + 1) = ε := by
        rw [hε', div_mul_cancel₀]
        positivity
      nlinarith
    rw [Real.dist_eq]
    linarith
  -- removal of the cut-off
  have hχ1 : ∀ q : ℝ × E4, q ∈ Set.Ioo 0 T ×ˢ (Set.univ : Set E4) →
      ∀ᶠ m : ℕ in atTop, χ m q = 1 := by
    intro q hq
    have ha : 0 < q.1 := hq.1.1
    have hb : 0 < T - q.1 := by linarith [hq.1.2]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * T / q.1),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * T / (T - q.1)),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖q.2‖] with m h1 h2 h3
    have h4 : 2 ≤ (m + 2 : ℝ) * q.1 / T := by
      rw [le_div_iff₀ hT]
      rw [div_le_iff₀ ha] at h1
      nlinarith
    have h5 : 2 ≤ (m + 2 : ℝ) * (T - q.1) / T := by
      rw [le_div_iff₀ hT]
      rw [div_le_iff₀ hb] at h2
      nlinarith
    have h6 : w m q.1 = 1 := by
      have h7 : min 1 (min ((m + 2) * q.1 / T - 1) ((m + 2) * (T - q.1) / T - 1)) = 1 :=
        min_eq_left (le_min (by linarith) (by linarith))
      simp only [hw, h7]
      exact max_eq_right zero_le_one
    simp only [hχ, h6, one_mul]
    exact (E10_identify_bump_props m).2.2.2.2.1 _ h3
  have hlim : ∀ (ρ : Measure (ℝ × E4)) [IsLocallyFiniteMeasure ρ],
      ρ (Set.Ioo 0 T ×ˢ Set.univ)ᶜ = 0 → ∀ g : C(ℝ × E4, ℝ), HasCompactSupport g →
      Tendsto (fun m => ∫ q, g q * χ m q ∂ρ) atTop (𝓝 (∫ q, g q ∂ρ)) := by
    intro ρ _ hρ0 g hg
    refine tendsto_integral_of_dominated_convergence (fun q => |g q|)
      (fun m => (g.continuous.mul (hχc m)).aestronglyMeasurable)
      (g.continuous.integrable_of_hasCompactSupport hg).abs (fun m => ae_of_all _ fun q => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ01 m q).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hχ01 m q).2
    have hae : ∀ᵐ q ∂ρ, q ∈ Set.Ioo 0 T ×ˢ (Set.univ : Set E4) := ae_iff.2 hρ0
    filter_upwards [hae] with q hq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hχ1 q hq] with m hm
    rw [hm, mul_one]
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have h1 := hlim μ hμ0 f.toContinuousMap f.hasCompactSupport
  have h2 := hlim ν hν0 f.toContinuousMap f.hasCompactSupport
  simp only [hcut] at h1
  exact tendsto_nhds_unique h1 h2

/-- Only finitely many lattice points lie over a compact set. -/
private lemma E10_identify_finite (N : ℝ) (hN : 0 < N) (K : Set E4) (hK : IsCompact K) :
    {x : Z4 | N⁻¹ • toE x ∈ K}.Finite := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine (Set.Finite.pi fun _ : Fin 4 => Set.finite_Icc (-⌈N * R⌉) ⌈N * R⌉).subset
    fun x hx i _ => ?_
  have h1 : ‖N⁻¹ • toE x‖ ≤ R := by simpa using hR hx
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le, inv_mul_le_iff₀ hN] at h1
  have h2 : ‖(x i : ℝ)‖ ≤ ‖toE x‖ := by simpa [toE] using PiLp.norm_apply_le (toE x) i
  have h3 : |(x i : ℝ)| ≤ (⌈N * R⌉ : ℝ) := (h2.trans h1).trans (Int.le_ceil _)
  have h4 : |x i| ≤ ⌈N * R⌉ := by exact_mod_cast h3
  exact ⟨neg_le_of_abs_le h4, le_of_abs_le h4⟩

/-- Vague convergence of the lattice measures follows from convergence on countably
many tests. -/
private lemma E10_identify_vague :
    ∃ Φ : ℕ → E4 → ℝ, (∀ i, Continuous (Φ i) ∧ HasCompactSupport (Φ i)) ∧
      ∀ (N : ℕ → ℝ), (∀ k, 1 ≤ N k) → ∀ a : ℕ → Z4 → ℝ, (∀ k x, 0 ≤ a k x) →
      ∀ μ : Measure E4, IsLocallyFiniteMeasure μ →
        (∀ i, Tendsto (fun k => omegaPair (N k) (a k) (Φ i)) atTop (𝓝 (∫ x, Φ i x ∂μ))) →
        ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
          Tendsto (fun k => omegaPair (N k) (a k) φ) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  set d := TopologicalSpace.denseSeq C(E4, ℝ) with hd
  set Ψ : (ℕ × ℕ) ⊕ ℕ → E4 → ℝ := Sum.elim
    (fun p y => d p.1 y * E10_identify_bump p.2 y) (fun R => E10_identify_bump R) with hΨ
  have hΨ1 : ∀ s, Continuous (Ψ s) ∧ HasCompactSupport (Ψ s) := by
    rintro (⟨n, R⟩ | R)
    · have hb := E10_identify_bump_props R
      exact ⟨(d n).continuous.mul hb.1, hb.2.1.mul_left⟩
    · exact ⟨(E10_identify_bump_props R).1, (E10_identify_bump_props R).2.1⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ((ℕ × ℕ) ⊕ ℕ)
  refine ⟨fun i => Ψ (e i), fun i => hΨ1 _, fun N hN a ha μ hμ h φ hφ hφs => ?_⟩
  have hall : ∀ s, Tendsto (fun k => omegaPair (N k) (a k) (Ψ s)) atTop (𝓝 (∫ x, Ψ s x ∂μ)) := by
    intro s
    obtain ⟨i, hi⟩ := he s
    have := h i
    simpa only [hi] using this
  obtain ⟨R0, hR0⟩ := hφs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R, hR⟩ := exists_nat_ge R0
  have hb := E10_identify_bump_props (R : ℝ)
  set χ : E4 → ℝ := E10_identify_bump R with hχ
  set Iχ := ∫ x, χ x ∂μ with hIχ
  have hI0 : 0 ≤ Iχ := integral_nonneg hb.2.2.1
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set ε := δ / (4 * (Iχ + 1)) with hε
  have hε0 : 0 < ε := div_pos hδ (by linarith)
  have hεI : ε * (Iχ + 1) = δ / 4 := by
    have : Iχ + 1 ≠ 0 := by positivity
    rw [hε]
    field_simp
  obtain ⟨n, hn⟩ := E10_identify_dense ⟨φ, hφ⟩ _ (isCompact_closedBall (0 : E4) (R + 1)) ε hε0
  set Φ : E4 → ℝ := fun y => d n y * χ y with hΦ
  have hΦc : Continuous Φ := (d n).continuous.mul hb.1
  have hΦs : HasCompactSupport Φ := hb.2.1.mul_left
  have hclose : ∀ y, |φ y - Φ y| ≤ ε * χ y := by
    intro y
    have h1 : φ y = φ y * χ y := by
      by_cases hy : φ y = 0
      · rw [hy, zero_mul]
      have h2 : ‖y‖ ≤ R0 := by simpa using hR0 (subset_tsupport _ hy)
      rw [hb.2.2.2.2.1 y (h2.trans hR), mul_one]
    have h3 : |φ y - Φ y| = |φ y - d n y| * χ y := by
      conv_lhs => rw [h1]
      rw [hΦ]
      dsimp only
      rw [← sub_mul, abs_mul, abs_of_nonneg (hb.2.2.1 y)]
    rw [h3]
    by_cases hy : χ y = 0
    · rw [hy, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (hb.2.2.1 y)
    rw [abs_sub_comm]
    exact hn y (hb.2.2.2.2.2 hy)
  have hsum : ∀ k (g : E4 → ℝ), Continuous g → HasCompactSupport g →
      Summable fun x => a k x * g ((N k)⁻¹ • toE x) := by
    intro k g _ hg
    refine summable_of_hasFiniteSupport ?_
    refine (E10_identify_finite (N k) (lt_of_lt_of_le one_pos (hN k)) (tsupport g) hg).subset
      fun x hx => ?_
    exact subset_tsupport g (right_ne_zero_of_mul hx)
  have hdiff : ∀ k, |omegaPair (N k) (a k) φ - omegaPair (N k) (a k) Φ| ≤
      ε * omegaPair (N k) (a k) χ := by
    intro k
    have h1 := hsum k φ hφ hφs
    have h2 := hsum k Φ hΦc hΦs
    have hN2 : 0 ≤ (N k ^ 2)⁻¹ := by positivity
    have h4 : ‖∑' x, (a k x * φ ((N k)⁻¹ • toE x) - a k x * Φ ((N k)⁻¹ • toE x))‖ ≤
        ε * ∑' x, a k x * χ ((N k)⁻¹ • toE x) := by
      refine tsum_of_norm_bounded ((hsum k χ hb.1 hb.2.1).hasSum.mul_left ε) fun x => ?_
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha k x)]
      exact (mul_le_mul_of_nonneg_left (hclose _) (ha k x)).trans_eq (by ring)
    rw [h1.tsum_sub h2, Real.norm_eq_abs] at h4
    unfold omegaPair
    rw [← mul_sub, abs_mul, abs_of_nonneg hN2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h4 hN2
  have hint : |(∫ x, φ x ∂μ) - ∫ x, Φ x ∂μ| ≤ ε * Iχ := by
    have h1 : Integrable φ μ := hφ.integrable_of_hasCompactSupport hφs
    have h2 : Integrable Φ μ := hΦc.integrable_of_hasCompactSupport hΦs
    have h3 : Integrable χ μ := hb.1.integrable_of_hasCompactSupport hb.2.1
    rw [← integral_sub h1 h2, ← Real.norm_eq_abs, hIχ, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (h3.const_mul _) (ae_of_all _ fun y =>
      (Real.norm_eq_abs _).trans_le (hclose y))
  have h1 := (hall (Sum.inr R)).eventually (eventually_le_nhds (show Iχ < Iχ + 1 by linarith))
  have h2 := Metric.tendsto_nhds.1 (hall (Sum.inl (n, R))) (δ / 4) (by linarith)
  filter_upwards [h1, h2] with k hk1 hk2
  have hk1' : omegaPair (N k) (a k) χ ≤ Iχ + 1 := hk1
  have hk2' : |omegaPair (N k) (a k) Φ - ∫ x, Φ x ∂μ| < δ / 4 := hk2
  have h3 := (hdiff k).trans (mul_le_mul_of_nonneg_left hk1' hε0.le)
  rw [hεI] at h3
  have h4 : ε * Iχ ≤ δ / 4 := by nlinarith
  have h5 := abs_sub_le (omegaPair (N k) (a k) φ) (omegaPair (N k) (a k) Φ) (∫ x, φ x ∂μ)
  have h6 := abs_sub_le (omegaPair (N k) (a k) Φ) (∫ x, Φ x ∂μ) (∫ x, φ x ∂μ)
  rw [abs_sub_comm (∫ x, Φ x ∂μ)] at h6
  rw [Real.dist_eq]
  linarith

/-- One subsequence on which countably many convergences in `L¹` hold almost surely. -/
private lemma E10_identify_diagonal {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : Type*} [Countable ι] (f : ι → ℕ → Ω → ℝ) (g : ι → Ω → ℝ)
    (h : ∀ i, TendstoL1 P (f i) (g i)) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => f i (ρ n) ω) atTop (𝓝 (g i ω)) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  have hP : ∀ n, ∀ᶠ k in atTop, ∀ i ∈ e ⁻¹' Set.Iic n,
      eLpNorm (fun ω => f i k ω - g i ω) 1 P ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    intro n
    have hfin : (e ⁻¹' Set.Iic n).Finite := (Set.finite_Iic n).preimage he.injOn
    refine hfin.eventually_all.2 fun i _ => ?_
    exact (h i).2.2.eventually (eventually_le_nhds (ENNReal.pow_pos (by simp) n))
  obtain ⟨ρ, hρ, hρP⟩ := extraction_forall_of_eventually hP
  refine ⟨ρ, hρ, ae_all_iff.2 fun i => ?_⟩
  set u : ℕ → Ω → ℝ≥0∞ := fun n ω => ‖f i (ρ (n + e i)) ω - g i ω‖ₑ with hu
  have hum : ∀ n, AEMeasurable (u n) P := fun n =>
    (((h i).1 _).sub (h i).2.1).aestronglyMeasurable.enorm
  have hsum : ∑' n, ∫⁻ ω, u n ω ∂P ≠ ∞ := by
    have hgeo : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n ≠ ∞ := by
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    refine ne_top_of_le_ne_top hgeo (ENNReal.tsum_le_tsum fun n => ?_)
    have h1 := hρP (n + e i) i (by simp)
    have hm : AEStronglyMeasurable (fun ω => f i (ρ (n + e i)) ω - g i ω) P :=
      (((h i).1 _).sub (h i).2.1).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm hm] at h1
    exact h1.trans (pow_le_pow_of_le_one zero_le (by norm_num) (Nat.le_add_right _ _))
  have hae : ∀ᵐ ω ∂P, ∑' n, u n ω < ∞ := by
    refine ae_lt_top' (AEMeasurable.tsum hum) ?_
    rwa [lintegral_tsum hum]
  filter_upwards [hae] with ω hω
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h0' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  simp only [Function.comp_def, hu, toReal_enorm, ENNReal.toReal_zero] at h0'
  rw [← tendsto_add_atTop_iff_nat (e i), tendsto_iff_norm_sub_tendsto_zero]
  exact h0'

/-! ### The lattice quantities for one realisation -/

/-! ### The limit source -/

private lemma E10_identify_Bcont_nonneg (δ : ℝ) (hδ : 0 < δ) (γ : Measure (ℝ × E4)) (t : ℝ)
    (z : E4) : 0 ≤ Bcont δ γ t z := by
  have hm : MeasurableSet {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 ≤ t - δ} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  refine setIntegral_nonneg hm fun q hq => ?_
  have h1 : 0 < t - q.1 := by linarith [hq.2]
  simp only [heatKernelBM]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

/-- `B_δ ↑ heat γ` where the latter is finite. -/
private lemma E10_identify_Bcont_tendsto (γ : Measure (ℝ × E4)) (t : ℝ) (z : E4)
    (hfin : heatOf γ t z ≠ ∞) (δ : ℕ → ℝ) (hδ : ∀ i, 0 < δ i) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun i => Bcont (δ i) γ t z) atTop (𝓝 (heatOf γ t z).toReal) := by
  have hm : ∀ a : ℝ, MeasurableSet {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 ≤ a} := fun a =>
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  set A : Set (ℝ × E4) := {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 < t} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  set F : ℝ × E4 → ℝ≥0∞ := fun q => ENNReal.ofReal (heatKernelBM 4 (t - q.1) z q.2) with hFdef
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (EvolutionBasics_kernel t z)
  have hsub : ∀ i, {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 ≤ t - δ i} ⊆ A := fun i q hq =>
    ⟨hq.1, by linarith [hq.2, hδ i]⟩
  have hheat : heatOf γ t z = ∫⁻ q, A.indicator F q ∂γ := (lintegral_indicator hAm F).symm
  have hlim : Tendsto (fun i => ∫⁻ q, {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 ≤ t - δ i}.indicator F q ∂γ)
      atTop (𝓝 (heatOf γ t z)) := by
    rw [hheat]
    refine tendsto_lintegral_of_dominated_convergence (A.indicator F)
      (fun i => hF.indicator (hm _))
      (fun i => ae_of_all _ fun q =>
        Set.indicator_le_indicator_of_subset (hsub i) (fun _ => zero_le) q)
      (hheat ▸ hfin) (ae_of_all _ fun q => ?_)
    by_cases hq : q ∈ A
    · rw [Set.indicator_of_mem hq]
      refine tendsto_const_nhds.congr' ?_
      have hev : ∀ᶠ i in atTop, δ i < t - q.1 :=
        hδ0.eventually (gt_mem_nhds (by linarith [hq.2]))
      filter_upwards [hev] with i hi
      exact (Set.indicator_of_mem
        (show q ∈ {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 ≤ t - δ i} from ⟨hq.1, by linarith⟩) F).symm
    · rw [Set.indicator_of_notMem hq]
      refine tendsto_const_nhds.congr fun i => ?_
      exact (Set.indicator_of_notMem (fun h => hq (hsub i h)) F).symm
  have hB : ∀ i, Bcont (δ i) γ t z =
      (∫⁻ q, {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 ≤ t - δ i}.indicator F q ∂γ).toReal := by
    intro i
    rw [lintegral_indicator (hm _), Bcont]
    refine integral_eq_lintegral_of_nonneg_ae ?_
      (EvolutionBasics_kernel t z).aestronglyMeasurable
    refine (ae_restrict_mem (hm _)).mono fun q hq => ?_
    have h1 : 0 < t - q.1 := by linarith [hq.2, hδ i]
    simp only [Pi.zero_apply, heatKernelBM]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  simp only [hB]
  exact (ENNReal.tendsto_toReal hfin).comp hlim

/-! ### One realisation on which everything holds along the subsequence -/

/-- What is used of one realisation. -/
private structure E10_identify_Facts {Ω : Type} (χ : ℝ → ℝ) (N : ℕ → ℝ)
    (h : ℕ → ℝ → Z4 → Ω → ℝ) (ω : Ω) (b : ℕ) (A Cf T : ℝ) (fN : ℕ → Z4 → ℝ) (f : E4 → ℝ)
    (J : ℕ → ℝ → ℝ) (μ : Measure E4) (γ : Measure (ℝ × E4)) : Prop where
  tendsto : Tendsto N atTop atTop
  one_le : ∀ k, 1 ≤ N k
  good : GoodMeasure μ
  locfin : IsLocallyFiniteMeasure γ
  source : SourceTendsto N T
    (fun k => rho fun x => payoff (Vsc χ (N k)) b (A + fN k x) (h k) ω x) γ
  mass : MassBounds N fun k x =>
    ((b : ℝ) + (A + Cf + 2)) * payoff (Vsc χ (N k)) b (A + Cf + 2 + 1) (h k) ω x
  dom : ∃ c : ℝ≥0, γ.restrict (Set.Icc 0 T ×ˢ Set.univ) ≤
    c • (timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ)
  blocks : ∀ M : ℕ, 1 ≤ M → ∀ q : ℚ, ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun k => blockPairing (N k) M (payoff (Vsc χ (N k)) b q (h k) ω) φ) atTop
      (𝓝 (Real.exp (2 * (q : ℝ)) * J M (b + q) * ∫ x, φ x ∂μ))
  bounded : ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
    ∃ C, ∀ k, |omegaPair (N k) (payoff (Vsc χ (N k)) b (A + Cf + 2 + 1) (h k) ω) φ| ≤ C
  fN_bound : ∀ k x, |fN k x| ≤ Cf
  f_bound : ∀ y, |f y| ≤ Cf
  f_cont : Continuous f
  fN_lim : ∀ K : Set E4, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    ∀ x : Z4, (N k)⁻¹ • toE x ∈ K → |fN k x - f ((N k)⁻¹ • toE x)| ≤ ε

private lemma E10_identify_charge_nonneg (Q : Finset Z4) (H : Z4 → ℝ) (x : Z4) :
    0 ≤ charge Q H x := by
  unfold charge
  split_ifs with h
  · by_cases hx : x ∈ Q
    · exact (h.choose_spec.2 x hx).1
    · exact (h.choose_spec.1 x hx).ge
  · exact le_rfl

/-- The subsequence: limits of the blocks and of `ω_N`, the weights, the domination. -/
private lemma E10_identify_facts (h1 : E01_duhamel) (h2 : E02_oneSite) (h3 : E03_domination)
    (h13 : E13_massBounds) (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (J : ℕ → ℝ → ℝ) (Jlim : ℝ → ℝ)
    (hJ : IsCoeff χ J Jlim) (hC : ChargeLimit χ J)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (b : ℕ) (D : Ω → Measure E4) (Cf : ℝ)
    (fN : ℕ → Ω → Z4 → ℝ) (f : Ω → E4 → ℝ)
    (hE : EvData χ Nk P h Fl X F Xlim b D Cf fN f) (A T : ℝ) (hA : 0 ≤ A) (hT : 0 < T)
    (γ : Ω → Measure (ℝ × E4))
    (hγ : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (γ ω) ∧
      SourceTendsto Nk T (fun k => rho (evPay χ Nk h b A fN k ω)) (γ ω)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ᵐ ω ∂P,
      E10_identify_Facts χ (fun k => Nk (κ k)) (fun k => h (κ k)) ω b A Cf T
        (fun k => fN (κ k) ω) (f ω) J (D ω) (γ ω) := by
  set L : ℝ := A + Cf + 2 with hLdef
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hCf : 0 ≤ Cf := (abs_nonneg _).trans (hE.bound_f ω0 0)
  have hL0 : 0 ≤ L := by linarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  obtain ⟨Φ, hΦ, hvag⟩ := E10_identify_vague
  set F1 : (ℕ × ℚ × ℕ) ⊕ ℕ → ℕ → Ω → ℝ := Sum.elim
    (fun s k ω => blockPairing (Nk k) (s.1 + 1) (payoff (Vsc χ (Nk k)) b (s.2.1 : ℝ) (h k) ω)
      (Φ s.2.2))
    (fun i k ω => omegaPair (Nk k) (payoff (Vsc χ (Nk k)) b (L + 1) (h k) ω) (Φ i)) with hF1
  set G1 : (ℕ × ℚ × ℕ) ⊕ ℕ → Ω → ℝ := Sum.elim
    (fun s ω => Real.exp (2 * (s.2.1 : ℝ)) * J (s.1 + 1) (b + (s.2.1 : ℝ)) *
      ∫ x, Φ s.2.2 x ∂D ω)
    (fun i ω => greenM 0 0 * Real.exp (2 * (L + 1)) * J 1 (b + (L + 1)) * ∫ x, Φ i x ∂D ω)
    with hG1
  have hFG : ∀ s, TendstoL1 P (F1 s) (G1 s) := by
    rintro (⟨M, q, i⟩ | i)
    · exact hC Ω P Nk h Fl X F Xlim hE.coupling b hE.one_le_b D hE.barrier (M + 1)
        (Nat.le_add_left 1 M) (q : ℝ) (Φ i) (hΦ i).1 (hΦ i).2
    · exact h2 χ hχ J Jlim hJ hC Ω P Nk h Fl X F Xlim hE.coupling b hE.one_le_b D hE.barrier
        (L + 1) (Φ i) (hΦ i).1 (hΦ i).2
  obtain ⟨ρ, hρ, hdiag⟩ := E10_identify_diagonal P F1 G1 hFG
  obtain ⟨τ, hτ, hmass⟩ := h13 χ hχ J Jlim hJ hC Ω P Nk h Fl X F Xlim b D Cf fN f hE L hL0 ρ hρ
  have hκ : StrictMono fun k => ρ (τ k) := hρ.comp hτ
  refine ⟨fun k => ρ (τ k), hκ, ?_⟩
  filter_upwards [hdiag, hmass, hγ, hE.good, hE.tendsto_f] with ω hd hm hg hgood htf
  set N : ℕ → ℝ := fun k => Nk (ρ (τ k)) with hNdef
  have hN1 : ∀ k, 1 ≤ N k := fun k => hE.coupling.one_le _
  have hNt : Tendsto N atTop atTop := hE.coupling.large.comp hκ.tendsto_atTop
  have := hgood.1
  -- the limits of `ω_N`
  set w1 : ℕ → Z4 → ℝ := fun k => payoff (Vsc χ (N k)) b (L + 1) (h (ρ (τ k))) ω with hw1
  have hw10 : ∀ k x, 0 ≤ w1 k x := fun k x => by
    simp only [hw1, payoff]
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  set c1 : ℝ := greenM 0 0 * Real.exp (2 * (L + 1)) * J 1 (b + (L + 1)) with hc1
  have hc10 : 0 ≤ c1 := by
    have hg0 : 0 ≤ greenM 0 0 := tsum_nonneg fun k => Sandpile.heatKernel_nonneg k _ _
    exact mul_nonneg (mul_nonneg hg0 (Real.exp_pos _).le) (hJ.nonneg 1 le_rfl _)
  have hsm : ∀ (c : ℝ), 0 ≤ c → ∀ φ : E4 → ℝ,
      ∫ x, φ x ∂(c.toNNReal • D ω) = c * ∫ x, φ x ∂D ω := by
    intro c hc φ
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal c hc, smul_eq_mul]
  have hω : ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun k => omegaPair (N k) (w1 k) φ) atTop (𝓝 (c1 * ∫ x, φ x ∂D ω)) := by
    intro φ hφ hφs
    rw [← hsm c1 hc10 φ]
    refine hvag N hN1 w1 hw10 (c1.toNNReal • D ω) inferInstance (fun i => ?_) φ hφ hφs
    rw [hsm c1 hc10]
    exact (hd (Sum.inr i)).comp hτ.tendsto_atTop
  have hbounded : ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
      ∃ C, ∀ k, |omegaPair (N k) (w1 k) φ| ≤ C := by
    intro φ hφ hφs
    obtain ⟨C, hC'⟩ := (hω φ hφ hφs).abs.bddAbove_range
    exact ⟨C, fun k => hC' ⟨k, rfl⟩⟩
  -- the domination
  set c2 : ℝ := (b + L) * c1 with hc2
  have hc20 : 0 ≤ c2 := mul_nonneg (by linarith) hc10
  have hdom : (γ ω).restrict (Set.Icc 0 T ×ˢ Set.univ) ≤
      c2.toNNReal • (timeSpace (D ω)).restrict (Set.Icc 0 T ×ˢ Set.univ) := by
    set w : ℕ → Z4 → ℝ := fun k x => (b + L) * w1 k x with hw
    set r : ℕ → ℕ → Z4 → ℝ := fun k => rho (evPay χ Nk h b A fN (ρ (τ k)) ω) with hr
    have hw0 : ∀ k x, 0 ≤ w k x := fun k x => mul_nonneg (by linarith) (hw10 k x)
    have hwlim : ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun k => omegaPair (N k) (w k) φ) atTop
          (𝓝 (∫ x, φ x ∂(c2.toNNReal • D ω))) := by
      intro φ hφ hφs
      have e : ∀ k, omegaPair (N k) (w k) φ = (b + L) * omegaPair (N k) (w1 k) φ := by
        intro k
        simp only [omegaPair, hw, mul_assoc, tsum_mul_left]
        ring
      have e' : ∫ x, φ x ∂(c2.toNNReal • D ω) = (b + L) * (c1 * ∫ x, φ x ∂D ω) := by
        rw [hsm c2 hc20, hc2, mul_assoc]
      simp only [e, e']
      exact (hω φ hφ hφs).const_mul _
    have hr0 : ∀ k j x, 0 ≤ r k j x ∧ r k j x ≤ w k x := fun k j x =>
      (EvolutionBasics_pay h1 (Vsc χ (N k)) b A Cf L (LatticeLaw_Vsc_nonneg hχ _) hb0 hL0
        (by rw [hLdef]; linarith) (h (ρ (τ k))) ω (fN (ρ (τ k)) ω)
        (hE.bound_fN (ρ (τ k)) ω)).2.1 j x
    have hsrc : SourceTendsto (N ∘ id) T (r ∘ id) (γ ω) := fun ψ hψ hψs =>
      (hg.2 ψ hψ hψs).comp hκ.tendsto_atTop
    have h03 := (h3 N hNt hN1 (c2.toNNReal • D ω) inferInstance w hw0 hwlim r hr0 T hT).2 id
      strictMono_id (γ ω) hg.1 hsrc
    have e : timeSpace (c2.toNNReal • D ω) = c2.toNNReal • timeSpace (D ω) := by
      rw [timeSpace, timeSpace]
      exact Measure.prod_smul_right (c2.toNNReal : ℝ≥0∞)
    rwa [e, Measure.restrict_smul] at h03
  refine
    { tendsto := hNt
      one_le := hN1
      good := hgood
      locfin := hg.1
      source := fun ψ hψ hψs => (hg.2 ψ hψ hψs).comp hκ.tendsto_atTop
      mass := hm
      dom := ⟨c2.toNNReal, hdom⟩
      blocks := ?_
      bounded := hbounded
      fN_bound := fun k x => hE.bound_fN _ ω x
      f_bound := hE.bound_f ω
      f_cont := hE.continuous_f ω
      fN_lim := fun K hK ε hε => hκ.tendsto_atTop.eventually (htf K hK ε hε) }
  intro M hM q φ hφ hφs
  set a : ℕ → Z4 → ℝ := fun k x =>
    charge (cubeOf M x) (payoff (Vsc χ (N k)) b (q : ℝ) (h (ρ (τ k))) ω) x with ha
  set c3 : ℝ := Real.exp (2 * (q : ℝ)) * J M (b + (q : ℝ)) with hc3
  have hc30 : 0 ≤ c3 := mul_nonneg (Real.exp_pos _).le (hJ.nonneg M hM _)
  change Tendsto (fun k => omegaPair (N k) (a k) φ) atTop (𝓝 (c3 * ∫ x, φ x ∂D ω))
  rw [← hsm c3 hc30 φ]
  refine hvag N hN1 a (fun k x => E10_identify_charge_nonneg _ _ _) (c3.toNNReal • D ω)
    inferInstance (fun i => ?_) φ hφ hφs
  rw [hsm c3 hc30]
  have h1' := (hd (Sum.inl (M - 1, q, i))).comp hτ.tendsto_atTop
  simp only [hF1, hG1, Sum.elim_inl, Nat.sub_add_cancel hM] at h1'
  exact h1'

/-- A site is within `2M` of the corner of its cube. -/
private lemma E10_identify_corner (M : ℕ) (hM : 1 ≤ M) (x : Z4) :
    ‖toE x - toE (corner M x)‖ ≤ 2 * (M : ℝ) := by
  have h1 : ∀ i, ‖(toE x - toE (corner M x)) i‖ ≤ (M : ℝ) := by
    intro i
    have hM0 : (0 : ℤ) < M := by omega
    have e : x i - (M : ℤ) * (x i / (M : ℤ)) = x i % (M : ℤ) := by
      rw [Int.emod_def]
    have h2 : |x i - (M : ℤ) * (x i / (M : ℤ))| ≤ (M : ℤ) := by
      rw [e, abs_of_nonneg (Int.emod_nonneg _ hM0.ne')]
      exact (Int.emod_lt_of_pos _ hM0).le
    have h3 : |(x i : ℝ) - ((M : ℤ) * (x i / (M : ℤ)) : ℤ)| ≤ (M : ℝ) := by
      exact_mod_cast h2
    simpa [toE, corner] using h3
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2).trans_eq ?_
  simp
  ring

/-! ### Fixed `M` and `δ` -/

/-- The quantity of eq:eerror on the compact set `K`. -/
private noncomputable def E10_identify_err {Ω : Type} (N δ : ℝ) (M : ℕ) (η T n b L : ℝ)
    (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (H : Z4 → ℝ) (K : Set E4) : ℝ :=
  (N ^ 4)⁻¹ * ∑ j ∈ Finset.Icc ⌈η * N ^ 2⌉₊ ⌊T * N ^ 2⌋₊,
    ∑' x : Z4, open scoped Classical in
      if N⁻¹ • toE x ∈ K ∧ Ev n b L h ω x then |eerr N δ M H j x| else 0

/-- The integral of the source at the level `d = A + f - B_δ` with the block
coefficient `J`. -/
private noncomputable def E10_identify_I (μ : Measure E4) (γ : Measure (ℝ × E4)) (A b T : ℝ)
    (f : E4 → ℝ) (J : ℝ → ℝ) (δ : ℝ) (ψ : ℝ × E4 → ℝ) : ℝ :=
  ∫ q in Set.Icc 0 T ×ˢ Set.univ,
    ψ q * (Real.exp (2 * (A + f q.2 - Bcont δ γ q.1 q.2)) *
      J (b + (A + f q.2 - Bcont δ γ q.1 q.2))) ∂timeSpace μ

/-- The error between `γ_N` and the sum over cubes is the term of eq:eerror up to
`o(1)`. -/
private lemma E10_identify_error (h1 : E01_duhamel) (h7 : E07_replaceSum) {Ω : Type}
    (χ : ℝ → ℝ) (N : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (ω : Ω) (b : ℕ) (A Cf T : ℝ)
    (fN : ℕ → Z4 → ℝ) (f : E4 → ℝ) (J : ℕ → ℝ → ℝ) (μ : Measure E4) (γ : Measure (ℝ × E4))
    (hF : E10_identify_Facts χ N h ω b A Cf T fN f J μ γ) (hA : 0 ≤ A)
    (hn : ∀ k, 0 ≤ Vsc χ (N k)) (M : ℕ) (hM : 1 ≤ M) (δ η : ℝ)
    (hη : 0 < η) (hηT : η < T) (Bz : ℝ → E4 → ℝ) (hBz : ∀ t z, 0 ≤ Bz t z)
    (hBc : ContinuousOn (fun q : ℝ × E4 => Bz q.1 q.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hBu : ∀ K : Set E4, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ j : ℕ, j ≤ ⌊T * N k ^ 2⌋₊ → ∀ x : Z4, (N k)⁻¹ • toE x ∈ K →
        |Bsum (N k) δ (rho fun x => payoff (Vsc χ (N k)) b (A + fN k x) (h k) ω x) j x
          - Bz ((j : ℝ) / N k ^ 2) ((N k)⁻¹ • toE x)| ≤ ε)
    (ψ : ℝ × E4 → ℝ) (hψ : Continuous ψ) (Cψ : ℝ) (hψC : ∀ q, |ψ q| ≤ Cψ) (K : Set E4)
    (hK : IsCompact K) (hψK : Function.support ψ ⊆ Set.Icc η T ×ˢ K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      |gammaPair (N k) ⌊T * N k ^ 2⌋₊
            (rho fun x => payoff (Vsc χ (N k)) b (A + fN k x) (h k) ω x) ψ -
          repSum (N k) M ⌊T * N k ^ 2⌋₊ (fun q => A + f q.2 - Bz q.1 q.2) (Vsc χ (N k)) b
            (h k) ω ψ|
        ≤ Cψ * E10_identify_err (N k) δ M η T (Vsc χ (N k)) b (A + Cf + 2) (h k) ω
            (fun x => payoff (Vsc χ (N k)) b (A + fN k x) (h k) ω x)
            (Metric.cthickening 1 K) + ε := by
  have hCf : 0 ≤ Cf := (abs_nonneg _).trans (hF.fN_bound 0 0)
  have hCψ : 0 ≤ Cψ := (abs_nonneg _).trans (hψC 0)
  set L : ℝ := A + Cf + 2 with hLdef
  have hL0 : 0 ≤ L := by linarith
  have hK' : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  set K' := Metric.cthickening 1 K with hK'def
  have hKK' : K ⊆ K' := Metric.self_subset_cthickening K
  obtain ⟨R, hR⟩ := hK'.isBounded.subset_closedBall 0
  set φ : E4 → ℝ := fun y => max 0 (min 1 (R + 1 - ‖y‖)) with hφdef
  have hφc : Continuous φ := by fun_prop
  have hφs : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (R + 1)) fun y hy => ?_
    have h1 : R + 1 < ‖y‖ := by simpa using hy
    exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
  have hφ1 : ∀ y ∈ K', φ y = 1 := by
    intro y hy
    have h1 : ‖y‖ ≤ R := by simpa using hR hy
    have h2 : min 1 (R + 1 - ‖y‖) = 1 := min_eq_left (by linarith)
    simp [hφdef, h2]
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => le_max_left _ _
  obtain ⟨C, hC⟩ := hF.bounded φ hφc hφs
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set c : ℝ := 4 * Cψ + b + L with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hT0 : 0 < T + 1 := by linarith
  set ε' : ℝ := ε / ((T + 1) * C * c + 1) with hε'def
  have hden : 0 < (T + 1) * C * c + 1 := by positivity
  have hε' : 0 < ε' := div_pos hε hden
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod hK) hψK
  have hψ0 : ∀ q : ℝ × E4, ψ q ≠ 0 → q.1 ∈ Set.Icc η T ∧ q.2 ∈ K := fun q hq => hψK hq
  obtain ⟨ρ1, hρ1, h1u⟩ :=
    Metric.uniformContinuous_iff_le.1 (hψc.uniformContinuous_of_continuous hψ) ε' hε'
  obtain ⟨ρ2, hρ2, h2u⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK'.uniformContinuousOn_of_continuous hF.f_cont.continuousOn) ε' hε'
  obtain ⟨ρ3, hρ3, h3u⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc.prod hK').uniformContinuousOn_of_continuous
      (hBc.mono (Set.prod_mono subset_rfl (Set.subset_univ _)))) ε' hε'
  set ρ : ℝ := min 1 (min ρ1 (min ρ2 ρ3)) with hρdef
  have hρ : 0 < ρ := lt_min one_pos (lt_min hρ1 (lt_min hρ2 hρ3))
  have hev : ∀ᶠ k in atTop, 2 * (M : ℝ) / N k ≤ ρ :=
    (tendsto_const_nhds.div_atTop hF.tendsto).eventually (eventually_le_nhds hρ)
  filter_upwards [hev, hF.fN_lim K' hK' ε' hε', hBu K' hK' ε' hε'] with k hkρ hkf hkB
  have hN1 : 1 ≤ N k := hF.one_le k
  have hN0 : 0 < N k := lt_of_lt_of_le one_pos hN1
  have hN2 : 0 < N k ^ 2 := by positivity
  set n : ℝ := Vsc χ (N k) with hndef
  set H : Z4 → ℝ := fun x => payoff n b (A + fN k x) (h k) ω x with hHdef
  set J' : ℕ := ⌊T * N k ^ 2⌋₊ with hJdef
  have hpay := EvolutionBasics_pay h1 n b A Cf L (hn k) (Nat.cast_nonneg b) hL0
    (by rw [hLdef]; linarith) (h k) ω (fN k) (hF.fN_bound k)
  obtain ⟨hHb, hr, -, hr0⟩ := hpay
  have hA1 : ∀ x, A + fN k x ≤ L := fun x => by
    have := (le_abs_self _).trans (hF.fN_bound k x)
    rw [hLdef]; linarith
  have hA2 : ∀ y, A + f y ≤ L := fun y => by
    have := (le_abs_self _).trans (hF.f_bound y)
    rw [hLdef]; linarith
  have hE := h7 Ω n b L A (b + L) (h k) ω (N k) δ M J' (fN k) f Bz ψ hN1 hM
    (Nat.cast_nonneg b) hA1 hA2 hBz (fun x => (hHb x).2) hψ hψc
  dsimp only at hE
  refine hE.trans ?_
  have hfin := E10_identify_finite (N k) hN0 K' hK'
  set s := hfin.toFinset with hsdef
  set g : ℕ → Z4 → ℝ := fun j x => open scoped Classical in
    if (N k)⁻¹ • toE x ∈ K' ∧ Ev n b L (h k) ω x then |eerr (N k) δ M H j x| else 0 with hgdef
  set G : Z4 → ℝ := fun x => open scoped Classical in
    if (N k)⁻¹ • toE x ∈ K' ∧ Ev n b L (h k) ω x then c * ε' else 0 with hGdef
  have hg0 : ∀ j x, 0 ≤ g j x := fun j x => by
    simp only [hgdef]; split_ifs <;> positivity
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    simp only [hGdef]; split_ifs <;> positivity
  have hgs : ∀ j, ∑' x, g j x = ∑ x ∈ s, g j x := fun j =>
    tsum_eq_sum fun x hx => by
      have hx' : (N k)⁻¹ • toE x ∉ K' := by simpa [hsdef] using hx
      simp [hgdef, hx']
  have key : ∀ j ∈ Finset.range (J' + 1),
      (∑' x : Z4,
        (|ψ ((j : ℝ) / N k ^ 2, (N k)⁻¹ • toE (corner M x))| *
            (open scoped Classical in if Ev n b L (h k) ω x then
              |eerr (N k) δ M H j x| +
                |Bsum (N k) δ (rho H) j x -
                  Bz ((j : ℝ) / N k ^ 2) ((N k)⁻¹ • toE (corner M x))| +
                |fN k x - f ((N k)⁻¹ • toE (corner M x))| else 0) +
          rho H j x * |ψ ((j : ℝ) / N k ^ 2, (N k)⁻¹ • toE x) -
            ψ ((j : ℝ) / N k ^ 2, (N k)⁻¹ • toE (corner M x))|))
        ≤ Cψ * (if ⌈η * N k ^ 2⌉₊ ≤ j then ∑ x ∈ s, g j x else 0) + ∑ x ∈ s, G x := by
    intro j hj
    have hjJ : j ≤ J' := by
      have := Finset.mem_range.1 hj; omega
    set t : ℝ := (j : ℝ) / N k ^ 2 with htdef
    have htT : t ≤ T := by
      have h1' : (j : ℝ) ≤ T * N k ^ 2 :=
        (Nat.cast_le.2 hjJ).trans (Nat.floor_le (by
          have : 0 ≤ T := by linarith
          positivity))
      rw [htdef, div_le_iff₀ hN2]; exact h1'
    have ht0 : 0 ≤ t := by positivity
    have hdist : ∀ x : Z4, dist ((N k)⁻¹ • toE x) ((N k)⁻¹ • toE (corner M x)) ≤ ρ := by
      intro x
      rw [dist_eq_norm, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hN0.le]
      refine le_trans ?_ hkρ
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (E10_identify_corner M hM x) (inv_nonneg.2 hN0.le)
    have hnear : ∀ x : Z4, (N k)⁻¹ • toE (corner M x) ∈ K → (N k)⁻¹ • toE x ∈ K' := by
      intro x hx
      exact Metric.mem_cthickening_of_dist_le _ _ 1 K hx
        ((hdist x).trans (min_le_left _ _))
    by_cases hjη : ⌈η * N k ^ 2⌉₊ ≤ j
    swap
    · have htη : t < η := by
        have h1' : (j : ℝ) < η * N k ^ 2 := Nat.lt_ceil.1 (not_le.1 hjη)
        rw [htdef, div_lt_iff₀ hN2]; exact h1'
      have hz : ∀ y : E4, ψ (t, y) = 0 := fun y => by
        by_contra hy
        exact absurd (hψ0 _ hy).1.1 (not_le.2 htη)
      simp only [hz, abs_zero, zero_mul, sub_zero, mul_zero, add_zero, tsum_zero, ite_eq_right hjη,
        zero_add]
      exact Finset.sum_nonneg fun x _ => hG0 x
    rw [ite_eq_left hjη, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hout : ∀ x ∉ s, (N k)⁻¹ • toE x ∉ K' := fun x hx => by simpa [hsdef] using hx
    rw [tsum_eq_sum (s := s) (fun x hx => ?_)]
    swap
    · have hx' := hout x hx
      have hz : ψ (t, (N k)⁻¹ • toE (corner M x)) = 0 := by
        by_contra hy
        exact hx' (hnear x (hψ0 _ hy).2)
      have hz' : ψ (t, (N k)⁻¹ • toE x) = 0 := by
        by_contra hy
        exact hx' (hKK' (hψ0 _ hy).2)
      simp [hz, hz']
    refine Finset.sum_le_sum fun x _ => ?_
    set y : E4 := (N k)⁻¹ • toE x with hydef
    set z : E4 := (N k)⁻¹ • toE (corner M x) with hzdef
    by_cases hev' : Ev n b L (h k) ω x
    swap
    · have hr00 : rho H j x = 0 := hr0 j x hev'
      rw [ite_eq_right hev', hr00, mul_zero, zero_mul, add_zero]
      exact add_nonneg (mul_nonneg hCψ (hg0 j x)) (hG0 x)
    rw [ite_eq_left hev']
    have hrho0 : 0 ≤ rho H j x := (hr j x).1
    have hrhoL : rho H j x ≤ b + L := by
      have h1' : Antitone fun j => rho H j x := (EvolutionBasics_pay h1 n b A Cf L (hn k)
        (Nat.cast_nonneg b) hL0 (by rw [hLdef]; linarith) (h k) ω (fN k)
        (hF.fN_bound k)).2.2.1 x
      exact (h1' (Nat.zero_le j)).trans (hHb x).2
    have hψd : |ψ (t, y) - ψ (t, z)| ≤ ε' := by
      have hd : dist ((t, y) : ℝ × E4) (t, z) ≤ ρ1 := by
        rw [Prod.dist_eq, dist_self]
        exact max_le hρ1.le ((hdist x).trans
          ((min_le_right _ _).trans (min_le_left _ _)))
      have := h1u hd
      rwa [Real.dist_eq] at this
    by_cases hyK : y ∈ K'
    swap
    · have hz : ψ (t, z) = 0 := by
        by_contra hy
        exact hyK (hnear x (hψ0 _ hy).2)
      have hz' : ψ (t, y) = 0 := by
        by_contra hy
        exact hyK (hKK' (hψ0 _ hy).2)
      rw [hz, hz', abs_zero, zero_mul, sub_zero, abs_zero, mul_zero, add_zero]
      exact add_nonneg (mul_nonneg hCψ (hg0 j x)) (hG0 x)
    have hgx : g j x = |eerr (N k) δ M H j x| := by
      simp only [hgdef]; exact ite_eq_left ⟨hyK, hev'⟩
    have hGx : G x = c * ε' := by
      simp only [hGdef]; exact ite_eq_left ⟨hyK, hev'⟩
    have hsecond : rho H j x * |ψ (t, y) - ψ (t, z)| ≤ (b + L) * ε' :=
      mul_le_mul hrhoL hψd (abs_nonneg _) (by positivity)
    have hfirst : |ψ (t, z)| * (|eerr (N k) δ M H j x| + |Bsum (N k) δ (rho H) j x - Bz t z| +
        |fN k x - f z|) ≤ Cψ * |eerr (N k) δ M H j x| + 4 * Cψ * ε' := by
      by_cases hz : ψ (t, z) = 0
      · rw [hz, abs_zero, zero_mul]
        positivity
      have hzK : z ∈ K := (hψ0 _ hz).2
      have hzK' : z ∈ K' := hKK' hzK
      have hB : |Bsum (N k) δ (rho H) j x - Bz t z| ≤ 2 * ε' := by
        have e1 : |Bsum (N k) δ (rho H) j x - Bz t y| ≤ ε' := hkB j hjJ x hyK
        have e2 : |Bz t y - Bz t z| ≤ ε' := by
          have hd : dist ((t, y) : ℝ × E4) (t, z) ≤ ρ3 := by
            rw [Prod.dist_eq, dist_self]
            exact max_le hρ3.le ((hdist x).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _))))
          have := h3u (t, y) ⟨⟨ht0, htT⟩, hyK⟩ (t, z) ⟨⟨ht0, htT⟩, hzK'⟩ hd
          rwa [Real.dist_eq] at this
        have := abs_sub_le (Bsum (N k) δ (rho H) j x) (Bz t y) (Bz t z)
        linarith
      have hf' : |fN k x - f z| ≤ 2 * ε' := by
        have e1 : |fN k x - f y| ≤ ε' := hkf x hyK
        have e2 : |f y - f z| ≤ ε' := by
          have := h2u y hyK z hzK' ((hdist x).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          rwa [Real.dist_eq] at this
        have := abs_sub_le (fN k x) (f y) (f z)
        linarith
      calc |ψ (t, z)| * (|eerr (N k) δ M H j x| + |Bsum (N k) δ (rho H) j x - Bz t z| +
              |fN k x - f z|)
          ≤ Cψ * (|eerr (N k) δ M H j x| + 2 * ε' + 2 * ε') := by
            refine mul_le_mul (hψC _) ?_ (by positivity) hCψ
            linarith
        _ = Cψ * |eerr (N k) δ M H j x| + 4 * Cψ * ε' := by ring
    rw [hgx, hGx, hcdef]
    have : (4 * Cψ + b + L) * ε' = 4 * Cψ * ε' + (b + L) * ε' := by ring
    linarith
  -- the number of relevant sites
  have hGsum : ∑ x ∈ s, G x ≤ c * ε' * (C * N k ^ 2) := by
    set w : Z4 → ℝ := fun x => payoff n b (L + 1) (h k) ω x with hwdef
    have hw0 : ∀ x, 0 ≤ w x := fun x => by
      simp only [hwdef, payoff]; split_ifs <;> simp
    have hsum : Summable fun x => w x * φ ((N k)⁻¹ • toE x) := by
      refine summable_of_hasFiniteSupport ?_
      refine (E10_identify_finite (N k) hN0 (tsupport φ) hφs).subset fun x hx => ?_
      exact subset_tsupport φ (right_ne_zero_of_mul hx)
    have h1' : ∑ x ∈ s, G x ≤ ∑ x ∈ s, c * ε' * (w x * φ ((N k)⁻¹ • toE x)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      simp only [hGdef]
      split_ifs with hx
      · have hw1 : 1 ≤ w x := by
          have hb' := hx.2.1
          have hm := hx.2.2
          simp only [hwdef, payoff, ite_eq_left hb']
          exact le_max_of_le_left (by linarith)
        rw [hφ1 _ hx.1, mul_one]
        exact le_mul_of_one_le_right (by positivity) hw1
      · exact mul_nonneg (mul_nonneg hc0 hε'.le) (mul_nonneg (hw0 x) (hφ0 _))
    have h2' : ∑ x ∈ s, w x * φ ((N k)⁻¹ • toE x) ≤ C * N k ^ 2 := by
      have h3' : (N k ^ 2)⁻¹ * ∑' x, w x * φ ((N k)⁻¹ • toE x) ≤ C := (le_abs_self _).trans (hC k)
      rw [inv_mul_le_iff₀ hN2, mul_comm] at h3'
      exact (hsum.sum_le_tsum s fun x _ => mul_nonneg (hw0 x) (hφ0 _)).trans h3'
    rw [← Finset.mul_sum] at h1'
    exact h1'.trans (mul_le_mul_of_nonneg_left h2' (mul_nonneg hc0 hε'.le))
  have hJ1 : (J' : ℝ) + 1 ≤ (T + 1) * N k ^ 2 := by
    have h1' : (J' : ℝ) ≤ T * N k ^ 2 := Nat.floor_le (by
      have : 0 ≤ T := by linarith
      positivity)
    have h2' : (1 : ℝ) ≤ N k ^ 2 := one_le_pow₀ hN1
    linarith
  have hIcc : (Finset.range (J' + 1)).filter (fun j => ⌈η * N k ^ 2⌉₊ ≤ j) =
      Finset.Icc ⌈η * N k ^ 2⌉₊ J' := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  have herr : E10_identify_err (N k) δ M η T n b L (h k) ω H K' =
      (N k ^ 4)⁻¹ * ∑ j ∈ Finset.Icc ⌈η * N k ^ 2⌉₊ J', ∑ x ∈ s, g j x := by
    rw [E10_identify_err]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hgs j
  have hsmall : (N k ^ 4)⁻¹ * (((J' : ℝ) + 1) * ∑ x ∈ s, G x) ≤ ε := by
    have h1' : ((J' : ℝ) + 1) * ∑ x ∈ s, G x ≤
        ((T + 1) * N k ^ 2) * (c * ε' * (C * N k ^ 2)) :=
      mul_le_mul hJ1 hGsum (Finset.sum_nonneg fun x _ => hG0 x) (by positivity)
    have h2' : (T + 1) * C * c * ε' ≤ ε := by
      rw [hε'def, mul_div_assoc', div_le_iff₀ hden]
      nlinarith
    rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < N k ^ 4)]
    refine h1'.trans ?_
    have e : (T + 1) * N k ^ 2 * (c * ε' * (C * N k ^ 2)) =
        N k ^ 4 * ((T + 1) * C * c * ε') := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h2' (by positivity)
  calc _ ≤ (N k ^ 4)⁻¹ * ∑ j ∈ Finset.range (J' + 1),
          (Cψ * (if ⌈η * N k ^ 2⌉₊ ≤ j then ∑ x ∈ s, g j x else 0) + ∑ x ∈ s, G x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum key) (by positivity)
    _ = Cψ * E10_identify_err (N k) δ M η T n b L (h k) ω H K' +
          (N k ^ 4)⁻¹ * (((J' : ℝ) + 1) * ∑ x ∈ s, G x) := by
        rw [herr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hIcc,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by linarith

/-- For fixed `M` and `δ`, the tested limit and the integral differ by at most the
limit of the error. -/
private lemma E10_identify_level (h1 : E01_duhamel) (h4 : E04_macroTimes)
    (h7 : E07_replaceSum) (h8 : E08_sourceApprox) {Ω : Type} (χ : ℝ → ℝ)
    (N : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (ω : Ω) (b : ℕ) (A Cf T : ℝ) (fN : ℕ → Z4 → ℝ)
    (f : E4 → ℝ) (J : ℕ → ℝ → ℝ) (Jlim : ℝ → ℝ) (μ : Measure E4) (γ : Measure (ℝ × E4))
    (hF : E10_identify_Facts χ N h ω b A Cf T fN f J μ γ) (hA : 0 ≤ A) (hT : 0 < T)
    (hn : ∀ k, 0 ≤ Vsc χ (N k)) (hJ : IsCoeff χ J Jlim) (M : ℕ) (hM : 1 ≤ M) (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) (hηT : η < T) (ψ : ℝ × E4 → ℝ) (hψ : Continuous ψ) (Cψ : ℝ)
    (hψC : ∀ q, |ψ q| ≤ Cψ) (K : Set E4) (hK : IsCompact K)
    (hψK : Function.support ψ ⊆ Set.Icc η T ×ˢ K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      |(∫ q in Set.Icc 0 T ×ˢ Set.univ, ψ q ∂γ) - E10_identify_I μ γ A b T f (J M) δ ψ|
        ≤ Cψ * E10_identify_err (N k) δ M η T (Vsc χ (N k)) b (A + Cf + 2) (h k) ω
            (fun x => payoff (Vsc χ (N k)) b (A + fN k x) (h k) ω x)
            (Metric.cthickening 1 K) + ε := by
  set S : Set (ℝ × E4) := Set.Icc 0 T ×ˢ Set.univ with hSdef
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hCf : 0 ≤ Cf := (abs_nonneg _).trans (hF.fN_bound 0 0)
  have := hF.locfin
  have := hF.good.1
  set γ' : Measure (ℝ × E4) := γ.restrict S with hγ'def
  have hγγ : γ'.restrict S = γ' := by rw [hγ'def, Measure.restrict_restrict hSm, Set.inter_self]
  have hpay : ∀ k, _ := fun k => EvolutionBasics_pay h1 (Vsc χ (N k)) b A Cf (A + Cf + 2) (hn k)
    (Nat.cast_nonneg b) (by linarith) (by linarith) (h k) ω (fN k) (hF.fN_bound k)
  have hsrc : SourceTendsto N T
      (fun k => rho fun x => payoff (Vsc χ (N k)) b (A + fN k x) (h k) ω x) γ' := by
    intro φ hφ hφs
    have := hF.source φ hφ hφs
    change Tendsto _ atTop (𝓝 (∫ q, φ q ∂γ'.restrict S))
    rw [hγγ]
    exact this
  obtain ⟨c, hdom⟩ := hF.dom
  have hdom' : γ'.restrict S ≤ (timeSpace (c • μ)).restrict S := by
    have e : timeSpace (c • μ) = c • timeSpace μ := by
      rw [timeSpace, timeSpace]
      exact Measure.prod_smul_right (c : ℝ≥0∞)
    rw [hγγ, e, Measure.restrict_smul]
    exact hdom
  have h04 := h4 N hF.tendsto hF.one_le (c • μ) (EvolutionBasics_good_smul μ hF.good c) _ hF.mass
    (fun k => rho fun x => payoff (Vsc χ (N k)) b (A + fN k x) (h k) ω x)
    (fun k j x => (hpay k).2.1 j x) (fun k x => (hpay k).2.2.1 x) T hT γ' inferInstance hsrc
    hdom' δ hδ
  obtain ⟨hBc, -, hBu⟩ := h04
  set Bz : ℝ → E4 → ℝ := Bcont δ γ' with hBzdef
  have hBz : ∀ t z, 0 ≤ Bz t z := fun t z => E10_identify_Bcont_nonneg δ hδ γ' t z
  set d : ℝ × E4 → ℝ := fun q => A + f q.2 - Bz q.1 q.2 with hddef
  have hBeq : ∀ q ∈ S, Bz q.1 q.2 = Bcont δ γ q.1 q.2 := by
    intro q hq
    have hsub : {p : ℝ × E4 | 0 ≤ p.1 ∧ p.1 ≤ q.1 - δ} ⊆ S := by
      intro p hp
      have hqT : q.1 ≤ T := hq.1.2
      exact ⟨⟨hp.1, by linarith [hp.2]⟩, Set.mem_univ _⟩
    simp only [hBzdef, Bcont, hγ'def]
    rw [Measure.restrict_restrict_of_subset hsub]
  have hI : E10_identify_I μ γ A b T f (J M) δ ψ =
      ∫ q in S, ψ q * (Real.exp (2 * d q) * J M (b + d q)) ∂timeSpace μ := by
    refine setIntegral_congr_fun hSm fun q hq => ?_
    simp only [hddef, hBeq q hq]
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod hK) hψK
  have hdc : ContinuousOn d S :=
    ((continuous_const.add (hF.f_cont.comp continuous_snd)).continuousOn).sub hBc
  have hdL : ∀ q ∈ S, d q ≤ A + Cf + 2 := by
    intro q _
    have h1' := (le_abs_self _).trans (hF.f_bound q.2)
    have h2' := hBz q.1 q.2
    simp only [hddef]; linarith
  have h08 := h8 Ω N (fun k => Vsc χ (N k)) hF.tendsto hF.one_le M hM b (A + Cf + 2) T hT h ω
    (J M) (hJ.continuous M hM) (hJ.monotone M hM) (hJ.nonneg M hM) μ inferInstance
    (fun q _ φ hφ hφs => hF.blocks M hM q φ hφ hφs) hF.bounded d hdc hdL ψ hψ hψc
  rw [← hSdef, ← hI] at h08
  have hX := hF.source ψ hψ hψc
  rw [← hSdef] at hX
  have hlim := (hX.sub h08).abs
  have herr := E10_identify_error h1 h7 χ N h ω b A Cf T fN f J μ γ hF hA hn M hM δ η hη hηT
    Bz hBz hBc hBu ψ hψ Cψ hψC K hK hψK (ε / 2) (by linarith)
  set X := ∫ q in S, ψ q ∂γ
  set I := E10_identify_I μ γ A b T f (J M) δ ψ
  have hclose : ∀ᶠ k in atTop, |X - I| - ε / 2 <
      |gammaPair (N k) ⌊T * N k ^ 2⌋₊
          (rho fun x => payoff (Vsc χ (N k)) b (A + fN k x) (h k) ω x) ψ -
        repSum (N k) M ⌊T * N k ^ 2⌋₊ d (Vsc χ (N k)) b (h k) ω ψ| :=
    hlim.eventually (eventually_gt_nhds (by linarith))
  filter_upwards [herr, hclose] with k h1k h2k
  linarith

/-! ### `M → ∞` and `δ ↓ 0` -/

private lemma E10_identify_Bcont_measurable (γ : Measure (ℝ × E4)) [SFinite γ] (δ : ℝ) :
    Measurable fun q : ℝ × E4 => Bcont δ γ q.1 q.2 := by
  set B : Set ((ℝ × E4) × (ℝ × E4)) := {p | 0 ≤ p.2.1 ∧ p.2.1 ≤ p.1.1 - δ} with hBdef
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (measurable_fst.comp measurable_snd)
        ((measurable_fst.comp measurable_fst).sub_const δ))
  set F : (ℝ × E4) × (ℝ × E4) → ℝ :=
    B.indicator fun p => heatKernelBM 4 (p.1.1 - p.2.1) p.1.2 p.2.2 with hFdef
  have hF : Measurable F := by
    refine Measurable.indicator ?_ hB
    unfold heatKernelBM
    fun_prop
  have e : (fun q : ℝ × E4 => Bcont δ γ q.1 q.2) = fun q => ∫ p, F (q, p) ∂γ := by
    funext q
    have hm : MeasurableSet {p : ℝ × E4 | 0 ≤ p.1 ∧ p.1 ≤ q.1 - δ} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)
    rw [Bcont, ← integral_indicator hm]
    rfl
  rw [e]
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

private lemma E10_identify_limit (hH : H01_finitePoints) {Ω : Type} (χ : ℝ → ℝ) (N : ℕ → ℝ)
    (h : ℕ → ℝ → Z4 → Ω → ℝ) (ω : Ω) (b : ℕ) (A Cf T : ℝ) (fN : ℕ → Z4 → ℝ) (f : E4 → ℝ)
    (J : ℕ → ℝ → ℝ) (Jlim : ℝ → ℝ) (μ : Measure E4) (γ : Measure (ℝ × E4))
    (hF : E10_identify_Facts χ N h ω b A Cf T fN f J μ γ) (hJ : IsCoeff χ J Jlim)
    (ψ : ℝ × E4 → ℝ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (δ : ℕ → ℝ)
    (hδ : ∀ i, 0 < δ i) (hδ0 : Tendsto δ atTop (𝓝 0)) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => E10_identify_I μ γ A b T f (J (2 ^ m i)) (δ i) ψ) atTop
      (𝓝 (∫ q in Set.Icc 0 T ×ˢ Set.univ,
        ψ q * cutSource Jlim b A f q.2 (heatOf γ q.1 q.2).toReal ∂timeSpace μ)) := by
  set S : Set (ℝ × E4) := Set.Icc 0 T ×ˢ Set.univ with hSdef
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have := hF.locfin
  have := hF.good.1
  have : IsLocallyFiniteMeasure (timeSpace μ) := by
    unfold timeSpace
    infer_instance
  have hfQ : Measurable fun q : ℝ × E4 => f q.2 := (hF.f_cont.comp continuous_snd).measurable
  have hm1 : ∀ i, 1 ≤ 2 ^ m i := fun i => Nat.one_le_two_pow
  set d : ℕ → ℝ × E4 → ℝ := fun i q => A + f q.2 - Bcont (δ i) γ q.1 q.2 with hddef
  have hdm : ∀ i, Measurable (d i) := fun i =>
    (hfQ.const_add A).sub (E10_identify_Bcont_measurable γ (δ i))
  set bound : ℝ × E4 → ℝ :=
    fun q => |ψ q| * (Real.exp (2 * (A + Cf)) * J 1 (b + (A + Cf))) with hbdef
  have hI : ∀ i, E10_identify_I μ γ A b T f (J (2 ^ m i)) (δ i) ψ =
      ∫ q in S, ψ q * (Real.exp (2 * d i q) * J (2 ^ m i) (b + d i q)) ∂timeSpace μ :=
    fun i => rfl
  simp only [hI]
  refine tendsto_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · intro i
    refine (hψ.measurable.mul (((hdm i).const_mul 2).exp.mul ?_)).aestronglyMeasurable
    exact (hJ.continuous _ (hm1 i)).measurable.comp ((hdm i).const_add (b : ℝ))
  · exact ((hψ.integrable_of_hasCompactSupport hψc).abs.mul_const _).restrict
  · intro i
    refine ae_of_all _ fun q => ?_
    have hdle : d i q ≤ A + Cf := by
      have h1 := (le_abs_self _).trans (hF.f_bound q.2)
      have h2 := E10_identify_Bcont_nonneg (δ i) (hδ i) γ q.1 q.2
      simp only [hddef]; linarith
    have hJ0 := hJ.nonneg _ (hm1 i) (b + d i q)
    have hJle : J (2 ^ m i) (b + d i q) ≤ J 1 (b + (A + Cf)) :=
      (hJ.monotone _ (hm1 i) (by linarith)).trans (EvolutionBasics_J_le J Jlim χ hJ _ _)
    rw [hbdef, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hJ0)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) hJle hJ0 (Real.exp_pos _).le
  · obtain ⟨c, hdom⟩ := hF.dom
    filter_upwards [EvolutionBasics_heat_finite hH μ hF.good γ T c hdom] with q hq
    set v : ℝ := (heatOf γ q.1 q.2).toReal with hvdef
    have hB : Tendsto (fun i => Bcont (δ i) γ q.1 q.2) atTop (𝓝 v) :=
      E10_identify_Bcont_tendsto γ q.1 q.2 hq δ hδ hδ0
    have hd : Tendsto (fun i => d i q) atTop (𝓝 (A + f q.2 - v)) := hB.const_sub _
    have hbd : Tendsto (fun i => (b : ℝ) + d i q) atTop (𝓝 ((b : ℝ) + (A + f q.2 - v))) :=
      hd.const_add _
    have hJt : Tendsto (fun i => J (2 ^ m i) ((b : ℝ) + d i q)) atTop
        (𝓝 (Jlim ((b : ℝ) + (A + f q.2 - v)))) := by
      set z : ℝ := (b : ℝ) + (A + f q.2 - v) with hz
      refine tendsto_comp_of_locally_uniform_limit (F := fun i => J (2 ^ m i))
        hJ.lim_continuous.continuousAt hbd fun u hu => ?_
      refine ⟨Set.Icc (-(|z| + 1)) (|z| + 1), Icc_mem_nhds ?_ ?_,
        hm.eventually (hJ.lim_uniform (|z| + 1) u hu)⟩
      · linarith [neg_abs_le z]
      · linarith [le_abs_self z]
    exact (((Real.continuous_exp.tendsto _).comp (hd.const_mul 2)).mul hJt).const_mul (ψ q)

/-! ### The source -/

private lemma E10_identify_err_nonneg {Ω : Type} (N δ : ℝ) (M : ℕ) (η T n b L : ℝ)
    (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (H : Z4 → ℝ) (K : Set E4) :
    0 ≤ E10_identify_err N δ M η T n b L h ω H K := by
  unfold E10_identify_err
  have h4 : (0 : ℝ) ≤ N ^ 4 := by
    have e : N ^ 4 = (N ^ 2) ^ 2 := by ring
    rw [e]
    exact sq_nonneg _
  refine mul_nonneg (inv_nonneg.2 h4) (Finset.sum_nonneg fun j _ => tsum_nonneg fun x => ?_)
  split_ifs
  exacts [abs_nonneg _, le_rfl]

theorem E10_identify_holds (h1 : E01_duhamel) (h2 : E02_oneSite) (h3 : E03_domination)
    (h4 : E04_macroTimes) (h5 : E05_shortDistance) (h7 : E07_replaceSum)
    (h8 : E08_sourceApprox) (h13 : E13_massBounds) (hH : H01_finitePoints) :
    E10_identify := by
  intro χ hχ J Jlim hJ hC Ω _ P _ Nk h Fl X F Xlim b D Cf fN f hE A T hA hT γ _ hγ
  set S : Set (ℝ × E4) := Set.Icc 0 T ×ˢ Set.univ with hSdef
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hn : ∀ N : ℝ, 0 ≤ Vsc χ N := LatticeLaw_Vsc_nonneg hχ
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hCf : 0 ≤ Cf := (abs_nonneg _).trans (hE.bound_f ω0 0)
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 hE.one_le_b
  obtain ⟨κ, hκ, hfacts⟩ := E10_identify_facts h1 h2 h3 h13 χ hχ J Jlim hJ hC Ω P Nk h Fl X F
    Xlim b D Cf fN f hE A T hA hT γ hγ
  obtain ⟨Φ, hΦ, hdet⟩ := E10_identify_tests T hT
  choose η K hη hηT hK hsupp using fun i => (hΦ i).2
  have hN : Tendsto (fun k => Nk (κ k)) atTop atTop := hE.coupling.large.comp hκ.tendsto_atTop
  -- each test
  have key : ∀ i, ∀ᵐ ω ∂P, ∫ q in S, Φ i q ∂γ ω =
      ∫ q in S, Φ i q * cutSource Jlim b A (f ω) q.2 (heatOf (γ ω) q.1 q.2).toReal
        ∂timeSpace (D ω) := by
    intro i
    have hψ : Continuous (Φ i) := (hΦ i).1
    have hψc : HasCompactSupport (Φ i) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod (hK i)) (hsupp i)
    obtain ⟨Cψ, hCψ'⟩ := hψc.exists_bound_of_continuous hψ
    have hψC : ∀ q, |Φ i q| ≤ Cψ := fun q => (Real.norm_eq_abs _) ▸ hCψ' q
    have hCψ : 0 ≤ Cψ := (abs_nonneg _).trans (hψC 0)
    set K' : Set E4 := Metric.cthickening 1 (K i) with hK'def
    have hK' : IsCompact K' := (hK i).cthickening
    have hE5 := fun j : ℕ => h5 χ hχ (b : ℝ) A Cf hb hA hCf K' hK' (η i) T ((1 / 2) ^ j) (hη i)
      (hηT i) (by positivity)
    choose δ0 hδ0 hE5 using hE5
    set δ : ℕ → ℝ := fun j => min (δ0 j / 2) ((1 / 2) ^ j) with hδdef
    have hδ : ∀ j, 0 < δ j := fun j => lt_min (by linarith [hδ0 j]) (by positivity)
    have hE5' := fun j => hE5 j (δ j) (hδ j) ((min_le_left _ _).trans_lt (by linarith [hδ0 j]))
    choose M0 hM0 using hE5'
    set m : ℕ → ℕ := fun j => M0 j + j with hmdef
    have hMm : ∀ j, M0 j ≤ 2 ^ m j := fun j =>
      (Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le
    have hev := fun j => hM0 j (2 ^ m j) (hMm j)
    set Sj : ℕ → ℕ → Ω → ℝ := fun j k ω =>
      E10_identify_err (Nk (κ k)) (δ j) (2 ^ m j) (η i) T (Vsc χ (Nk (κ k))) b (A + Cf + 2)
        (h (κ k)) ω (fun x => payoff (Vsc χ (Nk (κ k))) b (A + fN (κ k) ω x) (h (κ k)) ω x) K'
      with hSj
    have hSj0 : ∀ j k ω, 0 ≤ Sj j k ω := fun j k ω => E10_identify_err_nonneg ..
    have hint : ∀ j, ∀ᶠ k in atTop,
        Integrable (Sj j k) P ∧ ∫ ω, Sj j k ω ∂P ≤ (1 / 2) ^ j := by
      intro j
      filter_upwards [hN.eventually (hev j)] with k hk
      exact hk Ω P (h (κ k)) (Fl (κ k)) (hE.coupling.lattice (κ k)) (fun ω => fN (κ k) ω)
        (hE.measurable_fN (κ k)) (hE.bound_fN (κ k))
    set U : ℕ → Ω → ℝ≥0∞ := fun j ω =>
      liminf (fun k => ENNReal.ofReal (Cψ * Sj j k ω)) atTop with hU
    -- Fatou for the errors; `AEMeasurable` holds only for large `k`
    have hU' : ∀ j, AEMeasurable (U j) P ∧
        ∫⁻ ω, U j ω ∂P ≤ ENNReal.ofReal (Cψ * (1 / 2) ^ j) := by
      intro j
      obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hint j)
      have e : U j = fun ω =>
          liminf (fun k => ENNReal.ofReal (Cψ * Sj j (k + k0) ω)) atTop := by
        funext ω
        exact (liminf_nat_add (fun k => ENNReal.ofReal (Cψ * Sj j k ω)) k0).symm
      have hmeas : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal (Cψ * Sj j (k + k0) ω)) P :=
        fun k => ((hk0 _ (Nat.le_add_left k0 k)).1.const_mul Cψ).aemeasurable.ennreal_ofReal
      rw [e]
      refine ⟨AEMeasurable.liminf hmeas, (lintegral_liminf_le' hmeas).trans ?_⟩
      refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
      have hk := hk0 _ (Nat.le_add_left k0 k)
      rw [← ofReal_integral_eq_lintegral_ofReal (hk.1.const_mul Cψ)
        (ae_of_all _ fun ω => mul_nonneg hCψ (hSj0 _ _ _)), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hk.2 hCψ)
    have hsum : ∑' j, ∫⁻ ω, U j ω ∂P ≠ ∞ := by
      have hs : Summable fun j : ℕ => Cψ * (1 / 2) ^ j := summable_geometric_two.mul_left _
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => (hU' j).2)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
      exact ENNReal.ofReal_ne_top
    have hae : ∀ᵐ ω ∂P, ∑' j, U j ω < ∞ := by
      refine ae_lt_top' (AEMeasurable.tsum fun j => (hU' j).1) ?_
      rwa [lintegral_tsum fun j => (hU' j).1]
    filter_upwards [hfacts, hae] with ω hF hfin
    set X' : ℝ := ∫ q in S, Φ i q ∂γ ω with hX'
    set I : ℕ → ℝ := fun j =>
      E10_identify_I (D ω) (γ ω) A b T (f ω) (J (2 ^ m j)) (δ j) (Φ i) with hI
    have hclose : ∀ j, ENNReal.ofReal |X' - I j| ≤ U j ω := by
      intro j
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hlev := E10_identify_level h1 h4 h7 h8 χ (fun k => Nk (κ k)) (fun k => h (κ k)) ω b
        A Cf T (fun k => fN (κ k) ω) (f ω) J Jlim (D ω) (γ ω) hF hA hT (fun k => hn _) hJ
        (2 ^ m j) Nat.one_le_two_pow (δ j) (η i) (hδ j) (hη i) (hηT i) (Φ i) hψ Cψ hψC (K i)
        (hK i) (hsupp i) ε (NNReal.coe_pos.2 hε)
      rw [← tsub_le_iff_right]
      refine le_liminf_of_le (by isBoundedDefault) (hlev.mono fun k hk => ?_)
      rw [tsub_le_iff_right, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (mul_nonneg hCψ (hSj0 _ _ _)) ε.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal hk
    have hU0 : Tendsto (fun j => U j ω) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin.ne
    have hIX : Tendsto I atTop (𝓝 X') := by
      have h0 : Tendsto (fun j => ENNReal.ofReal |X' - I j|) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU0 (fun _ => zero_le)
          hclose
      have h0' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
      simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _),
        ENNReal.toReal_zero] at h0'
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Real.norm_eq_abs, abs_sub_comm] using h0'
    have hδ0' : Tendsto δ atTop (𝓝 0) :=
      squeeze_zero (fun j => (hδ j).le) (fun j => min_le_right _ _)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have hmt : Tendsto m atTop atTop :=
      tendsto_atTop_mono (fun j => Nat.le_add_left j (M0 j)) tendsto_id
    have hlim := E10_identify_limit hH χ (fun k => Nk (κ k)) (fun k => h (κ k)) ω b A Cf T
      (fun k => fN (κ k) ω) (f ω) J Jlim (D ω) (γ ω) hF hJ (Φ i) hψ hψc δ hδ hδ0' m hmt
    exact tendsto_nhds_unique hIX hlim
  -- the two measures
  have hkey := ae_all_iff.2 key
  filter_upwards [hkey, hfacts, hγ] with ω hk hF hγω
  have := hF.locfin
  have := hF.good.1
  have : IsLocallyFiniteMeasure (timeSpace (D ω)) := by
    unfold timeSpace
    infer_instance
  set g : ℝ × E4 → ℝ := fun q =>
    cutSource Jlim b A (f ω) q.2 (heatOf (γ ω) q.1 q.2).toReal with hgdef
  have hgm : Measurable g := by
    have hv : Measurable fun q : ℝ × E4 => A + f ω q.2 - (heatOf (γ ω) q.1 q.2).toReal :=
      (((hF.f_cont.comp continuous_snd).measurable).const_add A).sub
        (EvolutionBasics_heat_measurable (γ ω)).ennreal_toReal
    exact ((hv.const_mul 2).exp).mul (hJ.lim_continuous.measurable.comp (hv.const_add (b : ℝ)))
  have hg0 : ∀ q, 0 ≤ g q := fun q =>
    mul_nonneg (Real.exp_pos _).le (EvolutionBasics_Jlim_bounds J Jlim χ hJ _).1
  set Cg : ℝ := Real.exp (2 * (A + Cf)) * J 1 (b + (A + Cf)) with hCg
  have hgC : ∀ q, g q ≤ Cg := by
    intro q
    have hd : A + f ω q.2 - (heatOf (γ ω) q.1 q.2).toReal ≤ A + Cf := by
      have h1' := (le_abs_self _).trans (hF.f_bound q.2)
      have h2' : 0 ≤ (heatOf (γ ω) q.1 q.2).toReal := ENNReal.toReal_nonneg
      linarith
    refine mul_le_mul (Real.exp_le_exp.2 (by linarith)) ?_
      (EvolutionBasics_Jlim_bounds J Jlim χ hJ _).1 (Real.exp_pos _).le
    exact (hJ.lim_monotone (by linarith)).trans (EvolutionBasics_Jlim_bounds J Jlim χ hJ _).2
  set ν : Measure (ℝ × E4) :=
    ((timeSpace (D ω)).restrict S).withDensity fun q => ENNReal.ofReal (g q) with hν
  have hνle : ν ≤ Cg.toNNReal • timeSpace (D ω) := by
    have h1' : ν ≤ ((timeSpace (D ω)).restrict S).withDensity fun _ => ENNReal.ofReal Cg :=
      withDensity_mono (ae_of_all _ fun q => ENNReal.ofReal_le_ofReal (hgC q))
    rw [withDensity_const] at h1'
    refine h1'.trans (Measure.le_iff.2 fun s _ => ?_)
    rw [Measure.smul_apply, Measure.smul_apply]
    exact mul_le_mul_right (Measure.restrict_le_self s) _
  have : IsLocallyFiniteMeasure ν := Measure.isLocallyFiniteMeasure_of_le hνle
  have hnull : (timeSpace (D ω)).restrict S (Set.Ioo 0 T ×ˢ Set.univ)ᶜ = 0 := by
    have hIoo : MeasurableSet (Set.Ioo 0 T ×ˢ (Set.univ : Set E4)) :=
      measurableSet_Ioo.prod MeasurableSet.univ
    rw [Measure.restrict_apply hIoo.compl]
    refine measure_mono_null (t := ({0, T} : Set ℝ) ×ˢ (Set.univ : Set E4)) ?_ ?_
    · rintro ⟨t, z⟩ ⟨hout, hin⟩
      refine ⟨?_, Set.mem_univ _⟩
      have h0 : 0 ≤ t := hin.1.1
      have h1' : t ≤ T := hin.1.2
      rcases h0.eq_or_lt with h0' | h0'
      · exact Or.inl h0'.symm
      rcases h1'.eq_or_lt with h1'' | h1''
      · exact Or.inr h1''
      exact absurd (show (t, z) ∈ Set.Ioo 0 T ×ˢ (Set.univ : Set E4) from
        ⟨⟨h0', h1''⟩, Set.mem_univ _⟩) hout
    · rw [timeSpace, Measure.prod_prod,
        Measure.restrict_apply ((Set.toFinite {0, T}).measurableSet)]
      have : volume (({0, T} : Set ℝ) ∩ Set.Ici 0) = 0 :=
        measure_mono_null Set.inter_subset_left ((Set.toFinite {0, T}).measure_zero _)
      rw [this, zero_mul]
  have hγnull : (γ ω).restrict S (Set.Ioo 0 T ×ˢ Set.univ)ᶜ = 0 := by
    obtain ⟨c, hdom⟩ := hF.dom
    refine le_antisymm ((hdom _).trans ?_) zero_le
    rw [Measure.smul_apply, hnull, smul_zero]
  change (γ ω).restrict S = ν
  refine hdet _ ν inferInstance inferInstance hγnull
    (withDensity_absolutelyContinuous _ _ hnull) fun i => ?_
  rw [hk i, hν, integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [ENNReal.toReal_ofReal (hg0 q), smul_eq_mul]
  exact mul_comm _ _

end D4
