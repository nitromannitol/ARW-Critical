/-
The tests of mass one on small balls: divided by `√(2 log(1/ε))` they converge in law to
`N(0, 4ν²/π²)`, and the variances converge.
-/
import D4.Stage3.Pieces
import D4.Stage3.Proofs.PT2_gauss
import D4.Stage2.All2

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- A constant that is subtracted from `W(T)` comes out of the pairing with a test of mass one. -/
private lemma SH3_shrink_centre {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ)
    (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4) (v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞)
    (W : ℝ → Ω → E4 → ℝ) (hc : IsConstruction P X F Xlim D v W) (T : ℝ) (hT : 0 < T)
    (Wbar : ℝ) (hW : ∀ᵐ x : E4, ∫ ω, W T ω x ∂P = Wbar) (ψ : E4 → ℝ)
    (hψ : IsTestFn Set.univ ψ) (h1 : ∫ x, ψ x = 1) :
    ∀ᵐ ω ∂P, ∫ x, (W T ω x - ∫ ω', W T ω' x ∂P) * ψ x = (∫ x, W T ω x * ψ x) - Wbar := by
  set K : Set E4 := tsupport ψ with hKdef
  have hK : IsCompact K := hψ.2.1
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨wA, hlim, -⟩ := hc.limits T hT
  have hWi : Integrable (fun q : Ω × E4 => W T q.1 q.2) (P.prod (volume.restrict K)) :=
    memLp_one_iff_integrable.1 (hlim K hK).2.2.1
  have hψi : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
  obtain ⟨C, hC⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
  filter_upwards [hWi.prod_right_ae] with ω hω
  have hWψ : Integrable (fun x => W T ω x * ψ x) := by
    have h2 : IntegrableOn (fun x => W T ω x * ψ x) K :=
      hω.mul_bdd (c := C) hψ.1.continuous.aestronglyMeasurable (ae_of_all _ hC)
    exact h2.integrable_of_forall_notMem_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have h3 : (fun x => (W T ω x - ∫ ω', W T ω' x ∂P) * ψ x) =ᵐ[volume]
      fun x => W T ω x * ψ x - Wbar * ψ x := by
    filter_upwards [hW] with x hx
    rw [hx, sub_mul]
  rw [integral_congr_ae h3, integral_sub hWψ (hψi.const_mul _), integral_const_mul, h1, mul_one]

theorem SH3_shrink_holds : SH3_shrink := by
  intro h0 hsv hmeso hpin χ hχ Ω _ P _ X F hin Xlim D v W hcon ν hν T hT x φ hφ hφ1 ε hε hε0
  have hstar : 0 < nuStar := by unfold nuStar; positivity
  set c : ℝ := ν / nuStar with hc
  set ψ : ℕ → E4 → ℝ := fun k => shrink (ε k) x φ with hψdef
  have hψ : ∀ k, IsTestFn Set.univ (ψ k) := fun k => isTestFn_shrink hφ (hε k) x
  have hψ1 : ∀ k, ∫ z, ψ k z = 1 := fun k => (integral_shrink φ (hε k) x).trans hφ1
  set L : ℕ → ℝ := fun k => Real.log (1 / ε k) with hLdef
  have hL : Tendsto L atTop atTop := by
    have h1 : Tendsto ε atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε0 (Eventually.of_forall hε)
    refine (Real.tendsto_log_atTop.comp h1.inv_tendsto_nhdsGT_zero).congr fun k => ?_
    simp only [Function.comp_apply, Pi.inv_apply, hLdef, one_div]
  have hle : ∀ᶠ k in atTop, ε k ≤ 1 := by
    filter_upwards [hε0.eventually_lt_const one_pos] with k hk using hk.le
  set U : ℕ → Ω → ℝ := fun k => limitField ν P F Xlim W T (ψ k) with hUdef
  set G : ℕ → Ω → ℝ := fun k ω => -c * Xlim (ψ k) ω with hGdef
  obtain ⟨Wn, hWn⟩ := NoiseExists_proved χ hχ Ω P X F hin Xlim D v W hcon
  have hUL : ∀ k, MemLp (U k) 2 P := fun k =>
    (CoupledL2_proved χ hχ Ω P X F hin Xlim D v W hcon Wn hWn ν hν T hT (ψ k) (hψ k)).1
  have hXm : ∀ k, AEMeasurable (Xlim (ψ k)) P := fun k =>
    (hcon.scaleLimit (ψ k) (hψ k)).1.aestronglyMeasurable.aemeasurable
  -- the Gaussian part
  obtain ⟨C1, hC1⟩ := hsv χ hχ φ hφ hφ1
  have hVex : ∀ k, ∃ V : ℝ, ε k ≤ 1 →
      0 ≤ V ∧ P.map (Xlim (ψ k)) = gaussianReal 0 V.toNNReal ∧ |V - L k| ≤ C1 := by
    intro k
    by_cases hk : ε k ≤ 1
    · obtain ⟨V, hV⟩ := hC1 Ω P X F hin Xlim hcon.scaleLimit x (ε k) (hε k) hk
      exact ⟨V, fun _ => hV⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose V hV using hVex
  set s : ℕ → ℝ := fun k => c ^ 2 * max (V k) 0 with hsdef
  have hs : ∀ᶠ k in atTop, 0 ≤ s k ∧ P.map (G k) = gaussianReal 0 (s k).toNNReal := by
    filter_upwards [hle] with k hk
    have h2 := PT2_gauss_law (hXm k) (-c) (V k) (hV k hk).2.1
    rw [neg_sq] at h2
    refine ⟨mul_nonneg (sq_nonneg _) (le_max_right _ _), ?_⟩
    simp only [hsdef, max_eq_left (hV k hk).1]
    exact h2
  -- the remainder
  obtain ⟨Wbar, hWbar⟩ := Q3_mean_proved χ hχ Ω P X F hin Xlim D v W hcon T hT
  obtain ⟨CW, hCW⟩ := hmeso χ hχ Ω P X F hin Xlim D v W hcon T hT φ hφ x
  obtain ⟨CF, hCF⟩ := hpin χ hχ φ hφ x
  have hrem : ∀ᶠ k in atTop, MemLp (fun ω => U k ω - G k ω) 2 P ∧
      ∫ ω, (U k ω - G k ω) ^ 2 ∂P ≤ c ^ 2 * (3 * (CW + Wbar ^ 2 + CF)) := by
    filter_upwards [hle] with k hk
    obtain ⟨hA, hAi⟩ := hCW (ε k) (hε k) hk
    obtain ⟨hB, hBi⟩ := hCF Ω P F hin.pinned (ε k) (hε k) hk
    set A : Ω → ℝ := fun ω => ∫ z, W T ω z * ψ k z with hAdef
    set B : Ω → ℝ := fun ω => ∫ z, F z ω * ψ k z with hBdef
    change MemLp A 2 P at hA
    change ∫ ω, A ω ^ 2 ∂P ≤ CW at hAi
    change MemLp B 2 P at hB
    change ∫ ω, B ω ^ 2 ∂P ≤ CF at hBi
    have hae : (fun ω => U k ω - G k ω) =ᵐ[P] fun ω => c * (A ω - Wbar - B ω) := by
      filter_upwards [SH3_shrink_centre P X F Xlim D v W hcon T hT Wbar hWbar (ψ k) (hψ k)
        (hψ1 k)] with ω hω
      simp only [hUdef, hGdef, hAdef, hBdef, limitField, limitPairing, hω, ← hc]
      ring
    have hmem : MemLp (fun ω => A ω - Wbar - B ω) 2 P := (hA.sub (memLp_const Wbar)).sub hB
    refine ⟨(hmem.const_mul c).ae_eq hae.symm, ?_⟩
    have h1 : ∫ ω, (U k ω - G k ω) ^ 2 ∂P = c ^ 2 * ∫ ω, (A ω - Wbar - B ω) ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω hω
      rw [hω, mul_pow]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
    have h3 : ∫ ω, (A ω - Wbar - B ω) ^ 2 ∂P ≤
        ∫ ω, (3 * A ω ^ 2 + 3 * Wbar ^ 2 + 3 * B ω ^ 2) ∂P := by
      refine integral_mono hmem.integrable_sq (((hA.integrable_sq.const_mul 3).add
        (integrable_const _)).add (hB.integrable_sq.const_mul 3)) fun ω => ?_
      nlinarith [sq_nonneg (A ω + Wbar), sq_nonneg (A ω + B ω), sq_nonneg (Wbar - B ω)]
    have h4 : Integrable (fun ω => 3 * A ω ^ 2 + 3 * Wbar ^ 2) P :=
      (hA.integrable_sq.const_mul 3).add (integrable_const _)
    rw [integral_add h4 (hB.integrable_sq.const_mul 3),
      integral_add (hA.integrable_sq.const_mul 3) (integrable_const _), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul] at h3
    rw [integral_const_mul 3 (fun ω => B ω ^ 2)] at h3
    linarith
  -- the normalisation
  have ha : Tendsto (fun k => 2 * L k) atTop atTop := hL.const_mul_atTop two_pos
  have hval : c ^ 2 * (1 / 2) = 4 * ν ^ 2 / Real.pi ^ 2 := by
    have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have h9 : Real.sqrt 8 ≠ 0 := by positivity
    rw [hc, nuStar, div_pow, div_pow, h8]
    field_simp
    ring
  have hsa : Tendsto (fun k => s k / (2 * L k)) atTop (𝓝 (4 * ν ^ 2 / Real.pi ^ 2)) := by
    have h1 : Tendsto (fun k => (V k - L k) / L k) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun k => C1 / L k) ?_ (tendsto_const_nhds.div_atTop hL)
      filter_upwards [hle, hL.eventually_gt_atTop 0] with k hk hk0
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hk0]
      exact div_le_div_of_nonneg_right (hV k hk).2.2 hk0.le
    have h2 := (h1.add_const 1).const_mul (c ^ 2 * (1 / 2))
    rw [zero_add, mul_one, hval] at h2
    refine h2.congr' ?_
    filter_upwards [hle, hL.eventually_gt_atTop 0] with k hk hk0
    simp only [hsdef, max_eq_left (hV k hk).1]
    rw [← hval]
    field_simp
    ring
  exact h0 (fun _ => Ω) (fun _ => P) U G s (fun k => 2 * L k) (4 * ν ^ 2 / Real.pi ^ 2)
    (c ^ 2 * (3 * (CW + Wbar ^ 2 + CF))) (fun k => (hUL k).aestronglyMeasurable.aemeasurable)
    (fun k => (hXm k).const_mul _) hs hrem ha (by positivity) hsa

end D4
