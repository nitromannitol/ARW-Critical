-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Pairings of lattice fields with tests: for the finite-dimensional convergence (l.1506-1524).
-/
import D4.Construction
import Sandpile.Support.ContCell
import Sandpile.Support.LinStationary

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- A test pairing is a finite linear functional of the lattice field. -/
theorem Pairing_sum (R : ℝ) {φ : E4 → ℝ} (hφ : IsTestFn Set.univ φ) :
    ∃ (s : Finset Z4) (c : Z4 → ℝ), ∀ f : Z4 → ℝ,
      latticePairing R f φ = ∑ x ∈ s, f x * c x := by
  have hb : Bornology.IsBounded (tsupport φ) := IsCompact.isBounded hφ.2.1
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-⌈|R| * M⌉) ⌈|R| * M⌉,
    Sandpile.Support.cellMass R φ, fun f => ?_⟩
  refine Sandpile.Support.latticePairing_eq_sum R f φ
    (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1) _ fun z hz => ?_
  have hzM : ‖z‖ ≤ M := hM z (subset_tsupport φ hz)
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h1 : |R * z i| ≤ |R| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le z i).trans hzM) (abs_nonneg R)
  have h2 := abs_le.1 h1
  constructor
  · rw [Int.le_floor, Int.cast_neg]
    exact (neg_le_neg (Int.le_ceil _)).trans h2.1
  · exact (Int.floor_mono h2.2).trans (Int.floor_le_ceil _)

theorem Pairing_const (R d : ℝ) (φ : E4 → ℝ) :
    latticePairing R (fun _ : Z4 => d) φ = d * ∫ x, φ x := by
  unfold latticePairing embed
  exact integral_const_mul d φ

theorem Pairing_meas {Ω : Type} [MeasurableSpace Ω] (R : ℝ) {φ : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) (f : Ω → Z4 → ℝ) (hf : ∀ x, Measurable fun ω => f ω x) :
    Measurable fun ω => latticePairing R (f ω) φ := by
  obtain ⟨s, c, h⟩ := Pairing_sum R hφ
  simp only [h]
  exact Finset.measurable_sum s fun x _ => (hf x).mul_const (c x)

/-- The splitting of the centred odometer (l.1506-1513). -/
theorem Pairing_split (R a mstar mn : ℝ) {φ : E4 → ℝ} (hφ : IsTestFn Set.univ φ)
    (S H G : Z4 → ℝ) :
    latticePairing R (fun x => a * (S x - (H x + G x)) - a * mstar) φ =
      a * (latticePairing R (fun x => S x - mn) φ - latticePairing R H φ -
        latticePairing R G φ - (mstar - mn) * ∫ x, φ x) := by
  obtain ⟨s, c, h⟩ := Pairing_sum R hφ
  rw [← Pairing_const R (mstar - mn) φ]
  simp only [h, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The pairing of the lattice pinned field converges to that of `F` (l.1508). -/
theorem Pairing_pinned {Ω : Type} (Nk : ℕ → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (F : E4 → Ω → ℝ)
    (ω : Ω) (hF : Continuous fun x => F x ω)
    (hunif : ∀ R : ℝ, TendstoUniformlyOn (fun k x => Fl k (cell (Nk k) x) ω)
      (fun x => F x ω) atTop (Metric.closedBall 0 R))
    {φ : E4 → ℝ} (hφ : IsTestFn Set.univ φ) :
    Tendsto (fun k => latticePairing (Nk k) (fun x => Fl k x ω) φ) atTop
      (𝓝 (∫ x, F x ω * φ x)) := by
  have hb : Bornology.IsBounded (tsupport φ) := IsCompact.isBounded hφ.2.1
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have hball : ∀ z, φ z ≠ 0 → z ∈ Metric.closedBall (0 : E4) M := fun z hz => by
    rw [mem_closedBall_zero_iff]
    exact hM z (subset_tsupport φ hz)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) M).exists_bound_of_continuousOn
    hF.continuousOn
  have hcell : ∀ N : ℝ, Measurable fun z : E4 => cell N z := fun N =>
    measurable_pi_iff.2 fun i => Sandpile.Support.measurable_coord N i
  change Tendsto (fun k => ∫ z : E4, Fl k (cell (Nk k) z) ω * φ z) atTop (𝓝 _)
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (|C| + 1) * |φ z|)
    (Eventually.of_forall fun k => ?_) ?_ ?_ (Eventually.of_forall fun z => ?_)
  · exact (((measurable_of_countable fun x => Fl k x ω).comp (hcell (Nk k))).mul
      hφ.1.continuous.measurable).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hunif M) 1 one_pos] with k hk
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_eq_abs (φ z)]
    by_cases hz : φ z = 0
    · simp [hz]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := hk z (hball z hz)
    rw [dist_comm, dist_eq_norm] at h1
    have h2 : ‖F z ω‖ ≤ |C| := (hC z (hball z hz)).trans (le_abs_self C)
    have h3 := norm_le_norm_add_norm_sub' (Fl k (cell (Nk k) z) ω) (F z ω)
    linarith
  · exact ((hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).abs).const_mul _
  · by_cases hz : φ z = 0
    · simp [hz]
    exact ((hunif M).tendsto_at (hball z hz)).mul_const _

/-- Finitely many convergences in measure hold together. -/
theorem Pairing_joint {Ω J : Type} [MeasurableSpace Ω] [Fintype J] {P : Measure Ω}
    (f : J → ℕ → Ω → ℝ) (a : J → Ω → ℝ) (h : ∀ j, TendstoInMeasure P (f j) atTop (a j)) :
    TendstoInMeasure P (fun k ω j => f j k ω) atTop (fun ω j => a j ω) := by
  intro ε hε
  have h1 : Tendsto (fun k => ∑ j, P {ω | ε ≤ edist (f j k ω) (a j ω)}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ => h j ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun k => ?_
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le P _)
  intro ω hω
  rw [Set.mem_ofPred_eq, edist_pi_def] at hω
  obtain ⟨j, -, hj⟩ := (Finset.le_sup_iff (show ⊥ < ε from hε)).1 hω
  exact Set.mem_iUnion.2 ⟨j, hj⟩

/-- A test of `c_0 + W(T)`, centred, is the test of `W(T) - E W(T)` (l.1519-1522). -/
theorem Pairing_centred {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    (W : Ω → E4 → ℝ) (c0 Wbar : ℝ) (hW : ∀ᵐ x : E4, ∫ ω, W ω x ∂P = Wbar)
    {φ : E4 → ℝ} (hφ : IsTestFn Set.univ φ)
    (hL : MemLp (fun q : Ω × E4 => W q.1 q.2) 1 (P.prod (volume.restrict (tsupport φ)))) :
    ∀ᵐ ω ∂P, (∫ x, (c0 + W ω x) * φ x) - (c0 + Wbar) * ∫ x, φ x =
      ∫ x, (W ω x - ∫ ω', W ω' x ∂P) * φ x := by
  have hfin : IsFiniteMeasure (volume.restrict (tsupport φ)) :=
    isFiniteMeasure_restrict.2 (IsCompact.measure_lt_top (μ := volume) hφ.2.1).ne
  have hφi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  obtain ⟨B, hB⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  filter_upwards [(memLp_one_iff_integrable.1 hL).prod_right_ae] with ω hω
  have hsupp : Function.support (fun x => W ω x * φ x) ⊆ tsupport φ := fun x hx =>
    subset_tsupport φ (right_ne_zero_of_mul hx)
  have h1 : Integrable fun x => W ω x * φ x :=
    (integrableOn_iff_integrable_of_support_subset hsupp).1
      (hω.mul_bdd hφ.1.continuous.aestronglyMeasurable.restrict (Eventually.of_forall hB))
  have h2 : (fun x => (W ω x - ∫ ω', W ω' x ∂P) * φ x) =ᵐ[volume]
      fun x => (c0 + W ω x) * φ x - (c0 + Wbar) * φ x := by
    filter_upwards [hW] with x hx
    rw [hx]
    ring
  have h3 : Integrable fun x => (c0 + W ω x) * φ x := by
    simp only [add_mul]
    exact (hφi.const_mul c0).add h1
  rw [integral_congr_ae h2, integral_sub h3 (hφi.const_mul _), integral_const_mul]

end D4
