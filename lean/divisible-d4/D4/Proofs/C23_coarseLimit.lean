-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The conditional mean of the block measure converges to the measure at the scale
`k` (l.1086-1099).

The conditional charge is replaced by the collapsed one (C13) and then by the
limit of eq:conditional (C18).  The sum that is left is a weighted Riemann sum on
each residue class modulo `M`, written as an integral of a step function on a
translated grid of mesh `M/N`.  The weights are bounded by a constant, they
converge where the coarse paths converge, except on the level set
`{max_{s ≤ k} (X_s - 2s) = b}`, which is null by Fubini.  The tags average to
`J_{M,L}` (C15), and `L → ∞` along the age family of C27.

Uses: C13_collapse, C18_conditional, C27_ageFamily, S07_kappa, S08_variance,
C02_bounds, C15_scalar.
-/
import D4.Pieces.Charge
import D4.Pieces.Scales
import D4.Pieces.Heat
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

namespace C23

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Measurability and bounds for the charges -/

private lemma measurableSet_below {n b : ℝ} (hn : 0 ≤ n) (g : ℝ → Z4 → Ω → ℝ) (y : Z4)
    (hm : ∀ s, Measurable (g s y)) (hc : ∀ ω, Continuous fun s => g s y ω) :
    MeasurableSet {ω | Below n b g ω y} := by
  have : Nonempty (Set.Icc (0 : ℝ) n) := ⟨⟨0, le_rfl, hn⟩⟩
  set u := TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) n) with hu
  have h1 : {ω | Below n b g ω y} =
      ⋂ k : ℕ, {ω | g (u k) y ω - slope n * (u k : ℝ) ≤ b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h k => h _ (u k).2, fun h s hs => ?_⟩
    have h2 : IsClosed {t : Set.Icc (0 : ℝ) n | g t y ω - slope n * (t : ℝ) ≤ b} :=
      isClosed_le (((hc ω).comp continuous_subtype_val).sub
        (continuous_const.mul continuous_subtype_val)) continuous_const
    exact (TopologicalSpace.denseRange_denseSeq (Set.Icc (0 : ℝ) n)).induction_on
      (p := fun t : Set.Icc (0 : ℝ) n => g t y ω - slope n * (t : ℝ) ≤ b) ⟨s, hs⟩ h2 h
  rw [h1]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le ((hm _).sub measurable_const) measurable_const

private lemma measurable_payoff {n b d : ℝ} (hn : 0 ≤ n) (g : ℝ → Z4 → Ω → ℝ)
    (hm : ∀ s y, Measurable (g s y)) (hc : ∀ y ω, Continuous fun s => g s y ω) :
    Measurable fun ω => payoff n b d g ω := by
  refine Measurable.of_eval fun y => ?_
  unfold payoff
  exact Measurable.ite (measurableSet_below hn g y (hm · y) (hc y))
    ((((hm n y).sub measurable_const).add measurable_const).max measurable_const)
    measurable_const

omit [MeasurableSpace Ω] in
private lemma payoff_le {n b d : ℝ} (hn : 0 ≤ n) (g : ℝ → Z4 → Ω → ℝ) (ω : Ω) (y : Z4) :
    payoff n b d g ω y ≤ max (b + d) 0 := by
  unfold payoff
  split_ifs with h
  · rcases hn.lt_or_eq with hn' | hn'
    · have h1 := h n ⟨hn, le_rfl⟩
      have h2 : slope n * n = mlat n := by rw [slope]; field_simp
      exact max_le_max (by linarith) le_rfl
    · have h1 := h n ⟨hn, le_rfl⟩
      have h2 : mlat n = 0 := by rw [← hn']; simp [mlat]
      rw [← hn'] at h1 h2 ⊢
      simp only [mul_zero, sub_zero] at h1
      exact max_le_max (by rw [h2]; linarith) le_rfl
  · exact le_max_right _ _

private lemma mem_cubeOf {M : ℕ} (hM : 1 ≤ M) (x : Z4) : x ∈ cubeOf M x := by
  have hM0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
  have h1 := Int.mul_ediv_add_emod (x i) (M : ℤ)
  have h2 := Int.emod_nonneg (x i) hM0.ne'
  have h3 := Int.emod_lt_of_pos (x i) hM0
  dsimp only
  constructor <;> omega

private lemma integrable_charge (h7 : C02_bounds) {P : Measure Ω} [IsFiniteMeasure P]
    {n b d : ℝ} (hn : 0 ≤ n) {M : ℕ} (hM : 1 ≤ M) (x : Z4) (g : ℝ → Z4 → Ω → ℝ)
    (hm : ∀ s y, Measurable (g s y)) (hc : ∀ y ω, Continuous fun s => g s y ω) :
    Integrable (fun ω => charge (cubeOf M x) (payoff n b d g ω) x) P := by
  have h1 : Measurable fun ω => charge (cubeOf M x) (payoff n b d g ω) x :=
    (measurable_pi_apply x).comp ((h7 (cubeOf M x)).2.2.comp (measurable_payoff hn g hm hc))
  refine Integrable.of_bound h1.aestronglyMeasurable (max (b + d) 0)
    (Eventually.of_forall fun ω => ?_)
  obtain ⟨h2, h3⟩ := (h7 (cubeOf M x)).1 (payoff n b d g ω) x (mem_cubeOf hM x)
  rw [Real.norm_eq_abs, abs_of_nonneg h2]
  exact h3.trans (max_le (payoff_le hn g ω x) (le_max_right _ _))

/-! ### The translated grids -/

/-- The site of the residue class of `r` in the grid cell of `y`. -/
noncomputable def xi (N : ℝ) (M : ℕ) (r : Z4) (y : E4) : Z4 :=
  fun i => (M : ℤ) * ⌊N * y i / M⌋ + r i

private lemma measurable_xi (N : ℝ) (M : ℕ) (r : Z4) : Measurable (xi N M r) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun y : E4 => y i :=
    ((measurable_pi_apply i).comp (PiLp.volume_preserving_ofLp (Fin 4)).measurable :)
  exact (((h1.const_mul N).div_const (M : ℝ)).floor.const_mul (M : ℤ)).add_const (r i)

private lemma vol_cell {N : ℝ} (hN : 0 < N) {M : ℕ} (hM : 1 ≤ M) (c : Z4) :
    volume {y : E4 | ∀ i, ⌊N * y i / M⌋ = c i} = ENNReal.ofReal (((M : ℝ) / N) ^ 4) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hset : {y : E4 | ∀ i, ⌊N * y i / M⌋ = c i} = (WithLp.ofLp : E4 → Fin 4 → ℝ) ⁻¹'
      (Set.univ.pi fun i => Set.Ico ((c i : ℝ) * M / N) (((c i : ℝ) + 1) * M / N)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico,
      Int.floor_eq_iff]
    refine forall_congr' fun i => ?_
    rw [div_le_iff₀ hN, lt_div_iff₀ hN, le_div_iff₀ hM0, div_lt_iff₀ hM0, mul_comm (y i) N]
  have h1 : MeasurableSet (Set.univ.pi fun i : Fin 4 =>
      Set.Ico ((c i : ℝ) * M / N) (((c i : ℝ) + 1) * M / N)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage h1.nullMeasurableSet,
    Real.volume_pi_Ico]
  have h2 : ∀ i : Fin 4, ((c i : ℝ) + 1) * M / N - (c i : ℝ) * M / N = M / N := fun i => by
    ring
  simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

private lemma xi_eq_iff {N : ℝ} {M : ℕ} (hM : 1 ≤ M) {r : Z4} (hr : r ∈ cube M 0)
    (x : Z4) (y : E4) :
    xi N M r y = x ↔ (∀ i, ⌊N * y i / M⌋ = x i / (M : ℤ)) ∧ r = fun i => x i % (M : ℤ) := by
  have hM0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hr' : ∀ i, 0 ≤ r i ∧ r i < M := by
    intro i
    have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hr i)
    simpa using this
  constructor
  · intro h
    have h1 : ∀ i, (M : ℤ) * ⌊N * y i / M⌋ + r i = x i := fun i => congrFun h i
    have h2 : ∀ i, x i / (M : ℤ) = ⌊N * y i / M⌋ ∧ x i % (M : ℤ) = r i := fun i => by
      refine (Int.ediv_emod_unique hM0).2 ⟨?_, (hr' i).1, (hr' i).2⟩
      rw [add_comm]
      exact h1 i
    exact ⟨fun i => (h2 i).1.symm, funext fun i => (h2 i).2.symm⟩
  · rintro ⟨h1, h2⟩
    funext i
    have h3 : r i = x i % (M : ℤ) := congrFun h2 i
    rw [xi, h1 i, h3]
    exact Int.mul_ediv_add_emod (x i) (M : ℤ)

private lemma card_cube0 (M : ℕ) : (cube M 0).card = M ^ 4 := by
  simp [cube, Fintype.card_piFinset, Int.card_Ico]

private lemma emod_xi {N : ℝ} {M : ℕ} {r : Z4} (hr : r ∈ cube M 0) (y : E4) :
    (fun i => xi N M r y i % (M : ℤ)) = r := by
  funext i
  have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hr i)
  simp only [Pi.zero_apply, mul_zero, zero_add] at this
  rw [xi, Int.mul_add_emod_self_left]
  exact Int.emod_eq_of_lt this.1 this.2

/-- A finitely supported function read on a translated grid. -/
private lemma grid_eq {N : ℝ} {M : ℕ} (hM : 1 ≤ M) {r : Z4} (hr : r ∈ cube M 0)
    (S : Finset Z4) (F : Z4 → ℝ) (hF : ∀ x ∉ S, F x = 0) (y : E4) :
    F (xi N M r y) = ∑ x ∈ S,
      {y : E4 | ∀ i, ⌊N * y i / M⌋ = x i / (M : ℤ)}.indicator
        (fun _ => if r = (fun i => x i % (M : ℤ)) then F x else 0) y := by
  classical
  have h1 : ∀ x, {y : E4 | ∀ i, ⌊N * y i / M⌋ = x i / (M : ℤ)}.indicator
      (fun _ => if r = (fun i => x i % (M : ℤ)) then F x else 0) y =
      if xi N M r y = x then F x else 0 := by
    intro x
    rw [Set.indicator_apply]
    by_cases hP : ∀ i, ⌊N * y i / M⌋ = x i / (M : ℤ)
    · by_cases hQ : r = fun i => x i % (M : ℤ)
      · rw [ite_eq_left (show y ∈ {y : E4 | ∀ i, ⌊N * y i / M⌋ = x i / (M : ℤ)} from hP),
          ite_eq_left hQ, ite_eq_left ((xi_eq_iff hM hr x y).2 ⟨hP, hQ⟩)]
      · rw [ite_eq_left (show y ∈ {y : E4 | ∀ i, ⌊N * y i / M⌋ = x i / (M : ℤ)} from hP),
          ite_eq_right hQ, ite_eq_right (fun h => hQ ((xi_eq_iff hM hr x y).1 h).2)]
    · rw [ite_eq_right (show y ∉ {y : E4 | ∀ i, ⌊N * y i / M⌋ = x i / (M : ℤ)} from hP),
        ite_eq_right (fun h => hP ((xi_eq_iff hM hr x y).1 h).1)]
  simp only [h1, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact hF _ h

private lemma integrable_cell {N : ℝ} (hN : 0 < N) {M : ℕ} (hM : 1 ≤ M) (c : Z4) (a : ℝ) :
    Integrable ({y : E4 | ∀ i, ⌊N * y i / M⌋ = c i}.indicator fun _ => a) volume := by
  have hm : MeasurableSet {y : E4 | ∀ i, ⌊N * y i / M⌋ = c i} := by
    have h1 : ∀ i : Fin 4, Measurable fun y : E4 => ⌊N * y i / M⌋ := fun i => by
      have h2 : Measurable fun y : E4 => y i :=
        ((measurable_pi_apply i).comp (PiLp.volume_preserving_ofLp (Fin 4)).measurable :)
      exact ((h2.const_mul N).div_const (M : ℝ)).floor
    have e : {y : E4 | ∀ i, ⌊N * y i / M⌋ = c i} = ⋂ i, {y : E4 | ⌊N * y i / M⌋ = c i} := by
      ext; simp
    rw [e]
    exact MeasurableSet.iInter fun i => h1 i (measurableSet_singleton _)
  rw [integrable_indicator_iff hm]
  exact integrableOn_const (by rw [vol_cell hN hM]; exact ENNReal.ofReal_ne_top)

private lemma integrable_grid {N : ℝ} (hN : 0 < N) {M : ℕ} (hM : 1 ≤ M) {r : Z4}
    (hr : r ∈ cube M 0) (S : Finset Z4) (F : Z4 → ℝ) (hF : ∀ x ∉ S, F x = 0) :
    Integrable (fun y => F (xi N M r y)) volume := by
  rw [funext (grid_eq hM hr S F hF)]
  exact integrable_finsetSum _ fun x _ => integrable_cell hN hM _ _

/-- A sum over the lattice as the integrals over the `M^4` translated grids. -/
private lemma grid_sum {N : ℝ} (hN : 0 < N) {M : ℕ} (hM : 1 ≤ M) (S : Finset Z4)
    (F : Z4 → ℝ) (hF : ∀ x ∉ S, F x = 0) :
    ∑ r ∈ cube M 0, ∫ y : E4, F (xi N M r y) = ((M : ℝ) / N) ^ 4 * ∑ x ∈ S, F x := by
  have hM0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have h1 : ∀ r ∈ cube M 0, ∫ y : E4, F (xi N M r y) =
      ∑ x ∈ S, ((M : ℝ) / N) ^ 4 * (if r = (fun i => x i % (M : ℤ)) then F x else 0) := by
    intro r hr
    rw [integral_congr_ae (Eventually.of_forall (grid_eq hM hr S F hF)),
      integral_finsetSum _ fun x _ => integrable_cell hN hM _ _]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hm : MeasurableSet {y : E4 | ∀ i, ⌊N * y i / M⌋ = x i / (M : ℤ)} := by
      have h2 : ∀ i : Fin 4, Measurable fun y : E4 => ⌊N * y i / M⌋ := fun i => by
        have h3 : Measurable fun y : E4 => y i :=
          ((measurable_pi_apply i).comp (PiLp.volume_preserving_ofLp (Fin 4)).measurable :)
        exact ((h3.const_mul N).div_const (M : ℝ)).floor
      have e : {y : E4 | ∀ i, ⌊N * y i / M⌋ = x i / (M : ℤ)} =
          ⋂ i, {y : E4 | ⌊N * y i / M⌋ = x i / (M : ℤ)} := by
        ext; simp
      rw [e]
      exact MeasurableSet.iInter fun i => h2 i (measurableSet_singleton _)
    rw [integral_indicator_const _ hm, smul_eq_mul, measureReal_def,
      vol_cell hN hM (fun i => x i / (M : ℤ)), ENNReal.toReal_ofReal (by positivity)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq']
  have hmem : (fun i => x i % (M : ℤ)) ∈ cube M 0 := by
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
    simp only [Pi.zero_apply, mul_zero, zero_add]
    exact ⟨Int.emod_nonneg _ hM0.ne', Int.emod_lt_of_pos _ hM0⟩
  rw [ite_eq_left hmem]

/-! ### The path at one point: no atom of its barrier maximum -/

private lemma le_iSup_dense {T : ℝ} (_hT : 0 ≤ T) [Nonempty (Set.Icc (0 : ℝ) T)]
    {f : ℝ → ℝ} (hf : Continuous f) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    f s ≤ ⨆ n : ℕ, f (TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) T) n) := by
  have hbdd : BddAbove (Set.range fun n : ℕ =>
      f (TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) T) n)) := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hf).bddAbove.mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨_, (TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) T) n).2, rfl⟩
  have h2 : IsClosed {t : Set.Icc (0 : ℝ) T |
      f t ≤ ⨆ n : ℕ, f (TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) T) n)} :=
    isClosed_le (hf.comp continuous_subtype_val) continuous_const
  exact (TopologicalSpace.denseRange_denseSeq (Set.Icc (0 : ℝ) T)).induction_on
    (p := fun t : Set.Icc (0 : ℝ) T =>
      f t ≤ ⨆ n : ℕ, f (TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) T) n)) ⟨s, hs⟩ h2
    (fun n => le_ciSup hbdd n)

/-- The maximum of `f` on `[0, T]`, as a supremum over a dense sequence. -/
noncomputable def smax (T : ℝ) [Nonempty (Set.Icc (0 : ℝ) T)] (f : ℝ → ℝ) : ℝ :=
  ⨆ n : ℕ, f (TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) T) n)

private lemma smax_attained {T : ℝ} (hT : 0 ≤ T) [Nonempty (Set.Icc (0 : ℝ) T)]
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ s ∈ Set.Icc 0 T, f s = smax T f ∧ ∀ t ∈ Set.Icc 0 T, f t ≤ f s := by
  obtain ⟨s, hs, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMaxOn
    (Set.nonempty_Icc.2 hT) hf.continuousOn
  refine ⟨s, hs, le_antisymm (le_iSup_dense hT hf hs) ?_, fun t ht => hmax ht⟩
  exact ciSup_le fun n => hmax (TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) T) n).2

/-- A Brownian motion with drift `-2` does not have `b > 0` as its maximum on `[0, T]`
with positive probability. -/
private lemma no_atom {P : Measure Ω} [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ l, Measurable (B l)) (hc : ∀ ω, Continuous fun l => B l ω)
    (hg : IsGaussianProcess B P) (hcen : ∀ l, ∫ ω, B l ω ∂P = 0)
    (hcov : ∀ l l', ∫ ω, B l ω * B l' ω ∂P = ((min l l' : ℝ≥0) : ℝ))
    {T b : ℝ} (hT : 0 ≤ T) (hb : 0 < b) [Nonempty (Set.Icc (0 : ℝ) T)] :
    ∀ᵐ ω ∂P, smax T (fun s => B s.toNNReal ω - 2 * s) ≠ b := by
  have hf : ∀ ω, Continuous fun s : ℝ => B s.toNNReal ω - 2 * s := fun ω =>
    ((hc ω).comp continuous_real_toNNReal).sub (continuous_const.mul continuous_id)
  have hL2 : ∀ l, MemLp (B l) 2 P := fun l => (hg.hasGaussianLaw_eval l).memLp_two
  have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    have h1 : ∫ ω, B 0 ω * B 0 ω ∂P = 0 := by rw [hcov]; simp
    have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (B 0 ω))
      ((hL2 0).integrable_mul (hL2 0))).1 h1
    filter_upwards [h2] with ω hω
    exact mul_self_eq_zero.1 hω
  rcases hT.lt_or_eq with hT0 | hT0
  swap
  · filter_upwards [hB0] with ω hω h
    obtain ⟨s, hs, h1, -⟩ := smax_attained hT (hf ω)
    have hs0 : s = 0 := le_antisymm (hs.2.trans hT0.ge) hs.1
    rw [hs0] at h1
    simp only [Real.toNNReal_zero, hω, mul_zero, sub_zero] at h1
    linarith [h1.trans h]
  -- the maximum is not reached at time `ε` or later
  have hZ : ∀ ε : ℝ, 0 < ε → ε ≤ T → ∀ᵐ ω ∂P,
      smax T (fun s => B s.toNNReal ω - 2 * s) = b →
        ∃ s ∈ Set.Icc 0 ε, B s.toNNReal ω - 2 * s = b := by
    intro ε hε hεT
    have hne : Nonempty (Set.Icc (0 : ℝ) (T - ε)) := ⟨⟨0, le_rfl, by linarith⟩⟩
    set e : ℝ≥0 := ε.toNNReal with he
    have heε : (e : ℝ) = ε := Real.coe_toNNReal _ hε.le
    set U : Unit → Ω → ℝ := fun _ => B e with hU
    set V : ℝ≥0 → Ω → ℝ := fun u ω => B (e + u) ω - B e ω with hV
    have hUV : IsGaussianProcess (Sum.elim U V) P := by
      classical
      refine hg.of_isGaussianProcess fun t => ?_
      rcases t with t | u
      · exact ⟨{e},
          { toFun := fun x => x ⟨e, by simp⟩
            map_add' := by simp
            map_smul' := by simp }, fun ω => by simp [hU]⟩
      · exact ⟨{e + u, e},
          { toFun := fun x => x ⟨e + u, by simp⟩ - x ⟨e, by simp⟩
            map_add' := fun x y => by simp only [Pi.add_apply]; ring
            map_smul' := fun c x => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
          fun ω => by simp [hV]⟩
    have hVm : ∀ u, Measurable (V u) := fun u => (hm _).sub (hm _)
    have hind : IndepFun (fun ω s => U s ω) (fun ω u => V u ω) P := by
      refine IsGaussianProcess.indepFun_of_covariance_eq_zero hUV
        (fun _ => (hm _).aemeasurable) (fun u => (hVm u).aemeasurable) fun _ u => ?_
      have h1 : MemLp (V u) 2 P := (hL2 _).sub (hL2 _)
      change cov[B e, V u; P] = 0
      rw [covariance_eq_sub (hL2 e) h1]
      have h2 : ∫ ω, V u ω ∂P = 0 := by
        simp only [hV]
        rw [integral_sub ((hL2 _).integrable one_le_two) ((hL2 _).integrable one_le_two),
          hcen, hcen, sub_zero]
      have h3 : ∫ ω, (B e * V u) ω ∂P = 0 := by
        have h4 : (B e * V u) = fun ω => B e ω * B (e + u) ω - B e ω * B e ω := by
          funext ω
          simp only [Pi.mul_apply, hV]
          ring
        have h5 : Integrable (fun ω => B e ω * B (e + u) ω) P :=
          (hL2 e).integrable_mul (hL2 (e + u))
        have h6 : Integrable (fun ω => B e ω * B e ω) P := (hL2 e).integrable_mul (hL2 e)
        rw [h4, integral_sub h5 h6, hcov, hcov, min_eq_left (le_add_of_nonneg_right zero_le),
          min_self, sub_self]
      rw [h3, h2, mul_zero, sub_zero]
    set v := TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) (T - ε)) with hv
    set G : (ℝ≥0 → ℝ) → ℝ := fun w => ⨆ n : ℕ, (w (v n : ℝ).toNNReal - 2 * (v n : ℝ)) with hG
    have hGm : Measurable G := by
      refine Measurable.iSup fun n => ?_
      exact (measurable_pi_apply _).sub measurable_const
    set W : Ω → ℝ := fun ω => G (fun u => V u ω) with hW
    have hWm : Measurable W := hGm.comp (measurable_pi_iff.2 hVm)
    have hindW : IndepFun (B e) W P :=
      hind.comp (measurable_pi_apply ()) hGm
    have hlaw : P.map (B e) = gaussianReal 0 e := by
      have h1 := (hg.hasGaussianLaw_eval e).map_eq_gaussianReal
      have h2 : Var[B e; P] = (e : ℝ) := by
        rw [variance_of_integral_eq_zero (hm e).aemeasurable (hcen e)]
        have := hcov e e
        rw [min_self] at this
        rw [← this]
        exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
      rw [h1, hcen, h2, Real.toNNReal_coe]
    have he0 : e ≠ 0 := by
      intro h
      rw [h] at heε
      exact hε.ne' (heε.symm.trans (by simp))
    have hnull : ∀ᵐ ω ∂P, B e ω + W ω ≠ b + 2 * ε := by
      have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) he0
      have hs : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = b + 2 * ε} :=
        (measurable_fst.add measurable_snd) (measurableSet_singleton _)
      have h1 : P.map (fun ω => (B e ω, W ω)) {p : ℝ × ℝ | p.1 + p.2 = b + 2 * ε} = 0 := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map (hm e).aemeasurable hWm.aemeasurable).1 hindW,
          Measure.prod_apply_symm hs]
        refine (lintegral_congr fun w => ?_).trans lintegral_zero
        have h2 : (fun z : ℝ => (z, w)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = b + 2 * ε} =
            {b + 2 * ε - w} := by
          ext z
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor <;> intro h <;> linarith
        simp only [h2, hlaw, measure_singleton]
      rw [Measure.map_apply ((hm e).prodMk hWm) hs] at h1
      rw [ae_iff]
      refine measure_mono_null (fun ω hω => ?_) h1
      simpa using hω
    filter_upwards [hnull] with ω hω hmax
    set f : ℝ → ℝ := fun s => B s.toNNReal ω - 2 * s with hfdef
    obtain ⟨s, hs, h1, h2⟩ := smax_attained hT (hf ω)
    have h1' : f s = b := h1.trans hmax
    by_cases hsε : s ≤ ε
    · exact ⟨s, ⟨hs.1, hsε⟩, h1'⟩
    push Not at hsε
    refine absurd ?_ hω
    have hcont : Continuous fun u : ℝ => B (e + u.toNNReal) ω - B e ω - 2 * u :=
      (((hc ω).comp (continuous_const.add continuous_real_toNNReal)).sub
        continuous_const).sub (continuous_const.mul continuous_id)
    have hfu : ∀ u : ℝ, 0 ≤ u →
        B (e + u.toNNReal) ω - B e ω - 2 * u = f (ε + u) - (B e ω - 2 * ε) := by
      intro u hu
      have h3 : (ε + u).toNNReal = e + u.toNNReal := Real.toNNReal_add hε.le hu
      simp only [hfdef, h3]
      ring
    have hWs : W ω = smax (T - ε) (fun u => B (e + u.toNNReal) ω - B e ω - 2 * u) := rfl
    obtain ⟨u, hu, h4, h5⟩ := smax_attained (T := T - ε) (by linarith) hcont
    have h6 : W ω = b - (B e ω - 2 * ε) := by
      rw [hWs, ← h4]
      apply le_antisymm
      · change B (e + u.toNNReal) ω - B e ω - 2 * u ≤ _
        rw [hfu u hu.1]
        have h7 := h2 (ε + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have h8 : f (ε + u) ≤ b := h7.trans_eq h1'
        linarith
      · have h7 : B (e + (s - ε).toNNReal) ω - B e ω - 2 * (s - ε) ≤
            B (e + u.toNNReal) ω - B e ω - 2 * u :=
          h5 (s - ε) ⟨by linarith, by linarith [hs.2]⟩
        have h8 := hfu (s - ε) (by linarith)
        rw [show ε + (s - ε) = s by ring, h1'] at h8
        rw [h8] at h7
        exact h7
    linarith
  set εn : ℕ → ℝ := fun n => T / (n + 1) with hεn
  have hεpos : ∀ n, 0 < εn n := fun n => by positivity
  have hεle : ∀ n, εn n ≤ T := fun n =>
    div_le_self hT0.le (by linarith [n.cast_nonneg (α := ℝ)])
  have hall := ae_all_iff.2 fun n => hZ (εn n) (hεpos n) (hεle n)
  filter_upwards [hall, hB0] with ω hω h0 hmax
  choose s hs hsb using fun n => hω n hmax
  have hsT : Tendsto s atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hs n).1) (fun n => (hs n).2) ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
    rw [mul_zero] at this
    exact this.congr fun n => by simp only [hεn]; ring
  have h1 := ((hf ω).tendsto 0).comp hsT
  have h2 : (fun s : ℝ => B s.toNNReal ω - 2 * s) ∘ s = fun _ => b := funext hsb
  rw [h2] at h1
  have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
  simp only [Real.toNNReal_zero, h0, mul_zero, sub_zero] at h3
  linarith

/-! ### The weight -/

open scoped Classical in
/-- The weight of a path `p` on `[0, T]` below the line of slope `a`. -/
noncomputable def wt (a T b : ℝ) (p : ℝ → ℝ) : ℝ :=
  if ∀ s ∈ Set.Icc 0 T, p s - a * s ≤ b then
    (b + a * T - p T) * Real.exp (2 * p T - 2 * T) else 0

private lemma wt_nonneg {a T b : ℝ} (hT : 0 ≤ T) (p : ℝ → ℝ) : 0 ≤ wt a T b p := by
  unfold wt
  split_ifs with h
  · have := h T ⟨hT, le_rfl⟩
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  · exact le_rfl

private lemma wt_le {a a' T b : ℝ} (hT : 0 ≤ T) (ha : a ≤ a') (p : ℝ → ℝ) :
    wt a T b p ≤ Real.exp (2 * (b + a' * T) - 2 * T) := by
  unfold wt
  split_ifs with h
  · have h1 := h T ⟨hT, le_rfl⟩
    set v := b + a * T - p T with hv
    have h0 : 0 ≤ v := by rw [hv]; linarith
    have h2 : v ≤ Real.exp (2 * v) := by linarith [Real.add_one_le_exp (2 * v)]
    have h3 : 2 * p T - 2 * T = 2 * (b + a * T) - 2 * T - 2 * v := by rw [hv]; ring
    calc v * Real.exp (2 * p T - 2 * T)
        ≤ Real.exp (2 * v) * Real.exp (2 * p T - 2 * T) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (2 * (b + a * T) - 2 * T) := by
          rw [← Real.exp_add, h3]; congr 1; ring
      _ ≤ Real.exp (2 * (b + a' * T) - 2 * T) := by
          apply Real.exp_le_exp.2
          have := mul_le_mul_of_nonneg_right ha hT
          linarith
  · exact (Real.exp_pos _).le

/-- The weights of uniformly convergent paths converge, unless the limit path touches
the line without crossing it. -/
private lemma tendsto_wt {T b : ℝ} (hT : 0 ≤ T) [Nonempty (Set.Icc (0 : ℝ) T)]
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 2)) {p : ℕ → ℝ → ℝ} {q : ℝ → ℝ}
    (hq : Continuous q)
    (hpq : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ s ∈ Set.Icc 0 T, |p j s - q s| ≤ ε)
    (hne : smax T (fun s => q s - 2 * s) ≠ b) :
    Tendsto (fun j => wt (a j) T b (p j)) atTop (𝓝 (wt 2 T b q)) := by
  have hf : Continuous fun s => q s - 2 * s := hq.sub (continuous_const.mul continuous_id)
  have hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ s ∈ Set.Icc 0 T,
      |(p j s - a j * s) - (q s - 2 * s)| ≤ ε := by
    intro ε hε
    have h1 : ∀ᶠ j in atTop, |a j - 2| * T ≤ ε / 2 := by
      have h2 : Tendsto (fun j => |a j - 2| * T) atTop (𝓝 0) := by
        have := ((ha.sub_const 2).abs).mul_const T
        simpa using this
      exact h2.eventually (eventually_le_nhds (by positivity))
    filter_upwards [hpq (ε / 2) (by positivity), h1] with j hj hj' s hs
    have h3 : |(a j - 2) * s| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)).trans hj'
    have h4 := hj s hs
    have e : (p j s - a j * s) - (q s - 2 * s) = (p j s - q s) - (a j - 2) * s := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  have hT' : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hpT : Tendsto (fun j => p j T) atTop (𝓝 (q T)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hpq (ε / 2) (by positivity)] with j hj
    rw [Real.dist_eq]
    exact (hj T hT').trans_lt (by linarith)
  have hval : Tendsto (fun j => (b + a j * T - p j T) * Real.exp (2 * p j T - 2 * T)) atTop
      (𝓝 ((b + 2 * T - q T) * Real.exp (2 * q T - 2 * T))) :=
    (((ha.mul_const T).const_add b).sub hpT).mul
      (((hpT.const_mul 2).sub_const (2 * T)).rexp)
  obtain ⟨s, hs, h1, h2⟩ := smax_attained hT hf
  have h1' : q s - 2 * s = smax T (fun s => q s - 2 * s) := h1
  rcases hne.lt_or_gt with h | h
  · have hgap : 0 < b - smax T (fun s => q s - 2 * s) := by linarith
    have hev : ∀ᶠ j in atTop, ∀ t ∈ Set.Icc 0 T, p j t - a j * t ≤ b := by
      filter_upwards [hclose _ hgap] with j hj t ht
      have h3 := (abs_le.1 (hj t ht)).2
      have h4 : q t - 2 * t ≤ smax T (fun s => q s - 2 * s) := (h2 t ht).trans_eq h1
      linarith
    have hq' : ∀ t ∈ Set.Icc 0 T, q t - 2 * t ≤ b := fun t ht =>
      ((h2 t ht).trans_eq h1).trans h.le
    have e : wt 2 T b q = (b + 2 * T - q T) * Real.exp (2 * q T - 2 * T) := by
      rw [wt, ite_eq_left hq']
    rw [e]
    refine hval.congr' ?_
    filter_upwards [hev] with j hj
    rw [wt, ite_eq_left hj]
  · have hgap : 0 < (smax T (fun s => q s - 2 * s) - b) / 2 := by linarith
    have hq' : ¬ ∀ t ∈ Set.Icc 0 T, q t - 2 * t ≤ b := by
      intro h3
      have := h3 s hs
      linarith
    have e : wt 2 T b q = 0 := by rw [wt, ite_eq_right hq']
    rw [e]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hclose _ hgap] with j hj
    rw [wt, ite_eq_right]
    intro h3
    have h4 := (abs_le.1 (hj s hs)).1
    have h5 := h3 s hs
    linarith

private lemma measurable_wt {α : Type*} [MeasurableSpace α] (a b : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (p : ℝ → α → ℝ) (hm : ∀ s, Measurable (p s)) (hc : ∀ x, Continuous fun s => p s x) :
    Measurable fun x => wt a T b (fun s => p s x) := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  have hset : MeasurableSet {x | ∀ s ∈ Set.Icc 0 T, p s x - a * s ≤ b} := by
    set u := TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) T) with hu
    have h1 : {x | ∀ s ∈ Set.Icc 0 T, p s x - a * s ≤ b} =
        ⋂ k : ℕ, {x | p (u k) x - a * (u k : ℝ) ≤ b} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h k => h _ (u k).2, fun h s hs => ?_⟩
      have h2 : IsClosed {t : Set.Icc (0 : ℝ) T | p t x - a * (t : ℝ) ≤ b} :=
        isClosed_le (((hc x).comp continuous_subtype_val).sub
          (continuous_const.mul continuous_subtype_val)) continuous_const
      exact (TopologicalSpace.denseRange_denseSeq (Set.Icc (0 : ℝ) T)).induction_on
        (p := fun t : Set.Icc (0 : ℝ) T => p t x - a * (t : ℝ) ≤ b) ⟨s, hs⟩ h2 h
    rw [h1]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le ((hm _).sub measurable_const) measurable_const
  unfold wt
  exact Measurable.ite hset
    ((measurable_const.sub (hm T)).mul
      (((hm T).const_mul 2).sub measurable_const).exp)
    measurable_const

/-! ### The slope -/

private lemma tendsto_slope : Tendsto slope atTop (𝓝 2) := by
  have h1 : Tendsto (fun n : ℝ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 := (h1.const_mul (3 / 4 : ℝ)).const_sub 2
  rw [mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  rw [slope, mlat, sub_div, mul_div_assoc, mul_div_assoc, div_self hn.ne']
  ring

private lemma norm_toE_sub_le {N : ℝ} (hN : 1 ≤ N) {M : ℕ} (hM : 1 ≤ M) {r : Z4}
    (hr : r ∈ cube M 0) (y : E4) :
    ‖N⁻¹ • toE (xi N M r y) - y‖ ≤ 2 * M / N := by
  have hN0 : 0 < N := by linarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ∀ i, |(N⁻¹ • toE (xi N M r y) - y) i| ≤ M / N := by
    intro i
    have hr' := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hr i)
    simp only [Pi.zero_apply, mul_zero, zero_add] at hr'
    have hr1 : (0 : ℝ) ≤ (r i : ℝ) := by exact_mod_cast hr'.1
    have hr2 : (r i : ℝ) ≤ M := by exact_mod_cast hr'.2.le
    have e : (N⁻¹ • toE (xi N M r y) - y) i =
        ((M : ℝ) * ⌊N * y i / M⌋ + r i - N * y i) / N := by
      have e1 : (N⁻¹ • toE (xi N M r y) - y) i =
          N⁻¹ * ((M : ℝ) * ⌊N * y i / M⌋ + r i) - y i := by
        simp [toE, xi]
      rw [e1]
      field_simp
      try ring
    have h2 := Int.floor_le (N * y i / M)
    have h3 := Int.lt_floor_add_one (N * y i / M)
    have h4 : (M : ℝ) * ⌊N * y i / M⌋ ≤ N * y i := by
      rw [mul_comm]; exact (le_div_iff₀ hM0).1 h2
    have h5 : N * y i < (M : ℝ) * ⌊N * y i / M⌋ + M := by
      have := (div_lt_iff₀ hM0).1 h3
      linarith
    rw [e, abs_div, abs_of_pos hN0]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  have h6 : ‖N⁻¹ • toE (xi N M r y) - y‖ ^ 2 ≤ (2 * M / N) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h7 : ∀ i, ‖(N⁻¹ • toE (xi N M r y) - y) i‖ ^ 2 ≤ (M / N) ^ 2 := fun i => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h1 i) 2
    refine (Finset.sum_le_sum fun i _ => h7 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h6

private lemma finite_sites {N : ℝ} (hN : 0 < N) (R : ℝ) :
    {x : Z4 | ‖N⁻¹ • toE x‖ ≤ R}.Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 =>
    Finset.Icc (-⌈N * R⌉) ⌈N * R⌉).finite_toSet.subset fun x hx => ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have h1 : ‖(N⁻¹ • toE x) i‖ ≤ R := (PiLp.norm_apply_le _ i).trans hx
  have h2 : (N⁻¹ • toE x) i = N⁻¹ * (x i : ℝ) := by simp [toE]
  rw [h2, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hN), inv_mul_le_iff₀ hN] at h1
  have h3 := abs_le.1 (h1.trans (Int.le_ceil _))
  exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩

end C23

open C23 in
theorem C23_coarseLimit_holds (h1 : C13_collapse) (h2 : C18_conditional) (h4 : C27_ageFamily)
    (h5 : S07_kappa) (h6 : S08_variance) (h7 : C02_bounds) (h8 : C15_scalar) :
    C23_coarseLimit := by
  intro χ hχ J Jlim hJ Ω _ P _ Nk h Fl X F Xlim hcpl b hb M hM d φ hφc hφs kn
  classical
  set k : ℝ := (kn : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hne : Nonempty (Set.Icc (0 : ℝ) k) := ⟨⟨0, le_rfl, hk0⟩⟩
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set n : ℕ → ℝ := fun j => Vsc χ (Nk j) with hn
  set a : ℕ → ℝ := fun j => slope (n j) with ha
  have hN0 : ∀ j, 0 < Nk j := fun j => by linarith [hcpl.one_le j]
  obtain ⟨-, hVmono, hV0, hVtop, -, htau, -⟩ := h6 χ hχ
  have hnT : Tendsto n atTop atTop := hVtop.comp hcpl.large
  have hn0 : ∀ j, 0 ≤ n j := fun j => by
    have := hVmono.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hN0 j).le) (hN0 j).le
    rw [hV0] at this
    exact this
  have haT : Tendsto a atTop (𝓝 2) := tendsto_slope.comp hnT
  have hhm : ∀ j s y, Measurable (h j s y) := fun j => (hcpl.lattice j).measurable_h
  have hhc : ∀ j y ω, Continuous fun s => h j s y ω := fun j => (hcpl.lattice j).continuous
  have hsc := hcpl.input.scale
  -- the test function
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ, ∀ z : E4, R0 < ‖z‖ → φ z = 0 := by
    obtain ⟨R0, hR0⟩ := hφs.isCompact.isBounded.subset_closedBall (0 : E4)
    refine ⟨R0, fun z hz => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    have := hR0 h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  obtain ⟨Cφ, hCφ⟩ := hφc.bounded_above_of_compact_support hφs
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  set R1 : ℝ := R0 + 2 * M with hR1
  have hfar : ∀ j, ∀ r ∈ cube M 0, ∀ y : E4, R1 < ‖y‖ →
      φ ((Nk j)⁻¹ • toE (xi (Nk j) M r y)) = 0 := by
    intro j r hr y hy
    apply hR0
    have h9 := norm_toE_sub_le (hcpl.one_le j) hM hr y
    have h10 : 2 * (M : ℝ) / Nk j ≤ 2 * M := div_le_self (by positivity) (hcpl.one_le j)
    have h11 := norm_sub_norm_le y ((Nk j)⁻¹ • toE (xi (Nk j) M r y))
    rw [norm_sub_rev] at h11
    linarith
  set S : ℕ → Finset Z4 := fun j => (finite_sites (hN0 j) R0).toFinset with hS
  have hSφ : ∀ j x, x ∉ S j → φ ((Nk j)⁻¹ • toE x) = 0 := by
    intro j x hx
    apply hR0
    simpa [hS] using hx
  -- the weights
  set G : ℕ → Z4 → Ω → ℝ := fun j x ω => wt (a j) k b (fun s => h j s x ω) with hG
  have hGm : ∀ j x, Measurable (G j x) := fun j x =>
    measurable_wt _ _ hk0 (fun s ω => h j s x ω) (fun s => hhm j s x) (hhc j x)
  -- the limit weight
  set g : Ω × E4 → ℝ := fun p => wt 2 k b (fun s => X s.toNNReal p.2 p.1) with hg
  have hXm : Measurable (Function.uncurry fun (q : ℝ≥0 × E4) (ω : Ω) => X q.1 q.2 ω) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => hsc.continuous ω)
      (fun q => hsc.measurable q.1 q.2)
  have hgm : Measurable g := by
    refine measurable_wt _ _ hk0 (fun s (p : Ω × E4) => X s.toNNReal p.2 p.1) (fun s => ?_)
      (fun p => ?_)
    · exact hXm.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
    · exact (hsc.continuous p.1).comp
        (continuous_real_toNNReal.prodMk continuous_const)
  -- the barrier maximum of the limit is not at the level
  have hnoatom : ∀ y : E4, ∀ᵐ ω ∂P, smax k (fun s => X s.toNNReal y ω - 2 * s) ≠ b := by
    intro y
    refine no_atom (fun l => X l y) (fun l => hsc.measurable l y)
      (fun ω => (hsc.continuous ω).comp (continuous_id.prodMk continuous_const))
      (hsc.gaussian.comp_right fun l => (l, y)) (fun l => hsc.centred l y) (fun l l' => ?_)
      hk0 hb0
    rw [hsc.covariance, sub_self]
    simp only [smul_zero, (h5 χ hχ).2.1, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
  have hprodne : ∀ᵐ p ∂(P.prod (volume : Measure E4)),
      smax k (fun s => X s.toNNReal p.2 p.1 - 2 * s) ≠ b := by
    have hmeas : Measurable fun p : Ω × E4 => smax k (fun s => X s.toNNReal p.2 p.1 - 2 * s) := by
      unfold smax
      refine Measurable.iSup fun m => ?_
      exact (hXm.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).sub
        measurable_const
    have hset : MeasurableSet {p : Ω × E4 |
        smax k (fun s => X s.toNNReal p.2 p.1 - 2 * s) ≠ b} :=
      (hmeas (measurableSet_singleton (b : ℝ))).compl
    refine (Measure.ae_prod_iff_ae_ae hset).2 ?_
    exact (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure E4))
      (p := fun ω y => smax k (fun s => X s.toNNReal y ω - 2 * s) ≠ b) hset).2
      (Eventually.of_forall hnoatom)
  -- convergence of the step functions
  set Hr : ℕ → Z4 → Ω × E4 → ℝ := fun j r p =>
    G j (xi (Nk j) M r p.2) p.1 * φ ((Nk j)⁻¹ • toE (xi (Nk j) M r p.2)) with hHr
  set H : Ω × E4 → ℝ := fun p => g p * φ p.2 with hH
  have hHm : ∀ j r, Measurable (Hr j r) := by
    intro j r
    have h9 : Measurable fun q : Z4 × Ω => G j q.1 q.2 :=
      measurable_from_prod_countable_right fun x => hGm j x
    refine (h9.comp (((measurable_xi _ _ _).comp measurable_snd).prodMk measurable_fst)).mul ?_
    have h10 : Measurable fun x : Z4 => φ ((Nk j)⁻¹ • toE x) := measurable_of_countable _
    exact h10.comp ((measurable_xi _ _ _).comp measurable_snd)
  set C0 : ℝ := Real.exp (2 * ((b : ℝ) + 3 * k) - 2 * k) with hC0
  have hC00 : 0 < C0 := Real.exp_pos _
  set dom : Ω × E4 → ℝ := fun p =>
    (Metric.closedBall (0 : E4) R1).indicator (fun _ => C0 * Cφ) p.2 with hdom
  have hdomi : Integrable dom (P.prod volume) := by
    have h9 : Integrable ((Metric.closedBall (0 : E4) R1).indicator fun _ => C0 * Cφ) volume := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact integrableOn_const measure_closedBall_lt_top.ne
    exact h9.comp_snd P
  have hbound : ∀ᶠ j in atTop, ∀ r ∈ cube M 0, ∀ p : Ω × E4, ‖Hr j r p‖ ≤ dom p := by
    filter_upwards [haT.eventually (eventually_le_nhds (show (2 : ℝ) < 3 by norm_num))]
      with j hj r hr p
    by_cases hy : ‖p.2‖ ≤ R1
    · have hmem : p.2 ∈ Metric.closedBall (0 : E4) R1 := by simpa using hy
      simp only [hHr, hG, hdom, Set.indicator_of_mem hmem]
      rw [norm_mul]
      refine mul_le_mul ?_ (hCφ _) (norm_nonneg _) hC00.le
      rw [Real.norm_eq_abs, abs_of_nonneg (wt_nonneg hk0 _)]
      exact wt_le hk0 hj _
    · have hmem : p.2 ∉ Metric.closedBall (0 : E4) R1 := by simpa using hy
      simp only [hHr, hdom, Set.indicator_of_notMem hmem]
      rw [hfar j r hr p.2 (not_le.1 hy), mul_zero, norm_zero]
  have hlim : ∀ r ∈ cube M 0, ∀ᵐ p ∂(P.prod (volume : Measure E4)),
      Tendsto (fun j => Hr j r p) atTop (𝓝 (H p)) := by
    intro r hr
    have hco : ∀ᵐ p ∂(P.prod (volume : Measure E4)), ∀ S R : ℝ, TendstoUniformlyOn
        (fun j (q : ℝ × E4) => h j q.1 (cell (Nk j) q.2) p.1) (fun q => X q.1.toNNReal q.2 p.1)
        atTop (Set.Icc 0 S ×ˢ Metric.closedBall 0 R) :=
      Measure.quasiMeasurePreserving_fst.ae hcpl.coarse
    filter_upwards [hco, hprodne] with p hp hpne
    obtain ⟨ω, y⟩ := p
    set z : ℕ → E4 := fun j => (Nk j)⁻¹ • toE (xi (Nk j) M r y) with hz
    have hzy : Tendsto z atTop (𝓝 y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun j => norm_toE_sub_le (hcpl.one_le j) hM hr y) ?_
      exact tendsto_const_nhds.div_atTop hcpl.large
    have hcell : ∀ j, cell (Nk j) (z j) = xi (Nk j) M r y := by
      intro j
      funext i
      have : Nk j * (z j) i = (xi (Nk j) M r y i : ℝ) := by
        have e : (z j) i = (Nk j)⁻¹ * (xi (Nk j) M r y i : ℝ) := by simp [hz, toE]
        rw [e, mul_inv_cancel_left₀ (hN0 j).ne']
      rw [cell, this, Int.floor_intCast]
    have hpq : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ s ∈ Set.Icc 0 k,
        |h j s (xi (Nk j) M r y) ω - X s.toNNReal y ω| ≤ ε := by
      intro ε hε
      set K : Set (ℝ × E4) := Set.Icc 0 k ×ˢ Metric.closedBall 0 (‖y‖ + 1) with hK
      have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
      have hXc : Continuous fun q : ℝ × E4 => X q.1.toNNReal q.2 ω :=
        (hsc.continuous ω).comp
          ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd)
      have huc := Metric.uniformContinuousOn_iff_le.1
        (hKc.uniformContinuousOn_of_continuous hXc.continuousOn) (ε / 2) (by positivity)
      obtain ⟨δ, hδ, huc⟩ := huc
      have hu := Metric.tendstoUniformlyOn_iff.1 (hp k (‖y‖ + 1)) (ε / 2) (by positivity)
      have hzd : ∀ᶠ j in atTop, dist (z j) y ≤ min δ 1 :=
        (tendsto_iff_dist_tendsto_zero.1 hzy).eventually
          (eventually_le_nhds (lt_min hδ one_pos))
      filter_upwards [hu, hzd] with j hj hjz s hs
      have hzK : (s, z j) ∈ K := by
        refine ⟨hs, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have h9 := norm_le_insert' (z j) y
        rw [← dist_eq_norm] at h9
        linarith [hjz.trans (min_le_right _ _)]
      have hyK : (s, y) ∈ K := by
        refine ⟨hs, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      have h9 : dist (X s.toNNReal (z j) ω) (h j s (cell (Nk j) (z j)) ω) < ε / 2 :=
        hj (s, z j) hzK
      have h10 : dist (X s.toNNReal (z j) ω) (X s.toNNReal y ω) ≤ ε / 2 :=
        huc (s, z j) hzK (s, y) hyK (by
          simp only [Prod.dist_eq, dist_self]
          exact max_le hδ.le (hjz.trans (min_le_left _ _)))
      rw [hcell j, Real.dist_eq] at h9
      rw [Real.dist_eq] at h10
      rw [abs_sub_comm] at h9
      have h11 := abs_sub_le (h j s (xi (Nk j) M r y) ω) (X s.toNNReal (z j) ω)
        (X s.toNNReal y ω)
      linarith
    have hw := tendsto_wt (b := (b : ℝ)) hk0 haT
      (p := fun j s => h j s (xi (Nk j) M r y) ω) (q := fun s => X s.toNNReal y ω)
      ((hsc.continuous ω).comp (continuous_real_toNNReal.prodMk continuous_const)) hpq hpne
    exact hw.mul ((hφc.tendsto y).comp hzy)
  have hHi : ∀ᶠ j in atTop, ∀ r ∈ cube M 0, Integrable (Hr j r) (P.prod volume) := by
    filter_upwards [hbound] with j hj r hr
    exact hdomi.mono' (hHm j r).aestronglyMeasurable (Eventually.of_forall (hj r hr))
  have hHlm : Measurable H := hgm.mul (hφc.measurable.comp measurable_snd)
  have hHli : Integrable H (P.prod volume) := by
    obtain ⟨r, hr⟩ : (cube M 0).Nonempty := by
      rw [← Finset.card_pos, card_cube0]; positivity
    refine hdomi.mono' hHlm.aestronglyMeasurable ?_
    filter_upwards [hlim r hr] with p hp
    exact le_of_tendsto hp.norm (hbound.mono fun j hj => hj r hr p)
  -- the integrals on the grids converge in `L¹`
  set T : ℕ → Z4 → Ω → ℝ := fun j r ω => ∫ y, Hr j r (ω, y) with hT
  set Tl : Ω → ℝ := fun ω => ∫ y, H (ω, y) with hTl
  have hTli : Integrable Tl P := hHli.integral_prod_left
  have hTconv : ∀ r ∈ cube M 0, Tendsto (fun j => ∫ ω, |T j r ω - Tl ω| ∂P) atTop (𝓝 0) := by
    intro r hr
    have h9 : Tendsto (fun j => ∫ p, |Hr j r p - H p| ∂(P.prod volume)) atTop
        (𝓝 (∫ _ : Ω × E4, (0 : ℝ) ∂(P.prod volume))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun p => dom p + |H p|)
        (Eventually.of_forall fun j => ((hHm j r).sub hHlm).norm.aestronglyMeasurable) ?_
        (hdomi.add hHli.abs) ?_
      · filter_upwards [hbound] with j hj
        refine Eventually.of_forall fun p => ?_
        rw [Real.norm_eq_abs, abs_abs]
        have h10 := hj r hr p
        rw [Real.norm_eq_abs] at h10
        exact (abs_sub _ _).trans (add_le_add h10 le_rfl)
      · filter_upwards [hlim r hr] with p hp
        have := (hp.sub_const (H p)).abs
        rwa [sub_self, abs_zero] at this
    rw [integral_zero] at h9
    refine squeeze_zero' (Eventually.of_forall fun j => integral_nonneg fun _ => abs_nonneg _)
      ?_ h9
    filter_upwards [hHi] with j hj
    have hd : Integrable (fun p => Hr j r p - H p) (P.prod volume) := (hj r hr).sub hHli
    rw [integral_prod _ hd.abs]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      hd.abs.integral_prod_left ?_
    filter_upwards [(hj r hr).prod_right_ae, hHli.prod_right_ae] with ω hω1 hω2
    simp only [hT, hTl]
    rw [← integral_sub hω1 hω2]
    exact abs_integral_le_integral_abs
  -- the limit variable
  have hgid : ∀ ω, ∫ x, φ x ∂approxMeasure X b kn ω = Tl ω := by
    intro ω
    set A : Set E4 := {x : E4 | ∀ l : ℝ≥0, l ≤ kn → X l x ω - 2 * (l : ℝ) ≤ b} with hA
    set f : E4 → ℝ := fun x =>
      ((b : ℝ) + 2 * kn - X kn x ω) * Real.exp (2 * X kn x ω - 2 * kn) with hf
    have hAc : IsClosed A := by
      have e : A = ⋂ l : ℝ≥0, ⋂ _ : l ≤ (kn : ℝ≥0), {x | X l x ω - 2 * (l : ℝ) ≤ b} := by
        ext x; simp [hA]
      rw [e]
      exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le
        (((hsc.continuous ω).comp (continuous_const.prodMk continuous_id)).sub continuous_const)
        continuous_const
    have hfm : Measurable f := by
      have h9 : Continuous fun x => X kn x ω :=
        (hsc.continuous ω).comp (continuous_const.prodMk continuous_id)
      exact ((continuous_const.sub h9).mul
        (((continuous_const.mul h9).sub continuous_const).rexp)).measurable
    have hdm : Measurable fun x => ENNReal.ofReal (A.indicator f x) :=
      (hfm.indicator hAc.measurableSet).ennreal_ofReal
    have e0 : approxMeasure X b kn ω =
        volume.withDensity fun x => ENNReal.ofReal (A.indicator f x) := by
      unfold approxMeasure
      congr 1
      funext x
      change A.indicator (fun x => ENNReal.ofReal (f x)) x = ENNReal.ofReal (A.indicator f x)
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
    rw [e0, integral_withDensity_eq_integral_toReal_smul hdm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hcond : (∀ s ∈ Set.Icc 0 k, X s.toNNReal x ω - 2 * s ≤ (b : ℝ)) ↔ x ∈ A := by
      constructor
      · intro h9 l hl
        have h10 := h9 (l : ℝ) ⟨l.2, by rw [hk]; exact_mod_cast hl⟩
        rwa [Real.toNNReal_coe] at h10
      · intro h9 s hs
        have h10 := h9 s.toNNReal (by
          rw [← Real.toNNReal_natCast]
          exact Real.toNNReal_le_toNNReal hs.2)
        rwa [Real.coe_toNNReal s hs.1] at h10
    have hkn : k.toNNReal = (kn : ℝ≥0) := by rw [hk, Real.toNNReal_natCast]
    have hgx : g (ω, x) = A.indicator f x := by
      simp only [hg, wt]
      by_cases hx : x ∈ A
      · rw [ite_eq_left (hcond.2 hx), Set.indicator_of_mem hx]
        rw [hkn]
      · rw [ite_eq_right (mt hcond.1 hx), Set.indicator_of_notMem hx]
    have h0 : 0 ≤ A.indicator f x := by
      rw [← hgx]
      exact wt_nonneg hk0 _
    simp only [hH, smul_eq_mul, ENNReal.toReal_ofReal h0, hgx]
  -- the age family
  obtain ⟨Ω', _, P', _, Ψ, Fl', hage⟩ := h4 χ hχ
  set cr : ℝ → Z4 → ℝ := fun L r =>
    Jint χ (fun H => charge (cube M 0) H r) L P' (Ψ L) (b + d) with hcr
  have htauL : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ tau χ L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (Vsc χ 1)] with L hL hL1
    refine ⟨hL, ?_⟩
    obtain ⟨ht0, ht⟩ := htau L hL.le
    by_contra hcon
    push Not at hcon
    have := hVmono (Set.mem_Ici.2 ht0) (Set.mem_Ici.2 zero_le_one) hcon
    linarith
  have hJL : Tendsto (fun L => JML χ M L P' (Ψ L) (b + d)) atTop (𝓝 (J M (b + d))) :=
    hJ.limit M hM (b + d) Ω' P' Ψ Fl' hage
  have htags : ∀ᶠ L : ℝ in atTop,
      (∑ r ∈ cube M 0, cr L r) / (M : ℝ) ^ 4 = JML χ M L P' (Ψ L) (b + d) := by
    filter_upwards [htauL] with L hL
    exact ((h8 χ hχ M hM L hL.1 Ω' P' (Ψ L) (Fl' L) (hage L hL.1 hL.2)).2.2.2 (b + d)).symm
  -- the conditional mean
  set q : ℕ → Z4 → Ω → ℝ := fun j x ω =>
    charge (cubeOf M x) (payoff (n j) b d (h j) ω) x with hq
  set Fm : ℕ → Ω → ℝ := fun j => P[fun ω => blockPairing (Nk j) M
    (payoff (Vsc χ (Nk j)) b d (h j) ω) φ|coarseSigma (h j) kn] with hFm
  set lim : Ω → ℝ := fun ω =>
    Real.exp (2 * d) * J M (b + d) * ∫ x, φ x ∂approxMeasure X b kn ω with hlimdef
  have hlimT : lim = fun ω => Real.exp (2 * d) * J M (b + d) * Tl ω := by
    funext ω
    simp only [hlimdef, hgid]
  have hlimi : Integrable lim P := by
    rw [hlimT]
    exact hTli.const_mul _
  have hFmi : ∀ j, Integrable (Fm j) P := fun j => integrable_condExp
  refine ⟨hFmi, hlimi, ?_⟩
  have hL1 : Tendsto (fun j => ∫ ω, |Fm j ω - lim ω| ∂P) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε0 hε0 => ?_
    set V : ℝ := volume.real (Metric.closedBall (0 : E4) R1) with hV
    have hV0' : 0 ≤ V := measureReal_nonneg
    set K : ℝ := Cφ * V + 1 with hK
    have hK0 : 0 < K := by positivity
    set η : ℝ := ε0 / (8 * K) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨L0, h13⟩ := h1 χ hχ M hM b d η hb0 hη0
    set I : ℝ := ∫ ω, |Tl ω| ∂P with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
    have hJsmall : ∀ᶠ L : ℝ in atTop,
        Real.exp (2 * d) * |JML χ M L P' (Ψ L) (b + d) - J M (b + d)| * I ≤ ε0 / 4 := by
      have h9 := (((hJL.sub_const (J M (b + d))).abs).const_mul (Real.exp (2 * d))).mul_const I
      rw [sub_self, abs_zero, mul_zero, zero_mul] at h9
      exact h9.eventually (eventually_le_nhds (by positivity))
    obtain ⟨L, hLL0, ⟨hL0, hLtau⟩, hLtag, hLJ⟩ : ∃ L : ℝ, L0 ≤ L ∧ (0 < L ∧ 1 ≤ tau χ L) ∧
        (∑ r ∈ cube M 0, cr L r) / (M : ℝ) ^ 4 = JML χ M L P' (Ψ L) (b + d) ∧
        Real.exp (2 * d) * |JML χ M L P' (Ψ L) (b + d) - J M (b + d)| * I ≤ ε0 / 4 :=
      ((eventually_ge_atTop L0).and (htauL.and (htags.and hJsmall))).exists
    have h13' := hcpl.large.eventually (h13 L hLL0)
    have h18 := hcpl.large.eventually (h2 χ hχ M hM b d L k η hb0 hL0 hk0 hη0 Ω' P' (Ψ L)
      (Fl' L) (hage L hL0 hLtau))
    have hTsum : Tendsto (fun j => Real.exp (2 * d) / (M : ℝ) ^ 4 *
        ∑ r ∈ cube M 0, |cr L r| * ∫ ω, |T j r ω - Tl ω| ∂P) atTop (𝓝 0) := by
      have h9 := (tendsto_finsetSum (cube M 0) fun r hr =>
        (hTconv r hr).const_mul |cr L r|).const_mul (Real.exp (2 * d) / (M : ℝ) ^ 4)
      simpa using h9
    filter_upwards [h13', h18, hHi,
      hTsum.eventually (eventually_lt_nhds (show (0 : ℝ) < ε0 / 4 by positivity))]
      with j hj13 hj18 hjH hjT
    have hN := hN0 j
    set qc : Z4 → Ω → ℝ := fun x ω =>
      charge (cubeOf M x) (payoff (n j) b d (colPath (n j) L (h j) x) ω) x with hqc
    have hqi : ∀ x, Integrable (q j x) P := fun x =>
      integrable_charge h7 (hn0 j) hM x (h j) (hhm j) (hhc j)
    have hqci : ∀ x, Integrable (qc x) P := by
      intro x
      refine integrable_charge h7 (hn0 j) hM x (colPath (n j) L (h j) x) (fun s y => ?_)
        (fun y ω => ?_)
      · exact ((hhm j _ _).add (hhm j _ _)).sub (hhm j _ _)
      · exact (((hhc j x ω).comp (continuous_id.min continuous_const)).add (hhc j y ω)).sub
          ((hhc j y ω).comp (continuous_id.min continuous_const))
    set main : Z4 → Ω → ℝ := fun x ω =>
      G j x ω * (Real.exp (2 * d) * cr L (fun i => x i % (M : ℤ))) with hmain
    have hmaini : ∀ x, Integrable (main x) P ∧
        ∫ ω, |Nk j ^ 2 * (P[qc x|coarseSigma (h j) k]) ω - main x ω| ∂P ≤ η :=
      fun x => hj18 Ω P (h j) (Fl j) (hcpl.lattice j) x
    have hsite : ∀ x, ∫ ω, |Nk j ^ 2 * (P[q j x|coarseSigma (h j) k]) ω - main x ω| ∂P
        ≤ 2 * η := by
      intro x
      have hc : ∫ ω, |Nk j ^ 2 * (P[q j x|coarseSigma (h j) k]) ω -
          Nk j ^ 2 * (P[qc x|coarseSigma (h j) k]) ω| ∂P ≤ η := by
        have h9 : ∫ ω, |Nk j ^ 2 * (P[q j x|coarseSigma (h j) k]) ω -
            Nk j ^ 2 * (P[qc x|coarseSigma (h j) k]) ω| ∂P =
            Nk j ^ 2 * ∫ ω, |(P[q j x - qc x|coarseSigma (h j) k]) ω| ∂P := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [condExp_sub (hqi x) (hqci x) (coarseSigma (h j) k)] with ω hω
          rw [hω, Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
        rw [h9]
        refine (mul_le_mul_of_nonneg_left (integral_abs_condExp_le _) (sq_nonneg _)).trans ?_
        exact (hj13 Ω P (h j) (Fl j) (hcpl.lattice j) x).2
      have i1 : Integrable (fun ω => Nk j ^ 2 * (P[q j x|coarseSigma (h j) k]) ω) P :=
        integrable_condExp.const_mul _
      have i2 : Integrable (fun ω => Nk j ^ 2 * (P[qc x|coarseSigma (h j) k]) ω) P :=
        integrable_condExp.const_mul _
      have i3 := (hmaini x).1
      have j1 : Integrable (fun ω => |Nk j ^ 2 * (P[q j x|coarseSigma (h j) k]) ω -
          Nk j ^ 2 * (P[qc x|coarseSigma (h j) k]) ω|) P := (i1.sub i2).abs
      have j2 : Integrable (fun ω => |Nk j ^ 2 * (P[qc x|coarseSigma (h j) k]) ω -
          main x ω|) P := (i2.sub i3).abs
      have key : ∫ ω, |Nk j ^ 2 * (P[q j x|coarseSigma (h j) k]) ω - main x ω| ∂P ≤
          (∫ ω, |Nk j ^ 2 * (P[q j x|coarseSigma (h j) k]) ω -
            Nk j ^ 2 * (P[qc x|coarseSigma (h j) k]) ω| ∂P) +
          ∫ ω, |Nk j ^ 2 * (P[qc x|coarseSigma (h j) k]) ω - main x ω| ∂P := by
        rw [← integral_add j1 j2]
        exact integral_mono (i1.sub i3).abs (j1.add j2) fun ω => abs_sub_le _ _ _
      have := (hmaini x).2
      linarith
    set φx : Z4 → ℝ := fun x => φ ((Nk j)⁻¹ • toE x) with hφx
    have hFmeq : Fm j =ᵐ[P] fun ω =>
        (Nk j ^ 2)⁻¹ * ∑ x ∈ S j, φx x * (P[q j x|coarseSigma (h j) k]) ω := by
      have e : (fun ω => blockPairing (Nk j) M (payoff (Vsc χ (Nk j)) b d (h j) ω) φ) =
          (Nk j ^ 2)⁻¹ • ∑ x ∈ S j, φx x • q j x := by
        funext ω
        rw [blockPairing, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        congr 1
        rw [tsum_eq_sum (s := S j) fun x hx => by rw [hSφ j x hx, mul_zero]]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, hφx, hq]
        ring
      have h9 : ∀ x ∈ S j, Integrable (φx x • q j x) P := fun x _ => (hqi x).smul _
      have hall : ∀ᵐ ω ∂P, ∀ x ∈ S j, (P[φx x • q j x|coarseSigma (h j) k]) ω =
          φx x * (P[q j x|coarseSigma (h j) k]) ω := by
        refine (Finset.eventually_all (S j)).2 fun x _ => ?_
        filter_upwards [condExp_smul (μ := P) (φx x) (q j x) (coarseSigma (h j) k)] with ω hω
        rw [hω, Pi.smul_apply, smul_eq_mul]
      filter_upwards [condExp_smul (μ := P) ((Nk j ^ 2)⁻¹) (∑ x ∈ S j, φx x • q j x)
        (coarseSigma (h j) k), condExp_finsetSum h9 (coarseSigma (h j) k), hall] with ω e1 e2 e3
      simp only [hFm, ← hk]
      rw [e, e1, Pi.smul_apply, smul_eq_mul, e2, Finset.sum_apply]
      congr 1
      exact Finset.sum_congr rfl e3
    set Am : Ω → ℝ := fun ω => (Nk j ^ 4)⁻¹ * ∑ x ∈ S j, φx x * main x ω with hAm
    have hAi : Integrable Am P :=
      (integrable_finsetSum _ fun x _ => (hmaini x).1.const_mul _).const_mul _
    -- the number of sites
    have hcount : (Nk j ^ 4)⁻¹ * ∑ x ∈ S j, |φx x| ≤ Cφ * V := by
      have h9 := grid_sum hN hM (S j) (fun x => |φx x|)
        (fun x hx => by simp only [hφx]; rw [hSφ j x hx, abs_zero])
      beta_reduce at h9
      have h10 : ∀ r ∈ cube M 0, ∫ y : E4, |φx (xi (Nk j) M r y)| ≤ Cφ * V := by
        intro r hr
        have h11 : ∫ y : E4, |φx (xi (Nk j) M r y)| ≤
            ∫ y : E4, (Metric.closedBall (0 : E4) R1).indicator (fun _ => Cφ) y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ?_
            (Eventually.of_forall fun y => ?_)
          · rw [integrable_indicator_iff measurableSet_closedBall]
            exact integrableOn_const measure_closedBall_lt_top.ne
          · by_cases hy : ‖y‖ ≤ R1
            · have hmem : y ∈ Metric.closedBall (0 : E4) R1 := by simpa using hy
              rw [Set.indicator_of_mem hmem]
              exact hCφ _
            · have hmem : y ∉ Metric.closedBall (0 : E4) R1 := by simpa using hy
              rw [Set.indicator_of_notMem hmem]
              exact le_of_eq (by simp only [hφx]; rw [hfar j r hr y (not_le.1 hy), abs_zero])
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm] at h11
        exact h11
      have h12 := (h9.symm.le).trans (Finset.sum_le_sum h10)
      rw [Finset.sum_const, card_cube0, nsmul_eq_mul, Nat.cast_pow] at h12
      have h13 : ((M : ℝ) / Nk j) ^ 4 * ∑ x ∈ S j, |φx x| =
          (M : ℝ) ^ 4 * ((Nk j ^ 4)⁻¹ * ∑ x ∈ S j, |φx x|) := by
        rw [div_pow]; ring
      rw [h13] at h12
      exact le_of_mul_le_mul_left h12 (by positivity)
    have hfirst : ∫ ω, |Fm j ω - Am ω| ∂P ≤ ε0 / 4 := by
      set D : Z4 → Ω → ℝ := fun x ω =>
        Nk j ^ 2 * (P[q j x|coarseSigma (h j) k]) ω - main x ω with hD
      have hDi : ∀ x, Integrable (D x) P := fun x =>
        (integrable_condExp.const_mul _).sub (hmaini x).1
      have hsum : Integrable (fun ω => (Nk j ^ 4)⁻¹ * ∑ x ∈ S j, |φx x| * |D x ω|) P :=
        (integrable_finsetSum _ fun x _ => (hDi x).abs.const_mul _).const_mul _
      have h9 : ∫ ω, |Fm j ω - Am ω| ∂P ≤
          ∫ ω, (Nk j ^ 4)⁻¹ * ∑ x ∈ S j, |φx x| * |D x ω| ∂P := by
        refine integral_mono_ae ((hFmi j).sub hAi).abs hsum ?_
        filter_upwards [hFmeq] with ω hω
        change |Fm j ω - Am ω| ≤ (Nk j ^ 4)⁻¹ * ∑ x ∈ S j, |φx x| * |D x ω|
        have e : Fm j ω - Am ω = (Nk j ^ 4)⁻¹ * ∑ x ∈ S j, φx x * D x ω := by
          rw [hω]
          simp only [hAm, hD, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          have : Nk j ≠ 0 := hN.ne'
          field_simp
          try ring
        rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nk j ^ 4)⁻¹)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun x _ => abs_mul _ _
      have h10 : ∫ ω, (Nk j ^ 4)⁻¹ * ∑ x ∈ S j, |φx x| * |D x ω| ∂P ≤
          ((Nk j ^ 4)⁻¹ * ∑ x ∈ S j, |φx x|) * (2 * η) := by
        rw [integral_const_mul, integral_finsetSum _ fun x _ => (hDi x).abs.const_mul _,
          mul_assoc, Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hsite x) (abs_nonneg _)
      refine (h9.trans h10).trans ?_
      refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans ?_
      have h11 : Cφ * V ≤ K := by rw [hK]; linarith
      refine (mul_le_mul_of_nonneg_right h11 (by positivity)).trans (le_of_eq ?_)
      have hKne : K ≠ 0 := hK0.ne'
      rw [hη]
      field_simp
      try ring
    -- the main term as integrals on the grids
    have hAeq : ∀ᵐ ω ∂P, Am ω =
        Real.exp (2 * d) / (M : ℝ) ^ 4 * ∑ r ∈ cube M 0, cr L r * T j r ω := by
      refine Eventually.of_forall fun ω => ?_
      have h9 := grid_sum hN hM (S j) (fun x => φx x * main x ω)
        (fun x hx => by simp only [hφx]; rw [hSφ j x hx, zero_mul])
      beta_reduce at h9
      have h10 : ∀ r ∈ cube M 0, ∫ y : E4, φx (xi (Nk j) M r y) * main (xi (Nk j) M r y) ω =
          (Real.exp (2 * d) * cr L r) * T j r ω := by
        intro r hr
        simp only [hT]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hmain, hHr, hφx, emod_xi hr]
        ring
      rw [Finset.sum_congr rfl h10] at h9
      have h11 : ∑ r ∈ cube M 0, Real.exp (2 * d) * cr L r * T j r ω =
          Real.exp (2 * d) * ∑ r ∈ cube M 0, cr L r * T j r ω := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _
      rw [h11] at h9
      have hNn : Nk j ≠ 0 := hN.ne'
      have hMn : (M : ℝ) ≠ 0 := hM0.ne'
      rw [div_mul_eq_mul_div, h9]
      simp only [hAm, div_pow]
      field_simp
      try ring
    have hTi : ∀ r ∈ cube M 0, Integrable (fun ω => |T j r ω - Tl ω|) P := fun r hr =>
      ((hjH r hr).integral_prod_left.sub hTli).abs
    have hsecond : ∫ ω, |Am ω - lim ω| ∂P ≤
        Real.exp (2 * d) / (M : ℝ) ^ 4 *
          (∑ r ∈ cube M 0, |cr L r| * ∫ ω, |T j r ω - Tl ω| ∂P) +
        Real.exp (2 * d) * |JML χ M L P' (Ψ L) (b + d) - J M (b + d)| * I := by
      set c1 : ℝ := Real.exp (2 * d) / (M : ℝ) ^ 4 with hc1
      set c2 : ℝ := Real.exp (2 * d) * |JML χ M L P' (Ψ L) (b + d) - J M (b + d)| with hc2
      have hc10 : 0 ≤ c1 := by positivity
      have i1 : Integrable (fun ω => c1 * ∑ r ∈ cube M 0, |cr L r| * |T j r ω - Tl ω|) P :=
        (integrable_finsetSum _ fun r hr => (hTi r hr).const_mul _).const_mul _
      have i2 : Integrable (fun ω => c2 * |Tl ω|) P := hTli.abs.const_mul _
      have h9 : ∫ ω, |Am ω - lim ω| ∂P ≤
          ∫ ω, (c1 * ∑ r ∈ cube M 0, |cr L r| * |T j r ω - Tl ω|) + c2 * |Tl ω| ∂P := by
        refine integral_mono_ae (hAi.sub hlimi).abs (i1.add i2) ?_
        filter_upwards [hAeq] with ω hω
        change |Am ω - lim ω| ≤
          (c1 * ∑ r ∈ cube M 0, |cr L r| * |T j r ω - Tl ω|) + c2 * |Tl ω|
        have e : Am ω - lim ω = c1 * (∑ r ∈ cube M 0, cr L r * (T j r ω - Tl ω)) +
            Real.exp (2 * d) * (JML χ M L P' (Ψ L) (b + d) - J M (b + d)) * Tl ω := by
          rw [hω, hlimT, ← hLtag]
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc1]
          ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
        · rw [abs_mul, abs_of_nonneg hc10]
          refine mul_le_mul_of_nonneg_left ?_ hc10
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun r _ => abs_mul _ _
        · simp only [hc2]
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine h9.trans (le_of_eq ?_)
      rw [integral_add i1 i2, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun r hr => (hTi r hr).const_mul _]
      simp only [integral_const_mul, ← hI]
    have htot : ∫ ω, |Fm j ω - lim ω| ∂P ≤
        ∫ ω, |Fm j ω - Am ω| ∂P + ∫ ω, |Am ω - lim ω| ∂P := by
      have i1 : Integrable (fun ω => |Fm j ω - Am ω|) P := ((hFmi j).sub hAi).abs
      have i2 : Integrable (fun ω => |Am ω - lim ω|) P := (hAi.sub hlimi).abs
      rw [← integral_add i1 i2]
      exact integral_mono ((hFmi j).sub hlimi).abs (i1.add i2) fun ω => abs_sub_le _ _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    linarith
  have h9 : ∀ j, eLpNorm (fun ω => Fm j ω - lim ω) 1 P =
      ENNReal.ofReal (∫ ω, |Fm j ω - lim ω| ∂P) := by
    intro j
    have hd : Integrable (fun ω => Fm j ω - lim ω) P := (hFmi j).sub hlimi
    rw [eLpNorm_one_eq_lintegral_enorm hd.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hd]
    simp only [Real.norm_eq_abs]
  have h10 := ENNReal.tendsto_ofReal hL1
  rw [ENNReal.ofReal_zero] at h10
  exact h10.congr fun j => (h9 j).symm

end D4
