-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
W05: the barrier for one vertex together with a large oscillation in its box
(l.593-647 of the text). The route of the text: tilt at the vertex (P08), the curve
estimate (W03) for the barrier, nested dyadic grids for the oscillation, and one further
exponential tilt on each edge of the grid, with the variance and covariance bounds of W04.
-/
import D4.Pieces.Walk
import D4.Pieces.Scales
import D4.Proofs.W04_edge
import LatticeProb.Prob.BrownianPathLaws.BrownianMotionExistsHolds

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Tilting by a centred Gaussian variable -/

/-- The set form of P08: under the tilt the process is shifted by its covariance. -/
theorem W05_jointosc_tilt (hP : P08_tilt) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {J : Type} (X : J → Ω → ℝ) (W : Ω → ℝ)
    (hg : IsGaussianProcess (fun o : Option J => o.elim W X) P)
    (hXm : ∀ j, Measurable (X j)) (hWm : Measurable W) (hX0 : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hW0 : ∫ ω, W ω ∂P = 0) (lam : ℝ) (S : Set (J → ℝ)) (hS : MeasurableSet S) :
    ∫⁻ ω in {ω | (fun j => X j ω) ∈ S},
        ENNReal.ofReal (Real.exp (lam * W ω - lam ^ 2 * variance W P / 2)) ∂P =
      P {ω | (fun j => X j ω + lam * covariance (X j) W P) ∈ S} := by
  classical
  have hπ : Measurable fun f : Option J → ℝ => fun j => f (some j) :=
    Measurable.of_eval fun j => measurable_pi_apply (some j)
  set G : (Option J → ℝ) → ℝ≥0∞ :=
    Set.indicator ((fun f : Option J → ℝ => fun j => f (some j)) ⁻¹' S) 1 with hG
  have hGm : Measurable G := (measurable_const (a := (1 : ℝ≥0∞))).indicator (hπ hS)
  have h := hP Ω P (Option J) (fun o => o.elim W X) hg
    (fun o => by cases o with
      | none => exact hWm
      | some j => exact hXm j)
    (fun o => by cases o with
      | none => exact hW0
      | some j => exact hX0 j) none lam G hGm
  simp only [Option.elim_none] at h
  have hsX : MeasurableSet {ω | (fun j => X j ω) ∈ S} := Measurable.of_eval hXm hS
  have hsY : MeasurableSet {ω | (fun j => X j ω + lam * covariance (X j) W P) ∈ S} :=
    Measurable.of_eval (fun j => (hXm j).add_const _) hS
  rw [← lintegral_indicator hsX, ← lintegral_indicator_one hsY]
  refine (lintegral_congr fun ω => ?_).trans (h.trans (lintegral_congr fun ω => ?_))
  · by_cases hω : (fun j => X j ω) ∈ S
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (fun j => X j ω) ∈ S} from hω), hG,
        Set.indicator_of_mem, Pi.one_apply, one_mul]
      exact hω
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | (fun j => X j ω) ∈ S} from hω), hG,
        Set.indicator_of_notMem, zero_mul]
      exact hω
  · by_cases hω : (fun j => X j ω + lam * covariance (X j) W P) ∈ S
    · rw [Set.indicator_of_mem (show ω ∈
        {ω | (fun j => X j ω + lam * covariance (X j) W P) ∈ S} from hω), hG,
        Set.indicator_of_mem]
      all_goals first | rfl | exact hω
    · rw [Set.indicator_of_notMem (show ω ∉
        {ω | (fun j => X j ω + lam * covariance (X j) W P) ∈ S} from hω), hG,
        Set.indicator_of_notMem]
      exact hω

/-! ### Two Gaussian processes with the same covariance -/

private theorem W05_jointosc_law_fin {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ι : Type} [Fintype ι] (X : ι → Ω → ℝ) (Y : ι → Ω' → ℝ)
    (hX : HasGaussianLaw (fun ω i => X i ω) P) (hY : HasGaussianLaw (fun ω i => Y i ω) P')
    (hX2 : ∀ i, MemLp (X i) 2 P) (hY2 : ∀ i, MemLp (Y i) 2 P')
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hY0 : ∀ i, ∫ ω, Y i ω ∂P' = 0)
    (hc : ∀ i j, ∫ ω, X i ω * X j ω ∂P = ∫ ω, Y i ω * Y j ω ∂P') :
    P.map (fun ω i => X i ω) = P'.map (fun ω i => Y i ω) := by
  classical
  have := hX.isGaussian_map
  have := hY.isGaussian_map
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [hX.charFunDual_map_eq L, hY.charFunDual_map_eq L]
  set c : ι → ℝ := fun i => L (Pi.single i 1) with hcdef
  have hL : ∀ x : ι → ℝ, L x = ∑ i, c i * x i := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ' x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have key : ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] (Q : Measure Ω₁) [IsProbabilityMeasure Q]
      (Z : ι → Ω₁ → ℝ), (∀ i, MemLp (Z i) 2 Q) → (∀ i, ∫ ω, Z i ω ∂Q = 0) →
      (∫ ω, (L ∘ fun ω i => Z i ω) ω ∂Q) = 0 ∧
      Var[L ∘ fun ω i => Z i ω; Q] = ∑ i, ∑ j, c i * c j * ∫ ω, Z i ω * Z j ω ∂Q := by
    intro Ω₁ _ Q _ Z hZ hZ0
    have e : (L ∘ fun ω i => Z i ω) = fun ω => ∑ i, c i * Z i ω := funext fun ω => hL _
    have h0 : ∫ ω, (L ∘ fun ω i => Z i ω) ω ∂Q = 0 := by
      rw [e, integral_finsetSum _ fun i _ => ((hZ i).integrable one_le_two).const_mul _]
      exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hZ0 i, mul_zero]
    refine ⟨h0, ?_⟩
    have hm : AEMeasurable (L ∘ fun ω i => Z i ω) Q := by
      rw [e]
      exact (memLp_finsetSum _ fun i _ => (hZ i).const_mul (c i)).aestronglyMeasurable.aemeasurable
    rw [variance_of_integral_eq_zero hm h0, e]
    have hsq : ∀ ω, (∑ i, c i * Z i ω) ^ 2 = ∑ i, ∑ j, c i * c j * (Z i ω * Z j ω) := by
      intro ω
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq]
    have hint : ∀ i j, Integrable (fun ω => c i * c j * (Z i ω * Z j ω)) Q := fun i j =>
      ((hZ i).integrable_mul (hZ j)).const_mul _
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  obtain ⟨h1, h2⟩ := key P X hX2 hX0
  obtain ⟨h3, h4⟩ := key P' Y hY2 hY0
  rw [h1, h2, h3, h4]
  simp only [hc]

/-- Two centred Gaussian sequences with the same covariance have the same law. -/
theorem W05_jointosc_law {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Ω → ℝ) (Y : ℕ → Ω' → ℝ) (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hY0 : ∀ i, ∫ ω, Y i ω ∂P' = 0)
    (hc : ∀ i j, ∫ ω, X i ω * X j ω ∂P = ∫ ω, Y i ω * Y j ω ∂P') :
    P.map (fun ω i => X i ω) = P'.map (fun ω i => Y i ω) := by
  have hXm : AEMeasurable (fun ω i => X i ω) P :=
    AEMeasurable.of_eval fun i => (hX.hasGaussianLaw_eval i).aemeasurable
  have hYm : AEMeasurable (fun ω i => Y i ω) P' :=
    AEMeasurable.of_eval fun i => (hY.hasGaussianLaw_eval i).aemeasurable
  have hfin : ∀ I : Finset ℕ, (P.map (fun ω i => X i ω)).map I.restrict =
      (P'.map (fun ω i => Y i ω)).map I.restrict := by
    intro I
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hXm,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hYm]
    exact W05_jointosc_law_fin (fun (i : I) => X i) (fun (i : I) => Y i)
      (hX.hasGaussianLaw I) (hY.hasGaussianLaw I)
      (fun i => (hX.hasGaussianLaw_eval (i : ℕ)).memLp_two)
      (fun i => (hY.hasGaussianLaw_eval (i : ℕ)).memLp_two)
      (fun i => hX0 _) (fun i => hY0 _) (fun i j => hc _ _)
  exact IsProjectiveLimit.unique
    (P := fun I : Finset ℕ => (P.map (fun ω i => X i ω)).map I.restrict)
    (fun _ => rfl) (fun I => (hfin I).symm)

/-! ### The barrier -/

/-- The barrier event, on the coordinates `(time, vertex)` for a set `D` of times. -/
def W05_jointosc_bar (D : Set ℝ) (y : Z4) (n B k M : ℝ) : Set (D × Z4 → ℝ) :=
  {f | ∀ s : D, (s : ℝ) ≤ k →
    f (s, y) ≤ curve n B s + M ∧ ((s : ℝ) = k → curve n B k - M ≤ f (s, y))}

theorem W05_jointosc_bar_measurable {D : Set ℝ} (hD : D.Countable) (y : Z4) (n B k M : ℝ) :
    MeasurableSet (W05_jointosc_bar D y n B k M) := by
  have := hD.to_subtype
  have e : W05_jointosc_bar D y n B k M = ⋂ s : D, ⋂ (_ : (s : ℝ) ≤ k),
      ({f : D × Z4 → ℝ | f (s, y) ≤ curve n B s + M} ∩
        ⋂ (_ : (s : ℝ) = k), {f | curve n B k - M ≤ f (s, y)}) := by
    ext f
    simp [W05_jointosc_bar, Set.mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => ?_
  exact (measurableSet_le (measurable_pi_apply _) measurable_const).inter
    (MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_pi_apply _))

/-- W03 for a fixed Brownian motion, started at time zero, at an integer time. -/
theorem W05_jointosc_bm (hW3 : W03_curveDensity) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsBrownianReal W P ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n B M : ℝ) (k : ℕ), 0 ≤ B → 0 ≤ M → (k : ℝ) ≤ n →
        ∀ E : Set Ω, (∀ᵐ ω ∂P, ω ∈ E →
          (∀ u : ℝ≥0, (u : ℝ) ≤ k → W u ω ≤ curve n B u + M) ∧ curve n B k - M ≤ W k ω) →
        P E ≤ ENNReal.ofReal (C * (1 + B + M) ^ 3 * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2)) := by
  obtain ⟨Ω, mΩ, P, W, hP, hW⟩ := LatticeProb.brownianMotionExists_holds
  obtain ⟨C3, hC3⟩ := hW3 Ω P W hW
  refine ⟨Ω, mΩ, P, W, hP, hW, 4 * max C3 1, ?_, ?_⟩
  · have := le_max_right C3 1
    linarith
  intro n B M k hB hM hk E hE
  set C : ℝ := max C3 1 with hC
  have hC1 : 1 ≤ C := le_max_right _ _
  have hbase : 1 ≤ 1 + B + M := by linarith
  have hpow : 1 ≤ (1 + B + M) ^ 3 := one_le_pow₀ hbase
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    refine prob_le_one.trans ?_
    rw [ENNReal.one_le_ofReal]
    simp only [Nat.cast_zero, add_zero, Real.one_rpow, mul_one]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hpow
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hn0 : 0 ≤ n := le_trans (Nat.cast_nonneg _) hk
  have hc0 : curve n B 0 = B := by
    unfold curve
    rw [sub_zero, min_eq_left hn0, add_zero, Real.log_one, mul_zero, add_zero]
  set g : ℝ → ℝ≥0∞ := Set.indicator (Set.Iic (2 * M)) 1 with hg
  have hgm : Measurable g := (measurable_const (a := (1 : ℝ≥0∞))).indicator measurableSet_Iic
  have h := hC3 n B (B + M) 0 k (by simpa using hk1) (by simpa using hk) (by linarith) g hgm
  have hks : (k : ℝ≥0) - 0 = k := tsub_zero _
  simp only [NNReal.coe_zero, hc0, hks, NNReal.coe_natCast, zero_add, sub_zero] at h
  have hsub : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ {ω | (∀ u ≤ (k : ℝ≥0), B - (B + M) + W u ω ≤
      curve n B u) ∧ curve n B k - (B - (B + M) + W k ω) ∈ Set.Iic (2 * M)} := by
    filter_upwards [hE] with ω hω hmem
    obtain ⟨h1, h2⟩ := hω hmem
    refine ⟨fun u hu => ?_, ?_⟩
    · have := h1 u (by exact_mod_cast hu)
      linarith
    · simp only [Set.mem_Iic]
      linarith
  have hlhs : P E ≤ ∫⁻ ω in {ω | ∀ u ≤ (k : ℝ≥0), B - (B + M) + W u ω ≤ curve n B u},
      g (curve n B k - (B - (B + M) + W k ω)) ∂P := by
    set A : Set Ω := {ω | ∀ u ≤ (k : ℝ≥0), B - (B + M) + W u ω ≤ curve n B u} with hA
    set F : Set Ω := {ω | curve n B k - (B - (B + M) + W k ω) ∈ Set.Iic (2 * M)} with hF
    have h1 : P E ≤ P (F ∩ A) :=
      measure_mono_ae (hsub.mono fun ω hω hmem => ⟨(hω hmem).2, (hω hmem).1⟩)
    have hFm : NullMeasurableSet F P :=
      (aemeasurable_const.sub (aemeasurable_const.add
        (hW.toIsPreBrownianReal.aemeasurable _))).nullMeasurableSet_preimage measurableSet_Iic
    refine h1.trans ?_
    rw [← Measure.restrict_apply₀ (hFm.mono_ac Measure.restrict_le_self.absolutelyContinuous),
      ← lintegral_indicator_one₀ (hFm.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    exact le_of_eq (lintegral_congr fun ω => rfl)
  refine hlhs.trans (h.trans ?_)
  set D : ℝ := C * (1 + B + M) * (1 + 2 * M) * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) with hD
  have hD0 : 0 ≤ D := by positivity
  have hrhs : ∫⁻ r in Set.Ioi 0,
        ENNReal.ofReal (C3 * (1 + (B + M)) * (1 + r) * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2)) * g r ≤
      ∫⁻ r in Set.Ioi 0, (Set.Ioc 0 (2 * M)).indicator (fun _ => ENNReal.ofReal D) r := by
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
    by_cases hr2 : r ≤ 2 * M
    · rw [Set.indicator_of_mem (show r ∈ Set.Ioc 0 (2 * M) from ⟨hr, hr2⟩), hg,
        Set.indicator_of_mem (show r ∈ Set.Iic (2 * M) from hr2), Pi.one_apply, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hr0 : (0 : ℝ) < r := hr
      rw [hD, ← add_assoc]
      gcongr
      exact le_max_left _ _
    · rw [hg, Set.indicator_of_notMem (show r ∉ Set.Iic (2 * M) from hr2), mul_zero]
      exact zero_le
  refine hrhs.trans ?_
  rw [lintegral_indicator_const measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.2 (fun r hr => hr.1), Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul hD0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 + 2 * M) ≤ 2 * (1 + B + M) := by linarith
  have h2 : 2 * M ≤ 2 * (1 + B + M) := by linarith
  have h3 : 0 ≤ (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) := by positivity
  calc D * (2 * M) = C * (1 + B + M) * ((1 + 2 * M) * (2 * M)) *
        (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) := by rw [hD]; ring
    _ ≤ C * (1 + B + M) * ((2 * (1 + B + M)) * (2 * (1 + B + M))) *
        (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) := by
      gcongr
    _ = 4 * C * (1 + B + M) ^ 3 * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) := by ring

/-! ### The height process at one vertex -/

theorem W05_jointosc_memLp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {χ : ℝ → ℝ}
    {N : ℝ} {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ} (hL : IsLatticeInput χ N P h Fl)
    (s : ℝ) (x : Z4) : MemLp (h s x) 2 P :=
  (hL.gaussian.hasGaussianLaw_eval (Sum.inl (s, x))).memLp_two

/-- At one vertex the covariance is `min s r`. -/
theorem W05_jointosc_cov {χ : ℝ → ℝ} {B6 C6 c4 : ℝ} (F : W04_edge_Facts χ B6 C6 c4)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ} (hN : 0 ≤ N)
    {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ} (hL : IsLatticeInput χ N P h Fl) (y : Z4)
    {s r : ℝ} (hs : s ∈ Set.Icc 0 (Vsc χ N)) (hr : r ∈ Set.Icc 0 (Vsc χ N)) :
    ∫ ω, h s y ω * h r y ω ∂P = min s r := by
  have hm0 : 0 ≤ min s r := le_min hs.1 hr.1
  have hmn : min s r ≤ Vsc χ N := (min_le_left _ _).trans hs.2
  obtain ⟨h0, h1, h2⟩ := F.tau_spec (N := N) (m := Vsc χ N - min s r) hN (by linarith)
    (by linarith)
  have e : covH χ N s r y y = Vsc χ N - Vsc χ (tau χ (Vsc χ N - min s r)) := by
    rw [F.Vsc_sub h0 hN, intervalIntegral.integral_of_le h1]
    unfold covH W04_edge_f
    rw [sub_self]
  rw [hL.cov_h s hs r hr y y, e, h2]
  ring

/-- The barrier estimate for the height at one vertex. -/
theorem W05_jointosc_barrier (hW3 : W03_curveDensity) :
    ∃ Cb : ℝ, 1 ≤ Cb ∧ ∀ (χ : ℝ → ℝ) (B6 C6 c4 : ℝ), W04_edge_Facts χ B6 C6 c4 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℝ)
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), 0 ≤ N → IsLatticeInput χ N P h Fl →
    ∀ (q : ℕ → ℝ), (∀ m, q m ∈ Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1 ⊆ closure (Set.range q) →
      (∃ m, q m = 1) →
    ∀ (D : Set ℝ) (y : Z4) (B M : ℝ) (k : ℕ), 0 ≤ B → 0 ≤ M → (k : ℝ) ≤ Vsc χ N →
      (∀ m, (k : ℝ) * q m ∈ D) →
      P {ω | (fun j : D × Z4 => h j.1 j.2 ω) ∈ W05_jointosc_bar D y (Vsc χ N) B k M} ≤
        ENNReal.ofReal (Cb * (1 + B + M) ^ 3 * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2)) := by
  obtain ⟨Ω0, mΩ0, P0, W, hP0, hW, C, hC1, hC⟩ := W05_jointosc_bm hW3
  refine ⟨C, hC1, ?_⟩
  intro χ B6 C6 c4 F Ω _ P _ N h Fl hN hL q hq hqd hq1 D y B M k hB hM hk hD
  set n : ℝ := Vsc χ N with hn
  set u : ℕ → ℝ := fun m => (k : ℝ) * q m with hu
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hu0 : ∀ m, 0 ≤ u m := fun m => mul_nonneg hk0 (hq m).1
  have huk : ∀ m, u m ≤ k := fun m => mul_le_of_le_one_right hk0 (hq m).2
  have hun : ∀ m, u m ∈ Set.Icc 0 n := fun m => ⟨hu0 m, (huk m).trans hk⟩
  set E : Set (ℕ → ℝ) := {g | ∀ m, g m ≤ curve n B (u m) + M ∧
    (u m = k → curve n B k - M ≤ g m)} with hE
  have hEm : MeasurableSet E := by
    have e : E = ⋂ m, ({g : ℕ → ℝ | g m ≤ curve n B (u m) + M} ∩
        ⋂ (_ : u m = k), {g | curve n B k - M ≤ g m}) := by
      ext g
      simp [hE, Set.mem_iInter]
    rw [e]
    refine MeasurableSet.iInter fun m => ?_
    exact (measurableSet_le (measurable_pi_apply _) measurable_const).inter
      (MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_pi_apply _))
  have hXg : IsGaussianProcess (fun m => h (u m) y) P :=
    hL.gaussian.comp_right (fun m => Sum.inl (u m, y))
  have hYg : IsGaussianProcess (fun m => W (u m).toNNReal) P0 :=
    hW.toIsPreBrownianReal.isGaussianProcess.comp_right (fun m => (u m).toNNReal)
  have hlaw : P.map (fun ω m => h (u m) y ω) = P0.map (fun ω m => W (u m).toNNReal ω) := by
    refine W05_jointosc_law _ _ hXg hYg (fun m => hL.centred_h _ _)
      (fun m => hW.toIsPreBrownianReal.integral_eval _) (fun i j => ?_)
    rw [W05_jointosc_cov F hN hL y (hun i) (hun j)]
    have hcov := hW.toIsPreBrownianReal.covariance_eval (u i).toNNReal (u j).toNNReal
    rw [covariance_eq_sub (hYg.hasGaussianLaw_eval i).memLp_two
      (hYg.hasGaussianLaw_eval j).memLp_two, hW.toIsPreBrownianReal.integral_eval,
      zero_mul, sub_zero] at hcov
    simp only [Pi.mul_apply] at hcov
    rw [hcov, NNReal.coe_min, Real.coe_toNNReal _ (hu0 i), Real.coe_toNNReal _ (hu0 j)]
  have hXm : AEMeasurable (fun ω m => h (u m) y ω) P :=
    AEMeasurable.of_eval fun m => (hL.measurable_h _ _).aemeasurable
  have hYm : AEMeasurable (fun ω m => W (u m).toNNReal ω) P0 :=
    AEMeasurable.of_eval fun m => hW.toIsPreBrownianReal.aemeasurable _
  have h1 : P {ω | (fun j : D × Z4 => h j.1 j.2 ω) ∈ W05_jointosc_bar D y n B k M} ≤
      P ((fun ω m => h (u m) y ω) ⁻¹' E) := by
    refine measure_mono fun ω hω m => ?_
    exact hω ⟨u m, hD m⟩ (huk m)
  have h2 : P ((fun ω m => h (u m) y ω) ⁻¹' E) =
      P0 ((fun ω m => W (u m).toNNReal ω) ⁻¹' E) := by
    rw [← Measure.map_apply_of_aemeasurable hXm hEm, hlaw,
      Measure.map_apply_of_aemeasurable hYm hEm]
  refine h1.trans (h2.le.trans (hC n B M k hB hM hk _ ?_))
  filter_upwards [hW.cont] with ω hcont hω
  -- all times in `[0, k]`, by density
  have hcurve : ContinuousOn (fun θ : ℝ => curve n B ((k : ℝ) * θ)) (Set.Icc 0 1) := by
    unfold curve
    refine continuousOn_const.add (continuousOn_const.mul (ContinuousOn.log ?_ fun θ hθ => ?_))
    · exact (continuous_const.add ((continuous_const.mul continuous_id).min
        (continuous_const.sub (continuous_const.mul continuous_id)))).continuousOn
    · have h3 : 0 ≤ (k : ℝ) * θ := mul_nonneg hk0 hθ.1
      have h4 : (k : ℝ) * θ ≤ n := (mul_le_of_le_one_right hk0 hθ.2).trans hk
      have := le_min h3 (sub_nonneg.2 h4)
      positivity
  have hall : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      W ((k : ℝ) * θ).toNNReal ω ≤ curve n B ((k : ℝ) * θ) + M := by
    have hsub : Set.range q ⊆ Set.Icc 0 1 := Set.range_subset_iff.2 hq
    have hcl : closure (Set.range q) = Set.Icc 0 1 :=
      (closure_minimal hsub isClosed_Icc).antisymm hqd
    intro θ hθ
    refine le_on_closure (f := fun θ : ℝ => W ((k : ℝ) * θ).toNNReal ω)
      (g := fun θ : ℝ => curve n B ((k : ℝ) * θ) + M) (s := Set.range q) ?_ ?_ ?_
      (hcl.symm ▸ hθ)
    · rintro _ ⟨m, rfl⟩
      exact (hω m).1
    · exact (hcont.comp (continuous_real_toNNReal.comp
        (continuous_const.mul continuous_id))).continuousOn
    · rw [hcl]
      exact hcurve.add continuousOn_const
  refine ⟨fun v hv => ?_, ?_⟩
  · rcases hk0.eq_or_lt with h0 | h0
    · have hv0 : v = 0 := by
        have : (v : ℝ) = 0 := le_antisymm (h0 ▸ hv) v.coe_nonneg
        exact_mod_cast this
      have h5 := hall 0 ⟨le_rfl, zero_le_one⟩
      rw [mul_zero, Real.toNNReal_zero] at h5
      rw [hv0]
      exact h5
    · have h5 := hall ((v : ℝ) / k) ⟨div_nonneg v.coe_nonneg hk0, (div_le_one h0).2 hv⟩
      rw [mul_div_cancel₀ _ h0.ne', Real.toNNReal_coe] at h5
      exact h5
  · obtain ⟨m, hm⟩ := hq1
    have huk' : u m = k := by rw [hu]; simp [hm]
    have h5 := (hω m).2 huk'
    have e : (u m).toNNReal = (k : ℝ≥0) := by rw [huk', Real.toNNReal_natCast]
    simp only [e] at h5
    exact h5

/-! ### Chaining over nested grids -/

/-- If all the edges along the chain of `p` are small then so is `f p`. -/
theorem W05_jointosc_chain {T : Type} (π : ℕ → T → T) (f : T → ℝ) (p : T)
    (hnest : ∀ i, π i (π (i + 1) p) = π i p)
    (hlim : Tendsto (fun i => f (π i p)) atTop (𝓝 (f p))) (t : ℝ) (ht : 0 ≤ t)
    (hp : 4 * t < |f p|) :
    t < |f (π 0 p)| ∨
      ∃ i : ℕ, t * Real.sqrt (1 / 2) ^ (i + 1) <
        |f (π (i + 1) p) - f (π i (π (i + 1) p))| := by
  by_contra hcon
  rw [not_or, not_exists] at hcon
  obtain ⟨h0, h1⟩ := hcon
  rw [not_lt] at h0
  set r : ℝ := Real.sqrt (1 / 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr34 : r ≤ 3 / 4 := by
    rw [hr, Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsum : ∀ i : ℕ, |f (π i p)| ≤ 4 * t * (1 - r ^ (i + 1)) := by
    intro i
    induction i with
    | zero =>
      rw [zero_add, pow_one]
      nlinarith
    | succ i ih =>
      have h2 := not_lt.1 (h1 i)
      rw [hnest i] at h2
      have h3 := abs_sub_abs_le_abs_sub (f (π (i + 1) p)) (f (π i p))
      have h4 : 0 ≤ t * r ^ (i + 1) := by positivity
      have h5 : 4 * t * (1 - r ^ (i + 1)) + t * r ^ (i + 1) ≤ 4 * t * (1 - r ^ (i + 1 + 1)) := by
        rw [pow_succ r (i + 1)]
        nlinarith
      linarith
  have : |f p| ≤ 4 * t := by
    refine le_of_tendsto' hlim.abs fun i => (hsum i).trans ?_
    have : 0 ≤ r ^ (i + 1) := by positivity
    nlinarith
  linarith

/-- A sum of Gaussian costs over the levels. -/
theorem W05_jointosc_sum (c : ℝ) (hc : 0 < c) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ z : ℝ, 1 ≤ z →
      ∑' i : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (9 * i) * Real.exp (-c * z ^ 2 * 2 ^ i)) ≤
        ENNReal.ofReal (S * Real.exp (-(c / 2) * z ^ 2)) := by
  set a : ℕ → ℝ := fun i => (2 : ℝ) ^ (9 * i) * Real.exp (-(c / 2) * 2 ^ i) with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => by positivity
  set K : ℝ := (Nat.factorial 10 : ℝ) * (2 / c) ^ 10 with hK
  have hsum : Summable a := by
    refine Summable.of_nonneg_of_le ha0 (fun i => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left K)
    set x : ℝ := c / 2 * 2 ^ i with hx
    have hx0 : 0 < x := by positivity
    have h1 := Real.pow_div_factorial_le_exp x hx0.le 10
    have h2 : Real.exp (-x) ≤ (Nat.factorial 10 : ℝ) / x ^ 10 := by
      rw [Real.exp_neg, ← inv_div]
      exact inv_anti₀ (by positivity) h1
    have e : -(c / 2) * 2 ^ i = -x := by rw [hx]; ring
    have h3 : (Nat.factorial 10 : ℝ) / x ^ 10 = K * ((2 : ℝ) ^ (10 * i))⁻¹ := by
      rw [hK, hx, mul_pow, ← pow_mul, mul_comm i 10, div_pow, div_pow]
      field_simp
    rw [ha]
    simp only
    rw [e]
    refine (mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)).trans (le_of_eq ?_)
    have h4 : (2 : ℝ) ^ (10 * i) = 2 ^ (9 * i) * 2 ^ i := by
      rw [← pow_add]; congr 1; ring
    rw [h4, one_div, inv_pow]
    field_simp
  refine ⟨∑' i, a i, tsum_nonneg ha0, fun z hz => ?_⟩
  have hz2 : 1 ≤ z ^ 2 := one_le_pow₀ hz
  have hle : ∀ i : ℕ, (2 : ℝ) ^ (9 * i) * Real.exp (-c * z ^ 2 * 2 ^ i) ≤
      a i * Real.exp (-(c / 2) * z ^ 2) := by
    intro i
    have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
    rw [ha]
    simp only
    rw [mul_assoc ((2 : ℝ) ^ (9 * i)), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : z ^ 2 + 2 ^ i ≤ 2 * (z ^ 2 * 2 ^ i) := by nlinarith
    nlinarith
  refine (ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (hle i)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (ha0 i) (Real.exp_pos _).le)
    (hsum.mul_right _), tsum_mul_right]

/-! ### One edge -/

/-- The first tilt, at the vertex, restricted to the start of the barrier. -/
def W05_jointosc_start (D : Set ℝ) (y : Z4) (n B k a z C0 : ℝ) : Set (D × Z4 → ℝ) :=
  {f | (∀ s : D, (s : ℝ) ≤ k → f (s, y) - a * s ≤ curve n B s + z + 1) ∧
    ∀ s : D, (s : ℝ) = k → |f (s, y) - a * k - curve n B k| ≤ z + C0}

theorem W05_jointosc_start_measurable {D : Set ℝ} (hD : D.Countable) (y : Z4)
    (n B k a z C0 : ℝ) : MeasurableSet (W05_jointosc_start D y n B k a z C0) := by
  have := hD.to_subtype
  have e : W05_jointosc_start D y n B k a z C0 =
      (⋂ s : D, ⋂ (_ : (s : ℝ) ≤ k), {f | f (s, y) - a * s ≤ curve n B s + z + 1}) ∩
        ⋂ s : D, ⋂ (_ : (s : ℝ) = k), {f | |f (s, y) - a * k - curve n B k| ≤ z + C0} := by
    ext f
    simp [W05_jointosc_start, Set.mem_iInter]
  rw [e]
  refine (MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => ?_).inter
    (MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => ?_)
  · exact measurableSet_le ((measurable_pi_apply _).sub_const _) measurable_const
  · exact measurableSet_le
      (((measurable_pi_apply _).sub_const _).sub_const _).abs measurable_const

/-- A finite linear combination of heights, adjoined to a family of heights, is Gaussian. -/
theorem W05_jointosc_gauss {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {χ : ℝ → ℝ}
    {N : ℝ} {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ} (hL : IsLatticeInput χ N P h Fl)
    {J : Type} (tj : J → ℝ) (zj : J → Z4) (c : Fin 4 → ℝ) (tt : Fin 4 → ℝ) (zz : Fin 4 → Z4) :
    IsGaussianProcess (fun o : Option J =>
      o.elim (fun ω => ∑ i, c i * h (tt i) (zz i) ω) (fun j => h (tj j) (zj j))) P := by
  classical
  refine IsGaussianProcess.of_isGaussianProcess hL.gaussian fun o => ?_
  cases o with
  | none =>
    set I : Finset ((ℝ × Z4) ⊕ Z4) := Finset.univ.image fun i => Sum.inl (tt i, zz i) with hI
    have hmem : ∀ i, Sum.inl (tt i, zz i) ∈ I := fun i =>
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    refine ⟨I, ∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ)
      ⟨Sum.inl (tt i, zz i), hmem i⟩, fun ω => ?_⟩
    simp
  | some j =>
    refine ⟨{Sum.inl (tj j, zj j)}, ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ({Sum.inl (tj j, zj j)} : Finset ((ℝ × Z4) ⊕ Z4)) => ℝ)
      ⟨Sum.inl (tj j, zj j), Finset.mem_singleton_self _⟩, fun ω => ?_⟩
    rfl

/-- The barrier together with one large edge. -/
theorem W05_jointosc_edge (hP : P08_tilt) {χ : ℝ → ℝ} {B6 C6 c4 : ℝ}
    (F : W04_edge_Facts χ B6 C6 c4) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ} (hN : 0 ≤ N) {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}
    (hL : IsLatticeInput χ N P h Fl) {D : Set ℝ} (hDc : D.Countable)
    (hDn : ∀ s ∈ D, s ∈ Set.Icc 0 (Vsc χ N)) (y : Z4) (B a z C0 : ℝ) (k : ℕ)
    (hk : (k : ℝ) ≤ Vsc χ N) (hz : 0 ≤ z) (ha0 : 0 ≤ a)
    (c : Fin 4 → ℝ) (tt : Fin 4 → ℝ) (zz : Fin 4 → Z4) (U : Ω → ℝ)
    (hU : ∀ ω, U ω = ∑ i, c i * h (tt i) (zz i) ω)
    (σ κ t : ℝ) (hσ : 0 < σ) (hκ : 0 ≤ κ) (ht : 0 ≤ t) (ha2 : a ≤ 2)
    (hvar : ∫ ω, U ω ^ 2 ∂P ≤ σ)
    (hcov : ∀ r ∈ Set.Icc (0 : ℝ) k, |∫ ω, U ω * h r y ω ∂P| ≤ κ) (hκt : 4 * κ ≤ t)
    (bar : ℝ) (hbar : ∀ M, 0 ≤ M →
      P {ω | (fun j : D × Z4 => h j.1 j.2 ω) ∈ W05_jointosc_bar D y (Vsc χ N) B k M} ≤
        ENNReal.ofReal (bar * (1 + B + M) ^ 3)) :
    ∫⁻ ω in {ω | (fun j : D × Z4 => h j.1 j.2 ω) ∈
          W05_jointosc_start D y (Vsc χ N) B k a z C0 ∧ t < |U ω|},
        ENNReal.ofReal (Real.exp (a * h k y ω - a ^ 2 * k / 2)) ∂P ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (8 * σ))) *
        ENNReal.ofReal (bar * (1 + B + (z + 1 + |C0| + t / (2 * σ) * κ)) ^ 3) := by
  set n : ℝ := Vsc χ N with hn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hkI : (k : ℝ) ∈ Set.Icc 0 n := ⟨hk0, hk⟩
  have hDco := hDc.to_subtype
  set lam : ℝ := t / (2 * σ) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  set M : ℝ := z + 1 + |C0| + lam * κ with hM
  have hM0 : 0 ≤ M := by positivity
  set X : D × Z4 → Ω → ℝ := fun j => h j.1 j.2 with hX
  have hXm : ∀ j, Measurable (X j) := fun j => hL.measurable_h _ _
  have hUm : Measurable U := by
    have e : U = fun ω => ∑ i, c i * h (tt i) (zz i) ω := funext hU
    rw [e]
    exact Finset.measurable_sum _ fun i _ => (hL.measurable_h _ _).const_mul _
  have hhm : ∀ s x, MemLp (h s x) 2 P := fun s x => W05_jointosc_memLp hL s x
  have hUL : MemLp U 2 P := by
    have e : U = fun ω => ∑ i, c i * h (tt i) (zz i) ω := funext hU
    rw [e]
    exact memLp_finsetSum _ fun i _ => (hhm _ _).const_mul _
  have hU0 : ∫ ω, U ω ∂P = 0 := by
    simp only [hU]
    rw [integral_finsetSum _ fun i _ => ((hhm _ _).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hL.centred_h, mul_zero]
  have hcv : ∀ (V W : Ω → ℝ), MemLp V 2 P → MemLp W 2 P → ∫ ω, W ω ∂P = 0 →
      covariance V W P = ∫ ω, V ω * W ω ∂P := by
    intro V W hV hW h0
    rw [covariance_eq_sub hV hW, h0, mul_zero, sub_zero]
    rfl
  -- the first tilt, at the vertex
  set X1 : Option (D × Z4) → Ω → ℝ := fun o => o.elim U X with hX1
  have hX1m : ∀ o, Measurable (X1 o) := fun o => by
    cases o with
    | none => exact hUm
    | some j => exact hXm j
  have hX10 : ∀ o, ∫ ω, X1 o ω ∂P = 0 := fun o => by
    cases o with
    | none => exact hU0
    | some j => exact hL.centred_h _ _
  have hg1 : IsGaussianProcess (fun o : Option (Option (D × Z4)) => o.elim (h k y) X1) P := by
    classical
    refine IsGaussianProcess.of_isGaussianProcess
      (W05_jointosc_gauss hL (J := Option (D × Z4))
        (fun o => o.elim (k : ℝ) fun j => (j.1 : ℝ)) (fun o => o.elim y fun j => j.2) c tt zz)
      fun o => ?_
    have key : ∀ (o' : Option (Option (D × Z4))) (V : Ω → ℝ),
        (∀ ω, V ω = (o'.elim (fun ω => ∑ i, c i * h (tt i) (zz i) ω)
          (fun j => h (j.elim (k : ℝ) fun j => (j.1 : ℝ)) (j.elim y fun j => j.2))) ω) →
        ∃ I : Finset (Option (Option (D × Z4))), ∃ L : (I → ℝ) →L[ℝ] ℝ, ∀ ω, V ω =
          L (I.restrict (fun i => (i.elim (fun ω => ∑ i, c i * h (tt i) (zz i) ω)
            (fun j => h (j.elim (k : ℝ) fun j => (j.1 : ℝ)) (j.elim y fun j => j.2))) ω)) := by
      intro o' V hV
      exact ⟨{o'}, ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ({o'} : Finset (Option (Option (D × Z4)))) => ℝ)
        ⟨o', Finset.mem_singleton_self _⟩, hV⟩
    rcases o with _ | _ | j
    · exact key (some none) _ fun ω => rfl
    · exact key none _ fun ω => hU ω
    · exact key (some (some j)) _ fun ω => rfl
  have hvark : variance (h k y) P = k := by
    rw [variance_of_integral_eq_zero (hhm _ _).aestronglyMeasurable.aemeasurable
      (hL.centred_h _ _)]
    simp only [sq]
    rw [W05_jointosc_cov F hN hL y hkI hkI, min_self]
  set S1 : Set (Option (D × Z4) → ℝ) :=
    {f | (fun j => f (some j)) ∈ W05_jointosc_start D y n B k a z C0 ∧ t < |f none|} with hS1
  have hS1m : MeasurableSet S1 := by
    have hπ : Measurable fun (f : Option (D × Z4) → ℝ) (j : D × Z4) => f (some j) :=
      Measurable.of_eval fun j => measurable_pi_apply (some j)
    refine (hπ (W05_jointosc_start_measurable hDc y n B k a z C0)).inter ?_
    exact measurableSet_lt measurable_const (measurable_pi_apply _).abs
  have h1 := W05_jointosc_tilt hP P X1 (h k y) hg1 hX1m (hL.measurable_h _ _) hX10
    (hL.centred_h _ _) a S1 hS1m
  rw [hvark] at h1
  change ∫⁻ ω in {ω | (fun o => X1 o ω) ∈ S1}, _ ∂P ≤ _
  rw [h1]
  -- the shifted event
  have hshift : {ω | (fun o => X1 o ω + a * covariance (X1 o) (h k y) P) ∈ S1} ⊆
      {ω | (fun j => X j ω) ∈ W05_jointosc_bar D y n B k (z + 1 + |C0|) ∧ t / 2 < U ω} ∪
      {ω | (fun j => X j ω) ∈ W05_jointosc_bar D y n B k (z + 1 + |C0|) ∧ t / 2 < -U ω} := by
    intro ω hω
    obtain ⟨⟨hs1, hs2⟩, hbig⟩ := hω
    have hXk : ∀ s : D, (s : ℝ) ≤ k →
        X1 (some (s, y)) ω + a * covariance (X1 (some (s, y))) (h k y) P = h s y ω + a * s := by
      intro s hs
      change h s y ω + a * covariance (h s y) (h k y) P = _
      rw [hcv _ _ (hhm _ _) (hhm _ _) (hL.centred_h _ _),
        W05_jointosc_cov F hN hL y (hDn s s.2) hkI, min_eq_left hs]
    have hbarrier : (fun j => X j ω) ∈ W05_jointosc_bar D y n B k (z + 1 + |C0|) := by
      intro s hs
      have e := hXk s hs
      refine ⟨?_, fun hsk => ?_⟩
      · have h3 := hs1 s hs
        simp only [e] at h3
        change h s y ω ≤ _
        have := abs_nonneg C0
        linarith
      · have h3 := hs2 s hsk
        simp only [e] at h3
        rw [hsk] at h3
        have h4 := (abs_le.1 h3).1
        change _ ≤ h s y ω
        rw [hsk]
        have := le_abs_self C0
        linarith
    have hshiftU : |a * covariance U (h k y) P| ≤ t / 2 := by
      rw [hcv _ _ hUL (hhm _ _) (hL.centred_h _ _), abs_mul, abs_of_nonneg ha0]
      have h5 := hcov k ⟨hk0, le_rfl⟩
      have h6 : a * |∫ ω, U ω * h k y ω ∂P| ≤ 2 * κ := mul_le_mul ha2 h5 (abs_nonneg _) zero_le_two
      linarith
    have hU2 : t / 2 < |U ω| := by
      have h7 : t < |U ω + a * covariance U (h k y) P| := hbig
      have h8 := abs_add_le (U ω) (a * covariance U (h k y) P)
      linarith
    rcases lt_abs.1 hU2 with h9 | h9
    · exact Or.inl ⟨hbarrier, h9⟩
    · exact Or.inr ⟨hbarrier, h9⟩
  -- the second tilt, on the edge
  have hsecond : ∀ (ε : ℝ) (V : Ω → ℝ), (ε = 1 ∨ ε = -1) → (∀ ω, V ω = ε * U ω) →
      P {ω | (fun j => X j ω) ∈ W05_jointosc_bar D y n B k (z + 1 + |C0|) ∧ t / 2 < V ω} ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / (8 * σ))) *
          ENNReal.ofReal (bar * (1 + B + M) ^ 3) := by
    intro ε V hε hV
    have hVe : V = fun ω => ε * U ω := funext hV
    have hVm : Measurable V := by rw [hVe]; exact hUm.const_mul _
    have hVL : MemLp V 2 P := by rw [hVe]; exact hUL.const_mul _
    have hV0 : ∫ ω, V ω ∂P = 0 := by rw [hVe, integral_const_mul, hU0, mul_zero]
    have hε2 : ε ^ 2 = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
    have hεa : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
    have hvarV : variance V P ≤ σ := by
      rw [variance_of_integral_eq_zero hVm.aemeasurable hV0]
      simp only [hV, mul_pow, hε2, one_mul]
      exact hvar
    have hg2 : IsGaussianProcess (fun o : Option (D × Z4) => o.elim V X) P := by
      have h10 := W05_jointosc_gauss hL (J := D × Z4) (fun j => (j.1 : ℝ)) (fun j => j.2)
        (fun i => ε * c i) tt zz
      have e : (fun ω => ∑ i, ε * c i * h (tt i) (zz i) ω) = V := by
        funext ω
        rw [hV, hU, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e] at h10
      exact h10
    have h2 := W05_jointosc_tilt hP P X V hg2 hXm hVm (fun j => hL.centred_h _ _) hV0 lam
      (W05_jointosc_bar D y n B k (z + 1 + |C0|)) (W05_jointosc_bar_measurable hDc _ _ _ _ _)
    set A : Set Ω := {ω | (fun j => X j ω) ∈ W05_jointosc_bar D y n B k (z + 1 + |C0|)} with hA
    have hAm : MeasurableSet A :=
      Measurable.of_eval hXm (W05_jointosc_bar_measurable hDc _ _ _ _ _)
    have h3 : P {ω | (fun j => X j ω) ∈ W05_jointosc_bar D y n B k (z + 1 + |C0|) ∧ t / 2 < V ω}
        ≤ ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-t ^ 2 / (8 * σ))) *
          ENNReal.ofReal (Real.exp (lam * V ω - lam ^ 2 * variance V P / 2)) ∂P := by
      have hTm : MeasurableSet {ω | t / 2 < V ω} := measurableSet_lt measurable_const hVm
      have e : {ω | (fun j => X j ω) ∈ W05_jointosc_bar D y n B k (z + 1 + |C0|) ∧ t / 2 < V ω}
          = {ω | t / 2 < V ω} ∩ A := by
        ext ω
        exact and_comm
      rw [e, ← Measure.restrict_apply hTm, ← lintegral_indicator_one hTm]
      refine lintegral_mono fun ω => ?_
      by_cases hω : t / 2 < V ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω | t / 2 < V ω} from hω), Pi.one_apply,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.one_le_ofReal,
          Real.one_le_exp_iff]
        have h4 : lam * (t / 2) ≤ lam * V ω := mul_le_mul_of_nonneg_left hω.le hlam0
        have h5 : lam ^ 2 * variance V P ≤ lam ^ 2 * σ :=
          mul_le_mul_of_nonneg_left hvarV (sq_nonneg _)
        have e1 : lam * (t / 2) = 2 * (t ^ 2 / (8 * σ)) := by
          rw [hlam]; field_simp; ring
        have e2 : lam ^ 2 * σ / 2 = t ^ 2 / (8 * σ) := by
          rw [hlam]; field_simp; ring
        have e3 : -t ^ 2 / (8 * σ) = -(t ^ 2 / (8 * σ)) := by ring
        rw [e3]
        linarith
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | t / 2 < V ω} from hω)]
        exact zero_le
    refine h3.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2]
    refine mul_le_mul' le_rfl ((measure_mono fun ω hω => ?_).trans (hbar M hM0))
    intro s hs
    have h6 := hω s hs
    have h7 : |lam * covariance (X (s, y)) V P| ≤ lam * κ := by
      rw [abs_mul, abs_of_nonneg hlam0]
      refine mul_le_mul_of_nonneg_left ?_ hlam0
      change |covariance (h s y) V P| ≤ κ
      rw [hcv _ _ (hhm _ _) hVL hV0]
      have e : ∫ ω, h s y ω * V ω ∂P = ε * ∫ ω, U ω * h s y ω ∂P := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun ω => by
          change h s y ω * V ω = ε * (U ω * h s y ω)
          rw [hV]; ring)
      rw [e, abs_mul, hεa, one_mul]
      exact hcov s ⟨(hDn s s.2).1, hs⟩
    have h8 := abs_le.1 h7
    refine ⟨?_, fun hsk => ?_⟩
    · have h9 := h6.1
      change h s y ω ≤ curve n B s + M
      change h s y ω + lam * covariance (X (s, y)) V P ≤ curve n B s + (z + 1 + |C0|) at h9
      rw [hM]
      linarith
    · have h9 := h6.2 hsk
      change curve n B k - M ≤ h s y ω
      change curve n B k - (z + 1 + |C0|) ≤ h s y ω + lam * covariance (X (s, y)) V P at h9
      rw [hM]
      linarith
  refine (measure_mono hshift).trans ((measure_union_le _ _).trans ?_)
  have h1' := hsecond 1 U (Or.inl rfl) fun ω => (one_mul _).symm
  have h2' := hsecond (-1) (fun ω => -U ω) (Or.inr rfl) fun ω => by ring
  refine (add_le_add h1' h2').trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  ring

/-! ### A process over nested grids -/

/-- The barrier together with a large value of a process given on nested grids, whose edges
have variance `O(4^{-i})` and covariance `O(2^{-i})` with the height at the vertex. -/
theorem W05_jointosc_process (hP : P08_tilt) (σ0 κ0 C0 Cb : ℝ) (hσ : 0 < σ0) (hκ : 0 ≤ κ0)
    (hCb : 0 ≤ Cb) :
    ∃ C c Z0 : ℝ, 0 ≤ C ∧ 0 < c ∧ 1 ≤ Z0 ∧
    ∀ (χ : ℝ → ℝ) (B6 C6 c4 : ℝ), W04_edge_Facts χ B6 C6 c4 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℝ)
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), 0 ≤ N → IsLatticeInput χ N P h Fl →
    ∀ (D : Set ℝ), D.Countable → (∀ s ∈ D, s ∈ Set.Icc 0 (Vsc χ N)) →
    ∀ (y : Z4) (B a z : ℝ) (k : ℕ), 0 ≤ B → 0 ≤ a → a ≤ 2 → Z0 ≤ z → (k : ℝ) ≤ Vsc χ N →
      (∀ M, 0 ≤ M →
        P {ω | (fun j : D × Z4 => h j.1 j.2 ω) ∈ W05_jointosc_bar D y (Vsc χ N) B k M} ≤
          ENNReal.ofReal (Cb * (1 + B + M) ^ 3 * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2))) →
    ∀ (T : Type) (π : ℕ → T → T) (E : ℕ → Finset T) (f : T → Ω → ℝ),
      (∀ i p, π i (π (i + 1) p) = π i p) → (∀ i p, π i p ∈ E i) →
      (∀ i, ((E i).card : ℝ) ≤ 2 * 2 ^ (6 * i)) →
      (∀ ω p, Tendsto (fun i => f (π i p) ω) atTop (𝓝 (f p ω))) →
      (∀ e ∈ E 0, ∃ (c' tt : Fin 4 → ℝ) (zz : Fin 4 → Z4),
        (∀ ω, f e ω = ∑ j, c' j * h (tt j) (zz j) ω) ∧ ∫ ω, f e ω ^ 2 ∂P ≤ σ0 ∧
        ∀ r ∈ Set.Icc (0 : ℝ) k, |∫ ω, f e ω * h r y ω ∂P| ≤ κ0) →
      (∀ i, ∀ e ∈ E (i + 1), ∃ (c' tt : Fin 4 → ℝ) (zz : Fin 4 → Z4),
        (∀ ω, f e ω - f (π i e) ω = ∑ j, c' j * h (tt j) (zz j) ω) ∧
        ∫ ω, (f e ω - f (π i e) ω) ^ 2 ∂P ≤ σ0 / 4 ^ (i + 1) ∧
        ∀ r ∈ Set.Icc (0 : ℝ) k,
          |∫ ω, (f e ω - f (π i e) ω) * h r y ω ∂P| ≤ κ0 / 2 ^ (i + 1)) →
      ∫⁻ ω in {ω | (fun j : D × Z4 => h j.1 j.2 ω) ∈
            W05_jointosc_start D y (Vsc χ N) B k a z C0 ∧ ∃ p, z / 8 < |f p ω|},
          ENNReal.ofReal (Real.exp (a * h k y ω - a ^ 2 * k / 2)) ∂P ≤
        ENNReal.ofReal (C * (1 + B + z) ^ 3 * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) *
          Real.exp (-c * z ^ 2)) := by
  set c1 : ℝ := 1 / (8192 * σ0) with hc1
  have hc10 : 0 < c1 := by positivity
  obtain ⟨S, hS0, hS⟩ := W05_jointosc_sum c1 hc10
  set K : ℝ := 2 + |C0| + κ0 / (64 * σ0) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨4 * Cb * K ^ 3 * S, c1 / 2, max 1 (128 * κ0), by positivity, by positivity,
    le_max_left _ _, ?_⟩
  intro χ B6 C6 c4 F Ω _ P _ N h Fl hN hL D hDc hDn y B a z k hB ha0 ha2 hz hk hbar T π E f
    hnest hmem hcard hlim h0 h1
  have hz1 : 1 ≤ z := (le_max_left _ _).trans hz
  have hz0 : 0 ≤ z := by linarith
  have hzκ : 128 * κ0 ≤ z := (le_max_right _ _).trans hz
  set r : ℝ := Real.sqrt (1 / 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by
    rw [hr, Real.sqrt_le_one]
    norm_num
  have hr12 : 1 / 2 ≤ r := by
    rw [hr]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hrsq : r ^ 2 = 1 / 2 := by
    rw [hr, Real.sq_sqrt]
    norm_num
  set X : ℝ := (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) with hXdef
  have hX0 : 0 ≤ X := by positivity
  -- the edges of one level
  set d : ℕ → T → Ω → ℝ := fun i e ω => match i with
    | 0 => f e ω
    | i + 1 => f e ω - f (π i e) ω with hd
  set g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (a * h k y ω - a ^ 2 * k / 2)) with hg
  set A : ℕ → T → Set Ω := fun i e => {ω | (fun j : D × Z4 => h j.1 j.2 ω) ∈
    W05_jointosc_start D y (Vsc χ N) B k a z C0 ∧ z / 32 * r ^ i < |d i e ω|} with hA
  have hcover : {ω | (fun j : D × Z4 => h j.1 j.2 ω) ∈
        W05_jointosc_start D y (Vsc χ N) B k a z C0 ∧ ∃ p, z / 8 < |f p ω|} ⊆
      ⋃ i, ⋃ e ∈ E i, A i e := by
    rintro ω ⟨hs, p, hp⟩
    have h2 := W05_jointosc_chain π (fun q => f q ω) p (fun i => hnest i p) (hlim ω p)
      (z / 32) (by positivity) (by linarith)
    rw [Set.mem_iUnion]
    rcases h2 with h2 | ⟨i, h2⟩
    · refine ⟨0, Set.mem_iUnion₂.2 ⟨π 0 p, hmem 0 p, hs, ?_⟩⟩
      rw [pow_zero, mul_one]
      exact h2
    · exact ⟨i + 1, Set.mem_iUnion₂.2 ⟨π (i + 1) p, hmem (i + 1) p, hs, h2⟩⟩
  set β : ℕ → ℝ := fun i => 2 * Real.exp (-c1 * z ^ 2 * 2 ^ i) *
    (Cb * K ^ 3 * (1 + B + z) ^ 3 * 2 ^ (3 * i) * X) with hβ
  have hβ0 : ∀ i, 0 ≤ β i := fun i => by positivity
  have hedge : ∀ i, ∀ e ∈ E i, ∫⁻ ω in A i e, g ω ∂P ≤ ENNReal.ofReal (β i) := by
    intro i e he
    have hrep : ∃ (c' tt : Fin 4 → ℝ) (zz : Fin 4 → Z4),
        (∀ ω, d i e ω = ∑ j, c' j * h (tt j) (zz j) ω) ∧ ∫ ω, d i e ω ^ 2 ∂P ≤ σ0 / 4 ^ i ∧
        ∀ s ∈ Set.Icc (0 : ℝ) k, |∫ ω, d i e ω * h s y ω ∂P| ≤ κ0 / 2 ^ i := by
      cases i with
      | zero => simpa [hd] using h0 e he
      | succ i => exact h1 i e he
    obtain ⟨c', tt, zz, hU, hvar, hcov⟩ := hrep
    set σ : ℝ := σ0 / 4 ^ i with hσdef
    set κ : ℝ := κ0 / 2 ^ i with hκdef
    set t : ℝ := z / 32 * r ^ i with htdef
    have hσ0' : 0 < σ := by positivity
    have hκ0' : 0 ≤ κ := by positivity
    have ht0 : 0 ≤ t := by positivity
    have h2i : (0 : ℝ) < 2 ^ i := by positivity
    have h4i : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by
      rw [← mul_pow]; norm_num
    have hrpow : (1 / 2 : ℝ) ^ i ≤ r ^ i := pow_le_pow_left₀ (by norm_num) hr12 i
    have hκt : 4 * κ ≤ t := by
      have h2 : 4 * κ0 ≤ z / 32 := by linarith
      calc 4 * κ = 4 * κ0 * (1 / 2) ^ i := by
            rw [hκdef, div_pow, one_pow]; ring
        _ ≤ z / 32 * r ^ i := mul_le_mul h2 hrpow (by positivity) (by positivity)
    have h3 := W05_jointosc_edge hP F hN hL hDc hDn y B a z C0 k hk hz0 ha0 c' tt zz (d i e)
      hU σ κ t hσ0' hκ0' ht0 ha2 hvar hcov hκt (Cb * X) (fun M hM => by
        refine (hbar M hM).trans (le_of_eq ?_)
        rw [hXdef]; ring_nf)
    refine h3.trans ?_
    have ht2 : t ^ 2 = z ^ 2 / 1024 * (1 / 2) ^ i := by
      rw [htdef, mul_pow, ← pow_mul, mul_comm i 2, pow_mul, hrsq]; ring
    have hexp : -t ^ 2 / (8 * σ) = -c1 * z ^ 2 * 2 ^ i := by
      rw [ht2, hσdef, hc1, h4i, div_pow, one_pow]
      field_simp
      ring
    have hshift : t / (2 * σ) * κ ≤ z * (κ0 / (64 * σ0)) * 2 ^ i := by
      have e : t / (2 * σ) * κ = z * (κ0 / (64 * σ0)) * 2 ^ i * r ^ i := by
        rw [htdef, hσdef, hκdef, h4i]
        field_simp
        ring
      rw [e]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0 hr1)
    have hsize : 1 + B + (z + 1 + |C0| + t / (2 * σ) * κ) ≤ K * (1 + B + z) * 2 ^ i := by
      have h2i1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
      have hbase : 1 ≤ 1 + B + z := by linarith
      have h4 : 1 + B + z + 1 ≤ 2 * (1 + B + z) * 2 ^ i := by
        have := le_mul_of_one_le_right (show 0 ≤ 2 * (1 + B + z) by linarith) h2i1
        linarith
      have h5 : |C0| ≤ |C0| * (1 + B + z) * 2 ^ i := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right (abs_nonneg _)
          (one_le_mul_of_one_le_of_one_le hbase h2i1)
      have h6 : z * (κ0 / (64 * σ0)) * 2 ^ i ≤ κ0 / (64 * σ0) * (1 + B + z) * 2 ^ i := by
        rw [mul_comm z]
        gcongr
        linarith
      have e : K * (1 + B + z) * 2 ^ i = 2 * (1 + B + z) * 2 ^ i +
          |C0| * (1 + B + z) * 2 ^ i + κ0 / (64 * σ0) * (1 + B + z) * 2 ^ i := by
        rw [hK]; ring
      rw [e]
      linarith
    have hsize0 : 0 ≤ 1 + B + (z + 1 + |C0| + t / (2 * σ) * κ) := by positivity
    rw [hexp, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hβ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h7 := pow_le_pow_left₀ hsize0 hsize 3
    have e : Cb * K ^ 3 * (1 + B + z) ^ 3 * 2 ^ (3 * i) * X =
        Cb * X * (K * (1 + B + z) * 2 ^ i) ^ 3 := by
      rw [mul_comm 3 i, pow_mul]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h7 (by positivity)
  have hlevel : ∀ i, ∫⁻ ω in ⋃ e ∈ E i, A i e, g ω ∂P ≤
      ENNReal.ofReal (4 * Cb * K ^ 3 * (1 + B + z) ^ 3 * X) *
        ENNReal.ofReal (2 ^ (9 * i) * Real.exp (-c1 * z ^ 2 * 2 ^ i)) := by
    intro i
    have h2 : ∫⁻ ω in ⋃ e ∈ E i, A i e, g ω ∂P ≤ ∑ e ∈ E i, ∫⁻ ω in A i e, g ω ∂P := by
      rw [← Finset.set_biUnion_coe, Set.biUnion_eq_iUnion]
      refine (lintegral_iUnion_le _ _).trans_eq ?_
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (E i) fun e => ∫⁻ ω in A i e, g ω ∂P
    refine h2.trans ((Finset.sum_le_sum (hedge i)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_right (hcard i) (hβ0 i)).trans (le_of_eq ?_)
    have e : (2 : ℝ) ^ (9 * i) = 2 ^ (6 * i) * 2 ^ (3 * i) := by
      rw [← pow_add]; congr 1; ring
    rw [hβ, e]
    ring
  refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le _ _).trans ?_)
  refine (ENNReal.tsum_le_tsum hlevel).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (hS z hz1)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-! ### The two grids -/

private theorem W05_jointosc_floor_div (v : ℝ) (i : ℕ) :
    ⌊v * 4 ^ (i + 1)⌋ / 4 = ⌊v * 4 ^ i⌋ := by
  have h := Int.floor_div_natCast (v * 4 ^ (i + 1)) 4
  have e : v * 4 ^ (i + 1) / ((4 : ℕ) : ℝ) = v * 4 ^ i := by
    push_cast
    rw [pow_succ]; ring
  rw [e] at h
  simpa using h.symm

private theorem W05_jointosc_floor_mem {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    ⌊v * 4 ^ i⌋ ∈ Finset.Icc (0 : ℤ) (4 ^ i) := by
  rw [Finset.mem_Icc]
  refine ⟨Int.floor_nonneg.2 (mul_nonneg hv.1 (by positivity)), ?_⟩
  have h : v * 4 ^ i ≤ (((4 : ℤ) ^ i : ℤ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) hv.2
  exact (Int.floor_le_floor h).trans_eq (Int.floor_intCast _)

private theorem W05_jointosc_floor_close {v w : ℝ} {i : ℕ} (h : ⌊v * 4 ^ i⌋ = ⌊w * 4 ^ i⌋) :
    |v - w| ≤ (1 / 4) ^ i := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ i)] at h1
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  exact h1.le

/-- Representatives of nested cells. -/
private theorem W05_jointosc_reps {T K : Type} [Nonempty T] (cell : ℕ → T → K) (up : K → K)
    (hup : ∀ i p, up (cell (i + 1) p) = cell i p) :
    ∃ π : ℕ → T → T, (∀ i p, cell i (π i p) = cell i p) ∧
      (∀ i p, π i (π (i + 1) p) = π i p) ∧
      (∀ i (s : Finset K), (∀ p, cell i p ∈ s) →
        ∃ E : Finset T, (∀ p, π i p ∈ E) ∧ E.card ≤ s.card ∧ ∀ e ∈ E, e ∈ Set.range (π i)) := by
  classical
  refine ⟨fun i p => Function.invFun (cell i) (cell i p), ?_, ?_, ?_⟩
  · exact fun i p => Function.invFun_eq ⟨p, rfl⟩
  · intro i p
    have h : cell (i + 1) (Function.invFun (cell (i + 1)) (cell (i + 1) p)) = cell (i + 1) p :=
      Function.invFun_eq ⟨p, rfl⟩
    change Function.invFun (cell i) (cell i _) = _
    rw [← hup i (Function.invFun (cell (i + 1)) (cell (i + 1) p)), h, hup]
  · intro i s hs
    refine ⟨(s.filter fun c => ∃ p, cell i p = c).image (Function.invFun (cell i)), ?_, ?_, ?_⟩
    · intro p
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hs p, p, rfl⟩)
    · exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
    · intro e he
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨_, p, rfl⟩ := Finset.mem_filter.1 hc
      exact ⟨p, rfl⟩

/-! ### The estimate -/

theorem W05_jointosc_holds (h3 : S03_origin) (h4 : S04_lower) (h6 : S06_scalebounds)
    (h7 : S07_kappa) (hW3 : W03_curveDensity) (hW4 : W04_edge) (hP : P08_tilt) :
    W05_jointosc := by
  intro χ hχ C0
  obtain ⟨B6, C6, c4, F⟩ := W04_edge_facts h3 h6 h4 h7 χ hχ
  obtain ⟨C4', hC4'⟩ := hW4 χ hχ
  set C4 : ℝ := max C4' 0 with hC4def
  have hC40 : 0 ≤ C4 := le_max_right _ _
  set σ0 : ℝ := 20 * C4 + 4 with hσ0def
  set κ0 : ℝ := 6 * C4 with hκ0def
  have hσ0 : 0 < σ0 := by positivity
  have hκ0 : 0 ≤ κ0 := by positivity
  obtain ⟨Cb, hCb1, hbarrier⟩ := W05_jointosc_barrier hW3
  obtain ⟨C, c, Z0, hC0', hc0, hZ0, hproc⟩ :=
    W05_jointosc_process hP σ0 κ0 C0 Cb hσ0 hκ0 (by linarith)
  -- bounded oscillation
  set C1 : ℝ := Cb * (2 + |C0|) ^ 3 * Real.exp (c * Z0 ^ 2) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  refine ⟨C1 + 2 * C, c, 3, hc0, ?_⟩
  filter_upwards [hC4', eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (Real.exp (B6 + C6 / 2 + 1))] with N hN4 hN1 hNbig
  intro Ω _ P _ h Fl hL B hB k hk q y hy z n a k'
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hn1 : 1 ≤ n := by
    have h1 := F.log_le_Vsc hN1
    have h2 := Real.log_le_log (Real.exp_pos _) hNbig
    rw [Real.log_exp] at h2
    change 1 ≤ Vsc χ N
    linarith
  have ha : 0 ≤ a ∧ a ≤ 2 := by
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hlogn : Real.log n ≤ n := by
      have := Real.log_le_sub_one_of_pos hn0
      linarith
    have e : a = 2 - 3 / 4 * (Real.log n / n) := by
      change mlat n / n = _
      unfold mlat
      field_simp
    have h1 : Real.log n / n ≤ 1 := (div_le_one hn0).2 hlogn
    have h2 : 0 ≤ Real.log n / n := div_nonneg hlog0 hn0.le
    constructor <;> linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk'n : k' ≤ n := min_le_right _ _
  have hk'k : k' ≤ k + 1 := min_le_left _ _
  have hkk' : (k : ℝ) ≤ k' := le_min (by linarith) hk
  have hk'0 : 0 ≤ k' := hk0.trans hkk'
  set ℓ : ℕ := side N k with hℓdef
  have hℓ1 : 1 ≤ ℓ := le_max_left 1 _
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  -- the parameters of the two processes
  let T1 : Type := {p : Z4 × ℝ // p.1 ∈ boxAt ℓ q ∧ p.2 ∈ Set.Icc 0 k'}
  let T2 : Type := {s : ℝ // s ∈ Set.Icc (k : ℝ) k'}
  have : Nonempty T1 := ⟨⟨(y, 0), hy, le_rfl, hk'0⟩⟩
  have : Nonempty T2 := ⟨⟨k, le_rfl, hkk'⟩⟩
  set v : ℝ → ℝ := fun s => clockv k' s with hv
  have hvI : ∀ s ≤ k', v s ∈ Set.Icc (0 : ℝ) 1 := fun s hs =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  let cell1 : ℕ → T1 → (Fin 4 → ℤ) × ℤ := fun i p =>
    (fun j => (p.1.1 j - ℓ * q j) * 2 ^ i / ℓ, ⌊v p.1.2 * 4 ^ i⌋)
  let up1 : (Fin 4 → ℤ) × ℤ → (Fin 4 → ℤ) × ℤ := fun c => (fun j => c.1 j / 2, c.2 / 4)
  have hup1 : ∀ i p, up1 (cell1 (i + 1) p) = cell1 i p := by
    intro i p
    refine Prod.ext (funext fun j => ?_) (W05_jointosc_floor_div _ _)
    change (p.1.1 j - ℓ * q j) * 2 ^ (i + 1) / ℓ / 2 = (p.1.1 j - ℓ * q j) * 2 ^ i / ℓ
    rw [Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _), pow_succ, ← mul_assoc,
      Int.mul_ediv_mul_of_pos_left _ _ two_pos]
  let cell2 : ℕ → T2 → ℤ := fun i s => ⌊(s.1 - k) * 4 ^ i⌋
  have hup2 : ∀ i s, cell2 (i + 1) s / 4 = cell2 i s := fun i s => W05_jointosc_floor_div _ _
  obtain ⟨π1, hc1, hn1', hE1⟩ := W05_jointosc_reps cell1 up1 hup1
  obtain ⟨π2, hc2, hn2', hE2⟩ := W05_jointosc_reps cell2 (fun c => c / 4) hup2
  -- the finite grids
  have hgrid1 : ∀ i, ∃ E : Finset T1, (∀ p, π1 i p ∈ E) ∧ (E.card : ℝ) ≤ 2 * 2 ^ (6 * i) := by
    intro i
    set s : Finset ((Fin 4 → ℤ) × ℤ) :=
      (Fintype.piFinset fun _ : Fin 4 => Finset.Ico (0 : ℤ) (2 ^ i)) ×ˢ
        Finset.Icc (0 : ℤ) (4 ^ i) with hs
    have hmem : ∀ p, cell1 i p ∈ s := by
      intro p
      refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => ?_,
        W05_jointosc_floor_mem (hvI _ p.2.2.2) i⟩
      have h1 := p.2.1 j
      have hℓz : (0 : ℤ) < ℓ := by exact_mod_cast hℓ1
      rw [Finset.mem_Ico]
      change 0 ≤ (p.1.1 j - ℓ * q j) * 2 ^ i / ℓ ∧ (p.1.1 j - ℓ * q j) * 2 ^ i / ℓ < 2 ^ i
      refine ⟨Int.ediv_nonneg (mul_nonneg (by omega) (by positivity)) hℓz.le, ?_⟩
      refine Int.ediv_lt_of_lt_mul hℓz ?_
      rw [mul_comm ((2 : ℤ) ^ i)]
      exact mul_lt_mul_of_pos_right (by omega) (by positivity)
    obtain ⟨E, hE, hcard, _⟩ := hE1 i s hmem
    refine ⟨E, hE, ?_⟩
    have h2 : s.card = (2 ^ i) ^ 4 * (4 ^ i + 1) := by
      rw [hs, Finset.card_product, Fintype.card_piFinset_const, Int.card_Ico, Int.card_Icc]
      have e1 : ((2 : ℤ) ^ i - 0).toNat = 2 ^ i := by
        rw [sub_zero]
        exact_mod_cast Int.toNat_natCast (2 ^ i)
      have e2 : ((4 : ℤ) ^ i + 1 - 0).toNat = 4 ^ i + 1 := by
        rw [sub_zero]
        exact_mod_cast Int.toNat_natCast (4 ^ i + 1)
      rw [e1, e2]
    have h3 : s.card ≤ 2 * 2 ^ (6 * i) := by
      rw [h2]
      have e4 : (4 : ℕ) ^ i = 2 ^ (2 * i) := by rw [pow_mul]; norm_num
      have e6 : (2 : ℕ) ^ (6 * i) = (2 ^ i) ^ 4 * 4 ^ i := by
        rw [e4, ← pow_mul, ← pow_add]; congr 1; ring
      have h1 : 1 ≤ (4 : ℕ) ^ i := Nat.one_le_pow _ _ (by norm_num)
      rw [e6, mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast hcard.trans h3
  have hgrid2 : ∀ i, ∃ E : Finset T2, (∀ p, π2 i p ∈ E) ∧ (E.card : ℝ) ≤ 2 * 2 ^ (6 * i) := by
    intro i
    have hmem : ∀ s : T2, cell2 i s ∈ Finset.Icc (0 : ℤ) (4 ^ i) := fun s =>
      W05_jointosc_floor_mem ⟨by linarith [s.2.1], by linarith [s.2.2]⟩ i
    obtain ⟨E, hE, hcard, _⟩ := hE2 i _ hmem
    refine ⟨E, hE, ?_⟩
    have h2 : (Finset.Icc (0 : ℤ) (4 ^ i)).card = 4 ^ i + 1 := by
      rw [Int.card_Icc, sub_zero]
      exact_mod_cast Int.toNat_natCast (4 ^ i + 1)
    have h3 : 4 ^ i + 1 ≤ 2 * 2 ^ (6 * i) := by
      have h4 : (4 : ℕ) ^ i ≤ 2 ^ (6 * i) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by norm_num) _
      have h5 : 1 ≤ (2 : ℕ) ^ (6 * i) := Nat.one_le_pow _ _ (by norm_num)
      omega
    exact_mod_cast hcard.trans (h2.le.trans h3)
  choose E1 hE1m hE1c using hgrid1
  choose E2 hE2m hE2c using hgrid2
  -- the processes
  set f1 : T1 → Ω → ℝ := fun p ω => h p.1.2 p.1.1 ω - h p.1.2 y ω with hf1
  set f2 : T2 → Ω → ℝ := fun s ω => h s.1 y ω - h k y ω with hf2
  -- convergence along the grids
  have hlim1 : ∀ ω p, Tendsto (fun i => f1 (π1 i p) ω) atTop (𝓝 (f1 p ω)) := by
    intro ω p
    have hx : ∀ᶠ i in atTop, (π1 i p).1.1 = p.1.1 := by
      filter_upwards [eventually_ge_atTop ℓ] with i hi
      funext j
      have h1 := congrFun (congrArg Prod.fst (hc1 i p)) j
      change ((π1 i p).1.1 j - ℓ * q j) * 2 ^ i / ℓ = (p.1.1 j - ℓ * q j) * 2 ^ i / ℓ at h1
      have hℓz : (0 : ℤ) < ℓ := by exact_mod_cast hℓ1
      have h2i : (ℓ : ℤ) < 2 ^ i := by
        have h2 : ℓ < 2 ^ i := lt_of_le_of_lt hi Nat.lt_two_pow_self
        exact_mod_cast h2
      -- distinct points fall in distinct cells once the cells are finer than one
      have hstep : ∀ u w : ℤ, u < w → u * 2 ^ i / ℓ < w * 2 ^ i / ℓ := by
        intro u w huw
        have h3 : u * 2 ^ i + ℓ ≤ w * 2 ^ i := by
          have h4 : (u + 1) * 2 ^ i ≤ w * 2 ^ i :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
          linarith
        have h5 := Int.ediv_le_ediv hℓz h3
        rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hℓz.ne'] at h5
        omega
      rcases lt_trichotomy ((π1 i p).1.1 j) (p.1.1 j) with h6 | h6 | h6
      · exact absurd h1 (hstep _ _ (by omega)).ne
      · exact h6
      · exact absurd h1.symm (hstep _ _ (by omega)).ne
    have hvlim : Tendsto (fun i => v (π1 i p).1.2) atTop (𝓝 (v p.1.2)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
      exact W05_jointosc_floor_close (congrArg Prod.snd (hc1 i p))
    have hs : Tendsto (fun i => (π1 i p).1.2) atTop (𝓝 p.1.2) := by
      have hinv : ∀ s, s = k' + Real.log (v s) / 2 := fun s => by
        change s = k' + Real.log (Real.exp (2 * (s - k'))) / 2
        rw [Real.log_exp]; ring
      have h1 := (hvlim.log (Real.exp_pos _).ne').div_const 2 |>.const_add k'
      rw [← hinv p.1.2] at h1
      exact h1.congr fun i => (hinv _).symm
    have h1 : Tendsto (fun i => h (π1 i p).1.2 p.1.1 ω - h (π1 i p).1.2 y ω) atTop
        (𝓝 (f1 p ω)) :=
      (((hL.continuous p.1.1 ω).tendsto _).comp hs).sub
        (((hL.continuous y ω).tendsto _).comp hs)
    refine h1.congr' ?_
    filter_upwards [hx] with i hi
    change _ = h (π1 i p).1.2 (π1 i p).1.1 ω - h (π1 i p).1.2 y ω
    rw [hi]
  have hlim2 : ∀ ω s, Tendsto (fun i => f2 (π2 i s) ω) atTop (𝓝 (f2 s ω)) := by
    intro ω s
    have hs : Tendsto (fun i => (π2 i s).1) atTop (𝓝 s.1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
      have h1 := W05_jointosc_floor_close (hc2 i s)
      rwa [sub_sub_sub_cancel_right] at h1
    exact (((hL.continuous y ω).tendsto _).comp hs).sub_const _
  -- the countable set of times
  obtain ⟨qs, hqs⟩ : ∃ qs : ℕ → ℝ, Set.range qs = (Set.range fun r : ℚ => (r : ℝ)) ∩
      Set.Icc 0 1 := by
    have hcount : ((Set.range fun r : ℚ => (r : ℝ)) ∩ Set.Icc (0 : ℝ) 1).Countable :=
      (Set.countable_range _).mono Set.inter_subset_left
    have hne : ((Set.range fun r : ℚ => (r : ℝ)) ∩ Set.Icc (0 : ℝ) 1).Nonempty :=
      ⟨0, ⟨0, Rat.cast_zero⟩, le_rfl, zero_le_one⟩
    obtain ⟨qs, hqs⟩ := hcount.exists_eq_range hne
    exact ⟨qs, hqs.symm⟩
  have hqsI : ∀ m, qs m ∈ Set.Icc (0 : ℝ) 1 := fun m =>
    (hqs ▸ Set.mem_range_self m : qs m ∈ (Set.range fun r : ℚ => (r : ℝ)) ∩ Set.Icc 0 1).2
  have hqsd : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.range qs) := by
    rw [hqs, Set.inter_comm]
    have h1 : Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.Icc (0 : ℝ) 1 ∩ Set.range fun r : ℚ => (r : ℝ)) :=
      (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans
        (closure_mono (Set.inter_subset_inter_left _ Set.Ioo_subset_Icc_self))
    have h2 := closure_mono h1
    rwa [closure_Ioo zero_ne_one, closure_closure] at h2
  have hqs1 : ∃ m, qs m = 1 := by
    have h1 : (1 : ℝ) ∈ Set.range qs := by
      rw [hqs]
      exact ⟨⟨1, Rat.cast_one⟩, zero_le_one, le_rfl⟩
    exact h1
  set D : Set ℝ := Set.range fun m => (k : ℝ) * qs m with hDdef
  have hDc : D.Countable := Set.countable_range _
  have hDn : ∀ s ∈ D, s ∈ Set.Icc 0 (Vsc χ N) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨mul_nonneg hk0 (hqsI m).1, (mul_le_of_le_one_right hk0 (hqsI m).2).trans hk⟩
  have hkD : (k : ℝ) ∈ D := by
    obtain ⟨m, hm⟩ := hqs1
    exact ⟨m, by simp [hm]⟩
  have hbar : ∀ M, 0 ≤ M →
      P {ω | (fun j : D × Z4 => h j.1 j.2 ω) ∈ W05_jointosc_bar D y (Vsc χ N) B k M} ≤
        ENNReal.ofReal (Cb * (1 + B + M) ^ 3 * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2)) :=
    fun M hM => hbarrier χ B6 C6 c4 F Ω P N h Fl hN0 hL qs hqsI hqsd hqs1 D y B M k hB hM hk
      fun m => Set.mem_range_self m
  set g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (a * h k y ω - a ^ 2 * k / 2)) with hg
  set X : ℝ := (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) with hXdef
  have hX0 : 0 ≤ X := by positivity
  set Ev : Set Ω := {ω | (∀ s ∈ Set.Icc (0 : ℝ) k, h s y ω - a * s ≤ curve n B s + z + 1) ∧
    |h k y ω - a * k - curve n B k| ≤ z + C0 ∧
    (z : ℝ≥0∞) ≤ oscZ h ℓ q y k k' ω} with hEv
  have hstart : ∀ ω ∈ Ev, (fun j : D × Z4 => h j.1 j.2 ω) ∈
      W05_jointosc_start D y (Vsc χ N) B k a z C0 := by
    intro ω hω
    refine ⟨fun s hs => hω.1 s ⟨(hDn s s.2).1, hs⟩, fun s hs => ?_⟩
    change |h s y ω - a * k - curve n B k| ≤ z + C0
    rw [hs]
    exact hω.2.1
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have hbase : 1 ≤ 1 + B + (z : ℝ) := by linarith
  change ∫⁻ ω in Ev, g ω ∂P ≤
    ENNReal.ofReal ((C1 + 2 * C) * (1 + B + (z : ℝ)) ^ 3 * X * Real.exp (-c * (z : ℝ) ^ 2))
  have hmono : ∀ C' : ℝ, C' ≤ C1 + 2 * C →
      C' * (1 + B + (z : ℝ)) ^ 3 * X * Real.exp (-c * (z : ℝ) ^ 2) ≤
      (C1 + 2 * C) * (1 + B + (z : ℝ)) ^ 3 * X * Real.exp (-c * (z : ℝ) ^ 2) := by
    intro C' hC'
    gcongr
  rcases lt_or_ge (z : ℝ) Z0 with hzZ | hzZ
  · -- bounded oscillation: the barrier alone
    set M : ℝ := z + 1 + |C0| with hM
    have hM0 : 0 ≤ M := by positivity
    have hg1 : IsGaussianProcess (fun o : Option (D × Z4) =>
        o.elim (h k y) fun j => h j.1 j.2) P := by
      have h1 := W05_jointosc_gauss hL (J := D × Z4) (fun j => (j.1 : ℝ)) (fun j => j.2)
        ![1, 0, 0, 0] (fun _ => (k : ℝ)) (fun _ => y)
      have e : (fun ω => ∑ i : Fin 4, (![1, 0, 0, 0] : Fin 4 → ℝ) i * h k y ω) = h k y := by
        funext ω
        simp [Fin.sum_univ_four]
      rw [e] at h1
      exact h1
    have hkI : (k : ℝ) ∈ Set.Icc 0 (Vsc χ N) := ⟨hk0, hk⟩
    have hvark : variance (h k y) P = k := by
      rw [variance_of_integral_eq_zero (hL.measurable_h _ _).aemeasurable (hL.centred_h _ _)]
      simp only [sq]
      rw [W05_jointosc_cov F hN0 hL y hkI hkI, min_self]
    have htilt := W05_jointosc_tilt hP P (fun j : D × Z4 => h j.1 j.2) (h k y) hg1
      (fun j => hL.measurable_h _ _) (hL.measurable_h _ _) (fun j => hL.centred_h _ _)
      (hL.centred_h _ _) a _ (W05_jointosc_start_measurable hDc y (Vsc χ N) B k a z C0)
    rw [hvark] at htilt
    have h1 : ∫⁻ ω in Ev, g ω ∂P ≤ ENNReal.ofReal (Cb * (1 + B + M) ^ 3 * X) := by
      refine (lintegral_mono_set (show Ev ⊆ {ω | (fun j : D × Z4 => h j.1 j.2 ω) ∈
        W05_jointosc_start D y (Vsc χ N) B k a z C0} from hstart)).trans ?_
      refine htilt.le.trans ((measure_mono fun ω hω => ?_).trans (hbar M hM0))
      intro s hs
      have hcs : covariance (h s y) (h k y) P = s := by
        rw [covariance_eq_sub (W05_jointosc_memLp hL _ _) (W05_jointosc_memLp hL _ _),
          hL.centred_h, zero_mul, sub_zero]
        simp only [Pi.mul_apply]
        rw [W05_jointosc_cov F hN0 hL y (hDn s s.2) hkI, min_eq_left hs]
      refine ⟨?_, fun hsk => ?_⟩
      · have h2 := hω.1 s hs
        simp only [hcs] at h2
        change h s y ω ≤ curve n B s + M
        have := abs_nonneg C0
        rw [hM]
        change h s y ω + a * s - a * s ≤ curve n B s + z + 1 at h2
        linarith
      · have h2 := hω.2 s hsk
        simp only [hcs] at h2
        change curve n B k - M ≤ h s y ω
        have h4 : |h s y ω + a * s - a * k - curve n B k| ≤ z + C0 := h2
        rw [hsk, add_sub_cancel_right] at h4
        rw [hsk]
        have h5 := (abs_le.1 h4).1
        have := le_abs_self C0
        rw [hM]
        linarith
    refine h1.trans (ENNReal.ofReal_le_ofReal ((?_ : _ ≤
      C1 * (1 + B + (z : ℝ)) ^ 3 * X * Real.exp (-c * (z : ℝ) ^ 2)).trans
        (hmono C1 (by linarith))))
    have h2 : 1 + B + M ≤ (2 + |C0|) * (1 + B + z) := by
      have h3 : |C0| ≤ |C0| * (1 + B + z) := le_mul_of_one_le_right (abs_nonneg _) hbase
      rw [hM]
      nlinarith
    have h4 : 1 ≤ Real.exp (c * Z0 ^ 2) * Real.exp (-c * (z : ℝ) ^ 2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have h5 : (z : ℝ) ^ 2 ≤ Z0 ^ 2 := pow_le_pow_left₀ hz0 hzZ.le 2
      nlinarith
    have h6 : (1 + B + M) ^ 3 ≤ ((2 + |C0|) * (1 + B + z)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h2 3
    calc Cb * (1 + B + M) ^ 3 * X ≤ Cb * ((2 + |C0|) * (1 + B + z)) ^ 3 * X * 1 := by
          rw [mul_one]
          gcongr
      _ ≤ Cb * ((2 + |C0|) * (1 + B + z)) ^ 3 * X *
          (Real.exp (c * Z0 ^ 2) * Real.exp (-c * (z : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = C1 * (1 + B + (z : ℝ)) ^ 3 * X * Real.exp (-c * (z : ℝ) ^ 2) := by
          rw [hC1]; ring
  · -- large oscillation
    have hz1 : (1 : ℝ) ≤ z := hZ0.trans hzZ
    -- the covariances of the edges
    have hW : ∀ s ∈ Set.Icc 0 k', ∀ s' ∈ Set.Icc 0 k', ∀ x ∈ boxAt ℓ q, ∀ x' ∈ boxAt ℓ q,
        ∀ δ' Δ : ℝ, ‖toE x - toE x'‖ / ℓ ≤ δ' → |v s - v s'| ≤ Δ →
        ∫ ω, ((h s x ω - h s y ω) - (h s' x' ω - h s' y ω)) ^ 2 ∂P ≤ C4 * (δ' ^ 2 + Δ) ∧
        ∀ r ∈ Set.Icc (0 : ℝ) k,
          |∫ ω, ((h s x ω - h s y ω) - (h s' x' ω - h s' y ω)) * h r y ω ∂P| ≤ C4 * (δ' + Δ) := by
      intro s hs s' hs' x hx x' hx' δ' Δ hδ hΔ
      have h1 := hN4 Ω P h Fl hL k hk q x hx x' hx' y hy s hs s' hs'
      have hδ0 : 0 ≤ ‖toE x - toE x'‖ / ℓ := by positivity
      have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans hΔ
      have hC4'le : C4' ≤ C4 := le_max_left _ _
      refine ⟨h1.1.trans ?_, fun r hr => (h1.2 r hr).trans ?_⟩
      · refine (mul_le_mul_of_nonneg_right hC4'le (by positivity)).trans
          (mul_le_mul_of_nonneg_left (add_le_add ?_ hΔ) hC40)
        exact pow_le_pow_left₀ hδ0 hδ 2
      · exact (mul_le_mul_of_nonneg_right hC4'le (by positivity)).trans
          (mul_le_mul_of_nonneg_left (add_le_add hδ hΔ) hC40)
    have hsum4 : ∀ (s s' : ℝ) (x x' : Z4) (ω : Ω),
        (h s x ω - h s y ω) - (h s' x' ω - h s' y ω) =
          ∑ j, (![1, -1, -1, 1] : Fin 4 → ℝ) j *
            h ((![s, s, s', s'] : Fin 4 → ℝ) j) ((![x, y, x', y] : Fin 4 → Z4) j) ω := by
      intro s s' x x' ω
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      ring
    have hfirst := hproc χ B6 C6 c4 F Ω P N h Fl hN0 hL D hDc hDn y B a z k hB ha.1 ha.2 hzZ hk
      hbar T1 π1 E1 f1 hn1' hE1m hE1c hlim1 (fun e _ => by
        refine ⟨![1, -1, -1, 1], ![e.1.2, e.1.2, e.1.2, e.1.2], ![e.1.1, y, y, y], fun ω => ?_, ?_⟩
        · rw [← hsum4, hf1]
          ring
        have hdist : ‖toE e.1.1 - toE y‖ / ℓ ≤ 2 := by
          rw [div_le_iff₀ hℓ0]
          have h1 : ‖toE e.1.1 - toE y‖ ^ 2 ≤ (2 * (ℓ : ℝ)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have h2 : ∀ j : Fin 4, ‖(toE e.1.1 - toE y) j‖ ^ 2 ≤ (ℓ : ℝ) ^ 2 := by
              intro j
              have h3 := e.2.1 j
              have h4 := hy j
              have h5 : |e.1.1 j - y j| ≤ (ℓ : ℤ) := by
                rw [abs_le]; omega
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              change ‖((e.1.1 j : ℝ) - (y j : ℝ))‖ ≤ (ℓ : ℝ)
              rw [Real.norm_eq_abs]
              exact_mod_cast h5
            refine (Finset.sum_le_sum fun j _ => h2 j).trans (le_of_eq ?_)
            simp
            ring
          exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
        have h1 := hW e.1.2 e.2.2 e.1.2 e.2.2 e.1.1 e.2.1 y hy 2 0 hdist (by simp)
        have e1 : ∀ ω, f1 e ω = (h e.1.2 e.1.1 ω - h e.1.2 y ω) - (h e.1.2 y ω - h e.1.2 y ω) :=
          fun ω => by rw [hf1]; ring
        simp only [e1]
        refine ⟨h1.1.trans ?_, fun r hr => (h1.2 r hr).trans ?_⟩
        · rw [hσ0def]; linarith
        · rw [hκ0def]; linarith)
      (fun i e _ => by
        set e' := π1 i e with he'
        have hcell := hc1 i e
        rw [← he'] at hcell
        refine ⟨![1, -1, -1, 1], ![e.1.2, e.1.2, e'.1.2, e'.1.2], ![e.1.1, y, e'.1.1, y],
          fun ω => hsum4 _ _ _ _ _, ?_⟩
        have hdist : ‖toE e.1.1 - toE e'.1.1‖ / ℓ ≤ 2 * (1 / 2) ^ i := by
          rw [div_le_iff₀ hℓ0]
          have h1 : ‖toE e.1.1 - toE e'.1.1‖ ^ 2 ≤ (2 * (1 / 2) ^ i * (ℓ : ℝ)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have h2 : ∀ j : Fin 4, ‖(toE e.1.1 - toE e'.1.1) j‖ ^ 2 ≤
                ((1 / 2) ^ i * (ℓ : ℝ)) ^ 2 := by
              intro j
              have h3 := congrFun (congrArg Prod.fst hcell) j
              change (e'.1.1 j - ℓ * q j) * 2 ^ i / ℓ = (e.1.1 j - ℓ * q j) * 2 ^ i / ℓ at h3
              have hℓz : (0 : ℤ) < ℓ := by exact_mod_cast hℓ1
              have h4 : |(e.1.1 j - e'.1.1 j) * 2 ^ i| ≤ (ℓ : ℤ) := by
                have h5 := Int.mul_ediv_add_emod ((e'.1.1 j - ℓ * q j) * 2 ^ i) ℓ
                have h6 := Int.mul_ediv_add_emod ((e.1.1 j - ℓ * q j) * 2 ^ i) ℓ
                have h7 := Int.emod_nonneg ((e'.1.1 j - ℓ * q j) * 2 ^ i) hℓz.ne'
                have h8 := Int.emod_nonneg ((e.1.1 j - ℓ * q j) * 2 ^ i) hℓz.ne'
                have h9 := Int.emod_lt_of_pos ((e'.1.1 j - ℓ * q j) * 2 ^ i) hℓz
                have h10 := Int.emod_lt_of_pos ((e.1.1 j - ℓ * q j) * 2 ^ i) hℓz
                have h11 : (e.1.1 j - e'.1.1 j) * 2 ^ i =
                    (e.1.1 j - ℓ * q j) * 2 ^ i - (e'.1.1 j - ℓ * q j) * 2 ^ i := by ring
                rw [h3] at h5
                rw [h11, abs_le]
                omega
              have h12 : |((e.1.1 j : ℝ) - (e'.1.1 j : ℝ))| * 2 ^ i ≤ (ℓ : ℝ) := by
                have h13 : |((e.1.1 j : ℝ) - (e'.1.1 j : ℝ)) * 2 ^ i| ≤ (ℓ : ℝ) := by
                  exact_mod_cast h4
                rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ i)] at h13
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              change ‖((e.1.1 j : ℝ) - (e'.1.1 j : ℝ))‖ ≤ (1 / 2) ^ i * (ℓ : ℝ)
              rw [Real.norm_eq_abs, div_pow, one_pow, one_div, inv_mul_eq_div,
                le_div_iff₀ (by positivity)]
              exact h12
            refine (Finset.sum_le_sum fun j _ => h2 j).trans (le_of_eq ?_)
            simp
            ring
          exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
        have hclock : |v e.1.2 - v e'.1.2| ≤ (1 / 4) ^ i := by
          rw [abs_sub_comm]
          exact W05_jointosc_floor_close (congrArg Prod.snd hcell)
        have h1 := hW e.1.2 e.2.2 e'.1.2 e'.2.2 e.1.1 e.2.1 e'.1.1 e'.2.1 _ _ hdist hclock
        have e1 : ∀ ω, f1 e ω - f1 e' ω =
            (h e.1.2 e.1.1 ω - h e.1.2 y ω) - (h e'.1.2 e'.1.1 ω - h e'.1.2 y ω) :=
          fun ω => by rw [hf1]
        simp only [e1]
        have h4i : ((1 : ℝ) / 4) ^ i = (1 / 2) ^ i * (1 / 2) ^ i := by
          rw [← mul_pow]; norm_num
        have h2i : ((1 : ℝ) / 2) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2i0 : (0 : ℝ) ≤ (1 / 2) ^ i := by positivity
        refine ⟨h1.1.trans ?_, fun r hr => (h1.2 r hr).trans ?_⟩
        · have e2 : σ0 / 4 ^ (i + 1) = (5 * C4 + 1) * (1 / 4) ^ i := by
            rw [hσ0def, pow_succ, div_pow, one_pow]; ring
          have e3 : C4 * ((2 * (1 / 2) ^ i) ^ 2 + (1 / 4) ^ i) = 5 * C4 * (1 / 4) ^ i := by
            rw [h4i]; ring
          rw [e2, e3]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        · have e2 : κ0 / 2 ^ (i + 1) = 3 * C4 * (1 / 2) ^ i := by
            rw [hκ0def, pow_succ, div_pow, one_pow]; ring
          have h3 : ((1 : ℝ) / 4) ^ i ≤ (1 / 2) ^ i := by
            rw [h4i]; exact mul_le_of_le_one_left h2i0 h2i
          have h4 := mul_le_mul_of_nonneg_left h3 hC40
          rw [e2]
          linarith)
    -- the second process
    have hsum2 : ∀ (s s' : ℝ) (ω : Ω), h s y ω - h s' y ω =
        ∑ j, (![1, -1, 0, 0] : Fin 4 → ℝ) j *
          h ((![s, s', s, s] : Fin 4 → ℝ) j) y ω := by
      intro s s' ω
      simp [Fin.sum_univ_four]
      ring
    have hT2n : ∀ s : T2, s.1 ∈ Set.Icc 0 (Vsc χ N) := fun s =>
      ⟨hk0.trans s.2.1, s.2.2.trans hk'n⟩
    have hmm : ∀ s t : ℝ, s ∈ Set.Icc 0 (Vsc χ N) → t ∈ Set.Icc 0 (Vsc χ N) →
        Integrable (fun ω => h s y ω * h t y ω) P ∧ ∫ ω, h s y ω * h t y ω ∂P = min s t :=
      fun s t hs ht => ⟨(W05_jointosc_memLp hL s y).integrable_mul (W05_jointosc_memLp hL t y),
        W05_jointosc_cov F hN0 hL y hs ht⟩
    have hincr : ∀ s t : ℝ, s ∈ Set.Icc 0 (Vsc χ N) → t ∈ Set.Icc 0 (Vsc χ N) →
        ∫ ω, (h s y ω - h t y ω) ^ 2 ∂P = s + t - 2 * min s t := by
      intro s t hs ht
      have e : ∀ ω, (h s y ω - h t y ω) ^ 2 =
          h s y ω * h s y ω + h t y ω * h t y ω - 2 * (h s y ω * h t y ω) := fun ω => by ring
      simp only [e]
      rw [integral_sub ((show Integrable (fun ω => h s y ω * h s y ω + h t y ω * h t y ω) P from
          (hmm s s hs hs).1.add (hmm t t ht ht).1)) ((hmm s t hs ht).1.const_mul 2),
        integral_add (hmm s s hs hs).1 (hmm t t ht ht).1, integral_const_mul,
        (hmm s s hs hs).2, (hmm t t ht ht).2, (hmm s t hs ht).2, min_self, min_self]
    have hortho : ∀ s t r : ℝ, s ∈ Set.Icc 0 (Vsc χ N) → t ∈ Set.Icc 0 (Vsc χ N) →
        r ∈ Set.Icc (0 : ℝ) k → (k : ℝ) ≤ s → (k : ℝ) ≤ t →
        ∫ ω, (h s y ω - h t y ω) * h r y ω ∂P = 0 := by
      intro s t r hs ht hr hks hkt
      have hr' : r ∈ Set.Icc 0 (Vsc χ N) := ⟨hr.1, hr.2.trans hk⟩
      simp only [sub_mul]
      rw [integral_sub (hmm s r hs hr').1 (hmm t r ht hr').1, (hmm s r hs hr').2,
        (hmm t r ht hr').2, min_eq_right (hr.2.trans hks), min_eq_right (hr.2.trans hkt), sub_self]
    have hsecond := hproc χ B6 C6 c4 F Ω P N h Fl hN0 hL D hDc hDn y B a z k hB ha.1 ha.2 hzZ hk
      hbar T2 π2 E2 f2 hn2' hE2m hE2c hlim2 (fun e _ => by
        refine ⟨![1, -1, 0, 0], ![e.1, k, e.1, e.1], fun _ => y, fun ω => hsum2 _ _ _, ?_,
          fun r hr => ?_⟩
        · have hkI : (k : ℝ) ∈ Set.Icc 0 (Vsc χ N) := ⟨hk0, hk⟩
          rw [show (fun ω => f2 e ω ^ 2) = fun ω => (h e.1 y ω - h k y ω) ^ 2 from rfl,
            hincr _ _ (hT2n e) hkI, min_eq_right e.2.1, hσ0def]
          have := e.2.2
          linarith
        · have hkI : (k : ℝ) ∈ Set.Icc 0 (Vsc χ N) := ⟨hk0, hk⟩
          rw [show (fun ω => f2 e ω * h r y ω) = fun ω => (h e.1 y ω - h k y ω) * h r y ω from rfl,
            hortho _ _ _ (hT2n e) hkI hr e.2.1 le_rfl, abs_zero]
          exact hκ0)
      (fun i e _ => by
        set e' := π2 i e with he'
        have hcell := hc2 i e
        rw [← he'] at hcell
        have e1 : ∀ ω, f2 e ω - f2 e' ω = h e.1 y ω - h e'.1 y ω := fun ω => by
          rw [hf2]; ring
        refine ⟨![1, -1, 0, 0], ![e.1, e'.1, e.1, e.1], fun _ => y,
          fun ω => (e1 ω).trans (hsum2 _ _ _), ?_, fun r hr => ?_⟩
        · simp only [e1]
          rw [hincr _ _ (hT2n e) (hT2n e')]
          have h1 := W05_jointosc_floor_close hcell
          rw [sub_sub_sub_cancel_right] at h1
          have h2 : e.1 + e'.1 - 2 * min e.1 e'.1 = |e'.1 - e.1| := by
            rcases le_total e.1 e'.1 with h | h
            · rw [min_eq_left h, abs_of_nonneg (by linarith)]; ring
            · rw [min_eq_right h, abs_of_nonpos (by linarith)]; ring
          have e2 : σ0 / 4 ^ (i + 1) = (5 * C4 + 1) * (1 / 4) ^ i := by
            rw [hσ0def, pow_succ, div_pow, one_pow]; ring
          rw [h2, e2]
          exact h1.trans (le_mul_of_one_le_left (by positivity) (by linarith))
        · simp only [e1]
          rw [hortho _ _ _ (hT2n e) (hT2n e') hr e.2.1 e'.2.1, abs_zero]
          positivity)
    -- the event is covered by the two
    have hcover : Ev ⊆ {ω | (fun j : D × Z4 => h j.1 j.2 ω) ∈
          W05_jointosc_start D y (Vsc χ N) B k a z C0 ∧ ∃ p, (z : ℝ) / 8 < |f1 p ω|} ∪
        {ω | (fun j : D × Z4 => h j.1 j.2 ω) ∈
          W05_jointosc_start D y (Vsc χ N) B k a z C0 ∧ ∃ p, (z : ℝ) / 8 < |f2 p ω|} := by
      intro ω hω
      by_contra hcon
      rw [Set.mem_union, not_or] at hcon
      have h1 : ∀ p : T1, |f1 p ω| ≤ (z : ℝ) / 8 := fun p =>
        not_lt.1 fun h => hcon.1 ⟨hstart ω hω, p, h⟩
      have h2 : ∀ p : T2, |f2 p ω| ≤ (z : ℝ) / 8 := fun p =>
        not_lt.1 fun h => hcon.2 ⟨hstart ω hω, p, h⟩
      have h3 : oscZ h ℓ q y k k' ω ≤ ENNReal.ofReal ((z : ℝ) / 8) + ENNReal.ofReal ((z : ℝ) / 8) :=
          by
        refine add_le_add ?_ ?_
        · refine iSup₂_le fun x hx => iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
          exact h1 ⟨(x, s), hx, hs⟩
        · exact iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal (h2 ⟨s, hs⟩)
      have h4 := hω.2.2.trans h3
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
      linarith
    refine (lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans ?_)
    refine (add_le_add hfirst hsecond).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (hmono (2 * C) (by linarith)))
    rw [hXdef]; ring

end D4
