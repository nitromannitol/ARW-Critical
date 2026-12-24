-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
R17. The order in the cutoff and in the level, and the two bounds, on every space carrying the
fields (l.133-139, l.1437-1504).

The order follows on the given space from comparison (H03). The two bounds involve only the
expectation of the pairing of `v_{b,A}(T)` with one smooth bump. They are proved on a coupling
space, from eq:removeb (R06), eq:shift (R07) and the lower bound of l.1494-1504 (R09), and carried
to the given space by the equality of laws (R16).
-/
import D4.Pieces.Removal
import D4.Pieces.Heat
import D4.Pieces.Scales
import D4.Proofs.Shared.HeatPot

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### The sources -/

private lemma R17_lawSource_growth (a : ℝ) {f : E4 → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C * Real.log (2 + ‖x‖)) :
    ∃ (C' : ℝ) (k : ℕ), 0 ≤ C' ∧ ∀ y v, 0 ≤ v → lawSource a f y v ≤ C' * (1 + ‖y‖) ^ k := by
  set k : ℕ := ⌈2 * |C|⌉₊ with hk
  refine ⟨Real.exp (2 * a) * 2 ^ k, k, by positivity, fun y v hv => ?_⟩
  set t : ℝ := 2 + ‖y‖ with ht
  have ht1 : 1 ≤ t := by rw [ht]; linarith [norm_nonneg y]
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hf : f y ≤ |C| * Real.log t :=
    (le_abs_self _).trans ((hC y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hlog))
  have h1 : lawSource a f y v ≤ Real.exp (2 * a) * Real.exp (Real.log t * (2 * |C|)) := by
    unfold lawSource
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have h2 : Real.exp (Real.log t * (2 * |C|)) ≤ t ^ k := by
    rw [← Real.rpow_def_of_pos ht0, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (Nat.le_ceil _)
  have h3 : t ^ k ≤ 2 ^ k * (1 + ‖y‖) ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ ht0.le ?_ k
    rw [ht]; linarith [norm_nonneg y]
  calc lawSource a f y v ≤ Real.exp (2 * a) * (2 ^ k * (1 + ‖y‖) ^ k) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_nonneg _))
    _ = Real.exp (2 * a) * 2 ^ k * (1 + ‖y‖) ^ k := by ring

private lemma R17_lawSource (a : ℝ) {f : E4 → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C * Real.log (2 + ‖x‖)) : IsSource (lawSource a f) := by
  have hfm := hf.measurable
  refine ⟨?_, fun y => ?_, fun y => ?_, fun y v _ => Real.exp_nonneg _, ?_⟩
  · unfold Function.uncurry lawSource
    fun_prop
  · unfold lawSource
    fun_prop
  · intro v _ w _ hvw
    unfold lawSource
    exact Real.exp_le_exp.2 (by linarith)
  · obtain ⟨C', k, _, h⟩ := R17_lawSource_growth a hC
    exact ⟨C', k, h⟩

private lemma R17_cutSource {J : ℝ → ℝ} (hJc : Continuous J) (hJm : Monotone J)
    (hJ0 : ∀ z, 0 ≤ J z) {M : ℝ} (hJM : ∀ z, J z ≤ M) (b a : ℝ) {f : E4 → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C * Real.log (2 + ‖x‖)) :
    IsSource (cutSource J b a f) := by
  have hfm := hf.measurable
  have hJmm := hJc.measurable
  have e : ∀ y v, cutSource J b a f y v = lawSource a f y v * J (b + (a + f y - v)) :=
    fun y v => rfl
  refine ⟨?_, fun y => ?_, fun y => ?_, fun y v _ => ?_, ?_⟩
  · unfold Function.uncurry cutSource
    fun_prop
  · unfold cutSource
    fun_prop
  · intro v _ w _ hvw
    rw [e, e]
    refine mul_le_mul ?_ (hJm (by linarith)) (hJ0 _) (Real.exp_nonneg _)
    unfold lawSource
    exact Real.exp_le_exp.2 (by linarith)
  · rw [e]
    exact mul_nonneg (Real.exp_nonneg _) (hJ0 _)
  · obtain ⟨C', k, hC', h⟩ := R17_lawSource_growth a hC
    have hM : 0 ≤ M := (hJ0 0).trans (hJM 0)
    refine ⟨C' * M, k, fun y v hv => ?_⟩
    rw [e]
    calc lawSource a f y v * J (b + (a + f y - v))
        ≤ (C' * (1 + ‖y‖) ^ k) * M :=
          mul_le_mul (h y v hv) (hJM _) (hJ0 _) (by positivity)
      _ = C' * M * (1 + ‖y‖) ^ k := by ring

private lemma R17_field_measurable {χ : ℝ → ℝ} {P : Measure Ω} {F : E4 → Ω → ℝ}
    (hF : IsPinnedField χ P F) : Measurable fun q : Ω × E4 => F q.2 q.1 := by
  have h : Measurable (Function.uncurry F) :=
    measurable_uncurry_of_continuous_of_measurable hF.continuous hF.measurable
  exact h.comp measurable_swap

/-! ### Comparison of two solutions -/

private lemma R17_upTo {μ : Measure E4} {g : E4 → ℝ → ℝ} {v : ℝ → E4 → ℝ≥0∞}
    (h : Solves μ g v) (T : ℝ) : SolvesUpTo T μ g v :=
  ⟨h.1, fun t _ x => h.2 t x⟩

private lemma R17_finite {μ : Measure E4} {g : E4 → ℝ → ℝ} (hg : IsSource g)
    {v : ℝ → E4 → ℝ≥0∞} (hv : Solves μ g v) {x : E4} (hx : FinitePot μ x) {t : ℝ} (ht : 0 < t) :
    v t x < ∞ := by
  obtain ⟨C, k, h⟩ := hg.growth
  have hC : 0 ≤ C := by
    have h1 := (hg.nonneg 0 0 le_rfl).trans (h 0 0 le_rfl)
    simpa using h1
  rw [hv.2 t x]
  refine HeatPot_finite hx ht hC (k := k) (fun r y => srcVal g y (v r y)) fun r y => ?_
  unfold srcVal
  split_ifs
  · exact zero_le
  · exact ENNReal.ofReal_le_ofReal (h y _ ENNReal.toReal_nonneg)

/-- What is used of a space: the measures are good and increase in the cutoff, and the field
grows at most logarithmically. -/
private def R17_Good (P : Measure Ω) (D : ℕ → Ω → Measure E4) (F : E4 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, (∀ b, 1 ≤ b → GoodMeasure (D b ω)) ∧
    (∀ b b', 1 ≤ b → b ≤ b' → D b ω ≤ D b' ω) ∧
    ∃ C : ℝ, ∀ x : E4, |F x ω| ≤ C * Real.log (2 + ‖x‖)

/-- `v` solves the equation of level `a` with the measure `D_b`. -/
private def R17_Sol (P : Measure Ω) (D : ℕ → Ω → Measure E4) (F : E4 → Ω → ℝ) (b : ℕ) (a : ℝ)
    (v : Ω → ℝ → E4 → ℝ≥0∞) : Prop :=
  Measurable (fun q : Ω × ℝ × E4 => v q.1 q.2.1 q.2.2) ∧
    ∀ᵐ ω ∂P, Solves (D b ω) (lawSource a fun x => F x ω) (v ω)

private lemma R17_slice {v : Ω → ℝ → E4 → ℝ≥0∞}
    (h : Measurable fun q : Ω × ℝ × E4 => v q.1 q.2.1 q.2.2) (T : ℝ) :
    Measurable fun q : Ω × E4 => v q.1 T q.2 :=
  h.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- Increasing in the cutoff and in the level. -/
private lemma R17_le (h1 : H01_finitePoints) (h2 : H03_comparison) {P : Measure Ω} [SFinite P]
    {D : ℕ → Ω → Measure E4} {F : E4 → Ω → ℝ} (hF : ∀ ω, Continuous fun x => F x ω)
    (hg : R17_Good P D F) {b b' : ℕ} (hb : 1 ≤ b) (hbb : b ≤ b') {a a' : ℝ} (haa : a ≤ a')
    {v v' : Ω → ℝ → E4 → ℝ≥0∞} (hv : R17_Sol P D F b a v) (hv' : R17_Sol P D F b' a' v')
    (T : ℝ) : ∀ᵐ q ∂P.prod (volume : Measure E4), v q.1 T q.2 ≤ v' q.1 T q.2 := by
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_le (R17_slice hv.1 T) (R17_slice hv'.1 T))).2 ?_
  filter_upwards [hg, hv.2, hv'.2] with ω hω s s'
  obtain ⟨hgood, hmono, C, hC⟩ := hω
  have hb' : 1 ≤ b' := hb.trans hbb
  filter_upwards [(h1 _ (hgood b' hb')).1] with x hx
  have h := h2 (D b ω) (D b' ω) (hgood b hb) (hgood b' hb') (hmono b b' hb hbb) _ _
    (R17_lawSource a (hF ω) hC) (R17_lawSource a' (hF ω) hC) 0 le_rfl
    (fun y u _ => by
      unfold lawSource
      exact Real.exp_le_exp.2 (by linarith))
    T (v ω) (v' ω) (R17_upTo s T) (R17_upTo s' T) T le_rfl x hx
  simpa using h

/-- Raising the level raises the solution by at most the same amount. -/
private lemma R17_le_add (h1 : H01_finitePoints) (h2 : H03_comparison) {P : Measure Ω} [SFinite P]
    {D : ℕ → Ω → Measure E4} {F : E4 → Ω → ℝ} (hF : ∀ ω, Continuous fun x => F x ω)
    (hg : R17_Good P D F) {b : ℕ} (hb : 1 ≤ b) {a a' : ℝ} (haa : a ≤ a')
    {v v' : Ω → ℝ → E4 → ℝ≥0∞} (hv : R17_Sol P D F b a v) (hv' : R17_Sol P D F b a' v')
    (T : ℝ) : ∀ᵐ q ∂P.prod (volume : Measure E4),
      v' q.1 T q.2 ≤ v q.1 T q.2 + ENNReal.ofReal (a' - a) := by
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_le (R17_slice hv'.1 T) ((R17_slice hv.1 T).add measurable_const))).2 ?_
  filter_upwards [hg, hv.2, hv'.2] with ω hω s s'
  obtain ⟨hgood, -, C, hC⟩ := hω
  filter_upwards [(h1 _ (hgood b hb)).1] with x hx
  exact h2 (D b ω) (D b ω) (hgood b hb) (hgood b hb) le_rfl _ _
    (R17_lawSource a' (hF ω) hC) (R17_lawSource a (hF ω) hC) (a' - a) (by linarith)
    (fun y u _ => by
      unfold lawSource
      exact Real.exp_le_exp.2 (by linarith))
    T (v' ω) (v ω) (R17_upTo s' T) (R17_upTo s T) T le_rfl x hx

private lemma R17_lt_top (h1 : H01_finitePoints) {P : Measure Ω} [SFinite P]
    {D : ℕ → Ω → Measure E4} {F : E4 → Ω → ℝ} (hF : ∀ ω, Continuous fun x => F x ω)
    (hg : R17_Good P D F) {b : ℕ} (hb : 1 ≤ b) {a : ℝ} {v : Ω → ℝ → E4 → ℝ≥0∞}
    (hv : R17_Sol P D F b a v) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ q ∂P.prod (volume : Measure E4), v q.1 T q.2 < ∞ := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_lt (R17_slice hv.1 T) measurable_const)).2 ?_
  filter_upwards [hg, hv.2] with ω hω s
  obtain ⟨hgood, -, C, hC⟩ := hω
  filter_upwards [(h1 _ (hgood b hb)).1] with x hx
  exact R17_finite (R17_lawSource a (hF ω) hC) s hx hT

/-- Solutions exist for all cutoffs, measurably. -/
private lemma R17_sols (h3 : H07_measurable) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : ℕ → Ω → Measure E4) (hDm : ∀ b, 1 ≤ b → Measurable (D b))
    (hg : ∀ᵐ ω ∂P, ∀ b, 1 ≤ b → GoodMeasure (D b ω)) (g : ℕ → Ω → E4 → ℝ → ℝ)
    (hgm : ∀ b, Measurable fun q : Ω × E4 × ℝ => g b q.1 q.2.1 q.2.2)
    (hgs : ∀ᵐ ω ∂P, ∀ b, IsSource (g b ω)) : ∃ v, Sols P D g v := by
  have h : ∀ b, ∃ v : Ω → ℝ → E4 → ℝ≥0∞, 1 ≤ b →
      Measurable (fun q : Ω × ℝ × E4 => v q.1 q.2.1 q.2.2) ∧
        ∀ᵐ ω ∂P, Solves (D b ω) (g b ω) (v ω) := by
    intro b
    by_cases hb : 1 ≤ b
    · have hgg : ∀ᵐ ω ∂P, GoodMeasure (D b ω) ∧ IsSource (g b ω) := by
        filter_upwards [hg, hgs] with ω h h'
        exact ⟨h b hb, h' b⟩
      obtain ⟨v, hv⟩ := h3 Ω P (D b) (g b) (hDm b hb) (hgm b) hgg
      exact ⟨v, fun _ => hv⟩
    · exact ⟨fun _ _ _ => 0, fun h => absurd h hb⟩
  choose v hv using h
  exact ⟨v, hv⟩

/-! ### The bounds on a coupling space -/

/-- `E ∫ φ v(T)`. -/
private noncomputable def R17_M (P : Measure Ω) (φ : E4 → ℝ) (T : ℝ)
    (v : Ω → ℝ → E4 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (φ q.2) * v q.1 T q.2 ∂P.prod (volume : Measure E4)

private lemma R17_lintegral_test (P : Measure Ω) [IsProbabilityMeasure P] {φ : E4 → ℝ}
    (hφi : Integrable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφm : Measurable φ) :
    ∫⁻ q, ENNReal.ofReal (φ q.2) ∂P.prod (volume : Measure E4) = ENNReal.ofReal (∫ x, φ x) := by
  have hm : Measurable fun q : Ω × E4 => ENNReal.ofReal (φ q.2) :=
    (hφm.comp measurable_snd).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  exact (ofReal_integral_eq_lintegral_ofReal hφi (ae_of_all _ hφ0)).symm

private lemma R17_coupled (h1 : H01_finitePoints) (h2 : H03_comparison) (h3 : H07_measurable)
    (h6 : R06_removeBarrier) (h7 : R07_shift) (h8 : R09_lower)
    {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {J : ℕ → ℝ → ℝ} {Jlim : ℝ → ℝ} (hJ : IsCoeff χ J Jlim)
    {Jinf : ℝ} (hJinf : 0 < Jinf) (hlim : Tendsto Jlim atTop (𝓝 Jinf))
    (hPE : PinnedEvolution χ Jlim)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4)
    (hC : CData χ Nk P h Fl X F Xlim D) (hg : R17_Good P D F)
    (v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞)
    (hv : ∀ b B : ℕ, 1 ≤ b → R17_Sol P D F b B (v b B))
    {T : ℝ} (hT : 0 < T) (φ : E4 → ℝ) (hφ : IsTestFn Set.univ φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x, φ x ≤ 1) :
    (∀ B : ℕ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ b, 1 ≤ b → R17_M P φ T (v b B) ≤ C) ∧
      ∃ C : ℝ, ∀ B : ℕ, ∀ᶠ b in atTop,
        (B : ℝ) * (∫ x, φ x) - C ≤ (R17_M P φ T (v b B)).toReal := by
  have hin := hC.coupling.input
  have hFc : ∀ ω, Continuous fun x => F x ω := hin.pinned.continuous
  have hFm := R17_field_measurable hin.pinned
  have hφm : Measurable φ := hφ.1.continuous.measurable
  have hφi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hI0 : 0 ≤ ∫ x, φ x := integral_nonneg hφ0
  set c0 : ℝ := Real.log Jinf / 2 with hc0
  -- the coefficient
  have hJ0 : ∀ z, 0 ≤ Jlim z := fun z => by
    have h := (hJ.lim_uniform |z|).tendsto_at (abs_le.1 (le_refl |z|))
    exact ge_of_tendsto' h fun k => hJ.nonneg _ Nat.one_le_two_pow z
  have hJM : ∀ z, Jlim z ≤ Jinf := hJ.lim_monotone.ge_of_tendsto hlim
  have hJm := hJ.lim_continuous.measurable
  -- the solutions of the equations with the cutoff and of the shifted levels
  have hDm : ∀ b, 1 ≤ b → Measurable (D b) := fun b hb => (hC.barrier b hb).measurable
  have hcut : ∀ A : ℕ, ∃ u, Sols P D (fun b ω => cutSource Jlim b A fun x => F x ω) u := by
    intro A
    refine R17_sols h3 P D hDm hC.good _ (fun b => ?_) ?_
    · have hF' : Measurable fun q : Ω × E4 × ℝ => F q.2.1 q.1 :=
        hFm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have hy : Measurable fun q : Ω × E4 × ℝ => (A : ℝ) + F q.2.1 q.1 - q.2.2 :=
        (measurable_const.add hF').sub (measurable_snd.comp measurable_snd)
      exact (hy.const_mul 2).exp.mul (hJm.comp (hy.const_add (b : ℝ)))
    · filter_upwards [hg] with ω hω b
      obtain ⟨-, -, C, hC'⟩ := hω
      exact R17_cutSource hJ.lim_continuous hJ.lim_monotone hJ0 hJM _ _ (hFc ω) hC'
  choose u hu using hcut
  have hshift : ∀ A : ℕ, ∃ z, Sols P D (fun _ ω => lawSource (A + c0) fun x => F x ω) z := by
    intro A
    refine R17_sols h3 P D hDm hC.good _ (fun b => ?_) ?_
    · have hF' : Measurable fun q : Ω × E4 × ℝ => F q.2.1 q.1 :=
        hFm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have hy : Measurable fun q : Ω × E4 × ℝ => (A : ℝ) + c0 + F q.2.1 q.1 - q.2.2 :=
        (measurable_const.add hF').sub (measurable_snd.comp measurable_snd)
      exact (hy.const_mul 2).exp
    · filter_upwards [hg] with ω hω b
      obtain ⟨-, -, C, hC'⟩ := hω
      exact R17_lawSource _ (hFc ω) hC'
  choose z hz using hshift
  -- the level used for `B`
  have hA : ∀ B : ℕ, ∃ A : ℕ, (B : ℝ) ≤ A + c0 ∧ 0 ≤ (A : ℝ) + c0 := by
    intro B
    refine ⟨⌈(B : ℝ) + |c0|⌉₊, ?_⟩
    have h := Nat.le_ceil ((B : ℝ) + |c0|)
    have h' := neg_abs_le c0
    have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  -- the supremum over the cutoffs
  have hzm : ∀ A n : ℕ, Measurable fun q : Ω × E4 => z A (n + 1) q.1 T q.2 := fun A n =>
    R17_slice (hz A (n + 1) (Nat.le_add_left 1 n)).1 T
  set S : ℕ → ℝ≥0∞ := fun A => ∫⁻ q, ENNReal.ofReal (φ q.2) * (⨆ n, z A (n + 1) q.1 T q.2)
    ∂P.prod (volume : Measure E4) with hS
  have hSm : ∀ A, Measurable fun q : Ω × E4 =>
      ENNReal.ofReal (φ q.2) * (⨆ n, z A (n + 1) q.1 T q.2) := fun A =>
    (hφm.comp measurable_snd).ennreal_ofReal.mul (Measurable.iSup fun n => hzm A n)
  have heq : ∀ A : ℕ, 0 ≤ (A : ℝ) + c0 → ∀ᵐ ω ∂P, ∀ᵐ x : E4,
      (⨆ b, u A (b + 1) ω T x) = ⨆ b, z A (b + 1) ω T x := fun A hA0 =>
    h7 χ hχ J Jlim hJ Jinf hJinf hlim Ω P X F D hin hC.barrier hC.good hC.mono A hA0 (u A) (z A)
      (hu A) (hz A) T hT
  have hSfin : ∀ A : ℕ, 0 ≤ (A : ℝ) + c0 → S A ≠ ∞ := by
    intro A hA0
    have hK : IsCompact (tsupport φ) := hφ.2.1
    obtain ⟨C, hCt, hCb⟩ := (h6 χ hχ J Jlim hJ hPE Ω P Nk h Fl X F Xlim D hC A (u A) (hu A)
      T hT).2.1 _ hK
    have e : S A = ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (φ x) * (⨆ n, z A (n + 1) ω T x)) ∂P :=
      lintegral_prod _ (hSm A).aemeasurable
    rw [e]
    refine ne_top_of_le_ne_top hCt (le_trans (lintegral_mono_ae ?_) hCb)
    filter_upwards [heq A hA0] with ω hω
    rw [← lintegral_indicator hK.measurableSet]
    refine lintegral_mono_ae ?_
    filter_upwards [hω] with x hx
    rw [← hx]
    by_cases hxK : x ∈ tsupport φ
    · rw [Set.indicator_of_mem hxK]
      exact (mul_le_mul_left (ENNReal.ofReal_le_one.2 (hφ1 x)) _).trans_eq (one_mul _)
    · rw [image_eq_zero_of_notMem_tsupport hxK, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
  have hzb : ∀ A b : ℕ, 1 ≤ b → ∀ q : Ω × E4,
      z A b q.1 T q.2 ≤ ⨆ n, z A (n + 1) q.1 T q.2 := by
    intro A b hb q
    refine le_iSup_of_le (b - 1) (le_of_eq ?_)
    rw [Nat.sub_add_cancel hb]
  refine ⟨fun B => ?_, ?_⟩
  · obtain ⟨A, hBA, hA0⟩ := hA B
    refine ⟨S A, hSfin A hA0, fun b hb => lintegral_mono_ae ?_⟩
    filter_upwards [R17_le h1 h2 hFc hg hb le_rfl hBA (hv b B hb) (hz A b hb) T] with q hq
    exact mul_le_mul_right (hq.trans (hzb A b hb q)) _
  · obtain ⟨C0, hC0⟩ := h8 χ hχ J Jlim hJ Ω P Nk h Fl X F Xlim D hC hPE u hu T hT φ hφ hφ0
    refine ⟨C0 + |c0| * (∫ x, φ x) + 1, fun B => ?_⟩
    obtain ⟨A, hBA, hA0⟩ := hA B
    have hSA := hSfin A hA0
    -- the lower bound for the supremum
    have hfin : ∀ᵐ q ∂P.prod (volume : Measure E4),
        ENNReal.ofReal (φ q.2) * (⨆ n, z A (n + 1) q.1 T q.2) < ∞ :=
      ae_lt_top (hSm A) hSA
    have htR : (fun q : Ω × E4 =>
          (ENNReal.ofReal (φ q.2) * (⨆ n, z A (n + 1) q.1 T q.2)).toReal)
        = fun q => (⨆ n, z A (n + 1) q.1 T q.2).toReal * φ q.2 := by
      funext q
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hφ0 _), mul_comm]
    have hi1 : Integrable (fun q : Ω × E4 => (⨆ n, z A (n + 1) q.1 T q.2).toReal * φ q.2)
        (P.prod volume) := by
      rw [← htR]
      exact integrable_toReal_of_lintegral_ne_top (hSm A).aemeasurable hSA
    have hi2 : Integrable (fun q : Ω × E4 => (A : ℝ) * φ q.2) (P.prod volume) :=
      (hφi.comp_snd P).const_mul _
    have hint : ∫ q, ((⨆ n, z A (n + 1) q.1 T q.2).toReal - A) * φ q.2 ∂P.prod volume
        = (S A).toReal - A * ∫ x, φ x := by
      simp only [sub_mul]
      rw [integral_sub hi1 hi2, ← htR, integral_toReal (hSm A).aemeasurable hfin,
        integral_const_mul, integral_fun_snd, probReal_univ, one_smul]
    have hlow : -C0 ≤ (S A).toReal - A * ∫ x, φ x := by
      have hi : Integrable (fun q : Ω × E4 => ((⨆ n, z A (n + 1) q.1 T q.2).toReal - A) * φ q.2)
          (P.prod volume) := by
        simp only [sub_mul]
        exact hi1.sub hi2
      rw [← hint, integral_prod _ hi]
      refine (hC0 A).2.trans_eq (integral_congr_ae ?_)
      filter_upwards [heq A hA0] with ω hω
      refine integral_congr_ae ?_
      filter_upwards [hω] with x hx
      rw [hx]
    -- monotone convergence in the cutoff
    set m : ℕ → ℝ≥0∞ := fun n => R17_M P φ T (z A (n + 1)) with hm
    have hstep : ∀ n : ℕ, ∀ᵐ q ∂P.prod (volume : Measure E4),
        z A (n + 1) q.1 T q.2 ≤ z A (n + 1 + 1) q.1 T q.2 := fun n =>
      R17_le h1 h2 hFc hg (Nat.le_add_left 1 n) (Nat.le_succ _) le_rfl
        (hz A _ (Nat.le_add_left 1 n)) (hz A _ (Nat.le_add_left 1 (n + 1))) T
    have hmm : Monotone m := monotone_nat_of_le_succ fun n => by
      refine lintegral_mono_ae ?_
      filter_upwards [hstep n] with q hq
      exact mul_le_mul_right hq _
    have hsup : S A = ⨆ n, m n := by
      have h := lintegral_iSup' (μ := P.prod (volume : Measure E4))
        (f := fun n q => ENNReal.ofReal (φ q.2) * z A (n + 1) q.1 T q.2)
        (fun n => ((hφm.comp measurable_snd).ennreal_ofReal.mul (hzm A n)).aemeasurable)
        (by
          filter_upwards [ae_all_iff.2 hstep] with q hq
          exact monotone_nat_of_le_succ fun n => mul_le_mul_right (hq n) _)
      simp only [hS, hm, R17_M, ENNReal.mul_iSup]
      exact h
    have htend : Tendsto (fun b => (R17_M P φ T (z A b)).toReal) atTop (𝓝 (S A).toReal) := by
      refine (tendsto_add_atTop_iff_nat 1).1 ?_
      refine (ENNReal.tendsto_toReal hSA).comp ?_
      rw [hsup]
      exact tendsto_atTop_iSup hmm
    filter_upwards [htend.eventually_const_le (sub_one_lt (S A).toReal), eventually_ge_atTop 1]
      with b hbS hb
    -- from the shifted level back to the level `B`
    have hMfin : R17_M P φ T (v b B) ≠ ∞ := by
      refine ne_top_of_le_ne_top hSA (lintegral_mono_ae ?_)
      filter_upwards [R17_le h1 h2 hFc hg hb le_rfl hBA (hv b B hb) (hz A b hb) T] with q hq
      exact mul_le_mul_right (hq.trans (hzb A b hb q)) _
    have hMz : R17_M P φ T (z A b)
        ≤ R17_M P φ T (v b B) + ENNReal.ofReal ((A + c0 - B) * ∫ x, φ x) := by
      have h1' : R17_M P φ T (z A b) ≤ ∫⁻ q, (ENNReal.ofReal (φ q.2) * v b B q.1 T q.2
          + ENNReal.ofReal (A + c0 - B) * ENNReal.ofReal (φ q.2)) ∂P.prod volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [R17_le_add h1 h2 hFc hg hb hBA (hv b B hb) (hz A b hb) T] with q hq
        refine (mul_le_mul_right hq _).trans_eq ?_
        rw [mul_add, mul_comm (ENNReal.ofReal (φ q.2)) (ENNReal.ofReal (A + c0 - B))]
      have hm1 : Measurable fun q : Ω × E4 => ENNReal.ofReal (φ q.2) * v b B q.1 T q.2 :=
        (hφm.comp measurable_snd).ennreal_ofReal.mul (R17_slice (hv b B hb).1 T)
      rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        R17_lintegral_test P hφi hφ0 hφm, ← ENNReal.ofReal_mul (by linarith)] at h1'
      exact h1'
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hMfin, ENNReal.ofReal_ne_top⟩) hMz
    rw [ENNReal.toReal_add hMfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (by linarith) hI0)] at hreal
    have hc : c0 * (∫ x, φ x) ≤ |c0| * ∫ x, φ x := mul_le_mul_of_nonneg_right (le_abs_self _) hI0
    have e : ((A : ℝ) + c0 - B) * (∫ x, φ x)
        = (A : ℝ) * (∫ x, φ x) + c0 * (∫ x, φ x) - (B : ℝ) * ∫ x, φ x := by ring
    linarith

/-! ### The theorem -/

theorem R17_lawBounds_holds (h1 : H01_finitePoints) (h2 : H03_comparison) (h3 : H07_measurable)
    (h4 : M03_limit) (h5 : M04_properties) (h6 : R06_removeBarrier) (h7 : R07_shift)
    (h8 : R09_lower) (h9 : R16_transfer) (h10 : S14_coupling) (h11 : S11_scaleLimit)
    (h12 : S13_pinnedGrowth) : R17_lawBounds := by
  intro χ hχ J Jlim hJ Jinf hJinf hlim hPE Ω _ P _ X F hin D hD v hv T hT
  have hFc : ∀ ω, Continuous fun x => F x ω := hin.pinned.continuous
  have hg : R17_Good P D F := by
    have m := h5 χ hχ Ω P X F hin D hD
    have ha : ∀ᵐ ω ∂P, ∀ b, 1 ≤ b → GoodMeasure (D b ω) :=
      ae_all_iff.2 fun b => eventually_imp_distrib_left.2 fun hb => m.1 b hb
    have hb : ∀ᵐ ω ∂P, ∀ b b', 1 ≤ b → b ≤ b' → D b ω ≤ D b' ω :=
      ae_all_iff.2 fun b => ae_all_iff.2 fun b' => eventually_imp_distrib_left.2 fun hb =>
        eventually_imp_distrib_left.2 fun hbb => m.2.2.1 b b' hb hbb
    filter_upwards [ha, hb, h12 χ hχ Ω P X F hin] with ω x y z
    exact ⟨x, y, z⟩
  have hsol : ∀ b A : ℕ, 1 ≤ b → R17_Sol P D F b A (v b A) := fun b A hb => hv b A hb
  -- the order
  have hmon : ∀ᵐ q ∂P.prod (volume : Measure E4), ∀ A b b' : ℕ, 1 ≤ b → b ≤ b' →
      lawU v T b A q.1 q.2 ≤ lawU v T b' A q.1 q.2 := by
    refine ae_all_iff.2 fun A => ae_all_iff.2 fun b => ae_all_iff.2 fun b' =>
      eventually_imp_distrib_left.2 fun hb => eventually_imp_distrib_left.2 fun hbb => ?_
    have hb' : 1 ≤ b' := hb.trans hbb
    filter_upwards [R17_le h1 h2 hFc hg hb hbb le_rfl (hsol b A hb) (hsol b' A hb') T,
      R17_lt_top h1 hFc hg hb' (hsol b' A hb') hT] with q hq hf
    exact sub_le_sub_right (ENNReal.toReal_mono hf.ne hq) _
  have hanti : ∀ᵐ q ∂P.prod (volume : Measure E4), ∀ b A A' : ℕ, 1 ≤ b → A ≤ A' →
      lawU v T b A' q.1 q.2 ≤ lawU v T b A q.1 q.2 := by
    refine ae_all_iff.2 fun b => ae_all_iff.2 fun A => ae_all_iff.2 fun A' =>
      eventually_imp_distrib_left.2 fun hb => eventually_imp_distrib_left.2 fun hAA => ?_
    have hAA' : (A : ℝ) ≤ A' := Nat.cast_le.2 hAA
    filter_upwards [R17_le_add h1 h2 hFc hg hb hAA' (hsol b A hb) (hsol b A' hb) T,
      R17_lt_top h1 hFc hg hb (hsol b A hb) hT] with q hq hf
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.ne, ENNReal.ofReal_ne_top⟩) hq
    rw [ENNReal.toReal_add hf.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.2 hAA')] at h
    unfold lawU
    linarith
  refine ⟨?_, fun K hK => ?_⟩
  · filter_upwards [hmon, hanti] with q hm ha
    exact ⟨fun A b hb b' _ hbb => hm A b b' hb hbb, fun b hb A A' hAA => ha b A A' hb hAA⟩
  -- a smooth bump equal to one on `K`
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E4)
  let β : ContDiffBump (0 : E4) :=
    ⟨max R 1, max R 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _), lt_add_one _⟩
  set φ : E4 → ℝ := fun x => β x with hφd
  have hφ : IsTestFn Set.univ φ := ⟨β.contDiff, β.hasCompactSupport, Set.subset_univ _⟩
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => β.nonneg
  have hφ1 : ∀ x, φ x ≤ 1 := fun x => β.le_one
  have hφK : ∀ x ∈ K, φ x = 1 := fun x hx =>
    β.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hx))
  have hφm : Measurable φ := hφ.1.continuous.measurable
  have hφi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  -- the coupling space
  obtain ⟨s, hs, Ω', mΩ', P', hP', h, Fl, X', F', Xlim', hc⟩ :=
    h10 χ hχ (fun k => (k : ℝ) + 1)
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      (fun k => le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hin' := hc.input
  have hD'e : ∀ b, ∃ D' : Ω' → Measure E4, 1 ≤ b → IsBarrierMeasure P' X' b D' := by
    intro b
    by_cases hb : 1 ≤ b
    · obtain ⟨D', hD'⟩ := h4 χ hχ Ω' P' X' F' hin' b hb
      exact ⟨D', fun _ => hD'⟩
    · exact ⟨fun _ => 0, fun h => absurd h hb⟩
  choose D' hD' using hD'e
  have m' := h5 χ hχ Ω' P' X' F' hin' D' hD'
  have hgood' : ∀ᵐ ω ∂P', ∀ b, 1 ≤ b → GoodMeasure (D' b ω) :=
    ae_all_iff.2 fun b => eventually_imp_distrib_left.2 fun hb => m'.1 b hb
  have hmono' : ∀ᵐ ω ∂P', ∀ b b', 1 ≤ b → b ≤ b' → D' b ω ≤ D' b' ω :=
    ae_all_iff.2 fun b => ae_all_iff.2 fun b' => eventually_imp_distrib_left.2 fun hb =>
      eventually_imp_distrib_left.2 fun hbb => m'.2.2.1 b b' hb hbb
  have hC : CData χ (fun k => ((s k : ℕ) : ℝ) + 1) P' h Fl X' F' Xlim' D' :=
    ⟨hc, hD', hgood', hmono'⟩
  have hg' : R17_Good P' D' F' := by
    filter_upwards [hgood', hmono', h12 χ hχ Ω' P' X' F' hin'] with ω x y z
    exact ⟨x, y, z⟩
  have hv'e : ∀ B : ℕ, ∃ w, Sols P' D' (fun _ ω => lawSource B fun x => F' x ω) w := by
    intro B
    refine R17_sols h3 P' D' (fun b hb => (hD' b hb).measurable) hgood' _ (fun b => ?_) ?_
    · have hF' : Measurable fun q : Ω' × E4 × ℝ => F' q.2.1 q.1 :=
        (R17_field_measurable hin'.pinned).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have hy : Measurable fun q : Ω' × E4 × ℝ => (B : ℝ) + F' q.2.1 q.1 - q.2.2 :=
        (measurable_const.add hF').sub (measurable_snd.comp measurable_snd)
      exact (hy.const_mul 2).exp
    · filter_upwards [hg'] with ω hω b
      obtain ⟨-, -, C, hC'⟩ := hω
      exact R17_lawSource _ (hin'.pinned.continuous ω) hC'
  choose w hw using hv'e
  have hw' : ∀ b B : ℕ, 1 ≤ b → R17_Sol P' D' F' b B (w B b) := fun b B hb => hw B b hb
  obtain ⟨hU, CL, hL⟩ := R17_coupled h1 h2 h3 h6 h7 h8 hχ hJ hJinf hlim hPE P' _ h Fl X' F' Xlim'
    D' hC hg' (fun b B => w B b) hw' hT φ hφ hφ0 hφ1
  -- the same expectations on the given space
  obtain ⟨Xlim, hXlim⟩ := h11 χ hχ Ω P X F hin
  have htr : ∀ b B : ℕ, 1 ≤ b → R17_M P φ T (v b B) = R17_M P' φ T (w B b) := by
    intro b B hb
    have hid := h9 χ hχ Ω P X F hin Xlim D hXlim hD Ω' P' X' F' hin' Xlim' D' hc.scaleLimit hD'
      1 (fun _ => b) (fun _ => (B : ℝ)) (fun _ => T) (fun _ => φ) (fun _ => hb)
      (fun _ => ⟨hφ.1.continuous, hφ.2.1⟩) (fun _ => hφ0) 0 (fun j => j.elim0) (fun j => j.elim0)
      (fun _ => v b B) (fun _ => w B b) (fun _ => hsol b B hb) (fun _ => hw' b B hb)
    have h := (hid.comp (u := fun p => p.1 0)
      ((measurable_pi_apply 0).comp measurable_fst)).lintegral_eq
    have hm1 : Measurable fun q : Ω × E4 => ENNReal.ofReal (φ q.2) * v b B q.1 T q.2 :=
      (hφm.comp measurable_snd).ennreal_ofReal.mul (R17_slice (hsol b B hb).1 T)
    have hm2 : Measurable fun q : Ω' × E4 => ENNReal.ofReal (φ q.2) * w B b q.1 T q.2 :=
      (hφm.comp measurable_snd).ennreal_ofReal.mul (R17_slice (hw' b B hb).1 T)
    unfold R17_M
    rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
    exact h
  have hU' : ∀ B : ℕ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ b, 1 ≤ b → R17_M P φ T (v b B) ≤ C := by
    intro B
    obtain ⟨C, hCt, hCb⟩ := hU B
    exact ⟨C, hCt, fun b hb => (htr b B hb).trans_le (hCb b hb)⟩
  -- the integrals over `K`
  intro Q
  set E : Set (Ω × E4) := Set.univ ×ˢ K with hE
  have hEm : MeasurableSet E := MeasurableSet.univ.prod hK.measurableSet
  have hQ : Q = (P.prod (volume : Measure E4)).restrict E := by
    change P.prod (volume.restrict K) = _
    rw [hE, ← Measure.prod_restrict, Measure.restrict_univ]
  have : IsFiniteMeasure (volume.restrict K : Measure E4) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have : IsFiniteMeasure Q := by
    change IsFiniteMeasure (P.prod (volume.restrict K))
    infer_instance
  set κ : ℝ := (volume : Measure E4).real K with hκ
  have hκ0 : 0 ≤ κ := measureReal_nonneg
  have hQu : Q.real Set.univ = κ := by
    change (P.prod (volume.restrict K)).real Set.univ = _
    rw [← Set.univ_prod_univ, measureReal_prod_prod, probReal_univ, one_mul,
      measureReal_restrict_apply_univ]
  have hle : ∀ b B : ℕ, ∫⁻ q, v b B q.1 T q.2 ∂Q ≤ R17_M P φ T (v b B) := by
    intro b B
    rw [hQ, ← lintegral_indicator hEm]
    refine lintegral_mono fun q => ?_
    by_cases hq : q ∈ E
    · rw [Set.indicator_of_mem hq, hφK q.2 hq.2, ENNReal.ofReal_one, one_mul]
    · rw [Set.indicator_of_notMem hq]
      exact zero_le
  have hJfin : ∀ b B : ℕ, 1 ≤ b → ∫⁻ q, v b B q.1 T q.2 ∂Q ≠ ∞ := by
    intro b B hb
    obtain ⟨C, hCt, hCb⟩ := hU' B
    exact ne_top_of_le_ne_top hCt ((hle b B).trans (hCb b hb))
  have hsl : ∀ b B : ℕ, 1 ≤ b → Measurable fun q : Ω × E4 => v b B q.1 T q.2 :=
    fun b B hb => R17_slice (hsol b B hb).1 T
  have hint : ∀ b B : ℕ, 1 ≤ b → Integrable (fun q : Ω × E4 => (v b B q.1 T q.2).toReal) Q :=
    fun b B hb => integrable_toReal_of_lintegral_ne_top (hsl b B hb).aemeasurable (hJfin b B hb)
  have hval : ∀ b B : ℕ, 1 ≤ b → ∫ q, lawU v T b B q.1 q.2 ∂Q
      = (∫⁻ q, v b B q.1 T q.2 ∂Q).toReal - B * κ := by
    intro b B hb
    unfold lawU
    rw [integral_sub (hint b B hb) (integrable_const _),
      integral_toReal (hsl b B hb).aemeasurable (ae_lt_top (hsl b B hb) (hJfin b B hb)),
      integral_const, hQu, smul_eq_mul, mul_comm]
  refine ⟨fun b B hb => ?_, fun B => ?_, ?_⟩
  · exact memLp_one_iff_integrable.2 ((hint b B hb).sub (integrable_const _))
  · obtain ⟨C, hCt, hCb⟩ := hU' B
    refine ⟨C.toReal, fun b hb => ?_⟩
    rw [hval b B hb]
    have h := ENNReal.toReal_mono hCt ((hle b B).trans (hCb b hb))
    have h' : 0 ≤ (B : ℝ) * κ := mul_nonneg (Nat.cast_nonneg _) hκ0
    linarith
  · obtain ⟨C, hCt, hCb⟩ := hU' 0
    refine ⟨CL + C.toReal, fun B => ?_⟩
    filter_upwards [hL B, eventually_ge_atTop 1] with b hbL hb
    rw [hval b B hb]
    -- the part of the bump outside `K`
    set r : ℝ≥0∞ := ∫⁻ q, Eᶜ.indicator (fun q => ENNReal.ofReal (φ q.2)) q
      ∂P.prod (volume : Measure E4) with hr
    have hrsum : ENNReal.ofReal κ + r = ENNReal.ofReal (∫ x, φ x) := by
      have h1' : ∫⁻ q, E.indicator (fun q => ENNReal.ofReal (φ q.2)) q
          ∂P.prod (volume : Measure E4) = ENNReal.ofReal κ := by
        have e : E.indicator (fun q : Ω × E4 => ENNReal.ofReal (φ q.2)) = E.indicator 1 := by
          refine Set.indicator_congr fun q hq => ?_
          simp [hφK q.2 hq.2]
        rw [e, lintegral_indicator_one hEm, hE, Measure.prod_prod, measure_univ, one_mul, hκ,
          ofReal_measureReal hK.measure_lt_top.ne]
      rw [← h1', hr, lintegral_indicator hEm, lintegral_indicator hEm.compl,
        lintegral_add_compl _ hEm, R17_lintegral_test P hφi hφ0 hφm]
    have hrt : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hrsum ▸ le_add_self)
    have hrr : r.toReal = (∫ x, φ x) - κ := by
      have h := congrArg ENNReal.toReal hrsum
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hrt, ENNReal.toReal_ofReal hκ0,
        ENNReal.toReal_ofReal (integral_nonneg hφ0)] at h
      linarith
    have hsplit : R17_M P φ T (v b B) ≤ (∫⁻ q, v b B q.1 T q.2 ∂Q) + R17_M P φ T (v b 0)
        + ENNReal.ofReal B * r := by
      have hae := R17_le_add h1 h2 hFc hg hb (a := ((0 : ℕ) : ℝ)) (a' := (B : ℝ))
        (Nat.cast_le.2 (Nat.zero_le B)) (hsol b 0 hb) (hsol b B hb) T
      have h1' : R17_M P φ T (v b B) ≤ ∫⁻ q, (E.indicator (fun q => v b B q.1 T q.2) q
          + ENNReal.ofReal (φ q.2) * v b 0 q.1 T q.2
          + ENNReal.ofReal B * Eᶜ.indicator (fun q => ENNReal.ofReal (φ q.2)) q)
          ∂P.prod volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with q hq
        rw [Nat.cast_zero, sub_zero] at hq
        by_cases hqE : q ∈ E
        · rw [Set.indicator_of_mem hqE, hφK q.2 hqE.2, ENNReal.ofReal_one, one_mul]
          exact le_add_right (le_add_right le_rfl)
        · rw [Set.indicator_of_notMem hqE, Set.indicator_of_mem (Set.mem_compl hqE), zero_add]
          refine (mul_le_mul_right hq _).trans_eq ?_
          rw [mul_add, mul_comm (ENNReal.ofReal (φ q.2)) (ENNReal.ofReal B)]
      have hm0 : Measurable fun q : Ω × E4 => ENNReal.ofReal (φ q.2) * v b 0 q.1 T q.2 :=
        (hφm.comp measurable_snd).ennreal_ofReal.mul (hsl b 0 hb)
      have hm1 : Measurable (E.indicator fun q : Ω × E4 => v b B q.1 T q.2) :=
        (hsl b B hb).indicator hEm
      have hm2 : Measurable fun q : Ω × E4 => E.indicator (fun q => v b B q.1 T q.2) q
          + ENNReal.ofReal (φ q.2) * v b 0 q.1 T q.2 := hm1.add hm0
      rw [lintegral_add_left hm2, lintegral_add_left hm1, lintegral_indicator hEm, ← hQ,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1'
      exact h1'
    have hM0 : R17_M P φ T (v b 0) ≠ ∞ := ne_top_of_le_ne_top hCt (hCb b hb)
    have hBr : ENNReal.ofReal B * r ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrt
    have htop : (∫⁻ q, v b B q.1 T q.2 ∂Q) + R17_M P φ T (v b 0) ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨hJfin b B hb, hM0⟩
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨htop, hBr⟩) hsplit
    rw [ENNReal.toReal_add htop hBr, ENNReal.toReal_add (hJfin b B hb) hM0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Nat.cast_nonneg B), hrr, ← htr b B hb] at *
    have h0 := ENNReal.toReal_mono hCt (hCb b hb)
    have e : (B : ℝ) * ((∫ x, φ x) - κ) = (B : ℝ) * (∫ x, φ x) - B * κ := by ring
    linarith

end D4
