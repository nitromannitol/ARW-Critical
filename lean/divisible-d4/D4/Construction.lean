/-
The right side exists on every space carrying the fields: the assembly of
`construction_exists` from the statements of the sections.
-/
import D4.Pieces.Removal
import D4.Pieces.Scales
import D4.Pieces.Heat

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem heatSolves_iff (μ : Measure E4) (f : E4 → ℝ) (A : ℝ) (v : ℝ → E4 → ℝ≥0∞) :
    HeatSolves μ f A v ↔ Solves μ (lawSource A f) v := by
  have h : ∀ (y : E4) (w : ℝ≥0∞), reaction (f y) A w = srcVal (lawSource A f) y w := by
    intro y w
    unfold reaction srcVal lawSource
    split_ifs
    · rfl
    · congr 3; ring
  unfold HeatSolves Solves
  simp only [h]

theorem isSource_lawSource (A : ℝ) (f : E4 → ℝ) (hf : Continuous f)
    (hg : ∃ C : ℝ, ∀ x : E4, |f x| ≤ C * Real.log (2 + ‖x‖)) : IsSource (lawSource A f) := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : Measurable f := hf.measurable
    unfold lawSource Function.uncurry
    fun_prop
  · intro y
    unfold lawSource
    fun_prop
  · intro y a _ b _ hab
    exact Real.exp_le_exp.mpr (by linarith)
  · intro y v _
    exact (Real.exp_pos _).le
  · refine ⟨Real.exp (2 * A) * 2 ^ ⌈2 * |C|⌉₊, ⌈2 * |C|⌉₊, fun y v hv => ?_⟩
    set k := ⌈2 * |C|⌉₊ with hk
    have h2 : (0 : ℝ) < 2 + ‖y‖ := by positivity
    have hlog : 0 ≤ Real.log (2 + ‖y‖) := Real.log_nonneg (by linarith [norm_nonneg y])
    have hfy : 2 * f y ≤ k * Real.log (2 + ‖y‖) := by
      have h1 : f y ≤ |C| * Real.log (2 + ‖y‖) :=
        (le_abs_self _).trans ((hC y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hlog))
      have h3 : 2 * |C| ≤ (k : ℝ) := Nat.le_ceil _
      nlinarith
    calc lawSource A f y v = Real.exp (2 * (A + f y - v)) := rfl
      _ ≤ Real.exp (2 * A + k * Real.log (2 + ‖y‖)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (2 * A) * (2 + ‖y‖) ^ k := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log h2]
      _ ≤ Real.exp (2 * A) * (2 * (1 + ‖y‖)) ^ k := by
          gcongr
          linarith [norm_nonneg y]
      _ = Real.exp (2 * A) * 2 ^ k * (1 + ‖y‖) ^ k := by rw [mul_pow, mul_assoc]

/-- The coefficient and the pinned evolution, from the statements of §6-§8. -/
theorem coefficients_of_pieces (c21 : C21_coefficients) (c26 : C26_chargeLimit)
    (e12 : E12_evolutionLimit) (r04 : R04_finite) (r05 : R05_pinned)
    (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) :
    ∃ J Jlim, IsCoeff χ J Jlim ∧ ∃ Jinf : ℝ, 0 < Jinf ∧ Tendsto Jlim atTop (𝓝 Jinf) ∧
      PinnedEvolution χ Jlim := by
  obtain ⟨J, Jlim, hJ⟩ := c21 χ hχ
  have hC : ChargeLimit χ J := c26 χ hχ J Jlim hJ
  have hE : EvolutionLimit χ Jlim := e12 χ hχ J Jlim hJ hC
  obtain ⟨Jinf, hpos, hlim⟩ := r04 χ hχ J Jlim hJ hE
  exact ⟨J, Jlim, hJ, Jinf, hpos, hlim, r05 χ hχ J Jlim hJ hE ⟨Jinf, hlim⟩⟩

/-- `construction_exists` from the statements. -/
theorem construction_of_pieces (s11 : S11_scaleLimit) (s13 : S13_pinnedGrowth) (m03 : M03_limit)
    (m04 : M04_properties) (h01 : H01_finitePoints) (h02 : H02_finiteContinuous)
    (h04 : H04_unique) (h07 : H07_measurable) (c21 : C21_coefficients) (c26 : C26_chargeLimit)
    (e12 : E12_evolutionLimit) (r04 : R04_finite) (r05 : R05_pinned) (r10 : R10_limits)
    (r17 : R17_lawBounds)
    (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ) (hin : IsInput χ P X F) :
    ∃ Xlim D v W, IsConstruction P X F Xlim D v W := by
  obtain ⟨Xlim, hXlim⟩ := s11 χ hχ Ω P X F hin
  have hD : ∀ b : ℕ, ∃ D : Ω → Measure E4, 1 ≤ b → IsBarrierMeasure P X b D := by
    intro b
    by_cases hb : 1 ≤ b
    · obtain ⟨D, hD⟩ := m03 χ hχ Ω P X F hin b hb
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose D hD using hD
  have hgood := (m04 χ hχ Ω P X F hin D hD).1
  have hsrc : ∀ A : ℕ, ∀ᵐ ω ∂P, IsSource (lawSource A fun x => F x ω) := by
    intro A
    filter_upwards [s13 χ hχ Ω P X F hin] with ω hω
    exact isSource_lawSource _ _ (hin.pinned.continuous ω) hω
  have hFm : Measurable (Function.uncurry F) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => hin.pinned.continuous ω)
      (fun x => hin.pinned.measurable x)
  have hv : ∀ b A : ℕ, ∃ v : Ω → ℝ → E4 → ℝ≥0∞,
      Measurable (fun q : Ω × ℝ × E4 => v q.1 q.2.1 q.2.2) ∧
      (1 ≤ b → ∀ᵐ ω ∂P, Solves (D b ω) (lawSource A fun x => F x ω) (v ω)) := by
    intro b A
    by_cases hb : 1 ≤ b
    · have hg : Measurable (fun q : Ω × E4 × ℝ => lawSource A (fun x => F x q.1) q.2.1 q.2.2) := by
        have : Measurable (fun q : Ω × E4 × ℝ => F q.2.1 q.1) :=
          hFm.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
        unfold lawSource
        fun_prop
      obtain ⟨v, hvm, hvs⟩ := h07 Ω P (D b) (fun ω => lawSource A fun x => F x ω)
        (hD b hb).measurable hg
        (by filter_upwards [hgood b hb, hsrc A] with ω h1 h2 using ⟨h1, h2⟩)
      exact ⟨v, hvm, fun _ => hvs⟩
    · exact ⟨fun _ _ _ => 0, measurable_const, fun h => absurd h hb⟩
  choose v hvm hvs using hv
  obtain ⟨J, Jlim, hJ, Jinf, hpos, hlim, hpin⟩ :=
    coefficients_of_pieces c21 c26 e12 r04 r05 χ hχ
  have hW : ∀ T : ℝ, ∃ (wA : ℕ → Ω → E4 → ℝ) (W : Ω → E4 → ℝ), 0 < T →
      (∀ K : Set E4, IsCompact K →
        let Q := P.prod (volume.restrict K)
        (∀ b A, 1 ≤ b → MemLp (fun q : Ω × E4 => (v b A q.1 T q.2).toReal - A) 1 Q) ∧
        (∀ A, MemLp (fun q : Ω × E4 => wA A q.1 q.2) 1 Q) ∧
        MemLp (fun q : Ω × E4 => W q.1 q.2) 1 Q ∧
        (∀ A, Tendsto (fun b => eLpNorm
          (fun q : Ω × E4 => (v b A q.1 T q.2).toReal - A - wA A q.1 q.2) 1 Q) atTop (𝓝 0)) ∧
        Tendsto (fun A => eLpNorm (fun q : Ω × E4 => wA A q.1 q.2 - W q.1 q.2) 1 Q)
          atTop (𝓝 0)) ∧
      (∀ᵐ q ∂P.prod (volume : Measure E4),
        (∀ A, MonotoneOn (fun b => (v b A q.1 T q.2).toReal - A) (Set.Ici 1)) ∧
        Antitone (fun A => wA A q.1 q.2)) := by
    intro T
    by_cases hT : 0 < T
    · have hb := r17 χ hχ J Jlim hJ Jinf hpos hlim hpin Ω P X F hin D hD v
        (fun b A h1 => ⟨hvm b A, hvs b A h1⟩) T hT
      have hmeas : ∀ b A, Measurable (Function.uncurry (lawU v T b A)) := by
        intro b A
        have : Measurable (fun q : Ω × E4 => v b A q.1 T q.2) :=
          (hvm b A).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
        exact this.ennreal_toReal.sub measurable_const
      obtain ⟨wA, W, _, _, hK, hanti⟩ := r10 Ω P (lawU v T) hmeas hb.1 hb.2
      refine ⟨wA, W, fun _ => ⟨fun K hKc => ?_, ?_⟩⟩
      · exact ⟨(hb.2 K hKc).1, (hK K hKc).1, (hK K hKc).2.1, (hK K hKc).2.2.1,
          (hK K hKc).2.2.2⟩
      · filter_upwards [hb.1, hanti] with q h1 h2 using ⟨h1.1, h2⟩
    · exact ⟨fun _ _ _ => 0, fun _ _ => 0, fun h => absurd h hT⟩
  choose wA W hW using hW
  refine ⟨Xlim, D, v, W, hXlim, hD, ?_, ?_, ?_, fun T hT => ⟨wA T, hW T hT⟩⟩
  · intro b A hb
    filter_upwards [hvs b A hb] with ω h
    exact (heatSolves_iff _ _ _ _).2 h
  · intro b A hb
    filter_upwards [hvs b A hb, hgood b hb, hsrc A] with ω h1 h2 h3 v' hv'
    exact h04 _ h2 _ h3 v' _ ((heatSolves_iff _ _ _ _).1 hv') h1
  · intro b A hb
    filter_upwards [hvs b A hb, hgood b hb, hsrc A] with ω h1 h2 h3
    obtain ⟨hL, hμ⟩ := h01 _ h2
    constructor
    · filter_upwards [hL] with x hx
      exact (h02 _ h2 _ h3 _ h1 x hx).1
    · filter_upwards [hμ] with x hx
      exact (h02 _ h2 _ h3 _ h1 x hx).1

end D4
