/-
The record family is a limit family for the new scales, in the units `q` (lines 1208 to 1215).
The properties that only concern the limit are those of the record family. The properties that
concern the discrete maps hold because the new scales have the same lengths and units. The
three moment bounds are those of a limit family for the new scales, which has the same laws.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Lengths.Statements
import PairedD1.LimitFamily.ScaleFacts

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Lengths

/-- A sequence given along a subsequence and completed outside it. -/
private lemma UpgradePiece_glue {g : ℕ → ℕ} (hg : StrictMono g) {β γ : Type*} (a b : ℕ → β)
    (F : β → ℕ → γ) {f : Filter γ} (ha : Tendsto (fun j => F (a j) (g j)) atTop f)
    (hb : Tendsto (fun k => F (b k) k) atTop f) :
    Tendsto (fun k => F (Function.extend g a b k) k) atTop f := by
  refine tendsto_atTop'.2 fun s hs => ?_
  obtain ⟨N1, h1⟩ := tendsto_atTop'.1 ha s hs
  obtain ⟨N2, h2⟩ := tendsto_atTop'.1 hb s hs
  refine ⟨max (g N1) N2, fun k hk => ?_⟩
  by_cases h : ∃ j, g j = k
  · obtain ⟨j, rfl⟩ := h
    rw [hg.injective.extend_apply]
    exact h1 j (hg.le_iff_le.1 ((le_max_left _ _).trans hk))
  · rw [Function.extend_apply' _ _ _ h]
    exact h2 k ((le_max_right _ _).trans hk)

/-- The input units of record scales tend to infinity. -/
private lemma UpgradePiece_inUnit (𝓜 : Set Model) {lam : Model} {ε : ℕ → ℝ} {S : Scales}
    (hS : RecordScales 𝓜 lam ε S) : Tendsto (fun k => S.inUnit k) atTop atTop := by
  have hunit : ∀ k, S.unit k = dNorm lam (S.n k) := by
    intro k
    have h0 : (S.n k : ℝ) ≠ 0 := by
      have := hS.n_pos k
      positivity
    rw [Scales.unit, hS.Q_eq, div_self h0, Real.one_rpow, mul_one]
  have hlow : ∀ k, S.Q k 1 ≤ S.unit k := by
    intro k
    have h1 : (1 : ℝ) ≤ S.n k := by exact_mod_cast hS.n_pos k
    have he := hS.eps_lt k
    rw [hunit, hS.Q_eq, ite_eq_left (hS.n_pos k)]
    refine mul_le_of_le_one_right (hS.d_pos k).le (Real.rpow_le_one (by positivity) ?_ ?_)
    · rw [Nat.cast_one, div_le_one (one_pos.trans_le h1)]
      exact h1
    · linarith
  refine tendsto_atTop_mono (fun k => (hlow k).trans ?_) hS.low_top
  have h1 : (1 : ℝ) ≤ S.n k := by exact_mod_cast hS.n_pos k
  have h0 : 0 ≤ S.unit k := by
    rw [hunit]
    exact (hS.d_pos k).le
  exact le_mul_of_one_le_left h0 h1

/-- The normalized discrete maps depend on the scales through the length and the unit. -/
private lemma UpgradePiece_discAt (lam : Model) (θ : ℝ) {S S' : Scales} {j j' : ℕ} (hn : S.n j = S'.n j')
    (hu : S.unit j = S'.unit j') (x y : ℚ) (a c : ℤ) (ω : LineEnv) :
    discAt lam θ S j x y a c ω = discAt lam θ S' j' x y a c ω := by
  simp only [discAt, hn, hu]

private lemma UpgradePiece_disc (lam : Model) (θ : ℝ) {S S' : Scales} {j j' : ℕ} (hn : S.n j = S'.n j')
    (hu : S.unit j = S'.unit j') (e : Eval) (ω : LineEnv) :
    disc lam θ S j e ω = disc lam θ S' j' e ω := by
  simp only [disc, discAt, Scales.inUnit, hn, hu]

private lemma UpgradePiece_discCut (lam : Model) (θ : ℝ) {S S' : Scales} {j j' : ℕ} (hn : S.n j = S'.n j')
    (hu : S.unit j = S'.unit j') (g : CutAt) (ω : LineEnv) :
    discCut lam θ S j g ω = discCut lam θ S' j' g ω := by
  have key : ∀ (T : Scales) (i : ℕ), discCut lam θ T i g ω
      = discCut lam θ ⟨fun _ => T.n i, fun _ _ => T.unit i, fun _ => 0⟩ 0 g ω := fun _ _ => rfl
  rw [key S j, key S' j', hn, hu]

private lemma UpgradePiece_ev (a c : ℝ) : Measurable fun d : MapData => d.ev a c :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (n : ℕ) (d : MapData) => d (below a n, below c n))
    fun _ => (measurable_pi_apply _).stronglyMeasurable).measurable

/-- Equal laws of the data give equal laws of the pair of responses at a real input pair. -/
private lemma UpgradePiece_val (hdata : DataStmt) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (h : MapFamily P F G)
    {x y : ℚ} (hxy : x < y) (a c : ℝ) :
    AEMeasurable (fun ω => (F x y a c ω, G x y a c ω)) P ∧
      P.map (fun ω => (F x y a c ω, G x y a c ω))
        = (P.map (dataOf F G x y)).map fun d => d.ev a c := by
  obtain ⟨hX, hae⟩ := hdata Ω P F G h x y hxy
  have heq : (fun d : MapData => d.ev a c) ∘ dataOf F G x y
      =ᵐ[P] fun ω => (F x y a c ω, G x y a c ω) := by
    filter_upwards [hae] with ω hω
    exact hω a c
  refine ⟨((UpgradePiece_ev a c).comp hX).aemeasurable.congr heq, ?_⟩
  rw [Measure.map_map (UpgradePiece_ev a c) hX]
  exact Measure.map_congr heq.symm

/-- A point within `2 L` of `w` is within `L` of `w - L` or of `w + L`. -/
private lemma UpgradePiece_half {z w L : ℝ} (h : |z - w| ≤ 2 * L) :
    ∃ b : Bool, |z - (w + if b then L else -L)| ≤ L := by
  rw [abs_le] at h
  by_cases hz : w ≤ z
  · refine ⟨true, ?_⟩
    rw [ite_eq_left rfl, abs_le]
    constructor <;> linarith [h.1, h.2]
  · refine ⟨false, ?_⟩
    rw [ite_eq_right Bool.false_ne_true, abs_le]
    constructor <;> linarith [h.1, h.2]

/-- The box bound passes to a family whose data have the same laws. -/
private lemma UpgradePiece_box {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ}
    {F' G' : ℚ → ℚ → ℝ → ℝ → Ω' → ℝ} (h : MapFamily P F G)
    (hX : ∀ x y, x < y → Measurable (dataOf F G x y))
    (hY : ∀ x y, x < y → Measurable (dataOf F' G' x y))
    (hlaw : ∀ x y, x < y → P.map (dataOf F G x y) = P'.map (dataOf F' G' x y))
    (q : ℝ → ℝ) (hq : ∀ x y : ℚ, x < y → 0 < q ((y : ℝ) - x))
    (hbox : ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℚ), x < y → ∀ a₀ c₀ t : ℝ, 1 ≤ t →
      P' {ω | ∃ a c : ℝ, |a - a₀| ≤ ((y : ℝ) - x) * q ((y : ℝ) - x) ∧
        |c - c₀| ≤ ((y : ℝ) - x) * q ((y : ℝ) - x) ∧
        C * t * q ((y : ℝ) - x) < bigger (resid F' G' x y a c ω)}
        ≤ ENNReal.ofReal (Real.exp (-t))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℚ), x < y → ∀ a₀ c₀ t : ℝ, 1 ≤ t →
      P {ω | ∃ a c : ℝ, |a - a₀| ≤ ((y : ℝ) - x) * q ((y : ℝ) - x) ∧
        |c - c₀| ≤ ((y : ℝ) - x) * q ((y : ℝ) - x) ∧
        C * t * q ((y : ℝ) - x) < bigger (resid F G x y a c ω)}
        ≤ ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨C, hC, hb⟩ := hbox
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨C * (1 + Real.log 4), mul_pos hC (by linarith), fun x y hxy a₀ c₀ t ht => ?_⟩
  have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  have hqp := hq x y hxy
  obtain ⟨L, hL⟩ : ∃ L, L = ((y : ℝ) - x) * q ((y : ℝ) - x) := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ mul_pos hl hqp
  obtain ⟨rs, hrs⟩ : ∃ rs : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, rs = fun z =>
      bigger (z.2.1 - (z.1.1 - z.1.2) / ((y : ℝ) - x), z.2.2 - (z.1.2 - z.1.1) / ((y : ℝ) - x)) :=
    ⟨_, rfl⟩
  have hrsc : Continuous rs := by
    rw [hrs]
    unfold bigger
    fun_prop
  have hres : ∀ (a c : ℝ) (ω : Ω),
      bigger (resid F G x y a c ω) = rs ((a, c), (F x y a c ω, G x y a c ω)) := by
    intro a c ω
    rw [hrs]
    rfl
  have hres' : ∀ (a c : ℝ) (ω : Ω'),
      bigger (resid F' G' x y a c ω) = rs ((a, c), (F' x y a c ω, G' x y a c ω)) := by
    intro a c ω
    rw [hrs]
    rfl
  obtain ⟨D, hD⟩ : ∃ D : Set MapData, D = ⋃ p : ℚ × ℚ, {d | |(p.1 : ℝ) - a₀| ≤ 2 * L ∧
      |(p.2 : ℝ) - c₀| ≤ 2 * L ∧
      C * (1 + Real.log 4) * t * q ((y : ℝ) - x) < rs (((p.1 : ℝ), (p.2 : ℝ)), d p)} :=
    ⟨_, rfl⟩
  have hDm : MeasurableSet D := by
    rw [hD]
    refine MeasurableSet.iUnion fun p => ?_
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
    exact measurableSet_lt measurable_const
      (hrsc.measurable.comp (measurable_const.prodMk (measurable_pi_apply p)))
  -- the event of the first family is read on rational inputs
  have h1 : P {ω | ∃ a c : ℝ, |a - a₀| ≤ ((y : ℝ) - x) * q ((y : ℝ) - x) ∧
      |c - c₀| ≤ ((y : ℝ) - x) * q ((y : ℝ) - x) ∧
      C * (1 + Real.log 4) * t * q ((y : ℝ) - x) < bigger (resid F G x y a c ω)}
      ≤ P (dataOf F G x y ⁻¹' D) := by
    refine measure_mono_ae ?_
    filter_upwards [h.fromBelow x y hxy] with ω hω
    rintro ⟨a, c, ha, hc, hlt⟩
    rw [← hL] at ha hc
    rw [hres] at hlt
    have hlim : Tendsto (fun p : ℝ × ℝ => rs (p, (F x y p.1 p.2 ω, G x y p.1 p.2 ω)))
        (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c))
        (𝓝 (rs ((a, c), (F x y a c ω, G x y a c ω)))) :=
      (hrsc.tendsto _).comp
        ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (hω a c))
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhdsWithin_iff.1 (hlim.eventually (eventually_gt_nhds hlt))
    have hm : 0 < min δ L := lt_min hδ hL0
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show a - min δ L < a by linarith)
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show c - min δ L < c by linarith)
    have hmδ := min_le_left δ L
    have hmL := min_le_right δ L
    have hdist : dist (((r : ℝ), (s : ℝ)) : ℝ × ℝ) (a, c) < δ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_ <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith
    have hgt := hball ⟨Metric.mem_ball.2 hdist, ⟨hr2, hs2⟩⟩
    show dataOf F G x y ω ∈ D
    rw [hD]
    refine Set.mem_iUnion.2 ⟨(r, s), ?_, ?_, hgt⟩
    · rw [abs_le] at ha ⊢
      change -(2 * L) ≤ (r : ℝ) - a₀ ∧ (r : ℝ) - a₀ ≤ 2 * L
      constructor <;> linarith [ha.1, ha.2]
    · rw [abs_le] at hc ⊢
      change -(2 * L) ≤ (s : ℝ) - c₀ ∧ (s : ℝ) - c₀ ≤ 2 * L
      constructor <;> linarith [hc.1, hc.2]
  have h2 : P (dataOf F G x y ⁻¹' D) = P' (dataOf F' G' x y ⁻¹' D) := by
    rw [← Measure.map_apply (hX x y hxy) hDm, ← Measure.map_apply (hY x y hxy) hDm,
      hlaw x y hxy]
  -- four boxes of the second family cover it
  have h3 : dataOf F' G' x y ⁻¹' D ⊆ ⋃ b : Bool × Bool, {ω | ∃ a c : ℝ,
      |a - (a₀ + if b.1 then L else -L)| ≤ ((y : ℝ) - x) * q ((y : ℝ) - x) ∧
      |c - (c₀ + if b.2 then L else -L)| ≤ ((y : ℝ) - x) * q ((y : ℝ) - x) ∧
      C * (t + Real.log 4) * q ((y : ℝ) - x) < bigger (resid F' G' x y a c ω)} := by
    intro ω hω
    rw [Set.mem_preimage, hD, Set.mem_iUnion] at hω
    obtain ⟨p, hp1, hp2, hp3⟩ := hω
    obtain ⟨b1, hb1⟩ := UpgradePiece_half hp1
    obtain ⟨b2, hb2⟩ := UpgradePiece_half hp2
    refine Set.mem_iUnion.2 ⟨(b1, b2), (p.1 : ℝ), (p.2 : ℝ), ?_, ?_, ?_⟩
    · rwa [← hL]
    · rwa [← hL]
    · rw [hres']
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hqp.le) hp3
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      nlinarith [mul_le_mul_of_nonneg_left ht h4]
  have ht' : 1 ≤ t + Real.log 4 := by linarith
  refine h1.trans (h2.trans_le ((measure_mono h3).trans ((measure_iUnion_fintype_le _ _).trans ?_)))
  refine (Finset.sum_le_sum fun b _ => hb x y hxy _ _ _ ht').trans (le_of_eq ?_)
  have hexp : Real.exp (-t) = 4 * Real.exp (-(t + Real.log 4)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 4), Real.exp_log (by norm_num)]
    ring
  rw [hexp, ENNReal.ofReal_mul (by norm_num), Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  norm_num

theorem UpgradePiece_holds (𝓜 : Set Model) : UpgradePiece 𝓜 := by
  intro hlim hfam hdata hsame lam ε S hS φ hφ Ω _ P _ F G R h dz _ σ hσ hu hScale
  -- the new scales are only used through their lengths and units
  obtain ⟨T, hT⟩ : ∃ T : Scales, T = newScales lam S fun j => φ (σ j) := ⟨_, rfl⟩
  rw [← hT] at hScale ⊢
  have hg : StrictMono (φ ∘ σ) := hφ.comp hσ
  have hn : ∀ j, T.n j = S.n (φ (σ j)) := fun j => by
    rw [hT]
    rfl
  have hun : ∀ j, T.unit j = S.unit (φ (σ j)) := fun j => by
    rw [hT]
    exact hu j
  have hθT : ∀ j, T.θ j = S.θ (φ (σ j)) := fun j => by
    rw [hT]
    rfl
  have hin : ∀ j, T.inUnit j = S.inUnit (φ (σ j)) := by
    intro j
    rw [Scales.inUnit, Scales.inUnit, hn, hun]
  have hinS := UpgradePiece_inUnit 𝓜 hS
  have hnS : Tendsto (fun k => (S.n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.n_top
  have hext : ∀ {β : Type} (a b : ℕ → β) (j : ℕ),
      Function.extend (φ ∘ σ) a b (φ (σ j)) = a j :=
    fun a b j => hg.injective.extend_apply a b j
  -- a limit family for the new scales, with the same laws
  obtain ⟨ψ, hψ, Ω', mΩ', P', hP', F', G', R', h'⟩ :=
    hlim lam (9 / 20) (11 / 20) 1 (qOf dz) T hScale
  have hlaw : ∀ x y : ℚ, x < y → P.map (dataOf F G x y) = P'.map (dataOf F' G' x y) :=
    hsame lam 1 1 Real.sqrt (qOf dz) S T φ ψ (σ ∘ ψ) (hσ.comp hψ) (fun j => hn (ψ j))
      (fun j => hun (ψ j)) Ω P F G R h Ω' P' F' G' R' h'
  have hm := hfam Ω P F G R _ _ _ _ _ h
  have hm' := hfam Ω' P' F' G' R' _ _ _ _ _ h'
  have htr : ∀ (x y : ℚ), x < y → ∀ (a c : ℝ) (H : ℝ × ℝ → ℝ≥0∞), Measurable H →
      ∫⁻ ω, H (F x y a c ω, G x y a c ω) ∂P = ∫⁻ ω, H (F' x y a c ω, G' x y a c ω) ∂P' := by
    intro x y hxy a c H hH
    obtain ⟨hv, e1⟩ := UpgradePiece_val hdata hm hxy a c
    obtain ⟨hv', e2⟩ := UpgradePiece_val hdata hm' hxy a c
    rw [← lintegral_map' hH.aemeasurable hv, ← lintegral_map' hH.aemeasurable hv', e1, e2,
      hlaw x y hxy]
  have hH : ∀ (M l r a c : ℝ), Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (M * bigger (p.1 - (a - c) / l, p.2 - (c - a) / l) / r)) := by
    intro M l r a c
    unfold bigger
    fun_prop
  refine
    { measF := h.measF
      measG := h.measG
      anyPhase := ?_
      inputCont := ?_
      endSite := ?_
      normConv := ?_
      shift := h.shift
      indep := h.indep
      inputShift := h.inputShift
      moment := ?_
      allMoments := ?_
      boxTail := ?_
      usc := h.usc
      fromBelow := h.fromBelow
      opposite := h.opposite
      smallRise := h.smallRise
      contAt := h.contAt
      lineLeft := h.lineLeft
      lineRight := h.lineRight
      measR := h.measR
      cut := h.cut
      cutConv := ?_
      discRise := ?_
      lengthOne := h.lengthOne
      random := h.random }
  · intro θ k e f
    refine ((h.anyPhase (Function.extend (φ ∘ σ) θ 0) k e f).comp hσ.tendsto_atTop).congr
      fun j => ?_
    simp only [Function.comp_apply, hext, id,
      UpgradePiece_disc lam _ (hn j) (hun j)]
  · intro x y hxy α γ a c ha hc θ ε' hε
    have key : ∀ (α : ℝ) (a : ℕ → ℤ), Tendsto (fun j => (a j : ℝ)
        / T.inUnit (id j)) atTop (𝓝 α) →
        Tendsto (fun k => ((Function.extend (φ ∘ σ) a (fun k => ⌊S.inUnit k * α⌋) k : ℤ) : ℝ)
          / S.inUnit k) atTop (𝓝 α) := by
      intro α a ha
      refine UpgradePiece_glue hg a _ (fun (z : ℤ) k => (z : ℝ) / S.inUnit k) ?_
        (Scale_floor _ hinS α)
      refine ha.congr fun j => ?_
      show _ = (a j : ℝ) / S.inUnit (φ (σ j))
      rw [id, hin]
    refine ((h.inputCont x y hxy α γ _ _ (key α a ha) (key γ c hc)
      (Function.extend (φ ∘ σ) θ 0) ε' hε).comp hσ.tendsto_atTop).congr fun j => ?_
    simp only [Function.comp_apply, hext, id, hin,
      UpgradePiece_discAt lam _ (hn j) (hun j)]
  · intro u m l hl hml α γ θ ε' hε d hd
    have hm2 : Tendsto (fun k => ((Function.extend (φ ∘ σ) m (fun k => ⌊l * (S.n k : ℝ)⌋₊) k
        : ℕ) : ℝ) / S.n k) atTop (𝓝 l) := by
      refine UpgradePiece_glue hg m _ (fun (z : ℕ) k => (z : ℝ) / S.n k) ?_
        ((tendsto_nat_floor_mul_div_atTop hl.le).comp hnS)
      refine hml.congr fun j => ?_
      show _ = (m j : ℝ) / S.n (φ (σ j))
      rw [hn]
    refine ((h.endSite (Function.extend (φ ∘ σ) u 0) _ l hl hm2 α γ
      (Function.extend (φ ∘ σ) θ 0) ε' hε d hd).comp hσ.tendsto_atTop).congr fun j => ?_
    simp only [Function.comp_apply, hext, id, hin, hun]
  · intro l hl m hml
    have hm2 : Tendsto (fun k => ((Function.extend (φ ∘ σ) m
        (fun k => ⌊(l : ℝ) * (S.n k : ℝ)⌋₊) k : ℕ) : ℝ) / S.n k) atTop (𝓝 (l : ℝ)) := by
      refine UpgradePiece_glue hg m _ (fun (z : ℕ) k => (z : ℝ) / S.n k) ?_
        ((tendsto_nat_floor_mul_div_atTop (by exact_mod_cast hl.le)).comp hnS)
      refine hml.congr fun j => ?_
      show _ = (m j : ℝ) / S.n (φ (σ j))
      rw [hn]
    refine ((h.normConv l hl _ hm2).comp hσ.tendsto_atTop).congr fun j => ?_
    simp only [Function.comp_apply, hext, id, hun]
  · intro x y hxy a c
    have := (htr x y hxy a c _ (hH 1 ((y : ℝ) - x) (qOf dz ((y : ℝ) - x)) a c))
    simp only [one_mul] at this
    exact this.trans_le (h'.moment x y hxy a c)
  · intro M
    obtain ⟨C, hC⟩ := h'.allMoments M
    refine ⟨C, fun x y hxy a c => ?_⟩
    exact (htr x y hxy a c _ (hH M ((y : ℝ) - x) (qOf dz ((y : ℝ) - x)) a c)).trans_le
      (hC x y hxy a c)
  · exact UpgradePiece_box hm (fun x y hxy => (hdata Ω P F G hm x y hxy).1)
      (fun x y hxy => (hdata Ω' P' F' G' hm' x y hxy).1) hlaw (qOf dz)
      (fun x y hxy => (Scale_scales 𝓜 hScale id strictMono_id x y hxy).2.2.2.2.1) h'.boxTail
  · intro k k' e g f
    refine ((h.cutConv k k' e g f).comp hσ.tendsto_atTop).congr fun j => ?_
    simp only [Function.comp_apply, id, hθT,
      UpgradePiece_disc lam _ (hn j) (hun j), UpgradePiece_discCut lam _ (hn j) (hun j)]
  · intro x y hxy θ M ε' hε
    obtain ⟨δ, hδ, hev⟩ := h.discRise x y hxy (Function.extend (φ ∘ σ) θ 0) M ε' hε
    refine ⟨δ, hδ, (hσ.tendsto_atTop.eventually hev).mono fun j hj => ?_⟩
    simpa only [hext, id, hin, UpgradePiece_discAt lam _ (hn j) (hun j)] using hj

end ArwHyper.Lengths
