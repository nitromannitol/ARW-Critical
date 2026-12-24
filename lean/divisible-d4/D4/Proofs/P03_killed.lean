-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
P03: the density of Brownian motion with drift killed at a barrier (eq:killed,
l.386-395).  Route of the text: reflection of the path after it hits the barrier
(strong Markov property), then the drift tilt.
-/
import D4.Pieces.Scales
import LatticeProb.Prob.BrownianPathLaws.BrownianStrongMarkov

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap BoundedContinuousFunction

namespace D4

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Countably many times up to `u` which are dense in `[0, u]`. -/
private lemma P03_killed_times (u : ℝ≥0) :
    ∃ Q : Set ℝ≥0, Q.Countable ∧ Q ⊆ Set.Iic u ∧ Set.Iic u ⊆ closure Q := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  refine ⟨D ∩ Set.Iio u ∪ {u}, (hDc.mono Set.inter_subset_left).union (Set.countable_singleton u),
    Set.union_subset (Set.inter_subset_right.trans Set.Iio_subset_Iic_self) (by simp), ?_⟩
  intro s hs
  rcases lt_or_eq_of_le (show s ≤ u from hs) with h | h
  · have h1 : s ∈ closure (Set.Iio u ∩ D) := hDd.open_subset_closure_inter isOpen_Iio h
    rw [Set.inter_comm] at h1
    exact closure_mono Set.subset_union_left h1
  · exact subset_closure (Or.inr h)

/-- A continuous path is `≤ b` up to time `u` once it is at the times of `Q`. -/
private lemma P03_killed_le_times {u : ℝ≥0} {Q : Set ℝ≥0} (hQ : Q ⊆ Set.Iic u)
    (hQd : Set.Iic u ⊆ closure Q) {f : ℝ≥0 → ℝ} (hf : Continuous f) (b : ℝ) :
    (∀ q ∈ Q, f q ≤ b) ↔ ∀ s ≤ u, f s ≤ b := by
  constructor
  · intro h s hs
    have hcl : IsClosed {r | f r ≤ b} := isClosed_le hf continuous_const
    exact closure_minimal (show Q ⊆ {r | f r ≤ b} from h) hcl (hQd hs)
  · intro h q hq
    exact h q (hQ hq)

omit [MeasurableSpace Ω] in
/-- The event that a continuous path reaches `b` by time `u` is measurable for every
σ-algebra which sees the path up to time `u`. -/
private lemma P03_killed_measurable_hit {C : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous fun t => C t ω)
    (b : ℝ) (u : ℝ≥0) {m : MeasurableSpace Ω} (hm : ∀ s ≤ u, Measurable[m] (C s)) :
    MeasurableSet[m] {ω | ∃ s ≤ u, b ≤ C s ω} := by
  obtain ⟨Q, hQc, hQ, hQd⟩ := P03_killed_times u
  have heq : {ω | ∃ s ≤ u, b ≤ C s ω}
      = ⋂ n : ℕ, ⋃ q ∈ Q, {ω | b - 1 / ((n : ℝ) + 1) < C q ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, hs, hbs⟩ n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      have hopen : IsOpen {r | b - 1 / ((n : ℝ) + 1) < C r ω} :=
        isOpen_lt continuous_const (hc ω)
      have hmem : s ∈ {r | b - 1 / ((n : ℝ) + 1) < C r ω} := by
        show b - 1 / ((n : ℝ) + 1) < C s ω
        linarith
      obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 (hQd hs) _ hopen hmem
      exact ⟨q, hq2, hq1⟩
    · intro h
      have hne : (Set.Iic u).Nonempty := ⟨u, le_refl u⟩
      have hcpt : IsCompact (Set.Iic u) := by
        rw [← Set.Icc_bot]
        exact isCompact_Icc
      obtain ⟨s, hs, hmax⟩ := hcpt.exists_isMaxOn hne (hc ω).continuousOn
      refine ⟨s, hs, ?_⟩
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      obtain ⟨q, hq, hbq⟩ := h n
      have h2 : C q ω ≤ C s ω := isMaxOn_iff.1 hmax q (hQ hq)
      linarith
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.biUnion hQc fun q hq => ?_
  exact measurableSet_lt measurable_const (hm q (hQ hq))

/-- A version of `B` with measurable values and all paths continuous. -/
private lemma P03_killed_version {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∃ C : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (C t)) ∧ (∀ ω, Continuous fun t => C t ω) ∧
      (∀ ω, C 0 ω = 0) ∧ ∀ᵐ ω ∂P, ∀ t, B t ω = C t ω := by
  have hX : ∀ t, AEMeasurable (B t) P := hB.toIsPreBrownianReal.aemeasurable
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hgood : ∀ᵐ ω ∂P, Continuous (fun t => B t ω) ∧ B 0 ω = 0 ∧
      ∀ q ∈ D, B q ω = (hX q).mk (B q) ω := by
    refine hB.cont.and (hB.toIsPreBrownianReal.eval_zero_ae_eq_zero.and ?_)
    rw [ae_ball_iff hDc]
    exact fun q _ => (hX q).ae_eq_mk
  set N : Set Ω := {ω | ¬ (Continuous (fun t => B t ω) ∧ B 0 ω = 0 ∧
      ∀ q ∈ D, B q ω = (hX q).mk (B q) ω)} with hN
  have hN0 : P N = 0 := ae_iff.1 hgood
  set G : Set Ω := (toMeasurable P N)ᶜ with hG
  have hGm : MeasurableSet G := (measurableSet_toMeasurable P N).compl
  have hGgood : ∀ ω ∈ G, Continuous (fun t => B t ω) ∧ B 0 ω = 0 ∧
      ∀ q ∈ D, B q ω = (hX q).mk (B q) ω := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable P N h)
  refine ⟨fun t => G.indicator (B t), fun t => ?_, fun ω => ?_, fun ω => ?_, ?_⟩
  · obtain ⟨q, hqD, hqt⟩ := mem_closure_iff_seq_limit.1 (hDd t)
    refine measurable_of_tendsto_metrizable
      (fun n => (hX (q n)).measurable_mk.indicator hGm) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ G
    · obtain ⟨hcont, -, hq⟩ := hGgood ω hω
      simp only [Set.indicator_of_mem hω]
      have h1 : Tendsto (fun n => B (q n) ω) atTop (𝓝 (B t ω)) := (hcont.tendsto t).comp hqt
      exact h1.congr fun n => hq (q n) (hqD n)
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds
  · by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      exact (hGgood ω hω).1
    · simp only [Set.indicator_of_notMem hω]
      exact continuous_const
  · by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      exact (hGgood ω hω).2.1
    · simp only [Set.indicator_of_notMem hω]
  · have h1 : ∀ᵐ ω ∂P, ω ∈ G := by
      rw [ae_iff]
      have : {ω | ω ∉ G} = toMeasurable P N := by
        ext ω
        simp [hG]
      rw [this, measure_toMeasurable, hN0]
    filter_upwards [h1] with ω hω t
    rw [Set.indicator_of_mem hω]

/-- **Reflection at the barrier.**  On the event that the path reaches `b` by time `t`,
the law of the position at time `t` is symmetric about `b`. -/
private lemma P03_killed_reflect [IsProbabilityMeasure P] {C : ℝ≥0 → Ω → ℝ}
    (hC : IsBrownianReal C P) (hm : ∀ t, Measurable (C t))
    (hc : ∀ ω, Continuous fun t => C t ω) (h0 : ∀ ω, C 0 ω = 0)
    (b : ℝ) (hb : 0 < b) (t : ℝ≥0) (h : ℝ →ᵇ ℝ≥0) :
    ∫⁻ ω in {ω | ∃ s ≤ t, b ≤ C s ω}, (h (C t ω) : ℝ≥0∞) ∂P
      = ∫⁻ ω in {ω | ∃ s ≤ t, b ≤ C s ω}, (h (2 * b - C t ω) : ℝ≥0∞) ∂P := by
  set W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun s ω => WithLp.toLp 2 (fun _ : Fin 1 => C s ω) with hW
  have hWC : ∀ s ω, W s ω 0 = C s ω := fun s ω => rfl
  have hWm : ∀ s, StronglyMeasurable (W s) := fun s =>
    ((PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).measurable.comp
      (Measurable.of_eval fun _ => hm s)).stronglyMeasurable
  have hWc : ∀ ω, Continuous fun s => W s ω := fun ω =>
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => hc ω)
  have hWB : LatticeProb.IsBrownianSpace 1 0 W P := by
    refine ⟨ae_of_all _ fun ω => ?_, fun i => ?_, iIndepFun.of_subsingleton⟩
    · ext i
      simp [hW, h0]
    · have : (fun s ω => Real.sqrt (1 : ℕ) * (W s ω i - (0 : EuclideanSpace ℝ (Fin 1)) i))
          = C := by
        funext s ω
        simp [hW]
      rw [this]
      exact hC
  set τ : Ω → ℝ≥0 := fun ω => sInf ({s | b ≤ C s ω} ∪ {t}) with hτdef
  have hτmem : ∀ ω, τ ω ∈ {s | b ≤ C s ω} ∪ {t} := fun ω =>
    ((isClosed_le continuous_const (hc ω)).union isClosed_singleton).csInf_mem
      ⟨t, Or.inr rfl⟩ (OrderBot.bddBelow _)
  have hτle : ∀ ω s, b ≤ C s ω → τ ω ≤ s := fun ω s hs =>
    csInf_le (OrderBot.bddBelow _) (Or.inl hs)
  have hτt : ∀ ω, τ ω ≤ t := fun ω => csInf_le (OrderBot.bddBelow _) (Or.inr rfl)
  have hhit : ∀ u : ℝ≥0, MeasurableSet[LatticeProb.natFiltration W hWm u]
      {ω | ∃ s ≤ u, b ≤ C s ω} := by
    intro u
    refine P03_killed_measurable_hit hc b u fun s hs => ?_
    have h1 : Measurable[LatticeProb.natFiltration W hWm u] (W s) :=
      ((LatticeProb.stronglyAdapted_natFiltration W hWm s).mono
        ((LatticeProb.natFiltration W hWm).mono hs)).measurable
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable.comp h1
  have hτst : IsStoppingTime (LatticeProb.natFiltration W hWm) fun ω => (τ ω : ℝ≥0∞) := by
    intro u
    show MeasurableSet[LatticeProb.natFiltration W hWm u] {ω | (τ ω : ℝ≥0∞) ≤ (u : ℝ≥0∞)}
    have : {ω | (τ ω : ℝ≥0∞) ≤ (u : ℝ≥0∞)} = {_ω : Ω | t ≤ u} ∪ {ω | ∃ s ≤ u, b ≤ C s ω} := by
      ext ω
      simp only [ENNReal.coe_le_coe, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro hu
        rcases hτmem ω with h1 | h1
        · exact Or.inr ⟨τ ω, hu, h1⟩
        · exact Or.inl (le_of_eq_of_le (Set.mem_singleton_iff.1 h1).symm hu)
      · rintro (h1 | ⟨s, hs, hbs⟩)
        · exact (hτt ω).trans h1
        · exact (hτle ω s hbs).trans hs
    rw [this]
    exact (MeasurableSet.const _).union (hhit u)
  set E : Set Ω := {ω | ∃ s ≤ t, b ≤ C s ω} with hE
  have hEm : MeasurableSet E := P03_killed_measurable_hit hc b t fun s _ => hm s
  have hEτ : MeasurableSet[hτst.measurableSpace] E := by
    refine ⟨le_iSup (fun u => LatticeProb.natFiltration W hWm u) t _ (hhit t), fun u => ?_⟩
    have : E ∩ {ω | (τ ω : ℝ≥0∞) ≤ (u : ℝ≥0∞)} = {ω | ∃ s ≤ min u t, b ≤ C s ω} := by
      ext ω
      simp only [hE, ENNReal.coe_le_coe, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨s, hs, hbs⟩, hu⟩
        refine ⟨τ ω, le_min hu (hτt ω), ?_⟩
        rcases hτmem ω with h1 | h1
        · exact h1
        · have h2 : s = τ ω :=
            le_antisymm (le_of_le_of_eq hs (Set.mem_singleton_iff.1 h1).symm) (hτle ω s hbs)
          rwa [← h2]
      · rintro ⟨s, hs, hbs⟩
        exact ⟨⟨s, hs.trans (min_le_right _ _), hbs⟩,
          (hτle ω s hbs).trans (hs.trans (min_le_left _ _))⟩
    show MeasurableSet[LatticeProb.natFiltration W hWm u]
      (E ∩ {ω | (τ ω : ℝ≥0∞) ≤ (u : ℝ≥0∞)})
    rw [this]
    exact (LatticeProb.natFiltration W hWm).mono (min_le_left u t) _ (hhit (min u t))
  have hτmτ : Measurable[hτst.measurableSpace] τ := by
    have h1 := ENNReal.measurable_toNNReal.comp hτst.measurable
    exact h1
  have hτm : Measurable τ := hτmτ.mono hτst.measurableSpace_le le_rfl
  have hCτ : ∀ ω ∈ E, C (τ ω) ω = b := by
    rintro ω ⟨s0, hs0, hbs0⟩
    have h1 : b ≤ C (τ ω) ω := by
      rcases hτmem ω with h1 | h1
      · exact h1
      · have h2 : s0 = τ ω :=
          le_antisymm (le_of_le_of_eq hs0 (Set.mem_singleton_iff.1 h1).symm) (hτle ω s0 hbs0)
        rwa [← h2]
    have h3 : b ∈ Set.Icc (C 0 ω) (C (τ ω) ω) := ⟨by rw [h0]; exact hb.le, h1⟩
    obtain ⟨r, hr, hrb⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ τ ω)
      (hc ω).continuousOn h3
    have h4 : r = τ ω := le_antisymm hr.2 (hτle ω r (le_of_eq hrb.symm))
    rw [← h4]
    exact hrb
  -- joint measurability
  have hCunc : Measurable (Function.uncurry C) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hc
      fun s => (hm s).stronglyMeasurable).measurable
  have hCat : ∀ f : Ω → ℝ≥0, Measurable f → Measurable fun ω => C (f ω) ω := fun f hf =>
    hCunc.comp (hf.prodMk measurable_id)
  -- the increment after `τ` over a fixed time, on a part of `E` seen at time `τ`
  have key : ∀ (q : ℝ≥0) (F : Set Ω), MeasurableSet[hτst.measurableSpace] F →
      ∫⁻ ω in F, (h (b + (C (τ ω + q) ω - C (τ ω) ω)) : ℝ≥0∞) ∂P
        = ∫⁻ ω in F, (h (b - (C (τ ω + q) ω - C (τ ω) ω)) : ℝ≥0∞) ∂P := by
    intro q F hF
    set Δ : Ω → ℝ := fun ω => C (τ ω + q) ω - C (τ ω) ω with hΔ
    have hΔm : Measurable Δ := (hCat _ (hτm.add_const q)).sub (hCat _ hτm)
    have hlaw : (P.restrict F).map Δ = P F • P.map (C q) := by
      ext A hA
      have hΓ : MeasurableSet {p : ℝ≥0 → EuclideanSpace ℝ (Fin 1) | p q 0 ∈ A} :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable.comp
          (measurable_pi_apply q)) hA
      have hr := hWB.restart hWm hWc τ hτst F hF _ hΓ
      have e1 : {ω | (fun s => W (τ ω + s) ω - W (τ ω) ω) ∈
          {p : ℝ≥0 → EuclideanSpace ℝ (Fin 1) | p q 0 ∈ A}} = Δ ⁻¹' A := rfl
      have e2 : {ω | (fun s => W s ω - W 0 ω) ∈
          {p : ℝ≥0 → EuclideanSpace ℝ (Fin 1) | p q 0 ∈ A}} = C q ⁻¹' A := by
        ext ω
        show C q ω - C 0 ω ∈ A ↔ C q ω ∈ A
        rw [h0, sub_zero]
      rw [e1, e2] at hr
      rw [Measure.map_apply hΔm hA, Measure.restrict_apply (hΔm hA), Set.inter_comm, hr,
        Measure.smul_apply, Measure.map_apply (hm q) hA, smul_eq_mul]
    have hγ : P.map (C q) = gaussianReal 0 q := (hC.toIsPreBrownianReal.hasLaw_eval q).map_eq
    have hsym : (gaussianReal 0 q).map (fun x => -x) = gaussianReal 0 q := by
      rw [gaussianReal_map_neg, neg_zero]
    have hf1 : Measurable fun x : ℝ => (h (b + x) : ℝ≥0∞) :=
      (h.continuous.comp (continuous_const.add continuous_id)).measurable.coe_nnreal_ennreal
    have hf2 : Measurable fun x : ℝ => (h (b - x) : ℝ≥0∞) :=
      (h.continuous.comp (continuous_const.sub continuous_id)).measurable.coe_nnreal_ennreal
    have h1 : ∫⁻ x, (h (b + x) : ℝ≥0∞) ∂(gaussianReal 0 q)
        = ∫⁻ x, (h (b - x) : ℝ≥0∞) ∂(gaussianReal 0 q) := by
      conv_lhs => rw [← hsym]
      rw [lintegral_map hf1 measurable_neg]
      simp only [← sub_eq_add_neg]
    calc ∫⁻ ω in F, (h (b + Δ ω) : ℝ≥0∞) ∂P
        = ∫⁻ x, (h (b + x) : ℝ≥0∞) ∂((P.restrict F).map Δ) := (lintegral_map hf1 hΔm).symm
      _ = ∫⁻ x, (h (b - x) : ℝ≥0∞) ∂((P.restrict F).map Δ) := by
          rw [hlaw, hγ, lintegral_smul_measure, lintegral_smul_measure, h1]
      _ = ∫⁻ ω in F, (h (b - Δ ω) : ℝ≥0∞) ∂P := lintegral_map hf2 hΔm
  -- the remaining time, rounded up to a dyadic
  have hstep : ∀ n : ℕ,
      ∫⁻ ω in E, (h (b + (C (τ ω + LatticeProb.dyUp n (t - τ ω)) ω - C (τ ω) ω)) : ℝ≥0∞) ∂P
        = ∫⁻ ω in E,
            (h (b - (C (τ ω + LatticeProb.dyUp n (t - τ ω)) ω - C (τ ω) ω)) : ℝ≥0∞) ∂P := by
    intro n
    set N : Ω → ℕ := fun ω => ⌈(2 ^ n : ℝ≥0) * (t - τ ω)⌉₊ with hN
    have hNτ : Measurable[hτst.measurableSpace] N :=
      Nat.measurable_ceil.comp ((measurable_const.sub hτmτ).const_mul _)
    have hNm : Measurable N := hNτ.mono hτst.measurableSpace_le le_rfl
    have hsplit : E = ⋃ k : ℕ, E ∩ N ⁻¹' {k} := by
      rw [← Set.inter_iUnion, ← Set.preimage_iUnion, Set.iUnion_of_singleton, Set.preimage_univ,
        Set.inter_univ]
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => E ∩ N ⁻¹' {k}) := by
      intro i j hij
      refine Set.disjoint_left.2 fun ω hi hj => hij ?_
      exact (Set.mem_singleton_iff.1 hi.2).symm.trans (Set.mem_singleton_iff.1 hj.2)
    have hmeas : ∀ k : ℕ, MeasurableSet (E ∩ N ⁻¹' {k}) := fun k =>
      hEm.inter (hNm (measurableSet_singleton k))
    rw [hsplit, lintegral_iUnion hmeas hdisj, lintegral_iUnion hmeas hdisj]
    refine tsum_congr fun k => ?_
    have hF : MeasurableSet[hτst.measurableSpace] (E ∩ N ⁻¹' {k}) :=
      MeasurableSet.inter hEτ (hNτ (measurableSet_singleton k))
    have hdy : ∀ ω ∈ E ∩ N ⁻¹' {k},
        LatticeProb.dyUp n (t - τ ω) = (k : ℝ≥0) / 2 ^ n := by
      intro ω hω
      have h1 : N ω = k := Set.mem_singleton_iff.1 hω.2
      rw [← h1]
      rfl
    have hk := key ((k : ℝ≥0) / 2 ^ n) _ hF
    refine Eq.trans (setLIntegral_congr_fun (hmeas k) fun ω hω => ?_)
      (hk.trans (setLIntegral_congr_fun (hmeas k) fun ω hω => ?_))
    · simp only [hdy ω hω]
    · simp only [hdy ω hω]
  -- the limit
  have hlim : ∀ ω, Tendsto (fun n => C (τ ω + LatticeProb.dyUp n (t - τ ω)) ω) atTop
      (𝓝 (C t ω)) := by
    intro ω
    have h1 : Tendsto (fun n => τ ω + LatticeProb.dyUp n (t - τ ω)) atTop (𝓝 t) := by
      have := (LatticeProb.tendsto_dyUp (t - τ ω)).const_add (τ ω)
      rwa [add_tsub_cancel_of_le (hτt ω)] at this
    exact ((hc ω).tendsto t).comp h1
  have hdym : ∀ n : ℕ, Measurable fun ω => τ ω + LatticeProb.dyUp n (t - τ ω) := by
    intro n
    have h1 : Measurable fun ω => ((⌈(2 ^ n : ℝ≥0) * (t - τ ω)⌉₊ : ℕ) : ℝ≥0) :=
      (measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0))).comp
        (Nat.measurable_ceil.comp ((measurable_const.sub hτm).const_mul _))
    exact hτm.add (h1.div_const _)
  have hconv : ∀ g : ℝ → ℝ, Continuous g →
      Tendsto (fun n => ∫⁻ ω in E,
          (h (g (C (τ ω + LatticeProb.dyUp n (t - τ ω)) ω - C (τ ω) ω)) : ℝ≥0∞) ∂P) atTop
        (𝓝 (∫⁻ ω in E, (h (g (C t ω - b)) : ℝ≥0∞) ∂P)) := by
    intro g hg
    have hhg : Continuous fun x => h (g x) := h.continuous.comp hg
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist 0 h : ℝ≥0∞))
      (fun n => (hhg.measurable.comp
        ((hCat _ (hdym n)).sub (hCat _ hτm))).coe_nnreal_ennreal)
      (fun n => ae_of_all _ fun ω =>
        ENNReal.coe_le_coe.2 (BoundedContinuousFunction.apply_le_nndist_zero h _)) ?_ ?_
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    · filter_upwards [ae_restrict_mem hEm] with ω hω
      rw [ENNReal.tendsto_coe, ← hCτ ω hω]
      exact (hhg.tendsto _).comp ((hlim ω).sub_const _)
  have hL := hconv (fun x => b + x) (continuous_const.add continuous_id)
  have hR := hconv (fun x => b - x) (continuous_const.sub continuous_id)
  have h1 := tendsto_nhds_unique hL (hR.congr fun n => (hstep n).symm)
  have e1 : ∀ x : ℝ, b + (x - b) = x := fun x => by ring
  have e2 : ∀ x : ℝ, b - (x - b) = 2 * b - x := fun x => by ring
  simpa only [e1, e2] using h1

/-- The law of the position at time `t` on the event that the path stays strictly
below `b`. -/
private lemma P03_killed_strict [IsProbabilityMeasure P] {C : ℝ≥0 → Ω → ℝ}
    (hC : IsBrownianReal C P) (hm : ∀ t, Measurable (C t))
    (hc : ∀ ω, Continuous fun t => C t ω) (h0 : ∀ ω, C 0 ω = 0)
    (b : ℝ) (hb : 0 < b) (t : ℝ≥0) (ht : 0 < t) (A : Set ℝ) (hA : MeasurableSet A) :
    P (C t ⁻¹' A ∩ {ω | ∃ s ≤ t, b ≤ C s ω}ᶜ)
      = ∫⁻ x in A ∩ Set.Iio b, ENNReal.ofReal (killedDensity t b (b - x)) := by
  set E : Set Ω := {ω | ∃ s ≤ t, b ≤ C s ω} with hE
  have hEm : MeasurableSet E := P03_killed_measurable_hit hc b t fun s _ => hm s
  have h2m : Measurable fun ω => 2 * b - C t ω := measurable_const.sub (hm t)
  have hμ : (P.restrict E).map (C t) = (P.restrict E).map (fun ω => 2 * b - C t ω) := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
    have hf : Measurable fun x : ℝ => (f x : ℝ≥0∞) :=
      f.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_map hf (hm t), lintegral_map hf h2m]
    exact P03_killed_reflect hC hm hc h0 b hb t f
  set A' : Set ℝ := A ∩ Set.Iio b with hA'
  have hA'm : MeasurableSet A' := hA.inter measurableSet_Iio
  have h1 : C t ⁻¹' A ∩ Eᶜ = C t ⁻¹' A' \ E := by
    ext ω
    constructor
    · rintro ⟨hω, hn⟩
      refine ⟨⟨hω, ?_⟩, hn⟩
      by_contra hlt
      exact hn ⟨t, le_rfl, not_lt.1 hlt⟩
    · rintro ⟨⟨hω, -⟩, hn⟩
      exact ⟨hω, hn⟩
  have h2 : (fun ω => 2 * b - C t ω) ⁻¹' A' ∩ E = (fun ω => 2 * b - C t ω) ⁻¹' A' := by
    refine Set.inter_eq_left.2 fun ω hω => ⟨t, le_rfl, ?_⟩
    have : 2 * b - C t ω < b := hω.2
    linarith
  have h3 : P (C t ⁻¹' A' ∩ E) = P ((fun ω => 2 * b - C t ω) ⁻¹' A') := by
    have := congrArg (fun μ : Measure ℝ => μ A') hμ
    simp only [Measure.map_apply (hm t) hA'm, Measure.map_apply h2m hA'm,
      Measure.restrict_apply (hm t hA'm), Measure.restrict_apply (h2m hA'm)] at this
    rw [this, h2]
  have hlaw : P.map (C t) = gaussianReal 0 t := (hC.toIsPreBrownianReal.hasLaw_eval t).map_eq
  have ht0 : t ≠ 0 := ht.ne'
  have h4 : P (C t ⁻¹' A') = ∫⁻ x in A', gaussianPDF 0 t x := by
    rw [← Measure.map_apply (hm t) hA'm, hlaw, gaussianReal_of_var_ne_zero 0 ht0,
      withDensity_apply _ hA'm]
  have h5 : P ((fun ω => 2 * b - C t ω) ⁻¹' A') = ∫⁻ x in A', gaussianPDF (2 * b) t x := by
    have e : P ((fun ω => 2 * b - C t ω) ⁻¹' A')
        = ((P.map (C t)).map (fun x => 2 * b - x)) A' := by
      have hrm : Measurable fun x : ℝ => 2 * b - x := measurable_const.sub measurable_id
      rw [Measure.map_map hrm (hm t), Measure.map_apply (hrm.comp (hm t)) hA'm]
      rfl
    rw [e, hlaw, gaussianReal_map_const_sub, sub_zero, gaussianReal_of_var_ne_zero _ ht0,
      withDensity_apply _ hA'm]
  have hpt : ∀ x ∈ A', ENNReal.ofReal (killedDensity t b (b - x))
        = gaussianPDF 0 t x - gaussianPDF (2 * b) t x ∧
      gaussianPDF (2 * b) t x ≤ gaussianPDF 0 t x := by
    intro x hx
    have hxb : x < b := hx.2
    have htR : (0 : ℝ) < t := by exact_mod_cast ht
    have hle : gaussianPDFReal (2 * b) t x ≤ gaussianPDFReal 0 t x := by
      unfold gaussianPDFReal
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity)
      nlinarith [mul_nonneg hb.le (sub_nonneg.2 hxb.le)]
    refine ⟨?_, ENNReal.ofReal_le_ofReal hle⟩
    unfold gaussianPDF
    rw [← ENNReal.ofReal_sub _ (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    unfold killedDensity gaussianPDFReal
    have e1 : b - (b - x) = x - 0 := by ring
    have e2 : (b + (b - x)) ^ 2 = (x - 2 * b) ^ 2 := by ring
    rw [e1, e2, mul_sub]
  have hfin : ∫⁻ x in A', gaussianPDF (2 * b) t x ≠ ∞ := by
    rw [← h5]
    exact measure_ne_top _ _
  have h6 : ∫⁻ x in A', ENNReal.ofReal (killedDensity t b (b - x))
      = (∫⁻ x in A', gaussianPDF 0 t x) - ∫⁻ x in A', gaussianPDF (2 * b) t x := by
    rw [← lintegral_sub (measurable_gaussianPDF _ _) hfin
      ((ae_restrict_mem hA'm).mono fun x hx => (hpt x hx).2)]
    exact setLIntegral_congr_fun hA'm fun x hx => (hpt x hx).1
  rw [h1, h6, ← h4, ← h5, ← h3]
  refine ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) ?_
  rw [add_comm]
  exact measure_inter_add_sdiff _ hEm

/-- The law of the position at time `t` on the event that the path stays `≤ b`. -/
private lemma P03_killed_law [IsProbabilityMeasure P] {C : ℝ≥0 → Ω → ℝ}
    (hC : IsBrownianReal C P) (hm : ∀ t, Measurable (C t))
    (hc : ∀ ω, Continuous fun t => C t ω) (h0 : ∀ ω, C 0 ω = 0)
    (b : ℝ) (hb : 0 < b) (t : ℝ≥0) (ht : 0 < t) :
    (P.restrict {ω | ∀ s ≤ t, C s ω ≤ b}).map (C t)
      = volume.withDensity
          ((Set.Iio b).indicator fun x => ENNReal.ofReal (killedDensity t b (b - x))) := by
  ext A hA
  set bn : ℕ → ℝ := fun n => b + 1 / ((n : ℝ) + 1) with hbn
  have hbpos : ∀ n, 0 < bn n := fun n => add_pos hb Nat.one_div_pos_of_nat
  have hbgt : ∀ n, b < bn n := fun n => lt_add_of_pos_right b Nat.one_div_pos_of_nat
  have hbt : Tendsto bn atTop (𝓝 b) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add b
    rwa [add_zero] at this
  set F : ℕ → Set Ω := fun n => {ω | ∃ s ≤ t, bn n ≤ C s ω}ᶜ with hF
  have hFm : ∀ n, MeasurableSet (F n) := fun n =>
    (P03_killed_measurable_hit hc (bn n) t fun s _ => hm s).compl
  have hFanti : Antitone F := by
    intro i j hij ω hω ⟨s, hs, h⟩
    refine hω ⟨s, hs, le_trans ?_ h⟩
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := Nat.one_div_le_one_div hij
    simp only [hbn]
    linarith
  have hInter : {ω | ∀ s ≤ t, C s ω ≤ b} = ⋂ n, F n := by
    ext ω
    simp only [hF, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, not_exists, not_and,
      not_le]
    constructor
    · intro h n s hs
      exact (h s hs).trans_lt (hbgt n)
    · intro h s hs
      exact ge_of_tendsto' hbt fun n => (h n s hs).le
  have hSm : MeasurableSet {ω | ∀ s ≤ t, C s ω ≤ b} := by
    rw [hInter]
    exact MeasurableSet.iInter hFm
  have hlim1 : Tendsto (fun n => P (C t ⁻¹' A ∩ F n)) atTop
      (𝓝 (P (C t ⁻¹' A ∩ {ω | ∀ s ≤ t, C s ω ≤ b}))) := by
    rw [hInter, Set.inter_iInter]
    exact tendsto_measure_iInter_atTop
      (fun n => ((hm t hA).inter (hFm n)).nullMeasurableSet)
      (fun i j hij => Set.inter_subset_inter_right _ (hFanti hij)) ⟨0, measure_ne_top _ _⟩
  set k : ℝ → ℝ → ℝ≥0∞ := fun β x => ENNReal.ofReal (killedDensity t β (β - x)) with hk
  have hkm : ∀ β, Measurable (k β) := by
    intro β
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    unfold killedDensity
    fun_prop
  have heq : ∀ n, P (C t ⁻¹' A ∩ F n)
      = ∫⁻ x in A, (Set.Iio (bn n)).indicator (k (bn n)) x := by
    intro n
    rw [P03_killed_strict hC hm hc h0 (bn n) (hbpos n) t ht A hA,
      setLIntegral_indicator measurableSet_Iio, Set.inter_comm]
  have hle : ∀ n x, (Set.Iio (bn n)).indicator (k (bn n)) x ≤ gaussianPDF 0 t x := by
    intro n x
    refine Set.indicator_le' (fun y hy => ?_) (fun _ _ => zero_le) x
    refine ENNReal.ofReal_le_ofReal ?_
    unfold killedDensity gaussianPDFReal
    have e1 : bn n - (bn n - y) = y := by ring
    rw [e1, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sub_le_self _ (Real.exp_pos _).le
  have hkc : ∀ x : ℝ, Tendsto (fun n => k (bn n) x) atTop (𝓝 (k b x)) := by
    intro x
    have hcont : Continuous fun β : ℝ => killedDensity t β (β - x) := by
      unfold killedDensity
      fun_prop
    exact ENNReal.tendsto_ofReal ((hcont.tendsto b).comp hbt)
  have hkb : k b b = 0 := by
    simp [hk, killedDensity]
  have hpt : ∀ x, Tendsto (fun n => (Set.Iio (bn n)).indicator (k (bn n)) x) atTop
      (𝓝 ((Set.Iio b).indicator (k b) x)) := by
    intro x
    rcases le_or_gt x b with hx | hx
    · have h1 : (fun n => (Set.Iio (bn n)).indicator (k (bn n)) x) = fun n => k (bn n) x := by
        funext n
        exact Set.indicator_of_mem (show x ∈ Set.Iio (bn n) from hx.trans_lt (hbgt n)) _
      have h2 : (Set.Iio b).indicator (k b) x = k b x := by
        rcases lt_or_eq_of_le hx with h | h
        · exact Set.indicator_of_mem (show x ∈ Set.Iio b from h) _
        · rw [h, Set.indicator_of_notMem (show b ∉ Set.Iio b from lt_irrefl b), hkb]
      rw [h1, h2]
      exact hkc x
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iio b from not_lt.2 hx.le)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hbt.eventually_lt_const hx] with n hn
      exact (Set.indicator_of_notMem (show x ∉ Set.Iio (bn n) from not_lt.2 hn.le) _).symm
  have hlim2 : Tendsto (fun n => ∫⁻ x in A, (Set.Iio (bn n)).indicator (k (bn n)) x) atTop
      (𝓝 (∫⁻ x in A, (Set.Iio b).indicator (k b) x)) := by
    refine tendsto_lintegral_of_dominated_convergence (gaussianPDF 0 t)
      (fun n => (hkm (bn n)).indicator measurableSet_Iio)
      (fun n => ae_of_all _ fun x => hle n x) ?_ (ae_of_all _ hpt)
    refine ne_top_of_le_ne_top (b := (1 : ℝ≥0∞)) ENNReal.one_ne_top ?_
    exact (setLIntegral_le_lintegral _ _).trans_eq (lintegral_gaussianPDF_eq_one 0 ht.ne')
  rw [Measure.map_apply (hm t) hA, Measure.restrict_apply (hm t hA), withDensity_apply _ hA]
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun n => (heq n).symm)

/-- **The drift tilt.**  Weighting by `exp(-a C_t - a² t / 2)` adds the drift `-a` up to
time `t`. -/
private lemma P03_killed_tilt [IsProbabilityMeasure P] {C : ℝ≥0 → Ω → ℝ}
    (hC : IsBrownianReal C P) (hm : ∀ t, Measurable (C t))
    (a : ℝ) (t : ℝ≥0) (ht : 0 < t) (Φ : (ℝ≥0 → ℝ) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun s => C s ω - a * min (s : ℝ) t) ∂P
      = ∫⁻ ω, Φ (fun s => C s ω) * ENNReal.ofReal (Real.exp (-a * C t ω - a ^ 2 * t / 2)) ∂P := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  set φ : ℝ≥0 → ℝ := fun s => min (s : ℝ) t / t with hφ
  set Z : ℝ≥0 → Ω → ℝ := fun s ω => C s ω - φ s * C t ω with hZ
  have hZm : ∀ s, Measurable (Z s) := fun s => (hm s).sub ((hm t).const_mul _)
  have hG : IsGaussianProcess C P := hC.toIsPreBrownianReal.isGaussianProcess
  have hsum : IsGaussianProcess (Sum.elim Z (fun _ : Unit => C t)) P := by
    refine hG.of_isGaussianProcess fun s => ?_
    rcases s with s | u
    · refine ⟨{s, t}, ContinuousLinearMap.proj (R := ℝ) ⟨s, by simp⟩
        - φ s • ContinuousLinearMap.proj (R := ℝ) ⟨t, by simp⟩, fun ω => ?_⟩
      simp [hZ, Finset.restrict]
    · refine ⟨{t}, ContinuousLinearMap.proj (R := ℝ) ⟨t, by simp⟩, fun ω => ?_⟩
      simp [Finset.restrict]
  have hL2 : ∀ s, MemLp (C s) 2 P := fun s => (hG.hasGaussianLaw_eval s).memLp_two
  have hcov : ∀ (s : ℝ≥0) (_u : Unit), cov[Z s, C t; P] = 0 := by
    intro s _
    have e : Z s = C s - fun ω => φ s * C t ω := rfl
    rw [e, covariance_sub_left (hL2 s) ((hL2 t).const_mul _) (hL2 t),
      covariance_const_mul_left, hC.toIsPreBrownianReal.covariance_eval,
      hC.toIsPreBrownianReal.covariance_eval, min_self, NNReal.coe_min]
    simp only [hφ]
    field_simp
    ring
  have hind := IsGaussianProcess.indepFun_of_covariance_eq_zero hsum
    (fun s => (hZm s).aemeasurable) (fun _ => (hm t).aemeasurable) hcov
  have hind' : IndepFun (fun ω s => Z s ω) (C t) P :=
    hind.comp measurable_id (measurable_pi_apply ())
  have hZfm : Measurable fun ω s => Z s ω := Measurable.of_eval hZm
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hZfm.aemeasurable
    (hm t).aemeasurable).1 hind'
  have hlaw : P.map (C t) = gaussianReal 0 t := (hC.toIsPreBrownianReal.hasLaw_eval t).map_eq
  rw [hlaw] at hprod
  set G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞ := fun p => Φ (fun s => p.1 s + φ s * p.2) with hGdef
  have hGm : Measurable G := by
    refine hΦ.comp (Measurable.of_eval fun s => ?_)
    exact ((measurable_pi_apply s).comp measurable_fst).add (measurable_snd.const_mul _)
  set w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-a * x - a ^ 2 * t / 2)) with hw
  have hwm : Measurable w := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    fun_prop
  have hat : Measurable fun p : (ℝ≥0 → ℝ) × ℝ => (p.1, p.2 - a * t) :=
    measurable_fst.prodMk (measurable_snd.sub_const _)
  have hbase : ∀ H : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞, Measurable H →
      ∫⁻ ω, H (fun s => Z s ω, C t ω) ∂P
        = ∫⁻ z, ∫⁻ x, H (z, x) ∂(gaussianReal 0 t) ∂(P.map fun ω s => Z s ω) := by
    intro H hH
    rw [← lintegral_map hH (hZfm.prodMk (hm t)), hprod, lintegral_prod _ hH.aemeasurable]
  have h1 : ∫⁻ ω, Φ (fun s => C s ω - a * min (s : ℝ) t) ∂P
      = ∫⁻ ω, G (fun s => Z s ω, C t ω - a * t) ∂P := by
    refine lintegral_congr fun ω => ?_
    simp only [hGdef]
    congr 1
    funext s
    simp only [hZ, hφ]
    field_simp
    ring
  have h2 : ∫⁻ ω, Φ (fun s => C s ω) * ENNReal.ofReal (Real.exp (-a * C t ω - a ^ 2 * t / 2)) ∂P
      = ∫⁻ ω, G (fun s => Z s ω, C t ω) * w (C t ω) ∂P := by
    refine lintegral_congr fun ω => ?_
    simp only [hGdef, hw]
    congr 2
    funext s
    simp only [hZ]
    ring
  rw [h1, h2, hbase (fun p => G (p.1, p.2 - a * t)) (hGm.comp hat),
    hbase (fun p => G p * w p.2) (hGm.mul (hwm.comp measurable_snd))]
  refine lintegral_congr fun z => ?_
  have hGz : Measurable fun x => G (z, x) := hGm.comp measurable_prodMk_left
  have ht0 : t ≠ 0 := ht.ne'
  have hsm : Measurable fun x : ℝ => x - a * t := measurable_id.sub_const _
  show ∫⁻ x, G (z, x - a * t) ∂(gaussianReal 0 t) = ∫⁻ x, G (z, x) * w x ∂(gaussianReal 0 t)
  rw [← lintegral_map hGz hsm, gaussianReal_map_sub_const, gaussianReal_of_var_ne_zero _ ht0,
    gaussianReal_of_var_ne_zero _ ht0,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hGz,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (show Measurable fun x => G (z, x) * w x from hGz.mul hwm)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  have e : gaussianPDF (0 - a * t) t x = gaussianPDF 0 t x * w x := by
    simp only [gaussianPDF, hw]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    unfold gaussianPDFReal
    rw [mul_assoc (Real.sqrt _)⁻¹, ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [e]
  ring

theorem P03_killed_holds : P03_killed := by
  intro Ω _ P _ B hB a b t hb ht g hg
  obtain ⟨C, hm, hc, h0, hae⟩ := P03_killed_version hB
  have hC : IsBrownianReal C P :=
    ⟨hB.toIsPreBrownianReal.congr fun s => hae.mono fun ω h => h s, ae_of_all _ hc⟩
  obtain ⟨Q, hQc, hQ, hQd⟩ := P03_killed_times t
  set S : Set (ℝ≥0 → ℝ) := {p | ∀ q ∈ Q, p q ≤ b} with hS
  have hSm : MeasurableSet S := by
    have : S = ⋂ q ∈ Q, {p : ℝ≥0 → ℝ | p q ≤ b} := by
      ext p
      simp [hS]
    rw [this]
    exact MeasurableSet.biInter hQc fun q _ =>
      measurableSet_le (measurable_pi_apply q) measurable_const
  set Φ : (ℝ≥0 → ℝ) → ℝ≥0∞ := S.indicator fun p => g (b - p t) with hΦ
  have hΦm : Measurable Φ :=
    (hg.comp (measurable_const.sub (measurable_pi_apply t))).indicator hSm
  set Fa : Set Ω := {ω | ∀ s ≤ t, C s ω - a * s ≤ b} with hFa
  set F : Set Ω := {ω | ∀ s ≤ t, C s ω ≤ b} with hF
  have hdrift : ∀ ω, (fun s : ℝ≥0 => C s ω - a * min (s : ℝ) t) ∈ S ↔ ω ∈ Fa := by
    intro ω
    have hcont : Continuous fun s : ℝ≥0 => C s ω - a * s :=
      (hc ω).sub (continuous_const.mul NNReal.continuous_coe)
    have h1 : (∀ q ∈ Q, C q ω - a * min (q : ℝ) t ≤ b) ↔ ∀ q ∈ Q, C q ω - a * q ≤ b := by
      refine forall₂_congr fun q hq => ?_
      rw [min_eq_left (NNReal.coe_le_coe.2 (hQ hq))]
    exact h1.trans (P03_killed_le_times hQ hQd hcont b)
  have hstay : ∀ ω, (fun s : ℝ≥0 => C s ω) ∈ S ↔ ω ∈ F := fun ω =>
    P03_killed_le_times hQ hQd (hc ω) b
  have hFam : MeasurableSet Fa := by
    have : Fa = (fun ω (s : ℝ≥0) => C s ω - a * min (s : ℝ) t) ⁻¹' S := by
      ext ω
      exact (hdrift ω).symm
    rw [this]
    exact (Measurable.of_eval fun s => (hm s).sub_const _) hSm
  have hFm : MeasurableSet F := by
    have : F = (fun ω (s : ℝ≥0) => C s ω) ⁻¹' S := by
      ext ω
      exact (hstay ω).symm
    rw [this]
    exact (Measurable.of_eval hm) hSm
  -- pass to the continuous version
  have hset : {ω | ∀ s ≤ t, B s ω - a * s ≤ b} =ᵐ[P] Fa := by
    refine hae.mono fun ω h => propext ?_
    show (∀ s ≤ t, B s ω - a * s ≤ b) ↔ ∀ s ≤ t, C s ω - a * s ≤ b
    simp only [h]
  have hfun : ∀ᵐ ω ∂P.restrict Fa, g (b + a * t - B t ω) = g (b + a * t - C t ω) :=
    ae_restrict_of_ae (hae.mono fun ω h => by rw [h t])
  rw [setLIntegral_congr hset, lintegral_congr_ae hfun]
  -- the drift tilt
  have h1 : ∫⁻ ω in Fa, g (b + a * t - C t ω) ∂P
      = ∫⁻ ω, Φ (fun s => C s ω - a * min (s : ℝ) t) ∂P := by
    rw [← lintegral_indicator hFam]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ Fa
    · rw [Set.indicator_of_mem h, hΦ, Set.indicator_of_mem ((hdrift ω).2 h)]
      simp only [min_self]
      congr 1
      ring
    · rw [Set.indicator_of_notMem h, hΦ,
        Set.indicator_of_notMem (fun h' => h ((hdrift ω).1 h'))]
  set w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-a * x - a ^ 2 * t / 2)) with hw
  have hwm : Measurable w := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    fun_prop
  have h2 : ∫⁻ ω, Φ (fun s => C s ω) * ENNReal.ofReal (Real.exp (-a * C t ω - a ^ 2 * t / 2)) ∂P
      = ∫⁻ ω in F, g (b - C t ω) * w (C t ω) ∂P := by
    rw [← lintegral_indicator hFm]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ F
    · rw [Set.indicator_of_mem h, hΦ, Set.indicator_of_mem ((hstay ω).2 h)]
    · rw [Set.indicator_of_notMem h, hΦ,
        Set.indicator_of_notMem (fun h' => h ((hstay ω).1 h')), zero_mul]
  have hfm : Measurable fun x => g (b - x) * w x :=
    (hg.comp (measurable_const.sub measurable_id)).mul hwm
  set d : ℝ → ℝ≥0∞ :=
    (Set.Iio b).indicator fun x => ENNReal.ofReal (killedDensity t b (b - x)) with hd
  have hdm : Measurable d := by
    refine Measurable.indicator ?_ measurableSet_Iio
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    unfold killedDensity
    fun_prop
  have h3 : ∫⁻ ω in F, g (b - C t ω) * w (C t ω) ∂P = ∫⁻ x, d x * (g (b - x) * w x) := by
    rw [← lintegral_map hfm (hm t), P03_killed_law hC hm hc h0 b hb t ht,
      lintegral_withDensity_eq_lintegral_mul _ hdm hfm]
    rfl
  rw [h1, P03_killed_tilt hC hm a t ht Φ hΦm, h2, h3, ← lintegral_indicator measurableSet_Ioi]
  conv_rhs => rw [← lintegral_sub_left_eq_self _ b]
  refine lintegral_congr fun x => ?_
  by_cases hx : x < b
  · rw [Set.indicator_of_mem (show b - x ∈ Set.Ioi (0 : ℝ) from sub_pos.2 hx), hd,
      Set.indicator_of_mem (show x ∈ Set.Iio b from hx)]
    have e : a * (b - x - b) - a ^ 2 * t / 2 = -a * x - a ^ 2 * t / 2 := by ring
    rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [hw]
    ring
  · rw [Set.indicator_of_notMem (show b - x ∉ Set.Ioi (0 : ℝ) from
        fun h => hx (sub_pos.1 h)), hd,
      Set.indicator_of_notMem (show x ∉ Set.Iio b from hx), zero_mul]

end D4
