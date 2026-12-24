/-
Analytic sets are null measurable for every finite measure.

Consequently an almost sure property of a random point of a standard Borel space, which holds for
all values of a second variable and fails only on a measurable set of pairs, holds almost surely
for the law of the point, although the second variable runs over an uncountable set.
-/
import PairedD1.Common.ModelMeasure
import Mathlib

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- Inner approximation of a continuous image of the Baire space by compact sets. -/
private lemma Lib_Analytic_compact {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ range f ∧ μ (range f) ≤ μ K + ε := by
  obtain ⟨δ, δpos, hδ⟩ := ENNReal.exists_pos_sum_of_countable hε ℕ
  have step : ∀ (A : Set (ℕ → ℕ)) (k : ℕ), ∃ m : ℕ,
      μ (f '' A) ≤ μ (f '' (A ∩ {σ | σ k ≤ m})) + δ k := by
    intro A k
    have hA : f '' A = ⋃ m : ℕ, f '' (A ∩ {σ | σ k ≤ m}) := by
      rw [← image_iUnion]
      congr 1
      ext σ
      simp only [mem_iUnion]
      exact ⟨fun h => ⟨σ k, h, le_refl (σ k)⟩, fun ⟨_, h⟩ => h.1⟩
    have hmono : Monotone fun m : ℕ => f '' (A ∩ {σ | σ k ≤ m}) :=
      fun m m' h => image_mono (inter_subset_inter_right A fun σ (hσ : σ k ≤ m) => hσ.trans h)
    have hsup : μ (f '' A) = ⨆ m : ℕ, μ (f '' (A ∩ {σ | σ k ≤ m})) := by
      rw [hA, hmono.measure_iUnion]
    by_contra hcon
    push Not at hcon
    have h1 : (⨆ m : ℕ, μ (f '' (A ∩ {σ | σ k ≤ m}))) + δ k ≤ μ (f '' A) := by
      rw [ENNReal.iSup_add]
      exact iSup_le fun m => (hcon m).le
    rw [← hsup] at h1
    exact (ENNReal.lt_add_right (measure_ne_top _ _)
      (ENNReal.coe_ne_zero.2 (δpos k).ne')).not_ge h1
  choose m hm using step
  let S : ℕ → Set (ℕ → ℕ) := fun k =>
    Nat.rec (motive := fun _ => Set (ℕ → ℕ)) univ (fun k A => A ∩ {σ | σ k ≤ m A k}) k
  let n : ℕ → ℕ := fun k => m (S k) k
  have hS0 : S 0 = univ := rfl
  have hSsucc : ∀ k, S (k + 1) = S k ∩ {σ | σ k ≤ n k} := fun k => rfl
  have hSmem : ∀ k σ, σ ∈ S k ↔ ∀ i < k, σ i ≤ n i := by
    intro k σ
    induction k with
    | zero => simp [hS0]
    | succ k ih =>
      rw [hSsucc]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact ih.1 h1 i h
        · rw [h]; exact h2
      · intro h
        exact ⟨ih.2 fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩
  have hSanti : Antitone S :=
    antitone_nat_of_succ_le fun k => by rw [hSsucc]; exact inter_subset_left
  have hSμ : ∀ k, μ (range f) ≤ μ (f '' S k) + ∑ i ∈ Finset.range k, (δ i : ℝ≥0∞) := by
    intro k
    induction k with
    | zero => simp [hS0, image_univ]
    | succ k ih =>
      refine ih.trans ?_
      rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range k, (δ i : ℝ≥0∞)), ← add_assoc]
      exact add_le_add (hm (S k) k) le_rfl
  set T : Set (ℕ → ℕ) := univ.pi fun i => Iic (n i) with hTdef
  have hT : IsCompact T := isCompact_univ_pi fun i => (finite_Iic (n i)).isCompact
  have hK : IsCompact (f '' T) := hT.image hf
  refine ⟨f '' T, hK, image_subset_range f T, ?_⟩
  have hsub : (⋂ k, closure (f '' S k)) ⊆ f '' T := by
    intro x hx
    by_contra hxK
    obtain ⟨V, U, hV, hU, hKV, hxU, hdisj⟩ :=
      SeparatedNhds.of_isCompact_isCompact hK (isCompact_singleton (x := x))
        (disjoint_singleton_right.2 hxK)
    have htube : ∃ k, f '' S k ⊆ V := by
      by_contra hcon
      push Not at hcon
      have hbad : ∀ k, ∃ σ, σ ∈ S k ∧ f σ ∉ V := by
        intro k
        obtain ⟨y, ⟨σ, hσ, rfl⟩, hy⟩ := Set.not_subset.1 (hcon k)
        exact ⟨σ, hσ, hy⟩
      choose σ hσS hσV using hbad
      let τ : ℕ → ℕ → ℕ := fun k i => min (σ k i) (n i)
      have hτ : ∀ k, τ k ∈ T := fun k i _ => min_le_right (σ k i) (n i)
      obtain ⟨τ₀, hτ₀, φ, hφ, hlim⟩ := hT.tendsto_subseq hτ
      have hσlim : Tendsto (fun j => σ (φ j)) atTop (𝓝 τ₀) := by
        rw [tendsto_pi_nhds]
        intro i
        refine (tendsto_pi_nhds.1 hlim i).congr' ?_
        filter_upwards [eventually_gt_atTop i] with j hj
        exact min_eq_left ((hSmem _ _).1 (hσS (φ j)) i (hj.trans_le (hφ.id_le j)))
      have hmem : f τ₀ ∈ V := hKV (mem_image_of_mem f hτ₀)
      obtain ⟨j, hj⟩ := (((hf.tendsto τ₀).comp hσlim).eventually (hV.mem_nhds hmem)).exists
      exact hσV (φ j) hj
    obtain ⟨k, hk⟩ := htube
    have h1 : x ∈ closure V := closure_mono hk (mem_iInter.1 hx k)
    exact (hdisj.closure_left hU).le_bot ⟨h1, hxU rfl⟩
  have hanti : Antitone fun k => closure (f '' S k) :=
    fun k k' h => closure_mono (image_mono (hSanti h))
  have hinter : μ (⋂ k, closure (f '' S k)) = ⨅ k, μ (closure (f '' S k)) :=
    hanti.measure_iInter (fun k => isClosed_closure.measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩
  have h2 : μ (range f) ≤ (⨅ k, μ (closure (f '' S k))) + ε := by
    rw [ENNReal.iInf_add]
    refine le_iInf fun k => (hSμ k).trans (add_le_add (measure_mono subset_closure) ?_)
    exact (ENNReal.sum_le_tsum _).trans hδ.le
  rw [← hinter] at h2
  exact h2.trans (add_le_add (measure_mono hsub) le_rfl)

/-- Analytic sets are null measurable for finite measures. -/
theorem Lib_Analytic_nullMeasurableSet {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : AnalyticSet s)
    (μ : Measure X) [IsFiniteMeasure μ] : NullMeasurableSet s μ := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact nullMeasurableSet_empty
  have h : ∀ k : ℕ, ∃ K : Set X, IsCompact K ∧ K ⊆ range f ∧
      μ (range f) ≤ μ K + ((k : ℝ≥0∞))⁻¹ :=
    fun k => Lib_Analytic_compact μ hf (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
  choose K hK hsub hle using h
  have hU : MeasurableSet (⋃ k, K k) := MeasurableSet.iUnion fun k => (hK k).isClosed.measurableSet
  have hUs : (⋃ k, K k) ⊆ range f := iUnion_subset hsub
  have hμ : μ (range f) ≤ μ (⋃ k, K k) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (ENNReal.coe_ne_zero.2 hε.ne')
    exact (hle k).trans (add_le_add (measure_mono (subset_iUnion K k)) hk.le)
  exact hU.nullMeasurableSet.congr
    (ae_eq_of_subset_of_measure_ge hUs hμ hU.nullMeasurableSet (measure_ne_top _ _))

/-- If almost surely `g ω` has no partner `w` with `(g ω, w)` in the measurable set `B`, then the
same holds for almost every point under the law of `g`. -/
theorem Lib_Analytic_ae_map {Ω X W : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace W] [StandardBorelSpace W] {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → X} (hg : AEMeasurable g P) {B : Set (X × W)}
    (hB : MeasurableSet B) (h : ∀ᵐ ω ∂P, ∀ w, (g ω, w) ∉ B) :
    ∀ᵐ x ∂P.map g, ∀ w, (x, w) ∉ B := by
  let := upgradeStandardBorel X
  have ha : AnalyticSet (Prod.fst '' B) := hB.analyticSet_image measurable_fst
  have hn := Lib_Analytic_nullMeasurableSet ha (P.map g)
  have h0 : P.map g (Prod.fst '' B) = 0 := by
    rw [Measure.map_apply₀ hg hn]
    refine measure_mono_null ?_ (ae_iff.1 h)
    rintro ω ⟨⟨x, w⟩, hw, hx⟩ hc
    have hx' : x = g ω := hx
    exact hc w (hx' ▸ hw)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx w hw
  exact hx ⟨(x, w), hw, rfl⟩

/-- A limit which holds almost surely at all base points at once, approached along a measurable
relation, holds almost surely for the law of the random parameter. -/
theorem Lib_Analytic_ae_tendsto {Ω Y T X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] [MeasurableSpace T] [StandardBorelSpace T] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → Y} (hg : AEMeasurable g P) {φ : Y → X → Z}
    (hφ : Measurable fun z : Y × X => φ z.1 z.2) {base : T → X} (hbase : Measurable base)
    {S : Set (T × X)} (hS : MeasurableSet S)
    (h : ∀ᵐ ω ∂P, ∀ t, Tendsto (φ (g ω)) (𝓝[{x | (t, x) ∈ S}] (base t))
      (𝓝 (φ (g ω) (base t)))) :
    ∀ᵐ d ∂P.map g, ∀ t, Tendsto (φ d) (𝓝[{x | (t, x) ∈ S}] (base t)) (𝓝 (φ d (base t))) := by
  set B : Set (Y × (T × (ℕ → X) × ℚ)) :=
    {z | 0 < (z.2.2.2 : ℝ) ∧ ∀ n : ℕ, (z.2.1, z.2.2.1 n) ∈ S ∧
      dist (z.2.2.1 n) (base z.2.1) < 1 / ((n : ℝ) + 1) ∧
      (z.2.2.2 : ℝ) ≤ dist (φ z.1 (z.2.2.1 n)) (φ z.1 (base z.2.1))} with hBdef
  have hq : Measurable fun z : Y × (T × (ℕ → X) × ℚ) => (z.2.2.2 : ℝ) :=
    (measurable_of_countable fun q : ℚ => (q : ℝ)).comp measurable_snd.snd.snd
  have hs : ∀ n : ℕ, Measurable fun z : Y × (T × (ℕ → X) × ℚ) => z.2.2.1 n :=
    fun n => (measurable_pi_apply n).comp measurable_snd.snd.fst
  have ht : Measurable fun z : Y × (T × (ℕ → X) × ℚ) => base z.2.1 :=
    hbase.comp measurable_snd.fst
  have hB : MeasurableSet B := by
    have e : B = {z | 0 < (z.2.2.2 : ℝ)} ∩ ⋂ n : ℕ, ({z | (z.2.1, z.2.2.1 n) ∈ S} ∩
        ({z | dist (z.2.2.1 n) (base z.2.1) < 1 / ((n : ℝ) + 1)} ∩
        {z | (z.2.2.2 : ℝ) ≤ dist (φ z.1 (z.2.2.1 n)) (φ z.1 (base z.2.1))})) := by
      ext z
      simp only [hBdef, mem_inter_iff, mem_iInter]
      rfl
    rw [e]
    refine MeasurableSet.inter (measurableSet_lt measurable_const hq)
      (MeasurableSet.iInter fun n => MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
    · exact hS.preimage (measurable_snd.fst.prodMk (hs n))
    · exact measurableSet_lt ((hs n).dist ht) measurable_const
    · exact measurableSet_le hq ((hφ.comp (measurable_fst.prodMk (hs n))).dist
        (hφ.comp (measurable_fst.prodMk ht)))
  have hbad : ∀ᵐ ω ∂P, ∀ w, (g ω, w) ∉ B := by
    filter_upwards [h] with ω hω
    rintro ⟨t, s, q⟩ ⟨h1, h2⟩
    have hs : Tendsto s atTop (𝓝[{x | (t, x) ∈ S}] (base t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (h2 n).1⟩
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (h2 n).2.1.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 ((hω t).comp hs) q h1).exists
    exact (h2 n).2.2.not_gt hn
  filter_upwards [Lib_Analytic_ae_map hg hB hbad] with d hd
  intro t
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hε
  by_contra hcon
  have hfreq : ∀ n : ℕ, ∃ x : X, (t, x) ∈ S ∧ dist x (base t) < 1 / ((n : ℝ) + 1) ∧
      (q : ℝ) ≤ dist (φ d x) (φ d (base t)) := by
    intro n
    by_contra hn
    push Not at hn
    exact hcon ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun x hx hxd =>
      (hn x hx hxd).trans hq2⟩
  choose s hs using hfreq
  exact hd (t, s, q) ⟨hq1, hs⟩

end ArwHyper
