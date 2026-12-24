import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements

/-
Line 1317: from the family to the law of one map, for the increase of the near response. The
event on the data is the projection of a Borel set, hence analytic and measurable for the law,
so its probability is the probability of the same event for the family.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ArwHyper.RunningMaxima

lemma TransferIncreasePiece_meas_ev (hEv : EvMeasurableStmt) {α : Type*} [MeasurableSpace α]
    {d : α → MapData} {a c : α → ℝ} (hd : Measurable d) (ha : Measurable a)
    (hc : Measurable c) : Measurable fun x => (d x).ev (a x) (c x) := by
  have h : Measurable fun p : MapData × (ℝ × ℝ) => p.1.ev p.2.1 p.2.2 := hEv
  exact h.comp (hd.prodMk (ha.prodMk hc))

theorem TransferIncreasePiece_holds : TransferIncreasePiece := by
  intro hAn hEv hData Ω _ P _ F G q κ hU hinc M
  obtain ⟨C, L0, hC, h⟩ := hinc M
  refine ⟨C, L0, hC, fun L hL T hT1 hT2 r hr hrT => ?_⟩
  have hr' : (0 : ℚ) < r := hr
  have hT : 0 < T := by linarith
  obtain ⟨hm, hae⟩ := hData Ω P F G hU.family.toMapFamily 0 T hT
  unfold mapLaw
  refine le_trans (le_of_eq (Measure.map_apply₀ hm.aemeasurable ?_)) ?_
  · refine hAn MapData _ _ ?_
    set S : Set (MapData × (ℝ × ℝ × ℝ × ℝ)) :=
      {x | |x.2.1| ≤ (L : ℝ) ^ M + 2 ∧ |x.2.2.1| ≤ (L : ℝ) ^ M + 2 ∧
        |x.2.2.2.1| ≤ (L : ℝ) ^ M + 2 ∧ |x.2.2.2.2| ≤ (L : ℝ) ^ M + 2 ∧
        x.2.1 ≤ x.2.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2.2 ∧
        (x.2.2.2.1 - x.2.1) / r + C * Real.sqrt r * (L + Real.log (2 + 1 / (r : ℝ)))
          < (x.1.ev x.2.2.2.1 x.2.2.2.2).1 - (x.1.ev x.2.1 x.2.2.1).1} with hSdef
    have h1 : Measurable fun x : MapData × (ℝ × ℝ × ℝ × ℝ) => x.2.1 := measurable_snd.fst
    have h2 : Measurable fun x : MapData × (ℝ × ℝ × ℝ × ℝ) => x.2.2.1 := measurable_snd.snd.fst
    have h3 : Measurable fun x : MapData × (ℝ × ℝ × ℝ × ℝ) => x.2.2.2.1 :=
      measurable_snd.snd.snd.fst
    have h4 : Measurable fun x : MapData × (ℝ × ℝ × ℝ × ℝ) => x.2.2.2.2 :=
      measurable_snd.snd.snd.snd
    have hS : MeasurableSet S :=
      (measurableSet_le h1.norm measurable_const).inter <|
      (measurableSet_le h2.norm measurable_const).inter <|
      (measurableSet_le h3.norm measurable_const).inter <|
      (measurableSet_le h4.norm measurable_const).inter <|
      (measurableSet_le h1 h3).inter <| (measurableSet_le h2 h4).inter <|
      measurableSet_lt (((h3.sub h1).div_const _).add_const _)
        ((TransferIncreasePiece_meas_ev hEv measurable_fst h3 h4).fst.sub
          (TransferIncreasePiece_meas_ev hEv measurable_fst h1 h2).fst)
    have himg := hS.analyticSet.image_of_continuous
      (continuous_fst : Continuous (Prod.fst : MapData × (ℝ × ℝ × ℝ × ℝ) → MapData))
    convert himg using 1
    ext d
    constructor
    · rintro ⟨a, c, a', c', hx⟩
      exact ⟨(d, a, c, a', c'), hx, rfl⟩
    · rintro ⟨⟨d', a, c, a', c'⟩, hx, rfl⟩
      exact ⟨a, c, a', c', hx⟩
  · refine le_trans (measure_mono_ae ?_) (h L hL T hT hT1 hT2 r hr hrT)
    filter_upwards [hae] with ω hω hmem
    obtain ⟨a, c, a', c', e1, e2, e3, e4, e5, e6, e7⟩ := hmem
    rw [hω a' c', hω a c] at e7
    exact ⟨a, c, a', c', e1, e2, e3, e4, e5, e6, e7⟩

end ArwHyper.RunningMaxima

