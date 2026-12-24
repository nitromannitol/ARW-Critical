import HyperuniformD1.RunningMaxima.Statements

/-! Measurability of the evaluation of a map along measurable data. -/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

lemma measurable_ev_comp (hE : EvMeasurableStmt) {α : Type*} [MeasurableSpace α]
    {f : α → MapData} {g h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x => (f x).ev (g x) (h x) :=
  Measurable.comp (g := fun p : MapData × (ℝ × ℝ) => p.1.ev p.2.1 p.2.2)
    (f := fun x => (f x, (g x, h x))) hE (hf.prodMk (hg.prodMk hh))

end ArwHyper
