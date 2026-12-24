import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.Common.LeastExistence
import ArwStacks.AllMeasurable

/-
Line 405: the outputs of the least solution are measurable functions of the stacks.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

lemma P1_Meas.zsolS (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a c : ℤ) :
    Measurable fun ω => ArwHyper.zsolS h ω u m a c :=
  (AllMeas.measurable_zsol (lineZ m) (srcAt h u m a c)).comp (LeastAE.measurable_restr u m)

lemma P1_Meas.ysolS (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a c : ℤ) :
    Measurable fun ω => ArwHyper.ysolS h ω u m a c := by
  have h1 : Measurable fun p : Env (fun _ : Fin m => Bool) × (Fin m → ℤ) => dep p.1.2 p.2 :=
    measurable_from_prod_countable_left fun z => AllMeas.measurable_dep z
  exact h1.comp ((LeastAE.measurable_restr u m).prodMk (P1_Meas.zsolS h u m a c))

/-- A signed count of the arrows of one site, up to an index which depends on the stacks. -/
lemma P1_Meas.count (s : ℤ) (S : Set Bool) (l : LineEnv → ℤ) (hl : Measurable l) :
    Measurable fun ω : LineEnv => ArwStacks.count (ω.1 s) S (l ω) := by
  have h1 : Measurable fun p : LineEnv × ℤ => ArwStacks.count (p.1.1 s) S p.2 :=
    measurable_from_prod_countable_left fun z =>
      AllMeas.measurable_count (fun ω : LineEnv => ω.1 s)
        (fun k => (measurable_pi_apply k).comp ((measurable_pi_apply s).comp measurable_fst)) S
        (Set.toFinite S).measurableSet z
  exact Measurable.comp (g := fun p : LineEnv × ℤ => ArwStacks.count (p.1.1 s) S p.2)
    (f := fun ω => (ω, l ω)) h1 (measurable_id.prodMk hl)

lemma P1_Meas.outS (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a c : ℤ) :
    Measurable fun ω => ArwHyper.outS h ω u m a c := by
  unfold ArwHyper.outS
  by_cases hm : 0 < m
  · simp only [dite_eq_left hm]
    exact (P1_Meas.count _ _ _ ((measurable_pi_apply _).comp (P1_Meas.ysolS h u m a c))).prodMk
      (P1_Meas.count _ _ _ ((measurable_pi_apply _).comp (P1_Meas.ysolS h u m a c)))
  · simp only [dite_eq_right hm]
    exact measurable_const

theorem P1_Meas_holds : P1_Meas := by
  refine ⟨fun h u m a c => ⟨P1_Meas.outS h u m a c, P1_Meas.zsolS h u m a c, ?_⟩,
    fun _ _ _ _ _ _ => rfl⟩
  exact (measurable_of_countable fun p : ℤ × ℤ =>
    (((a - p.1 : ℤ) : ℝ), ((c - p.2 : ℤ) : ℝ))).comp (P1_Meas.outS h u m a c)

end ArwHyper

#print axioms ArwHyper.P1_Meas_holds
