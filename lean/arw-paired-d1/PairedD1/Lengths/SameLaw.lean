/-
Two limit families of the same discrete response maps have the same laws (lines 1208 to 1215):
the finite dimensional laws are limits of the same discrete laws, and they determine the law of
the data of an interval.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Lengths.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Lengths

private lemma SameLawPiece_val {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (h : MapFamily P F G) (e : Eval) :
    Measurable fun ω => val F G e ω := by
  have hz : Measurable fun ω : Ω => (((e.a, e.c), ω) : (ℝ × ℝ) × Ω) :=
    measurable_prodMk_left
  exact ((h.measF e.x e.y e.hxy).comp hz).prodMk ((h.measG e.x e.y e.hxy).comp hz)

theorem SameLawPiece_holds : SameLawPiece := by
  intro hfam hdata lam κ κ' q q' S S' φ φ' σ hσ hn hu Ω _ P _ F G R h Ω' _ P' _ F' G' R' h'
    x y hxy
  have hm := hfam Ω P F G R lam κ q S φ h
  have hm' := hfam Ω' P' F' G' R' lam κ' q' S' φ' h'
  have hX := (hdata Ω P F G hm x y hxy).1
  have hY := (hdata Ω' P' F' G' hm' x y hxy).1
  -- the finite dimensional laws of the two limits
  have hfin : ∀ (k : ℕ) (e : Fin k → Eval),
      P.map (fun ω i => val F G (e i) ω) = P'.map (fun ω i => val F' G' (e i) ω) := by
    intro k e
    have hv : Measurable fun ω i => val F G (e i) ω :=
      Measurable.of_eval fun i => SameLawPiece_val hm (e i)
    have hv' : Measurable fun ω i => val F' G' (e i) ω :=
      Measurable.of_eval fun i => SameLawPiece_val hm' (e i)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map hv.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hv'.aemeasurable f.continuous.aestronglyMeasurable]
    have h1 := (h.anyPhase (fun _ => 0) k e f).comp hσ.tendsto_atTop
    have h2 := h'.anyPhase (fun _ => 0) k e f
    refine tendsto_nhds_unique (h1.congr fun j => ?_) h2
    simp only [Function.comp_apply, disc, discAt, Scales.inUnit, hn j, hu j]
  have h1 := isProjectiveLimit_map (P := P)
    (X := fun (t : ℚ × ℚ) ω => dataOf F G x y ω t) hX.aemeasurable
  have h2 := isProjectiveLimit_map (P := P')
    (X := fun (t : ℚ × ℚ) ω => dataOf F' G' x y ω t) hY.aemeasurable
  have hres : (fun I : Finset (ℚ × ℚ) => P.map fun ω => I.restrict (dataOf F G x y ω))
      = fun I : Finset (ℚ × ℚ) => P'.map fun ω => I.restrict (dataOf F' G' x y ω) := by
    funext I
    obtain ⟨e, he⟩ : ∃ e : Fin I.card → Eval, e = fun i =>
      ⟨x, y, hxy, ((I.equivFin.symm i).1.1 : ℝ), ((I.equivFin.symm i).1.2 : ℝ)⟩ := ⟨_, rfl⟩
    have hg : Measurable fun (z : Fin I.card → ℝ × ℝ) (t : I) => z (I.equivFin t) :=
      Measurable.of_eval fun t => measurable_pi_apply _
    have hv : Measurable fun ω i => val F G (e i) ω :=
      Measurable.of_eval fun i => SameLawPiece_val hm (e i)
    have hv' : Measurable fun ω i => val F' G' (e i) ω :=
      Measurable.of_eval fun i => SameLawPiece_val hm' (e i)
    have e1 : (fun ω => I.restrict (dataOf F G x y ω))
        = (fun (z : Fin I.card → ℝ × ℝ) (t : I) => z (I.equivFin t))
          ∘ fun ω i => val F G (e i) ω := by
      funext ω t
      simp only [Function.comp_apply, he, val, dataOf, Finset.restrict_def,
        Equiv.symm_apply_apply]
    have e2 : (fun ω => I.restrict (dataOf F' G' x y ω))
        = (fun (z : Fin I.card → ℝ × ℝ) (t : I) => z (I.equivFin t))
          ∘ fun ω i => val F' G' (e i) ω := by
      funext ω t
      simp only [Function.comp_apply, he, val, dataOf, Finset.restrict_def,
        Equiv.symm_apply_apply]
    rw [e1, e2, ← Measure.map_map hg hv, ← Measure.map_map hg hv', hfin]
  rw [hres] at h1
  exact h1.unique h2

end ArwHyper.Lengths
