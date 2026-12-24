import PairedD1.Common.ModelMeasure
import PairedD1.Maps.All

/-!
Every limit family satisfies the properties of a family of maps.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ArwHyper.Maps

theorem A2_dataOf_meas {Ω : Type} [MeasurableSpace Ω] (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ)
    (x y : ℚ) (hF : Measurable fun z : (ℝ × ℝ) × Ω => F x y z.1.1 z.1.2 z.2)
    (hG : Measurable fun z : (ℝ × ℝ) × Ω => G x y z.1.1 z.1.2 z.2) :
    (∀ a c : ℝ, Measurable fun ω => (F x y a c ω, G x y a c ω)) ∧
      Measurable (dataOf F G x y) := by
  have h : ∀ a c : ℝ, Measurable fun ω => (F x y a c ω, G x y a c ω) := fun a c =>
    (hF.comp (measurable_prodMk_left (x := (a, c)))).prodMk
      (hG.comp (measurable_prodMk_left (x := (a, c))))
  exact ⟨h, Measurable.of_eval fun p => h p.1 p.2⟩

theorem A2_holds : A2 := by
  intro Ω _ P _ F G R lam κ q S φ h
  refine ⟨h.measF, h.measG, h.usc, h.fromBelow, h.lineLeft, h.lineRight, ?_, ?_, h.indep⟩
  · intro x w y hxw hwy a c
    filter_upwards [h.cut x w y hxw hwy a c] with ω hω
    exact ⟨R x w y a c ω, hω.1, hω.2.1, hω.2.2.1, hω.2.2.2.1⟩
  · intro x y r hxy
    have hxy' : x + r < y + r := add_lt_add_left hxy r
    have m1 := A2_dataOf_meas F G (x + r) (y + r) (h.measF _ _ hxy') (h.measG _ _ hxy')
    have m2 := A2_dataOf_meas F G x y (h.measF _ _ hxy) (h.measG _ _ hxy)
    refine (map_eq_iff_forall_finset_map_restrict_eq (P := P)
      (X := fun (p : ℚ × ℚ) ω => dataOf F G (x + r) (y + r) ω p)
      (Y := fun (p : ℚ × ℚ) ω => dataOf F G x y ω p)
      m1.2.aemeasurable m2.2.aemeasurable).2 fun I => ?_
    set σ := I.equivFin with hσ
    let e : Fin I.card → Eval := fun i =>
      ⟨x, y, hxy, (((σ.symm i).1.1 : ℚ) : ℝ), (((σ.symm i).1.2 : ℚ) : ℝ)⟩
    let g : (Fin I.card → ℝ × ℝ) → (I → ℝ × ℝ) := fun v s => v (σ s)
    have hg : Measurable g := Measurable.of_eval fun s => measurable_pi_apply _
    have hshift := h.shift r I.card e
    have k1 : Measurable fun ω (i : Fin I.card) =>
        val F G ⟨(e i).x + r, (e i).y + r, add_lt_add_left (e i).hxy r, (e i).a, (e i).c⟩ ω :=
      Measurable.of_eval fun i => m1.1 _ _
    have k2 : Measurable fun ω (i : Fin I.card) => val F G (e i) ω :=
      Measurable.of_eval fun i => m2.1 _ _
    have e1 : (fun ω => I.restrict fun p => dataOf F G (x + r) (y + r) ω p)
        = g ∘ fun ω (i : Fin I.card) =>
          val F G ⟨(e i).x + r, (e i).y + r, add_lt_add_left (e i).hxy r, (e i).a, (e i).c⟩ ω := by
      funext ω s
      simp [g, e, val, dataOf]
    have e2 : (fun ω => I.restrict fun p => dataOf F G x y ω p)
        = g ∘ fun ω (i : Fin I.card) => val F G (e i) ω := by
      funext ω s
      simp [g, e, val, dataOf]
    rw [e1, e2, ← Measure.map_map hg k1, ← Measure.map_map hg k2, hshift]

end ArwHyper.Maps
