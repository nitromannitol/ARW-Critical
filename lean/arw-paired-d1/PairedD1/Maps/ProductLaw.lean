/-
Activated random walk in dimension one: the maps of successive intervals have the product of
their laws, and the joined map of independent samples has the law of the map of the union.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Maps.All

open MeasureTheory ProbabilityTheory

namespace ArwHyper.Maps

/-- The data of successive intervals are independent. -/
private lemma A5_indep (_data : DataStmt) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (fam : MapFamily P F G)
    (k : ℕ) (p : Fin (k + 1) → ℚ) (hp : StrictMono p) :
    iIndepFun (fun (i : Fin k) (ω : Ω) => dataOf F G (p i.castSucc) (p i.succ) ω) P := by
  have hlt : ∀ i : Fin k, p i.castSucc < p i.succ := fun i => hp (by simp [Fin.lt_def])
  exact (fam.indep k p hp).comp
    (fun i h (q : ℚ × ℚ) =>
      h ⟨(p i.castSucc, p i.succ), le_rfl, hlt i, le_rfl⟩ (q.1 : ℝ) (q.2 : ℝ))
    (fun i => Measurable.of_eval fun q =>
      (measurable_pi_apply (q.2 : ℝ)).comp ((measurable_pi_apply (q.1 : ℝ)).comp
        (measurable_pi_apply _)))

theorem A5_holds : A5 := by
  intro gm data gl
  refine ⟨?_, ?_⟩
  · intro Ω _ P _ F G fam k p hp
    have hlt : ∀ i : Fin k, p i.castSucc < p i.succ := fun i => hp (by simp [Fin.lt_def])
    have hm : ∀ i : Fin k, Measurable (dataOf F G (p i.castSucc) (p i.succ)) :=
      fun i => (data Ω P F G fam _ _ (hlt i)).1
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).1
      (A5_indep data P F G fam k p hp)]
    congr 1
    funext i
    have h := fam.law 0 (p i.succ - p i.castSucc) (p i.castSucc) (sub_pos.2 (hlt i))
    rw [zero_add, sub_add_cancel] at h
    exact h
  · intro Ω _ P _ F G fam l l' hl hl'
    have h2 : l < l + l' := lt_add_of_pos_right l hl'
    have hp : StrictMono (![0, l, l + l'] : Fin 3 → ℚ) := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i
      · exact hl
      · exact h2
    have ind := (A5_indep data P F G fam 2 _ hp).indepFun (i := 0) (j := 1) (by decide)
    change IndepFun (dataOf F G 0 l) (dataOf F G l (l + l')) P at ind
    have hf := (data Ω P F G fam 0 l hl).1
    have hg := (data Ω P F G fam l (l + l') h2).1
    have e := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).1 ind
    have law' : P.map (dataOf F G l (l + l')) = P.map (dataOf F G 0 l') := by
      have h := fam.law 0 l' l hl'
      rwa [zero_add, add_comm l' l] at h
    have hgl : Measurable fun q : MapData × MapData => glue q.1 q.2 := gm
    unfold mapLaw
    rw [← law', ← e, Measure.map_map hgl (hf.prodMk hg)]
    exact (Measure.map_congr (gl Ω P F G fam 0 l (l + l') hl h2)).symm

end ArwHyper.Maps
