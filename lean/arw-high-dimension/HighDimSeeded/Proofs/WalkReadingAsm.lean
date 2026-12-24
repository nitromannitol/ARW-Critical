/-
The range and the number of jumps of the walk with retention have the law of the two counts of
the tree: assembly from the law of the marks read from the walk and the almost sure equality.
-/
import HighDimSeeded.TailPieces

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

variable {d : ℕ}

lemma measurable_seedEnv (seed : Bool) : Measurable (seedEnv seed : KEnv d → KEnv d) := by
  cases seed
  · exact measurable_id
  · change Measurable fun κ : KEnv d => ((Function.update κ.1.1 0 false, κ.1.2), κ.2)
    refine Measurable.prodMk (Measurable.prodMk ?_ (by fun_prop)) (by fun_prop)
    refine Measurable.of_eval fun x => ?_
    by_cases hx : x = 0
    · subst hx
      simp only [Function.update_self]
      exact measurable_const
    · simp only [Function.update_of_ne hx]
      fun_prop

theorem WalkReadingAsmStmt_holds : WalkReadingAsmStmt := by
  intro hLaw _ _ _ hRange hMeas hTree d lam r p seed hd hlam hr hp
  refine ⟨hMeas d, ?_⟩
  obtain ⟨hwm, hmap⟩ := hLaw d lam r p seed hd hlam hr hp
  have hcast : Measurable (fun n : ℕ∞ => (n : ℝ≥0∞)) := measurable_of_countable _
  set G : KEnv d → ℝ≥0∞ × ℝ≥0∞ := fun κ =>
    ((RK nbr (Finsupp.single 0 1) (seedEnv seed κ) : ℝ≥0∞),
      (JK nbr (Finsupp.single 0 1) (seedEnv seed κ) : ℝ≥0∞)) with hG
  set T : Marks d → ℝ≥0∞ × ℝ≥0∞ := fun ω => (newCount seed ⊤ ω, jumpTotal seed ⊤ ω) with hT
  have hGm : Measurable G :=
    Measurable.prodMk (hcast.comp ((hMeas d _).1.comp (measurable_seedEnv seed)))
      (hcast.comp ((hMeas d _).2.comp (measurable_seedEnv seed)))
  have hTm : Measurable T := Measurable.prodMk (hTree d seed ⊤).1 (hTree d seed ⊤).2
  have hae : (fun z : KEnv d × Marks d => T (walkMarks seed z.1 z.2))
      =ᵐ[(lawK d lam r p).prod (marksLaw d lam r p)] fun z => G z.1 := by
    filter_upwards [hRange d lam r p seed hd hlam hr hp] with z hz
    exact Prod.ext hz.1 hz.2
  have : IsProbabilityMeasure (marksLaw d lam r p) := by
    unfold marksLaw
    infer_instance
  calc (lawK d lam r p).map G
      = (((lawK d lam r p).prod (marksLaw d lam r p)).map Prod.fst).map G := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
    _ = ((lawK d lam r p).prod (marksLaw d lam r p)).map (fun z => G z.1) :=
        Measure.map_map hGm measurable_fst
    _ = ((lawK d lam r p).prod (marksLaw d lam r p)).map
          (fun z => T (walkMarks seed z.1 z.2)) := Measure.map_congr hae.symm
    _ = (((lawK d lam r p).prod (marksLaw d lam r p)).map
          (fun z => walkMarks seed z.1 z.2)).map T := (Measure.map_map hTm hwm).symm
    _ = (marksLaw d lam r p).map T := by rw [hmap]

end ArwHighDim.Seeded
