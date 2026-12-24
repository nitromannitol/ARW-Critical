/-
The release, the continuation and the tree release take each of their values on a measurable set.
-/
import HighDimSeeded.Lower.Cuts.Redirect
import HighDimSeeded.Lower.Proofs.Shared.ReleaseFib

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

private lemma meas_cont (st : Conf (Torus d n)) (pend : List (Torus d n)) (k : ℕ) :
    ∀ c, MeasurableSet {κ : KEnvV (Torus d n) d | contW κ st pend k = c} := by
  induction k with
  | zero => exact fun c => MeasurableSet.const (((st, fun _ => 0), pend) = c)
  | succ k ih =>
    exact measurableSet_bind ih
      (g := fun q (κ : KEnvV (Torus d n) d) => q.2.foldl (deliverW tstep κ ∅) (q.1, []))
      (fun q c => measurableSet_foldW tstep ∅ q.2 (q.1, []) c)

/-- The tree release reads at one vertex one of finitely many data. -/
private lemma meas_datum (w : List (Fin 2)) (D : TreeDatum d) :
    MeasurableSet {t : List (Fin 2) → TreeDatum d | t w = D} := by
  have h : Measurable fun t : List (Fin 2) → TreeDatum d => t w := measurable_pi_apply w
  exact h (measurableSet_singleton D)

private lemma meas_treeFold (l : List (Torus d n × List (Fin 2))) :
    ∀ q c : Conf (Torus d n) × List (Torus d n × List (Fin 2)),
      MeasurableSet {t : List (Fin 2) → TreeDatum d | l.foldl (treeDeliver t) q = c} := by
  induction l with
  | nil => exact fun q c => MeasurableSet.const (q = c)
  | cons v l ih =>
    intro q c
    have h : ∀ a, MeasurableSet {t : List (Fin 2) → TreeDatum d | treeDeliver t q v = a} :=
      fun a => measurableSet_bind (meas_datum v.2)
        (g := fun D (_ : List (Fin 2) → TreeDatum d) =>
          (Function.update q.1 v.1 (if D.1 then none else some 0),
            q.2 ++ treeKids v.1 v.2 D
              (1 + (if q.1 v.1 = none then 1 else 0) - (if D.1 then 1 else 0))))
        (fun _ _ => MeasurableSet.const _) a
    exact measurableSet_bind h
      (g := fun a (t : List (Fin 2) → TreeDatum d) => l.foldl (treeDeliver t) a) ih c

private lemma meas_tree (st : Conf (Torus d n)) (j : Torus d n) (k : ℕ) :
    ∀ c, MeasurableSet {t : List (Fin 2) → TreeDatum d | treeLevels t st j k = c} := by
  induction k with
  | zero =>
    exact fun c => measurableSet_bind (meas_datum [])
      (g := fun D (_ : List (Fin 2) → TreeDatum d) =>
        (Function.update st j (if D.1 then none else some 0),
          treeKids j [] D (if D.1 then 0 else 1)))
      (fun _ _ => MeasurableSet.const _) c
  | succ k ih =>
    exact measurableSet_bind ih
      (g := fun q (t : List (Fin 2) → TreeDatum d) => q.2.foldl (treeDeliver t) (q.1, []))
      (fun q c => meas_treeFold q.2 (q.1, []) c)

theorem RunMeasStmt_holds : RunMeasStmt := by
  intro d n j st
  have henv : Measurable (envOf : Ins d n → KEnvV (Torus d n) d) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  exact ⟨fun b q => henv (measurableSet_levelW tstep ∅ j (st, fun _ => 0) b q),
    fun pend k q => henv (meas_cont st pend k q), fun k q => meas_tree st j k q⟩

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.RunMeasStmt_holds
