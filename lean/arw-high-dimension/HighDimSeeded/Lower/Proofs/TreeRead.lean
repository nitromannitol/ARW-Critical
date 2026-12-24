/-
The release on unused instructions, nothing held, has the law of the release tree.
-/
import HighDimSeeded.Lower.Proofs.HeldRead

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

lemma hDeliver_empty (t : List (Fin 2) → TreeDatum d) :
    hDeliver (∅ : Set (Torus d n)) t = treeDeliver t := by
  funext q v
  simp [hDeliver, treeDeliver, drawVal, hNum]

/-- With nothing held, the run on tree data is the release tree. -/
lemma hRoot_empty (t : List (Fin 2) → TreeDatum d) (st : Conf (Torus d n)) (j : Torus d n)
    (k : ℕ) :
    hRoot (∅ : Set (Torus d n)) t st j k
      = ((treeLevels t st j k).1, (treeLevels t st j k).2.map Prod.fst) := by
  set gen : Conf (Torus d n) × List (Torus d n × List (Fin 2)) →
      Conf (Torus d n) × List (Torus d n × List (Fin 2)) :=
    fun q => q.2.foldl (treeDeliver t) (q.1, []) with hgen
  have h1 : ∀ (k : ℕ) (c : Conf (Torus d n)) (q : List (Torus d n × List (Fin 2))),
      hlv (∅ : Set (Torus d n)) t c q k
        = ((gen^[k] (c, q)).1, (gen^[k] (c, q)).2.map Prod.fst) := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro c q
      have e : hFold (∅ : Set (Torus d n)) t c q [] = gen (c, q) := by
        unfold hFold
        rw [hDeliver_empty]
      rw [Function.iterate_succ_apply, ← e]
      exact ih _ _
  have h2 : ∀ k, treeLevels t st j k = gen^[k] (treeLevels t st j 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
      rfl
  have root : treeLevels t st j 0
      = (Function.update st j (drawVal (∅ : Set (Torus d n)) j (t [])),
          treeKids j [] (t []) (drawNum (∅ : Set (Torus d n)) j (t []) 1)) := by
    have hv : drawVal (∅ : Set (Torus d n)) j (t []) = if (t []).1 then none else some 0 := by
      simp [drawVal]
    have hm : drawNum (∅ : Set (Torus d n)) j (t []) 1 = if (t []).1 then 0 else 1 := by
      cases h : (t []).1 <;> simp [drawNum, h]
    rw [hv, hm]
    rfl
  rw [h2, root]
  exact h1 k _ _

/-- The release on unused instructions, nothing held, has the law of the release tree. -/
theorem treeReadStmt_of (shift : ShiftStmt) (hF : FixedFreshStmt) (hL : RunLocalStmt) :
    TreeReadStmt := by
  intro d n lam r p hd hlam hr hp st j hj hst k f
  have hst' : ∀ x, x ≠ j → st x = none ∨ st x = some 0
      ∨ (x ∈ (∅ : Set (Torus d n)) ∧ st x = some 1) := by
    intro x hx
    rcases hst x hx with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  have h := heldCore shift hF hL hd hlam hr hp (∅ : Set (Torus d n)) j (Set.notMem_empty j) st hj
    hst' k (fun R => f (R (Fin.last k)).1 (R (Fin.last k)).2)
  simp only [hRoot_empty, Fin.val_last] at h
  exact h

end ArwHighDim.Seeded.Lower.LowerCut
