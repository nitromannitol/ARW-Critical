/-
`TreeNewPiece` (lines 105 and 125): the expected number of new visits of the tree at depth `j` is
`ν M ^ j F`.
-/
import LongRange.StageBTree
import LongRange.Tree.TreeStatePiece

namespace ArwLongrange.StageB

open TreeVisits
set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] {𝕜 : Type} [RCLike 𝕜] {h : ℕ}

/-- The number of vertices of depth `m` which are new visits. -/
def newCount (m : ℕ) (T : ℕ → TCell G) : ℕ :=
  ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter fun i => Present T i ∧ (T i).new = true).card

lemma newCount_congr {m : ℕ} {T T' : ℕ → TCell G} (e : ∀ u < 2 ^ (m + 1), T u = T' u) :
    newCount m T = newCount m T' := by
  unfold newCount
  refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
  have hi' := (Finset.mem_Ico.1 hi).2
  rw [present_congr (t' := T') fun u hu =>
    e u ((hu.trans (Nat.div_le_self i 2)).trans_lt hi'), e i hi']

lemma depthSum_Ffun (h1 : 1 ≤ h) (j : ℕ) (T : ℕ → TCell G) :
    depthSum h j Ffun T = (newCount j T : 𝕜) := by
  have h2 : 1 < 2 ^ h := Nat.one_lt_two_pow (by omega)
  have e : ∀ v, (Ffun (stateAt h v T) : 𝕜) = if (T v).new = true then 1 else 0 := by
    intro v
    have : (stateAt h v T).tree 1 = { T v with step := 0 } :=
      (dite_eq_left h2).trans (subtree_root v T)
    rw [Ffun, this]
  rw [depthSum, newCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [e v]
  by_cases hp : Present T v <;> by_cases hn : (T v).new = true <;> simp [hp, hn]

lemma isBdd_Ffun : IsBdd (Ffun : TState G h → 𝕜) := by
  refine ⟨1, fun t => ?_⟩
  unfold Ffun
  split_ifs <;> simp

/-- The expected numbers of new visits, read off the process on states. -/
theorem TreeNewPiece_holds : TreeNewPiece := by
  intro G _ _ P δ hP 𝕜 _ s r p h h1 j
  rw [nu_iterate hP.1 hP.2.1 h1 j _ isBdd_Ffun]
  unfold newDepthMean
  congr 1
  funext a _
  congr 1
  funext b k
  have hc : ∀ T T' : ℕ → TCell G, (∀ u < 2 ^ (j + 1), T u = T' u) →
      (newCount j T : 𝕜) = newCount j T' := fun T T' e => by rw [newCount_congr e]
  change _ = visitsBack P s r p h (List.range' 2 (2 ^ (j + 1) - 2))
    (fun T => (newCount j T : 𝕜)) (rootTree b k)
  rw [visitsBack_eq, ← visitsW_drop hP.2.1 (n := j + 1) (n' := h + j) (by omega) (by omega) hc]
  congr 1
  funext T
  exact depthSum_Ffun h1 j T

end ArwLongrange.StageB
