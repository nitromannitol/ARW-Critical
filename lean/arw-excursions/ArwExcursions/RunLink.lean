/-
The run and the lists of topplings (l.116-126 of the text): the sites of the first `k` steps of a run which topples
only active sites form a legal list, and the run is the run of that list.
-/
import ArwExcursions.Root

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint
open scoped Topology NNReal ENNReal

namespace ArwExcursions

theorem runLink_holds : RunLinkStatement := by
  intro d α pick next a0 conf eta0 h0 hact hstep ins k
  have main : ∃ l : List (Site d), l.length ≤ k ∧
      (pick (runState d pick next a0 ins k).1 ≠ none → l.length = k) ∧
      (∀ V : Finset (Site d), (∀ x ∈ l, x ∈ V) → Legal d V (eta0, ins) l) ∧
      runList d (eta0, ins) l
        = (conf (runState d pick next a0 ins k).1, (runState d pick next a0 ins k).2) := by
    induction k with
    | zero =>
      refine ⟨[], le_rfl, fun _ => rfl, fun V _ k hk => by simp at hk, ?_⟩
      simp [runList, runState, h0]
    | succ k ih =>
      obtain ⟨l, h1, h2, h3, h4⟩ := ih
      rcases hp : pick (runState d pick next a0 ins k).1 with _ | x
      · have e : runState d pick next a0 ins (k + 1) = runState d pick next a0 ins k := by
          simp only [runState, hp]
        rw [e]
        exact ⟨l, h1.trans (Nat.le_succ k), fun h => absurd hp h, h3, h4⟩
      · have e : runState d pick next a0 ins (k + 1)
            = (next (runState d pick next a0 ins k).1 (ins x ((runState d pick next a0 ins k).2 x)),
              Function.update (runState d pick next a0 ins k).2 x ((runState d pick next a0 ins k).2 x + 1)) := by
          simp only [runState, hp]
        have hl : l.length = k := h2 (by rw [hp]; simp)
        refine ⟨l ++ [x], by simp [hl], fun _ => by simp [hl], fun V hV => ?_, ?_⟩
        · rw [legal_snoc]
          refine ⟨h3 V fun y hy => hV y (List.mem_append_left _ hy), hV x (by simp), ?_⟩
          rw [h4]
          exact hact _ _ hp
        · rw [e, runList_snoc, h4]
          simp only [toppleAt]
          rw [hstep _ _ _ hp]
  obtain ⟨l, h1, h2, h3, h4⟩ := main
  refine ⟨l, h1, h2, h3, h4, fun hterm hp x => ?_⟩
  rw [h4]
  exact hterm _ hp x

end ArwExcursions
