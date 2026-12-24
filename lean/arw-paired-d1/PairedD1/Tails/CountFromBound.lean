/-
`CountFromBound`: `CountBound` of the common part (l.689-693) in the form `CountStat`.
-/
import PairedD1.Tails.TailWindow

open MeasureTheory ArwStacks ArwMonotonicity ArwDensity ArwHyper ArwThermodynamic.Sandpile
open scoped Classical

namespace ArwPaired

theorem CountFromBound_holds : CountFromBound := by
  intro lam hbits 𝓜 hlam count line b hb hb1
  obtain ⟨c, C, hc, hC, k, -, hk⟩ := count lam hlam b hb hb1
  refine ⟨c, C, hc, hC, k, fun n hn p hp t ht => ?_⟩
  rw [← line lam hbits n hn p hp]
  refine le_trans (le_of_eq ?_) (hk n hn t ht)
  have e : ∀ y : seg 1 n → Bool,
      countIn (seg 1 n) (seg 1 n) y = cnt (fun i => y (segSite n i)) := by
    intro y
    rw [TailWindow_countIn n n 1 le_rfl (by omega) y]
    congr 1
    funext i
    have h : (fun _ => 1 + (i.1 : ℤ) : Site 1) ∈ seg 1 n := (segSite n i).2
    unfold window
    rw [dite_eq_left h]
    rfl
  unfold tailS piFin
  refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
  rw [e y]
  rfl

end ArwPaired

#print axioms ArwPaired.CountFromBound_holds
