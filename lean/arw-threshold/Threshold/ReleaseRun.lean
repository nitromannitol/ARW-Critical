import Threshold.ReleaseCut
import Threshold.WeakRunProof
import Threshold.LeastAction
import Threshold.BoxStable
import Threshold.RunFacts

/-!
The first unused letter at `v` after the run which topples `v` only with two particles.
-/

open ArwMonotonicity ArwDensity

namespace ArwThreshold

theorem ReleaseRun_holds : ReleaseRun := by
  intro hLA hBS d hd K ω v hG hv hvis
  obtain ⟨hone, hchosen, hfinal, -, -, hvisit, -⟩ := WeakRunPiece_holds
  have hL := hchosen hBS d hd K {v} ω hG
  have h1 : (runList ω (stabList (thr K {v}) ω)).1 v = some 1 :=
    (hvisit hLA hBS d hd K ω v hG hv).1 hvis
  set L := stabList (thr K {v}) ω with hLdef
  have hanti : ∀ x, thr K ∅ x ≤ thr K {v} x := by
    intro x
    unfold thr
    split_ifs <;> simp_all
  have hlegal : LegalFor (thr K ∅) ω (L ++ [v]) := by
    rw [legalFor_snoc]
    refine ⟨hL.1.anti hanti, ?_⟩
    rw [h1]
    simp [thr, hv, actives]
  constructor
  · intro hs
    have hstate : (runList ω (L ++ [v])).1
        = Function.update (runList ω L).1 v none := by
      rw [runList_snoc_fst, hs, useInstr, h1]
      rfl
    have hstable : StableFor (thr K ∅) ω (L ++ [v]) := by
      intro x
      rw [hstate]
      by_cases hx : x = v
      · subst hx
        simp [thr, hv, actives]
      · rw [Function.update_of_ne hx]
        refine lt_of_lt_of_le (hL.2 x) (le_of_eq ?_)
        simp [thr, hx]
    rw [(hfinal hLA d (thr K ∅) ω (hone d K ∅) _ hlegal hstable).1, hstate,
      Function.update_self]
  · intro p hp hout
    have hM := hchosen hBS d hd K ∅ ω hG
    have hle := (hLA d (thr K ∅) ω (hone d K ∅) _ _ hlegal hM.1 hM.2).1 v
    rw [List.count_append, List.count_singleton_self] at hle
    refine Finset.card_pos.2 ⟨L.count v, Finset.mem_filter.2 ⟨?_, p, hp, hout⟩⟩
    exact Finset.mem_range.2 hle

end ArwThreshold
