/-
`ReleaseSecond`: after the particle has come back, the run can be taken up to new heights.
-/
import Threshold.ReleaseSecondEvent

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

theorem ReleaseSecond_holds : ReleaseSecond := by
  intro hM hLA hBS d hd K v p hv hw
  have W := WeakRunPiece_holds
  refine ⟨releaseEvent K v p, release_event_meas hM hd K v p, fun g ω ω' h1 h2 =>
    ⟨release_event_read h1 h2, release_event_read h1.symm fun x j hj => (h2 x j hj).symm⟩,
    fun g g' ω _ h h' => release_event_unique hLA h h', fun ω hg hω => ?_, fun g ω hg hω => ?_⟩
  · obtain ⟨hvis, hlet, hback⟩ := hω
    obtain ⟨hL, hLs⟩ := W.2.1 hBS d hd K {v} ω hg
    set L := stabList (thr K {v}) ω with hLdef
    have h1 : (runList ω L).1 v = some 1 :=
      (W.2.2.2.2.2.1 hLA hBS d hd K ω v hg hv).1 hvis
    obtain ⟨k, hk⟩ := releaseSteps_of_back hback
    have hL0 := hL.anti (Weak.thr_empty_le K {v})
    obtain ⟨hP, -⟩ := release_back_run hv hw hL0 h1 hlet hk
    obtain ⟨m, hm, hmth, hmst⟩ := W.2.2.2.2.2.2.1 hLA hBS d hd K (thr K {v}) ω hg
      (Weak.thr_empty_le K {v}) _ hP
    exact ⟨fun x => (releasePre v p L k ++ m).count ↑x, L, k, m,
      ⟨hL, hLs, h1, hlet, hk, hm, hmth, hmst⟩, fun _ => rfl⟩
  obtain ⟨L, k, m, ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, hgx⟩ := hω
  obtain ⟨hf, hcnt⟩ := Weak.final_eq hLA (Weak.one_le_thr K {v}) a1 a2
  refine ⟨⟨?_, ?_, ?_⟩, fun hs => ?_⟩
  · exact (W.2.2.2.2.2.1 hLA hBS d hd K ω v hg hv).2 (by rw [hf]; exact a3)
  · rw [hcnt]; exact a4
  · rw [hf]
    simp only [hcnt]
    exact releaseBack_of_steps a5
  set M := releasePre v p L k ++ m with hMdef
  have hP := (release_back_run hv hw (a1.anti (Weak.thr_empty_le K {v})) a3 a4 a5).2
  have h2 : thr K {v} v = 2 := by simp [thr, hv]
  have h1 : thr K ∅ v = 1 := by simp [thr, hv]
  have hpos : 0 < actives ((runList ω M).1 v) :=
    release_keeps h2.ge a7 (by rw [hP]; simp [actives])
  have hlt : actives ((runList ω M).1 v) < 2 := by
    have := a8 v
    rw [h2] at this
    exact_mod_cast this
  have hM1 : (runList ω M).1 v = some 1 := by
    cases e : (runList ω M).1 v with
    | none => simp [e, actives] at hpos
    | some j =>
      rw [e] at hpos hlt
      change 0 < j at hpos
      change j < 2 at hlt
      congr 1
      omega
  have hgv : g ⟨v, hv⟩ = M.count v := (hgx ⟨v, hv⟩).symm
  rw [hgv] at hs
  have hl : LegalFor (thr K ∅) ω (M ++ [v]) :=
    (legalFor_snoc _ _ _ _).2 ⟨a6, by rw [hM1, h1]; simp [actives]⟩
  have hst : (runList ω (M ++ [v])).1 = Function.update (runList ω M).1 v none := by
    rw [runList_snoc_fst, hs]
    simp [useInstr, hM1, sleepTry]
  have hs' : StableFor (thr K ∅) ω (M ++ [v]) := by
    intro x
    rw [hst]
    rcases eq_or_ne x v with rfl | hx
    · rw [Function.update_self, h1]
      simp [actives]
    · have e : thr K ∅ x = thr K {v} x := by simp [thr, hx]
      rw [Function.update_of_ne hx, e]
      exact a8 x
  rw [(Weak.final_eq hLA (Weak.one_le_thr K ∅) hl hs').1, hst, Function.update_self]

end ArwThreshold
