/-
Two steps of the argument which disables sleep: one neighbour is switched from "sleeps kept" to
"sleeps deleted", and an event which does not read one initial bit is independent of it.
-/
import Threshold.DisableRuns

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ}

open Disable in
theorem DisableStep_holds : DisableStep := by
  intro hLA hBS hT d hd K v hv W w hw hwW ω hω
  obtain ⟨-, hstab, hfin, -, hunv, -, -, hread, -⟩ := WeakRunPiece_holds
  have hw' := hw
  classical
  rw [nbrsK, Finset.mem_filter] at hw'
  obtain ⟨hwK, hw0, p, hp⟩ := hw'
  have hwv : w ≠ v := hp ▸ Weak.nbr_ne v p
  have h1th : ∀ (H : Finset (Site d)) x, 1 ≤ thr K H x := fun H x => Weak.one_le_thr K H x
  have hw1 : thr K {v} w = 1 := by simp [thr, hwK, hwv]
  have hw2 : thr K {v, w} w = 2 := by simp [thr, hwK]
  have hne : ∀ x, x ≠ w → thr K {v, w} x = thr K {v} x := fun x hx => by simp [thr, hx]
  have hle : ∀ x, thr K {v} x ≤ thr K {v, w} x := by
    intro x
    rcases eq_or_ne x w with rfl | hx
    · rw [hw1, hw2]
      norm_num
    · rw [hne x hx]
  have hηg : Good (noSleep W ω) := good_noSleep W hω
  have hξg : Good (noSleep (insert w W) ω) := good_noSleep _ hω
  have hξη := noSleep_insert W w hwW ω
  -- a list stable for `thr K {v, w}` without an active particle at `w` is stable for `thr K {v}`
  have hstable : ∀ (ζ : Env d) (l : List (Site d)), StableFor (thr K {v, w}) ζ l →
      actives ((runList ζ l).1 w) = 0 → StableFor (thr K {v}) ζ l := by
    intro ζ l hs h0 x
    rcases eq_or_ne x w with rfl | hx
    · rw [h0, hw1]
      norm_num
    · rw [← hne x hx]
      exact hs x
  have hzero : ∀ (ζ : Env d) (l : List (Site d)), StableFor (thr K {v, w}) ζ l →
      (runList ζ l).1 w ≠ some 1 → actives ((runList ζ l).1 w) = 0 := by
    intro ζ l hs h1
    have h2 : actives ((runList ζ l).1 w) < 2 := by
      have := hs w
      rw [hw2] at this
      exact_mod_cast this
    rcases e : (runList ζ l).1 w with _ | _ | _ | k
    · rfl
    · rfl
    · exact absurd e h1
    · rw [e] at h2
      simp [actives] at h2
  constructor
  · intro h0
    set η := noSleep W ω with hη
    set ξ := noSleep (insert w W) ω with hξ
    obtain ⟨hml, hms⟩ := hstab hBS d hd K {v, w} ξ hξg
    set l := stabList (thr K {v, w}) ξ with hl
    have hfξ : final (thr K {v, w}) ξ = (runList ξ l).1 := rfl
    refine ⟨fun hvis => ?_, ?_, fun h1 => ?_, fun h1 => ?_⟩
    · obtain ⟨hvK, m, hm, hpos⟩ := (mem_visK_iff K η v).1 hvis
      obtain ⟨m', hm', hge, -⟩ := (hT d η hηg).2 {w} _ (h1th ∅) m hm
      rw [hξη] at hm' hge
      exact (mem_visK_iff K ξ v).2 ⟨hvK, m', hm', hpos.trans_le (hge v)⟩
    · obtain ⟨hm, hs⟩ := hstab hBS d hd K {v} η hηg
      set m := stabList (thr K {v}) η with hmdef
      have hfη : final (thr K {v}) η = (runList η m).1 := rfl
      obtain ⟨m', hm', -, heq⟩ := (hT d η hηg).2 {w} _ (h1th {v}) m hm
      rw [hξη] at hm' heq
      have e : (runList ξ m').1 = (runList η m).1 := by
        refine heq fun x hx => ?_
        rw [Finset.mem_singleton] at hx
        rw [hx, ← hfη, h0]
        simp
      have hs' : StableFor (thr K {v}) ξ m' := fun x => by
        rw [e]
        exact hs x
      rw [(hfin hLA d _ ξ (h1th {v}) m' hm' hs').1, e, hfη]
    · rw [hfξ] at h1
      intro hsleep
      rw [← hξη] at hml hms h1
      obtain ⟨l', h1l, h2l, h3l, h4l⟩ := lift_sleeps hηg hd hw2.ge hml
      have hηw : η.2 w = ω.2 w := funext fun j => ite_eq_right hwW
      have hcount : (stabList (thr K {v, w}) ξ).count w = l.count w := rfl
      have hnext : η.2 w (l'.count w) = none := by
        rw [h4l, hηw]
        unfold afterJump at hsleep
        rw [hcount] at hsleep
        split
        · next c0 => rwa [ite_eq_left c0] at hsleep
        · next c0 => rwa [ite_eq_right c0] at hsleep
      have h1l' : LegalFor (thr K {v}) η l' := Weak.legalFor_mono hle h1l
      have hat : (runList η l').1 w = some 1 := by rw [h2l]; exact h1
      have hlast : LegalFor (thr K {v}) η (l' ++ [w]) := by
        refine (Weak.legalFor_append_one _ _ _ _).2 ⟨h1l', ?_⟩
        rw [hat, hw1]
        simp [actives]
      have hstate : (runList η (l' ++ [w])).1
          = Function.update (runList η l').1 w none := by
        rw [Weak.state_append_one, hnext]
        show Function.update (runList η l').1 w (sleepTry ((runList η l').1 w)) = _
        rw [hat]
        rfl
      have hs : StableFor (thr K {v}) η (l' ++ [w]) := by
        intro x
        rw [hstate]
        rcases eq_or_ne x w with rfl | hx
        · rw [Function.update_self, hw1]
          simp [actives]
        · rw [Function.update_of_ne hx, h2l, ← hne x hx]
          exact hms x
      have := congrFun (hfin hLA d _ η (h1th {v}) _ hlast hs).1 w
      rw [h0, hstate, Function.update_self] at this
      exact Option.some_ne_none 0 this
    · rw [hfξ] at h1
      have ha0 := hzero ξ l hms h1
      obtain ⟨hc0, hinit⟩ := hunv d _ ξ l w hw2.ge hml ha0
      by_contra hb
      rw [Bool.not_eq_false] at hb
      have hsame : ∀ x j, j < l.count x → ξ.2 x j = η.2 x j := by
        intro x j hj
        have hx : x ≠ w := by
          rintro rfl
          omega
        rw [← hξη]
        exact ite_eq_right (by simpa using hx)
      obtain ⟨hrun, hleg⟩ := hread d ξ η l rfl hsame
      have hs : StableFor (thr K {v}) η l := by
        intro x
        rw [hrun]
        exact hstable ξ l hms ha0 x
      have := congrFun (hfin hLA d _ η (h1th {v}) l
        (Weak.legalFor_mono hle (hleg _ hml)) hs).1 w
      rw [h0, hrun, hinit] at this
      have hb' : ξ.1 w = true := hb
      simp [initState, hw0, hb'] at this
  · intro h0
    set ξ := noSleep (insert w W) ω with hξ
    set ξ0 := noSleep (insert w W) (Function.update ω.1 w false, ω.2) with hξ0
    have e0 : ξ0 = (Function.update ξ.1 w false, ξ.2) := rfl
    have eξ : (Function.update ξ.1 w (ξ.1 w), ξ.2) = ξ := by
      rw [Function.update_eq_self]
    have hξ0g : Good ξ0 := hξg
    obtain ⟨hml, hms⟩ := hstab hBS d hd K {v, w} ξ0 hξ0g
    set l := stabList (thr K {v, w}) ξ0 with hl
    have ha0 := hzero ξ0 l hms h0
    have hob := other_bit (ζ := ξ) (l := l) hw0 hw2.ge (ξ.1 w) (e0 ▸ hml) (e0 ▸ ha0)
    rw [eξ, ← e0] at hob
    obtain ⟨hleg, hstate⟩ := hob
    have haξ : actives ((runList ξ l).1 w) = 0 := by
      rw [hstate, Function.update_self]
      exact actives_initState hw0
    have hsξ : StableFor (thr K {v, w}) ξ l := by
      intro x
      rcases eq_or_ne x w with rfl | hx
      · rw [haξ, hw2]
        norm_num
      · rw [hstate, Function.update_of_ne hx]
        exact hms x
    refine ⟨fun hvis => ?_, fun x hx => ?_, ?_⟩
    · obtain ⟨hvK, m, hm, hpos⟩ := (mem_visK_iff K ξ0 v).1 hvis
      have hbits : ∀ x, ξ0.1 x = true → ξ.1 x = true := by
        intro x h
        rw [e0] at h
        rcases eq_or_ne x w with rfl | hx
        · simp at h
        · simpa [Function.update_of_ne hx] using h
      obtain ⟨hm', hge⟩ := (hT d ξ0 hξ0g).1 ξ.1 hbits _ (h1th ∅) m hm
      exact (mem_visK_iff K ξ v).2 ⟨hvK, m, hm', hpos.trans_le (hge v)⟩
    · have f1 := (hfin hLA d _ ξ (h1th {v}) l (Weak.legalFor_mono hle hleg)
        (hstable ξ l hsξ haξ)).1
      have f2 := (hfin hLA d _ ξ0 (h1th {v}) l (Weak.legalFor_mono hle hml)
        (hstable ξ0 l hms ha0)).1
      rw [f1, f2, hstate, Function.update_of_ne hx]
    · have f1 := (hfin hLA d _ ξ (h1th {v, w}) l hleg hsξ).1
      rw [f1]
      intro h
      rw [h] at haξ
      simp [actives] at haξ

theorem DisableBit_holds : DisableBit := by
  intro d lam ρ hd hlam hρ x E hE hinv
  have := SleeperMean.isProbabilityMeasure_coin ρ hρ
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (law d lam ρ) := by
    unfold law
    infer_instance
  have hS : MeasurableSet {ω : Env d | ω.1 x = true} :=
    measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_fst) measurable_const
  have htrue : Pr d lam ρ (E ∩ {ω | ω.1 x = true}) = ρ * Pr d lam ρ E := by
    unfold Pr Measure.real
    rw [SleeperMean.law_inter lam ρ hd hlam hρ x E hE hinv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hρ.1]
  have hsplit : Pr d lam ρ (E ∩ {ω | ω.1 x = true}) + Pr d lam ρ (E \ {ω | ω.1 x = true})
      = Pr d lam ρ E := measureReal_inter_add_sdiff (s := E) hS
  have hfalse : E ∩ {ω | ω.1 x = false} = E \ {ω | ω.1 x = true} := by
    ext ω
    simp
  rw [hfalse]
  linarith

end ArwThreshold
