/-
Before a site is processed, the deferred-arrival exploration does not depend on the first
instruction and retention there: a delivery reads only the variables of the site which it
topples, and a site which is toppled has been accepted.
-/
import HighDimSeeded.Lower.Cuts.Propag
import HighDimSeeded.Lower.Proofs.Shared.ExploInv

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- The delivery to `z` does not read the variables at another site. -/
private lemma unread_exploT (κ : KEnvV (Torus d n) d) (E : Exp d n) (y z : Torus d n)
    (h : z ≠ y) (i : Instr d) (b : Bool) :
    exploT (propSet κ y i b) E z = exploT κ E z := by
  have he : emitW tstep (propSet κ y i b) z = emitW tstep κ z := by
    funext q
    simp only [emitW, propSet, Function.update_of_ne h]
  unfold exploT localW
  rw [he]

/-- A used site stays used. -/
private lemma unread_used_step (κ : KEnvV (Torus d n) d) (H : ℕ) (E : Exp d n) (y : Torus d n)
    (h : E.used y) : (Exp.step κ H E).used y := by
  refine explo_step_cases κ H E (fun E' => E'.used y) ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _
    obtain ⟨v, hv⟩ := h
    exact ⟨v, List.mem_append_left _ hv⟩
  · intro _ _ _ _ _ _
    exact h
  · intro _ _ _ _ _
    exact h
  · intro _ _
    exact h
  · intro _ _ _
    exact h
  · intro _ _ _
    exact h

/-- One move is the same if `y` is not used after it. -/
private lemma unread_step (κ : KEnvV (Torus d n) d) (H : ℕ) (E : Exp d n) (I : ExploInv H E)
    (y : Torus d n) (i : Instr d) (b : Bool) (h : ¬ (Exp.step κ H E).used y) :
    Exp.step (propSet κ y i b) H E = Exp.step κ H E := by
  have hE : ¬ E.used y := fun hu => h (unread_used_step κ H E y hu)
  revert h
  unfold Exp.step
  split
  · rename_i z w rest hq
    dsimp only
    split_ifs with hf ha
    · intro h
      have hz : z ≠ y := by
        rintro rfl
        exact h ⟨w, List.mem_append_right _ (List.mem_singleton_self _)⟩
      have ht := unread_exploT κ E y z hz i b
      unfold exploT at ht
      rw [ht]
    · intro _
      rfl
    · intro _
      have hz : z ≠ y := by
        rintro rfl
        exact hE (I.used_late (by simpa using hf) (z, w) (by rw [hq]; exact List.mem_cons_self))
      have ht := unread_exploT κ E y z hz i b
      unfold exploT at ht
      rw [ht]
  · intro _
    rfl

theorem PropUnreadStmt_holds : PropUnreadStmt := by
  intro d n H κ α y i b N
  induction N with
  | zero => exact fun _ => rfl
  | succ N ih =>
    intro h
    have hs : propRun α H κ (N + 1) = Exp.step κ H (propRun α H κ N) :=
      Function.iterate_succ_apply' _ _ _
    have hs' : propRun α H (propSet κ y i b) (N + 1)
        = Exp.step (propSet κ y i b) H (propRun α H (propSet κ y i b) N) :=
      Function.iterate_succ_apply' _ _ _
    rw [hs] at h
    have hN : ¬ (propRun α H κ N).used y := fun hu => h (unread_used_step κ H _ y hu)
    have I : ExploInv H (propRun α H κ N) := exploInv_run κ H α N
    rw [hs, hs', ih hN]
    exact unread_step κ H _ I y i b h

#print axioms PropUnreadStmt_holds

end ArwHighDim.Seeded.Lower.LowerCut
