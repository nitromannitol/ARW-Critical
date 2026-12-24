/-
The release from a state with used instructions is the release from the same state with counts
zero on the shifted instructions.
-/
import HighDimSeeded.Lower.Cuts.Interp

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

section
variable {V : Type} [DecidableEq V] {d : ℕ} (nxt : V → Fin d × Bool → V) (κ : KEnvV V d)
  (H : Set V) (m : V → ℕ) (a : V → Bool)

/-- The environment with the first `m x` instructions and coins at `x` removed. -/
private def shiftE : KEnvV V d :=
  ((a, fun x i => κ.1.2 x (m x + i)), fun x i => κ.2 x (m x + i))

/-- The state with the counts raised by `m`. -/
private def raise (q : (Conf V × (V → ℕ)) × List V) : (Conf V × (V → ℕ)) × List V :=
  ((q.1.1, fun x => m x + q.1.2 x), q.2)

private lemma emit_shift (y : V) :
    Function.Semiconj (raise m) (emitW nxt (shiftE κ m a) y) (emitW nxt κ y) := by
  intro q
  have hc : Function.update (fun x => m x + q.1.2 x) y (m y + q.1.2 y + 1)
      = fun x => m x + Function.update q.1.2 y (q.1.2 y + 1) x := by
    funext x
    by_cases h : x = y
    · subst h
      simp [add_assoc]
    · simp [h]
  unfold emitW raise shiftE
  dsimp only
  cases κ.1.2 y (m y + q.1.2 y) with
  | none => simp only [hc]
  | some e => simp only [hc]

private lemma local_shift (y : V) (s : Conf V × (V → ℕ)) :
    localW nxt κ H y (s.1, fun x => m x + s.2 x)
      = raise m (localW nxt (shiftE κ m a) H y s) := by
  classical
  have hit : ∀ k, (emitW nxt κ y)^[k] ((s.1, fun x => m x + s.2 x), [])
      = raise m ((emitW nxt (shiftE κ m a) y)^[k] (s, [])) := fun k =>
    ((emit_shift nxt κ m a y).iterate_right k (s, [])).symm
  have hP : ∀ k, (actives (((emitW nxt κ y)^[k] ((s.1, fun x => m x + s.2 x), [])).1.1 y)
      ≤ keepsW H y)
      = (actives (((emitW nxt (shiftE κ m a) y)^[k] (s, [])).1.1 y) ≤ keepsW H y) := by
    intro k
    rw [hit k]
    rfl
  unfold localW
  by_cases h : ∃ k, actives (((emitW nxt (shiftE κ m a) y)^[k] (s, [])).1.1 y) ≤ keepsW H y
  · have h' : ∃ k, actives (((emitW nxt κ y)^[k] ((s.1, fun x => m x + s.2 x), [])).1.1 y)
        ≤ keepsW H y := h.imp fun k hk => (hP k).mpr hk
    rw [dite_eq_left h, dite_eq_left h', Nat.find_congr' (hp := h') (hq := h) (hP _).to_iff]
    exact hit _
  · have h' : ¬ ∃ k, actives (((emitW nxt κ y)^[k] ((s.1, fun x => m x + s.2 x), [])).1.1 y)
        ≤ keepsW H y := fun ⟨k, hk⟩ => h ⟨k, (hP k).mp hk⟩
    rw [dite_eq_right h, dite_eq_right h']
    rfl

private lemma deliver_shift (y : V) :
    Function.Semiconj (raise m) (fun q => deliverW nxt (shiftE κ m a) H q y)
      (fun q => deliverW nxt κ H q y) := by
  intro q
  have h := local_shift nxt κ H m a y (Function.update q.1.1 y (arrive (q.1.1 y)), q.1.2)
  unfold deliverW
  dsimp only [raise] at h ⊢
  rw [h]

private lemma fold_shift (l : List V) : ∀ q : (Conf V × (V → ℕ)) × List V,
    l.foldl (deliverW nxt κ H) (raise m q)
      = raise m (l.foldl (deliverW nxt (shiftE κ m a) H) q) := by
  induction l with
  | nil => exact fun q => rfl
  | cons y l ih =>
    intro q
    simp only [List.foldl_cons]
    rw [show deliverW nxt κ H (raise m q) y = raise m (deliverW nxt (shiftE κ m a) H q y)
      from (deliver_shift nxt κ H m a y q).symm]
    exact ih _

end

theorem ShiftStmt_holds : ShiftStmt := by
  intro V _ d nxt κ H j st m a k
  change levelW nxt κ H j (st, m) k
    = raise m (levelW nxt (shiftE κ m a) H j (st, fun _ => 0) k)
  induction k with
  | zero =>
    have h := local_shift nxt κ H m a j (st, fun _ => 0)
    simpa only [levelW, Nat.add_zero] using h
  | succ k ih =>
    simp only [levelW]
    rw [ih]
    exact fold_shift nxt κ H m a _ (_, [])

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.ShiftStmt_holds
