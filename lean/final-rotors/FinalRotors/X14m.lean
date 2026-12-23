/-
Symmetry in final rotors, turning numbers on the medial lattice: a simple essential
medial walk has turning number zero and a simple medial walk of the plane turns once.

The medial lattice turned by an eighth is the square lattice: a simple medial walk for the period `q`
is a simple lattice walk for the period `(1+i) q`, with the same turns.
-/
import FinalRotors.X14b

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

namespace X14b

lemma Y_add (x v : Z2) (d : Fin 4) : Y (x + v) d = Y x d + ![v 0 - v 1, v 0 + v 1] := by
  funext i
  have two : i = 0 ∨ i = 1 := by omega
  rcases two with rfl | rfl <;>
    simp only [Y, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

lemma mulG_turned (q h : Z2) :
    mulG (mulG q ![1, 1]) h = ![mulG q h 0 - mulG q h 1, mulG q h 0 + mulG q h 1] := by
  funext i
  have two : i = 0 ∨ i = 1 := by omega
  rcases two with rfl | rfl <;>
    simp only [mulG, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- The turned walk, for any period `p` and winding `k` for which the translations fit. -/
def turned {q h : Z2} (w : MWalk q h) (hs : MSimple w) (p k : Z2)
    (hw : ∀ x d, Y (x + mulG q h) d = Y x d + mulG p k)
    (hz : ∀ (x : Z2) (d : Fin 4) (z : Z2), ∃ z', Y x d + mulG p z = Y (x + mulG q z') d) :
    TorusCycle p k where
  len := w.len
  pos := w.pos
  x n := Y (w.x n) (w.d n)
  d n := w.d n - 1
  next n := by rw [(Y_eq_iff _ _ _ _).2 (w.next n), Y_arc]
  dper n := by rw [w.dper]
  winding n := by rw [w.winding, w.dper, hw]
  simple n m hn hm := by
    rintro ⟨z, e⟩
    obtain ⟨z', e'⟩ := hz (w.x m) (w.d m) z
    rw [e', Y_eq_iff] at e
    refine hs n m hn hm ⟨z', ?_⟩
    rw [e]
    show 2 • (w.x m + mulG q z') + step (w.d m) = 2 • w.x m + step (w.d m) + 2 • mulG q z'
    rw [smul_add, add_right_comm]

lemma turned_turning {q h : Z2} (w : MWalk q h) (hs : MSimple w) (p k : Z2) (hw hz) :
    ∑ n ∈ Finset.range (turned w hs p k hw hz).len,
      turn ((turned w hs p k hw hz).d n) ((turned w hs p k hw hz).d (n + 1)) = w.turning := by
  have t : ∀ a b : Fin 4, turn (a - 1) (b - 1) = turn a b := by decide
  exact Finset.sum_congr rfl fun n _ => t _ _

end X14b

open X14b

theorem medialTurning_holds : medialTurning := by
  intro het hlt q h hq w hs
  constructor
  · intro hh
    have hp : mulG q ![1, 1] ≠ 0 := by
      intro e
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      simp only [mulG, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
        Pi.zero_apply] at e0 e1
      apply hq
      funext i
      have two : i = 0 ∨ i = 1 := by omega
      rcases two with rfl | rfl <;> simp only [Pi.zero_apply] <;> omega
    have hw : ∀ x d, Y (x + mulG q h) d = Y x d + mulG (mulG q ![1, 1]) h := fun x d => by
      rw [Y_add, mulG_turned]
    have hz : ∀ (x : Z2) (d : Fin 4) (z : Z2),
        ∃ z', Y x d + mulG (mulG q ![1, 1]) z = Y (x + mulG q z') d :=
      fun x d z => ⟨z, by rw [Y_add, mulG_turned]⟩
    rw [← turned_turning w hs _ _ hw hz]
    exact het _ h hp hh _
  · rintro rfl
    have m0 : mulG q 0 = 0 := X24a.mulG_zero q
    have m00 : ∀ z : Z2, mulG 0 z = 0 := fun z => by
      funext i
      have two : i = 0 ∨ i = 1 := by omega
      rcases two with rfl | rfl <;> simp [mulG]
    have hw : ∀ x d, Y (x + mulG q 0) d = Y x d + mulG 0 0 := fun x d => by
      rw [m0, m00, add_zero, add_zero]
    have hz : ∀ (x : Z2) (d : Fin 4) (z : Z2),
        ∃ z', Y x d + mulG 0 z = Y (x + mulG q z') d :=
      fun x d z => ⟨0, by rw [m0, m00, add_zero, add_zero]⟩
    rw [← turned_turning w hs _ _ hw hz]
    exact hlt _

end FinalRotors

#print axioms FinalRotors.medialTurning_holds
