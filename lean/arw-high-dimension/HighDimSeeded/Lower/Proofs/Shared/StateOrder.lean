/-
The order of the states of a site (empty, sleeper, then the numbers of active particles), and that
using an instruction at an active site preserves it.
-/
import ArwDensity.Defs

set_option autoImplicit false

open ArwMonotonicity ArwDensity

namespace ArwHighDim.Seeded.Lower

/-- The order of the states of a site: empty, sleeper, then the numbers of active particles. -/
def rank : Option ℕ → ℕ
  | none => 1
  | some 0 => 0
  | some (k + 1) => k + 2

lemma rank_actives {a b : Option ℕ} (h : rank a ≤ rank b) (ha : 0 < actives a) :
    ∃ j k, a = some (j + 1) ∧ b = some (k + 1) ∧ j ≤ k := by
  rcases a with _ | _ | j
  · simp [actives] at ha
  · simp [actives] at ha
  · rcases b with _ | _ | k
    · simp [rank] at h
    · simp [rank] at h
    · exact ⟨j, k, rfl, rfl, by simpa [rank] using h⟩

lemma rank_arrive {a b : Option ℕ} (h : rank a ≤ rank b) :
    rank (arrive a) ≤ rank (arrive b) := by
  rcases a with _ | _ | j <;> rcases b with _ | _ | k <;>
      (simp [rank, arrive] at h ⊢; all_goals omega)

lemma rank_sleep {a b : Option ℕ} (h : rank a ≤ rank b) :
    rank (sleepTry a) ≤ rank (sleepTry b) := by
  rcases a with _ | _ | _ | j <;> rcases b with _ | _ | _ | k <;>
    (simp [rank, sleepTry] at h ⊢; all_goals omega)

lemma rank_update {V : Type*} [DecidableEq V] {η η' : V → Option ℕ}
    (h : ∀ x, rank (η x) ≤ rank (η' x)) (y : V) {a b : Option ℕ} (hab : rank a ≤ rank b) (x : V) :
    rank (Function.update η y a x) ≤ rank (Function.update η' y b x) := by
  rcases eq_or_ne x y with rfl | hx
  · simpa using hab
  · simpa [hx] using h x

/-- `useInstr` at an active site is monotone. -/
lemma rank_use {d : ℕ} (x : Site d) (ins : Instr d) {η η' : Site d → Option ℕ}
    (h : ∀ y, rank (η y) ≤ rank (η' y)) (hx : 0 < actives (η x)) (y : Site d) :
    rank (useInstr d x ins η y) ≤ rank (useInstr d x ins η' y) := by
  obtain ⟨j, k, hj, hk, hjk⟩ := rank_actives (h x) hx
  cases ins with
  | none => exact rank_update h x (rank_sleep (h x)) y
  | some p =>
    have hdec : rank (some (actives (η x) - 1)) ≤ rank (some (actives (η' x) - 1)) := by
      rw [hj, hk]
      rcases j with _ | j <;> rcases k with _ | k <;> simp [actives, rank] <;> omega
    have h1 := rank_update h x hdec
    exact rank_update h1 (nbr x p) (rank_arrive (h1 (nbr x p))) y

end ArwHighDim.Seeded.Lower
