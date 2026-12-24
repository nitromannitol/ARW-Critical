/-
One instruction at one site (`emitW`): the counter, the number of active particles and the list of
retained jumps, and the toppling of one site stops when jumps come arbitrarily late (o.408-420).

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Cuts.Explo

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

lemma emit_cnt (κ : KEnvV (Torus d n) d) (y : Torus d n)
    (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) :
    (emitW tstep κ y q).1.2 = Function.update q.1.2 y (q.1.2 y + 1) := by
  unfold emitW
  dsimp only
  cases κ.1.2 y (q.1.2 y) <;> rfl

lemma emit_sleep (κ : KEnvV (Torus d n) d) (y : Torus d n)
    (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n))
    (h : κ.1.2 y (q.1.2 y) = none) :
    actives ((emitW tstep κ y q).1.1 y) ≤ actives (q.1.1 y)
      ∧ (emitW tstep κ y q).2 = q.2 := by
  unfold emitW
  dsimp only
  rw [h]
  refine ⟨?_, rfl⟩
  dsimp only [attempt]
  rw [Function.update_self]
  cases q.1.1 y with
  | none => exact le_rfl
  | some a =>
    obtain _ | _ | a := a
    · exact le_rfl
    · exact Nat.zero_le _
    · exact le_rfl

lemma emit_jump (κ : KEnvV (Torus d n) d) (y : Torus d n)
    (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) (e : Fin d × Bool)
    (h : κ.1.2 y (q.1.2 y) = some e) :
    actives ((emitW tstep κ y q).1.1 y) = actives (q.1.1 y) - 1
      ∧ (emitW tstep κ y q).2.length ≤ q.2.length + 1 := by
  unfold emitW
  dsimp only
  rw [h]
  dsimp only [leave]
  rw [Function.update_self]
  refine ⟨rfl, ?_⟩
  split_ifs
  · simp
  · exact Nat.le_succ _

private lemma emit_actives_le (κ : KEnvV (Torus d n) d) (y : Torus d n)
    (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) :
    actives ((emitW tstep κ y q).1.1 y) ≤ actives (q.1.1 y) := by
  cases h : κ.1.2 y (q.1.2 y) with
  | none => exact (emit_sleep κ y q h).1
  | some e =>
    rw [(emit_jump κ y q e h).1]
    exact Nat.sub_le _ _

lemma emit_iter (κ : KEnvV (Torus d n) d) (y : Torus d n)
    (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) (k : ℕ) :
    ((emitW tstep κ y)^[k] q).1.2 y = q.1.2 y + k
      ∧ actives (((emitW tstep κ y)^[k] q).1.1 y) ≤ actives (q.1.1 y) := by
  induction k with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_, (emit_actives_le κ y _).trans ih.2⟩
    rw [emit_cnt, Function.update_self, ih.1, add_assoc]

private lemma emit_stops_le (κ : KEnvV (Torus d n) d) (hJ : ExploJumps κ) (y : Torus d n) :
    ∀ (a : ℕ) (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)),
      actives (q.1.1 y) ≤ a → ∃ m, actives (((emitW tstep κ y)^[m] q).1.1 y) = 0 := by
  intro a
  induction a with
  | zero => exact fun q hq => ⟨0, Nat.le_zero.1 hq⟩
  | succ a ih =>
    intro q hq
    obtain ⟨j, hij, hj⟩ := hJ y (q.1.2 y)
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hj
    have h1 := emit_iter κ y q (j - q.1.2 y)
    have h2 := (emit_jump κ y ((emitW tstep κ y)^[j - q.1.2 y] q) e
      (by rw [h1.1, Nat.add_sub_cancel' hij]; exact he)).1
    obtain ⟨m, hm⟩ := ih ((emitW tstep κ y)^[j - q.1.2 y + 1] q) (by
      rw [Function.iterate_succ_apply', h2]
      have := h1.2
      omega)
    exact ⟨m + (j - q.1.2 y + 1), by rwa [Function.iterate_add_apply]⟩

/-- With jumps arbitrarily late the active particles of `y` all leave or fall asleep. -/
lemma emit_stops (κ : KEnvV (Torus d n) d) (hJ : ExploJumps κ) (y : Torus d n)
    (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) :
    ∃ m, actives (((emitW tstep κ y)^[m] q).1.1 y) = 0 :=
  emit_stops_le κ hJ y _ q le_rfl

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.emit_stops
