/-
One delivery of the deferred-arrival exploration (o.408-420). A delivery to `y` from a stable
state leaves at most two active particles there, and they use the instructions of `y` until none is
left, which happens because jump instructions come arbitrarily late. A toppling of the delayed state
is a legal toppling of the state in which the pending arrivals have been made: an active particle
behaves in the same way when more particles arrive at its site.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Proofs.Shared.EmitStops

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

private lemma deliver_arrive_some (k a : ℕ) : arrive^[k] (some a) = some (a + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

private lemma deliver_actives_le (k : ℕ) (o : Option ℕ) : actives o ≤ actives (arrive^[k] o) := by
  cases o with
  | none => exact Nat.zero_le _
  | some a =>
    rw [deliver_arrive_some]
    exact Nat.le_add_right a k

/-- A sleep attempt of an active particle commutes with further arrivals. -/
private lemma deliver_sleepTry_arrive (k : ℕ) (o : Option ℕ) (ho : actives o ≠ 0) :
    sleepTry (arrive^[k] o) = arrive^[k] (sleepTry o) := by
  obtain _ | a := o
  · exact absurd rfl ho
  obtain _ | _ | a := a
  · exact absurd rfl ho
  · cases k with
    | zero => rfl
    | succ k =>
      have h1 : sleepTry (some 1) = none := rfl
      have h2 : arrive none = some 2 := rfl
      rw [h1, deliver_arrive_some, Function.iterate_succ_apply, h2, deliver_arrive_some,
        show 1 + (k + 1) = k + 2 by omega, show 2 + k = k + 2 by omega]
      rfl
  · have h1 : sleepTry (some (a + 2)) = some (a + 2) := rfl
    rw [h1, deliver_arrive_some, show a + 2 + k = (a + k) + 2 by omega]
    rfl

private lemma deliver_run_snoc (α : Torus d n →₀ ℕ) (κ : KEnvV (Torus d n) d)
    (L : List (Torus d n)) (y : Torus d n) :
    runListK tstep α κ (L ++ [y]) = toppleK tstep κ (runListK tstep α κ L) y := by
  unfold runListK
  rw [List.foldl_append]
  rfl

private lemma deliver_legal_snoc (α : Torus d n →₀ ℕ) (κ : KEnvV (Torus d n) d)
    (L : List (Torus d n)) (y : Torus d n) (hL : LegalW tstep Set.univ ∅ α κ L)
    (hy : 0 < actives ((runListK tstep α κ L).1 y)) :
    LegalW tstep Set.univ ∅ α κ (L ++ [y]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
  · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
    exact hL k h
  · subst h
    simpa [keepsW] using hy

/-- One instruction of the delayed state is one toppling of the state with the arrivals made. -/
private lemma deliver_topple (κ : KEnvV (Torus d n) d) (c : Torus d n → ℕ) (y : Torus d n)
    (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n))
    (hq : actives (q.1.1 y) ≠ 0) :
    toppleK tstep κ (fun x => arrive^[c x + q.2.count x] (q.1.1 x), q.1.2) y
      = (fun x => arrive^[c x + (emitW tstep κ y q).2.count x] ((emitW tstep κ y q).1.1 x),
          (emitW tstep κ y q).1.2) := by
  unfold toppleK emitW useK
  dsimp only
  cases h : κ.1.2 y (q.1.2 y) with
  | none =>
    refine Prod.ext (funext fun x => ?_) rfl
    dsimp only [attempt]
    by_cases hx : x = y
    · subst hx
      rw [Function.update_self, Function.update_self]
      exact deliver_sleepTry_arrive _ _ hq
    · rw [Function.update_of_ne hx, Function.update_of_ne hx]
  | some e =>
    have hleave : Function.update (fun x => arrive^[c x + q.2.count x] (q.1.1 x)) y
          (some (actives (arrive^[c y + q.2.count y] (q.1.1 y)) - 1))
        = fun x => arrive^[c x + q.2.count x] (leave q.1.1 y x) := by
      funext x
      unfold leave
      by_cases hx : x = y
      · subst hx
        rw [Function.update_self, Function.update_self]
        cases ho : q.1.1 x with
        | none => exact absurd (by rw [ho]; rfl) hq
        | some a =>
          have ha : a ≠ 0 := fun h0 => hq (by rw [ho, h0]; rfl)
          rw [deliver_arrive_some, deliver_arrive_some]
          simp only [actives, Option.getD_some]
          congr 1
          omega
      · rw [Function.update_of_ne hx, Function.update_of_ne hx]
    refine Prod.ext ?_ rfl
    dsimp only
    rw [hleave]
    cases hk : κ.2 y (q.1.2 y) with
    | false => simp
    | true =>
      simp only [ite_true]
      funext x
      by_cases hx : x = tstep y e
      · subst hx
        rw [Function.update_self, List.count_append, List.count_singleton_self, ← add_assoc,
          Function.iterate_succ_apply']
      · rw [Function.update_of_ne hx, List.count_append,
          List.count_eq_zero_of_not_mem (show x ∉ [tstep y e] by simpa using hx), add_zero]

private lemma deliver_emit_off (κ : KEnvV (Torus d n) d) (y x : Torus d n) (hx : x ≠ y)
    (q : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n)) :
    (emitW tstep κ y q).1.1 x = q.1.1 x := by
  unfold emitW
  dsimp only
  cases κ.1.2 y (q.1.2 y) <;> exact Function.update_of_ne hx _ _

theorem ExploDeliverStmt_holds : ExploDeliverStmt := by
  intro d n κ hJ conf cnt y hconf t
  set q0 : (Conf (Torus d n) × (Torus d n → ℕ)) × List (Torus d n) :=
    ((Function.update conf y (arrive (conf y)), cnt), []) with hq0
  have hy0 : q0.1.1 y = arrive (conf y) := Function.update_self _ _ _
  have hpos : actives (q0.1.1 y) ≠ 0 ∧ actives (q0.1.1 y) ≤ 2 := by
    have h := hconf y
    rw [hy0]
    cases ho : conf y with
    | none => exact ⟨by decide, le_rfl⟩
    | some a =>
      rw [ho] at h
      have : a = 0 := h
      subst this
      exact ⟨by decide, by decide⟩
  have hex : ∃ m, actives (((emitW tstep κ y)^[m] q0).1.1 y) ≤ keepsW (∅ : Set (Torus d n)) y := by
    obtain ⟨m, hm⟩ := emit_stops κ hJ y q0
    exact ⟨m, hm ▸ Nat.zero_le _⟩
  classical
  have ht : t = (emitW tstep κ y)^[Nat.find hex] q0 := by
    show localW tstep κ ∅ y (Function.update conf y (arrive (conf y)), cnt) = _
    unfold localW
    exact dite_eq_left hex
  have hk0 : keepsW (∅ : Set (Torus d n)) y = 0 := by simp [keepsW]
  -- what holds along the topplings
  have inv : ∀ j ≤ Nat.find hex,
      let q := (emitW tstep κ y)^[j] q0
      (∀ x, x ≠ y → q.1.1 x = conf x ∧ q.1.2 x = cnt x) ∧
      q.2.length + actives (q.1.1 y) ≤ actives (q0.1.1 y) ∧
      ∀ (α : Torus d n →₀ ℕ) (c : Torus d n → ℕ),
        ExploGhost α κ (fun x => arrive^[c x + if x = y then 1 else 0] (conf x)) cnt →
        ExploGhost α κ (fun x => arrive^[c x + q.2.count x] (q.1.1 x)) q.1.2 := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun x hx => ⟨Function.update_of_ne hx _ _, rfl⟩, ?_, fun α c h => ?_⟩
      · simp [hq0]
      · have : (fun x => arrive^[c x + (q0.2).count x] (q0.1.1 x))
            = fun x => arrive^[c x + if x = y then 1 else 0] (conf x) := by
          funext x
          by_cases hx : x = y
          · subst hx
            simp only [hq0, List.count_nil, add_zero, Function.update_self, ite_true]
            rw [Function.iterate_succ_apply]
          · simp [hq0, hx]
        show ExploGhost α κ (fun x => arrive^[c x + (q0.2).count x] (q0.1.1 x)) cnt
        rw [this]
        exact h
    | succ j ih =>
      intro hj
      obtain ⟨hoff, hlen, hgh⟩ := ih (Nat.le_of_succ_le hj)
      have hact : actives (((emitW tstep κ y)^[j] q0).1.1 y) ≠ 0 := by
        have h := Nat.find_min hex (Nat.lt_of_succ_le hj)
        rw [hk0] at h
        omega
      simp only [Function.iterate_succ_apply']
      set q := (emitW tstep κ y)^[j] q0 with hq
      refine ⟨fun x hx => ?_, ?_, fun α c h => ?_⟩
      · rw [deliver_emit_off κ y x hx, emit_cnt, Function.update_of_ne hx]
        exact hoff x hx
      · cases he : κ.1.2 y (q.1.2 y) with
        | none =>
          have h := emit_sleep κ y q he
          rw [h.2]
          exact (Nat.add_le_add_left h.1 _).trans hlen
        | some e =>
          have h := emit_jump κ y q e he
          rw [h.1]
          have := h.2
          omega
      · obtain ⟨L, hL, hrun⟩ := hgh α c h
        refine ⟨L ++ [y], deliver_legal_snoc α κ L y hL ?_, ?_⟩
        · rw [hrun]
          exact (Nat.pos_of_ne_zero hact).trans_le (deliver_actives_le _ _)
        · rw [deliver_run_snoc, hrun]
          exact deliver_topple κ c y q hact
  obtain ⟨hoff, hlen, hgh⟩ := inv _ le_rfl
  have hstop : actives (((emitW tstep κ y)^[Nat.find hex] q0).1.1 y) = 0 := by
    exact Nat.le_zero.1 ((Nat.find_spec hex).trans_eq hk0)
  have hm0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hstop
    exact hpos.1 hstop
  rw [ht]
  refine ⟨fun x => ?_, ?_, fun x hx => (hoff x hx).2, ?_, hgh⟩
  · by_cases hx : x = y
    · subst hx
      exact hstop
    · rw [(hoff x hx).1]
      exact hconf x
  · rw [(emit_iter κ y q0 _).1]
    exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hm0)
  · exact (Nat.le_add_right _ _).trans (hlen.trans hpos.2)

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.ExploDeliverStmt_holds
