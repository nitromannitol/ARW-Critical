/-
Facts on lists of uses which hold for every choice of the instructions: the exact count of the
particles, the restart after a legal list, the odometer of a list which ends in a stable state, and
the passage to the instructions with the sleeps removed.
-/
import ArwDensity.Conservation
import ArwDensity.BoxOdo
import ArwDensity.ReachStep

open ArwMonotonicity ArwDensity

namespace ArwPoint

variable {d : ℕ}

/-! ### Elementary facts -/

lemma nbr_back (x : Site d) (p : Fin d × Bool) : nbr (nbr x p) (p.1, !p.2) = x := by
  obtain ⟨i, b⟩ := p
  funext j
  by_cases h : j = i
  · subst h
    cases b <;> simp [nbr]
  · simp [nbr, Function.update_of_ne h]

lemma jumpsOut_succ (ω : Stacks d) (x : Site d) (k : ℕ) :
    jumpsOut d ω x (k + 1) = jumpsOut d ω x k + if ω.2 x k ≠ none then 1 else 0 := by
  unfold jumpsOut
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

lemma legal_mem {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)} (hl : Legal d V ω l) :
    ∀ y ∈ l, y ∈ V := fun y hy => by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  exact (hl k hk).1

lemma odoV_eq_zero_of_notMem {V : Finset (Site d)} (ω : Stacks d) {x : Site d} (hx : x ∉ V) :
    odoV d V ω x = 0 := by
  refine le_antisymm (iSup₂_le fun l hl => ?_) zero_le
  rw [List.count_eq_zero.2 fun h => hx (legal_mem hl x h)]
  simp

/-- One use at an active site `a` changes the number of particles at `z` by the jump into `z`
minus the jump out of `z`. -/
lemma count_useInstr (a z : Site d) (ins : Instr d) (η : Site d → Option ℕ)
    (ha : 0 < actives (η a)) :
    count (useInstr d a ins η z) + (if z = a ∧ ins ≠ none then 1 else 0)
      = count (η z) + (if ∃ p, ins = some p ∧ nbr a p = z then 1 else 0) := by
  cases ins with
  | none =>
    by_cases h : z = a
    · subst h
      simp [useInstr, count_sleepTry]
    · simp [useInstr, Function.update_of_ne h]
  | some p =>
    have hne : nbr a p ≠ a := nbr_ne a p
    have hex : (∃ q, some p = some q ∧ nbr a q = z) ↔ nbr a p = z := by simp
    simp only [hex, ne_eq, reduceCtorEq, not_false_eq_true, and_true, useInstr]
    by_cases hz : z = nbr a p
    · subst hz
      rw [Function.update_self, Function.update_of_ne hne, count_arrive', ite_eq_right hne,
        ite_eq_left rfl, add_zero]
    · rw [Function.update_of_ne hz, ite_eq_right (Ne.symm hz), add_zero]
      by_cases h : z = a
      · subst h
        rw [Function.update_self, ite_eq_left rfl]
        cases hη : η z with
        | none => simp [hη, actives] at ha
        | some k =>
          simp only [hη, actives, Option.getD_some] at ha ⊢
          simp only [count]
          omega
      · rw [Function.update_of_ne h, ite_eq_right h, add_zero]

/-! ### The count of particles -/

/-- The number of particles at `x` plus the number of jumps out of `x` is the initial number plus
the number of jumps into `x`. -/
theorem count_add_jumpsOut (V : Finset (Site d)) (ω : Stacks d) (l : List (Site d))
    (hl : Legal d V ω l) (x : Site d) :
    count ((runList d ω l).1 x) + jumpsOut d ω x (l.count x)
      = ω.1 x + ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d ω y x (l.count y) := by
  induction l using List.reverseRecOn with
  | nil => simp [runList, jumpsOut, jumpsTo, count]
  | append_singleton l a ih =>
    rw [legal_snoc] at hl
    obtain ⟨hl, -, ha⟩ := hl
    have ih := ih hl
    have hs : (runList d ω (l ++ [a])).1 =
        useInstr d a (ω.2 a (l.count a)) (runList d ω l).1 := by
      rw [runList_snoc, toppleAt, runList_snd]
    have h1 := count_useInstr a x (ω.2 a (l.count a)) _ ha
    have e : ∀ y, jumpsTo d ω y x ((l ++ [a]).count y) = jumpsTo d ω y x (l.count y)
        + if y = a then (if ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p = x then 1 else 0)
          else 0 := by
      intro y
      rw [List.count_append, List.count_singleton]
      by_cases h : y = a
      · subst h
        simp [jumpsTo_succ]
      · simp [h, Ne.symm h]
    have hsum : ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d ω y x ((l ++ [a]).count y)
        = (∑ y ∈ Finset.univ.image (nbr x), jumpsTo d ω y x (l.count y))
          + if ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p = x then 1 else 0 := by
      simp_rw [e]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      congr 1
      by_cases h : ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p = x
      · have hmem : a ∈ Finset.univ.image (nbr x) := by
          obtain ⟨p, -, rfl⟩ := h
          exact Finset.mem_image.2 ⟨(p.1, !p.2), Finset.mem_univ _, nbr_back a p⟩
        rw [ite_eq_left hmem]
      · rw [ite_eq_right h, ite_self]
    have hout : jumpsOut d ω x ((l ++ [a]).count x) = jumpsOut d ω x (l.count x)
        + if x = a ∧ ω.2 a (l.count a) ≠ none then 1 else 0 := by
      rw [List.count_append, List.count_singleton]
      by_cases h : x = a
      · subst h
        simp [jumpsOut_succ]
      · simp [h, Ne.symm h]
    rw [hs, hsum, hout]
    omega

/-! ### Restart after a legal list -/

/-- On a finite network, the number of uses from `η` is that of a legal list plus the number from
the state which the list reaches, with the instructions which it has not used. -/
theorem modo_restart (V : Type) [Fintype V] [DecidableEq V] (s : MStacks V) (η : Conf V)
    (l : List V) (hl : MLegal s η l) (x : V) :
    modo s η x = modo (fun i k => s i (l.count i + k)) (mrun s η l).1 x + (l.count x : ℕ∞) := by
  induction l generalizing s η with
  | nil =>
    have e : (fun i k => s i (([] : List V).count i + k)) = s := by
      funext i k
      simp
    rw [e]
    simp [mrun]
  | cons a l ih =>
    rw [mlegal_cons] at hl
    obtain ⟨ha, hl⟩ := hl
    have e : (fun i k => shiftAt a s i (l.count i + k))
        = fun i k => s i ((a :: l).count i + k) := by
      funext i k
      rw [shiftAt_apply, List.count_cons]
      congr 1
      by_cases h : i = a
      · subst h
        simp
        omega
      · simp [h, Ne.symm h]
    have em : (mrun (shiftAt a s) (move a (s a 0) η) l).1 = (mrun s η (a :: l)).1 := by
      rw [mrun_cons]
    have ec : ((a :: l).count x : ℕ∞) = (l.count x : ℕ∞) + if x = a then 1 else 0 := by
      rw [List.count_cons]
      by_cases h : x = a
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [odoExchange_holds V s η a x ha, ih _ _ hl, e, em, ec, add_assoc]

/-- A legal list which ends in a stable state uses each site `modo` times. -/
theorem modo_eq_count (V : Type) [Fintype V] [DecidableEq V] (s : MStacks V) (η : Conf V)
    (l : List V) (hl : MLegal s η l) (hs : Stable (mrun s η l).1) (x : V) :
    modo s η x = (l.count x : ℕ∞) := by
  rw [modo_restart V s η l hl x, modo_eq_zero _ _ x hs, zero_add]

/-- On `ℤ^d`: a legal list after which no particle of `V` is active realizes the odometer. -/
theorem odoV_eq_count (V : Finset (Site d)) (ω : Stacks d) (l : List (Site d))
    (hl : Legal d V ω l) (hs : ∀ x ∈ V, actives ((runList d ω l).1 x) = 0) (x : Site d) :
    odoV d V ω x = (l.count x : ℕ∞) := by
  by_cases hx : x ∈ V
  · obtain ⟨l', rfl⟩ := exists_map_val V l (legal_mem hl)
    have hm := (legal_map_val V ω l').1 hl
    have hst : Stable (mrun (boxMoves V ω) (fun v : V => some (ω.1 v)) l').1 := fun w => by
      rw [← (runList_restrict V ω l').1 w]
      exact hs w w.2
    have h1 := boxOdo_holds d V ω ⟨x, hx⟩
    rw [modo_eq_count V _ _ l' hm hst] at h1
    rw [h1, count_map_val V ⟨x, hx⟩ l']
  · rw [odoV_eq_zero_of_notMem ω hx, List.count_eq_zero.2 fun h => hx (legal_mem hl x h)]
    rfl

/-- On `ℤ^d`: the odometer of `V` is that of a legal list plus the odometer from the state which
the list reaches, with the instructions which it has not used. -/
theorem odoV_restart (V : Finset (Site d)) (ω : Stacks d) (l : List (Site d)) (h : Site d → ℕ)
    (hl : Legal d V ω l) (hs : ∀ x ∈ V, (runList d ω l).1 x = some (h x)) (x : Site d) :
    odoV d V ω x
      = odoV d V (h, fun y k => ω.2 y (l.count y + k)) x + (l.count x : ℕ∞) := by
  by_cases hx : x ∈ V
  · obtain ⟨l', rfl⟩ := exists_map_val V l (legal_mem hl)
    have hm := (legal_map_val V ω l').1 hl
    have em : (mrun (boxMoves V ω) (fun v : V => some (ω.1 v)) l').1
        = fun v : V => some (h v) := by
      funext w
      rw [← (runList_restrict V ω l').1 w]
      exact hs w w.2
    have h1 := boxOdo_holds d V ω ⟨x, hx⟩
    have h2 := boxOdo_holds d V (h, fun y k => ω.2 y ((l'.map Subtype.val).count y + k)) ⟨x, hx⟩
    rw [modo_restart V _ _ l' hm, em] at h1
    rw [h1, h2]
    refine congrArg₂ (fun (s : MStacks V) (n : ℕ) =>
      modo s (fun v : V => some (h v)) (⟨x, hx⟩ : V) + (n : ℕ∞)) ?_
      (count_map_val V ⟨x, hx⟩ l').symm
    funext i k
    exact congrArg (fun n => moveOf V i (ω.2 i (n + k))) (count_map_val V i l').symm
  · rw [odoV_eq_zero_of_notMem ω hx, odoV_eq_zero_of_notMem _ hx,
      List.count_eq_zero.2 fun h => hx (legal_mem hl x h)]
    simp

/-- After a legal list which leaves no particle of `V` active, the final occupation is read on
the state of the list. -/
theorem finalOcc_eq_of_stable (V : Finset (Site d)) (ω : Stacks d) (l : List (Site d))
    (hl : Legal d V ω l) (hs : ∀ x ∈ V, actives ((runList d ω l).1 x) = 0) (x : Site d)
    (hx : x ∈ V) : finalOcc d V ω x = ((runList d ω l).1 x).isNone := by
  have e : (fun y => (odoV d V ω y).toNat) = fun y => l.count y := by
    funext y
    rw [odoV_eq_count V ω l hl hs y, ENat.toNat_natCast]
  have h1 := count_add_jumpsOut V ω l hl x
  have h2 : partCount d ω (fun y => l.count y) x = count ((runList d ω l).1 x) := by
    simp only [partCount]
    omega
  have h3 := hs x hx
  unfold finalOcc
  rw [e, h2]
  cases hη : (runList d ω l).1 x with
  | none => simp [count, hx]
  | some k =>
    rw [hη] at h3
    simp only [actives, Option.getD_some] at h3
    subst h3
    simp [count]

/-! ### Removing the sleeps -/

/-- The walk instructions: the jumps among the instructions of each site, in order. -/
noncomputable def thin (d : ℕ) [NeZero d] (ins : Site d → ℕ → Instr d) :
    Site d → ℕ → Fin d × Bool :=
  fun y k => (ins y (Nat.nth (fun j => ins y j ≠ none) k)).getD (0, true)

/-- A legal list, with its sleeps left out, is a legal list for the walk instructions. It uses
each site as often as the given list jumps from it, and it ends with the same numbers of
particles. -/
theorem drop_sleeps [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ)
    (ins : Site d → ℕ → Instr d) (l : List (Site d)) (hl : Legal d V (h, ins) l) :
    ∃ l', Legal d V (h, fun y k => some (thin d ins y k)) l' ∧
      (∀ x, l'.count x = jumpsOut d (h, ins) x (l.count x)) ∧
      ∀ x, (runList d (h, fun y k => some (thin d ins y k)) l').1 x
        = some (count ((runList d (h, ins) l).1 x)) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨[], legal_nil _ _, fun x => ?_, fun x => rfl⟩
    simp [jumpsOut]
  | append_singleton l a ih =>
    rw [legal_snoc] at hl
    obtain ⟨hl, haV, ha⟩ := hl
    obtain ⟨l', h1, h2, h3⟩ := ih hl
    have hs : (runList d (h, ins) (l ++ [a])).1 =
        useInstr d a (ins a (l.count a)) (runList d (h, ins) l).1 := by
      rw [runList_snoc, toppleAt, runList_snd]
    have hout : ∀ x, jumpsOut d (h, ins) x ((l ++ [a]).count x)
        = jumpsOut d (h, ins) x (l.count x)
          + if x = a ∧ ins a (l.count a) ≠ none then 1 else 0 := by
      intro x
      rw [List.count_append, List.count_singleton]
      by_cases hx : x = a
      · subst hx
        simp [jumpsOut_succ]
      · simp [hx, Ne.symm hx]
    have hcount : 0 < count ((runList d (h, ins) l).1 a) := by
      cases hη : (runList d (h, ins) l).1 a with
      | none => simp [count]
      | some k =>
        rw [hη] at ha
        exact ha
    have hc := count_useInstr a
    cases hins : ins a (l.count a) with
    | none =>
      refine ⟨l', h1, fun x => ?_, fun x => ?_⟩
      · rw [h2 x, hout x, hins]
        simp
      · have e := hc x none _ ha
        simp only [ne_eq, not_true_eq_false, and_false, ite_false, add_zero, reduceCtorEq,
          false_and, exists_false] at e
        rw [h3 x, hs, hins, e]
    | some p =>
      have hthin : thin d ins a (l'.count a) = p := by
        have e1 : l'.count a = Nat.count (fun j => ins a j ≠ none) (l.count a) := by
          rw [h2 a, Nat.count_eq_card_filter_range]
          rfl
        have e2 : Nat.nth (fun j => ins a j ≠ none) (l'.count a) = l.count a := by
          rw [e1]
          exact Nat.nth_count (p := fun j => ins a j ≠ none) (by simp [hins])
        rw [thin, e2, hins]
        rfl
      have hs' : (runList d (h, fun y k => some (thin d ins y k)) (l' ++ [a])).1
          = useInstr d a (some p)
              (runList d (h, fun y k => some (thin d ins y k)) l').1 := by
        rw [runList_snoc, toppleAt, runList_snd, ← hthin]
      refine ⟨l' ++ [a], ?_, fun x => ?_, fun x => ?_⟩
      · rw [legal_snoc]
        refine ⟨h1, haV, ?_⟩
        rw [h3 a]
        exact hcount
      · rw [List.count_append, List.count_singleton, hout x, hins, h2 x]
        by_cases hx : x = a
        · subst hx
          simp
        · simp [hx, Ne.symm hx]
      · rw [hs', hs, hins]
        have e3 : (runList d (h, fun y k => some (thin d ins y k)) l').1
            = fun z => some (count ((runList d (h, ins) l).1 z)) := funext h3
        rw [e3]
        have hne : nbr a p ≠ a := nbr_ne a p
        simp only [useInstr]
        by_cases hz : x = nbr a p
        · subst hz
          rw [Function.update_self, Function.update_self, Function.update_of_ne hne,
            Function.update_of_ne hne]
          rw [count_arrive']
          rfl
        · rw [Function.update_of_ne hz, Function.update_of_ne hz]
          by_cases hx : x = a
          · subst hx
            rw [Function.update_self, Function.update_self]
            cases hη : (runList d (h, ins) l).1 x with
            | none =>
              rw [hη] at ha
              simp [actives] at ha
            | some k => rfl
          · rw [Function.update_of_ne hx, Function.update_of_ne hx]

end ArwPoint
