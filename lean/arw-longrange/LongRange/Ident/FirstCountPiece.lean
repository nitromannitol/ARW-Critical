/-
**The first tree and the number of kept jumps** (`FirstCountPiece` of `StageBStrong`).

Every accepted vertex of the first tree takes its own kept jump, so its vertices and its targets not
yet delivered are at most one more than the kept jumps. While at most `H` jumps are made, a number
which is tried has depth at most `H`: nothing is deferred, there is one tree, and the count is exact.
-/
import LongRange.Ident.DepthTreeBound
import LongRange.Forest.ForestBasicPiece
import LongRange.Tree.Heap
import LongRange.Tree.RealOps

namespace ArwLongrange
namespace Forest

open ArwMonotonicity ArwDensity StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ## Heap numbers and lists -/

/-- A vertex which is there has its whole way from the root there, at smaller numbers. -/
private lemma card_ancestors (T : ℕ → TCell G) {n i : ℕ} (hi : i < n) (hp : Present T i) :
    Nat.log2 i + 1 ≤ ((Finset.range n).filter (Present T)).card := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  have h0 : i ≠ 0 := Nat.one_le_iff_ne_zero.1 hp.1
  have hsub : (Finset.range (Nat.log2 i + 1)).image (fun j => i / 2 ^ j)
      ⊆ (Finset.range n).filter (Present T) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨(Nat.div_le_self _ _).trans_lt hi, StageB.present_div hp (by omega)⟩
  have key : ∀ a b, a < b → b ≤ Nat.log2 i → i / 2 ^ b < i / 2 ^ a := by
    intro a b hab hb
    have h1 : 1 ≤ i / 2 ^ a := by
      rw [Nat.one_le_div_iff (by positivity)]
      exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.log2_self_le h0)
    have e : i / 2 ^ b = i / 2 ^ a / 2 ^ (b - a) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hab.le]
    rw [e]
    exact Nat.div_lt_self h1 (Nat.one_lt_two_pow (by omega))
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  rw [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (key a b h (by omega)).ne'
  · exact h
  · exact absurd hab (key b a h (by omega)).ne

private lemma flatMap_range_update (f : ℕ → List G) {n i : ℕ} (hi : i < n) {z : G} {rest : List G}
    (h : f i = z :: rest) :
    ((List.range n).flatMap (Function.update f i rest)).length + 1
      = ((List.range n).flatMap f).length := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hin | rfl
    · rw [Function.update_of_ne (by omega : n ≠ i), ← ih hin]
      omega
    · have e : (List.range i).flatMap (Function.update f i rest) = (List.range i).flatMap f := by
        rw [List.flatMap_def, List.flatMap_def]
        congr 1
        refine List.map_congr_left fun j hj => Function.update_of_ne ?_ _ _
        exact (List.mem_range.1 hj).ne
      rw [e, Function.update_self, h, List.length_cons]
      omega

private lemma flatMap_range_succ (f : ℕ → List G) (n : ℕ) :
    (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have _ := ‹Fintype G›
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-! ## The process -/

/-- What is kept true of the first tree after the first step. -/
private def FirstInv (H : ℕ) (s : MStacks G) (σ : PState G) : Prop :=
  ∃ (e : Epoch G) (l : List (Epoch G)), allTrees σ = e :: l ∧
    (presentNow e).card + (if σ.done = [] then (curTodo σ).length else 0)
        ≤ 1 + keptOf s σ.log ∧
      (keptOf s σ.log ≤ H →
        l = [] ∧ σ.queue = [] ∧ σ.waiting = [] ∧
          (presentNow e).card + (curTodo σ).length = 1 + keptOf s σ.log)

private lemma step_done (H : ℕ) (s : MStacks G) (σ : PState G) :
    ∃ t, (step H s σ).done = σ.done ++ t := by
  have h0 : ∀ τ : PState G, τ.done = σ.done → ∃ t, τ.done = σ.done ++ t :=
    fun τ h => ⟨[], by rw [h, List.append_nil]⟩
  unfold step
  cases σ.cur with
  | some c =>
    dsimp only
    unfold treeStep
    split_ifs
    · exact ⟨[c], rfl⟩
    all_goals
      first
      | exact h0 _ rfl
      | split
        · exact h0 _ rfl
        · dsimp only
          split_ifs <;> exact h0 _ rfl
  | none =>
    dsimp only
    split
    · exact h0 _ rfl
    · split
      · exact h0 _ rfl
      · split_ifs <;> exact h0 _ rfl

private lemma kept_mono (hV : VisitCountBound) (H : ℕ) (s : MStacks G) (σ : PState G) :
    keptOf s σ.log ≤ keptOf s (step H s σ).log := by
  have h0 : ∀ τ : PState G, τ.log = σ.log → keptOf s σ.log ≤ keptOf s τ.log :=
    fun τ h => by rw [h]
  have h1 : ∀ (τ : PState G) (y : G), τ.log = (visitSite s σ y).1.log →
      keptOf s σ.log ≤ keptOf s τ.log := fun τ y h => by
    rw [h, (hV G s σ y).1]
    exact Nat.le_add_right _ _
  unfold step
  cases σ.cur with
  | some c =>
    dsimp only
    unfold treeStep
    split_ifs
    · exact h0 _ rfl
    all_goals
      first
      | exact h0 _ rfl
      | split
        · exact h0 _ rfl
        · dsimp only
          split_ifs
          · exact h0 _ rfl
          · exact h1 _ _ rfl
  | none =>
    dsimp only
    split
    · exact h1 _ _ rfl
    · split
      · exact h0 _ rfl
      · split_ifs
        · exact h0 _ rfl
        · exact h1 _ _ rfl

/-- The parent of a number which is tried still owes a target. -/
private lemma parent_owes {σ : PState G} {e : Epoch G} (hT : TodoOK σ) (hc : σ.cur = some e)
    (hm : 2 ≤ e.next) (hp : Present e.tree e.next) : e.todo (e.next / 2) ≠ [] := by
  have _ := ‹Fintype G›
  intro h0
  obtain ⟨hpar, hk⟩ := parent_of_present hm hp
  have h := (((hT.1 e hc).2 (e.next / 2) (by omega)).1 hpar)
  rw [h0, List.length_nil, Nat.zero_add] at h
  have hsub : (({2 * (e.next / 2), 2 * (e.next / 2) + 1} : Finset ℕ).filter
        fun c => c < e.next ∧ Present e.tree c)
      ⊆ (Finset.range (e.next % 2)).image (2 * (e.next / 2) + ·) := by
    intro c hcm
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hcm
    rw [Finset.mem_image]
    refine ⟨c - 2 * (e.next / 2), ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [h, Finset.card_range] at this
  omega

private lemma waiting_start (a : G → Bool) : (start a (Pi.single (0 : G) 1)).waiting = [0] := by
  refine List.perm_singleton.1 (List.perm_iff_count.2 fun y => ?_)
  simp only [start, List.count_flatMap, Function.comp_def, List.count_replicate, beq_iff_eq]
  rw [Finset.sum_map_toList, Finset.sum_ite_eq']
  rcases eq_or_ne y 0 with h | h
  · simp [h]
  · simp [h, Ne.symm h]

private lemma first_start (hV : VisitCountBound) (H : ℕ) (s : MStacks G) (a : G → Bool) :
    FirstInv H s (step H s (start a (Pi.single 0 1))) := by
  set σ₀ : PState G := start a (Pi.single 0 1) with h0
  have e : step H s σ₀ = rootStep s σ₀ 0 [] := by
    have hw : σ₀.waiting = [0] := waiting_start a
    have hc : σ₀.cur = none := rfl
    have hq : σ₀.queue = [] := rfl
    have hu : (0 : G) ∉ σ₀.used := Finset.notMem_empty _
    unfold step
    simp only [hc, hq, hw, ite_eq_right hu]
  rw [e]
  have hk0 : keptOf s σ₀.log = 0 := by simp [h0, start, keptOf, arrivals]
  have hk : keptOf s (rootStep s σ₀ 0 []).log = (visitSite s σ₀ 0).2.2.length := by
    have := (hV G s σ₀ 0).1
    rwa [hk0, Nat.zero_add] at this
  set T : ℕ → TCell G := Function.update (fun _ => blank) 1
    ⟨0, (visitSite s σ₀ 0).2.1, true, kidsOf (visitSite s σ₀ 0).2.2⟩ with hT
  have hpres : (Finset.range 2).filter (Present T) = {1} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h2, hp⟩
      have := hp.1
      omega
    · rintro rfl
      exact ⟨by omega, TreeVisits.present_one T⟩
  have htodo : (curTodo (rootStep s σ₀ 0 [])).length = (visitSite s σ₀ 0).2.2.length := by
    change ((List.range 2).flatMap
      (Function.update (fun _ => []) 1 (visitSite s σ₀ 0).2.2)).length = _
    simp [List.range_succ]
  refine ⟨_, [], rfl, ?_, fun _ => ⟨rfl, rfl, rfl, ?_⟩⟩
  · change ((Finset.range 2).filter (Present T)).card
      + (curTodo (rootStep s σ₀ 0 [])).length ≤ _
    rw [hpres, Finset.card_singleton, htodo, hk]
  · change ((Finset.range 2).filter (Present T)).card
      + (curTodo (rootStep s σ₀ 0 [])).length = _
    rw [hpres, Finset.card_singleton, htodo, hk]

private lemma first_step (hV : VisitCountBound) {H : ℕ} (_hH : 1 ≤ H) (s : MStacks G)
    (σ : PState G) (hG : GoodState H σ) (hT : TodoOK σ) (hT' : TodoOK (step H s σ))
    (h : FirstInv H s σ) : FirstInv H s (step H s σ) := by
  have hmono := kept_mono hV H s σ
  obtain ⟨e, l, hall, hle, hsmall⟩ := h
  rcases hd : σ.done with _ | ⟨d, ds⟩
  swap
  · have hed : e = d ∧ l = ds ++ σ.cur.toList := by
      rw [allTrees, hd, List.cons_append, List.cons.injEq] at hall
      exact ⟨hall.1.symm, hall.2.symm⟩
    by_cases hk : keptOf s σ.log ≤ H
    · obtain ⟨hl, hq, hw, -⟩ := hsmall hk
      have hc : σ.cur = none := by
        rw [hed.2] at hl
        cases hcur : σ.cur with
        | none => rfl
        | some c => simp [hcur] at hl
      have : step H s σ = σ := by
        unfold step
        simp only [hc, hq, hw]
      rw [this]
      exact ⟨e, l, hall, hle, hsmall⟩
    · obtain ⟨t, ht⟩ := step_done H s σ
      refine ⟨d, ds ++ t ++ (step H s σ).cur.toList, ?_, ?_, fun h => absurd (hmono.trans h) hk⟩
      · rw [allTrees, ht, hd]
        simp
      · rw [ite_eq_right (by rw [ht, hd]; simp), ← hed.1]
        rw [ite_eq_right (by rw [hd]; simp)] at hle
        omega
  · rw [ite_eq_left hd] at hle
    have hcur : σ.cur = some e ∧ l = [] := by
      rw [allTrees, hd, List.nil_append] at hall
      cases hc : σ.cur with
      | none => simp [hc] at hall
      | some c =>
        rw [hc, Option.toList_some, List.cons.injEq] at hall
        exact ⟨congrArg some hall.1, hall.2.symm⟩
    obtain ⟨hc, rfl⟩ := hcur
    have hgood := (hG.2.2.1 e (by rw [hall]; exact List.mem_cons_self))
    have hm : 2 ≤ e.next := hgood.1
    have hseen : e.seen = ∅ := by
      have := (hG.2.1 [] [] e (by rw [hall]; rfl)).2
      simpa [sitesOf] using this
    have htodo : curTodo σ = (List.range e.next).flatMap e.todo := by
      simp [curTodo, hc]
    have hstep : step H s σ = treeStep H s σ e := by
      unfold step
      simp only [hc]
    rw [hstep] at hmono hT' ⊢
    by_cases hb : numBound H (Fintype.card G) ≤ e.next
    · have E : treeStep H s σ e = { σ with cur := none, done := σ.done ++ [e] } := by
        simp only [treeStep, ite_eq_left hb]
      rw [E] at hT' ⊢
      have h0 : curTodo σ = [] := by
        rw [htodo, List.flatMap_eq_nil_iff]
        exact fun i _ => (hT'.2 e (by simp) i).1
      refine ⟨e, [], by simp [allTrees, hd], ?_, fun hk => ?_⟩
      · rw [ite_eq_right (by simp)]
        change (presentNow e).card + 0 ≤ 1 + keptOf s σ.log
        omega
      · obtain ⟨-, hq, hw, heq⟩ := hsmall hk
        rw [h0] at heq
        exact ⟨rfl, hq, hw, heq⟩
    by_cases hp : Present e.tree e.next
    swap
    · have E : treeStep H s σ e = { σ with cur := some { e with next := e.next + 1 } } := by
        simp only [treeStep, ite_eq_right hb, ite_eq_left hp]
      rw [E] at hmono ⊢
      have h1 : presentNow ({ e with next := e.next + 1 } : Epoch G) = presentNow e := by
        unfold presentNow
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hp]
      have h2 : curTodo ({ σ with cur := some { e with next := e.next + 1 } } : PState G)
          = curTodo σ := by
        rw [htodo]
        change (List.range (e.next + 1)).flatMap e.todo = _
        rw [flatMap_range_succ, (hT.1 e hc).1 e.next le_rfl, List.append_nil]
      refine ⟨_, [], by simp only [allTrees, hd]; rfl, ?_, fun hk => ?_⟩
      · rw [ite_eq_left (show σ.done = [] from hd), h1, h2]
        exact hle
      · rw [h1, h2]
        exact ⟨rfl, (hsmall hk).2⟩
    cases htd : e.todo (e.next / 2) with
    | nil => exact absurd htd (parent_owes hT hc hm hp)
    | cons z rest =>
      have hpar := (parent_of_present hm hp).1
      have hlen := flatMap_range_update e.todo (n := e.next) (i := e.next / 2) (by omega) htd
      rw [← htodo] at hlen
      by_cases hbl : Blocked H e.seen e.tree e.next (z - e.root)
      · set e' : Epoch G := { e with
          tree := dropKid e.tree e.next
          todo := Function.update e.todo (e.next / 2) rest
          blocked := e.blocked ++ [(e.next, e.tree, z - e.root - posOf e.tree (e.next / 2))] }
          with he'
        have E : treeStep H s σ e = { σ with queue := σ.queue ++ [z], cur := some e' } := by
          simp only [treeStep, ite_eq_right hb, ite_eq_right (not_not.2 hp), htd, ite_eq_left hbl, he']
        rw [E] at hmono ⊢
        have h1 : presentNow e' = presentNow e := by
          unfold presentNow
          exact Finset.filter_congr fun i hi =>
            present_dropKid hm hp (Finset.mem_range.1 hi)
        have h2 : (curTodo ({ σ with queue := σ.queue ++ [z], cur := some e' } : PState G)).length
            + 1 = (curTodo σ).length := hlen
        have hk : ¬ keptOf s σ.log ≤ H := by
          intro hk
          have heq := (hsmall hk).2.2.2
          have hanc := card_ancestors e.tree (n := e.next) (i := e.next / 2) (by omega) hpar
          change _ ≤ (presentNow e).card at hanc
          have hH2 : e.next / 2 < 2 ^ H :=
            Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
          have : e.next < 2 ^ (H + 1) := by
            rw [pow_succ]
            omega
          rw [hseen] at hbl
          exact not_blocked_of_lt this _ _ hbl
        refine ⟨e', [], by simp only [allTrees, hd]; rfl, ?_, fun h => absurd h hk⟩
        rw [ite_eq_left (show σ.done = [] from hd), h1]
        change _ ≤ 1 + keptOf s σ.log
        omega
      · set v := visitSite s σ z with hv
        set e' : Epoch G := { e with
          tree := Function.update e.tree e.next
            ⟨z - e.root - posOf e.tree (e.next / 2), v.2.1, decide (z ∉ σ.used), kidsOf v.2.2⟩
          todo := Function.update (Function.update e.todo (e.next / 2) rest) e.next v.2.2
          next := e.next + 1 } with he'
        have E : treeStep H s σ e = { v.1 with cur := some e' } := by
          simp only [treeStep, ite_eq_right hb, ite_eq_right (not_not.2 hp), htd, ite_eq_right hbl,
            he', hv]
        rw [E] at hmono ⊢
        have hk : keptOf s v.1.log = keptOf s σ.log + v.2.2.length := (hV G s σ z).1
        have h1 : (presentNow e').card = (presentNow e).card + 1 := by
          have : presentNow e' = insert e.next (presentNow e) := by
            unfold presentNow
            change (Finset.range (e.next + 1)).filter (Present e'.tree) = _
            have hu : ∀ i ≤ e.next, (Present e'.tree i ↔ Present e.tree i) := fun i hi =>
              TreeVisits.present_update _ _ (by omega)
            rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left ((hu _ le_rfl).2 hp)]
            congr 1
            exact Finset.filter_congr fun i hi => hu i (Finset.mem_range.1 hi).le
          rw [this, Finset.card_insert_of_notMem (by simp [presentNow])]
        have h2 : (curTodo ({ v.1 with cur := some e' } : PState G)).length + 1
            = (curTodo σ).length + v.2.2.length := by
          change ((List.range (e.next + 1)).flatMap e'.todo).length + 1 = _
          have e1 : (List.range e.next).flatMap e'.todo
              = (List.range e.next).flatMap (Function.update e.todo (e.next / 2) rest) := by
            rw [List.flatMap_def, List.flatMap_def]
            congr 1
            refine List.map_congr_left fun j hj => ?_
            exact Function.update_of_ne (List.mem_range.1 hj).ne _ _
          have e2 : e'.todo e.next = v.2.2 := Function.update_self _ _ _
          rw [flatMap_range_succ, List.length_append, e1, e2]
          omega
        have hdone : ({ v.1 with cur := some e' } : PState G).done = [] := hd
        have hall' : allTrees ({ v.1 with cur := some e' } : PState G) = [e'] := by
          change v.1.done ++ [e'] = [e']
          rw [show v.1.done = [] from hd, List.nil_append]
        refine ⟨e', [], hall', ?_, fun h => ?_⟩
        · rw [ite_eq_left hdone, h1]
          change _ ≤ 1 + keptOf s v.1.log
          omega
        · change keptOf s v.1.log ≤ H at h
          obtain ⟨-, hq, hw, heq⟩ := hsmall (show keptOf s σ.log ≤ H by omega)
          refine ⟨rfl, hq, hw, ?_⟩
          change _ = 1 + keptOf s v.1.log
          omega

theorem FirstCountPiece_holds : FirstCountPiece := by
  intro _ hGood hTodo hV G _ _ _ H s a hH n e l σ hall
  have hinv : ∀ m, FirstInv H s ((step H s)^[m + 1] (start a (Pi.single 0 1))) := by
    intro m
    induction m with
    | zero => exact first_start hV H s a
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine first_step hV hH s _ (hGood G H s a _ _) (hTodo G H s a _ _ hH) ?_ ih
      have := hTodo G H s a (Pi.single 0 1) (m + 1 + 1) hH
      rwa [Function.iterate_succ_apply'] at this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    refine ⟨n - 1, ?_⟩
    have : n ≠ 0 := by
      rintro rfl
      simp [σ, allTrees, start] at hall
    omega
  obtain ⟨e', l', hall', hle, hsmall⟩ := hinv m
  obtain ⟨rfl, rfl⟩ := List.cons.inj (hall'.symm.trans hall)
  refine ⟨le_trans (Nat.le_add_right _ _) hle, fun hk => ?_⟩
  obtain ⟨hl, hq, hw, heq⟩ := hsmall hk
  refine ⟨hl, hq, hw, heq, fun i hi => ?_⟩
  change i ∈ (Finset.range e'.next).filter (Present e'.tree) at hi
  rw [Finset.mem_filter, Finset.mem_range] at hi
  have h1 := card_ancestors e'.tree hi.1 hi.2
  change _ ≤ (presentNow e').card at h1
  have h2 : (presentNow e').card ≤ 1 + keptOf s σ.log := by
    change _ ≤ 1 + keptOf s ((step H s)^[m + 1] (start a (Pi.single 0 1))).log
    omega
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))

end Forest
end ArwLongrange
