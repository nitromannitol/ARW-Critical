/-
What a later state of the process keeps of an earlier one. Shared by the parts of
`FarFirstPiece`. `VisitOfTodoBound` and `NewSiteBound` are proved in `StateVisit.lean`.
-/
import LongRange.StageBFarCut
import LongRange.Forest.State
import LongRange.Forest.GoodFactsPiece

namespace ArwLongrange
namespace Forest

open StageB TreeVisits ArwMonotonicity ArwDensity

/-- `e'` is a later form of the tree `e`: the same root and obstacles, every number below
`e.next` keeps its presence and its step, new mark and bit, and it has lost targets from the
front only. The number of children may go down. -/
def Keeps {G : Type} [AddCommGroup G] [DecidableEq G] (e e' : Epoch G) : Prop :=
  e'.root = e.root ∧ e'.seen = e.seen ∧ e.next ≤ e'.next ∧
    ∀ i < e.next, (Present e'.tree i ↔ Present e.tree i) ∧
      (e'.tree i).step = (e.tree i).step ∧ (e'.tree i).new = (e.tree i).new ∧
      (e'.tree i).bit = (e.tree i).bit ∧ e'.todo i <:+ e.todo i

/-- Positions and new vertices below `e.next` are kept. -/
def KeepPosBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (e e' : Epoch G), Keeps e e' →
    (∀ i < e.next, posOf e'.tree i = posOf e.tree i) ∧ newV e.next e'.tree = newV e.next e.tree

/-- **The trees of a state are prefixes of the trees of every later state**, at the same place in
the list; used sites stay used and finished trees are not changed. -/
def KeepBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ) (n m : ℕ), n ≤ m →
    (stateSeq H s a β n).used ⊆ (stateSeq H s a β m).used ∧
      (stateSeq H s a β n).done <+: (stateSeq H s a β m).done ∧
      ∀ (k : ℕ) (e : Epoch G), (allTrees (stateSeq H s a β n))[k]? = some e →
        ∃ e', (allTrees (stateSeq H s a β m))[k]? = some e' ∧ Keeps e e'

/-- **A target which is not delivered stays so or is used**, and it is used at the end. -/
def PendingBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ), 1 ≤ H →
    (∀ n m, n ≤ m → ∀ w ∈ curTodo (stateSeq H s a β n),
        w ∈ (stateSeq H s a β m).used ∨ w ∈ curTodo (stateSeq H s a β m)) ∧
      ∀ n₀, Done (stateSeq H s a β n₀) → ∀ n, ∀ w ∈ curTodo (stateSeq H s a β n),
        w ∈ (stateSeq H s a β n₀).used

/-- **Where an unused target is visited first**: in the same tree, at a child `j` of a vertex which
held it already, and not after the last child of the holder `p`. -/
def VisitOfTodoBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ) (n₀ : ℕ), 1 ≤ H → Done (stateSeq H s a β n₀) →
    ∀ (n : ℕ) (e : Epoch G) (p : ℕ) (w : G), (stateSeq H s a β n).cur = some e → p < e.next →
      w ∈ e.todo p → w ∉ (stateSeq H s a β n).used →
        ∃ e', (allTrees (stateSeq H s a β n₀))[(stateSeq H s a β n).done.length]? = some e' ∧
          ∃ j ∈ newV e'.next e'.tree, e.next ≤ j ∧ j ≤ 2 * p + 1 ∧ w ∈ e.todo (j / 2) ∧
            e'.root + posOf e'.tree j = w

/-- **A step adds the site `newSite` to the used sites**, and nothing else. -/
def StepUsedBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ) (n : ℕ),
    (stateSeq H s a β (n + 1)).used
      = (stateSeq H s a β n).used ∪ (newSite H (stateSeq H s a β n)).toFinset

/-- **The vertex of a new site**: the last one of the current tree after the step, with the targets
of the first visit. -/
def NewSiteBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ) (n : ℕ) (y : G), newSite H (stateSeq H s a β n) = some y →
    y ∉ (stateSeq H s a β n).used ∧
      ∃ e', (stateSeq H s a β (n + 1)).cur = some e' ∧
        (stateSeq H s a β (n + 1)).done = (stateSeq H s a β n).done ∧
        (∀ e, (stateSeq H s a β n).cur = some e → e'.next = e.next + 1) ∧
        ((stateSeq H s a β n).cur = none → e'.next = 2) ∧
        e'.next - 1 ∈ newV e'.next e'.tree ∧ e'.root + posOf e'.tree (e'.next - 1) = y ∧
        e'.todo (e'.next - 1) = (visitAt s y 0 (a y)).2.2.filterMap id

/-- **An unused site has not been toppled** and has its first bit. -/
def UnusedBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ) (n : ℕ) (y : G), y ∉ (stateSeq H s a β n).used →
    (stateSeq H s a β n).log.count y = 0 ∧ (stateSeq H s a β n).bit y = a y

/-! ## Proofs -/

section

variable {G : Type} [AddCommGroup G] [DecidableEq G]

lemma keeps_refl (e : Epoch G) : Keeps e e :=
  ⟨rfl, rfl, le_rfl, fun _ _ => ⟨Iff.rfl, rfl, rfl, rfl, List.suffix_refl _⟩⟩

lemma keeps_trans {e e' e'' : Epoch G} (h : Keeps e e') (h' : Keeps e' e'') :
    Keeps e e'' := by
  obtain ⟨r, t, n, c⟩ := h
  obtain ⟨r', t', n', c'⟩ := h'
  refine ⟨r'.trans r, t'.trans t, n.trans n', fun i hi => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := c i hi
  obtain ⟨b1, b2, b3, b4, b5⟩ := c' i (lt_of_lt_of_le hi n)
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

/-- The tree with one more number tried. -/
private lemma keeps_next (e : Epoch G) : Keeps e { e with next := e.next + 1 } :=
  ⟨rfl, rfl, Nat.le_succ _, fun _ _ => ⟨Iff.rfl, rfl, rfl, rfl, List.suffix_refl _⟩⟩

end

theorem KeepPosBound_holds : KeepPosBound := by
  intro G _ _ e e' h
  refine ⟨fun i hi => Finset.sum_congr rfl fun k _ =>
    (h.2.2.2 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hi)).2.1, ?_⟩
  refine Finset.filter_congr fun i hi => ?_
  obtain ⟨h1, -, h3, -⟩ := h.2.2.2 i (Finset.mem_range.1 hi)
  rw [h1, h3]

section

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {H : ℕ} {s : MStacks G}

/-- What `KeepBound` says of two states. -/
private def Later (σ τ : PState G) : Prop :=
  σ.used ⊆ τ.used ∧ σ.done <+: τ.done ∧
    ∀ (k : ℕ) (e : Epoch G), (allTrees σ)[k]? = some e →
      ∃ e', (allTrees τ)[k]? = some e' ∧ Keeps e e'

omit [Fintype G] in
private lemma later_same {σ τ : PState G} (hu : σ.used ⊆ τ.used) (hd : σ.done <+: τ.done)
    (h : allTrees τ = allTrees σ) : Later σ τ :=
  ⟨hu, hd, fun _ e he => ⟨e, by rwa [h], keeps_refl e⟩⟩

omit [Fintype G] in
private lemma later_cur {σ τ : PState G} {e e' : Epoch G} (hc : σ.cur = some e)
    (hc' : τ.cur = some e') (hd : τ.done = σ.done) (hu : σ.used ⊆ τ.used) (h : Keeps e e') :
    Later σ τ := by
  refine ⟨hu, by rw [hd], fun k f hf => ?_⟩
  simp only [allTrees, hc, hc', hd, Option.toList_some] at hf ⊢
  rcases lt_or_ge k σ.done.length with hk | hk
  · rw [List.getElem?_append_left hk] at hf ⊢
    exact ⟨f, hf, keeps_refl f⟩
  rw [List.getElem?_append_right hk] at hf ⊢
  rcases Nat.eq_zero_or_pos (k - σ.done.length) with h0 | h0
  · rw [h0] at hf ⊢
    obtain rfl : e = f := by simpa using hf
    exact ⟨e', rfl, h⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

private lemma later_step {σ : PState G} (hI : Inv H σ) : Later σ (step H s σ) := by
  unfold step
  split
  · rename_i e hc
    have h2 := (hI.1.2.2.1 e (by simp [allTrees, hc])).1
    unfold treeStep
    split_ifs with hnb hp
    · exact later_same (Finset.Subset.refl _) (List.prefix_append _ _) (by simp [allTrees, hc])
    swap
    · exact later_cur hc rfl rfl (Finset.Subset.refl _) (keeps_next e)
    split
    · exact later_cur hc rfl rfl (Finset.Subset.refl _) (keeps_next e)
    rename_i z rest htd
    have hsuf : ∀ i, Function.update e.todo (e.next / 2) rest i <:+ e.todo i := fun i => by
      rcases eq_or_ne i (e.next / 2) with h | h
      · rw [h, Function.update_self, htd]
        exact List.suffix_cons _ _
      · rw [Function.update_of_ne h]
    dsimp only
    split_ifs
    · refine later_cur hc rfl rfl (Finset.Subset.refl _) ⟨rfl, rfl, le_rfl, fun i hi => ?_⟩
      obtain ⟨h3, h4, h5⟩ := dropKid_same e.tree e.next i
      exact ⟨present_dropKid h2 hp hi, h3, h5, h4, hsuf i⟩
    · refine later_cur hc rfl rfl (Finset.subset_insert _ _)
        ⟨rfl, rfl, Nat.le_succ _, fun i hi => ?_⟩
      have hne : i ≠ e.next := hi.ne
      dsimp only
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact ⟨present_update _ _ (by omega), rfl, rfl, rfl, hsuf i⟩
  rename_i hc
  split
  · exact later_same (Finset.subset_insert _ _) (List.prefix_refl _) rfl
  split
  · exact later_same (Finset.Subset.refl _) (List.prefix_refl _) rfl
  split_ifs
  · exact later_same (Finset.Subset.refl _) (List.prefix_refl _) rfl
  refine ⟨Finset.subset_insert _ _, List.prefix_refl _, fun k f hf => ⟨f, ?_, keeps_refl f⟩⟩
  simp only [allTrees, hc, Option.toList_none, List.append_nil] at hf
  have hk := (List.getElem?_eq_some_iff.1 hf).1
  show (σ.done ++ _)[k]? = some f
  rwa [List.getElem?_append_left hk]

lemma stateSeq_succ (a : G → Bool) (β : G → ℕ) (n : ℕ) :
    stateSeq H s a β (n + 1) = step H s (stateSeq H s a β n) :=
  Function.iterate_succ_apply' _ _ _

lemma inv_seq (a : G → Bool) (β : G → ℕ) (n : ℕ) : Inv H (stateSeq H s a β n) :=
  inv_iterate H s a β n

/-- Nothing changes after the end. -/
lemma stateSeq_done {a : G → Bool} {β : G → ℕ} {n n₀ : ℕ}
    (hD : Done (stateSeq H s a β n₀)) (h : n₀ ≤ n) :
    stateSeq H s a β n = stateSeq H s a β n₀ := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rw [stateSeq_succ, ih]
    obtain ⟨h1, h2, h3⟩ := hD
    unfold step
    rw [Option.isNone_iff_eq_none.1 h1, h2, h3]

end

theorem KeepBound_holds : KeepBound := by
  intro G _ _ _ H s a β n m hnm
  show Later (stateSeq H s a β n) (stateSeq H s a β m)
  induction m, hnm using Nat.le_induction with
  | base => exact later_same (Finset.Subset.refl _) (List.prefix_refl _) rfl
  | succ m _ ih =>
    have h := later_step (s := s) (inv_seq (H := H) (s := s) a β m)
    rw [← stateSeq_succ] at h
    refine ⟨ih.1.trans h.1, ih.2.1.trans h.2.1, fun k e he => ?_⟩
    obtain ⟨e', he', k1⟩ := ih.2.2 k e he
    obtain ⟨e'', he'', k2⟩ := h.2.2 k e' he'
    exact ⟨e'', he'', keeps_trans k1 k2⟩

section

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {H : ℕ} {s : MStacks G}

/-- A blocked target is at a used site. -/
lemma blocked_used {σ : PState G} {e : Epoch G} (hI : Inv H σ) (hc : σ.cur = some e)
    (hnb : ¬ numBound H (Fintype.card G) ≤ e.next) (hp : Present e.tree e.next) {z : G}
    {rest : List G} (htd : e.todo (e.next / 2) = z :: rest)
    (hb : Blocked H e.seen e.tree e.next (z - e.root)) : z ∈ σ.used := by
  classical
  have h := (treeStep_inv (s := fun _ _ => none) hI hc).1.2.2.2.2 z
  unfold treeStep at h
  rw [ite_eq_right hnb, ite_eq_right (not_not.2 hp)] at h
  simp only [htd] at h
  rw [ite_eq_left hb] at h
  exact h (by simp)

private lemma pending_step (hH : 1 ≤ H) {σ : PState G} (hI : Inv H σ) {w : G}
    (hw : w ∈ curTodo σ) : w ∈ (step H s σ).used ∨ w ∈ curTodo (step H s σ) := by
  cases hc : σ.cur with
  | none => simp [curTodo, hc] at hw
  | some e =>
    simp only [curTodo, hc, Option.elim_some, List.mem_flatMap, List.mem_range] at hw
    obtain ⟨i, hi, hwi⟩ := hw
    have mem : ∀ (τ : PState G) (e' : Epoch G), τ.cur = some e' → i < e'.next →
        w ∈ e'.todo i → w ∈ curTodo τ := fun τ e' h1 h2 h3 => by
      simp only [curTodo, h1, Option.elim_some, List.mem_flatMap, List.mem_range]
      exact ⟨i, h2, h3⟩
    have hmem : e ∈ allTrees σ := by simp [allTrees, hc]
    obtain ⟨-, hle, hg⟩ := hI.1.2.2.1 e hmem
    have hstep : step H s σ = treeStep H s σ e := by
      unfold step
      rw [hc]
    rw [hstep]
    unfold treeStep
    split_ifs with hnb hp
    · have := (closed_ok GoodFactsPiece_holds hH (zero_notMem_seen hI.1 hmem) hg
        (le_antisymm hle hnb) (hI.2 e hc) i).1
      rw [this] at hwi
      cases hwi
    swap
    · exact Or.inr (mem _ _ rfl (Nat.lt_succ_of_lt hi) hwi)
    split
    · exact Or.inr (mem _ _ rfl (Nat.lt_succ_of_lt hi) hwi)
    rename_i z rest htd
    have hkeep : w = z ∨ w ∈ Function.update e.todo (e.next / 2) rest i := by
      rcases eq_or_ne i (e.next / 2) with h | h
      · rw [h, Function.update_self]
        rw [h, htd] at hwi
        exact List.mem_cons.1 hwi
      · rw [Function.update_of_ne h]
        exact Or.inr hwi
    dsimp only
    split_ifs with hb
    · rcases hkeep with rfl | h
      · exact Or.inl (blocked_used hI hc hnb hp htd hb)
      · exact Or.inr (mem _ _ rfl hi h)
    · rcases hkeep with rfl | h
      · exact Or.inl (Finset.mem_insert_self _ _)
      · refine Or.inr (mem _ _ rfl (Nat.lt_succ_of_lt hi) ?_)
        dsimp only
        rwa [Function.update_of_ne hi.ne]

end

theorem PendingBound_holds : PendingBound := by
  intro G _ _ _ H s a β hH
  have h1 : ∀ n m, n ≤ m → ∀ w ∈ curTodo (stateSeq H s a β n),
      w ∈ (stateSeq H s a β m).used ∨ w ∈ curTodo (stateSeq H s a β m) := by
    intro n m hnm w hw
    induction m, hnm using Nat.le_induction with
    | base => exact Or.inr hw
    | succ m _ ih =>
      rcases ih with h | h
      · exact Or.inl ((KeepBound_holds G H s a β m (m + 1) (Nat.le_succ m)).1 h)
      · rw [stateSeq_succ]
        exact pending_step hH (inv_seq a β m) h
  refine ⟨h1, fun n₀ hD n w hw => ?_⟩
  have h0 : curTodo (stateSeq H s a β n₀) = [] := by
    simp [curTodo, Option.isNone_iff_eq_none.1 hD.1]
  rcases le_total n n₀ with h | h
  · rcases h1 n n₀ h w hw with h' | h'
    · exact h'
    · rw [h0] at h'
      cases h'
  · rw [stateSeq_done hD h, h0] at hw
    cases hw

theorem StepUsedBound_holds : StepUsedBound := by
  intro G _ _ _ H s a β n
  have hI : Inv H (stateSeq H s a β n) := inv_seq a β n
  rw [stateSeq_succ]
  generalize stateSeq H s a β n = σ at hI ⊢
  cases hc : σ.cur with
  | some e =>
    simp only [step, newSite, hc, treeStep]
    by_cases hnb : numBound H (Fintype.card G) ≤ e.next
    · simp [hnb]
    by_cases hp : Present e.tree e.next
    swap
    · simp [hnb, hp]
    cases htd : e.todo (e.next / 2) with
    | nil => simp [hnb, hp]
    | cons z rest =>
      by_cases hb : Blocked H e.seen e.tree e.next (z - e.root)
      · simp [hnb, hp, hb]
      by_cases hz : z ∈ σ.used
      · simp [hnb, hp, hb, hz, visitSite]
      · simp [hnb, hp, hb, hz, visitSite, Finset.union_comm _ {z}]
  | none =>
    cases hq : σ.queue with
    | cons y q =>
      have hy : y ∈ σ.used := hI.1.2.2.2.2 y (by rw [hq]; exact List.mem_cons_self)
      simp [step, newSite, hc, hq, queueStep, visitSite, hy]
    | nil =>
      cases hw : σ.waiting with
      | nil => simp [step, newSite, hc, hq, hw]
      | cons x w =>
        by_cases hx : x ∈ σ.used
        · simp [step, newSite, hc, hq, hw, hx]
        · simp [step, newSite, hc, hq, hw, hx, rootStep, visitSite, Finset.union_comm _ {x}]

section

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {H : ℕ} {s : MStacks G}

omit [AddCommGroup G] [Fintype G] in
private lemma visit_unused (σ : PState G) (z y : G) (h : y ∉ (visitSite s σ z).1.used) :
    y ∉ σ.used ∧ (visitSite s σ z).1.log.count y = σ.log.count y ∧
      (visitSite s σ z).1.bit y = σ.bit y := by
  obtain ⟨hyz, hy⟩ : y ≠ z ∧ y ∉ σ.used := by
    simpa [visitSite, not_or] using h
  refine ⟨hy, ?_, Function.update_of_ne hyz _ _⟩
  simp [visitSite, List.count_replicate, Ne.symm hyz]

private lemma step_unused (σ : PState G) (y : G) (h : y ∉ (step H s σ).used) :
    y ∉ σ.used ∧ (step H s σ).log.count y = σ.log.count y ∧ (step H s σ).bit y = σ.bit y := by
  revert h
  unfold step
  split
  · unfold treeStep
    split_ifs
    · exact fun h => ⟨h, rfl, rfl⟩
    swap
    · exact fun h => ⟨h, rfl, rfl⟩
    split
    · exact fun h => ⟨h, rfl, rfl⟩
    dsimp only
    split_ifs
    · exact fun h => ⟨h, rfl, rfl⟩
    · exact visit_unused σ _ y
  split
  · exact visit_unused σ _ y
  split
  · exact fun h => ⟨h, rfl, rfl⟩
  split_ifs
  · exact fun h => ⟨h, rfl, rfl⟩
  · exact visit_unused σ _ y

end

theorem UnusedBound_holds : UnusedBound := by
  intro G _ _ _ H s a β n y
  induction n with
  | zero => exact fun _ => ⟨rfl, rfl⟩
  | succ n ih =>
    rw [stateSeq_succ]
    intro h
    obtain ⟨h1, h2, h3⟩ := step_unused _ y h
    exact ⟨h2.trans (ih h1).1, h3.trans (ih h1).2⟩

end Forest
end ArwLongrange
