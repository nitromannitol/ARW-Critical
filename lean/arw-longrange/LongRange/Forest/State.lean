/-
What the state of the forest process keeps true: the used sites are the sites of the trees, the
trees have disjoint sites and are `Good`, no target of a jump is lost, and each used site has
exactly one new vertex.
-/
import LongRange.StageBLink
import LongRange.Forest.ForestBasicPiece

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace Forest

open StageB TreeVisits

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-! ## The records after one number -/

lemma posOf_parent (t : ℕ → TCell G) {m : ℕ} (hm : 2 ≤ m) :
    posOf t m = posOf t (m / 2) + (t m).step := by
  have _ := ‹DecidableEq G›
  have h := posOf_child t (v := m / 2) (c := m % 2) (by omega) (by omega)
  rwa [Nat.div_add_mod] at h

/-- After a deferred jump the parent of the number has one child less, the others are unchanged. -/
lemma dropKid_kids {T : ℕ → TCell G} {m : ℕ} (hm : 2 ≤ m) (hp : Present T m) (i : ℕ) :
    ((dropKid T m i).kids : ℕ) = ((T i).kids : ℕ) - if i = m / 2 then 1 else 0 := by
  rcases eq_or_ne i (m / 2) with h | h
  · rw [ite_eq_left h, h, kids_dropKid hm hp]
  · rw [ite_eq_right h, Nat.sub_zero]
    exact congrArg (fun c : TCell G => (c.kids : ℕ)) (Function.update_of_ne h _ _)

/-! ## The sites of the trees -/

lemma sitesOf_cons (e : Epoch G) (l : List (Epoch G)) :
    sitesOf (e :: l) = treeSites e ∪ sitesOf l := rfl

lemma sitesOf_append (l l' : List (Epoch G)) : sitesOf (l ++ l') = sitesOf l ∪ sitesOf l' := by
  induction l with
  | nil => simp [sitesOf]
  | cons e l ih => rw [List.cons_append, sitesOf_cons, sitesOf_cons, ih, Finset.union_assoc]

lemma sitesOf_concat (l : List (Epoch G)) (e : Epoch G) :
    sitesOf (l ++ [e]) = sitesOf l ∪ treeSites e := by
  rw [sitesOf_append]
  simp [sitesOf]

lemma mem_treeSites {e : Epoch G} {y : G} :
    y ∈ treeSites e ↔ ∃ i < e.next, Present e.tree i ∧ e.root + posOf e.tree i = y := by
  simp [treeSites, and_assoc]

/-- Each tree has an unused root and sees the sites of the trees before it. -/
def Roots (l : List (Epoch G)) : Prop :=
  ∀ (l₁ l₂ : List (Epoch G)) (e : Epoch G), l = l₁ ++ e :: l₂ →
    e.root ∉ sitesOf l₁ ∧ e.seen = (sitesOf l₁).image (· - e.root)

lemma roots_concat {l : List (Epoch G)} {e : Epoch G} :
    Roots (l ++ [e]) ↔
      Roots l ∧ e.root ∉ sitesOf l ∧ e.seen = (sitesOf l).image (· - e.root) := by
  constructor
  · intro h
    refine ⟨fun l₁ l₂ e' he => ?_, h l [] e rfl⟩
    exact h l₁ (l₂ ++ [e]) e' (by rw [he]; simp)
  · rintro ⟨h, h'⟩ l₁ l₂ e' he
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨l₃, b, rfl⟩
    · obtain ⟨rfl, hb⟩ := List.append_inj' he rfl
      obtain rfl : e = e' := by simpa using hb
      exact h'
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at he
      obtain ⟨hl, -⟩ := List.append_inj' he rfl
      exact h l₁ l₃ e' hl

/-! ## The invariant of one run -/

variable [Fintype G]

/-- The undelivered targets of the current tree match the numbers of children. -/
def CurOK (e : Epoch G) : Prop :=
  (∀ i, e.next ≤ i → e.todo i = []) ∧
    ∀ i < e.next,
      (Present e.tree i →
        (e.todo i).length
            + (({2 * i, 2 * i + 1} : Finset ℕ).filter
                fun c => c < e.next ∧ Present e.tree c).card
          = ((e.tree i).kids : ℕ)) ∧
      (¬ Present e.tree i → e.todo i = [])

/-- One tree of a state. -/
def TreeOK (H : ℕ) (e : Epoch G) : Prop :=
  2 ≤ e.next ∧ e.next ≤ numBound H (Fintype.card G) ∧ Good H e.seen e.next e.tree

/-- `GoodState` and the targets of the current tree. -/
def Inv (H : ℕ) (σ : PState G) : Prop :=
  GoodState H σ ∧ ∀ e, σ.cur = some e → CurOK e

lemma two_le_numBound (H card : ℕ) : 2 ≤ numBound H card := by
  unfold numBound
  exact Nat.le_self_pow (by omega) 2

/-! ## One visit -/

omit [AddCommGroup G] [Fintype G] in
lemma visit_length (s : MStacks G) (σ : PState G) (y : G) :
    (visitSite s σ y).2.2.length ≤ 2 := by
  have h1 : ∀ i, (oneLeft s y i).2.2.length ≤ 1 := fun i => by
    unfold oneLeft
    split <;> simp
  refine (List.length_filterMap_le _ _).trans ?_
  unfold visitAt
  split
  · split
    · simp
    · exact Nat.succ_le_succ (h1 _)
  · exact (h1 _).trans one_le_two

omit [AddCommGroup G] [Fintype G] in
lemma kidsOf_length (s : MStacks G) (σ : PState G) (y : G) :
    ((kidsOf (visitSite s σ y).2.2 : Fin 3) : ℕ) = (visitSite s σ y).2.2.length :=
  Nat.min_eq_left (visit_length s σ y)

/-! ## A new tree -/

omit [Fintype G] in
lemma present_two (t : ℕ → TCell G) (i : ℕ) (hi : i < 2) : Present t i ↔ i = 1 := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp [Present]
  · simp [present_one]

lemma rootStep_inv {H : ℕ} {s : MStacks G} {σ : PState G} {x : G} {w : List G}
    (h : GoodState H σ) (hc : σ.cur = none) (hx : x ∉ σ.used) : Inv H (rootStep s σ x w) := by
  obtain ⟨hu, hr, ht, hd, hq⟩ := h
  have hall : allTrees σ = σ.done := by simp [allTrees, hc]
  rw [hall] at hu hr ht
  set v := visitSite s σ x with hv
  have hlen : ((kidsOf v.2.2 : Fin 3) : ℕ) = v.2.2.length := kidsOf_length s σ x
  set T : ℕ → TCell G := Function.update (fun _ => blank) 1 ⟨0, v.2.1, true, kidsOf v.2.2⟩ with hT
  set e : Epoch G := ⟨x, σ.used.image (· - x), T,
    Function.update (fun _ => []) 1 v.2.2, 2, []⟩ with he
  have hsites : treeSites e = {x} := by
    ext y
    rw [mem_treeSites, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, hp, rfl⟩
      rw [(present_two _ i hi).1 hp]
      simp [he, posOf_one]
    · rintro rfl
      exact ⟨1, one_lt_two, present_one _, by simp [he, posOf_one]⟩
  have hgood : Good H e.seen 2 T := by
    refine good_root (fun h0 => ?_) _ _
    obtain ⟨u, hu', h1⟩ := Finset.mem_image.1 h0
    exact hx (sub_eq_zero.1 h1 ▸ hu')
  have hstep : rootStep s σ x w
      = { v.1 with waiting := w, cur := some e } := rfl
  have hall' : allTrees (rootStep s σ x w) = σ.done ++ [e] := by
    rw [hstep]
    rfl
  refine ⟨⟨?_, ?_, ?_, hd, ?_⟩, ?_⟩
  · rw [hall', sitesOf_concat, hsites, Finset.union_comm, ← Finset.insert_eq, ← hu]
    rfl
  · show Roots (allTrees (rootStep s σ x w))
    rw [hall', roots_concat]
    exact ⟨hr, hu ▸ hx, by rw [← hu]⟩
  · rw [hall']
    intro e' he'
    rcases List.mem_append.1 he' with h' | h'
    · exact ht e' h'
    · obtain rfl := List.mem_singleton.1 h'
      exact ⟨le_rfl, two_le_numBound _ _, hgood⟩
  · intro y hy
    exact Finset.mem_insert_of_mem (hq y hy)
  · intro e' he'
    obtain rfl : e = e' := Option.some.inj he'
    refine ⟨fun i (hi : 2 ≤ i) => Function.update_of_ne (show i ≠ 1 by omega) v.2.2 (fun _ => []),
      fun i (hi : i < 2) => ?_⟩
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain rfl := (present_two _ i hi).1 hp
      have h0 : (({2 * 1, 2 * 1 + 1} : Finset ℕ).filter
          fun c => c < e.next ∧ Present e.tree c) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun c hc' h' => ?_
        have : c < 2 := h'.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
        omega
      rw [h0]
      simp [he, hT, hlen]
    · have h1 : i ≠ 1 := fun h1 => hp (h1 ▸ present_one _)
      exact Function.update_of_ne h1 v.2.2 (fun _ => [])

/-! ## One number of the current tree -/

/-- The current tree changes, with the same root and obstacles. -/
lemma goodState_cur {H : ℕ} {σ σ' : PState G} {e e' : Epoch G} (h : GoodState H σ)
    (hc : σ.cur = some e) (hdone : σ'.done = σ.done) (hc' : σ'.cur = some e')
    (hroot : e'.root = e.root) (hseen : e'.seen = e.seen) (ht' : TreeOK H e')
    (hu' : σ'.used = sitesOf σ.done ∪ treeSites e')
    (hq' : ∀ y ∈ σ'.queue, y ∈ σ'.used) : GoodState H σ' := by
  obtain ⟨-, hr, ht, hd, -⟩ := h
  have hall : allTrees σ = σ.done ++ [e] := by simp [allTrees, hc]
  have hall' : allTrees σ' = σ.done ++ [e'] := by simp [allTrees, hc', hdone]
  refine ⟨by rw [hall', sitesOf_concat, hu'], ?_, ?_, by rwa [hdone], hq'⟩
  · show Roots (allTrees σ')
    have hr' : Roots (allTrees σ) := hr
    rw [hall, roots_concat] at hr'
    rw [hall', roots_concat, hroot, hseen]
    exact hr'
  · rw [hall']
    intro f hf
    rcases List.mem_append.1 hf with h' | h'
    · exact ht f (by rw [hall]; exact List.mem_append_left _ h')
    · obtain rfl := List.mem_singleton.1 h'
      exact ht'

lemma treeStep_inv {H : ℕ} {s : MStacks G} {σ : PState G} {e : Epoch G}
    (h : Inv H σ) (hc : σ.cur = some e) : Inv H (treeStep H s σ e) := by
  obtain ⟨hg, hco⟩ := h
  have hcur := hco e hc
  obtain ⟨hu, hr, ht, hd, hq⟩ := id hg
  have hall : allTrees σ = σ.done ++ [e] := by simp [allTrees, hc]
  rw [hall, sitesOf_concat] at hu
  have hr' : Roots (allTrees σ) := hr
  rw [hall, roots_concat] at hr'
  obtain ⟨h2, hle, hgood⟩ := ht e (by rw [hall]; simp)
  unfold treeStep
  split_ifs with hnb hp
  · -- the tree is closed
    have hnext : e.next = numBound H (Fintype.card G) := le_antisymm hle hnb
    have hall' : allTrees { σ with cur := none, done := σ.done ++ [e] } = allTrees σ := by
      simp [allTrees, hc]
    refine ⟨⟨by rw [hall']; exact hg.1, by rw [hall']; exact hg.2.1,
      by rw [hall']; exact hg.2.2.1, ?_, hq⟩, fun e' he' => by simp at he'⟩
    intro f hf
    rcases List.mem_append.1 hf with h' | h'
    · exact hd f h'
    · obtain rfl := List.mem_singleton.1 h'
      exact hnext
  swap
  · -- the number is not there
    have hsites : treeSites { e with next := e.next + 1 } = treeSites e := by
      ext y
      simp only [mem_treeSites]
      constructor
      · rintro ⟨i, hi, hpi, hy⟩
        refine ⟨i, ?_, hpi, hy⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
        · exact h'
        · exact absurd hpi hp
      · rintro ⟨i, hi, hpi, hy⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hpi, hy⟩
    refine ⟨goodState_cur hg hc rfl rfl rfl rfl
      ⟨Nat.le_succ_of_le h2, not_le.1 hnb, good_skip hgood hp⟩ (by rw [hsites]; exact hu) hq,
      fun e' he' => ?_⟩
    obtain rfl := Option.some.inj he'
    refine ⟨fun i hi => hcur.1 i (Nat.le_of_succ_le hi), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · have hf : (({2 * i, 2 * i + 1} : Finset ℕ).filter
          fun c => c < e.next + 1 ∧ Present e.tree c)
          = ({2 * i, 2 * i + 1} : Finset ℕ).filter fun c => c < e.next ∧ Present e.tree c := by
        refine Finset.filter_congr fun c _ => ?_
        constructor
        · rintro ⟨h3, h4⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h5 | rfl
          · exact ⟨h5, h4⟩
          · exact absurd h4 hp
        · exact fun h3 => ⟨Nat.lt_succ_of_lt h3.1, h3.2⟩
      dsimp only
      rw [hf]
      exact hcur.2 i h'
    · exact ⟨fun h3 => absurd h3 hp, fun _ => hcur.1 _ le_rfl⟩
  -- the number is there
  set m := e.next with hm
  obtain ⟨hpv, hk⟩ := parent_of_present h2 hp
  have hvm : m / 2 < m := by omega
  have hfree : (({2 * (m / 2), 2 * (m / 2) + 1} : Finset ℕ).filter
      fun c => c < m ∧ Present e.tree c).card ≤ m % 2 := by
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · rw [h0, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc' h'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      omega
    · rw [h1, Finset.card_le_one]
      intro c hc' d hd'
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hc' hd'
      omega
  have hlen := (hcur.2 _ hvm).1 hpv
  simp only [← hm] at hlen
  split
  · rename_i hnil
    rw [hnil, List.length_nil] at hlen
    omega
  rename_i z rest htd
  rw [htd, List.length_cons] at hlen
  set x := z - e.root - posOf e.tree (m / 2) with hx
  have hzx : posOf e.tree (m / 2) + x = z - e.root := by rw [hx, add_sub_cancel]
  split_ifs with hb
  · -- the jump is deferred
    set e' : Epoch G := { e with
      tree := dropKid e.tree m
      todo := Function.update e.todo (m / 2) rest
      blocked := e.blocked ++ [(m, e.tree, x)] } with he'
    have hpres : ∀ j < m, (Present (dropKid e.tree m) j ↔ Present e.tree j) :=
      fun j hj => present_dropKid h2 hp hj
    have hsites : treeSites e' = treeSites e := by
      ext y
      simp only [mem_treeSites]
      refine exists_congr fun i => and_congr_right fun hi => ?_
      show Present (dropKid e.tree m) i ∧ e.root + posOf (dropKid e.tree m) i = y ↔ _
      rw [hpres i hi, posOf_dropKid]
    have hz : z ∈ σ.used := by
      rw [hu, Finset.mem_union]
      rcases hb with hb | ⟨j, hj, hpj, hpos, -⟩
      · rw [hr'.2.2, Finset.mem_image] at hb
        obtain ⟨u, hu', huz⟩ := hb
        exact Or.inl (sub_left_inj.1 huz ▸ hu')
      · refine Or.inr (mem_treeSites.2 ⟨j, hj, hpj, ?_⟩)
        rw [hpos, add_sub_cancel]
    refine ⟨goodState_cur (e' := e') hg hc rfl rfl rfl rfl
      ⟨h2, hle, good_drop hgood h2 hp⟩ (by rw [hsites]; exact hu) ?_, fun f hf => ?_⟩
    · intro y hy
      rcases List.mem_append.1 hy with h' | h'
      · exact hq y h'
      · obtain rfl := List.mem_singleton.1 h'
        exact hz
    obtain rfl : e' = f := Option.some.inj hf
    refine ⟨fun i (hi : m ≤ i) => ?_, fun i (hi : i < m) => ?_⟩
    · show Function.update e.todo (m / 2) rest i = []
      rw [Function.update_of_ne (by omega)]
      exact hcur.1 i hi
    show (Present (dropKid e.tree m) i →
        (Function.update e.todo (m / 2) rest i).length
            + (({2 * i, 2 * i + 1} : Finset ℕ).filter
                fun c => c < m ∧ Present (dropKid e.tree m) c).card
          = ((dropKid e.tree m i).kids : ℕ)) ∧
      (¬ Present (dropKid e.tree m) i → Function.update e.todo (m / 2) rest i = [])
    have hf' : (({2 * i, 2 * i + 1} : Finset ℕ).filter
        fun c => c < m ∧ Present (dropKid e.tree m) c)
        = ({2 * i, 2 * i + 1} : Finset ℕ).filter fun c => c < m ∧ Present e.tree c :=
      Finset.filter_congr fun c _ => and_congr_right fun hc' => hpres c hc'
    rw [hpres i hi, hf', dropKid_kids h2 hp]
    rcases eq_or_ne i (m / 2) with rfl | hiv
    · rw [Function.update_self, ite_eq_left rfl]
      exact ⟨fun _ => by omega, fun h3 => absurd hpv h3⟩
    · rw [Function.update_of_ne hiv, ite_eq_right hiv, Nat.sub_zero]
      exact hcur.2 i hi
  · -- the vertex is accepted
    set v := visitSite s σ z with hv
    have hvlen : ((kidsOf v.2.2 : Fin 3) : ℕ) = v.2.2.length := kidsOf_length s σ z
    set c : TCell G := ⟨x, v.2.1, decide (z ∉ σ.used), kidsOf v.2.2⟩ with hcell
    set e' : Epoch G := { e with
      tree := Function.update e.tree m c
      todo := Function.update (Function.update e.todo (m / 2) rest) m v.2.2
      next := m + 1 } with he'
    have hpres : ∀ j ≤ m, (Present (Function.update e.tree m c) j ↔ Present e.tree j) :=
      fun j hj => present_update _ _ (by omega)
    have hpos : ∀ j < m, posOf (Function.update e.tree m c) j = posOf e.tree j :=
      fun j hj => posOf_update _ _ hj
    have hposm : posOf (Function.update e.tree m c) m = z - e.root := by
      rw [posOf_parent _ h2, hpos _ hvm, Function.update_self]
      exact hzx
    have hsites : treeSites e' = insert z (treeSites e) := by
      ext y
      rw [Finset.mem_insert, mem_treeSites, mem_treeSites]
      constructor
      · rintro ⟨i, hi, hpi, hy⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
        · refine Or.inr ⟨i, h', (hpres i h'.le).1 hpi, ?_⟩
          rw [← hpos i h']
          exact hy
        · refine Or.inl (hy.symm.trans ?_)
          show e.root + posOf (Function.update e.tree m c) i = z
          rw [h', hposm, add_sub_cancel]
      · rintro (rfl | ⟨i, hi, hpi, hy⟩)
        · refine ⟨m, Nat.lt_succ_self m, (hpres m le_rfl).2 hp, ?_⟩
          show e.root + posOf (Function.update e.tree m c) m = y
          rw [hposm, add_sub_cancel]
        · refine ⟨i, Nat.lt_succ_of_lt hi, (hpres i hi.le).2 hpi, ?_⟩
          show e.root + posOf (Function.update e.tree m c) i = y
          rw [hpos i hi]
          exact hy
    have hznot : z - e.root ∉ e.seen := fun h' => hb (Or.inl h')
    have hnew : (decide (z ∉ σ.used) = true ↔
        ∀ j < m, Present e.tree j → posOf e.tree j ≠ posOf e.tree (m / 2) + x) := by
      have hzd : z ∉ sitesOf σ.done := fun h' => hznot (by
        rw [hr'.2.2]
        exact Finset.mem_image_of_mem (· - e.root) h')
      rw [decide_eq_true_iff, hu, Finset.mem_union, not_or, and_iff_right hzd, mem_treeSites, hzx]
      constructor
      · intro h' j hj hpj hpos'
        exact h' ⟨j, hj, hpj, by rw [hpos', add_sub_cancel]⟩
      · rintro h' ⟨j, hj, hpj, hpos'⟩
        exact h' j hj hpj (by rw [← hpos', add_sub_cancel_left])
    have hacc : Good H e.seen (m + 1) (Function.update e.tree m c) :=
      good_accept hgood h2 hp (by rwa [hzx]) hnew
    have hused : (visitSite s σ z).1.used = sitesOf σ.done ∪ treeSites e' := by
      show insert z σ.used = _
      rw [hsites, hu, Finset.union_insert]
    refine ⟨goodState_cur (e' := e') hg hc rfl rfl rfl rfl
      ⟨Nat.le_succ_of_le h2, not_le.1 hnb, hacc⟩ hused ?_, fun f hf => ?_⟩
    · intro y hy
      exact Finset.mem_insert_of_mem (hq y hy)
    obtain rfl : e' = f := Option.some.inj hf
    refine ⟨fun i (hi : m + 1 ≤ i) => ?_, fun i (hi : i < m + 1) => ?_⟩
    · show Function.update (Function.update e.todo (m / 2) rest) m v.2.2 i = []
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hcur.1 i (by omega)
    show (Present (Function.update e.tree m c) i →
        (Function.update (Function.update e.todo (m / 2) rest) m v.2.2 i).length
            + (({2 * i, 2 * i + 1} : Finset ℕ).filter
                fun d => d < m + 1 ∧ Present (Function.update e.tree m c) d).card
          = ((Function.update e.tree m c i).kids : ℕ)) ∧
      (¬ Present (Function.update e.tree m c) i →
        Function.update (Function.update e.todo (m / 2) rest) m v.2.2 i = [])
    have hf' : (({2 * i, 2 * i + 1} : Finset ℕ).filter
        fun d => d < m + 1 ∧ Present (Function.update e.tree m c) d)
        = ({2 * i, 2 * i + 1} : Finset ℕ).filter fun d => d < m + 1 ∧ Present e.tree d :=
      Finset.filter_congr fun d _ => and_congr_right fun hd' => hpres d (Nat.lt_succ_iff.1 hd')
    rw [hpres i (Nat.lt_succ_iff.1 hi), hf']
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with him | him
    swap
    · have h0 : (({2 * i, 2 * i + 1} : Finset ℕ).filter
          fun d => d < m + 1 ∧ Present e.tree d) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun d hd' h' => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
        omega
      rw [h0, him, Function.update_self, Function.update_self]
      exact ⟨fun _ => by simp [hcell, hvlen], fun h' => absurd hp h'⟩
    rw [Function.update_of_ne him.ne, Function.update_of_ne him.ne]
    rcases eq_or_ne i (m / 2) with rfl | hiv
    · have hins : (({2 * (m / 2), 2 * (m / 2) + 1} : Finset ℕ).filter
          fun d => d < m + 1 ∧ Present e.tree d)
          = insert m (({2 * (m / 2), 2 * (m / 2) + 1} : Finset ℕ).filter
              fun d => d < m ∧ Present e.tree d) := by
        ext d
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨h3, h4, h5⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h6 | h6
          · exact Or.inr ⟨h3, h6, h5⟩
          · exact Or.inl h6
        · rintro (rfl | ⟨h3, h4, h5⟩)
          · exact ⟨by omega, Nat.lt_succ_self _, hp⟩
          · exact ⟨h3, Nat.lt_succ_of_lt h4, h5⟩
      rw [Function.update_self, hins, Finset.card_insert_of_notMem (by simp)]
      exact ⟨fun _ => by omega, fun h' => absurd hpv h'⟩
    · have hf'' : (({2 * i, 2 * i + 1} : Finset ℕ).filter
          fun d => d < m + 1 ∧ Present e.tree d)
          = ({2 * i, 2 * i + 1} : Finset ℕ).filter fun d => d < m ∧ Present e.tree d := by
        refine Finset.filter_congr fun d hd' => and_congr_left fun _ => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
        omega
      rw [Function.update_of_ne hiv, hf'']
      exact hcur.2 i him

/-! ## One step -/

lemma step_inv {H : ℕ} {s : MStacks G} {σ : PState G} (h : Inv H σ) :
    Inv H (step H s σ) := by
  unfold step
  split
  · rename_i e hc
    exact treeStep_inv h hc
  rename_i hc
  obtain ⟨hg, hco⟩ := h
  obtain ⟨hu, hr, ht, hd, hq⟩ := id hg
  split
  · rename_i y q hqe
    have hy : y ∈ σ.used := hq y (by rw [hqe]; exact List.mem_cons_self)
    have hused : (queueStep s σ y q).used = σ.used := Finset.insert_eq_of_mem hy
    refine ⟨⟨by rw [hused]; exact hu, hr, ht, hd, fun z hz => ?_⟩,
      fun e he => absurd (show σ.cur = some e from he) (by simp [hc])⟩
    rcases List.mem_append.1 hz with h' | h'
    · rw [hused]
      exact hq z (by rw [hqe]; exact List.mem_cons_of_mem _ h')
    · exact of_decide_eq_true (List.mem_filter.1 h').2
  split
  · exact ⟨hg, hco⟩
  rename_i x w hw
  split_ifs with hx
  · refine ⟨⟨hu, hr, ht, hd, fun z hz => ?_⟩,
      fun e he => absurd (show σ.cur = some e from he) (by simp [hc])⟩
    obtain rfl := List.mem_singleton.1 hz
    exact hx
  · exact rootStep_inv hg hc hx

lemma inv_start (H : ℕ) (a : G → Bool) (β : G → ℕ) : Inv H (start a β) := by
  refine ⟨⟨rfl, fun l₁ l₂ e h => ?_, fun e h => ?_, fun e h => ?_, fun y h => ?_⟩,
    fun e h => ?_⟩
  · simp [allTrees, start] at h
  · simp [allTrees, start] at h
  · simp [start] at h
  · simp [start] at h
  · simp [start] at h

lemma inv_iterate (H : ℕ) (s : MStacks G) (a : G → Bool) (β : G → ℕ)
    (n : ℕ) : Inv H ((step H s)^[n] (start a β)) := by
  induction n with
  | zero => exact inv_start H a β
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_inv ih

theorem LinkGoodPiece_holds : LinkGoodPiece :=
  fun _ _ _ _ H s a β n => (inv_iterate H s a β n).1

/-! ## No target is lost -/

/-- A tree with `next = numBound` has delivered every target. -/
lemma closed_ok (hF : GoodFactsPiece) {H : ℕ} (hH : 1 ≤ H) {e : Epoch G} (h0 : (0 : G) ∉ e.seen)
    (hg : Good H e.seen e.next e.tree) (hn : e.next = numBound H (Fintype.card G))
    (hc : CurOK e) (i : ℕ) : e.todo i = [] ∧ (Present e.tree i → i < e.next) := by
  have hall : ∀ j, Present e.tree j → j < e.next :=
    (hF G H e.seen e.next e.tree hH h0 hg).2.2.2 hn
  refine ⟨?_, hall i⟩
  rcases lt_or_ge i e.next with hi | hi
  swap
  · exact hc.1 i hi
  by_cases hp : Present e.tree i
  swap
  · exact (hc.2 i hi).2 hp
  have h1 : 1 ≤ i := hp.1
  have hk : ((e.tree i).kids : ℕ)
      ≤ (({2 * i, 2 * i + 1} : Finset ℕ).filter fun c => c < e.next ∧ Present e.tree c).card := by
    have hsub : (Finset.range ((e.tree i).kids : ℕ)).image (fun c => 2 * i + c)
        ⊆ ({2 * i, 2 * i + 1} : Finset ℕ).filter fun c => c < e.next ∧ Present e.tree c := by
      intro d hd
      obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hd
      rw [Finset.mem_range] at hc'
      have hc2 : c < 2 := lt_of_lt_of_le hc' (by omega)
      have hpc : Present e.tree (2 * i + c) := (present_child _ h1 hc2).2 ⟨hp, hc'⟩
      refine Finset.mem_filter.2 ⟨?_, hall _ hpc, hpc⟩
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (add_right_injective _), Finset.card_range] at this
  have := (hc.2 i hi).1 hp
  exact List.length_eq_zero_iff.1 (by omega)

lemma zero_notMem_seen {H : ℕ} {σ : PState G} (h : GoodState H σ) {e : Epoch G}
    (he : e ∈ allTrees σ) : (0 : G) ∉ e.seen := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem he
  obtain ⟨hx, hs⟩ := h.2.1 l₁ l₂ e hl
  rw [hs, Finset.mem_image]
  rintro ⟨u, hu, h0⟩
  exact hx (sub_eq_zero.1 h0 ▸ hu)

/-- The finished trees have delivered every target. -/
def DoneOK (σ : PState G) : Prop :=
  ∀ e ∈ σ.done, ∀ i, e.todo i = [] ∧ (Present e.tree i → i < e.next)

lemma step_done (H : ℕ) (s : MStacks G) (σ : PState G) :
    (step H s σ).done = σ.done ∨
      ∃ e, σ.cur = some e ∧ numBound H (Fintype.card G) ≤ e.next ∧
        (step H s σ).done = σ.done ++ [e] := by
  unfold step
  split
  · rename_i e hc
    unfold treeStep
    split_ifs with h1 h2
    · exact Or.inr ⟨e, hc, h1, rfl⟩
    swap
    · exact Or.inl rfl
    split
    · exact Or.inl rfl
    · dsimp only
      split_ifs <;> exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split_ifs <;> exact Or.inl rfl

lemma doneOK_iterate (hF : GoodFactsPiece) {H : ℕ} (hH : 1 ≤ H)
    (s : MStacks G) (a : G → Bool) (β : G → ℕ) (n : ℕ) :
    DoneOK ((step H s)^[n] (start a β)) := by
  induction n with
  | zero => exact fun e he => by simp [start] at he
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hI := inv_iterate H s a β n
    set σ := (step H s)^[n] (start a β)
    rcases step_done H s σ with h | ⟨e, hc, hle, h⟩
    · rwa [DoneOK, h]
    rw [DoneOK, h]
    intro f hf
    rcases List.mem_append.1 hf with h' | h'
    · exact ih f h'
    obtain rfl := List.mem_singleton.1 h'
    have hmem : f ∈ allTrees σ := by simp [allTrees, hc]
    obtain ⟨-, hle', hg⟩ := hI.1.2.2.1 f hmem
    exact closed_ok hF hH (zero_notMem_seen hI.1 hmem) hg (le_antisymm hle' hle) (hI.2 f hc)

theorem LinkTodoPiece_holds : LinkTodoPiece :=
  fun hF _ _ _ _ _ H s a β n hH =>
    ⟨(inv_iterate H s a β n).2, doneOK_iterate hF hH s a β n⟩

/-! ## One new vertex for each used site -/

omit [Fintype G] in
lemma mem_sitesOf {l : List (Epoch G)} {y : G} : y ∈ sitesOf l ↔ ∃ e ∈ l, y ∈ treeSites e := by
  induction l with
  | nil => simp [sitesOf]
  | cons e l ih => simp [sitesOf_cons, ih]

omit [Fintype G] in
/-- A tree has no vertex at a site of an earlier tree. -/
lemma notMem_earlier {H : ℕ} {l : List (Epoch G)} {e : Epoch G}
    (hs : e.seen = (sitesOf l).image (· - e.root)) (hg : Good H e.seen e.next e.tree)
    {y : G} (hy : y ∈ treeSites e) : y ∉ sitesOf l := by
  intro h
  obtain ⟨i, hi, hp, rfl⟩ := mem_treeSites.1 hy
  refine hg.2.1 i hi hp ?_
  rw [hs]
  exact Finset.mem_image.2 ⟨_, h, add_sub_cancel_left _ _⟩

omit [Fintype G] in
/-- The new vertices of a tree are one for each of its sites. -/
lemma sum_treeSites {H : ℕ} {e : Epoch G} (hg : Good H e.seen e.next e.tree) (f : G → ℝ) :
    ∑ y ∈ treeSites e, f y
      = ∑ i ∈ newV e.next e.tree, f (e.root + posOf e.tree i) := by
  have hnew : ∀ {i}, i ∈ newV e.next e.tree ↔
      i < e.next ∧ Present e.tree i ∧ (e.tree i).new = true := by
    simp [newV]
  have himg : treeSites e = (newV e.next e.tree).image fun i => e.root + posOf e.tree i := by
    ext y
    rw [mem_treeSites, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, hp, rfl⟩
      have hex : ∃ j, Present e.tree j ∧ posOf e.tree j = posOf e.tree i := ⟨i, hp, rfl⟩
      classical
      obtain ⟨hpj, hj⟩ := Nat.find_spec hex
      have hlt : Nat.find hex < e.next := lt_of_le_of_lt (Nat.find_min' hex ⟨hp, rfl⟩) hi
      refine ⟨Nat.find hex, hnew.2 ⟨hlt, hpj, ?_⟩, by rw [hj]⟩
      exact (hg.2.2.1 _ hlt hpj).2 fun k hk hpk h =>
        Nat.find_min hex hk ⟨hpk, h.trans hj⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, (hnew.1 hi).1, (hnew.1 hi).2.1, rfl⟩
  rw [himg, Finset.sum_image]
  intro i hi j hj h
  obtain ⟨hi1, hi2, hi3⟩ := hnew.1 hi
  obtain ⟨hj1, hj2, hj3⟩ := hnew.1 hj
  have h' : posOf e.tree i = posOf e.tree j := add_left_cancel h
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact absurd h' ((hg.2.2.1 j hj1 hj2).1 hj3 i hlt hi2)
  · rfl
  · exact absurd h'.symm ((hg.2.2.1 i hi1 hi2).1 hi3 j hlt hj2)

omit [Fintype G] in
lemma sum_sitesOf {H : ℕ} (f : G → ℝ) (l : List (Epoch G)) (hr : Roots l)
    (hg : ∀ e ∈ l, Good H e.seen e.next e.tree) :
    ∑ y ∈ sitesOf l, f y
      = (l.map fun e => ∑ i ∈ newV e.next e.tree, f (e.root + posOf e.tree i)).sum := by
  induction l using List.reverseRecOn with
  | nil => simp [sitesOf]
  | append_singleton l e ih =>
    rw [roots_concat] at hr
    have he := hg e (List.mem_append_right _ List.mem_cons_self)
    have hd : Disjoint (sitesOf l) (treeSites e) :=
      Finset.disjoint_right.2 fun y hy => notMem_earlier hr.2.2 he hy
    rw [sitesOf_concat, Finset.sum_union hd,
      ih hr.1 fun e' he' => hg e' (List.mem_append_left _ he'), sum_treeSites he,
      List.map_append, List.sum_append]
    simp

theorem NewVertexPiece_holds : NewVertexPiece := by
  intro G _ _ _ H σ h
  have hg : ∀ e ∈ allTrees σ, Good H e.seen e.next e.tree := fun e he => (h.2.2.1 e he).2.2
  refine ⟨fun e he => zero_notMem_seen h he, fun f => ?_, ?_⟩
  · rw [h.1]
    exact sum_sitesOf f _ h.2.1 hg
  intro k l e e' i j hk hl hi hp hj hp' heq
  -- a later tree cannot have a vertex where an earlier one has one
  have key : ∀ (k l : ℕ) (e e' : Epoch G) (i j : ℕ), (allTrees σ)[k]? = some e →
      (allTrees σ)[l]? = some e' → i < e.next → Present e.tree i → j < e'.next →
      Present e'.tree j → e.root + posOf e.tree i = e'.root + posOf e'.tree j → ¬ k < l := by
    intro k l e e' i j hk hl hi hp hj hp' heq hkl
    obtain ⟨hl', hle⟩ := List.getElem?_eq_some_iff.1 hl
    have hdec : allTrees σ
        = (allTrees σ).take l ++ e' :: (allTrees σ).drop (l + 1) := by
      rw [← hle, ← List.drop_eq_getElem_cons hl', List.take_append_drop]
    have hmem : e ∈ (allTrees σ).take l := by
      refine List.mem_iff_getElem?.2 ⟨k, ?_⟩
      rwa [List.getElem?_take_of_lt hkl]
    have he' : e' ∈ allTrees σ := hle ▸ List.getElem_mem hl'
    refine notMem_earlier (h.2.1 _ _ _ hdec).2 (hg e' he')
      (mem_treeSites.2 ⟨j, hj, hp', rfl⟩) (mem_sitesOf.2 ⟨e, hmem, ?_⟩)
    exact mem_treeSites.2 ⟨i, hi, hp, heq⟩
  rcases lt_trichotomy k l with h1 | h1 | h1
  · exact absurd h1 (key k l e e' i j hk hl hi hp hj hp' heq)
  · exact h1
  · exact absurd h1 (key l k e' e j i hl hk hj hp' hi hp heq.symm)

end Forest
end ArwLongrange
