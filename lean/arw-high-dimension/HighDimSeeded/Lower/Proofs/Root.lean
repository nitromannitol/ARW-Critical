/-
The state of the root of an epoch (o.470-480). For the tree with number `i` let `Φ` be the mean of
the reward of the tree without deferrals, given the draws which the run has used for the vertices
of this tree, at their places in the heap. `Φ` keeps its mean at every move of the run, so at the
end its mean is `π ⬝ V = 0`. If no delivery of the tree is deferred, `Φ` ends at the value of the
state of the root; in every case the two differ by at most `2 B`.
-/
import HighDimSeeded.Lower.Proofs.Shared.EpochInv

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Matrix

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace RootRec

variable {d n : ℕ}

open EpochInv

/-! ## Lists -/

private lemma find_filter {α : Type*} (p q : α → Bool) (a : α) :
    ∀ l : List α, l.find? p = some a → q a = true → (l.filter q).find? p = some a := by
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    intro h hq
    by_cases hb : p b = true
    · rw [List.find?_cons_of_pos hb, Option.some.injEq] at h
      subst h
      rw [List.filter_cons_of_pos hq, List.find?_cons_of_pos hb]
    · rw [List.find?_cons_of_neg hb] at h
      by_cases hqb : q b = true
      · rw [List.filter_cons_of_pos hqb, List.find?_cons_of_neg hb]
        exact ih h hq
      · rw [List.filter_cons_of_neg hqb]
        exact ih h hq

private lemma find_key {α β : Type*} [DecidableEq β] (f : α → β) (l : List α)
    (h : (l.map f).Nodup) (a : α) (ha : a ∈ l) :
    l.find? (fun x => decide (f x = f a)) = some a := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨a, ha, by simp⟩ : (l.find? fun x => decide (f x = f a)).isSome)
  have h1 := List.find?_some hb
  rw [decide_eq_true_eq] at h1
  rw [hb, List.inj_on_of_nodup_map h (List.mem_of_find?_eq_some hb) ha h1]

private lemma nodup_of_sorted {α : Type*} (f : α → ℕ) (l : List α)
    (h : (l.map f).Pairwise (· < ·)) : (l.map f).Nodup :=
  h.imp fun h => Nat.ne_of_lt h

private lemma sorted_split {α : Type*} (f : α → ℕ) (m : ℕ) :
    ∀ l : List α, (l.map f).Pairwise (· < ·) →
      l.filter (fun a => decide (f a < m + 1))
        = l.filter (fun a => decide (f a < m)) ++ l.filter (fun a => decide (f a = m)) := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    rw [List.map_cons, List.pairwise_cons] at h
    have hgt : ∀ b ∈ l, f a < f b := fun b hb => h.1 _ (List.mem_map_of_mem hb)
    rcases lt_trichotomy (f a) m with h1 | h1 | h1
    · rw [List.filter_cons_of_pos (by simpa using Nat.lt_succ_of_lt h1),
        List.filter_cons_of_pos (by simpa using h1),
        List.filter_cons_of_neg (by simpa using Nat.ne_of_lt h1), ih h.2, List.cons_append]
    · have e1 : l.filter (fun a => decide (f a < m + 1)) = [] :=
        List.filter_eq_nil_iff.2 fun b hb => by
          have := hgt b hb
          rw [decide_eq_true_eq]
          omega
      have e2 : l.filter (fun a => decide (f a < m)) = [] :=
        List.filter_eq_nil_iff.2 fun b hb => by
          have := hgt b hb
          rw [decide_eq_true_eq]
          omega
      have e3 : l.filter (fun a => decide (f a = m)) = [] :=
        List.filter_eq_nil_iff.2 fun b hb => by
          have := hgt b hb
          rw [decide_eq_true_eq]
          omega
      rw [List.filter_cons_of_pos (by simp [h1]), List.filter_cons_of_neg (by simp [h1]),
        List.filter_cons_of_pos (by simpa using h1), e1, e2, e3, List.nil_append]
    · have e : ∀ q : α → Bool, (∀ b, q b = true → f b ≤ m) → (a :: l).filter q = [] := by
        intro q hq
        refine List.filter_eq_nil_iff.2 fun b hb hqb => ?_
        have h2 := hq b hqb
        rcases List.mem_cons.1 hb with rfl | hb
        · omega
        · have := hgt b hb
          omega
      rw [e _ fun b hb => by rw [decide_eq_true_eq] at hb; omega,
        e _ fun b hb => by rw [decide_eq_true_eq] at hb; omega,
        e _ fun b hb => by rw [decide_eq_true_eq] at hb; omega, List.append_nil]

private lemma sum_single {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (r : α)
    (hr : r ∈ l) (X : α → ℝ) (h : ∀ q ∈ l, q ≠ r → X q = 0) : (l.map X).sum = X r := by
  rw [← List.sum_toFinset X hl]
  exact Finset.sum_eq_single r (fun q hq => h q (List.mem_toFinset.1 hq))
    fun hn => absurd (List.mem_toFinset.2 hr) hn

private lemma sum_by_tree {α : Type*} (f : α → ℕ) (X : α → ℝ) (T : Finset ℕ) :
    ∀ l : List α, (∀ q ∈ l, f q ∈ T) →
      (l.map X).sum = ∑ i ∈ T, (l.map fun q => if f q = i then X q else 0).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left (h a List.mem_cons_self)]
    rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

/-! ## The tree without deferrals -/

private lemma free_root (H : ℕ) (V : State H → ℝ) (h : ℕ → Drw d) :
    ∃ q ∈ freeRecs (n := n) H h, q.2.1.2 = [] ∧
      rootSum H V (freeRecs (n := n) H h) = vR V (stateR H (freeRecs (n := n) H h) q) := by
  have key : ∀ m, ∃ (q : Rec d n) (l : List (ℕ × Rec d n)),
      (List.range (m + 1)).foldl (freeStep h) [] = (0, q) :: l ∧ q.2.1.2 = [] ∧
        ∀ x ∈ l, x.2.2.1.2 ≠ [] := by
    intro m
    induction m with
    | zero => exact ⟨(0, (0, []), outOf (h 0).1 (h 0)), [], rfl, rfl, by simp⟩
    | succ m ih =>
      obtain ⟨q, l, e, hq, hl⟩ := ih
      rw [List.range_succ, List.foldl_append, e, List.foldl_cons, List.foldl_nil]
      unfold freeStep
      dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero m)]
      split
      · exact ⟨q, l, rfl, hq, hl⟩
      · rename_i y w hat
        obtain ⟨x, _, hx⟩ := Option.bind_eq_some_iff.1 hat
        obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.1 hx
        split_ifs at hj
        rw [Option.some.injEq, Prod.mk.injEq] at hj
        refine ⟨q, _, List.cons_append, hq, fun x hxm => ?_⟩
        rcases List.mem_append.1 hxm with hxm | hxm
        · exact hl x hxm
        · rw [List.mem_singleton.1 hxm, ← hj.2]
          simp
  have hM : 2 ^ (H + 1) - 1 = (2 ^ (H + 1) - 2) + 1 := by
    have : 2 ≤ 2 ^ (H + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨q, l, e, hq, hl⟩ := key (2 ^ (H + 1) - 2)
  have ef : freeRecs (n := n) H h = q :: l.map Prod.snd := by
    rw [freeRecs, hM, e, List.map_cons]
  refine ⟨q, by rw [ef]; exact List.mem_cons_self, hq, ?_⟩
  have h0 : ((l.map Prod.snd).map fun c =>
      if c.2.1.2 = [] then vR V (stateR H (freeRecs (n := n) H h) c) else 0).sum = 0 := by
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    rw [ite_eq_right (hl x hx)]
  unfold rootSum
  conv_lhs => arg 1; arg 2; rw [ef]
  rw [List.map_cons, List.sum_cons, ite_eq_left hq, h0, add_zero]

/-! ## A finished run without a deferral in the tree `i` -/

private lemma tstep_sub (x z : Torus d n) (e : Fin d × Bool) :
    tstep (x - z) e = tstep x e - z := by
  funext i
  unfold tstep
  by_cases h : i = e.1
  · subst h
    simp only [Function.update_self, Pi.sub_apply]
    ring
  · simp [Function.update_of_ne h]

/-- A record seen from the root: the site relative to `z`, the number of the tree `0`. -/
def tau (z : Torus d n) (c : Rec d n) : Rec d n := (c.1 - z, (0, c.2.1.2), c.2.2)

/-- The draws of the tree `i` at their places in the heap, and `h` elsewhere. -/
def mix (i : ℕ) (l : List (Ent d n)) (h : ℕ → Drw d) : ℕ → Drw d := fun k =>
  (l.find? fun e => decide (e.1.2.1.1 = i ∧ e.2.1 = k)).elim (h k) fun e => e.2.2

section Final

variable {H : ℕ} {P : Exp d n × List (Rec d n)} {A : List (Ent d n) × List ℕ} {i : ℕ}

def treeL (A : List (Ent d n) × List ℕ) (i : ℕ) : List (Ent d n) :=
  A.1.filter fun e => decide (e.1.2.1.1 = i)

theorem mem_treeL {e : Ent d n} : e ∈ treeL A i ↔ e ∈ A.1 ∧ e.1.2.1.1 = i := by
  simp [treeL]

theorem sorted_tree (I : EpochInv.Inv P A) (i : ℕ) :
    ((treeL A i).map fun e => e.2.1).Pairwise (· < ·) :=
  (I.srt i).sublist (List.sublist_append_left _ _)

theorem pos_inj (I : EpochInv.Inv P A) {a b : Ent d n} (ha : a ∈ treeL A i) (hb : b ∈ treeL A i)
    (h : a.2.1 = b.2.1) : a = b :=
  List.inj_on_of_nodup_map (nodup_of_sorted _ _ (sorted_tree I i)) ha hb h

private lemma entry_of_mem (I : EpochInv.Inv P A) {c : Rec d n} (hc : c ∈ P.2) :
    ∃ e ∈ A.1, e.1 = c := by
  rw [I.recs] at hc
  exact List.mem_map.1 hc

theorem free_fold (I : EpochInv.Inv P A) (hA : (A.1.map fun e => e.1.2.1).Nodup)
    (hdone : P.1.forest = false) (hi : i ∉ A.2) (r : Ent d n) (hr : r ∈ treeL A i)
    (hr0 : r.1.2.1.2 = []) (h : ℕ → Drw d) (m : ℕ) :
    (List.range m).foldl (freeStep (mix i A.1 h)) []
      = ((treeL A i).filter fun e => decide (e.2.1 < m)).map
          fun e => (e.2.1, tau r.1.1 e.1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      sorted_split (fun e : Ent d n => e.2.1) m _ (sorted_tree I i), List.map_append]
    set F := ((treeL A i).filter fun e => decide (e.2.1 < m)).map
      fun e => (e.2.1, tau r.1.1 e.1) with hF
    have hraddr : r.1.2.1 = (i, []) := Prod.ext (mem_treeL.1 hr).2 hr0
    have hr00 : r.2.1 = 0 := by
      rw [← qpos_node A.1 hA I.len _ _ _ (I.node r (mem_treeL.1 hr).1), qpos, ite_eq_left hr0]
    have hFkey : ∀ p ∈ treeL A i, p.2.1 < m →
        F.find? (fun x => decide (x.1 = p.2.1)) = some (p.2.1, tau r.1.1 p.1) := by
      intro p hp hpm
      refine find_key Prod.fst F ?_ (p.2.1, tau r.1.1 p.1) ?_
      · rw [hF, List.map_map]
        exact nodup_of_sorted _ _ ((sorted_tree I i).sublist (List.filter_sublist.map _))
      · exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simpa using hpm⟩, rfl⟩
    by_cases hex : ∃ e ∈ treeL A i, e.2.1 = m
    swap
    · have h0 : (treeL A i).filter (fun e => decide (e.2.1 = m)) = [] :=
        List.filter_eq_nil_iff.2 fun e he h => hex ⟨e, he, by simpa using h⟩
      rw [h0, List.map_nil, List.append_nil]
      have hm : m ≠ 0 := fun hm => hex ⟨r, hr, by rw [hr00, hm]⟩
      unfold freeStep
      dsimp only
      rw [ite_eq_right hm]
      split
      · rfl
      rename_i y w hat
      exfalso
      obtain ⟨x, hx, hx2⟩ := Option.bind_eq_some_iff.1 hat
      obtain ⟨j, hj, hj2⟩ := Option.bind_eq_some_iff.1 hx2
      split_ifs at hj2 with hjt
      have hxp : x.1 = parent m := by
        have := List.find?_some hx
        simpa using this
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hx)
      rw [List.mem_filter] at hp
      obtain ⟨hpA, hpi⟩ := mem_treeL.1 hp.1
      have hs : childNo m < 2 := by unfold childNo; omega
      rcases I.comp i hi p hpA hpi (childNo m) j hj hjt with ⟨e, he, hea⟩ | ⟨h1, _⟩
      swap
      · exact absurd (h1.symm.trans hdone) (by simp)
      refine hex ⟨e, mem_treeL.2 ⟨he, congrArg Prod.fst hea⟩, ?_⟩
      have hk : Kid p (tstep p.1.1 j.1) e.1.2.1 (2 * p.2.1 + 1 + childNo m) :=
        ⟨_, j, hj, hjt, rfl, by rw [hea, hpi], rfl⟩
      rw [← qpos_node A.1 hA I.len _ _ _ (I.node e he),
        qpos_kid A.1 hA p hpA (I.len p hpA) _ _ _ hk]
      change p.2.1 = parent m at hxp
      unfold parent childNo at *
      omega
    obtain ⟨e, he, hem⟩ := hex
    have h1 : (treeL A i).filter (fun e => decide (e.2.1 = m)) = [e] := by
      have hnd : ((treeL A i).map fun e => e.2.1).Nodup :=
        nodup_of_sorted _ _ (sorted_tree I i)
      have h2 : ((treeL A i).filter fun e => decide (e.2.1 = m)).Nodup :=
        (List.Nodup.of_map _ hnd).filter _
      refine (List.perm_iff_count.2 fun a => ?_ : List.Perm _ [e]) |> List.perm_singleton.1
      rw [h2.count, List.count_singleton]
      by_cases ha : a = e
      · subst ha
        rw [ite_eq_left (List.mem_filter.2 ⟨he, by simpa using hem⟩)]
        simp
      · rw [ite_eq_right, ite_eq_right (by simpa using Ne.symm ha)]
        intro hm
        rw [List.mem_filter, decide_eq_true_eq] at hm
        exact ha (pos_inj I hm.1 he (hm.2.trans hem.symm))
    obtain ⟨heA, hei⟩ := mem_treeL.1 he
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem heA
    have hat : (if m = 0 then some ((0 : Torus d n), ((0 : ℕ), ([] : List ℕ)))
        else (F.find? fun x => decide (x.1 = parent m)).bind fun x =>
          (x.2.2.2.2.2[childNo m]?).bind fun j =>
            if j.2 then some (tstep x.2.1 j.1, (0, x.2.2.1.2 ++ [rankO x.2.2.2 (childNo m)]))
            else none) = some (e.1.1 - r.1.1, (0, e.1.2.1.2)) := by
      rcases I.node e heA with ⟨h0, hk0⟩ | ⟨p, hp, s, j, hs, hj, hy, hw, hk⟩
      · have her : e = r := pos_inj I he hr (by rw [hk0, hr00])
        rw [ite_eq_left (hem.symm.trans hk0), her, sub_self, hr0]
      · have hs2 : s < 2 := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hs).1 (I.len p hp)
        have hpm : parent m = p.2.1 := by unfold parent; omega
        have hcm : childNo m = s := by unfold childNo; omega
        have hpi : p.1.2.1.1 = i := by
          rw [← hei, hw]
        rw [ite_eq_right (by omega), hpm, hcm, hFkey p (mem_treeL.2 ⟨hp, hpi⟩) (by omega),
          Option.bind_some]
        change (p.1.2.2.2.2[s]?).bind _ = _
        rw [hs, Option.bind_some, ite_eq_left hj]
        change some (tstep (p.1.1 - r.1.1) j.1, (0, p.1.2.1.2 ++ [rankO p.1.2.2 s])) = _
        rw [tstep_sub, ← hy, hw]
    have hmix : mix i A.1 h m = e.2.2 := by
      unfold mix
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
        (List.find?_isSome.2 ⟨e, heA, by simpa using ⟨hei, hem⟩⟩ :
          (A.1.find? fun e => decide (e.1.2.1.1 = i ∧ e.2.1 = m)).isSome)
      have hbp := List.find?_some hb
      rw [decide_eq_true_eq] at hbp
      rw [hb, Option.elim_some, pos_inj I
        (mem_treeL.2 ⟨List.mem_of_find?_eq_some hb, hbp.1⟩) he (hbp.2.trans hem.symm)]
    have hsplit : (treeL A i).filter (fun e => decide (e.2.1 < m))
        = l₁.filter fun e => decide (e.1.2.1.1 = i) := by
      have hs := sorted_tree I i
      have et : treeL A i = (l₁.filter fun e => decide (e.1.2.1.1 = i)) ++
          e :: l₂.filter fun e => decide (e.1.2.1.1 = i) := by
        rw [treeL, hl, List.filter_append, List.filter_cons_of_pos (by simpa using hei)]
      rw [et, List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons] at hs
      have e1 : (l₁.filter fun e => decide (e.1.2.1.1 = i)).filter
          (fun e => decide (e.2.1 < m)) = l₁.filter fun e => decide (e.1.2.1.1 = i) :=
        List.filter_eq_self.2 fun a ha => by
          rw [decide_eq_true_eq, ← hem]
          exact hs.2.2 _ (List.mem_map_of_mem ha) _ List.mem_cons_self
      have e2 : (l₂.filter fun e => decide (e.1.2.1.1 = i)).filter
          (fun e => decide (e.2.1 < m)) = [] :=
        List.filter_eq_nil_iff.2 fun a ha h => by
          have := hs.2.1.1 _ (List.mem_map_of_mem (f := fun e : Ent d n => e.2.1) ha)
          rw [decide_eq_true_eq] at h
          omega
      rw [et, List.filter_append, e1,
        List.filter_cons_of_neg (by rw [decide_eq_true_eq]; omega), e2, List.append_nil]
    have hlast : ((F.filter fun x => decide (x.2.1 = e.1.1 - r.1.1)).getLast?).elim
          e.2.2.1 (fun x => x.2.2.2.2.1)
        = (lastNew (l₁.map Prod.fst) e.1.1).getD e.2.2.1 := by
      have e1 : (l₁.filter fun e => decide (e.1.2.1.1 = i)).filter
            (fun a => decide (a.1.1 - r.1.1 = e.1.1 - r.1.1))
          = l₁.filter fun a => decide (a.1.1 = e.1.1) := by
        rw [List.filter_filter]
        refine List.filter_congr fun a ha => ?_
        have hR : ∀ b ∈ A.1, b.1 ∈ P.2 := fun b hb => by
          rw [I.recs]
          exact List.mem_map_of_mem hb
        by_cases h : a.1.1 = e.1.1
        · have := I.site a.1 (hR a (by rw [hl]; exact List.mem_append_left _ ha)) e.1
            (hR e heA) h
          simp [h, this, hei]
        · simp [h]
      have e2 : F.filter (fun x => decide (x.2.1 = e.1.1 - r.1.1))
          = (l₁.filter fun a => decide (a.1.1 = e.1.1)).map
              fun a => (a.2.1, tau r.1.1 a.1) := by
        rw [hF, hsplit, List.filter_map, ← e1]
        rfl
      have e3 : (l₁.map Prod.fst).filter (fun c => decide (c.1 = e.1.1))
          = (l₁.filter fun a => decide (a.1.1 = e.1.1)).map Prod.fst := by
        rw [List.filter_map]
        rfl
      rw [e2, lastNew, e3, List.getLast?_map, List.getLast?_map]
      cases (l₁.filter fun a => decide (a.1.1 = e.1.1)).getLast? <;> rfl
    have hold := I.old l₁.length e (by rw [hl]; simp)
    have htake : A.1.take l₁.length = l₁ := by rw [hl]; simp
    rw [htake] at hold
    rw [h1, List.map_cons, List.map_nil]
    unfold freeStep
    dsimp only
    rw [hat]
    dsimp only
    rw [hmix, hlast, hem]
    change F ++ [(m, (e.1.1 - r.1.1, (0, e.1.2.1.2), outOf _ e.2.2))] = _
    rw [← hold]
    rfl

theorem stateR_free (I : EpochInv.Inv P A) (hA : (A.1.map fun e => e.1.2.1).Nodup)
    (r : Ent d n) (hr : r ∈ treeL A i) (hr0 : r.1.2.1.2 = []) :
    stateR H (((treeL A i).filter fun e => decide (e.2.1 < 2 ^ (H + 1) - 1)).map
        fun e => tau r.1.1 e.1) (tau r.1.1 r.1) = stateR H (A.1.map Prod.fst) r.1 := by
  set M := 2 ^ (H + 1) - 1 with hM
  set l := A.1.map Prod.fst with hl
  set F := ((treeL A i).filter fun e => decide (e.2.1 < M)).map fun e => tau r.1.1 e.1 with hF
  have hHM : 2 * (2 ^ H - 1) < M := by
    have h1 : 0 < 2 ^ H := by positivity
    have h2 : 2 ^ (H + 1) = 2 * 2 ^ H := by ring
    omega
  have hFfind : ∀ (p : Rec d n → Bool) (q : Ent d n → Bool),
      (∀ e ∈ treeL A i, p (tau r.1.1 e.1) = q e) → ∀ e0 : Ent d n, A.1.find? q = some e0 →
        e0.1.2.1.1 = i → e0.2.1 < M → F.find? p = some (tau r.1.1 e0.1) := by
    intro p q hpq e0 h0 h1 h2
    have h3 : ((treeL A i).filter fun e => decide (e.2.1 < M)).find? q = some e0 :=
      find_filter q _ e0 _ (find_filter q _ e0 _ h0 (by simpa using h1)) (by simpa using h2)
    rw [hF, List.find?_map]
    have h4 : ((treeL A i).filter fun e => decide (e.2.1 < M)).find?
          (p ∘ fun e => tau r.1.1 e.1)
        = ((treeL A i).filter fun e => decide (e.2.1 < M)).find? q := by
      refine List.find?_congr fun e he => ?_
      rw [Function.comp_apply, hpq e (List.mem_filter.1 he).1]
    rw [h4, h3, Option.map_some]
  have haddr : ∀ (a : List ℕ), ∀ e ∈ treeL A i,
      decide ((tau r.1.1 e.1).2.1 = (0, a)) = decide (e.1.2.1 = (i, a)) := by
    intro a e he
    have hei := (mem_treeL.1 he).2
    refine decide_eq_decide.2 ⟨fun h => Prod.ext hei (Prod.mk.inj h).2, fun h => ?_⟩
    change ((0 : ℕ), e.1.2.1.2) = (0, a)
    rw [h]
  have hchild : ∀ e ∈ treeL A i, ∀ s, s < 2 → 2 * e.2.1 + 1 + s < M →
      childR F (tau r.1.1 e.1) s = (childR l e.1 s).map (tau r.1.1) ∧
        ∀ c, childR l e.1 s = some c →
          ∃ e' ∈ treeL A i, e'.1 = c ∧ e'.2.1 = 2 * e.2.1 + 1 + s ∧
            (e.1.2.2.2.2[s]?).isSome = true := by
    intro e he s hs hpos
    obtain ⟨heA, hei⟩ := mem_treeL.1 he
    unfold childR
    change (if keptO e.1.2.2 s then _ else none) = _ ∧ _
    by_cases hk : keptO e.1.2.2 s = true
    swap
    · rw [ite_eq_right hk, ite_eq_right hk]
      exact ⟨rfl, fun c hc => by simp at hc⟩
    rw [ite_eq_left hk, ite_eq_left hk]
    obtain ⟨j, hj, hjt⟩ : ∃ j, e.1.2.2.2.2[s]? = some j ∧ j.2 = true := by
      unfold keptO at hk
      cases h : e.1.2.2.2.2[s]? with
      | none => rw [h] at hk; simp at hk
      | some j => rw [h] at hk; exact ⟨j, rfl, by simpa using hk⟩
    set a := e.1.2.1.2 ++ [rankO e.1.2.2 s] with ha
    have hpred : (fun c : Rec d n => decide (c.2.1 = (e.1.2.1.1, a))) ∘ Prod.fst
        = fun x : Ent d n => decide (x.1.2.1 = (i, a)) := by
      funext x
      rw [hei]
      rfl
    have hlf : l.find? (fun c => decide (c.2.1 = (e.1.2.1.1, a)))
        = (A.1.find? fun x => decide (x.1.2.1 = (i, a))).map Prod.fst := by
      rw [hl, List.find?_map, hpred]
    have htau : (tau r.1.1 e.1).2.1 = (0, e.1.2.1.2) := rfl
    have htau2 : (tau r.1.1 e.1).2.2 = e.1.2.2 := rfl
    rw [htau, htau2, hlf]
    dsimp only
    rw [← ha]
    cases h0 : A.1.find? fun x => decide (x.1.2.1 = (i, a)) with
    | none =>
      refine ⟨?_, fun c hc => by simp at hc⟩
      rw [Option.map_none, Option.map_none, List.find?_eq_none]
      intro c hc h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      have hx' := (List.mem_filter.1 hx).1
      rw [haddr a x hx'] at h
      exact List.find?_eq_none.1 h0 x (mem_treeL.1 hx').1 h
    | some e0 =>
      have he0 := List.find?_some h0
      rw [decide_eq_true_eq] at he0
      have he0A := List.mem_of_find?_eq_some h0
      have hkd : Kid e (tstep e.1.1 j.1) e0.1.2.1 (2 * e.2.1 + 1 + s) :=
        ⟨s, j, hj, hjt, rfl, by rw [he0, hei], rfl⟩
      have hpos0 : e0.2.1 = 2 * e.2.1 + 1 + s := by
        rw [← qpos_node A.1 hA I.len _ _ _ (I.node e0 he0A),
          qpos_kid A.1 hA e heA (I.len e heA) _ _ _ hkd]
      have he0i : e0.1.2.1.1 = i := by rw [he0]
      refine ⟨?_, fun c hc => ?_⟩
      · rw [hFfind _ _ (fun x hx => haddr a x hx) e0 h0 he0i (by omega)]
        rfl
      · rw [Option.map_some, Option.some.injEq] at hc
        exact ⟨e0, mem_treeL.2 ⟨he0A, he0i⟩, hc, hpos0, by rw [hj]; rfl⟩
  have hheap : ∀ k, k < M →
      heapR F (tau r.1.1 r.1) k = (heapR l r.1 k).map (fun v => (tau r.1.1 v.1, v.2)) ∧
        ∀ v, heapR l r.1 k = some v → ∃ e ∈ treeL A i, e.1 = v.1 ∧ e.2.1 = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      cases k with
      | zero =>
        refine ⟨by simp [heapR], fun v hv => ⟨r, hr, ?_, ?_⟩⟩
        · rw [heapR, Option.some.injEq] at hv
          rw [← hv]
        · rw [← qpos_node A.1 hA I.len _ _ _ (I.node r (mem_treeL.1 hr).1), qpos, ite_eq_left hr0]
      | succ k =>
        have hp : parent (k + 1) < k + 1 := by unfold parent; omega
        obtain ⟨h1, h2⟩ := ih _ hp (hp.trans hk)
        have hs : childNo (k + 1) < 2 := by unfold childNo; omega
        rw [heapR, heapR, h1]
        cases hv : heapR l r.1 (parent (k + 1)) with
        | none => exact ⟨rfl, fun v h => by simp at h⟩
        | some v =>
          obtain ⟨e, he, hev, hek⟩ := h2 v hv
          have hsum : 2 * e.2.1 + 1 + childNo (k + 1) = k + 1 := by
            rw [hek]
            unfold parent childNo
            omega
          obtain ⟨hc1, hc2⟩ := hchild e he _ hs (by omega)
          rw [Option.map_some, Option.bind_some, Option.bind_some, ← hev]
          refine ⟨?_, fun u hu => ?_⟩
          · rw [hc1, Option.map_map, Option.map_map]
            rfl
          · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hu
            obtain ⟨e', he', hec, hek', _⟩ := hc2 c hc
            exact ⟨e', he', hec, hek'.trans hsum⟩
  have hfirst : ∀ e ∈ treeL A i, e.2.1 < M → isFirstR F (tau r.1.1 e.1) = isFirstR l e.1 := by
    intro e he hem
    obtain ⟨heA, hei⟩ := mem_treeL.1 he
    obtain ⟨e0, h0⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨e, heA, by simp⟩ :
        (A.1.find? fun x => decide (x.1.1 = e.1.1)).isSome)
    have he0 := List.find?_some h0
    rw [decide_eq_true_eq] at he0
    have he0A := List.mem_of_find?_eq_some h0
    have hR : ∀ b ∈ A.1, b.1 ∈ P.2 := fun b hb => by
      rw [I.recs]
      exact List.mem_map_of_mem hb
    have he0i : e0.1.2.1.1 = i := (I.site e0.1 (hR _ he0A) e.1 (hR _ heA) he0).trans hei
    have he0pos : e0.2.1 ≤ e.2.1 := by
      have h2 := find_filter _ (fun e : Ent d n => decide (e.1.2.1.1 = i)) e0 _ h0
        (by simpa using he0i)
      change (treeL A i).find? _ = some e0 at h2
      obtain ⟨_, as, bs, hab, has⟩ := List.find?_eq_some_iff_append.1 h2
      have hs := sorted_tree I i
      rw [hab, List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons] at hs
      have h3 := he
      rw [hab, List.mem_append, List.mem_cons] at h3
      rcases h3 with h3 | rfl | h3
      · have := has e h3
        simp at this
      · exact le_rfl
      · exact (hs.2.1.1 _ (List.mem_map_of_mem (f := fun e : Ent d n => e.2.1) h3)).le
    have hsite : ∀ x ∈ treeL A i,
        decide ((tau r.1.1 x.1).1 = e.1.1 - r.1.1) = decide (x.1.1 = e.1.1) :=
      fun x _ => decide_eq_decide.2 sub_left_inj
    have h1 := hFfind (fun c => decide (c.1 = e.1.1 - r.1.1)) _ hsite e0 h0 he0i
      (lt_of_le_of_lt he0pos hem)
    have h2 : l.find? (fun c => decide (c.1 = e.1.1)) = some e0.1 := by
      rw [hl, List.find?_map, show ((fun c : Rec d n => decide (c.1 = e.1.1)) ∘ Prod.fst)
        = fun x : Ent d n => decide (x.1.1 = e.1.1) from rfl, h0, Option.map_some]
    have ht : (tau r.1.1 e.1).1 = e.1.1 - r.1.1 := rfl
    unfold isFirstR
    rw [ht, h1, h2, Option.map_some, Option.map_some]
    refine decide_eq_decide.2 ?_
    rw [Option.some.injEq, Option.some.injEq]
    change ((0 : ℕ), e0.1.2.1.2) = (0, e.1.2.1.2) ↔ _
    exact ⟨fun h => Prod.ext (he0i.trans hei.symm) (Prod.mk.inj h).2, fun h => by rw [h]⟩
  have haxes : axesR F (tau r.1.1 r.1) H = axesR l r.1 H := by
    unfold axesR
    refine Finset.biUnion_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [(hheap k (by omega)).1]
    cases heapR l r.1 k <;> rfl
  have hforest : forestR H F (tau r.1.1 r.1) = forestR H l r.1 := by
    funext k
    unfold forestR
    by_cases hk : k < 2 ^ H - 1
    swap
    · simp only [ite_eq_right hk]
    simp only [ite_eq_left hk]
    obtain ⟨h1, h2⟩ := hheap k (by omega)
    rw [h1, haxes, Option.map_map]
    refine Option.map_congr fun v hv => ?_
    obtain ⟨e, he, hev, hek⟩ := h2 v hv
    have hc : ∀ s, s < 2 → (childR F (tau r.1.1 e.1) s).isSome = (childR l e.1 s).isSome := by
      intro s hs
      rw [(hchild e he s hs (by omega)).1, Option.isSome_map]
    simp only [Function.comp_apply, ← hev, hfirst e he (by omega), hc 0 (by norm_num),
      hc 1 (by norm_num)]
    rfl
  unfold stateR
  rw [hforest]

/-- At the end of the run, without a deferral in the tree, every completion of the draws gives the
state of the root. -/
private lemma final_value (I : EpochInv.Inv P A) (hA : (A.1.map fun e => e.1.2.1).Nodup)
    (hdone : P.1.forest = false) (hi : i ∉ A.2) (r : Ent d n) (hr : r ∈ treeL A i)
    (hr0 : r.1.2.1.2 = []) (V : State H → ℝ) (h : ℕ → Drw d) :
    rootSum H V (freeRecs (n := n) H (mix i A.1 h))
      = vR V (stateR H (A.1.map Prod.fst) r.1) := by
  have hF : freeRecs (n := n) H (mix i A.1 h)
      = ((treeL A i).filter fun e => decide (e.2.1 < 2 ^ (H + 1) - 1)).map
          fun e => tau r.1.1 e.1 := by
    rw [freeRecs, free_fold I hA hdone hi r hr hr0, List.map_map]
    rfl
  obtain ⟨q, hq, hq0, e⟩ := free_root (n := n) H V (mix i A.1 h)
  rw [e, hF]
  rw [hF] at hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
  have hx' := (List.mem_filter.1 hx).1
  have hxr : x = r := by
    refine List.inj_on_of_nodup_map hA (mem_treeL.1 hx').1 (mem_treeL.1 hr).1 ?_
    exact Prod.ext ((mem_treeL.1 hx').2.trans (mem_treeL.1 hr).2.symm) (hq0.trans hr0.symm)
  rw [hxr, stateR_free I hA r hr hr0]

end Final

/-! ## The mean -/

private lemma augStep_indep (H : ℕ) (P : Exp d n × List (Rec d n))
    (A : List (Ent d n) × List ℕ) (g : ℕ → Drw d) :
    usedN (dstep g H P) = usedN P + 1 ∨ ∀ D D', augStep H P D A = augStep H P D' A := by
  classical
  rcases hq : P.1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · exact Or.inr fun D D' => by simp only [augStep, hq]
  by_cases hf : P.1.forest = true
  · by_cases ha : P.1.accepts H y w
    · left
      simp only [dstep, hq, ite_eq_left hf, ite_eq_left ha, usedN]
      rw [Finset.sum_update_of_mem (Finset.mem_univ y),
        ← Finset.add_sum_erase _ P.1.cnt (Finset.mem_univ y), Finset.sdiff_singleton_eq_erase]
      omega
    · exact Or.inr fun D D' => by simp only [augStep, hq, ite_eq_left hf, ite_eq_right ha]
  · exact Or.inr fun D D' => by simp only [augStep, hq, ite_eq_right hf]

private lemma aug_adapted (α : Torus d n →₀ ℕ) (H N : ℕ) (g g₁ : ℕ → Drw d)
    (h : ∀ i < usedN (stateN α H N g), g₁ i = g i) : ∀ m ≤ N, aug α H g₁ m = aug α H g m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    change augStep H (stateN α H m g₁) (g₁ (usedN (stateN α H m g₁))) (aug α H g₁ m)
      = augStep H (stateN α H m g) (g (usedN (stateN α H m g))) (aug α H g m)
    rw [dstep_adapted α H N g g₁ h m (by omega), ih (by omega)]
    rcases augStep_indep H (stateN α H m g) (aug α H g m) g with h1 | h2
    · rw [h]
      have h3 := usedN_mono α H g hm
      simp only [stateN_succ α H m] at h3
      omega
    · exact h2 _ _

/-- A function of finitely many draws is measurable. -/
private lemma meas_prefix {γ : Type*} [MeasurableSpace γ] (N : ℕ) (f : (ℕ → Drw d) → γ)
    (hf : ∀ g g₁, (∀ i < N, g₁ i = g i) → f g₁ = f g) : Measurable f := by
  rcases isEmpty_or_nonempty (Drw d) with h | ⟨⟨D₀⟩⟩
  · have : IsEmpty (ℕ → Drw d) := ⟨fun g => h.elim (g 0)⟩
    exact measurable_of_empty _
  let ext : (Fin N → Drw d) → ℕ → Drw d := fun x i => if h : i < N then x ⟨i, h⟩ else D₀
  have hr : Measurable fun (g : ℕ → Drw d) (i : Fin N) => g i :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have e : f = (fun x => f (ext x)) ∘ fun g (i : Fin N) => g i := by
    funext g
    refine (hf g _ fun i hi => ?_).symm
    simp only [ext, dite_eq_left hi]
  rw [e]
  exact (Measurable.of_discrete).comp hr

/-- The next draw is fresh. -/
private lemma lintegral_next (lam r p : ℝ) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (α : Torus d n →₀ ℕ) (H N : ℕ) (G : (ℕ → Drw d) → Drw d → ℝ≥0∞)
    (hG : Measurable (Function.uncurry G))
    (hpast : ∀ g g₁, (∀ i < usedN (stateN α H N g), g₁ i = g i) → G g₁ = G g) :
    ∫⁻ g, G g (g (usedN (stateN α H N g))) ∂drwLaw d lam r p
      = ∫⁻ g, ∫⁻ D, G g D ∂drwOne d lam r p ∂drwLaw d lam r p := by
  have := isProb_drwOne p hd hlam hr
  have h := dstep_fresh lam r p hd hlam hr α H N (fun g g' => G g (g' 0))
    (hG.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))
    (fun g g₁ g' h => by
      show G g₁ (g' 0) = G g (g' 0)
      rw [hpast g g₁ h])
  have e2 : ∀ g : ℕ → Drw d, ∫⁻ g', G g (g' 0) ∂drwLaw d lam r p
      = ∫⁻ D, G g D ∂drwOne d lam r p := fun g => by
    conv_rhs => rw [← Measure.infinitePi_map_eval (fun _ : ℕ => drwOne d lam r p) 0]
    rw [lintegral_map .of_discrete (measurable_pi_apply 0)]
    rfl
  simp only [Nat.add_zero] at h
  rw [h, lintegral_congr e2]

/-- Drawing one coordinate again keeps a product law. -/
private lemma map_redraw {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    (k : ℕ) : (ν.prod (Measure.infinitePi fun _ : ℕ => ν)).map
      (fun q => Function.update q.2 k q.1) = Measure.infinitePi fun _ : ℕ => ν := by
  classical
  have hm : Measurable fun q : β × (ℕ → β) => Function.update q.2 k q.1 := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = k
    · subst h
      simp only [Function.update_self]
      exact measurable_fst
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_snd
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun q : β × (ℕ → β) => Function.update q.2 k q.1) ⁻¹' Set.pi ↑s t
      = (if k ∈ s then t k else Set.univ) ×ˢ Set.pi ↑(s.erase k) t := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · split_ifs with hk
        · simpa using h k hk
        · trivial
      · simpa [Function.update_of_ne hi.1] using h i hi.2
    · rintro ⟨h1, h2⟩ i hi
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_left hi] at h1
        simpa using h1
      · rw [Function.update_of_ne hik]
        exact h2 i ⟨hik, hi⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i]
  split_ifs with hk
  · exact Finset.mul_prod_erase s (fun i => ν (t i)) hk
  · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem hk]

private lemma lintegral_redraw {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (k : ℕ) (f : (ℕ → β) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ D, ∫⁻ h, f (Function.update h k D) ∂(Measure.infinitePi fun _ : ℕ => ν) ∂ν
      = ∫⁻ h, f h ∂(Measure.infinitePi fun _ : ℕ => ν) := by
  have hm : Measurable fun q : β × (ℕ → β) => Function.update q.2 k q.1 := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = k
    · subst h
      simp only [Function.update_self]
      exact measurable_fst
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_snd
  conv_rhs => rw [← map_redraw ν k]
  rw [lintegral_map hf hm]
  exact (lintegral_prod _ (hf.comp hm).aemeasurable).symm

private lemma meas_mix (i : ℕ) (l : List (Ent d n)) : Measurable (mix (d := d) i l) := by
  refine Measurable.of_eval fun k => ?_
  unfold mix
  cases l.find? fun e => decide (e.1.2.1.1 = i ∧ e.2.1 = k) with
  | none => exact measurable_pi_apply k
  | some e => exact measurable_const

private lemma meas_free (H : ℕ) (V : State H → ℝ) :
    Measurable fun h : ℕ → Drw d => rootSum H V (freeRecs (n := n) H h) := by
  refine meas_prefix (2 ^ (H + 1) - 1) _ fun g g₁ h => ?_
  have e : ∀ m ≤ 2 ^ (H + 1) - 1, (List.range m).foldl (freeStep (n := n) g₁) []
      = (List.range m).foldl (freeStep g) [] := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, freeStep, h m (by omega)]
  rw [freeRecs, e _ le_rfl]
  rfl

private lemma abs_vR {H : ℕ} (V : State H → ℝ) (B : ℝ) (hB : 0 ≤ B) (hV : ∀ t, |V t| ≤ B)
    (t : RawState H) : |vR V t| ≤ B := by
  unfold vR
  split_ifs
  · exact hV _
  · simpa using hB

private lemma abs_free (H : ℕ) (V : State H → ℝ) (B : ℝ) (hB : 0 ≤ B) (hV : ∀ t, |V t| ≤ B)
    (h : ℕ → Drw d) : |rootSum H V (freeRecs (n := n) H h)| ≤ B := by
  obtain ⟨q, _, _, e⟩ := free_root (n := n) H V h
  rw [e]
  exact abs_vR V B hB hV _

/-- The mean of the reward of the tree without deferrals, plus `B`, given the entries. -/
noncomputable def Phi (lam r p : ℝ) (n H : ℕ) (V : State H → ℝ) (B : ℝ) (i : ℕ)
    (l : List (Ent d n)) : ℝ≥0∞ :=
  ∫⁻ h, ENNReal.ofReal (rootSum H V (freeRecs (n := n) H (mix i l h)) + B) ∂drwLaw d lam r p

private lemma main (hRec : RecordStmt) (lam r p : ℝ) (hd : 0 < d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (α : Torus d n →₀ ℕ) (H : ℕ) (hH : 1 ≤ H) (V : State H → ℝ)
    (B : ℝ) (i N : ℕ) :
    ∫⁻ g, Phi lam r p n H V B i (aug α H g (N + 1)).1 ∂drwLaw d lam r p
      = ∫⁻ g, Phi lam r p n H V B i (aug α H g N).1 ∂drwLaw d lam r p := by
  classical
  have := isProb_drwOne p hd hlam hr
  have hw : ∀ l : List (Ent d n), Measurable fun h : ℕ → Drw d =>
      ENNReal.ofReal (rootSum H V (freeRecs (n := n) H (mix i l h)) + B) := fun l =>
    (((meas_free H V).comp (meas_mix i l)).add_const B).ennreal_ofReal
  have hG : Measurable (Function.uncurry fun (g : ℕ → Drw d) (D : Drw d) =>
      Phi lam r p n H V B i (augStep H (stateN α H N g) D (aug α H g N)).1) := by
    refine measurable_from_prod_countable_left fun D => ?_
    refine meas_prefix N _ fun g g₁ h => ?_
    have h' : ∀ j < usedN (stateN α H N g), g₁ j = g j := fun j hj =>
      h j (lt_of_lt_of_le hj (usedN_le α H N g))
    simp only [Function.uncurry]
    rw [dstep_adapted α H N g g₁ h' N le_rfl, aug_adapted α H N g g₁ h' N le_rfl]
  refine (lintegral_next lam r p hd hlam hr α H N _ hG fun g g₁ h => ?_).trans
    (lintegral_congr fun g => ?_)
  · funext D
    rw [dstep_adapted α H N g g₁ h N le_rfl, aug_adapted α H N g g₁ h N le_rfl]
  have I := inv_run hRec α H hH g N
  have hl : IsProbabilityMeasure (drwLaw d lam r p) := by rw [drwLaw_eq]; infer_instance
  rcases hq : (stateN α H N g).1.queue with _ | ⟨⟨y, w⟩, rest⟩
  · simp only [augStep, hq]
    rw [lintegral_const, measure_univ, mul_one]
  by_cases hf : (stateN α H N g).1.forest = true
  swap
  · simp only [augStep, hq, ite_eq_right hf]
    rw [lintegral_const, measure_univ, mul_one]
  by_cases ha : (stateN α H N g).1.accepts H y w
  swap
  · simp only [augStep, hq, ite_eq_left hf, ite_eq_right ha]
    rw [lintegral_const, measure_univ, mul_one]
  simp only [augStep, hq, ite_eq_left hf, ite_eq_left ha]
  set l := (aug α H g N).1 with hldef
  set k := qpos l w with hk
  have hfind : ∀ (D : Drw d) (o : Out d) (h : ℕ → Drw d), w.1 ≠ i →
      mix i (l ++ [((y, w, o), k, D)]) h = mix i l h := by
    intro D o h hne
    funext m
    unfold mix
    rw [List.find?_append, List.find?_cons_of_neg (by simp [hne]), List.find?_nil, Option.or_none]
  by_cases hwi : w.1 = i
  swap
  · have e : ∀ D, Phi lam r p n H V B i
        (l ++ [((y, w, dout (fun _ => D) (stateN α H N g).1 y), k, D)])
        = Phi lam r p n H V B i l := fun D => by
      unfold Phi
      exact lintegral_congr fun h => by rw [hfind _ _ h hwi]
    rw [lintegral_congr e, lintegral_const, measure_univ, mul_one]
  have hnone : ∀ e ∈ l, ¬ (e.1.2.1.1 = i ∧ e.2.1 = k) := by
    intro e he ⟨h1, h2⟩
    have hs := I.srt i
    rw [ite_eq_left hf, hq, List.filter_cons_of_pos (by simpa using hwi), List.map_cons,
      List.pairwise_append] at hs
    have h3 : e.2.1 < k :=
      hs.2.2 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨he, by simpa using h1⟩)) k
        List.mem_cons_self
    omega
  have hupd : ∀ (D : Drw d) (o : Out d) (h : ℕ → Drw d),
      mix i (l ++ [((y, w, o), k, D)]) h = mix i l (Function.update h k D) := by
    intro D o h
    funext m
    unfold mix
    rw [List.find?_append]
    by_cases hm : m = k
    · subst hm
      have h0 : l.find? (fun e => decide (e.1.2.1.1 = i ∧ e.2.1 = k)) = none :=
        List.find?_eq_none.2 fun e he => by simpa using hnone e he
      rw [h0, List.find?_cons_of_pos (by simp [hwi]), Option.none_or, Option.elim_some,
        Option.elim_none, Function.update_self]
    · rw [List.find?_cons_of_neg (by simp [Ne.symm hm]), List.find?_nil, Option.or_none,
        Function.update_of_ne hm]
  have e : ∀ D, Phi lam r p n H V B i
      (l ++ [((y, w, dout (fun _ => D) (stateN α H N g).1 y), k, D)])
      = ∫⁻ h, ENNReal.ofReal (rootSum H V (freeRecs (n := n) H
          (mix i l (Function.update h k D))) + B) ∂drwLaw d lam r p := fun D => by
    unfold Phi
    exact lintegral_congr fun h => by rw [hupd]
  rw [lintegral_congr e, drwLaw_eq]
  unfold Phi
  rw [drwLaw_eq]
  exact lintegral_redraw (drwOne d lam r p) k _ (hw l)

private lemma length_le {β γ : Type*} [Fintype γ] [DecidableEq γ] (l : List β) (f : β → γ) (M : ℕ)
    (h : ∀ x, (l.filter fun q => decide (f q = x)).length ≤ M) :
    l.length ≤ Fintype.card γ * M := by
  have e : l.length = ∑ x : γ, (l.filter fun q => decide (f q = x)).length := by
    clear h
    induction l with
    | nil => simp
    | cons a l ih =>
      have : ∀ x : γ, ((a :: l).filter fun q => decide (f q = x)).length
          = (if f a = x then 1 else 0) + (l.filter fun q => decide (f q = x)).length := by
        intro x
        by_cases hx : f a = x
        · simp [hx, Nat.add_comm]
        · simp [hx]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← ih, List.length_cons]
      omega
  rw [e]
  calc ∑ x : γ, (l.filter fun q => decide (f q = x)).length ≤ ∑ _x : γ, M :=
        Finset.sum_le_sum fun x _ => h x
    _ = Fintype.card γ * M := by simp

/-- Every tree with a record has a root. -/
private lemma has_root {P : Exp d n × List (Rec d n)} {A : List (Ent d n) × List ℕ}
    (I : EpochInv.Inv P A) (i : ℕ) : ∀ (m : ℕ) (e : Ent d n), e ∈ treeL A i → e.1.2.1.2.length = m →
      ∃ r ∈ treeL A i, r.1.2.1.2 = [] := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro e he hm
    obtain ⟨heA, hei⟩ := mem_treeL.1 he
    rcases I.node e heA with ⟨h0, _⟩ | ⟨q, hq, s, j, _, _, _, hw, _⟩
    · exact ⟨e, he, h0⟩
    have h1 : q.1.2.1.1 = i := by rw [← hei, hw]
    have h2 : q.1.2.1.2.length < m := by
      rw [← hm, hw]
      simp
    exact ih _ h2 q (mem_treeL.2 ⟨hq, h1⟩) rfl

end RootRec

open RootRec EpochInv in
theorem RootStmt_holds : RootStmt := by
  intro hExp hLazy hRec hIdeal lam hlam H hH
  obtain ⟨d₀, hL⟩ := hIdeal lam hlam H hH
  obtain ⟨M, hM⟩ := hExp H
  refine ⟨2, by norm_num, max d₀ 1, fun d hd => ?_⟩
  obtain ⟨n₀, hL'⟩ := hL d (le_trans (le_max_left _ _) hd)
  refine ⟨n₀, fun n hn => ?_⟩
  intro r p hr hp α V B hB hV hpi
  classical
  have hd0 : 0 < d := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hd)
  have := isProb_drwOne (d := d) p hd0 hlam hr
  have hlaw : IsProbabilityMeasure (drwLaw d lam r p) := by rw [drwLaw_eq]; infer_instance
  have hfree : ∫ h, rootSum H V (freeRecs (n := n) H h) ∂drwLaw d lam r p = 0 :=
    ((hL' n hn r p hr ⟨hp.1, hp.2.le⟩ V).1).trans hpi
  obtain ⟨obs, hobs, hfin, hae⟩ := hLazy hExp H d n lam r p hd0 hlam hr hp α
  set N0 := Fintype.card (Torus d n) * M with hN0
  -- the records are bounded
  let : MeasurableSpace (List (Rec d n) × ℕ) := ⊤
  have : DiscreteMeasurableSpace (List (Rec d n) × ℕ) := ⟨fun _ => trivial⟩
  have mX : Measurable obs := measurable_to_countable' fun c => (hobs c).1
  have mY : Measurable fun g : ℕ → Drw d => obsD α H g :=
    measurable_to_countable' fun c => (hobs c).2.1
  have hmap : (lawT d n lam r p).map obs = (drwLaw d lam r p).map fun g => obsD α H g := by
    refine Measure.ext_of_singleton fun c => ?_
    rw [Measure.map_apply mX (measurableSet_singleton c),
      Measure.map_apply mY (measurableSet_singleton c)]
    exact (hobs c).2.2
  have hlen : ∀ᵐ g ∂drwLaw d lam r p, (obsD α H g).1.length ≤ N0 := by
    have h1 : ∀ᵐ κ ∂lawT d n lam r p, (obs κ).1.length ≤ N0 := by
      filter_upwards [hae, hM d n lam r p hd0 hlam hr hp α] with κ h1 h2
      have h3 : (explo α H κ).acc.length ≤ N0 :=
        length_le _ Prod.fst M fun x => h2.2.2.2 x
      rw [h1.1, List.length_map] at h3
      exact h3
    have hS : MeasurableSet {c : List (Rec d n) × ℕ | c.1.length ≤ N0} := .of_discrete
    have h2 := (ae_map_iff mX.aemeasurable hS).2 h1
    rw [hmap] at h2
    exact (ae_map_iff mY.aemeasurable hS).1 h2
  have hgood : ∀ᵐ g ∂drwLaw d lam r p, (∃ N, (stateN α H N g).1.done) ∧
      (obsD α H g).1.length ≤ N0 := by
    filter_upwards [hfin, hlen] with g h1 h2
    exact ⟨h1, h2⟩
  -- the run stays where it finishes
  have hstay : ∀ (g : ℕ → Drw d) (N0' : ℕ), (stateN α H N0' g).1.done → ∀ N, N0' ≤ N →
      stateN α H N g = stateN α H N0' g ∧ aug α H g N = aug α H g N0' := by
    intro g N1 h N hN
    induction N, hN using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ N _ ih =>
      obtain ⟨hq, hf, hb⟩ := h
      constructor
      · rw [stateN_succ, ih.1]
        simp [dstep, hq, hf, hb]
      · change augStep H (stateN α H N g) _ (aug α H g N) = _
        rw [ih.1, ih.2]
        simp [augStep, hq]
  set Φ : ℕ → ℕ → (ℕ → Drw d) → ℝ≥0∞ := fun i N g =>
    RootRec.Phi lam r p n H V B i (aug α H g N).1 with hΦ
  have mΦ : ∀ i N, Measurable (Φ i N) := by
    intro i N
    refine meas_prefix N _ fun g g₁ h => ?_
    have h' : ∀ j < usedN (stateN α H N g), g₁ j = g j := fun j hj =>
      h j (lt_of_lt_of_le hj (usedN_le α H N g))
    simp only [hΦ]
    rw [aug_adapted α H N g g₁ h' N le_rfl]
  have hΦle : ∀ i N g, Φ i N g ≤ ENNReal.ofReal (2 * B) := by
    intro i N g
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (2 * B)) fun h => ?_).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
    refine ENNReal.ofReal_le_ofReal ?_
    have := (abs_le.1 (abs_free (n := n) H V B hB hV (mix i (aug α H g N).1 h))).2
    linarith
  have intfree : Integrable (fun h => rootSum H V (freeRecs (n := n) H h)) (drwLaw d lam r p) :=
    .of_bound (meas_free H V).aestronglyMeasurable B
      (ae_of_all _ fun h => by rw [Real.norm_eq_abs]; exact abs_free H V B hB hV h)
  have hPhinil : ∀ (i : ℕ) (l : List (Ent d n)), (∀ e ∈ l, e.1.2.1.1 ≠ i) →
      RootRec.Phi lam r p n H V B i l = ENNReal.ofReal B := by
    intro i l h
    have e : ∀ h' : ℕ → Drw d, mix i l h' = h' := by
      intro h'
      funext k
      have h0 : l.find? (fun e => decide (e.1.2.1.1 = i ∧ e.2.1 = k)) = none :=
        List.find?_eq_none.2 fun e he => by simp [h e he]
      rw [mix, h0, Option.elim_none]
    unfold RootRec.Phi
    simp only [e]
    have i1 : Integrable (fun h => rootSum H V (freeRecs (n := n) H h) + B) (drwLaw d lam r p) :=
      intfree.add (integrable_const B)
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun h => ?_),
      integral_add intfree (integrable_const B), hfree, zero_add,
      integral_const, probReal_univ, one_smul]
    have := (abs_le.1 (abs_free (n := n) H V B hB hV h)).1
    change 0 ≤ _ + B
    linarith
  have hmean : ∀ i N, ∫⁻ g, Φ i N g ∂drwLaw d lam r p = ENNReal.ofReal B := by
    intro i N
    induction N with
    | zero =>
      have e : ∀ g, Φ i 0 g = ENNReal.ofReal B := fun g => hPhinil i _ (by simp [aug])
      rw [lintegral_congr e, lintegral_const, measure_univ, mul_one]
    | succ N ih => exact (main hRec lam r p hd0 hlam hr α H hH V B i N).trans ih
  -- the end of the run
  set Φf : ℕ → (ℕ → Drw d) → ℝ≥0∞ := fun i g => Filter.liminf (fun N => Φ i N g) Filter.atTop
    with hΦf
  have mΦf : ∀ i, Measurable (Φf i) := fun i => Measurable.liminf fun N => mΦ i N
  have hΦfle : ∀ i g, Φf i g ≤ ENNReal.ofReal (2 * B) := fun i g =>
    Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun N => hΦle i N g)
  have hfinal : ∀ g N1, (stateN α H N1 g).1.done → ∀ i,
      Φf i g = Φ i N1 g ∧ Filter.Tendsto (fun N => Φ i N g) Filter.atTop (nhds (Φ i N1 g)) := by
    intro g N1 h i
    have hev : ∀ᶠ N in Filter.atTop, Φ i N g = Φ i N1 g :=
      Filter.eventually_atTop.2 ⟨N1, fun N hN => by simp only [hΦ, (hstay g N1 h N hN).2]⟩
    have ht : Filter.Tendsto (fun N => Φ i N g) Filter.atTop (nhds (Φ i N1 g)) :=
      tendsto_const_nhds.congr' (hev.mono fun N h => h.symm)
    exact ⟨ht.liminf_eq, ht⟩
  have hmeanf : ∀ i, ∫⁻ g, Φf i g ∂drwLaw d lam r p = ENNReal.ofReal B := by
    intro i
    have h1 : Filter.Tendsto (fun N => ∫⁻ g, Φ i N g ∂drwLaw d lam r p) Filter.atTop
        (nhds (∫⁻ g, Φf i g ∂drwLaw d lam r p)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (2 * B))
        (fun N => mΦ i N) (fun N => ae_of_all _ fun g => hΦle i N g) ?_ ?_
      · rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_ne_top
      · filter_upwards [hgood] with g hg
        obtain ⟨N1, h⟩ := hg.1
        rw [(hfinal g N1 h i).1]
        exact (hfinal g N1 h i).2
    simp only [hmean] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  set X : ℕ → (ℕ → Drw d) → ℝ := fun i g => (Φf i g).toReal - B with hX
  have mX' : ∀ i, Measurable (X i) := fun i => (mΦf i).ennreal_toReal.sub_const B
  have hXle : ∀ i g, |X i g| ≤ B := by
    intro i g
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hΦfle i g)
    rw [ENNReal.toReal_ofReal (by linarith)] at h1
    have h2 : 0 ≤ (Φf i g).toReal := ENNReal.toReal_nonneg
    simp only [hX]
    rw [abs_le]
    constructor <;> linarith
  have intX : ∀ i, Integrable (X i) (drwLaw d lam r p) := fun i =>
    .of_bound (mX' i).aestronglyMeasurable B
      (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact hXle i g)
  have hX0 : ∀ i, ∫ g, X i g ∂drwLaw d lam r p = 0 := by
    intro i
    have int : Integrable (fun g => (Φf i g).toReal) (drwLaw d lam r p) :=
      integrable_toReal_of_lintegral_ne_top (mΦf i).aemeasurable
        (by rw [hmeanf]; exact ENNReal.ofReal_ne_top)
    have h1 : ∫ g, (Φf i g).toReal ∂drwLaw d lam r p = B := by
      rw [integral_toReal (mΦf i).aemeasurable
        (ae_of_all _ fun g => lt_of_le_of_lt (hΦfle i g) ENNReal.ofReal_lt_top), hmeanf,
        ENNReal.toReal_ofReal hB]
    simp only [hX]
    rw [integral_sub int (integrable_const B), h1, integral_const, probReal_univ, one_smul,
      sub_self]
  -- the sum over the trees
  set Z : (ℕ → Drw d) → ℝ := fun g => ∑' i, X i g with hZ
  have key : ∀ᵐ g ∂drwLaw d lam r p,
      Filter.Tendsto (fun m => ∑ i ∈ Finset.range m, X i g) Filter.atTop (nhds (Z g)) ∧
      (∀ m, |∑ i ∈ Finset.range m, X i g| ≤ N0 * B) ∧ |Z g| ≤ N0 * B ∧
      |rootSum H V (obsD α H g).1 - Z g| ≤ 2 * B * ((obsD α H g).2 : ℝ) ∧
      |rootSum H V (obsD α H g).1| ≤ N0 * B ∧ (obsD α H g).2 ≤ 2 * N0 := by
    filter_upwards [hgood] with g hg
    obtain ⟨hfin, hlen⟩ := hg
    set N1 := Nat.find hfin with hN1
    have hdone : (stateN α H N1 g).1.done := Nat.find_spec hfin
    have hrun : drun α H g = stateN α H N1 g := by
      unfold drun
      exact dite_eq_left hfin
    have I := inv_run hRec α H hH g N1
    set P := stateN α H N1 g with hP
    set A := aug α H g N1 with hA
    have hobs1 : (obsD α H g).1 = A.1.map Prod.fst := by
      unfold obsD
      rw [hrun]
      exact I.recs
    have hobs2 : (obsD α H g).2 = P.1.defer := by
      unfold obsD
      rw [hrun]
    have hR := hRec d n α H hH g N1
    have hnd : (A.1.map fun e => e.1.2.1).Nodup := by
      have h := hR.2.2.1
      change (P.2.map fun q => q.2.1).Nodup at h
      rw [I.recs, List.map_map] at h
      exact h
    have hAlen : A.1.length ≤ N0 := by
      rw [hobs1, List.length_map] at hlen
      exact hlen
    set T := (A.1.map fun e => e.1.2.1.1).toFinset with hT
    have hTc : T.card ≤ N0 :=
      (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hAlen)
    have hXout : ∀ i ∉ T, X i g = 0 := by
      intro i hi
      have h : Φf i g = ENNReal.ofReal B := by
        rw [(hfinal g N1 hdone i).1]
        exact hPhinil i _ fun e he h =>
          hi (List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, h⟩))
      simp only [hX, h, ENNReal.toReal_ofReal hB, sub_self]
    have hsum : ∀ m, ∑ i ∈ Finset.range m, X i g = ∑ i ∈ T with i < m, X i g := by
      intro m
      symm
      refine Finset.sum_subset (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
        fun i hi hn => hXout i fun h => hn (Finset.mem_filter.2 ⟨h, Finset.mem_range.1 hi⟩)
    have hbd : ∀ S : Finset ℕ, S ⊆ T → |∑ i ∈ S, X i g| ≤ N0 * B := by
      intro S hS
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ => hXle i g).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hS).trans hTc) hB
    have hlim : Filter.Tendsto (fun m => ∑ i ∈ Finset.range m, X i g) Filter.atTop
        (nhds (∑ i ∈ T, X i g)) := by
      refine tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ?_)
      refine Filter.eventually_atTop.2 ⟨T.sup id + 1, fun m hm => ?_⟩
      dsimp only
      rw [hsum m, Finset.filter_true_of_mem]
      intro i hi
      exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) hm
    have hZg : Z g = ∑ i ∈ T, X i g := tsum_eq_sum hXout
    set l := A.1.map Prod.fst with hl
    set f : ℕ → ℝ := fun i => (l.map fun q => if q.2.1.1 = i then
      (if q.2.1.2 = [] then vR V (stateR H l q) else 0) else 0).sum with hf
    have hroot : rootSum H V l = ∑ i ∈ T, f i := by
      refine sum_by_tree (fun q : Rec d n => q.2.1.1) _ T l fun q hq => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩)
    have hfi : ∀ i ∈ T, |f i| ≤ B ∧ (i ∉ A.2 → f i = X i g) := by
      intro i hi
      obtain ⟨e, he, hei⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
      obtain ⟨rt, hrt, hrt0⟩ := has_root I i _ e (mem_treeL.2 ⟨he, hei⟩) rfl
      obtain ⟨hrtA, hrti⟩ := mem_treeL.1 hrt
      have hfv : f i = vR V (stateR H l rt.1) := by
        have hln : l.Nodup := by
          refine List.Nodup.of_map (fun q => q.2.1) ?_
          rw [hl, List.map_map]
          exact hnd
        refine (sum_single l hln rt.1 (List.mem_map_of_mem hrtA) _ fun q hq hne => ?_).trans ?_
        · split_ifs with h1 h2
          swap
          · rfl
          swap
          · rfl
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
          refine absurd (congrArg Prod.fst (List.inj_on_of_nodup_map hnd hx hrtA ?_)) hne
          exact Prod.ext (h1.trans hrti.symm) (h2.trans hrt0.symm)
        · rw [ite_eq_left hrti, ite_eq_left hrt0]
      refine ⟨by rw [hfv]; exact abs_vR V B hB hV _, fun hi2 => ?_⟩
      have h1 : Φf i g = ENNReal.ofReal (f i + B) := by
        rw [(hfinal g N1 hdone i).1]
        simp only [hΦ, RootRec.Phi, ← hA]
        have e : ∀ h : ℕ → Drw d, rootSum H V (freeRecs (n := n) H (mix i A.1 h)) = f i :=
          fun h => by rw [final_value I hnd hdone.2.1 hi2 rt hrt hrt0 V h, hfv]
        simp only [e]
        rw [lintegral_const, measure_univ, mul_one]
      have h2 : 0 ≤ f i + B := by
        have := (abs_le.1 (abs_vR V B hB hV (stateR H l rt.1))).1
        rw [hfv]
        linarith
      simp only [hX, h1, ENNReal.toReal_ofReal h2]
      ring
    have hdiff : |rootSum H V l - ∑ i ∈ T, X i g| ≤ 2 * B * (P.1.defer : ℝ) := by
      rw [hroot, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ i ∈ T, |f i - X i g| ≤ if i ∈ A.2.toFinset then 2 * B else 0 := by
        intro i hi
        split_ifs with h
        · calc |f i - X i g| ≤ |f i| + |X i g| := abs_sub _ _
            _ ≤ B + B := add_le_add (hfi i hi).1 (hXle i g)
            _ = 2 * B := by ring
        · rw [(hfi i hi).2 (fun h' => h (List.mem_toFinset.2 h')), sub_self, abs_zero]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have h2 : (T ∩ A.2.toFinset).card ≤ P.1.defer :=
        (Finset.card_le_card Finset.inter_subset_right).trans
          ((List.toFinset_card_le _).trans I.dlen)
      exact_mod_cast h2
    refine ⟨hZg ▸ hlim, fun m => ?_, hZg ▸ hbd T subset_rfl, ?_, ?_, ?_⟩
    · rw [hsum m]
      exact hbd _ (Finset.filter_subset _ _)
    · rw [hobs1, hobs2, hZg]
      exact hdiff
    · rw [hobs1, hroot]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i hi => (hfi i hi).1).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTc) hB
    · have h := hR.2.1
      change P.1.defer ≤ 2 * P.2.length at h
      rw [I.recs, List.length_map] at h
      rw [hobs2]
      omega
  -- the mean of the sum over the trees vanishes
  have mZ : AEStronglyMeasurable Z (drwLaw d lam r p) :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun m => (Finset.measurable_sum _ fun i _ => mX' i).aestronglyMeasurable)
      (key.mono fun g h => h.1)
  have intZ : Integrable Z (drwLaw d lam r p) :=
    .of_bound mZ (N0 * B) (key.mono fun g h => by rw [Real.norm_eq_abs]; exact h.2.2.1)
  have hZ0 : ∫ g, Z g ∂drwLaw d lam r p = 0 := by
    have h1 : Filter.Tendsto (fun m => ∫ g, ∑ i ∈ Finset.range m, X i g ∂drwLaw d lam r p)
        Filter.atTop (nhds (∫ g, Z g ∂drwLaw d lam r p)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (N0 : ℝ) * B)
        (fun m => (Finset.measurable_sum _ fun i _ => mX' i).aestronglyMeasurable)
        (integrable_const _) (fun m => key.mono fun g h => ?_) (key.mono fun g h => h.1)
      rw [Real.norm_eq_abs]
      exact h.2.1 m
    have h2 : ∀ m, ∫ g, ∑ i ∈ Finset.range m, X i g ∂drwLaw d lam r p = 0 := fun m => by
      rw [integral_finsetSum _ fun i _ => intX i]
      exact Finset.sum_eq_zero fun i _ => hX0 i
    simp only [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have mS : Measurable fun g : ℕ → Drw d => rootSum H V (obsD α H g).1 :=
    (Measurable.of_discrete (f := fun c : List (Rec d n) × ℕ => rootSum H V c.1)).comp mY
  have mD : Measurable fun g : ℕ → Drw d => ((obsD α H g).2 : ℝ) :=
    (Measurable.of_discrete (f := fun c : List (Rec d n) × ℕ => (c.2 : ℝ))).comp mY
  have intS : Integrable (fun g => rootSum H V (obsD α H g).1) (drwLaw d lam r p) :=
    .of_bound mS.aestronglyMeasurable (N0 * B)
      (key.mono fun g h => by rw [Real.norm_eq_abs]; exact h.2.2.2.2.1)
  have intD : Integrable (fun g => ((obsD α H g).2 : ℝ)) (drwLaw d lam r p) :=
    .of_bound mD.aestronglyMeasurable (2 * N0 : ℕ)
      (key.mono fun g h => by rw [Real.norm_natCast]; exact_mod_cast h.2.2.2.2.2)
  calc |∫ g, rootSum H V (obsD α H g).1 ∂drwLaw d lam r p|
      = |∫ g, (rootSum H V (obsD α H g).1 - Z g) ∂drwLaw d lam r p| := by
        rw [integral_sub intS intZ, hZ0, sub_zero]
    _ ≤ ∫ g, |rootSum H V (obsD α H g).1 - Z g| ∂drwLaw d lam r p := abs_integral_le_integral_abs
    _ ≤ ∫ g, 2 * B * ((obsD α H g).2 : ℝ) ∂drwLaw d lam r p :=
        integral_mono_ae (intS.sub intZ).abs (intD.const_mul _) (key.mono fun g h => h.2.2.2.1)
    _ = 2 * B * ∫ g, ((obsD α H g).2 : ℝ) ∂drwLaw d lam r p := integral_const_mul _ _

#print axioms RootStmt_holds

end ArwHighDim.Seeded.Lower.LowerCut
