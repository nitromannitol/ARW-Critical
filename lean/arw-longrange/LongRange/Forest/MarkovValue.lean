/-
For `MarkovPiece`: what the states of the forest keep true, and the value of a state: the sum over
the finished trees of the difference between what a tree gives and its mean, plus what the current
tree is still expected to give beyond that mean.
-/
import LongRange.Forest.MarkovVisit
import LongRange.Forest.MarkovBound
import LongRange.Forest.LinkPiece
import LongRange.Forest.GoodFactsPiece

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB TreeVisits

section Finite

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ## The last bit at a site -/

omit [Fintype G] in
lemma lastBit_succ (t : ℕ → TCell G) (m : ℕ) (x : G) :
    lastBit t (m + 1) x
      = if Present t m ∧ posOf t m = x then some (t m).bit else lastBit t m x := by
  unfold lastBit
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.find?_cons]
  split_ifs with h
  · rw [decide_eq_true h]
    rfl
  · rw [decide_eq_false h]

omit [Fintype G] in
lemma lastBit_congr {t t' : ℕ → TCell G} {m : ℕ} (x : G)
    (h : ∀ j < m, (Present t j ↔ Present t' j) ∧ posOf t j = posOf t' j ∧ (t j).bit = (t' j).bit) :
    lastBit t m x = lastBit t' m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := h m (Nat.lt_succ_self _)
    rw [lastBit_succ, lastBit_succ, ih fun j hj => h j (Nat.lt_succ_of_lt hj)]
    simp only [h1, h2, h3]

omit [Fintype G] in
lemma lastBitBack_eq_lastBit {H m : ℕ} {E : Finset G} {T : ℕ → TCell G} {z : G}
    (hb : ¬ Blocked H E T m z) : lastBitBack H T m z = lastBit T m z := by
  have key : ∀ (p q : ℕ → Bool) (l : List ℕ), (∀ j ∈ l, p j = q j) → l.find? p = l.find? q := by
    intro p q l h
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
        ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
  unfold lastBitBack lastBit
  refine congrArg _ (key _ _ _ fun j hj => ?_)
  have hj' : j < m := List.mem_range.1 (List.mem_reverse.1 hj)
  refine decide_eq_decide.2 ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  by_contra hu
  exact hb (Or.inr ⟨j, hj', h.1, h.2, hu⟩)

/-! ## What the state keeps true -/

/-- The bits of the current tree are the bits of the state. -/
def Bits (σ : PState G) : Prop :=
  ∀ e, σ.cur = some e → ∀ z, z - e.root ∉ e.seen →
    lastBit e.tree e.next (z - e.root) = if z ∈ σ.used then some (σ.bit z) else none

/-- The deferred jumps of a tree are few, and are stored with trees below `numBound`. -/
def Few (H : ℕ) (e : Epoch G) : Prop :=
  (∀ b ∈ e.blocked, b.1 < numBound H (Fintype.card G) ∧
      ∀ i, numBound H (Fintype.card G) ≤ i → b.2.1 i = blank) ∧
    e.blocked.length + ∑ i ∈ Finset.range (numBound H (Fintype.card G)), ((e.tree i).kids : ℕ)
      ≤ 2 * e.next

/-- Everything which is kept. -/
def Kept (H : ℕ) (σ : PState G) : Prop :=
  Inv H σ ∧ Bits σ ∧ ∀ e ∈ allTrees σ, Few H e

lemma kept_start (H : ℕ) (a : G → Bool) (β : G → ℕ) : Kept H (start a β) :=
  ⟨inv_start H a β, fun e he => by simp [start] at he, fun e he => by simp [start, allTrees] at he⟩

omit [Fintype G] in
lemma todo_ne_nil {e : Epoch G} (hc : CurOK e) (h2 : 2 ≤ e.next) (hp : Present e.tree e.next) :
    e.todo (e.next / 2) ≠ [] := by
  intro hnil
  obtain ⟨hpv, hk⟩ := parent_of_present h2 hp
  have hvm : e.next / 2 < e.next := by omega
  have hfree : (({2 * (e.next / 2), 2 * (e.next / 2) + 1} : Finset ℕ).filter
      fun c => c < e.next ∧ Present e.tree c).card ≤ e.next % 2 := by
    rcases Nat.mod_two_eq_zero_or_one e.next with h0 | h1
    · rw [h0, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc' h'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      omega
    · rw [h1, Finset.card_le_one]
      intro c hc' d hd'
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hc' hd'
      omega
  have hlen := (hc.2 _ hvm).1 hpv
  rw [hnil, List.length_nil] at hlen
  omega

/-- A new root. -/
lemma kept_root {H : ℕ} {s : MStacks G} {σ : PState G} {x : G} {w : List G}
    (hF : ∀ e ∈ allTrees σ, Few H e) :
    Bits (rootStep s σ x w) ∧ ∀ e ∈ allTrees (rootStep s σ x w), Few H e := by
  refine ⟨fun e he z hz => ?_, fun e he => ?_⟩
  · obtain rfl := Option.some.inj he
    have hzu : z ∉ σ.used := fun h => hz (Finset.mem_image_of_mem _ h)
    change lastBit _ 2 (z - x) = if z ∈ insert x σ.used then
      some (Function.update σ.bit x (visitSite s σ x).2.1 z) else none
    have h0 : ¬ Present (Function.update (fun _ => blank) 1
        ⟨(0 : G), (visitSite s σ x).2.1, true, kidsOf (visitSite s σ x).2.2⟩) 0 :=
      fun h => absurd h.1 (by omega)
    have h0' : ¬ (Present (Function.update (fun _ => blank) 1
        ⟨(0 : G), (visitSite s σ x).2.1, true, kidsOf (visitSite s σ x).2.2⟩) 0 ∧
        posOf (Function.update (fun _ => blank) 1
          ⟨(0 : G), (visitSite s σ x).2.1, true, kidsOf (visitSite s σ x).2.2⟩) 0 = z - x) :=
      fun h => h0 h.1
    rw [lastBit_succ, lastBit_succ, ite_eq_right h0']
    have h1 := present_one (Function.update (fun _ => blank) 1
      ⟨(0 : G), (visitSite s σ x).2.1, true, kidsOf (visitSite s σ x).2.2⟩)
    simp only [h1, posOf_one, true_and, Function.update_self]
    rcases eq_or_ne z x with rfl | hzx
    · simp
    · rw [ite_eq_right (fun h => hzx (sub_eq_zero.1 h.symm)), ite_eq_right]
      · rfl
      · simp [hzx, hzu]
  · rcases List.mem_append.1 he with h | h
    · exact hF e (List.mem_append_left _ h)
    obtain rfl := List.mem_singleton.1 h
    refine ⟨fun b hb => by simp at hb, ?_⟩
    have h2 := two_le_numBound H (Fintype.card G)
    simp only [List.length_nil, zero_add]
    rw [Finset.sum_eq_single 1]
    · simp only [Function.update_self]
      exact (Fin.is_le _).trans (by omega)
    · intro i _ hi
      rw [Function.update_of_ne hi]
      rfl
    · exact fun h => absurd (Finset.mem_range.2 (by omega : 1 < numBound H (Fintype.card G))) h

/-- One step of the current tree. -/
lemma kept_tree {H : ℕ} {s : MStacks G} {σ : PState G} {e : Epoch G} (h : Inv H σ)
    (hc : σ.cur = some e) (hB : Bits σ) (hF : ∀ f ∈ allTrees σ, Few H f) :
    Bits (treeStep H s σ e) ∧ ∀ f ∈ allTrees (treeStep H s σ e), Few H f := by
  have he : e ∈ allTrees σ := by simp [allTrees, hc]
  have hFe := hF e he
  have hdone : ∀ f ∈ σ.done, Few H f := fun f hf => hF f (List.mem_append_left _ hf)
  obtain ⟨h2, hle, hgood⟩ := h.1.2.2.1 e he
  have hcur := h.2 e hc
  have hbits := hB e hc
  have next : ∀ e' : Epoch G, Few H e' →
      ∀ f ∈ allTrees { σ with cur := some e' }, Few H f := fun e' h' f hf => by
    rcases List.mem_append.1 hf with h1 | h1
    · exact hdone f h1
    · obtain rfl := List.mem_singleton.1 h1
      exact h'
  have up : Few H { e with next := e.next + 1 } :=
    ⟨hFe.1, hFe.2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  unfold treeStep
  split_ifs with hnb hp
  · refine ⟨fun e' h' => by simp at h', fun f hf => ?_⟩
    simp only [allTrees, Option.toList_none, List.append_nil, List.mem_append,
      List.mem_singleton] at hf
    rcases hf with h1 | rfl
    exacts [hdone f h1, hFe]
  swap
  · refine ⟨fun e' h' z hz => ?_, next _ up⟩
    obtain rfl := Option.some.inj h'
    change lastBit e.tree (e.next + 1) (z - e.root) = _
    rw [lastBit_succ, ite_eq_right (fun h => hp h.1)]
    exact hbits z hz
  obtain ⟨hpv, hk⟩ := parent_of_present h2 hp
  have hm : e.next < numBound H (Fintype.card G) := not_le.1 hnb
  split
  · rename_i hnil
    exact absurd hnil (todo_ne_nil hcur h2 hp)
  rename_i z rest htd
  split_ifs with hb
  · constructor
    · intro e' h' z' hz'
      obtain rfl := Option.some.inj h'
      change lastBit (dropKid e.tree e.next) e.next (z' - e.root) = _
      rw [lastBit_congr (t' := e.tree) _ fun j hj => ⟨present_dropKid h2 hp hj,
        posOf_dropKid _ _ _, (dropKid_same _ _ _).2.1⟩]
      exact hbits z' hz'
    intro f hf
    rcases List.mem_append.1 hf with h1 | h1
    · exact hdone f h1
    obtain rfl := List.mem_singleton.1 h1
    refine ⟨fun b hb' => ?_, ?_⟩
    · rcases List.mem_append.1 hb' with h3 | h3
      · exact hFe.1 b h3
      obtain rfl := List.mem_singleton.1 h3
      exact ⟨hm, fun i hi => hgood.1 i (hm.le.trans hi)⟩
    · have hmem : e.next / 2 ∈ Finset.range (numBound H (Fintype.card G)) :=
        Finset.mem_range.2 (by omega)
      have h3 := hFe.2
      rw [← Finset.sum_erase_add _ _ hmem] at h3
      simp only [List.length_append, List.length_singleton]
      rw [← Finset.sum_erase_add _ _ hmem, kids_dropKid h2 hp,
        Finset.sum_congr rfl (g := fun i => ((e.tree i).kids : ℕ)) fun i hi => by
          unfold dropKid
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
      omega
  · set v := visitSite s σ z with hv
    set x := z - e.root - posOf e.tree (e.next / 2) with hx
    set c : TCell G := ⟨x, v.2.1, decide (z ∉ σ.used), kidsOf v.2.2⟩ with hcdef
    have hvm : e.next / 2 < e.next := by omega
    have hpos : posOf (Function.update e.tree e.next c) e.next = z - e.root := by
      rw [posOf_parent _ h2, posOf_update _ _ hvm, Function.update_self]
      change posOf e.tree (e.next / 2) + x = _
      rw [hx, add_sub_cancel]
    have hpm : Present (Function.update e.tree e.next c) e.next :=
      (present_update e.tree c (by omega)).2 hp
    constructor
    · intro e' h' z' hz'
      obtain rfl := Option.some.inj h'
      change lastBit (Function.update e.tree e.next c) (e.next + 1) (z' - e.root)
        = if z' ∈ insert z σ.used then some (Function.update σ.bit z v.2.1 z') else none
      rw [lastBit_succ, hpos]
      simp only [hpm, true_and, sub_left_inj, Function.update_self]
      rcases eq_or_ne z' z with rfl | hne
      · simp [hcdef]
      rw [ite_eq_right hne.symm, lastBit_congr (t' := e.tree) _ fun j hj =>
        ⟨present_update e.tree c (by omega), posOf_update e.tree c hj,
          by rw [Function.update_of_ne hj.ne]⟩, hbits z' hz', Function.update_of_ne hne]
      simp only [Finset.mem_insert, hne, false_or]
    intro f hf
    rcases List.mem_append.1 hf with h1 | h1
    · exact hdone f h1
    obtain rfl := List.mem_singleton.1 h1
    refine ⟨hFe.1, ?_⟩
    have hmem : e.next ∈ Finset.range (numBound H (Fintype.card G)) := Finset.mem_range.2 hm
    have h3 := hFe.2
    rw [← Finset.sum_erase_add _ _ hmem] at h3
    change e.blocked.length + ∑ i ∈ Finset.range (numBound H (Fintype.card G)),
      ((Function.update e.tree e.next c i).kids : ℕ) ≤ 2 * (e.next + 1)
    rw [← Finset.sum_erase_add _ _ hmem, Function.update_self,
      Finset.sum_congr rfl (g := fun i => ((e.tree i).kids : ℕ)) fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
    have : (c.kids : ℕ) ≤ 2 := Fin.is_le _
    omega

lemma kept_step {H : ℕ} {s : MStacks G} {σ : PState G} (h : Kept H σ) : Kept H (step H s σ) := by
  obtain ⟨hI, hB, hF⟩ := h
  refine ⟨step_inv hI, ?_⟩
  rcases hc : σ.cur with _ | e
  swap
  · have e1 : step H s σ = treeStep H s σ e := by simp only [step, hc]
    rw [e1]
    exact kept_tree hI hc hB hF
  have other : ∀ τ : PState G, τ.cur = none → τ.done = σ.done →
      Bits τ ∧ ∀ f ∈ allTrees τ, Few H f := fun τ h1 h3 =>
    ⟨fun e he => by simp [h1] at he, fun f hf => hF f (by simpa [allTrees, h1, h3, hc] using hf)⟩
  rcases hq : σ.queue with _ | ⟨y, q⟩
  swap
  · have e1 : step H s σ = queueStep s σ y q := by simp only [step, hc, hq]
    rw [e1]
    exact other _ hc rfl
  rcases hw : σ.waiting with _ | ⟨x, w⟩
  · have e1 : step H s σ = σ := by simp only [step, hc, hq, hw]
    rw [e1]
    exact ⟨hB, hF⟩
  by_cases hx : x ∈ σ.used
  · have e1 : step H s σ = { σ with queue := [x], waiting := w } := by
      simp only [step, hc, hq, hw, ite_eq_left hx]
    rw [e1]
    exact other _ hc rfl
  · have e1 : step H s σ = rootStep s σ x w := by simp only [step, hc, hq, hw, ite_eq_right hx]
    rw [e1]
    exact kept_root hF

/-! ## The value of a state -/

variable (P : G → ℝ) (s r p : ℝ) (H : ℕ) (g : Finset G → (ℕ → TCell G) → ℝ)
  (pay : Finset G → ℕ → (ℕ → TCell G) → G → ℝ)

/-- What the deferred jumps of a tree have paid. -/
def paid (e : Epoch G) : ℝ := (e.blocked.map fun b => pay e.seen b.1 b.2.1 b.2.2).sum

/-- The mean of a tree among the obstacles which `e` sees. -/
noncomputable def meanOf (e : Epoch G) : ℝ :=
  treeMean P s r p H e.seen (pay e.seen) (g e.seen)

/-- What a finished tree gives, beyond its mean. -/
noncomputable def gain (e : Epoch G) : ℝ :=
  g e.seen e.tree + paid pay e - meanOf P s r p H g pay e

/-- What an unfinished tree is still expected to give. -/
noncomputable def ahead (e : Epoch G) : ℝ :=
  vfut P s r p H e.seen (pay e.seen) e.root (g e.seen)
    (List.range' e.next (numBound H (Fintype.card G) - e.next)) e.tree e.todo

/-- The value of a state. -/
noncomputable def stateValue (σ : PState G) : ℝ :=
  (σ.done.map (gain P s r p H g pay)).sum
    + σ.cur.elim 0 fun e => paid pay e + ahead P s r p H g pay e - meanOf P s r p H g pay e

lemma stateValue_start (a : G → Bool) (β : G → ℕ) : stateValue P s r p H g pay (start a β) = 0 := by
  simp [stateValue, start]

omit [AddCommGroup G] in
lemma length_le_sites {H : ℕ} [AddCommGroup G] (l : List (Epoch G)) (hr : Roots l)
    (h : ∀ e ∈ l, TreeOK H e) : l.length ≤ (sitesOf l).card := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l e ih =>
    rw [roots_concat] at hr
    have h1 := ih hr.1 fun f hf => h f (List.mem_append_left _ hf)
    have h2 := (h e (List.mem_append_right _ (List.mem_singleton_self _))).1
    have h3 : e.root ∈ treeSites e :=
      mem_treeSites.2 ⟨1, h2, present_one _, by rw [posOf_one, add_zero]⟩
    have h4 : insert e.root (sitesOf l) ⊆ sitesOf (l ++ [e]) := by
      rw [sitesOf_concat]
      exact Finset.insert_subset (Finset.mem_union_right _ h3) Finset.subset_union_left
    have := Finset.card_le_card h4
    rw [Finset.card_insert_of_notMem hr.2.1] at this
    rw [List.length_append, List.length_singleton]
    omega

/-- The value of a reachable state is bounded. -/
lemma stateValue_bounded (hP : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ M : ℝ, ∀ σ : PState G, Kept H σ → |stateValue P s r p H g pay σ| ≤ M ∧
      |(σ.done.map fun e => g e.seen e.tree + paid pay e).sum| ≤ M ∧
      |(σ.done.map (meanOf P s r p H g pay)).sum| ≤ M := by
  set N := numBound H (Fintype.card G) with hN
  have : Finite (TCell G) :=
    Finite.of_injective (fun c => (c.step, c.bit, c.new, c.kids)) fun a b h => by
      cases a
      cases b
      simp_all
  set S : Set (ℕ → TCell G) := {T | ∀ i, N ≤ i → T i = blank} with hSdef
  have hS : S.Finite := by
    have : Finite S := Finite.of_injective (fun T : S => fun i : Fin N => T.1 i) fun a b h => by
      refine Subtype.ext (funext fun i => ?_)
      by_cases hi : i < N
      · exact congrFun h ⟨i, hi⟩
      · rw [a.2 i (not_lt.1 hi), b.2 i (not_lt.1 hi)]
    exact Set.toFinite S
  set ST := hS.toFinset with hST
  set B : ℝ := ∑ E : Finset G, ∑ T ∈ ST, |g E T| with hBdef
  set C : ℝ := ∑ E : Finset G, ∑ m ∈ Finset.range N, ∑ T ∈ ST, ∑ x : G, |pay E m T x| with hCdef
  set D : ℝ := ∑ E : Finset G, |treeMean P s r p H E (pay E) (g E)| with hDdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have mem : ∀ T : ℕ → TCell G, (∀ i, N ≤ i → T i = blank) → T ∈ ST := fun T h =>
    hS.mem_toFinset.2 h
  have hg : ∀ E T, (∀ i, N ≤ i → T i = blank) → |g E T| ≤ B := fun E T h =>
    (Finset.single_le_sum (f := fun T => |g E T|) (fun _ _ => abs_nonneg _) (mem T h)).trans
      (Finset.single_le_sum (f := fun E => ∑ T ∈ ST, |g E T|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ E))
  have hpay : ∀ E m T x, m < N → (∀ i, N ≤ i → T i = blank) → |pay E m T x| ≤ C := by
    intro E m T x hm h
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun E => ∑ m ∈ Finset.range N, ∑ T ∈ ST, ∑ x : G, |pay E m T x|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ E))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun m => ∑ T ∈ ST, ∑ x : G, |pay E m T x|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 hm))
    refine le_trans ?_ (Finset.single_le_sum (f := fun T => ∑ x : G, |pay E m T x|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem T h))
    exact Finset.single_le_sum (f := fun x => |pay E m T x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)
  have hmean : ∀ e : Epoch G, |meanOf P s r p H g pay e| ≤ D := fun e =>
    Finset.single_le_sum (f := fun E => |treeMean P s r p H E (pay E) (g E)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ e.seen)
  have hpaid : ∀ e : Epoch G, Few H e → e.next ≤ N → |paid pay e| ≤ 2 * N * C := by
    intro e hf hle
    have hlen : e.blocked.length ≤ 2 * N := by
      have := hf.2
      omega
    have key : ∀ l : List (ℕ × (ℕ → TCell G) × G), (∀ b ∈ l, |pay e.seen b.1 b.2.1 b.2.2| ≤ C) →
        |(l.map fun b => pay e.seen b.1 b.2.1 b.2.2).sum| ≤ l.length * C := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro h
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add_one, add_one_mul, add_comm
          (_ * C)]
        exact (abs_add_le _ _).trans (add_le_add (h a List.mem_cons_self)
          (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))
    refine (key _ fun b hb => hpay _ _ _ _ (hf.1 b hb).1 (hf.1 b hb).2).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hC0
  set K : ℝ := B + 4 * N * C + D with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨(Fintype.card G + 1) * K, fun σ hσ => ?_⟩
  obtain ⟨hI, -, hF⟩ := hσ
  have htree := hI.1.2.2.1
  have hsupp : ∀ e ∈ allTrees σ, ∀ i, N ≤ i → e.tree i = blank := fun e he i hi =>
    (htree e he).2.2.1 i ((htree e he).2.1.trans hi)
  have hlen : (allTrees σ).length ≤ Fintype.card G :=
    (length_le_sites _ hI.1.2.1 htree).trans (Finset.card_le_univ _)
  have hdlen : σ.done.length ≤ Fintype.card G := by
    rw [allTrees, List.length_append] at hlen
    omega
  have sum_le : ∀ f : Epoch G → ℝ, (∀ e ∈ σ.done, |f e| ≤ K) →
      |(σ.done.map f).sum| ≤ Fintype.card G * K := by
    intro f hf
    have key : ∀ l : List (Epoch G), (∀ e ∈ l, |f e| ≤ K) → |(l.map f).sum| ≤ l.length * K := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro h
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add_one, add_one_mul, add_comm
          (_ * K)]
        exact (abs_add_le _ _).trans (add_le_add (h a List.mem_cons_self)
          (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))
    exact (key _ hf).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdlen) hK0)
  have hdone : ∀ e ∈ σ.done, e ∈ allTrees σ := fun e he => List.mem_append_left _ he
  have hNC : 0 ≤ (N : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) hC0
  have hfin : ∀ e ∈ σ.done, |g e.seen e.tree + paid pay e| ≤ B + 2 * N * C := fun e he =>
    (abs_add_le _ _).trans (add_le_add (hg _ _ (hsupp e (hdone e he)))
      (hpaid e (hF e (hdone e he)) (htree e (hdone e he)).2.1))
  have hKle : (Fintype.card G : ℝ) * K ≤ (Fintype.card G + 1) * K :=
    mul_le_mul_of_nonneg_right (by linarith) hK0
  refine ⟨?_, (sum_le _ fun e he => (hfin e he).trans (by linarith)).trans hKle,
    (sum_le _ fun e _ => (hmean e).trans (by linarith)).trans hKle⟩
  have hgain : |(σ.done.map (gain P s r p H g pay)).sum| ≤ Fintype.card G * K :=
    sum_le _ fun e he => (abs_sub _ _).trans ((add_le_add (hfin e he) (hmean e)).trans
      (by linarith))
  have hcur : |σ.cur.elim 0 fun e => paid pay e + ahead P s r p H g pay e
      - meanOf P s r p H g pay e| ≤ K := by
    rcases hc : σ.cur with _ | e
    · simpa using hK0
    have he : e ∈ allTrees σ := by simp [allTrees, hc]
    obtain ⟨h2, hle, -⟩ := htree e he
    have htd : ∀ i, (e.todo i).length ≤ 2 := by
      intro i
      have hco := hI.2 e hc
      by_cases hi : i < e.next
      · by_cases hpi : Present e.tree i
        · have := (hco.2 i hi).1 hpi
          have := Fin.is_le (e.tree i).kids
          omega
        · rw [(hco.2 i hi).2 hpi]
          simp
      · rw [hco.1 i (not_lt.1 hi)]
        simp
    have ha : |ahead P s r p H g pay e| ≤ B + 2 * (N - e.next : ℕ) * C :=
      abs_vfut_le (N := N) hP h1 hs hr hp H e.seen (pay e.seen) e.root (g e.seen) hC0
        (hg e.seen) (hpay e.seen) _ _ h2 (by omega) _ _ (hsupp e he) htd
    have ha' : |ahead P s r p H g pay e| ≤ B + 2 * N * C := by
      refine ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hC0))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le _ _) zero_le_two
    change |paid pay e + ahead P s r p H g pay e - meanOf P s r p H g pay e| ≤ K
    refine (abs_sub _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add (hpaid e (hF e he) hle) ha'))
      (hmean e)).trans ?_
    linarith
  refine (abs_add_le _ _).trans ((add_le_add hgain hcur).trans (le_of_eq ?_))
  ring

end Finite

end Forest
end ArwLongrange
