/-
The exploration which reads every earlier visit, driven by the gap representation of the stacks,
and the legal list of topplings which follows it (line 93 of the text).
-/
import LongRange.StageBSeed
import LongRange.StageBModel
import LongRange.Model.RunPiece
import LongRange.Seed.BoxStablePiece

set_option autoImplicit false

open ArwMonotonicity ArwDensity
open ArwLongrange.StageB.BoxLegal (departures_ofSteps)

namespace ArwLongrange.StageB.Actual

variable {d : ℕ}

/-! ## The exploration as a function of what is read -/

/-- The exploration and, at each visited site, the number of the next bit. -/
abbrev State (d : ℕ) := Exploration d × (Site d → ℕ)

/-- The most recent visit to `x`. -/
def found (S : State d) (x : Site d) : Option (Visit d) :=
  S.1.1.find? fun v => decide (v.pos = x)

def oldBit (o : Site d → Bool) (S : State d) (w : List (Fin 2)) (x : Site d) : Bool :=
  (found S x).elim (if w = [] then false else o x) Visit.bit

def idx (o : Site d → Bool) (S : State d) (w : List (Fin 2)) (x : Site d) : ℕ :=
  (found S x).elim (oldBit o S w x).toNat fun _ => S.2 x

/-- The children of the vertex `w` at `x`, with old bit `old`, new bit `new` and index `k`. -/
def kids (e : Site d → ℕ → ℕ → Site d) (w : List (Fin 2)) (x : Site d) (old new : Bool) (k : ℕ) :
    List (List (Fin 2) × Site d) :=
  (List.range (1 + old.toNat - new.toNat)).map fun i =>
    (w ++ [Fin.ofNat 2 i], x + e x (k - old.toNat) i)

def vstep (o : Site d → Bool) (b : Site d → ℕ → Bool) (e : Site d → ℕ → ℕ → Site d) :
    State d → State d
  | ((done, []), n) => ((done, []), n)
  | ((done, (w, x) :: rest), n) =>
    let k := idx o ((done, (w, x) :: rest), n) w x
    ((⟨w, x, b x k⟩ :: done,
        rest ++ kids e w x (oldBit o ((done, (w, x) :: rest), n) w x) (b x k) k),
      Function.update n x (k + 1))

def start : State d := (([], [([], 0)]), fun _ => 0)

/-! ## The quantities of a state -/

/-- The stored bit before any visit. -/
def bit0 (a : Site d → Bool) (x : Site d) : Bool := if x = 0 then false else a x

def bit (a : Site d → Bool) (S : State d) (x : Site d) : Bool :=
  (found S x).elim (bit0 a x) Visit.bit

def num (a : Site d → Bool) (S : State d) (x : Site d) : ℕ :=
  (found S x).elim (bit0 a x).toNat fun _ => S.2 x

/-- The vertices waiting at `x`. -/
def wait (S : State d) (x : Site d) : ℕ := S.1.2.countP fun c => decide (c.2 = x)

/-- The processed vertices at `x`. -/
def vis (S : State d) (x : Site d) : ℕ := S.1.1.countP fun v => decide (v.pos = x)

def size (S : State d) : ℕ := S.1.1.length + S.1.2.length

/-- The root comes first, and afterwards the origin has been visited. -/
def Rooted (S : State d) : Prop :=
  S.1 = ([], [([], 0)]) ∨ ((∃ v ∈ S.1.1, v.pos = 0) ∧ ∀ c ∈ S.1.2, c.1 ≠ [])

/-! ## The jumps of one stack -/

/-- The first instruction after `j` jumps. -/
noncomputable def gapStart (f : ℕ → Step d) (j : ℕ) : ℕ :=
  if j = 0 then 0 else Nat.nth (fun i => f i ≠ none) (j - 1) + 1

lemma gapBit_eq (f : ℕ → Step d) (j : ℕ) : gapBit f j = (f (gapStart f j)).isNone := rfl

section Jumps

variable {f : ℕ → Step d} (hf : {j | f j ≠ none}.Infinite)
include hf

lemma count_gapStart (j : ℕ) : Nat.count (fun i => f i ≠ none) (gapStart f j) = j := by
  unfold gapStart
  cases j with
  | zero => simp
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    exact Nat.count_nth_succ_of_infinite hf j

lemma gapStart_le {j t : ℕ} (h : Nat.count (fun i => f i ≠ none) t = j) :
    gapStart f j ≤ t ∧ t ≤ Nat.nth (fun i => f i ≠ none) j := by
  refine ⟨?_, (Nat.count_le_iff_le_nth hf).1 h.le⟩
  unfold gapStart
  cases j with
  | zero => simp
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    exact Nat.nth_lt_of_lt_count (p := fun i => f i ≠ none) (by omega)

/-- Where the stored bit says that the next instruction is a jump, it is one. -/
lemma jump_of_bit {j t : ℕ} (h : Nat.count (fun i => f i ≠ none) t = j)
    (hb : gapBit f j = false) : f t ≠ none := by
  have h0 : f (gapStart f j) ≠ none := by
    intro h0
    rw [gapBit_eq, h0] at hb
    exact Bool.noConfusion hb
  have e : gapStart f j = Nat.nth (fun i => f i ≠ none) j := by
    conv_rhs => rw [← count_gapStart hf j]
    exact (Nat.nth_count (p := fun i => f i ≠ none) h0).symm
  have h1 := gapStart_le hf h
  have : t = gapStart f j := by omega
  rwa [this]

end Jumps

/-! ## Topplings of one site -/

/-- The instructions of `x` from `t` to `t + r` which jump to `y`. -/
def hits (ins : Site d → ℕ → Step d) (x y : Site d) (t r : ℕ) : ℕ :=
  ((Finset.Ico t (t + r)).filter fun j => ofSteps ins x j = some (some y)).card

lemma hits_succ (ins : Site d → ℕ → Step d) (x y : Site d) (t r : ℕ) :
    hits ins x y t (r + 1) = hits ins x y t r + if ofSteps ins x (t + r) = some (some y)
      then 1 else 0 := by
  unfold hits
  rw [show t + (r + 1) = t + r + 1 from rfl, ← Finset.insert_Ico_right_eq_Ico_add_one (by omega),
    Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma arrivals_replicate (ins : Site d → ℕ → Step d) (l : List (Site d)) (x y : Site d) (r : ℕ) :
    arrivals (ofSteps ins) (l ++ List.replicate r x) y
      = arrivals (ofSteps ins) l y + hits ins x y (l.count x) r := by
  set S := insert x l.toFinset with hS
  have big : ∀ m : List (Site d), m.toFinset ⊆ S → arrivals (ofSteps ins) m y
      = ∑ z ∈ S, ((Finset.range (m.count z)).filter
          fun j => ofSteps ins z j = some (some y)).card := by
    intro m hm
    refine Finset.sum_subset hm fun z _ hz => ?_
    rw [List.count_eq_zero.2 fun h => hz (List.mem_toFinset.2 h)]
    simp
  have h1 : (l ++ List.replicate r x).toFinset ⊆ S := by
    intro z hz
    rw [List.mem_toFinset, List.mem_append] at hz
    rcases hz with hz | hz
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hz)
    · rw [List.eq_of_mem_replicate hz]; exact Finset.mem_insert_self _ _
  rw [big _ h1, big l (Finset.subset_insert _ _)]
  have h2 : ∀ z ∈ S, ((Finset.range ((l ++ List.replicate r x).count z)).filter
        fun j => ofSteps ins z j = some (some y)).card
      = ((Finset.range (l.count z)).filter fun j => ofSteps ins z j = some (some y)).card
        + if z = x then hits ins x y (l.count x) r else 0 := by
    intro z _
    rw [List.count_append, List.count_replicate]
    by_cases hz : z = x
    · subst hz
      simp only [beq_self_eq_true, ite_eq_left]
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (l.count z)) (Nat.le_add_right _ r),
        Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
      rfl
    · have : (x == z) = false := beq_false_of_ne (Ne.symm hz)
      simp [this, hz]
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' S x]
  simp [hS]

end ArwLongrange.StageB.Actual
