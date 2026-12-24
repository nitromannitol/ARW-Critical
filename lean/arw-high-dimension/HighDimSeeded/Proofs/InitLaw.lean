/-
The state of the root has the initial law.

The vertices of the state are read with their steps on `ℤ^d` (`RForest`). On the other side
`explore` works with abstract axes (`Forest`). The two are related by an injective assignment of
directions to the axes used so far (`Rel`), and one draw of a vertex has the same law on both
sides (`step_sum`).
-/
import HighDimSeeded.TailPieces
import HighDimSeeded.Proofs.Shared.Index

set_option autoImplicit false

open MeasureTheory
open ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace Init

variable {d h : ℕ}

/-! ### Forests with steps on `ℤ^d` -/

/-- Step, fresh bit, proposed old bit and the retentions of the two children. -/
abbrev RDraw (d : ℕ) := Site d × Bool × Bool × Bool × Bool

/-- Step, old, fresh, first, child 0 exists, child 1 exists. -/
abbrev RNode (d : ℕ) := Site d × Bool × Bool × Bool × Bool × Bool

/-- Vertices of the heap with their data. -/
abbrev RForest (d : ℕ) := ℕ → Option (RNode d)

/-- The position of a vertex relative to the root. -/
def rpos (G : RForest d) : ℕ → Site d
  | 0 => 0
  | k + 1 => rpos G (parent (k + 1)) + (G (k + 1)).elim 0 (fun n => n.1)
  termination_by k => k
  decreasing_by unfold parent; omega

/-- The node of a draw, given its old bit and whether its visit is the first one. -/
def rnode (x : RDraw d) (old first : Bool) : RNode d :=
  (x.1, old, x.2.1, first, x.2.2.2.1 && !(x.2.1 && !old), x.2.2.2.2 && (old && !x.2.1))

/-- `addNode` on `ℤ^d`. -/
def radd (G : RForest d) (k : ℕ) (x : RDraw d) : RForest d :=
  let y := rpos G (parent k) + x.1
  let prior := (Finset.range k).filter fun j => (G j).isSome = true ∧ rpos G j = y
  let old : Bool := if hp : prior.Nonempty then (G (prior.max' hp)).elim false (fun n => n.2.2.1)
    else x.2.2.1
  Function.update G k (some (rnode x old (!decide prior.Nonempty)))

/-- `pending` on `ℤ^d`. -/
def rpending (G : RForest d) (k : ℕ) : Bool :=
  (G (parent k)).elim false (fun n => if childNo k = 0 then n.2.2.2.2.1 else n.2.2.2.2.2)

/-- Process the vertices `ks` with the draws `x`. -/
def rrun (x : ℕ → RDraw d) (ks : List ℕ) (G : RForest d) : RForest d :=
  ks.foldl (fun G k => if rpending G k then radd G k (x k) else G) G

/-- The forest which consists of the root. -/
def rroot (seed : Bool) (v : RDraw d) : RForest d := fun k =>
  if k = 0 then some (rnode v (!seed && v.2.2.1) true) else none

/-- The draws of a vertex in the marks. -/
def draw (ω : Marks d) (k : ℕ) : RDraw d :=
  ((ω k).1, (ω k).2.1, (ω k).2.2.1, (ω (2 * k + 1)).2.2.2, (ω (2 * k + 2)).2.2.2)

open scoped Classical in
/-- `canon` for a forest on `ℤ^d`: two steps use the same axis when they are equal or opposite. -/
noncomputable def rcanon (h : ℕ) (G : RForest d) : RawState h := fun j =>
  (G j.val).map fun nd =>
    if j.val = 0 then ((0, true), nd.2)
    else
      let cand := (Finset.range (j.val + 1)).filter fun i =>
        i ≠ 0 ∧ ∃ m, G i = some m ∧ (m.1 = nd.1 ∨ m.1 = -nd.1)
      let i0 := if hs : cand.Nonempty then cand.min' hs else j.val
      let used := ((Finset.range i0).filter fun i => i ≠ 0 ∧ (G i).isSome = true ∧
        ∀ i' < i, i' ≠ 0 → ∀ m m', G i' = some m → G i = some m' →
          ¬ (m.1 = m'.1 ∨ m.1 = -m'.1)).card
      ((Fin.ofNat (2 ^ (h + 1)) used, decide ((G i0).elim nd.1 (fun m => m.1) = nd.1)), nd.2)

/-! ### The vertices of the heap below depth `h` -/

lemma below_top {k : ℕ} (hk : k < 2 ^ (h + 1) - 1) (j : ℕ) : Below (top (h : ℕ∞) k) j :=
  Index.below_top_of_gen_le ((Index.gen_le_iff k h).2 hk) j

/-! ### The vertices of the model -/

section Model

variable (seed : Bool) (H : ℕ∞) (ω : Marks d)

lemma alive_eq {k : ℕ} (hk : k ≠ 0) : (data seed H ω k).1
    = ((data seed H ω (parent k)).1 && (ω k).2.2.2 &&
      decide (childNo k + (ω (parent k)).2.1.toNat < 1 + (data seed H ω (parent k)).2.toNat)) := by
  conv_lhs => rw [data]
  simp [hk]

lemma old_eq (k : ℕ) : (data seed H ω k).2
    = if hp : ((Finset.range k).filter fun j => (data seed H ω j).1 = true ∧
          Below (top H k) j ∧ pos ω j = pos ω k).Nonempty then
        (ω (((Finset.range k).filter fun j => (data seed H ω j).1 = true ∧
          Below (top H k) j ∧ pos ω j = pos ω k).max' hp)).2.1
      else if seed && k == 0 then false else (ω k).2.2.1 := by
  have key : (((Finset.range k).attach.filter fun j =>
      (data seed H ω j.1).1 = true ∧ Below (top H k) j.1 ∧ pos ω j.1 = pos ω k).map
      ⟨Subtype.val, Subtype.val_injective⟩)
        = (Finset.range k).filter fun j => (data seed H ω j).1 = true ∧
          Below (top H k) j ∧ pos ω j = pos ω k := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨a, ha⟩, hP, rfl⟩
      exact ⟨ha, hP⟩
    · rintro ⟨hj, hP⟩
      exact ⟨⟨j, hj⟩, hP, rfl⟩
  conv_lhs => rw [data]
  simp only [key]

lemma pos_of_ne {k : ℕ} (hk : k ≠ 0) : pos ω k = pos ω (parent k) + (ω k).1 := by
  cases k with
  | zero => exact absurd rfl hk
  | succ k => rw [pos]

lemma alive_left (k : ℕ) (hk : (data seed H ω k).1 = true) :
    (data seed H ω (2 * k + 1)).1
      = ((ω (2 * k + 1)).2.2.2 && !((ω k).2.1 && !(data seed H ω k).2)) := by
  have hp : parent (2 * k + 1) = k := by unfold parent; omega
  have hc : childNo (2 * k + 1) = 0 := by unfold childNo; omega
  rw [alive_eq seed H ω (by omega), hp, hc, hk]
  cases (ω k).2.1 <;> cases (data seed H ω k).2 <;> simp

lemma alive_right (k : ℕ) (hk : (data seed H ω k).1 = true) :
    (data seed H ω (2 * k + 2)).1
      = ((ω (2 * k + 2)).2.2.2 && ((data seed H ω k).2 && !(ω k).2.1)) := by
  have hp : parent (2 * k + 2) = k := by unfold parent; omega
  have hc : childNo (2 * k + 2) = 1 := by unfold childNo; omega
  rw [alive_eq seed H ω (by omega), hp, hc, hk]
  cases (ω k).2.1 <;> cases (data seed H ω k).2 <;> simp

end Model

open scoped Classical in
/-- The data of the vertex `j` of the model. -/
noncomputable def mnode (seed : Bool) (h : ℕ) (ω : Marks d) (j : ℕ) : RNode d :=
  ((ω j).1, (data seed h ω j).2, (ω j).2.1, decide (IsNew seed h ω j),
    (data seed h ω (2 * j + 1)).1, (data seed h ω (2 * j + 2)).1)

/-- The vertices of the model below `m`. -/
noncomputable def mforest (seed : Bool) (h : ℕ) (ω : Marks d) (m : ℕ) : RForest d := fun j =>
  if j < m ∧ (data seed h ω j).1 = true then some (mnode seed h ω j) else none

lemma rpos_mforest (seed : Bool) (ω : Marks d) (m j : ℕ) (hj : j < m)
    (ha : (data seed h ω j).1 = true) : rpos (mforest seed h ω m) j = pos ω j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [rpos, pos]
    | succ j =>
      have hpar : parent (j + 1) < j + 1 := by unfold parent; omega
      have hap : (data seed h ω (parent (j + 1))).1 = true := by
        rw [alive_eq seed h ω (by omega)] at ha
        simp only [Bool.and_eq_true] at ha
        exact ha.1.1
      rw [rpos, ih _ hpar (by omega) hap, pos_of_ne ω (by omega : j + 1 ≠ 0)]
      simp [mforest, hj, ha, mnode]

lemma mforest_step (seed : Bool) (ω : Marks d) (k : ℕ) (hk : k ≠ 0)
    (hkn : k < 2 ^ h - 1) :
    (if rpending (mforest seed h ω k) k then radd (mforest seed h ω k) k (draw ω k)
      else mforest seed h ω k) = mforest seed h ω (k + 1) := by
  have hpar : parent k < k := by unfold parent; omega
  have hkM : k < 2 ^ (h + 1) - 1 := by
    have : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
    omega
  have hsplit : k = 2 * parent k + 1 + childNo k := by unfold parent childNo; omega
  have hpend : rpending (mforest seed h ω k) k = (data seed h ω k).1 := by
    unfold rpending
    by_cases hap : (data seed h ω (parent k)).1 = true
    · have e : mforest seed h ω k (parent k) = some (mnode seed h ω (parent k)) := by
        simp [mforest, hpar, hap]
      rw [e]
      simp only [Option.elim_some, mnode]
      have hc : childNo k = 0 ∨ childNo k = 1 := by unfold childNo; omega
      rcases hc with hc | hc <;> rw [hc] at hsplit ⊢
      · simp [← show k = 2 * parent k + 1 by omega]
      · simp [← show k = 2 * parent k + 2 by omega]
    · have e : mforest seed h ω k (parent k) = none := by simp [mforest, hap]
      rw [e, alive_eq seed h ω hk]
      simp [hap]
  rw [hpend]
  by_cases ha : (data seed h ω k).1 = true
  · rw [ite_eq_left ha]
    have hap : (data seed h ω (parent k)).1 = true := by
      rw [alive_eq seed h ω hk] at ha
      simp only [Bool.and_eq_true] at ha
      exact ha.1.1
    have hy : rpos (mforest seed h ω k) (parent k) + (draw ω k).1 = pos ω k := by
      rw [rpos_mforest seed ω k _ hpar hap, pos_of_ne ω hk]
      rfl
    have hprior : ((Finset.range k).filter fun j => (mforest seed h ω k j).isSome = true ∧
          rpos (mforest seed h ω k) j = pos ω k)
        = (Finset.range k).filter fun j => (data seed h ω j).1 = true ∧
          Below (top (h : ℕ∞) k) j ∧ pos ω j = pos ω k := by
      apply Finset.filter_congr
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases haj : (data seed h ω j).1 = true
      · rw [rpos_mforest seed ω k j hj haj]
        simp [mforest, hj, haj, below_top (h := h) hkM j]
      · simp [mforest, haj]
    have hfirst : (!decide ((Finset.range k).filter fun j => (data seed h ω j).1 = true ∧
          Below (top (h : ℕ∞) k) j ∧ pos ω j = pos ω k).Nonempty)
        = (mnode seed h ω k).2.2.2.1 := by
      rw [Bool.eq_iff_iff]
      simp only [mnode, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, Finset.mem_range]
      constructor
      · intro H j hj haj hb he
        exact H hj ⟨haj, hb, he⟩
      · intro H j hj ⟨haj, hb, he⟩
        exact H j hj haj hb he
    have hold : (if hp : ((Finset.range k).filter fun j => (data seed h ω j).1 = true ∧
          Below (top (h : ℕ∞) k) j ∧ pos ω j = pos ω k).Nonempty then
          (mforest seed h ω k (((Finset.range k).filter fun j => (data seed h ω j).1 = true ∧
            Below (top (h : ℕ∞) k) j ∧ pos ω j = pos ω k).max' hp)).elim false
              (fun n => n.2.2.1)
          else (draw ω k).2.2.1) = (data seed h ω k).2 := by
      rw [old_eq seed h ω k]
      split_ifs with hp hs
      · have hm := Finset.max'_mem _ hp
        rw [Finset.mem_filter, Finset.mem_range] at hm
        simp [mforest, hm.1, hm.2.1, mnode]
      · simp [hk] at hs
      · rfl
    have hrn : rnode (draw ω k) (data seed h ω k).2 (mnode seed h ω k).2.2.2.1
        = mnode seed h ω k := by
      have h1 := alive_left seed h ω k ha
      have h2 := alive_right seed h ω k ha
      unfold rnode draw
      simp only [mnode, h1, h2]
    have hadd : radd (mforest seed h ω k) k (draw ω k)
        = Function.update (mforest seed h ω k) k (some (mnode seed h ω k)) := by
      unfold radd
      simp only [hy, hprior, hold, hfirst, hrn]
    rw [hadd]
    funext j
    by_cases hj : j = k
    · subst hj; simp [mforest, ha]
    · rw [Function.update_of_ne hj]
      simp only [mforest]
      exact if_congr (and_congr_left' (by omega)) rfl rfl
  · rw [ite_eq_right ha]
    funext j
    simp only [mforest]
    refine if_congr ?_ rfl rfl
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      have : j ≠ k := by
        rintro rfl; exact ha h2
      exact ⟨by omega, h2⟩

lemma rroot_draw (seed : Bool) (ω : Marks d) :
    rroot seed (draw ω 0) = mforest seed h ω 1 := by
  funext j
  by_cases hj : j = 0
  · subst hj
    have ha : (data seed h ω 0).1 = true := Index.alive_zero seed _ ω
    have hold : (data seed h ω 0).2 = (!seed && (ω 0).2.2.1) := by
      rw [old_eq]
      simp only [Finset.range_zero, Finset.filter_empty, Finset.not_nonempty_empty, dite_false]
      cases seed <;> simp
    have hnew : IsNew seed h ω 0 := fun j hj => absurd hj (Nat.not_lt_zero j)
    have h1 := alive_left seed h ω 0 ha
    have h2 := alive_right seed h ω 0 ha
    simp only [rroot, mforest, ite_true, Nat.zero_lt_one, true_and, ha]
    unfold rnode draw mnode
    simp only [h1, h2, hold, hnew, decide_true]
  · have : ¬ j < 1 := by omega
    simp [rroot, mforest, hj, this]

lemma rrun_model (seed : Bool) (ω : Marks d) (m : ℕ) (hm : m + 1 ≤ 2 ^ h - 1) :
    rrun (draw ω) (List.range' 1 m) (mforest seed h ω 1) = mforest seed h ω (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : List.range' 1 (m + 1) = List.range' 1 m ++ [m + 1] := by
      rw [List.range'_concat]
      simp [Nat.add_comm]
    rw [e]
    unfold rrun at ih ⊢
    rw [List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    exact mforest_step seed ω (m + 1) (by omega) (by omega)

lemma decide_bit (b : Bool) [Decidable (b = true)] : decide (b = true) = b := by
  cases b <;> simp

lemma decide_swap {α : Type*} (a b : α) [Decidable (a = b)] [Decidable (b = a)] :
    decide (a = b) = decide (b = a) := decide_eq_decide.2 eq_comm

lemma vraw_eq (seed : Bool) (ω : Marks d) (j : Fin (2 ^ h - 1)) :
    vraw h seed h ω 0 j.val = rcanon h (mforest seed h ω (2 ^ h - 1)) j := by
  classical
  have hjn := j.isLt
  have hsub : ∀ i : ℕ, i + 0 * 2 ^ gen i = i := fun i => by simp
  unfold vraw rcanon
  simp only [hsub]
  by_cases ha : (data seed h ω j.val).1 = true
  swap
  · have e : mforest seed h ω (2 ^ h - 1) j.val = none := by simp [mforest, ha]
    rw [e, Option.map_none]
    exact ite_eq_right fun H => ha H.2
  have e : mforest seed h ω (2 ^ h - 1) j.val = some (mnode seed h ω j.val) := by
    simp [mforest, hjn, ha]
  have hA : Alive seed h ω j.val := ha
  rw [e, Option.map_some, ite_eq_left ⟨hjn, hA⟩]
  congr 1
  by_cases hj0 : j.val = 0
  · rw [ite_eq_left hj0, ite_eq_left hj0]
    unfold mnode Alive
    simp only [decide_bit]
  rw [ite_eq_right hj0, ite_eq_right hj0]
  have hsome : ∀ i < 2 ^ h - 1, ∀ m, mforest seed h ω (2 ^ h - 1) i = some m ↔
      (data seed h ω i).1 = true ∧ mnode seed h ω i = m := by
    intro i hi m
    by_cases hai : (data seed h ω i).1 = true <;> simp [mforest, hi, hai]
  -- the candidates agree
  have hcand : ((Finset.range (j.val + 1)).filter fun i => i ≠ 0 ∧ Alive seed h ω i ∧
        ((ω i).1 = (ω j.val).1 ∨ (ω i).1 = -(ω j.val).1))
      = (Finset.range (j.val + 1)).filter fun i => i ≠ 0 ∧
        ∃ m, mforest seed h ω (2 ^ h - 1) i = some m ∧
          (m.1 = (mnode seed h ω j.val).1 ∨ m.1 = -(mnode seed h ω j.val).1) := by
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    have hin : i < 2 ^ h - 1 := by omega
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hai, hs⟩
      exact ⟨mnode seed h ω i, (hsome i hin _).2 ⟨hai, rfl⟩, hs⟩
    · rintro ⟨m, hm, hs⟩
      obtain ⟨hai, rfl⟩ := (hsome i hin m).1 hm
      exact ⟨hai, hs⟩
  have hjc : j.val ∈ (Finset.range (j.val + 1)).filter fun i => i ≠ 0 ∧ Alive seed h ω i ∧
      ((ω i).1 = (ω j.val).1 ∨ (ω i).1 = -(ω j.val).1) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hj0, hA, Or.inl rfl⟩
  simp only [← hcand]
  rw [dite_eq_left_of_eq_true (eq_true ⟨_, hjc⟩)]
  set i0 := ((Finset.range (j.val + 1)).filter fun i => i ≠ 0 ∧ Alive seed h ω i ∧
      ((ω i).1 = (ω j.val).1 ∨ (ω i).1 = -(ω j.val).1)).min' ⟨_, hjc⟩ with hi0
  have hi0m := Finset.min'_mem _ ⟨_, hjc⟩
  rw [← hi0, Finset.mem_filter, Finset.mem_range] at hi0m
  have hi0n : i0 < 2 ^ h - 1 := by omega
  have hused : ((Finset.range i0).filter fun i => i ≠ 0 ∧ Alive seed h ω i ∧
        ∀ i' < i, i' ≠ 0 → Alive seed h ω i' → ¬ ((ω i').1 = (ω i).1 ∨ (ω i').1 = -(ω i).1))
      = (Finset.range i0).filter fun i => i ≠ 0 ∧
        (mforest seed h ω (2 ^ h - 1) i).isSome = true ∧
        ∀ i' < i, i' ≠ 0 → ∀ m m', mforest seed h ω (2 ^ h - 1) i' = some m →
          mforest seed h ω (2 ^ h - 1) i = some m' → ¬ (m.1 = m'.1 ∨ m.1 = -m'.1) := by
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    have hin : i < 2 ^ h - 1 := by omega
    have hs : (mforest seed h ω (2 ^ h - 1) i).isSome = true ↔ Alive seed h ω i := by
      by_cases hai : (data seed h ω i).1 = true <;> simp [mforest, hin, hai, Alive]
    refine and_congr_right fun _ => ?_
    rw [hs]
    refine and_congr_right fun hai => ?_
    constructor
    · intro H i' hi' h0 m m' hm hm'
      obtain ⟨hai', rfl⟩ := (hsome i' (by omega) m).1 hm
      obtain ⟨-, rfl⟩ := (hsome i hin m').1 hm'
      exact H i' hi' h0 hai'
    · intro H i' hi' h0 hai'
      exact H i' hi' h0 _ _ ((hsome i' (by omega) _).2 ⟨hai', rfl⟩)
        ((hsome i hin _).2 ⟨hai, rfl⟩)
  have hsign : (mforest seed h ω (2 ^ h - 1) i0).elim (mnode seed h ω j.val).1 (fun m => m.1)
      = (ω i0).1 := by
    have : mforest seed h ω (2 ^ h - 1) i0 = some (mnode seed h ω i0) :=
      (hsome i0 hi0n _).2 ⟨hi0m.2.2.1, rfl⟩
    rw [this]
    rfl
  rw [← hused, hsign]
  unfold mnode Alive
  simp only [decide_bit]
  rw [decide_swap (ω j.val).1 (ω i0).1]

lemma vstate_iff (hh : 1 ≤ h) (seed : Bool) (ω : Marks d) (t : State h) :
    vstate seed h ω 0 = some t ↔
      rcanon h (rrun (draw ω) (List.range' 1 (2 ^ h - 2)) (rroot seed (draw ω 0))) = t.1 := by
  have h2 : 2 ≤ 2 ^ h := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have hG : rrun (draw ω) (List.range' 1 (2 ^ h - 2)) (rroot seed (draw ω 0))
      = mforest seed h ω (2 ^ h - 1) := by
    rw [rroot_draw (h := h), rrun_model seed ω _ (by omega)]
    congr 1; omega
  have hraw : (fun j : Fin (2 ^ h - 1) => vraw h seed h ω 0 j.val)
      = rcanon h (mforest seed h ω (2 ^ h - 1)) := funext fun j => vraw_eq seed ω j
  have hA : Alive seed h ω 0 := Index.alive_zero seed h ω
  rw [hG, ← hraw]
  unfold vstate
  simp only [ite_eq_left hA]
  constructor
  · intro H
    split_ifs at H with hs
    exact congrArg Subtype.val (Option.some.inj H)
  · intro H
    have hs : IsState (fun j : Fin (2 ^ h - 1) => vraw h seed h ω 0 j.val) := H ▸ t.2
    rw [dite_eq_left_of_eq_true (eq_true hs)]
    exact congrArg some (Subtype.ext H)

/-! ### The law of the draws -/

/-- A draw with the step given by a direction. -/
abbrev ADraw (d : ℕ) := (Fin d × Bool) × Bool × Bool × Bool × Bool

/-- The step of a direction. -/
def emb (v : ADraw d) : RDraw d := (nbr (0 : Site d) v.1, v.2)

/-- The weight of a bit. -/
def bw (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

/-- The weight of the four bits. -/
def Wb (s r p : ℝ) (c : Bool × Bool × Bool × Bool) : ℝ :=
  bw s c.1 * bw r c.2.1 * bw p c.2.2.1 * bw p c.2.2.2

/-- The weight of a draw. -/
noncomputable def wt (s r p : ℝ) (v : ADraw d) : ℝ := (2 * (d : ℝ))⁻¹ * Wb s r p v.2

lemma sum_bits (s r p : ℝ) : ∑ c : Bool × Bool × Bool × Bool, Wb s r p c = 1 := by
  simp only [Wb, bw, Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true,
    ite_false]
  ring

lemma sum_dirs (hd : 0 < d) : ∑ _e : Fin d × Bool, (2 * (d : ℝ))⁻¹ = 1 := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp

lemma sum_wt_mul (s r p : ℝ) (f : ADraw d → ℝ) :
    ∑ v, wt s r p v * f v
      = ∑ e : Fin d × Bool, ∑ c, (2 * (d : ℝ))⁻¹ * (Wb s r p c * f (e, c)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
  unfold wt; ring

lemma sum_wt (hd : 0 < d) (s r p : ℝ) : ∑ v : ADraw d, wt s r p v = 1 := by
  have := sum_wt_mul s r p (fun _ : ADraw d => 1)
  simp only [mul_one] at this
  rw [this]
  simp only [← Finset.mul_sum, sum_bits, mul_one]
  exact sum_dirs hd

lemma nbr_zero (i : Fin d) (b : Bool) :
    nbr (0 : Site d) (i, b) = Pi.single i (if b then 1 else -1) := by
  funext c
  unfold nbr
  by_cases hc : c = i
  · subst hc; simp
  · simp [hc]

lemma nbr_zero_injective : Function.Injective (nbr (0 : Site d)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ H
  rw [nbr_zero, nbr_zero] at H
  have hij : i = j := by
    by_contra hne
    have := congrFun H i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
    cases b <;> simp at this
  subst hij
  have := congrFun H i
  simp only [Pi.single_eq_same] at this
  cases b <;> cases c <;> simp_all

lemma emb_injective : Function.Injective (emb (d := d)) := by
  intro v w H
  have h1 := congrArg Prod.fst H
  have h2 := congrArg Prod.snd H
  exact Prod.ext (nbr_zero_injective h1) h2

lemma stepLaw_nbr (hd : 0 < d) (e : Fin d × Bool) :
    stepLaw d {nbr (0 : Site d) e} = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  unfold stepLaw
  rw [ite_eq_left hd, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Finset.sum_eq_single e]
  · rw [Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul, mul_one]
  · intro e' _ hne
    have : nbr (0 : Site d) e' ∉ ({nbr (0 : Site d) e} : Set (Site d)) :=
      fun H => hne (nbr_zero_injective H)
    rw [Measure.dirac_apply' _ (MeasurableSet.singleton _), Set.indicator_of_notMem this]
  · exact fun H => absurd (Finset.mem_univ e) H

lemma stepLaw_compl (hd : 0 < d) : stepLaw d (Set.range (nbr (0 : Site d)))ᶜ = 0 := by
  unfold stepLaw
  rw [ite_eq_left hd, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Finset.sum_eq_zero, smul_zero]
  intro e _
  rw [Measure.dirac_apply' _ (Set.to_countable _).measurableSet, Set.indicator_of_notMem]
  exact fun H => H ⟨e, rfl⟩

lemma coin01_single (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) :
    coin01 q {b} = ENNReal.ofReal (bw q b) := by
  unfold coin01 coin bw
  rw [min_eq_left h1, max_eq_right h0]
  cases b <;>
    simp [Measure.dirac_apply' _ (MeasurableSet.singleton _)]

lemma prod_heap (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ∏ i ∈ Finset.range (2 * n + 1), f i
      = f 0 * ∏ k ∈ Finset.range n, (f (2 * k + 1) * f (2 * k + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Finset.prod_range_succ _ n]
    rw [show 2 * n + 1 + 1 = 2 * n + 2 from rfl]
    ring

/-- The probability that the first `n` vertices have given draws. -/
lemma prob_draws (hd : 0 < d) (lam r p : ℝ) (hs0 : 0 ≤ sOf lam) (hs1 : sOf lam ≤ 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (y : Fin n → ADraw d) :
    MeasurableSet {ω : Marks d | ∀ k : Fin n, draw ω k.val = emb (y k)} ∧
    marksLaw d lam r p {ω | ∀ k : Fin n, draw ω k.val = emb (y k)}
      = ENNReal.ofReal (∏ k, wt (sOf lam) r p (y k)) := by
  classical
  set z : ℕ → ADraw d := fun k =>
    if hk : k < n then y ⟨k, hk⟩ else ((⟨0, hd⟩, true), true, true, true, true) with hz
  have hzy : ∀ k : Fin n, z k.val = y k := fun k => by simp [hz, k.isLt]
  set A : ℕ → Set (Site d) := fun i => if i < n then {nbr 0 (z i).1} else Set.univ with hA
  set B : ℕ → Set Bool := fun i => if i < n then {(z i).2.1} else Set.univ with hB
  set C : ℕ → Set Bool := fun i => if i < n then {(z i).2.2.1} else Set.univ with hC
  set D : ℕ → Set Bool := fun i => if i = 0 then Set.univ else
    {if childNo i = 0 then (z (parent i)).2.2.2.1 else (z (parent i)).2.2.2.2} with hD
  set T : ℕ → Set (Mark d) := fun i => A i ×ˢ (B i ×ˢ (C i ×ˢ D i)) with hT
  have hTm : ∀ i, MeasurableSet (T i) := fun i =>
    (Set.to_countable (A i)).measurableSet.prod ((Set.to_countable (B i)).measurableSet.prod
      ((Set.to_countable (C i)).measurableSet.prod (Set.to_countable (D i)).measurableSet))
  have hl : ∀ k : ℕ, parent (2 * k + 1) = k ∧ childNo (2 * k + 1) = 0 ∧
      parent (2 * k + 2) = k ∧ childNo (2 * k + 2) = 1 := by
    intro k; unfold parent childNo; omega
  have hD1 : ∀ k : ℕ, D (2 * k + 1) = {(z k).2.2.2.1} := fun k => by
    obtain ⟨h1, h2, -, -⟩ := hl k
    simp only [hD, h1, h2, ite_true, Nat.add_one_ne_zero, ite_false]
  have hD2 : ∀ k : ℕ, D (2 * k + 2) = {(z k).2.2.2.2} := fun k => by
    obtain ⟨-, -, h1, h2⟩ := hl k
    simp only [hD, h1, h2, Nat.add_one_ne_zero, ite_false, one_ne_zero]
  have hset : {ω : Marks d | ∀ k : Fin n, draw ω k.val = emb (y k)}
      = Set.pi (Finset.range (2 * n + 1) : Set ℕ) T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro H i hi
      have H' : ∀ k < n, draw ω k = emb (z k) := fun k hk => by
        rw [hzy ⟨k, hk⟩]; exact H ⟨k, hk⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [hA]
        split_ifs with h'
        · exact congrArg Prod.fst (H' i h')
        · trivial
      · simp only [hB]
        split_ifs with h'
        · exact congrArg (fun x => x.2.1) (H' i h')
        · trivial
      · simp only [hC]
        split_ifs with h'
        · exact congrArg (fun x => x.2.2.1) (H' i h')
        · trivial
      · simp only [hD]
        split_ifs with h0 hc
        · trivial
        · have hp' : parent i < n := by unfold parent; omega
          have hi' : 2 * parent i + 1 = i := by unfold childNo at hc; unfold parent; omega
          have := congrArg (fun x => x.2.2.2.1) (H' _ hp')
          simp only [draw, emb, hi'] at this
          exact this
        · have hp' : parent i < n := by unfold parent; omega
          have hi' : 2 * parent i + 2 = i := by unfold childNo at hc; unfold parent; omega
          have := congrArg (fun x => x.2.2.2.2) (H' _ hp')
          simp only [draw, emb, hi'] at this
          exact this
    · intro H k
      have hk := k.isLt
      obtain ⟨h1, h2, h3, -⟩ := H k.val (by omega)
      have h4 := (H (2 * k.val + 1) (by omega)).2.2.2
      have h5 := (H (2 * k.val + 2) (by omega)).2.2.2
      simp only [hA, hk, ite_true, Set.mem_singleton_iff] at h1
      simp only [hB, hk, ite_true, Set.mem_singleton_iff] at h2
      simp only [hC, hk, ite_true, Set.mem_singleton_iff] at h3
      rw [hD1, Set.mem_singleton_iff] at h4
      rw [hD2, Set.mem_singleton_iff] at h5
      rw [← hzy k]
      unfold draw emb
      rw [h1, h2, h3, h4, h5]
  refine ⟨hset ▸ MeasurableSet.pi (Finset.countable_toSet _) fun i _ => hTm i, ?_⟩
  rw [hset]
  unfold marksLaw
  rw [Measure.infinitePi_pi _ fun i _ => hTm i]
  have hfac : ∀ i, markLaw d lam r p (T i)
      = (stepLaw d (A i) * (coin01 (sOf lam) (B i) * coin01 r (C i))) * coin01 p (D i) := by
    intro i
    unfold markLaw
    simp only [hT, Measure.prod_prod]
    ring
  rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib]
  have h1 : ∏ i ∈ Finset.range (2 * n + 1),
        (stepLaw d (A i) * (coin01 (sOf lam) (B i) * coin01 r (C i)))
      = ∏ i ∈ Finset.range n,
        (stepLaw d (A i) * (coin01 (sOf lam) (B i) * coin01 r (C i))) := by
    refine (Finset.prod_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm
    rw [Finset.mem_range] at hi
    simp only [hA, hB, hC, hi, ite_false, measure_univ, mul_one]
  have h2 : coin01 p (D 0) = 1 := by
    rw [show D 0 = Set.univ by simp [hD], measure_univ]
  rw [h1, prod_heap, h2, one_mul, ← Finset.prod_mul_distrib, Finset.prod_range]
  have hW : ∀ v : ADraw d, 0 ≤ wt (sOf lam) r p v := by
    intro v
    have hb : ∀ q b, 0 ≤ q → q ≤ 1 → 0 ≤ bw q b := by
      intro q b h0 h1
      unfold bw; split_ifs <;> linarith
    unfold wt Wb
    exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (hb _ _ hs0 hs1)
      (hb _ _ hr.1 hr.2)) (hb _ _ hp.1 hp.2)) (hb _ _ hp.1 hp.2))
  rw [ENNReal.ofReal_prod_of_nonneg fun k _ => hW _]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hk := k.isLt
  have hb : ∀ q b, 0 ≤ q → q ≤ 1 → 0 ≤ bw q b := by
    intro q b h0 h1
    unfold bw; split_ifs <;> linarith
  have e1 : stepLaw d (A k.val) = ENNReal.ofReal (2 * (d : ℝ))⁻¹ := by
    simp only [hA, hk, ite_true]
    rw [stepLaw_nbr hd, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  have e2 : coin01 (sOf lam) (B k.val) = ENNReal.ofReal (bw (sOf lam) (y k).2.1) := by
    simp only [hB, hk, ite_true, hzy]
    exact coin01_single _ hs0 hs1 _
  have e3 : coin01 r (C k.val) = ENNReal.ofReal (bw r (y k).2.2.1) := by
    simp only [hC, hk, ite_true, hzy]
    exact coin01_single _ hr.1 hr.2 _
  have e4 : coin01 p (D (2 * k.val + 1)) = ENNReal.ofReal (bw p (y k).2.2.2.1) := by
    rw [hD1, hzy]; exact coin01_single _ hp.1 hp.2 _
  have e5 : coin01 p (D (2 * k.val + 2)) = ENNReal.ofReal (bw p (y k).2.2.2.2) := by
    rw [hD2, hzy]; exact coin01_single _ hp.1 hp.2 _
  have n2 := hb _ (y k).2.1 hs0 hs1
  have n3 := hb _ (y k).2.2.1 hr.1 hr.2
  have n4 := hb _ (y k).2.2.2.1 hp.1 hp.2
  have n5 := hb _ (y k).2.2.2.2 hp.1 hp.2
  rw [e1, e2, e3, e4, e5]
  unfold wt Wb
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (mul_nonneg (mul_nonneg n2 n3) n4),
    ENNReal.ofReal_mul (mul_nonneg n2 n3), ENNReal.ofReal_mul n2]
  ring

/-- Expectation over `n` independent draws. -/
noncomputable def Ex (s r p : ℝ) {n : ℕ} (Φ : (Fin n → ADraw d) → ℝ) : ℝ :=
  ∑ y : Fin n → ADraw d, (∏ k, wt s r p (y k)) * Φ y

/-- The probability of an event of the draws of the first `n` vertices. -/
lemma prob_event (hd : 0 < d) (lam r p : ℝ) (hs0 : 0 ≤ sOf lam) (hs1 : sOf lam ≤ 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (Ψ : (Fin n → RDraw d) → Prop) [DecidablePred Ψ] :
    (marksLaw d lam r p).real {ω | Ψ fun k => draw ω k.val}
      = Ex (sOf lam) r p (fun y : Fin n → ADraw d => if Ψ (fun k => emb (y k)) then 1 else 0) := by
  classical
  have : IsProbabilityMeasure (marksLaw d lam r p) := by unfold marksLaw; infer_instance
  set E : (Fin n → ADraw d) → Set (Marks d) :=
    fun y => {ω | ∀ k : Fin n, draw ω k.val = emb (y k)} with hE
  have hsteps : ∀ᵐ ω ∂marksLaw d lam r p, ∀ k, (ω k).1 ∈ Set.range (nbr (0 : Site d)) := by
    rw [ae_all_iff]
    intro k
    have hm : (marksLaw d lam r p).map (fun ω => (ω k).1) = stepLaw d := by
      have e1 : (fun ω : Marks d => (ω k).1) = Prod.fst ∘ (fun ω : Marks d => ω k) := rfl
      rw [e1, ← Measure.map_map measurable_fst (measurable_pi_apply k)]
      unfold marksLaw
      rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw d lam r p) k).map_eq]
      unfold markLaw
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hmeas : Measurable fun ω : Marks d => (ω k).1 :=
      measurable_fst.comp (measurable_pi_apply k)
    have : ∀ᵐ x ∂stepLaw d, x ∈ Set.range (nbr (0 : Site d)) := stepLaw_compl hd
    rw [← hm] at this
    exact ae_of_ae_map hmeas.aemeasurable this
  have hae : ({ω | Ψ fun k => draw ω k.val} : Set (Marks d))
      =ᵐ[marksLaw d lam r p] ⋃ y ∈ Finset.univ.filter (fun y => Ψ fun k => emb (y k)), E y := by
    filter_upwards [hsteps] with ω hω
    refine propext ?_
    change (Ψ fun k => draw ω k.val) ↔
      ω ∈ ⋃ y ∈ Finset.univ.filter (fun y : Fin n → ADraw d => Ψ fun k => emb (y k)), E y
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, hE,
      Set.mem_ofPred_eq]
    constructor
    · intro H
      choose e he using fun k : Fin n => hω k.val
      set y : Fin n → ADraw d := fun k => (e k, (draw ω k.val).2) with hy
      have hyk : (fun k => emb (y k)) = fun k => draw ω k.val := by
        funext k
        exact Prod.ext (he k) rfl
      exact ⟨y, hyk ▸ H, fun k => (congrFun hyk k).symm⟩
    · rintro ⟨y, hy, H⟩
      have : (fun k : Fin n => draw ω k.val) = fun k => emb (y k) := funext H
      rw [this]; exact hy
  rw [measureReal_congr hae, measureReal_biUnion_finset]
  · unfold Ex
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h := (prob_draws hd lam r p hs0 hs1 hr hp n y).2
    have hnn : 0 ≤ ∏ k, wt (sOf lam) r p (y k) := by
      refine Finset.prod_nonneg fun k _ => ?_
      have hb : ∀ q b, 0 ≤ q → q ≤ 1 → 0 ≤ bw q b := by
        intro q b h0 h1
        unfold bw; split_ifs <;> linarith
      unfold wt Wb
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (hb _ _ hs0 hs1)
        (hb _ _ hr.1 hr.2)) (hb _ _ hp.1 hp.2)) (hb _ _ hp.1 hp.2))
    have hreal : (marksLaw d lam r p).real (E y) = ∏ k, wt (sOf lam) r p (y k) := by
      rw [measureReal_def, hE]
      simp only
      rw [h, ENNReal.toReal_ofReal hnn]
    rw [hreal]
    by_cases hc : Ψ fun k => emb (y k) <;> simp [hc]
  · intro y _ y' _ hne
    refine Set.disjoint_left.2 fun ω h1 h2 => hne (funext fun k => emb_injective ?_)
    exact (h1 k).symm.trans (h2 k)
  · exact fun y _ => (prob_draws hd lam r p hs0 hs1 hr hp n y).1

/-- A coordinate which the rest does not read can be drawn first. -/
lemma Ex_peel (hd : 0 < d) (s r p : ℝ) {n : ℕ} (i0 : Fin n)
    (Φ : ADraw d → (Fin n → ADraw d) → ℝ)
    (hΦ : ∀ v y u, Φ v (Function.update y i0 u) = Φ v y) :
    Ex s r p (fun y => Φ (y i0) y) = ∑ v, wt s r p v * Ex s r p (Φ v) := by
  set W : (Fin n → ADraw d) → ℝ := fun y => ∏ k, wt s r p (y k) with hW
  have hsw : ∀ (y : Fin n → ADraw d) u,
      W (Function.update y i0 u) * wt s r p (y i0) = W y * wt s r p u := by
    intro y u
    have h1 : W (Function.update y i0 u)
        = wt s r p u * ∏ k ∈ Finset.univ.erase i0, wt s r p (y k) := by
      simp only [hW]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have h2 : W y = wt s r p (y i0) * ∏ k ∈ Finset.univ.erase i0, wt s r p (y k) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)).symm
    rw [h1, h2]; ring
  let σ : (Fin n → ADraw d) × ADraw d → (Fin n → ADraw d) × ADraw d :=
    fun q => (Function.update q.1 i0 q.2, q.1 i0)
  have hσ : Function.Involutive σ := by
    rintro ⟨y, u⟩
    simp only [σ, Function.update_self, Function.update_idem, Function.update_eq_self]
  have key : ∑ q : (Fin n → ADraw d) × ADraw d, W q.1 * wt s r p q.2 * Φ (q.1 i0) q.1
      = ∑ q : (Fin n → ADraw d) × ADraw d, W q.1 * wt s r p q.2 * Φ q.2 q.1 := by
    refine Fintype.sum_equiv (hσ.toPerm σ) _ _ fun q => ?_
    obtain ⟨y, u⟩ := q
    simp only [Function.Involutive.coe_toPerm, σ]
    rw [hsw, hΦ]
  have hL : ∑ q : (Fin n → ADraw d) × ADraw d, W q.1 * wt s r p q.2 * Φ (q.1 i0) q.1
      = Ex s r p (fun y => Φ (y i0) y) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : ∑ u : ADraw d, W y * wt s r p u * Φ (y i0) y
        = W y * Φ (y i0) y * ∑ u : ADraw d, wt s r p u := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [this, sum_wt hd, mul_one]
  have hR : ∑ q : (Fin n → ADraw d) × ADraw d, W q.1 * wt s r p q.2 * Φ q.2 q.1
      = ∑ v, wt s r p v * Ex s r p (Φ v) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold Ex
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by simp only [hW]; ring
  rw [← hL, key, hR]

lemma Ex_const (hd : 0 < d) (s r p : ℝ) (n : ℕ) (a : ℝ) :
    Ex s r p (fun _ : Fin n → ADraw d => a) = a := by
  unfold Ex
  have : ∑ y : Fin n → ADraw d, ∏ k, wt s r p (y k) = 1 := by
    rw [← Fintype.prod_sum (fun _ : Fin n => fun v : ADraw d => wt s r p v)]
    simp only [sum_wt hd, Finset.prod_const_one]
  rw [← Finset.sum_mul, this, one_mul]

/-! ### The draws one after the other -/

/-- The expectation of `φ` after the vertices `ks` are processed with independent draws. -/
noncomputable def rexp (s r p : ℝ) (φ : RForest d → ℝ) : List ℕ → RForest d → ℝ
  | [], G => φ G
  | k :: ks, G =>
    if rpending G k then ∑ v : ADraw d, wt s r p v * rexp s r p φ ks (radd G k (emb v))
    else rexp s r p φ ks G

/-- The draws of `y`, continued by a fixed one. -/
def ext {n : ℕ} (y : Fin n → RDraw d) : ℕ → RDraw d := fun k =>
  if hk : k < n then y ⟨k, hk⟩ else (0, false, false, false, false)

lemma rrun_congr (x x' : ℕ → RDraw d) (ks : List ℕ) (hx : ∀ k ∈ ks, x k = x' k)
    (G : RForest d) : rrun x ks G = rrun x' ks G := by
  induction ks generalizing G with
  | nil => rfl
  | cons k ks ih =>
    unfold rrun at ih ⊢
    simp only [List.foldl_cons]
    rw [hx k List.mem_cons_self]
    exact ih (fun j hj => hx j (List.mem_cons_of_mem _ hj)) _

lemma rrun_ext_update {n : ℕ} (y : Fin n → ADraw d) (i0 : Fin n) (u : ADraw d) (ks : List ℕ)
    (hi : i0.val ∉ ks) (G : RForest d) :
    rrun (ext fun k => emb (Function.update y i0 u k)) ks G
      = rrun (ext fun k => emb (y k)) ks G := by
  refine rrun_congr _ _ _ (fun k hk => ?_) _
  unfold ext
  split_ifs with hkn
  · have : (⟨k, hkn⟩ : Fin n) ≠ i0 := fun H => hi (by rw [← H]; exact hk)
    change emb (Function.update y i0 u ⟨k, hkn⟩) = emb (y ⟨k, hkn⟩)
    rw [Function.update_of_ne this]
  · rfl

lemma Ex_rrun (hd : 0 < d) (s r p : ℝ) (φ : RForest d → ℝ) {n : ℕ} (ks : List ℕ)
    (hnd : ks.Nodup) (hks : ∀ k ∈ ks, k < n) (G : RForest d) :
    Ex s r p (fun y : Fin n → ADraw d => φ (rrun (ext fun k => emb (y k)) ks G))
      = rexp s r p φ ks G := by
  induction ks generalizing G with
  | nil => exact Ex_const hd s r p n (φ G)
  | cons k ks ih =>
    have hkn : k < n := hks k List.mem_cons_self
    have hnd' := (List.nodup_cons.1 hnd)
    have hks' : ∀ j ∈ ks, j < n := fun j hj => hks j (List.mem_cons_of_mem _ hj)
    have hstep : ∀ y : Fin n → ADraw d, rrun (ext fun j => emb (y j)) (k :: ks) G
        = rrun (ext fun j => emb (y j)) ks
          (if rpending G k then radd G k (emb (y ⟨k, hkn⟩)) else G) := by
      intro y
      have : ext (fun j => emb (y j)) k = emb (y ⟨k, hkn⟩) := by simp [ext, hkn]
      unfold rrun
      rw [List.foldl_cons, this]
    simp only [hstep]
    rw [rexp]
    by_cases hp : rpending G k = true
    · simp only [hp, ite_true]
      rw [Ex_peel hd s r p (⟨k, hkn⟩ : Fin n)
        (fun v y => φ (rrun (ext fun j => emb (y j)) ks (radd G k (emb v))))
        (fun v y u => by rw [rrun_ext_update _ _ _ _ hnd'.1])]
      exact Finset.sum_congr rfl fun v _ => by rw [ih hnd'.2 hks']
    · simp only [hp, Bool.false_eq_true, ite_false]
      exact ih hnd'.2 hks' G

/-! ### Axes and directions -/

/-- The direction of a step, when `δ` gives the positive direction of every axis. -/
def dirOf (δ : ℕ → Fin d × Bool) (e : Step h) : Fin d × Bool :=
  ((δ e.1.val).1, (δ e.1.val).2 == e.2)

/-- The forest `F` with axes and the forest `G` on `ℤ^d` describe the same vertices: `l` axes
have appeared, `δ` sends them to different coordinates, and `k` is the next vertex. -/
structure Rel (F : Forest h) (G : RForest d) (k l : ℕ) (δ : ℕ → Fin d × Bool) : Prop where
  axes : axesBefore F k = l
  le : l ≤ k
  inj : ∀ i j, i < l → j < l → (δ i).1 = (δ j).1 → i = j
  none : ∀ j, F j = none ↔ G j = none
  rest : ∀ j a b, F j = some a → G j = some b → a.2 = b.2
  step : ∀ j a b, j ≠ 0 → F j = some a → G j = some b → a.1.1.val < l ∧ b.1 = nbr 0 (dirOf δ a.1)
  tail : ∀ j, k ≤ j → F j = Option.none

/-- The linear map which sends the axis `i` to its direction. -/
def Lm (l : ℕ) (δ : ℕ → Fin d × Bool) (v : Fin (2 ^ (h + 1)) → ℤ) : Site d := fun c =>
  ∑ i : Fin (2 ^ (h + 1)), if i.val < l then v i * nbr (0 : Site d) (δ i.val) c else 0

lemma Lm_zero (l : ℕ) (δ : ℕ → Fin d × Bool) : Lm (h := h) l δ 0 = 0 := by
  funext c; simp [Lm]

lemma Lm_add (l : ℕ) (δ : ℕ → Fin d × Bool) (v w : Fin (2 ^ (h + 1)) → ℤ) :
    Lm l δ (v + w) = Lm l δ v + Lm l δ w := by
  funext c
  simp only [Lm, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma Lm_unit (l : ℕ) (δ : ℕ → Fin d × Bool) (e : Step h) (he : e.1.val < l) :
    Lm l δ (unit e) = nbr 0 (dirOf δ e) := by
  funext c
  unfold Lm
  rw [Finset.sum_eq_single e.1]
  · rw [ite_eq_left he]
    unfold unit dirOf
    rw [Pi.single_eq_same]
    obtain ⟨i, b, hδ⟩ : ∃ i b, δ e.1.val = (i, b) := ⟨_, _, rfl⟩
    rw [hδ]
    rw [nbr_zero, nbr_zero]
    by_cases hc : c = i
    · subst hc
      simp only [Pi.single_eq_same]
      cases b <;> cases e.2 <;> simp
    · simp [hc]
  · intro i _ hi
    have : unit e i = 0 := by unfold unit; rw [Pi.single_eq_of_ne hi]
    simp [this]
  · exact fun H => absurd (Finset.mem_univ _) H

lemma Lm_injective (l : ℕ) (δ : ℕ → Fin d × Bool)
    (inj : ∀ i j, i < l → j < l → (δ i).1 = (δ j).1 → i = j)
    (v w : Fin (2 ^ (h + 1)) → ℤ) (hv : ∀ i : Fin (2 ^ (h + 1)), l ≤ i.val → v i = 0)
    (hw : ∀ i : Fin (2 ^ (h + 1)), l ≤ i.val → w i = 0) (H : Lm l δ v = Lm l δ w) : v = w := by
  funext i
  by_cases hi : i.val < l
  swap
  · rw [hv i (by omega), hw i (by omega)]
  have key : ∀ u : Fin (2 ^ (h + 1)) → ℤ,
      Lm l δ u (δ i.val).1 = u i * (if (δ i.val).2 then 1 else -1) := by
    intro u
    unfold Lm
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left hi, show δ i.val = ((δ i.val).1, (δ i.val).2) from rfl, nbr_zero,
        Pi.single_eq_same]
    · intro j _ hj
      split_ifs with hjl
      · have : (δ i.val).1 ≠ (δ j.val).1 := fun H' => hj (Fin.ext (inj _ _ hjl hi H'.symm))
        rw [show δ j.val = ((δ j.val).1, (δ j.val).2) from rfl, nbr_zero,
          Pi.single_eq_of_ne this, mul_zero]
      · rfl
    · exact fun H => absurd (Finset.mem_univ _) H
  have := congrFun H (δ i.val).1
  rw [key, key] at this
  refine mul_right_cancel₀ ?_ this
  split_ifs <;> norm_num

lemma fpos_supp (F : Forest h) (l : ℕ) (hF : ∀ j a, j ≠ 0 → F j = some a → a.1.1.val < l)
    (j : ℕ) (i : Fin (2 ^ (h + 1))) (hi : l ≤ i.val) : fpos F j i = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [fpos]; rfl
    | succ j =>
      have hpar : parent (j + 1) < j + 1 := by unfold parent; omega
      rw [fpos, Pi.add_apply, ih _ hpar, zero_add]
      cases hFj : F (j + 1) with
      | none => rfl
      | some a =>
        have h1 := hF (j + 1) a (by omega) hFj
        have : i ≠ a.1.1 := by
          rintro rfl; omega
        simp only [Option.elim_some, unit, Node.step]
        rw [Pi.single_eq_of_ne this]

lemma rpos_eq {F : Forest h} {G : RForest d} {k l : ℕ} {δ : ℕ → Fin d × Bool}
    (R : Rel F G k l δ) (j : ℕ) : rpos G j = Lm l δ (fpos F j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [rpos, fpos, Lm_zero]
    | succ j =>
      have hpar : parent (j + 1) < j + 1 := by unfold parent; omega
      rw [rpos, fpos, Lm_add, ih _ hpar]
      congr 1
      cases hFj : F (j + 1) with
      | none =>
        rw [(R.none _).1 hFj]
        simp [Lm_zero]
      | some a =>
        cases hGj : G (j + 1) with
        | none => rw [(R.none _).2 hGj] at hFj; simp at hFj
        | some b =>
          obtain ⟨h1, h2⟩ := R.step (j + 1) a b (by omega) hFj hGj
          simp only [Option.elim_some, Node.step]
          rw [Lm_unit _ _ _ h1, h2]

lemma pending_eq {F : Forest h} {G : RForest d} {k l : ℕ} {δ : ℕ → Fin d × Bool}
    (R : Rel F G k l δ) (j : ℕ) : pending F j = rpending G j := by
  unfold pending rpending
  cases hF : F (parent j) with
  | none => rw [(R.none _).1 hF]; rfl
  | some a =>
    cases hG : G (parent j) with
    | none => rw [(R.none _).2 hG] at hF; simp at hF
    | some b =>
      have := R.rest _ a b hF hG
      simp only [Option.elim_some, Node.kid, this]

lemma Rel.skip {F : Forest h} {G : RForest d} {k l : ℕ} {δ : ℕ → Fin d × Bool}
    (R : Rel F G k l δ) : Rel F G (k + 1) l δ where
  axes := by
    rw [← R.axes]
    unfold axesBefore
    rw [Finset.range_add_one, Finset.sup_insert, R.tail k le_rfl]
    simp
  le := Nat.le_succ_of_le R.le
  inj := R.inj
  none := R.none
  rest := R.rest
  step := R.step
  tail j hj := R.tail j (by omega)

/-! ### One vertex -/

open scoped Classical in
/-- The step with axes of a direction. -/
noncomputable def absD (δ : ℕ → Fin d × Bool) (l : ℕ) (hl : l < 2 ^ (h + 1)) (v : Fin d × Bool) :
    Step h :=
  if H : ∃ i, i < l ∧ (δ i).1 = v.1 then
    (⟨Nat.find H, lt_trans (Nat.find_spec H).1 hl⟩, (δ (Nat.find H)).2 == v.2)
  else (⟨l, hl⟩, true)

open scoped Classical in
/-- The directions after the direction `v` has appeared. -/
noncomputable def updD (δ : ℕ → Fin d × Bool) (l : ℕ) (v : Fin d × Bool) : ℕ → Fin d × Bool :=
  if ∃ i, i < l ∧ (δ i).1 = v.1 then δ else Function.update δ l v

open scoped Classical in
/-- The number of axes after the direction `v` has appeared. -/
noncomputable def updL (δ : ℕ → Fin d × Bool) (l : ℕ) (v : Fin d × Bool) : ℕ :=
  if ∃ i, i < l ∧ (δ i).1 = v.1 then l else l + 1

lemma beq_beq_self (a b : Bool) : (a == (a == b)) = b := by
  cases a <;> cases b <;> rfl

lemma updD_of_lt (δ : ℕ → Fin d × Bool) (l : ℕ) (v : Fin d × Bool) (i : ℕ) (hi : i < l) :
    updD δ l v i = δ i := by
  unfold updD
  split_ifs
  · rfl
  · rw [Function.update_of_ne (by omega)]

lemma le_updL (δ : ℕ → Fin d × Bool) (l : ℕ) (v : Fin d × Bool) : l ≤ updL δ l v := by
  unfold updL; split_ifs <;> omega

lemma updL_le (δ : ℕ → Fin d × Bool) (l : ℕ) (v : Fin d × Bool) : updL δ l v ≤ l + 1 := by
  unfold updL; split_ifs <;> omega

lemma absD_spec (δ : ℕ → Fin d × Bool) (l : ℕ) (hl : l < 2 ^ (h + 1)) (v : Fin d × Bool)
    (inj : ∀ i j, i < l → j < l → (δ i).1 = (δ j).1 → i = j) :
    (absD δ l hl v).1.val < updL δ l v ∧ dirOf (updD δ l v) (absD δ l hl v) = v ∧
      max l ((absD δ l hl v).1.val + 1) = updL δ l v ∧
      ∀ i j, i < updL δ l v → j < updL δ l v →
        (updD δ l v i).1 = (updD δ l v j).1 → i = j := by
  classical
  unfold absD updL updD dirOf
  by_cases H : ∃ i, i < l ∧ (δ i).1 = v.1
  · simp only [dite_eq_left_of_eq_true (eq_true H), ite_eq_left H]
    have hs := Nat.find_spec H
    refine ⟨hs.1, ?_, max_eq_left (by have := hs.1; omega), inj⟩
    exact Prod.ext hs.2 (beq_beq_self _ _)
  · simp only [dite_eq_right_of_eq_false (eq_false H), ite_eq_right H]
    refine ⟨Nat.lt_succ_self l, ?_, max_eq_right (Nat.le_succ l), fun i j hi hj he => ?_⟩
    · rw [Function.update_self]
      exact Prod.ext rfl (by cases v.2 <;> rfl)
    · by_cases hil : i = l <;> by_cases hjl : j = l
      · omega
      · rw [hil, Function.update_self, Function.update_of_ne hjl] at he
        exact absurd ⟨j, by omega, he.symm⟩ H
      · rw [hjl, Function.update_self, Function.update_of_ne hil] at he
        exact absurd ⟨i, by omega, he⟩ H
      · rw [Function.update_of_ne hil, Function.update_of_ne hjl] at he
        exact inj i j (by omega) (by omega) he

lemma Rel.add {F : Forest h} {G : RForest d} {k l : ℕ} {δ : ℕ → Fin d × Bool}
    (R : Rel F G k l δ) (hk : k ≠ 0) (hl : l < 2 ^ (h + 1)) (v : ADraw d) :
    Rel (addNode F k (absD δ l hl v.1, v.2)) (radd G k (emb v)) (k + 1) (updL δ l v.1)
      (updD δ l v.1) := by
  obtain ⟨e, c⟩ := v
  obtain ⟨h1, h2, h3, h4⟩ := absD_spec δ l hl e R.inj
  set a0 := absD δ l hl e with ha0
  set δ' := updD δ l e with hδ'
  set l' := updL δ l e with hl'
  have hll : l ≤ l' := le_updL δ l e
  have hstepF : ∀ j a, j ≠ 0 → F j = some a → a.1.1.val < l := by
    intro j a hj hF
    cases hG : G j with
    | none => rw [(R.none _).2 hG] at hF; simp at hF
    | some b => exact (R.step j a b hj hF hG).1
  have hstepF' : ∀ j a, j ≠ 0 → F j = some a → a.1.1.val < l' := fun j a hj hF =>
    lt_of_lt_of_le (hstepF j a hj hF) hll
  -- the old vertices keep their directions
  have R' : Rel F G k l' δ' → True := fun _ => trivial
  have hdir : ∀ e' : Step h, e'.1.val < l → dirOf δ' e' = dirOf δ e' := by
    intro e' he'
    unfold dirOf
    rw [hδ', updD_of_lt δ l e _ he']
  have hpos : ∀ j, rpos G j = Lm l' δ' (fpos F j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => rw [rpos, fpos, Lm_zero]
      | succ j =>
        have hpar : parent (j + 1) < j + 1 := by unfold parent; omega
        rw [rpos, fpos, Lm_add, ih _ hpar]
        congr 1
        cases hFj : F (j + 1) with
        | none =>
          rw [(R.none _).1 hFj]
          simp [Lm_zero]
        | some a =>
          cases hGj : G (j + 1) with
          | none => rw [(R.none _).2 hGj] at hFj; simp at hFj
          | some b =>
            obtain ⟨g1, g2⟩ := R.step (j + 1) a b (by omega) hFj hGj
            simp only [Option.elim_some, Node.step]
            rw [Lm_unit _ _ _ (lt_of_lt_of_le g1 hll), hdir _ g1, g2]
  set x := fpos F (parent k) + unit a0 with hx
  set y := rpos G (parent k) + nbr (0 : Site d) e with hy
  have hxy : y = Lm l' δ' x := by
    rw [hx, Lm_add, Lm_unit _ _ _ h1, h2, hy, hpos]
  have hxs : ∀ i : Fin (2 ^ (h + 1)), l' ≤ i.val → x i = 0 := by
    intro i hi
    have : i ≠ a0.1 := by
      rintro rfl; omega
    rw [hx, Pi.add_apply, fpos_supp F l' hstepF' _ i hi, zero_add]
    unfold unit
    rw [Pi.single_eq_of_ne this]
  have hprior : ((Finset.range k).filter fun j => (G j).isSome = true ∧ rpos G j = y)
      = (Finset.range k).filter fun j => (F j).isSome = true ∧ fpos F j = x := by
    refine Finset.filter_congr fun j _ => and_congr ?_ ?_
    · rw [Option.isSome_iff_ne_none, Option.isSome_iff_ne_none, ne_eq, ne_eq, R.none]
    · rw [hpos, hxy]
      constructor
      · exact Lm_injective l' δ' h4 _ _ (fpos_supp F l' hstepF' j) hxs
      · exact fun H => by rw [H]
  set prior := (Finset.range k).filter fun j => (F j).isSome = true ∧ fpos F j = x with hpr
  set old : Bool := if hp : prior.Nonempty then (F (prior.max' hp)).elim false Node.fresh
    else c.2.1 with hold
  have holdG : (if hp : prior.Nonempty then (G (prior.max' hp)).elim false (fun n => n.2.2.1)
      else c.2.1) = old := by
    rw [hold]
    split_ifs with hp
    · have hm : prior.max' hp ∈ (Finset.range k).filter
          (fun j => (F j).isSome = true ∧ fpos F j = x) := Finset.max'_mem _ hp
      rw [Finset.mem_filter] at hm
      cases hF : F (prior.max' hp) with
      | none => rw [hF] at hm; simp at hm
      | some a =>
        cases hG : G (prior.max' hp) with
        | none => rw [(R.none _).2 hG] at hF; simp at hF
        | some b =>
          have := R.rest _ a b hF hG
          simp only [Option.elim_some, Node.fresh, this]
    · rfl
  have hF' : addNode F k (a0, c) = Function.update F k (some (a0, old, c.1, !decide prior.Nonempty,
      c.2.2.1 && !(c.1 && !old), c.2.2.2 && (old && !c.1))) := by
    unfold addNode
    rfl
  have hG' : radd G k (emb (e, c)) = Function.update G k (some (nbr 0 e, old, c.1,
      !decide prior.Nonempty, c.2.2.1 && !(c.1 && !old), c.2.2.2 && (old && !c.1))) := by
    unfold radd emb rnode
    simp only [← hy, hprior, holdG]
  rw [hF', hG']
  refine ⟨?_, ?_, h4, ?_, ?_, ?_, ?_⟩
  · have hax : axesBefore F k = l := R.axes
    have hsame : (Finset.range k).sup (fun j => if j = 0 then 0 else
          (Function.update F k (some (a0, old, c.1, !decide prior.Nonempty,
            c.2.2.1 && !(c.1 && !old), c.2.2.2 && (old && !c.1))) j).elim 0
              (fun n => n.step.1.val + 1))
        = l := by
      rw [← hax]
      unfold axesBefore
      refine Finset.sup_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [Function.update_of_ne (by omega)]
    unfold axesBefore
    rw [Finset.range_add_one, Finset.sup_insert, hsame, Function.update_self, ite_eq_right hk]
    simp only [Option.elim_some, Node.step]
    rw [max_comm]
    exact h3
  · have := updL_le δ l e
    have := R.le
    omega
  · intro j
    by_cases hj : j = k
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact R.none j
  · intro j a b ha hb
    by_cases hj : j = k
    · subst hj
      rw [Function.update_self] at ha hb
      rw [← Option.some.inj ha, ← Option.some.inj hb]
    · rw [Function.update_of_ne hj] at ha hb
      exact R.rest j a b ha hb
  · intro j a b hj0 ha hb
    by_cases hj : j = k
    · subst hj
      rw [Function.update_self] at ha hb
      rw [← Option.some.inj ha, ← Option.some.inj hb]
      exact ⟨h1, by rw [h2]⟩
    · rw [Function.update_of_ne hj] at ha hb
      obtain ⟨g1, g2⟩ := R.step j a b hj0 ha hb
      exact ⟨lt_of_lt_of_le g1 hll, by rw [hdir _ g1]; exact g2⟩
  · intro j hj
    rw [Function.update_of_ne (by omega)]
    exact R.tail j (by omega)

/-! ### One draw on both sides -/

lemma absD_eq_iff (δ : ℕ → Fin d × Bool) (l : ℕ) (hl : l < 2 ^ (h + 1))
    (inj : ∀ i j, i < l → j < l → (δ i).1 = (δ j).1 → i = j) (e : Step h) (he : e.1.val < l)
    (v : Fin d × Bool) : absD δ l hl v = e ↔ v = dirOf δ e := by
  classical
  constructor
  · intro H
    unfold absD at H
    split_ifs at H with hx
    · rw [← H]
      unfold dirOf
      exact Prod.ext (Nat.find_spec hx).2.symm (beq_beq_self _ _).symm
    · rw [← H] at he
      exact absurd he (lt_irrefl l)
  · rintro rfl
    have hx : ∃ i, i < l ∧ (δ i).1 = (dirOf δ e).1 := ⟨e.1.val, he, rfl⟩
    have hf : Nat.find hx = e.1.val :=
      inj _ _ (Nat.find_spec hx).1 he (Nat.find_spec hx).2
    unfold absD
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    refine Prod.ext (Fin.ext hf) ?_
    change ((δ (Nat.find hx)).2 == (dirOf δ e).2) = e.2
    rw [hf]
    exact beq_beq_self _ _

/-- A uniform direction, read with its axis, has the step weights. -/
lemma step_sum (r p : ℝ) (hd : 0 < d) (δ : ℕ → Fin d × Bool) (l : ℕ) (hl : l < 2 ^ (h + 1))
    (hld : l ≤ d) (inj : ∀ i j, i < l → j < l → (δ i).1 = (δ j).1 → i = j) (g : Step h → ℝ) :
    ∑ v : Fin d × Bool, (2 * (d : ℝ))⁻¹ * g (absD δ l hl v)
      = ∑ e : Step h, ev (stepWeight l e) r p (tauOf d) * g e := by
  classical
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have htau : tauOf d = (2 * (d : ℝ))⁻¹ := by
    unfold tauOf; rw [one_div]
  rw [← Finset.sum_fiberwise Finset.univ (absD δ l hl)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hfib : ∑ v ∈ Finset.univ.filter (fun v => absD δ l hl v = e),
        (2 * (d : ℝ))⁻¹ * g (absD δ l hl v)
      = ((Finset.univ.filter fun v => absD δ l hl v = e).card : ℝ) * ((2 * (d : ℝ))⁻¹ * g e) := by
    rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [hfib]
  by_cases he : e.1.val < l
  · have : (Finset.univ.filter fun v => absD δ l hl v = e) = {dirOf δ e} := by
      ext v
      rw [Finset.mem_filter, Finset.mem_singleton, absD_eq_iff δ l hl inj e he]
      simp
    have hw : ev (stepWeight l e) r p (tauOf d) = (2 * (d : ℝ))⁻¹ := by
      unfold stepWeight
      rw [ite_eq_left he, ← htau]
      simp [ev]
    rw [this, hw, Finset.card_singleton, Nat.cast_one, one_mul]
  by_cases he' : e.1.val = l ∧ e.2 = true
  · have hmem : ∀ v, absD δ l hl v = e ↔ v.1 ∉ (Finset.range l).image (fun i => (δ i).1) := by
      intro v
      have hiff : v.1 ∉ (Finset.range l).image (fun i => (δ i).1)
          ↔ ¬ ∃ i, i < l ∧ (δ i).1 = v.1 := by
        simp [Finset.mem_image]
      rw [hiff]
      unfold absD
      by_cases hx : ∃ i, i < l ∧ (δ i).1 = v.1
      · rw [dite_eq_left_of_eq_true (eq_true hx)]
        refine iff_of_false (fun H => ?_) (not_not_intro hx)
        have := congrArg (fun q : Step h => q.1.val) H
        simp only at this
        have := (Nat.find_spec hx).1
        omega
      · rw [dite_eq_right_of_eq_false (eq_false hx)]
        exact iff_of_true (Prod.ext (Fin.ext he'.1.symm) he'.2.symm) hx
    have : (Finset.univ.filter fun v => absD δ l hl v = e)
        = ((Finset.range l).image (fun i => (δ i).1))ᶜ ×ˢ Finset.univ := by
      ext v
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, hmem]
      simp
    have hcard : ((Finset.range l).image (fun i => (δ i).1)).card = l := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj H
      exact inj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) H
    have hw : ev (stepWeight l e) r p (tauOf d) = 1 - 2 * (l : ℝ) * (2 * (d : ℝ))⁻¹ := by
      unfold stepWeight
      rw [ite_eq_right he, ite_eq_left he', ← htau]
      simp [ev]
    rw [this, hw, Finset.card_product, Finset.card_compl, hcard, Fintype.card_fin,
      Finset.card_univ, Fintype.card_bool]
    push_cast [hld]
    field_simp
  · have : (Finset.univ.filter fun v => absD δ l hl v = e) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ H
      unfold absD at H
      split_ifs at H with hx
      · apply he
        rw [← H]
        exact (Nat.find_spec hx).1
      · apply he'
        rw [← H]
        exact ⟨rfl, rfl⟩
    have hw : ev (stepWeight l e) r p (tauOf d) = 0 := by
      unfold stepWeight
      rw [ite_eq_right he, ite_eq_right he']
      simp [ev]
    rw [this, hw, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]

lemma ev_sum {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial (Fin 3) ℝ) (r p τ : ℝ) :
    ev (∑ i ∈ S, f i) r p τ = ∑ i ∈ S, ev (f i) r p τ := by
  simp [ev, map_sum]

lemma ev_mul (a b : MvPolynomial (Fin 3) ℝ) (r p τ : ℝ) :
    ev (a * b) r p τ = ev a r p τ * ev b r p τ := by
  simp [ev]

lemma ev_bits (s r p τ : ℝ) (c : Bool × Bool × Bool × Bool) :
    ev (bitWeight (MvPolynomial.C s) c.1) r p τ * ev (bitWeight (MvPolynomial.X 0) c.2.1) r p τ *
      ev (bitWeight (MvPolynomial.X 1) c.2.2.1) r p τ *
      ev (bitWeight (MvPolynomial.X 1) c.2.2.2) r p τ = Wb s r p c := by
  have h0 : ∀ b, ev (bitWeight (MvPolynomial.C s) b) r p τ = bw s b := by
    intro b; cases b <;> simp [ev, bitWeight, bw]
  have h1 : ∀ b, ev (bitWeight (MvPolynomial.X 0) b) r p τ = bw r b := by
    intro b; cases b <;> simp [ev, bitWeight, bw]
  have h2 : ∀ b, ev (bitWeight (MvPolynomial.X 1) b) r p τ = bw p b := by
    intro b; cases b <;> simp [ev, bitWeight, bw]
  rw [h0, h1, h2, h2]
  rfl

/-- The draws on `ℤ^d` and `explore` give the same expectation. -/
theorem rexp_eq_explore (hd : 0 < d) (hhd : 2 ^ (h + 1) ≤ d) (lam r p : ℝ)
    (Φ : Forest h → MvPolynomial (Fin 3) ℝ) (φ : RForest d → ℝ)
    (hΦ : ∀ F G k l δ, Rel F G k l δ → ev (Φ F) r p (tauOf d) = φ G)
    (m k : ℕ) (hk : k ≠ 0) (hkm : k + m ≤ 2 ^ (h + 1) - 1) (F : Forest h) (G : RForest d)
    (l : ℕ) (δ : ℕ → Fin d × Bool) (R : Rel F G k l δ) (hlh : l + m < 2 ^ (h + 1)) :
    rexp (sOf lam) r p φ (List.range' k m) G
      = ev (explore lam Φ (List.range' k m) F) r p (tauOf d) := by
  induction m generalizing k F G l δ with
  | zero => exact (hΦ F G k l δ R).symm
  | succ m ih =>
    rw [List.range'_succ, rexp, explore, pending_eq R]
    by_cases hp : rpending G k = true
    swap
    · rw [ite_eq_right hp, ite_eq_right hp]
      exact ih (k + 1) (by omega) (by omega) F G l δ R.skip (by omega)
    rw [ite_eq_left hp, ite_eq_left hp]
    have hl : l < 2 ^ (h + 1) := by omega
    set g : Step h → Bool × Bool × Bool × Bool → ℝ := fun e c =>
      ev (explore lam Φ (List.range' (k + 1) m) (addNode F k (e, c))) r p (tauOf d) with hg
    have hIH : ∀ v : ADraw d, rexp (sOf lam) r p φ (List.range' (k + 1) m) (radd G k (emb v))
        = g (absD δ l hl v.1) v.2 := by
      intro v
      have hu := updL_le δ l v.1
      exact ih (k + 1) (by omega) (by omega) _ _ _ _ (R.add hk hl v) (by omega)
    have hL : ∑ v : ADraw d, wt (sOf lam) r p v *
          rexp (sOf lam) r p φ (List.range' (k + 1) m) (radd G k (emb v))
        = ∑ c, Wb (sOf lam) r p c *
          ∑ e : Fin d × Bool, (2 * (d : ℝ))⁻¹ * g (absD δ l hl e) c := by
      rw [sum_wt_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hIH (e, c)]
      ring
    have hR : ev (∑ c : Draw h, drawWeight lam (axesBefore F k) c *
          explore lam Φ (List.range' (k + 1) m) (addNode F k c)) r p (tauOf d)
        = ∑ c, Wb (sOf lam) r p c *
          ∑ e : Step h, ev (stepWeight l e) r p (tauOf d) * g e c := by
      rw [ev_sum, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [ev_mul, R.axes, ← ev_bits (sOf lam) r p (tauOf d) c]
      unfold drawWeight
      simp only [ev_mul, hg]
      ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [step_sum r p hd δ l hl (by have := R.le; omega) R.inj (fun e => g e c)]

/-! ### The states agree -/

lemma card_first {α β : Type*} [LinearOrder α] [DecidableEq β] (S : Finset α) (f : α → β)
    [DecidablePred fun i => ∀ i' ∈ S, i' < i → f i' ≠ f i] :
    (S.filter fun i => ∀ i' ∈ S, i' < i → f i' ≠ f i).card = (S.image f).card := by
  set T := S.filter fun i => ∀ i' ∈ S, i' < i → f i' ≠ f i with hT
  have hinj : Set.InjOn f T := by
    intro i hi j hj H
    rw [hT, Finset.coe_filter] at hi hj
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd H (hj.2 i hi.1 hlt)
    · exact heq
    · exact absurd H.symm (hi.2 j hj.1 hgt)
  have himg : T.image f = S.image f := by
    refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.filter_subset _ _)) ?_
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    have hne : (S.filter fun j => f j = f i).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩
    have hm := Finset.mem_filter.1 (Finset.min'_mem _ hne)
    refine Finset.mem_image.2 ⟨_, ?_, hm.2⟩
    rw [hT, Finset.mem_filter]
    refine ⟨hm.1, fun i' hi' hlt H => ?_⟩
    have : (S.filter fun j => f j = f i).min' hne ≤ i' :=
      Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hi', H.trans hm.2⟩)
    exact absurd hlt (not_lt.2 this)
  rw [← himg, Finset.card_image_of_injOn hinj]

lemma canon_eq {F : Forest h} {G : RForest d} {k l : ℕ} {δ : ℕ → Fin d × Bool}
    (R : Rel F G k l δ) : canon F id = rcanon h G := by
  classical
  funext j
  unfold canon rcanon
  simp only [id_eq]
  cases hF : F j.val with
  | none => rw [(R.none _).1 hF]; rfl
  | some a =>
    cases hG : G j.val with
    | none => rw [(R.none _).2 hG] at hF; simp at hF
    | some b =>
      simp only [Option.map_some]
      congr 1
      by_cases hj0 : j.val = 0
      · rw [ite_eq_left hj0, ite_eq_left hj0, R.rest _ a b hF hG]
      rw [ite_eq_right hj0, ite_eq_right hj0]
      obtain ⟨ha1, hb1⟩ := R.step _ a b hj0 hF hG
      -- two vertices use the same axis exactly when their steps are equal or opposite
      have hopp : ∀ u w : Fin d × Bool, (nbr (0 : Site d) u = nbr 0 w ∨
          nbr (0 : Site d) u = -nbr 0 w) ↔ u.1 = w.1 := by
        rintro ⟨i, s⟩ ⟨i', s'⟩
        have hneg : -nbr (0 : Site d) (i', s') = nbr 0 (i', !s') := by
          rw [nbr_zero, nbr_zero, ← Pi.single_neg]
          cases s' <;> simp
        rw [hneg]
        constructor
        · rintro (H | H)
          · have := congrArg Prod.fst (nbr_zero_injective H)
            exact this
          · have := congrArg Prod.fst (nbr_zero_injective H)
            exact this
        · rintro (rfl : i = i')
          cases s <;> cases s' <;> simp
      have hsame : ∀ i i' a1 b1 a2 b2, i ≠ 0 → i' ≠ 0 → F i = some a1 → G i = some b1 →
          F i' = some a2 → G i' = some b2 →
          ((b1.1 = b2.1 ∨ b1.1 = -b2.1) ↔ a1.1.1 = a2.1.1) := by
        intro i i' a1 b1 a2 b2 hi hi' f1 g1 f2 g2
        obtain ⟨x1, y1⟩ := R.step i a1 b1 hi f1 g1
        obtain ⟨x2, y2⟩ := R.step i' a2 b2 hi' f2 g2
        rw [y1, y2, hopp]
        constructor
        · exact fun H => Fin.ext (R.inj _ _ x1 x2 H)
        · intro H
          unfold dirOf
          rw [H]
      have hFG : ∀ i m, F i = some m → ∃ m', G i = some m' := by
        intro i m hm
        cases hg : G i with
        | none => rw [(R.none _).2 hg] at hm; simp at hm
        | some m' => exact ⟨m', rfl⟩
      have hGF : ∀ i m, G i = some m → ∃ m', F i = some m' := by
        intro i m hm
        cases hf : F i with
        | none => rw [(R.none _).1 hf] at hm; simp at hm
        | some m' => exact ⟨m', rfl⟩
      have hcand : ((Finset.range (j.val + 1)).filter fun i => i ≠ 0 ∧
            (F i).elim false (fun m => decide (m.step.1 = a.step.1)) = true)
          = (Finset.range (j.val + 1)).filter fun i => i ≠ 0 ∧
            ∃ m, G i = some m ∧ (m.1 = b.1 ∨ m.1 = -b.1) := by
        refine Finset.filter_congr fun i _ => and_congr_right fun hi => ?_
        constructor
        · intro H
          cases hfi : F i with
          | none => rw [hfi] at H; simp at H
          | some a1 =>
            obtain ⟨b1, hb⟩ := hFG i a1 hfi
            rw [hfi] at H
            exact ⟨b1, hb, (hsame i j.val a1 b1 a b hi hj0 hfi hb hF hG).2 (of_decide_eq_true H)⟩
        · rintro ⟨b1, hgi, H⟩
          obtain ⟨a1, ha⟩ := hGF i b1 hgi
          rw [ha]
          exact decide_eq_true ((hsame i j.val a1 b1 a b hi hj0 ha hgi hF hG).1 H)
      have hjc : j.val ∈ (Finset.range (j.val + 1)).filter fun i => i ≠ 0 ∧
          (F i).elim false (fun m => decide (m.step.1 = a.step.1)) = true := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_self _, hj0, by simp [hF]⟩
      simp only [← hcand]
      rw [dite_eq_left_of_eq_true (eq_true ⟨_, hjc⟩)]
      set i0 := ((Finset.range (j.val + 1)).filter fun i => i ≠ 0 ∧
        (F i).elim false (fun m => decide (m.step.1 = a.step.1)) = true).min' ⟨_, hjc⟩ with hi0
      have hi0m := Finset.min'_mem _ ⟨_, hjc⟩
      rw [← hi0, Finset.mem_filter] at hi0m
      obtain ⟨-, hi00, hi0a⟩ := hi0m
      obtain ⟨a0, hF0⟩ : ∃ a0, F i0 = some a0 := by
        cases hf : F i0 with
        | none => rw [hf] at hi0a; simp at hi0a
        | some a0 => exact ⟨a0, rfl⟩
      obtain ⟨b0, hG0⟩ := hFG i0 a0 hF0
      have haxis : a0.1.1 = a.1.1 := by
        rw [hF0] at hi0a
        exact of_decide_eq_true hi0a
      have hused : (((Finset.range i0).filter fun i => i ≠ 0).biUnion fun i =>
            (F i).elim ∅ (fun m => {m.step.1})).card
          = ((Finset.range i0).filter fun i => i ≠ 0 ∧ (G i).isSome = true ∧
              ∀ i' < i, i' ≠ 0 → ∀ m m', G i' = some m → G i = some m' →
                ¬ (m.1 = m'.1 ∨ m.1 = -m'.1)).card := by
        set S := (Finset.range i0).filter fun i => i ≠ 0 ∧ (F i).isSome = true with hS
        set f : ℕ → Fin (2 ^ (h + 1)) := fun i => (F i).elim 0 (fun m => m.step.1) with hf
        have h1 : (((Finset.range i0).filter fun i => i ≠ 0).biUnion fun i =>
            (F i).elim ∅ (fun m => {m.step.1})) = S.image f := by
          ext q
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, hS]
          constructor
          · rintro ⟨i, ⟨hi, hi'⟩, hq⟩
            cases hfi : F i with
            | none => rw [hfi] at hq; simp at hq
            | some a1 =>
              rw [hfi, Option.elim_some, Finset.mem_singleton] at hq
              exact ⟨i, ⟨hi, hi', by rw [hfi]; rfl⟩, by simp [hf, hfi, hq]⟩
          · rintro ⟨i, ⟨hi, hi', hs⟩, rfl⟩
            obtain ⟨a1, hfi⟩ := Option.isSome_iff_exists.1 hs
            exact ⟨i, ⟨hi, hi'⟩, by simp [hf, hfi]⟩
        have h2 : ((Finset.range i0).filter fun i => i ≠ 0 ∧ (G i).isSome = true ∧
              ∀ i' < i, i' ≠ 0 → ∀ m m', G i' = some m → G i = some m' →
                ¬ (m.1 = m'.1 ∨ m.1 = -m'.1))
            = S.filter fun i => ∀ i' ∈ S, i' < i → f i' ≠ f i := by
          rw [hS, Finset.filter_filter]
          refine Finset.filter_congr fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hs : (G i).isSome = true ↔ (F i).isSome = true := by
            rw [Option.isSome_iff_ne_none, Option.isSome_iff_ne_none, ne_eq, ne_eq, R.none]
          rw [hs, and_assoc]
          refine and_congr_right fun hi' => and_congr_right fun hsi => ?_
          obtain ⟨a1, hfi⟩ := Option.isSome_iff_exists.1 hsi
          obtain ⟨b1, hgi⟩ := hFG i a1 hfi
          constructor
          · intro H i' hi'S hlt Heq
            rw [Finset.mem_filter] at hi'S
            obtain ⟨-, hi'0, hs'⟩ := hi'S
            obtain ⟨a2, hf2⟩ := Option.isSome_iff_exists.1 hs'
            obtain ⟨b2, hg2⟩ := hFG i' a2 hf2
            refine H i' hlt hi'0 b2 b1 hg2 hgi
              ((hsame i' i a2 b2 a1 b1 hi'0 hi' hf2 hg2 hfi hgi).2 ?_)
            simpa [hf, hf2, hfi, Node.step] using Heq
          · intro H i' hlt hi'0 m m' hm hm' Hs
            obtain ⟨a2, hf2⟩ := hGF i' m hm
            have hb : b1 = m' := Option.some.inj (hgi.symm.trans hm')
            subst hb
            have hax := (hsame i' i a2 m a1 b1 hi'0 hi' hf2 hm hfi hgi).1 Hs
            refine H i' ?_ hlt ?_
            · rw [Finset.mem_filter, Finset.mem_range]
              exact ⟨lt_trans hlt hi, hi'0, by rw [hf2]; rfl⟩
            · simpa [hf, hf2, hfi, Node.step] using hax
        rw [h1, h2, card_first]
      have hsign : decide ((F i0).elim true (fun m => m.step.2) = a.step.2)
          = decide ((G i0).elim b.1 (fun m => m.1) = b.1) := by
        refine decide_eq_decide.2 ?_
        rw [hF0, hG0]
        simp only [Option.elim_some, Node.step]
        obtain ⟨x0, y0⟩ := R.step i0 a0 b0 hi00 hF0 hG0
        rw [y0, hb1]
        unfold dirOf
        rw [haxis]
        constructor
        · intro H; rw [H]
        · intro H
          have := congrArg Prod.snd (nbr_zero_injective H)
          simp only at this
          revert this
          cases (δ a.1.1.val).2 <;> cases a0.1.2 <;> cases a.1.2 <;> simp
      rw [hused, hsign, R.rest _ a b hF hG]

/-! ### The initial law -/

/-- The forest of the root with the four bits `c`. -/
def froot (seed : Bool) (c : Bool × Bool × Bool × Bool) : Forest h := fun k =>
  if k = 0 then some (rootNode seed c.1 c.2.1 c.2.2.1 c.2.2.2) else none

lemma rel_root (seed : Bool) (e : Fin d × Bool) (c : Bool × Bool × Bool × Bool)
    (δ : ℕ → Fin d × Bool) :
    Rel (froot (h := h) seed c) (rroot seed (emb (e, c))) 1 0 δ where
  axes := by simp [axesBefore]
  le := Nat.zero_le _
  inj i j hi := absurd hi (Nat.not_lt_zero i)
  none j := by
    unfold froot rroot
    split_ifs <;> simp
  rest j a b ha hb := by
    unfold froot at ha
    unfold rroot at hb
    split_ifs at ha hb
    rw [← Option.some.inj ha, ← Option.some.inj hb]
    rfl
  step j a b hj ha := by
    unfold froot at ha
    rw [ite_eq_right hj] at ha
    exact absurd ha (by simp)
  tail j hj := by
    unfold froot
    rw [ite_eq_right (by omega)]

/-! ## Names that other files use -/

lemma alive_zero (seed : Bool) (H : ℕ∞) (ω : Marks d) : (data seed H ω 0).1 = true :=
  Index.alive_zero seed H ω

lemma gen_parent {k : ℕ} (hk : k ≠ 0) : gen (parent k) + 1 = gen k :=
  (Index.gen_parent_add_one hk).symm

lemma parent_iterate_gen (g k : ℕ) (hg : gen k = g) : parent^[g] k = 0 :=
  hg ▸ Index.iterate_parent_gen k

end Init

open Init

theorem InitLawStmt_holds : InitLawStmt := by
  intro lam hlam h hh d hhd r hr p hp seed t
  classical
  have h2 : 2 ≤ 2 ^ h := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have hsplit : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have hd : 0 < d := by omega
  have hs0 : 0 ≤ sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam ≤ 1 := by
    unfold sOf
    rw [div_le_one (by linarith)]; linarith
  set n := 2 ^ h - 1 with hn
  have hn0 : 0 < n := by omega
  set ks := List.range' 1 (2 ^ h - 2) with hks
  have hksn : ∀ k ∈ ks, k < n := by
    intro k hk
    rw [hks, List.mem_range'_1] at hk
    omega
  have h0ks : (0 : ℕ) ∉ ks := by
    rw [hks, List.mem_range'_1]; omega
  set φ : RForest d → ℝ := fun G => if rcanon h G = t.1 then 1 else 0 with hφ
  set Ψ : (Fin n → RDraw d) → Prop := fun x =>
    rcanon h (rrun (ext x) ks (rroot seed (x ⟨0, hn0⟩))) = t.1 with hΨ
  have hset : {ω : Marks d | vstate seed h ω 0 = some t} = {ω | Ψ fun k => draw ω k.val} := by
    ext ω
    have : rrun (draw ω) ks (rroot seed (draw ω 0))
        = rrun (ext fun k : Fin n => draw ω k.val) ks (rroot seed (draw ω 0)) := by
      refine rrun_congr _ _ _ (fun k hk => ?_) _
      simp [ext, hksn k hk]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, vstate_iff hh, ← hks, this]
  rw [hset, prob_event hd lam r p hs0 hs1 hr hp n Ψ]
  have h1 : (fun y : Fin n → ADraw d => if Ψ (fun k => emb (y k)) then (1 : ℝ) else 0)
      = fun y => φ (rrun (ext fun k => emb (y k)) ks (rroot seed (emb (y ⟨0, hn0⟩)))) := by
    funext y
    simp only [hΨ, hφ]
  rw [h1, Ex_peel hd (sOf lam) r p (⟨0, hn0⟩ : Fin n)
    (fun v y => φ (rrun (ext fun k => emb (y k)) ks (rroot seed (emb v))))
    (fun v y u => by rw [rrun_ext_update _ _ _ _ h0ks])]
  set X : Bool × Bool × Bool × Bool → ℝ := fun c =>
    ev (explore lam (fun F => if canon F id = t.1 then 1 else 0) ks (froot (h := h) seed c))
      r p (tauOf d) with hX
  have hcore : ∀ v : ADraw d, rexp (sOf lam) r p φ ks (rroot seed (emb v)) = X v.2 := by
    rintro ⟨e, c⟩
    refine rexp_eq_explore hd hhd lam r p _ φ (fun F G k l δ R => ?_) _ 1 one_ne_zero
      (by omega) _ _ 0 (fun _ => (⟨0, hd⟩, true)) (rel_root seed e c _) (by omega)
    simp only [hφ, canon_eq R]
    split_ifs <;> simp [ev]
  have h3 : ∑ v : ADraw d, wt (sOf lam) r p v *
        Ex (sOf lam) r p (fun y : Fin n → ADraw d =>
          φ (rrun (ext fun k => emb (y k)) ks (rroot seed (emb v))))
      = ∑ v : ADraw d, wt (sOf lam) r p v * X v.2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Ex_rrun hd _ _ _ φ ks (by rw [hks]; exact List.nodup_range') hksn, hcore]
  rw [h3, sum_wt_mul, Finset.sum_comm]
  have h4 : ∑ c, ∑ _e : Fin d × Bool, (2 * (d : ℝ))⁻¹ * (Wb (sOf lam) r p c * X c)
      = ∑ c, Wb (sOf lam) r p c * X c := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_mul, sum_dirs hd, one_mul]
  rw [h4]
  unfold initAt stateInit
  rw [ev_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ev_mul, ev_mul, ev_mul, ev_mul, ev_bits]
  rfl

end ArwHighDim.Seeded
