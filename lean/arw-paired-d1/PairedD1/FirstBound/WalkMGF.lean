/-
Activated random walk in dimension one: the exits of the ordinary walks under the tree law are
independent, and a walk from the site `i` leaves to the left with probability `1 - i / (n + 1)`.

The walks are run one step at a time. The product of the harmonic weights of the walkers keeps its
mean, since the arrow read at each step has not been read before.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.FirstBound.TreeLaw

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- Walkers at each site, departures of each site, exits to the left and to the right. -/
private abbrev P1_WalkMGF_St (n : ℕ) : Type := (Fin n → ℕ) × (Fin n → ℕ) × ℕ × ℕ

/-- One walker leaves `x`, to the right if `a` and to the left if not. -/
private def P1_WalkMGF_move {n : ℕ} (s : P1_WalkMGF_St n) (x : Fin n) (a : Bool) :
    P1_WalkMGF_St n :=
  let m : Fin n → ℕ := s.1 - Pi.single x 1
  let d : Fin n → ℕ := s.2.1 + Pi.single x 1
  if a then
    if h : x.1 + 1 < n then (m + Pi.single ⟨x.1 + 1, h⟩ 1, d, s.2.2.1, s.2.2.2)
    else (m, d, s.2.2.1, s.2.2.2 + 1)
  else
    if x.1 = 0 then (m, d, s.2.2.1 + 1, s.2.2.2)
    else (m + Pi.single ⟨x.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.2⟩ 1, d, s.2.2.1, s.2.2.2)

open Classical in
/-- A site with a walker, if there is one. -/
private noncomputable def P1_WalkMGF_pick {n : ℕ} (s : P1_WalkMGF_St n) : Option (Fin n) :=
  if h : ∃ x, 0 < s.1 x then some h.choose else none

private noncomputable def P1_WalkMGF_step {n : ℕ} (A : Fin n → ℤ → Bool) (s : P1_WalkMGF_St n) :
    P1_WalkMGF_St n :=
  match P1_WalkMGF_pick s with
  | none => s
  | some x => P1_WalkMGF_move s x (A x (s.2.1 x + 1))

private noncomputable def P1_WalkMGF_run {n : ℕ} (A : Fin n → ℤ → Bool) (v : Fin n → ℕ) :
    ℕ → P1_WalkMGF_St n
  | 0 => (v, 0, 0, 0)
  | k + 1 => P1_WalkMGF_step A (P1_WalkMGF_run A v k)

private lemma P1_WalkMGF_pick_some {n : ℕ} {s : P1_WalkMGF_St n} {x : Fin n}
    (h : P1_WalkMGF_pick s = some x) : 0 < s.1 x := by
  unfold P1_WalkMGF_pick at h
  split at h
  · next hx =>
    cases h
    exact hx.choose_spec
  · cases h

private lemma P1_WalkMGF_pick_none {n : ℕ} {s : P1_WalkMGF_St n}
    (h : P1_WalkMGF_pick s = none) (x : Fin n) : s.1 x = 0 := by
  unfold P1_WalkMGF_pick at h
  split at h
  · cases h
  · next hx =>
    exact Nat.eq_zero_of_not_pos fun hp => hx ⟨x, hp⟩

private lemma P1_WalkMGF_step_none {n : ℕ} {A : Fin n → ℤ → Bool} {s : P1_WalkMGF_St n}
    (h : P1_WalkMGF_pick s = none) : P1_WalkMGF_step A s = s := by
  unfold P1_WalkMGF_step
  rw [h]

private lemma P1_WalkMGF_step_some {n : ℕ} {A : Fin n → ℤ → Bool} {s : P1_WalkMGF_St n}
    {x : Fin n} (h : P1_WalkMGF_pick s = some x) :
    P1_WalkMGF_step A s = P1_WalkMGF_move s x (A x (s.2.1 x + 1)) := by
  unfold P1_WalkMGF_step
  rw [h]

private lemma P1_WalkMGF_move_dep {n : ℕ} (s : P1_WalkMGF_St n) (x : Fin n) (a : Bool) :
    (P1_WalkMGF_move s x a).2.1 = s.2.1 + Pi.single x 1 := by
  unfold P1_WalkMGF_move
  split_ifs <;> rfl

private lemma P1_WalkMGF_step_le {n : ℕ} (A : Fin n → ℤ → Bool) (s : P1_WalkMGF_St n) :
    s.2.1 ≤ (P1_WalkMGF_step A s).2.1 := by
  cases h : P1_WalkMGF_pick s with
  | none => rw [P1_WalkMGF_step_none h]
  | some x =>
    rw [P1_WalkMGF_step_some h, P1_WalkMGF_move_dep]
    exact fun y => Nat.le_add_right _ _

/-- The state after `k` steps depends only on the arrows that have been read. -/
private lemma P1_WalkMGF_run_congr {n : ℕ} (A B : Fin n → ℤ → Bool) (v : Fin n → ℕ) (k : ℕ)
    (h : ∀ y (j : ℤ), 1 ≤ j → j ≤ (P1_WalkMGF_run A v k).2.1 y → B y j = A y j) :
    P1_WalkMGF_run B v k = P1_WalkMGF_run A v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hle := P1_WalkMGF_step_le A (P1_WalkMGF_run A v k)
    have h' : P1_WalkMGF_run B v k = P1_WalkMGF_run A v k := by
      refine ih fun y j h1 h2 => h y j h1 (h2.trans ?_)
      exact_mod_cast hle y
    change P1_WalkMGF_step B (P1_WalkMGF_run B v k) = P1_WalkMGF_step A (P1_WalkMGF_run A v k)
    rw [h']
    cases hp : P1_WalkMGF_pick (P1_WalkMGF_run A v k) with
    | none => rw [P1_WalkMGF_step_none hp, P1_WalkMGF_step_none hp]
    | some x =>
      rw [P1_WalkMGF_step_some hp, P1_WalkMGF_step_some hp, h x _ (by omega) ?_]
      change _ ≤ (((P1_WalkMGF_step A (P1_WalkMGF_run A v k)).2.1 x : ℕ) : ℤ)
      rw [P1_WalkMGF_step_some hp, P1_WalkMGF_move_dep]
      simp

/-! #### Counts -/

private lemma P1_WalkMGF_count_succ (s : ℤ → Bool) (S : Set Bool) [DecidablePred (· ∈ S)] (l : ℤ) :
    count s S (l + 1) = count s S l + if s (l + 1) ∈ S then 1 else 0 := by
  classical
  unfold count
  rcases le_or_gt 0 l with h | h
  · have e : Finset.Ioc (0 : ℤ) (l + 1) = insert (l + 1) (Finset.Ioc 0 l) := by
      ext
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [e, Finset.sum_insert (by simp), Finset.Ioc_eq_empty (by omega : ¬l + 1 < 0),
      Finset.Ioc_eq_empty (by omega : ¬l < 0)]
    simp only [Finset.sum_empty, sub_zero]
    rw [add_comm]
    congr
  · have e : Finset.Ioc l (0 : ℤ) = insert (l + 1) (Finset.Ioc (l + 1) 0) := by
      ext
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [e, Finset.sum_insert (by simp), Finset.Ioc_eq_empty (by omega : ¬(0 : ℤ) < l + 1),
      Finset.Ioc_eq_empty (by omega : ¬(0 : ℤ) < l)]
    simp only [Finset.sum_empty, zero_sub]
    have : ∀ a b : ℤ, -a = -(b + a) + b := fun a b => by omega
    convert this _ _ using 4

private lemma P1_WalkMGF_count_mono (s : ℤ → Bool) (S : Set Bool) : Monotone (count s S) := by
  classical
  refine monotone_int_of_le_succ fun l => ?_
  rw [P1_WalkMGF_count_succ]
  split_ifs <;> omega

private lemma P1_WalkMGF_count_zero (s : ℤ → Bool) (S : Set Bool) : count s S 0 = 0 := by
  simp [count]

/-! #### The arrivals on the line -/

private lemma P1_WalkMGF_arr_mono (n : ℕ) (e : Fin n → ℤ → Bool) {y z : Fin n → ℤ} (h : y ≤ z)
    (j : Fin n) : (lineZ n).arr e y j ≤ (lineZ n).arr e z j :=
  Finset.sum_le_sum fun i _ => P1_WalkMGF_count_mono _ _ (h i)

/-- If the arrows at index zero have no directed cycle, a supersolution of a nonnegative source is
nonnegative. -/
private lemma P1_WalkMGF_nonneg (n : ℕ) (e : Fin n → ℤ → Bool)
    (hac : (lineZ n).Acyclic fun i => e i 0) (s q : Fin n → ℤ) (hs : ∀ i, 0 ≤ s i)
    (hq : (lineZ n).Super0 e s q) : 0 ≤ q := by
  classical
  set m : Fin n → ℤ := fun i => min (q i) 0 with hm
  have hmq : m ≤ q := fun i => min_le_left _ _
  have hm0 : m ≤ 0 := fun i => min_le_right _ _
  have h0 : ∀ j, (lineZ n).arr e 0 j = 0 := fun j => by
    simp [Net.arr, P1_WalkMGF_count_zero]
  have hsup : ∀ j, (lineZ n).arr e m j ≤ m j := by
    intro j
    rcases le_total (q j) 0 with h | h
    · have h1 := P1_WalkMGF_arr_mono n e hmq j
      have h2 := hq j
      have h3 := hs j
      have : m j = q j := min_eq_left h
      omega
    · have h1 := P1_WalkMGF_arr_mono n e hm0 j
      rw [h0] at h1
      have : m j = 0 := min_eq_right h
      omega
  set w : Fin n → ℕ := fun i => (-m i).toNat with hw
  have hmw : ∀ i, m i = -(w i : ℤ) := fun i => by
    have : m i ≤ 0 := hm0 i
    simp only [hw]
    omega
  set C : Finset (Fin n) := Finset.univ.filter fun i => 0 < w i with hC
  by_cases hne : C.Nonempty
  swap
  · intro i
    have : ¬0 < w i := fun h => hne ⟨i, by simp [hC, h]⟩
    have hw0 : w i = 0 := Nat.eq_zero_of_not_pos this
    have h1 : m i = 0 := by simpa [hw0] using hmw i
    exact le_of_eq_of_le h1.symm (hmq i)
  exfalso
  obtain ⟨i0, hi0, hout⟩ := hac C hne
  set T : Fin n → Finset ℤ := fun i => Finset.Ioc (-(w i : ℤ)) 0 with hT
  have harr : ∀ j, -(lineZ n).arr e m j
      = ∑ i, ∑ k ∈ T i, if (lineZ n).head i (e i k) = some j then (1 : ℤ) else 0 := by
    intro j
    unfold Net.arr
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold count
    rw [hmw i, Finset.Ioc_eq_empty (by omega : ¬(0 : ℤ) < -(w i : ℤ))]
    simp only [Finset.sum_empty, zero_sub, neg_neg, hT]
    exact Finset.sum_congr rfl fun k _ => by congr
  set g : Fin n → ℤ → ℤ := fun i k => ∑ j ∈ C, if (lineZ n).head i (e i k) = some j then 1 else 0
    with hg
  have hg1 : ∀ i k, g i k ≤ 1 := by
    intro i k
    simp only [hg]
    cases h : (lineZ n).head i (e i k) with
    | none => simp
    | some t =>
      simp only [Option.some.injEq, Finset.sum_ite_eq]
      split_ifs <;> omega
  have hle : ∑ j ∈ C, (w j : ℤ) ≤ ∑ i, ∑ k ∈ T i, g i k := by
    have h1 : ∀ j ∈ C, (w j : ℤ)
        ≤ ∑ i, ∑ k ∈ T i, if (lineZ n).head i (e i k) = some j then (1 : ℤ) else 0 := by
      intro j _
      rw [← harr]
      have := hsup j
      have := hmw j
      omega
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hcard : ∀ i, ∑ _k ∈ T i, (1 : ℤ) = w i := fun i => by
    simp [hT]
  have hsum : ∑ i, (w i : ℤ) = ∑ j ∈ C, (w j : ℤ) := by
    refine (Finset.sum_subset (Finset.subset_univ C) fun i _ hi => ?_).symm
    have : ¬0 < w i := fun h => hi (by simp [hC, h])
    omega
  have hlt : ∑ i, ∑ k ∈ T i, g i k < ∑ i, (w i : ℤ) := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, Finset.mem_univ _, ?_⟩
    · rw [← hcard i]
      exact Finset.sum_le_sum fun k _ => hg1 i k
    · rw [← hcard i0]
      have hw0 : 0 < w i0 := (Finset.mem_filter.1 hi0).2
      refine Finset.sum_lt_sum (fun k _ => hg1 i0 k) ⟨0, ?_, ?_⟩
      · simp only [hT, Finset.mem_Ioc]
        omega
      · have : g i0 0 = 0 := Finset.sum_eq_zero fun j hj => ite_eq_right (hout j hj)
        omega
  omega

/-! #### What is conserved -/

private structure P1_WalkMGF_Inv {n : ℕ} (A : Fin n → ℤ → Bool) (v : Fin n → ℕ)
    (s : P1_WalkMGF_St n) : Prop where
  total : ∑ x, s.1 x + s.2.2.1 + s.2.2.2 = ∑ x, v x
  bal : ∀ y, (s.1 y : ℤ) + s.2.1 y = v y + (lineZ n).arr A (fun i => (s.2.1 i : ℤ)) y
  left : ∀ h : 0 < n, (s.2.2.1 : ℤ) = count (A ⟨0, h⟩) {false} (s.2.1 ⟨0, h⟩)
  right : ∀ h : 0 < n,
    (s.2.2.2 : ℤ) = count (A ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩) {true}
      (s.2.1 ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩)

private lemma P1_WalkMGF_sum_single {n : ℕ} (x : Fin n) :
    ∑ y, (Pi.single x 1 : Fin n → ℕ) y = 1 := by
  simp [Finset.sum_pi_single']

private lemma P1_WalkMGF_split {n : ℕ} {s : P1_WalkMGF_St n} {x : Fin n} (h : 0 < s.1 x) :
    s.1 = (s.1 - Pi.single x 1) + Pi.single x 1 := by
  funext y
  rcases eq_or_ne y x with rfl | hy
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [hy]

private lemma P1_WalkMGF_arr_succ {n : ℕ} (A : Fin n → ℤ → Bool) (d : Fin n → ℕ) (x y : Fin n) :
    (lineZ n).arr A (fun i => ((d + Pi.single x 1 : Fin n → ℕ) i : ℤ)) y
      = (lineZ n).arr A (fun i => (d i : ℤ)) y
        + if (lineZ n).head x (A x (d x + 1)) = some y then 1 else 0 := by
  classical
  unfold Net.arr
  have h : ∀ i, count (A i) {a | (lineZ n).head i a = some y} ((d + Pi.single x 1 : Fin n → ℕ) i : ℤ)
      = count (A i) {a | (lineZ n).head i a = some y} (d i : ℤ)
        + if i = x then (if (lineZ n).head x (A x (d x + 1)) = some y then 1 else 0) else 0 := by
    intro i
    rcases eq_or_ne i x with rfl | hi
    · simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one, ite_true]
      rw [P1_WalkMGF_count_succ]
      congr
    · simp [hi]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma P1_WalkMGF_inv_move {n : ℕ} {A : Fin n → ℤ → Bool} {v : Fin n → ℕ}
    {s : P1_WalkMGF_St n} (hs : P1_WalkMGF_Inv A v s) {x : Fin n} (hx : 0 < s.1 x) :
    P1_WalkMGF_Inv A v (P1_WalkMGF_move s x (A x (s.2.1 x + 1))) := by
  have hsplit := P1_WalkMGF_split hx
  set m : Fin n → ℕ := s.1 - Pi.single x 1 with hm
  have htot : ∑ y, m y + 1 + s.2.2.1 + s.2.2.2 = ∑ y, v y := by
    have := hs.total
    rw [hsplit] at this
    simpa only [Pi.add_apply, Finset.sum_add_distrib, P1_WalkMGF_sum_single] using this
  -- what the move adds at each site
  have hbal : ∀ (m' : Fin n → ℕ), (∀ y, (m' y : ℤ) = m y
        + if (lineZ n).head x (A x (s.2.1 x + 1)) = some y then 1 else 0) →
      ∀ y, (m' y : ℤ) + (s.2.1 + Pi.single x 1 : Fin n → ℕ) y
        = v y + (lineZ n).arr A (fun i => ((s.2.1 + Pi.single x 1 : Fin n → ℕ) i : ℤ)) y := by
    intro m' hm' y
    have h1 := hs.bal y
    have h2 : (s.1 y : ℤ) = m y + (Pi.single x 1 : Fin n → ℕ) y := by
      conv_lhs => rw [hsplit]
      simp only [Pi.add_apply, Nat.cast_add]
    rw [P1_WalkMGF_arr_succ, hm' y, Pi.add_apply, Nat.cast_add]
    omega
  have hL : ∀ h : 0 < n, count (A ⟨0, h⟩) {false}
        ((s.2.1 + Pi.single x 1 : Fin n → ℕ) ⟨0, h⟩ : ℤ)
      = s.2.2.1 + if x.1 = 0 ∧ A x (s.2.1 x + 1) = false then 1 else 0 := by
    intro h
    rcases eq_or_ne x ⟨0, h⟩ with hx0 | hx0
    · have h1 := hs.left h
      subst hx0
      simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
      rw [P1_WalkMGF_count_succ, ← h1]
      simp only [Set.mem_singleton_iff, true_and]
    · have h1 : x.1 ≠ 0 := fun e => hx0 (Fin.ext e)
      rw [Pi.add_apply, Pi.single_eq_of_ne hx0.symm, add_zero, ← hs.left h]
      simp [h1]
  have hR : ∀ h : 0 < n, count (A ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩) {true}
        ((s.2.1 + Pi.single x 1 : Fin n → ℕ) ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ : ℤ)
      = s.2.2.2 + if ¬x.1 + 1 < n ∧ A x (s.2.1 x + 1) = true then 1 else 0 := by
    intro h
    rcases eq_or_ne x ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ with hx0 | hx0
    · have h1 := hs.right h
      have h2 : ¬x.1 + 1 < n := by
        rw [hx0]
        change ¬n - 1 + 1 < n
        omega
      subst hx0
      simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
      rw [P1_WalkMGF_count_succ, ← h1]
      simp only [Set.mem_singleton_iff, h2, not_false_eq_true, true_and]
    · have h1 : x.1 + 1 < n := by
        have h2 : x.1 ≠ n - 1 := fun e => hx0 (Fin.ext e)
        have := x.2
        omega
      rw [Pi.add_apply, Pi.single_eq_of_ne hx0.symm, add_zero, ← hs.right h]
      simp [h1]
  have hhead : (lineZ n).head x (A x (s.2.1 x + 1))
      = cond (A x (s.2.1 x + 1)) (if h : x.1 + 1 < n then some ⟨x.1 + 1, h⟩ else none)
        (if x.1 = 0 then none
          else some ⟨x.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.2⟩) := rfl
  unfold P1_WalkMGF_move
  cases ha : A x (s.2.1 x + 1)
  · simp only [Bool.false_eq_true, ite_false]
    rw [ha, Bool.cond_false] at hhead
    split_ifs with h0
    · refine ⟨?_, hbal m fun y => ?_, fun h => ?_, fun h => ?_⟩
      · change ∑ y, m y + (s.2.2.1 + 1) + s.2.2.2 = ∑ y, v y
        omega
      · rw [ha, hhead, ite_eq_left h0]
        simp
      · rw [hL h, ite_eq_left ⟨h0, ha⟩, Nat.cast_add, Nat.cast_one]
      · rw [hR h, ite_eq_right (by simp [ha]), add_zero]
    · refine ⟨?_, hbal _ fun y => ?_, fun h => ?_, fun h => ?_⟩
      · change ∑ y, (m + Pi.single _ 1 : Fin n → ℕ) y + s.2.2.1 + s.2.2.2 = ∑ y, v y
        simp only [Pi.add_apply, Finset.sum_add_distrib, P1_WalkMGF_sum_single]
        omega
      · dsimp only
        rw [ha, hhead, ite_eq_right h0, Pi.add_apply, Pi.single_apply, Nat.cast_add]
        simp only [Option.some.injEq, eq_comm (a := y), Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rfl
      · rw [hL h, ite_eq_right (fun c => h0 c.1), add_zero]
      · rw [hR h, ite_eq_right (by simp [ha]), add_zero]
  · simp only [ite_true]
    rw [ha, Bool.cond_true] at hhead
    split_ifs with h0
    · refine ⟨?_, hbal _ fun y => ?_, fun h => ?_, fun h => ?_⟩
      · change ∑ y, (m + Pi.single _ 1 : Fin n → ℕ) y + s.2.2.1 + s.2.2.2 = ∑ y, v y
        simp only [Pi.add_apply, Finset.sum_add_distrib, P1_WalkMGF_sum_single]
        omega
      · dsimp only
        rw [ha, hhead, dite_eq_left h0, Pi.add_apply, Pi.single_apply, Nat.cast_add]
        simp only [Option.some.injEq, eq_comm (a := y), Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rfl
      · rw [hL h, ite_eq_right (by simp [ha]), add_zero]
      · rw [hR h, ite_eq_right (fun c => c.1 h0), add_zero]
    · refine ⟨?_, hbal m fun y => ?_, fun h => ?_, fun h => ?_⟩
      · change ∑ y, m y + s.2.2.1 + (s.2.2.2 + 1) = ∑ y, v y
        omega
      · rw [ha, hhead, dite_eq_right h0]
        simp
      · rw [hL h, ite_eq_right (by simp [ha]), add_zero]
      · rw [hR h, ite_eq_left ⟨h0, ha⟩, Nat.cast_add, Nat.cast_one]

private lemma P1_WalkMGF_inv {n : ℕ} (A : Fin n → ℤ → Bool) (v : Fin n → ℕ) (k : ℕ) :
    P1_WalkMGF_Inv A v (P1_WalkMGF_run A v k) := by
  induction k with
  | zero =>
    refine ⟨by simp [P1_WalkMGF_run], fun y => ?_, fun h => ?_, fun h => ?_⟩
    · simp [P1_WalkMGF_run, Net.arr, P1_WalkMGF_count_zero]
    · simp [P1_WalkMGF_run, P1_WalkMGF_count_zero]
    · simp [P1_WalkMGF_run, P1_WalkMGF_count_zero]
  | succ k ih =>
    change P1_WalkMGF_Inv A v (P1_WalkMGF_step A (P1_WalkMGF_run A v k))
    cases hp : P1_WalkMGF_pick (P1_WalkMGF_run A v k) with
    | none => rwa [P1_WalkMGF_step_none hp]
    | some x =>
      rw [P1_WalkMGF_step_some hp]
      exact P1_WalkMGF_inv_move ih (P1_WalkMGF_pick_some hp)

/-! #### The walks end at the least solution -/

private lemma P1_WalkMGF_action {n : ℕ} (A : Fin n → ℤ → Bool) (v : Fin n → ℕ) (q : Fin n → ℤ)
    (hq0 : 0 ≤ q) (hq : (lineZ n).Super0 A (fun i => (v i : ℤ)) q) (k : ℕ) :
    ∀ x, ((P1_WalkMGF_run A v k).2.1 x : ℤ) ≤ q x := by
  induction k with
  | zero =>
    intro x
    simpa [P1_WalkMGF_run] using hq0 x
  | succ k ih =>
    intro y
    change ((P1_WalkMGF_step A (P1_WalkMGF_run A v k)).2.1 y : ℤ) ≤ q y
    cases hp : P1_WalkMGF_pick (P1_WalkMGF_run A v k) with
    | none =>
      rw [P1_WalkMGF_step_none hp]
      exact ih y
    | some x =>
      rw [P1_WalkMGF_step_some hp, P1_WalkMGF_move_dep, Pi.add_apply]
      rcases eq_or_ne y x with rfl | hy
      · have h1 := (P1_WalkMGF_inv A v k).bal y
        have h2 := P1_WalkMGF_arr_mono n A (y := fun i => ((P1_WalkMGF_run A v k).2.1 i : ℤ))
          (z := q) ih y
        have h3 : (v y : ℤ) + (lineZ n).arr A q y ≤ q y := hq y
        have h4 := P1_WalkMGF_pick_some hp
        rw [Pi.single_eq_same]
        have := ih y
        omega
      · simpa [hy] using ih y

private lemma P1_WalkMGF_count_steps {n : ℕ} (A : Fin n → ℤ → Bool) (v : Fin n → ℕ) (k : ℕ) :
    P1_WalkMGF_pick (P1_WalkMGF_run A v k) = none ∨ ∑ x, (P1_WalkMGF_run A v k).2.1 x = k := by
  induction k with
  | zero =>
    right
    simp [P1_WalkMGF_run]
  | succ k ih =>
    change P1_WalkMGF_pick (P1_WalkMGF_step A (P1_WalkMGF_run A v k)) = none
      ∨ ∑ x, (P1_WalkMGF_step A (P1_WalkMGF_run A v k)).2.1 x = k + 1
    cases hp : P1_WalkMGF_pick (P1_WalkMGF_run A v k) with
    | none =>
      left
      rw [P1_WalkMGF_step_none hp, hp]
    | some x =>
      right
      rcases ih with h | h
      · rw [hp] at h
        cases h
      rw [P1_WalkMGF_step_some hp, P1_WalkMGF_move_dep]
      simp only [Pi.add_apply, Finset.sum_add_distrib, P1_WalkMGF_sum_single, h]

/-- With a nonnegative supersolution for every source and no cycle at index zero, after finitely
many steps the exit counts are those of the least solution. -/
private lemma P1_WalkMGF_end {n : ℕ} (hn : 0 < n) (A : Fin n → ℤ → Bool) (v : Fin n → ℕ)
    (hac : (lineZ n).Acyclic fun i => A i 0)
    (hex : ∃ q, (lineZ n).Super0 A (fun i => (v i : ℤ)) q) :
    ∀ᶠ k in atTop,
      (∀ x, (P1_WalkMGF_run A v k).1 x = 0) ∧
      ((P1_WalkMGF_run A v k).2.2.1 : ℤ)
          = count (A ⟨0, hn⟩) {false} ((lineZ n).qsol A (fun i => (v i : ℤ)) ⟨0, hn⟩) ∧
      ((P1_WalkMGF_run A v k).2.2.2 : ℤ)
          = count (A ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) {true}
            ((lineZ n).qsol A (fun i => (v i : ℤ)) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  obtain ⟨q, hq⟩ := hex
  have hnn : ∀ q', (lineZ n).Super0 A (fun i => (v i : ℤ)) q' → 0 ≤ q' := fun q' h =>
    P1_WalkMGF_nonneg n A hac _ q' (fun i => Int.natCast_nonneg _) h
  filter_upwards [eventually_gt_atTop (∑ x, (q x).toNat)] with k hk
  have hle := P1_WalkMGF_action A v q (hnn q hq) hq k
  have hstop : P1_WalkMGF_pick (P1_WalkMGF_run A v k) = none := by
    refine (P1_WalkMGF_count_steps A v k).resolve_right fun h => ?_
    have : ∑ x, (P1_WalkMGF_run A v k).2.1 x ≤ ∑ x, (q x).toNat :=
      Finset.sum_le_sum fun x _ => by
        have := hle x
        omega
    omega
  have hinv := P1_WalkMGF_inv A v k
  have hleast : IsLeast {q | (lineZ n).Super0 A (fun i => (v i : ℤ)) q}
      (fun i => ((P1_WalkMGF_run A v k).2.1 i : ℤ)) := by
    refine ⟨fun j => ?_, fun q' h x => P1_WalkMGF_action A v q' (hnn q' h) h k x⟩
    have h1 := hinv.bal j
    rw [P1_WalkMGF_pick_none hstop j] at h1
    change (v j : ℤ) + _ ≤ ((P1_WalkMGF_run A v k).2.1 j : ℤ)
    omega
  have hsol : (lineZ n).qsol A (fun i => (v i : ℤ))
      = fun i => ((P1_WalkMGF_run A v k).2.1 i : ℤ) := by
    have h : ∃ z, IsLeast {q | (lineZ n).Super0 A (fun i => (v i : ℤ)) q} z := ⟨_, hleast⟩
    unfold Net.qsol least
    rw [dite_eq_left h]
    exact h.choose_spec.unique hleast
  rw [hsol]
  exact ⟨P1_WalkMGF_pick_none hstop, hinv.left hn, hinv.right hn⟩

/-! #### The weight of a state -/

private noncomputable def P1_WalkMGF_wt {n : ℕ} (e1 e2 t : ℝ) : ℝ := e1 + t / (n + 1) * (e2 - e1)

private noncomputable def P1_WalkMGF_Phi {n : ℕ} (e1 e2 : ℝ) (s : P1_WalkMGF_St n) : ℝ :=
  (∏ x : Fin n, P1_WalkMGF_wt (n := n) e1 e2 ((x.1 : ℝ) + 1) ^ s.1 x) * e1 ^ s.2.2.1
    * e2 ^ s.2.2.2

private lemma P1_WalkMGF_prod_single {n : ℕ} (f : Fin n → ℝ) (m : Fin n → ℕ) (z : Fin n) :
    ∏ x, f x ^ (m + Pi.single z 1 : Fin n → ℕ) x = (∏ x, f x ^ m x) * f z := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single z (fun y _ hy => by simp [hy]) (by simp)]
  simp

private lemma P1_WalkMGF_harm {n : ℕ} (e1 e2 : ℝ) {s : P1_WalkMGF_St n} {x : Fin n}
    (hx : 0 < s.1 x) :
    P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_move s x false)
        + P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_move s x true)
      = 2 * P1_WalkMGF_Phi e1 e2 s := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  set f : Fin n → ℝ := fun y => P1_WalkMGF_wt (n := n) e1 e2 ((y.1 : ℝ) + 1) with hf
  set P : ℝ := (∏ y, f y ^ (s.1 - Pi.single x 1 : Fin n → ℕ) y) * e1 ^ s.2.2.1
    * e2 ^ s.2.2.2 with hP
  have hs : P1_WalkMGF_Phi e1 e2 s = P * f x := by
    unfold P1_WalkMGF_Phi
    conv_lhs => rw [P1_WalkMGF_split hx]
    rw [P1_WalkMGF_prod_single f, hP]
    ring
  have hl : P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_move s x false)
      = P * P1_WalkMGF_wt (n := n) e1 e2 (x.1 : ℝ) := by
    unfold P1_WalkMGF_move
    simp only [Bool.false_eq_true, ite_false]
    split_ifs with h0
    · have e : P1_WalkMGF_wt (n := n) e1 e2 (x.1 : ℝ) = e1 := by
        simp [P1_WalkMGF_wt, h0]
      rw [e, hP]
      unfold P1_WalkMGF_Phi
      simp only [pow_succ, hf]
      ring
    · unfold P1_WalkMGF_Phi
      dsimp only
      rw [P1_WalkMGF_prod_single f, hP]
      have e : (((x.1 - 1 : ℕ)) : ℝ) + 1 = (x.1 : ℝ) := by
        have : x.1 - 1 + 1 = x.1 := by omega
        exact_mod_cast this
      simp only [hf, e]
      ring
  have hr : P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_move s x true)
      = P * P1_WalkMGF_wt (n := n) e1 e2 ((x.1 : ℝ) + 2) := by
    unfold P1_WalkMGF_move
    simp only [ite_true]
    split_ifs with h0
    · unfold P1_WalkMGF_Phi
      dsimp only
      rw [P1_WalkMGF_prod_single f, hP]
      have e : ((x.1 + 1 : ℕ) : ℝ) + 1 = (x.1 : ℝ) + 2 := by
        push_cast
        ring
      simp only [hf, e]
      ring
    · have e : P1_WalkMGF_wt (n := n) e1 e2 ((x.1 : ℝ) + 2) = e2 := by
        have h1 : x.1 + 1 = n := by
          have := x.2
          omega
        have h2 : (x.1 : ℝ) + 2 = n + 1 := by
          have h3 : x.1 + 2 = n + 1 := by omega
          exact_mod_cast h3
        rw [P1_WalkMGF_wt, h2, div_self hn]
        ring
      rw [e, hP]
      unfold P1_WalkMGF_Phi
      simp only [pow_succ, hf]
      ring
  rw [hl, hr, hs]
  simp only [hf, P1_WalkMGF_wt]
  ring

/-! #### The mean of the weight -/

/-- Changes the direction of one arrow. -/
private def P1_WalkMGF_flip (X J : ℤ) (ω : LineEnv) : LineEnv :=
  (fun x k => if x = X ∧ k = J then !ω.1 x k else ω.1 x k, ω.2)

private lemma P1_WalkMGF_coin :
    (coin (1 / 2)).toMeasure.map (fun b => !b) = (coin (1 / 2)).toMeasure := by
  have h : ∀ b, coin (1 / 2) b = coin (1 / 2) (!b) := by
    have e : (1 : ℝ≥0∞) - min (ENNReal.ofReal (1 / 2)) 1 = min (ENNReal.ofReal (1 / 2)) 1 := by
      have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [h2, min_eq_left (ENNReal.inv_le_one.2 one_le_two), ENNReal.one_sub_inv_two]
    intro b
    cases b
    · exact e
    · exact e.symm
  refine Measure.ext_of_singleton fun b => ?_
  have hpre : (fun c : Bool => !c) ⁻¹' {b} = {!b} := by
    ext c
    cases b <;> cases c <;> simp
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _), hpre,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), h b]

private lemma P1_WalkMGF_flip_preserving (lam : Model) (X J : ℤ) (hJ : J ≠ 0) :
    MeasurePreserving (P1_WalkMGF_flip X J) (lawLeft lam) (lawLeft lam) := by
  set g : ℤ → ℤ → Bool → Bool := fun x k b => if x = X ∧ k = J then !b else b with hg
  have hgm : ∀ x k, Measurable (g x k) := fun x k => measurable_of_finite _
  have hrow : ∀ x, Measurable fun (row : ℤ → Bool) k => g x k (row k) := fun x =>
    Measurable.of_eval fun k => (hgm x k).comp (measurable_pi_apply k)
  have h : MeasurePreserving (fun (a : ℤ → ℤ → Bool) x k => g x k (a x k))
      (Measure.infinitePi fun _ : ℤ => Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure)
      (Measure.infinitePi fun _ : ℤ => Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure) := by
    refine ⟨Measurable.of_eval fun x => (hrow x).comp (measurable_pi_apply x), ?_⟩
    refine (Measure.infinitePi_map_pi (μ := fun _ : ℤ =>
      Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure)
      (f := fun x (row : ℤ → Bool) k => g x k (row k)) hrow).trans ?_
    congr 1
    funext x
    refine (Measure.infinitePi_map_pi (μ := fun k : ℤ => (arrowPMF k).toMeasure)
      (f := g x) (hgm x)).trans ?_
    congr 1
    funext k
    by_cases hk : x = X ∧ k = J
    · have e1 : g x k = fun b => !b := by
        funext b
        simp [hg, hk]
      have e2 : arrowPMF k = coin (1 / 2) := by
        rw [arrowPMF, ite_eq_right (hk.2 ▸ hJ)]
      rw [e1, e2, P1_WalkMGF_coin]
    · have e1 : g x k = id := by
        funext b
        simp [hg, hk]
      rw [e1, Measure.map_id]
  have e : P1_WalkMGF_flip X J = Prod.map (fun (a : ℤ → ℤ → Bool) x k => g x k (a x k)) id := rfl
  rw [e, lawLeft]
  exact h.prod (MeasurePreserving.id _)

private lemma P1_WalkMGF_measurable_step {n : ℕ} {f : LineEnv → P1_WalkMGF_St n}
    (hf : Measurable f) : Measurable fun ω => P1_WalkMGF_step (restr 0 n ω).1 (f ω) := by
  have h : ∀ s : P1_WalkMGF_St n,
      Measurable fun ω : LineEnv => P1_WalkMGF_step (restr 0 n ω).1 s := by
    intro s
    cases hp : P1_WalkMGF_pick s with
    | none =>
      simp only [P1_WalkMGF_step_none hp]
      exact measurable_const
    | some x =>
      simp only [P1_WalkMGF_step_some hp]
      have hc : Measurable fun ω : LineEnv => (restr 0 n ω).1 x (s.2.1 x + 1) :=
        (measurable_pi_apply _).comp
          ((measurable_pi_apply (0 + 1 + (x.1 : ℤ))).comp measurable_fst)
      exact (measurable_of_finite (P1_WalkMGF_move s x)).comp hc
  refine measurable_to_countable' fun t => ?_
  have e : (fun ω => P1_WalkMGF_step (restr 0 n ω).1 (f ω)) ⁻¹' {t}
      = ⋃ s, f ⁻¹' {s} ∩ (fun ω : LineEnv => P1_WalkMGF_step (restr 0 n ω).1 s) ⁻¹' {t} := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion fun s =>
    (hf (measurableSet_singleton s)).inter (h s (measurableSet_singleton t))

private lemma P1_WalkMGF_measurable_run {n : ℕ} (v : Fin n → ℕ) (k : ℕ) :
    Measurable fun ω : LineEnv => P1_WalkMGF_run (restr 0 n ω).1 v k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact P1_WalkMGF_measurable_step ih

private lemma P1_WalkMGF_mean (lam : Model) {n : ℕ} (v : Fin n → ℕ) {e1 e2 : ℝ}
    (h0 : ∀ s : P1_WalkMGF_St n, 0 ≤ P1_WalkMGF_Phi e1 e2 s) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_run (restr 0 n ω).1 v k))
        ∂lawTree lam n
      = ENNReal.ofReal (P1_WalkMGF_Phi e1 e2 ((v, 0, 0, 0) : P1_WalkMGF_St n)) := by
  have := libTreeLaw_prob lam n
  induction k with
  | zero => simp [P1_WalkMGF_run]
  | succ k ih =>
    rw [← ih]
    set μ := lawTree lam n with hμ
    set E : P1_WalkMGF_St n → Set LineEnv :=
      fun s => {ω | P1_WalkMGF_run (restr 0 n ω).1 v k = s} with hE
    have hEm : ∀ s, MeasurableSet (E s) := fun s =>
      P1_WalkMGF_measurable_run v k (measurableSet_singleton s)
    have hsplit : ∀ F : LineEnv → ℝ≥0∞, ∫⁻ ω, F ω ∂μ = ∑' s, ∫⁻ ω in E s, F ω ∂μ := by
      intro F
      have hd : Pairwise (Function.onFun Disjoint E) := fun s t hst =>
        Set.disjoint_left.2 fun ω (hs : _ = s) (ht : _ = t) => hst (hs ▸ ht)
      have hu : ⋃ s, E s = Set.univ := by
        ext ω
        simp [hE]
      rw [← lintegral_iUnion hEm hd, hu, setLIntegral_univ]
    rw [hsplit, hsplit (fun ω => ENNReal.ofReal
      (P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_run (restr 0 n ω).1 v k)))]
    refine tsum_congr fun s => ?_
    have hrhs : ∫⁻ ω in E s, ENNReal.ofReal
        (P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_run (restr 0 n ω).1 v k)) ∂μ
        = ENNReal.ofReal (P1_WalkMGF_Phi e1 e2 s) * μ (E s) := by
      rw [← setLIntegral_const]
      exact setLIntegral_congr_fun (hEm s) fun ω (hω : _ = s) => by simp only [hω]
    have hlhs : ∫⁻ ω in E s, ENNReal.ofReal
        (P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_run (restr 0 n ω).1 v (k + 1))) ∂μ
        = ∫⁻ ω in E s, ENNReal.ofReal
          (P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_step (restr 0 n ω).1 s)) ∂μ :=
      setLIntegral_congr_fun (hEm s) fun ω (hω : _ = s) => by
        simp only [P1_WalkMGF_run, hω]
    rw [hrhs, hlhs]
    cases hp : P1_WalkMGF_pick s with
    | none =>
      simp only [P1_WalkMGF_step_none hp]
      rw [setLIntegral_const]
    | some x =>
      simp only [P1_WalkMGF_step_some hp]
      set J : ℤ := (s.2.1 x : ℤ) + 1 with hJ
      set c : LineEnv → Bool := fun ω => (restr 0 n ω).1 x J with hc
      have hcm : Measurable c :=
        (measurable_pi_apply _).comp
          ((measurable_pi_apply (0 + 1 + (x.1 : ℤ))).comp measurable_fst)
      have hT : MeasurableSet {ω | c ω = true} := hcm (measurableSet_singleton true)
      set X : ℤ := 0 + 1 + (x.1 : ℤ) with hX
      have hflip : MeasurePreserving (P1_WalkMGF_flip X J) μ μ :=
        libTreeLaw_preserving lam n (P1_WalkMGF_flip_preserving lam X J (by omega))
          fun b ω => by
            refine Prod.ext ?_ rfl
            funext y j
            change (if y = X ∧ j = J then !(setArrows n b ω).1 y j else (setArrows n b ω).1 y j)
              = if j = 0 ∧ 1 ≤ y ∧ y ≤ (n : ℤ) then decide ((b : ℤ) < y)
                else (P1_WalkMGF_flip X J ω).1 y j
            by_cases h : y = X ∧ j = J
            · have hj : j ≠ 0 := by omega
              rw [ite_eq_left h, ite_eq_right (fun c => hj c.1)]
              change (!(if j = 0 ∧ 1 ≤ y ∧ y ≤ (n : ℤ) then decide ((b : ℤ) < y) else ω.1 y j))
                = (if y = X ∧ j = J then !ω.1 y j else ω.1 y j)
              rw [ite_eq_right (fun c => hj c.1), ite_eq_left h]
            · rw [ite_eq_right h]
              change (if j = 0 ∧ 1 ≤ y ∧ y ≤ (n : ℤ) then decide ((b : ℤ) < y) else ω.1 y j)
                = if j = 0 ∧ 1 ≤ y ∧ y ≤ (n : ℤ) then decide ((b : ℤ) < y)
                  else if y = X ∧ j = J then !ω.1 y j else ω.1 y j
              rw [ite_eq_right h]
      have hinv : ∀ ω, ω ∈ E s → P1_WalkMGF_flip X J ω ∈ E s := by
        intro ω (hω : _ = s)
        change P1_WalkMGF_run (restr 0 n (P1_WalkMGF_flip X J ω)).1 v k = s
        rw [← hω]
        refine P1_WalkMGF_run_congr _ _ v k fun y j h1 h2 => ?_
        change (if 0 + 1 + (y.1 : ℤ) = X ∧ j = J then _ else _) = _
        refine ite_eq_right fun h => ?_
        have hy : y = x := Fin.ext (by omega)
        rw [hω, hy] at h2
        omega
      have hff : ∀ ω, P1_WalkMGF_flip X J (P1_WalkMGF_flip X J ω) = ω := by
        intro ω
        refine Prod.ext ?_ rfl
        funext y j
        simp only [P1_WalkMGF_flip]
        split_ifs <;> simp
      have hcf : ∀ ω, c (P1_WalkMGF_flip X J ω) = !c ω := fun ω => by
        change (if X = X ∧ J = J then !ω.1 X J else ω.1 X J) = !ω.1 X J
        simp
      have hhalf : μ (E s ∩ {ω | c ω = true}) = μ (E s \ {ω | c ω = true}) := by
        rw [← hflip.measure_preimage ((hEm s).inter hT).nullMeasurableSet]
        congr 1
        ext ω
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, hcf,
          Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_true]
        refine and_congr_left' ⟨fun h => ?_, hinv ω⟩
        have := hinv _ h
        rwa [hff] at this
      have htot := measure_inter_add_sdiff (μ := μ) (E s) hT
      set a : ℝ := P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_move s x true) with ha
      set b : ℝ := P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_move s x false) with hb
      have hint : ∫⁻ ω in E s, ENNReal.ofReal
          (P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_move s x (c ω))) ∂μ
          = ENNReal.ofReal a * μ (E s ∩ {ω | c ω = true})
            + ENNReal.ofReal b * μ (E s \ {ω | c ω = true}) := by
        rw [← lintegral_inter_add_sdiff (μ := μ) _ (E s) hT, ← setLIntegral_const,
          ← setLIntegral_const]
        congr 1
        · exact setLIntegral_congr_fun ((hEm s).inter hT) fun ω (hω : _ ∧ c ω = true) => by
            simp only [hω.2, ha]
        · refine setLIntegral_congr_fun ((hEm s).diff hT) fun ω hω => ?_
          have : c ω = false := Bool.not_eq_true _ ▸ hω.2
          simp only [this, hb]
      refine hint.trans ?_
      have h2 : b + a = 2 * P1_WalkMGF_Phi e1 e2 s :=
        P1_WalkMGF_harm e1 e2 (P1_WalkMGF_pick_some hp)
      set h := μ (E s \ {ω | c ω = true}) with hh
      rw [hhalf] at htot ⊢
      rw [← htot, ← add_mul, ← ENNReal.ofReal_add (h0 _) (h0 _), add_comm a b, h2,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      ring

theorem P1_WalkMGF_holds (𝓜 : Set Model) : P1_WalkMGF 𝓜 := by
  intro _ hSol lam hlam n hn v hv θ₁ θ₂
  have := libTreeLaw_prob lam n
  have hn0 : 0 < n := hn
  set e1 : ℝ := Real.exp θ₁ with he1
  set e2 : ℝ := Real.exp θ₂ with he2
  set w : Fin n → ℕ := fun i => (v (1 + i.1)).toNat with hw
  have hwv : (fun i : Fin n => (w i : ℤ)) = fun i => v (1 + i.1) := by
    funext i
    exact Int.toNat_of_nonneg (hv _)
  set M : ℝ := max e1 e2 with hM
  have hM0 : 0 ≤ M := (Real.exp_pos _).le.trans (le_max_left _ _)
  have hwt : ∀ x : Fin n, 0 ≤ P1_WalkMGF_wt (n := n) e1 e2 ((x.1 : ℝ) + 1) ∧
      P1_WalkMGF_wt (n := n) e1 e2 ((x.1 : ℝ) + 1) ≤ M := by
    intro x
    set p : ℝ := ((x.1 : ℝ) + 1) / (n + 1) with hp
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      rw [hp, div_le_one (by positivity)]
      have : (x.1 : ℝ) + 1 ≤ n := by exact_mod_cast x.2
      linarith
    have e : P1_WalkMGF_wt (n := n) e1 e2 ((x.1 : ℝ) + 1) = (1 - p) * e1 + p * e2 := by
      rw [P1_WalkMGF_wt, hp]
      ring
    have h1 : 0 ≤ e1 := (Real.exp_pos _).le
    have h2 : 0 ≤ e2 := (Real.exp_pos _).le
    have h3 : 0 ≤ 1 - p := by linarith
    refine ⟨e ▸ add_nonneg (mul_nonneg h3 h1) (mul_nonneg hp0 h2), ?_⟩
    rw [e]
    have h4 := mul_le_mul_of_nonneg_left (le_max_left e1 e2) h3
    have h5 := mul_le_mul_of_nonneg_left (le_max_right e1 e2) hp0
    rw [← hM] at h4 h5
    linarith
  have h0 : ∀ s : P1_WalkMGF_St n, 0 ≤ P1_WalkMGF_Phi e1 e2 s := fun s =>
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun x _ => pow_nonneg (hwt x).1 _)
      (pow_nonneg (Real.exp_pos _).le _)) (pow_nonneg (Real.exp_pos _).le _)
  have hbound : ∀ (A : Fin n → ℤ → Bool) (k : ℕ),
      P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_run A w k) ≤ M ^ (∑ x, w x) := by
    intro A k
    rw [← (P1_WalkMGF_inv A w k).total, pow_add, pow_add, ← Finset.prod_pow_eq_pow_sum]
    unfold P1_WalkMGF_Phi
    refine mul_le_mul (mul_le_mul
      (Finset.prod_le_prod₀ (fun x _ => pow_nonneg (hwt x).1 _)
        fun x _ => pow_le_pow_left₀ (hwt x).1 (hwt x).2 _)
      (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_left _ _) _)
      (pow_nonneg (Real.exp_pos _).le _) (Finset.prod_nonneg fun _ _ => pow_nonneg hM0 _))
      (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) _)
      (pow_nonneg (Real.exp_pos _).le _)
      (mul_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg hM0 _) (pow_nonneg hM0 _))
  set F : ℕ → LineEnv → ℝ :=
    fun k ω => P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_run (restr 0 n ω).1 w k) with hF
  have hFm : ∀ k, Measurable (F k) := fun k =>
    (measurable_of_countable (P1_WalkMGF_Phi e1 e2)).comp (P1_WalkMGF_measurable_run w k)
  have hint : ∀ k, ∫ ω, F k ω ∂lawTree lam n
      = P1_WalkMGF_Phi e1 e2 ((w, 0, 0, 0) : P1_WalkMGF_St n) := by
    intro k
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => h0 _)
      (hFm k).aestronglyMeasurable, P1_WalkMGF_mean lam w h0 k, ENNReal.toReal_ofReal (h0 _)]
  have hlim : ∀ᵐ ω ∂lawTree lam n, Tendsto (fun k => F k ω) atTop
      (𝓝 (Real.exp (θ₁ * (exitsW n v ω).1 + θ₂ * (exitsW n v ω).2))) := by
    filter_upwards [(hSol lam hlam).2 n, libTreeLaw_ae_arrows lam n] with ω hω harr
    obtain ⟨b, -, hb⟩ := harr
    set A : Fin n → ℤ → Bool := (restr 0 n ω).1 with hA
    have hA0 : ∀ i : Fin n, A i 0 = decide ((b : ℤ) < 0 + 1 + (i.1 : ℤ)) := fun i => by
      have := i.2
      exact hb _ (by omega) (by omega)
    have hac : (lineZ n).Acyclic fun i => A i 0 := by
      intro C hC
      by_cases hmax : b ≤ (C.max' hC).1
      · refine ⟨C.max' hC, C.max'_mem hC, fun j hj h => ?_⟩
        have hr : A (C.max' hC) 0 = true := by
          rw [hA0, decide_eq_true_eq]
          omega
        change cond (A (C.max' hC) 0) _ _ = some j at h
        rw [hr, Bool.cond_true] at h
        split_ifs at h
        have h1 : j ≤ C.max' hC := C.le_max' j hj
        rw [← Option.some.inj h] at h1
        have h2 : (C.max' hC).1 + 1 ≤ (C.max' hC).1 := h1
        omega
      · refine ⟨C.min' hC, C.min'_mem hC, fun j hj h => ?_⟩
        have hl : A (C.min' hC) 0 = false := by
          have h1 : (C.min' hC).1 ≤ (C.max' hC).1 := C.min'_le _ (C.max'_mem hC)
          rw [hA0, decide_eq_false_iff_not]
          omega
        change cond (A (C.min' hC) 0) _ _ = some j at h
        rw [hl, Bool.cond_false] at h
        split_ifs at h with h3
        have h1 : C.min' hC ≤ j := C.min'_le j hj
        rw [← Option.some.inj h] at h1
        have h2 : (C.min' hC).1 ≤ (C.min' hC).1 - 1 := h1
        omega
    have hex : ∃ q, (lineZ n).Super0 A (fun i => (w i : ℤ)) q := by
      obtain ⟨z, hz, -⟩ := hω 0 n fun i => v (1 + i.1) + 1
      refine ⟨dep (restr 0 n ω).2 z, fun j => ?_⟩
      have h1 : v (1 + j.1) + 1 + (lineZ n).arr A (dep (restr 0 n ω).2 z) j ≤ z j := hz j
      have h2 : z j - 1 ≤ dep (restr 0 n ω).2 z j := by
        simp only [dep, bit, Pi.sub_apply]
        split_ifs <;> omega
      have h3 : (w j : ℤ) = v (1 + j.1) := congrFun hwv j
      change (w j : ℤ) + (lineZ n).arr A (dep (restr 0 n ω).2 z) j ≤ dep (restr 0 n ω).2 z j
      omega
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [P1_WalkMGF_end hn0 A w hac hex] with k hk
    have h1 : (exitsW n v ω).1 = ((P1_WalkMGF_run A w k).2.2.1 : ℤ) := by
      rw [hk.2.1, hwv]
      have e : walkAt n v ω 1 = walkQ n v ω ⟨0, hn0⟩ := by
        rw [walkAt, dite_eq_left ⟨le_rfl, by exact_mod_cast hn⟩]
        rfl
      change count (ω.1 1) {false} (walkAt n v ω 1) = _
      rw [e]
      rfl
    have h2 : (exitsW n v ω).2 = ((P1_WalkMGF_run A w k).2.2.2 : ℤ) := by
      rw [hk.2.2, hwv]
      have e : walkAt n v ω n = walkQ n v ω ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ := by
        rw [walkAt, dite_eq_left ⟨by exact_mod_cast hn, le_rfl⟩]
        congr 1
        exact Fin.ext (by
          change ((n : ℤ) - 1).toNat = n - 1
          omega)
      have e' : ω.1 (n : ℤ) = A ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ := by
        exact congrArg ω.1 (show (n : ℤ) = 0 + 1 + ((n - 1 : ℕ) : ℤ) by omega)
      change count (ω.1 n) {true} (walkAt n v ω n) = _
      rw [e, e']
      rfl
    change _ = P1_WalkMGF_Phi e1 e2 (P1_WalkMGF_run A w k)
    rw [h1, h2, P1_WalkMGF_Phi, Finset.prod_eq_one fun x _ => by rw [hk.1 x, pow_zero], one_mul,
      Int.cast_natCast, Int.cast_natCast, Real.exp_add, mul_comm θ₁, mul_comm θ₂,
      Real.exp_nat_mul, Real.exp_nat_mul]
  have hdc : Tendsto (fun k => ∫ ω, F k ω ∂lawTree lam n) atTop
      (𝓝 (∫ ω, Real.exp (θ₁ * (exitsW n v ω).1 + θ₂ * (exitsW n v ω).2) ∂lawTree lam n)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M ^ (∑ x, w x))
      (fun k => (hFm k).aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall fun ω => ?_) hlim
    rw [Real.norm_of_nonneg (h0 _)]
    exact hbound _ _
  simp only [hint] at hdc
  rw [← tendsto_nhds_unique tendsto_const_nhds hdc]
  have hIcc : ∀ f : ℕ → ℝ, ∏ i ∈ Finset.Icc 1 n, f i = ∏ x : Fin n, f (1 + x.1) := by
    intro f
    rw [Fin.prod_univ_eq_prod_range (fun k => f (1 + k)), ← Finset.Ico_add_one_right_eq_Icc,
      Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  rw [hIcc]
  unfold P1_WalkMGF_Phi
  simp only [pow_zero, mul_one]
  refine Finset.prod_congr rfl fun x _ => ?_
  have h1 : ((1 + x.1 : ℕ) : ℤ) = 1 + (x.1 : ℤ) := by push_cast; rfl
  rw [h1, P1_WalkMGF_wt]
  simp only [hw]
  congr 1
  push_cast
  ring

end ArwHyper
