import HighDimSeeded.Proofs.Shared.RetPath
import HighDimSeeded.Proofs.ReleaseLaw
import ArwStacks.GridRestrict

/-!
Second lemma for `SquareStmt` (l.255-257, l.266): the sites around `v` whose bit is changed by the
rest of the first release are few, also given the two-step return of that release.

Let the return go through `x`, by the `i`-th instruction at `x`.

* `Sq_exc_dom`: the sites around `v` whose bit changes are visited by the walk from one particle at
  `x`, all sleepers present, on the unused stacks in which the first instruction of `v` is dropped
  and the `i`-th instruction of `x` is a sleep.
* `Sq_exc_int`: the number of sites visited by these walks, summed over the returns, has
  expectation at most `C τ`.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

variable {d : ℕ}

/-! ### The two changes of the stacks -/

/-- Drop the first instruction and bit of `v`. -/
def Sq_shift (v : Site d) (ξ : Sq_Xi d) : Sq_Xi d :=
  (fun y j => ξ.1 y (if y = v then j + 1 else j), fun y j => ξ.2 y (if y = v then j + 1 else j))

/-- Make the `i`-th instruction of `x` a sleep. -/
def Sq_cut (x : Site d) (i : ℕ) (ξ : Sq_Xi d) : Sq_Xi d :=
  (fun y j => if y = x ∧ j = i then none else ξ.1 y j,
    fun y j => if y = x ∧ j = i then false else ξ.2 y j)

/-- All sleepers present, and the stacks seen from `x`. -/
def Sq_env (x : Site d) (ξ : Sq_Xi d) : KEnv d :=
  ((fun _ => true, fun z => ξ.1 (z + x)), fun z => ξ.2 (z + x))

/-! ### The order of the states of a site -/

/-- Empty, sleeper, one active particle, two, ... -/
def Sq_rank : Option ℕ → ℕ
  | none => 1
  | some 0 => 0
  | some (k + 1) => k + 2

/-- The number of particles. -/
def Sq_mass : Option ℕ → ℕ
  | none => 1
  | some k => k

lemma Sq_rank_arrive {a b : Option ℕ} (h : Sq_rank a ≤ Sq_rank b) :
    Sq_rank (arrive a) ≤ Sq_rank (arrive b) := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> (simp [arrive, Sq_rank] at h ⊢; all_goals omega)

lemma Sq_rank_sleepTry {a b : Option ℕ} (h : Sq_rank a ≤ Sq_rank b) :
    Sq_rank (sleepTry a) ≤ Sq_rank (sleepTry b) := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;>
    (simp [sleepTry, Sq_rank] at h ⊢; all_goals omega)

lemma Sq_rank_dep {a b : Option ℕ} (h : Sq_rank a ≤ Sq_rank b) :
    Sq_rank (some (actives a - 1)) ≤ Sq_rank (some (actives b - 1)) := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;>
    (simp [actives, Sq_rank] at h ⊢; all_goals omega)

lemma Sq_rank_dep_sleep {a b : Option ℕ} (ha : 0 < actives a) (h : Sq_rank a ≤ Sq_rank b) :
    Sq_rank (some (actives a - 1)) ≤ Sq_rank (sleepTry b) := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;>
    (simp [actives, sleepTry, Sq_rank] at ha h ⊢; all_goals omega)

lemma Sq_rank_pos (a : Option ℕ) : 0 < actives a ↔ 2 ≤ Sq_rank a := by
  rcases a with _ | _ | a <;> simp [actives, Sq_rank]

lemma Sq_mass_arrive (a : Option ℕ) : Sq_mass (arrive a) = Sq_mass a + 1 := by
  rcases a with _ | a <;> simp [arrive, Sq_mass]

/-- A site with two particles or more. -/
lemma Sq_mass_two {a : Option ℕ} (h : 2 ≤ Sq_mass a) : ∃ k, a = some (k + 2) := by
  rcases a with _ | _ | _ | a
  · simp [Sq_mass] at h
  · simp [Sq_mass] at h
  · simp [Sq_mass] at h
  · exact ⟨a, rfl⟩

/-! ### One toppling -/

lemma Sq_use_none (y : Site d) (b : Bool) (η : Site d → Option ℕ) (w : Site d) :
    useK nbr y none b η w = if w = y then sleepTry (η y) else η w := by
  simp only [useK, Function.update_apply]

lemma Sq_use_some (y : Site d) (f : Fin d × Bool) (b : Bool) (η : Site d → Option ℕ) (w : Site d) :
    useK nbr y (some f) b η w
      = if w = y then some (actives (η y) - 1)
        else if b = true ∧ w = nbr y f then arrive (η w) else η w := by
  have hne : nbr y f ≠ y := Sq_nbr_ne y f
  simp only [useK]
  cases b
  · simp [Function.update_apply]
  · simp only [ite_true, true_and, Function.update_apply]
    by_cases h1 : w = y
    · subst h1
      simp [hne.symm]
    · by_cases h2 : w = nbr y f
      · subst h2
        simp [hne]
      · simp [h1, h2]

/-- The state `q` dominates the state `r`, except that one particle may still be owed to `v`. -/
def Sq_Dom (v : Site d) (i c : ℕ) (r q : Site d → Option ℕ) : Prop :=
  (∀ y, y ≠ v → Sq_rank (r y) ≤ Sq_rank (q y)) ∧
    Sq_mass (r v) + (if c ≤ i then 1 else 0) ≤ Sq_mass (q v)

/-- The toppled site has an active particle also in the dominating state. -/
lemma Sq_Dom_legal {v : Site d} {i c : ℕ} {r q : Site d → Option ℕ} (h : Sq_Dom v i c r q)
    (y : Site d) (hy : keepsW {v} y < actives (r y)) : 0 < actives (q y) := by
  by_cases hyv : y = v
  · subst hyv
    have h1 : 2 ≤ Sq_mass (r y) := by
      have : keepsW {y} y = 1 := by simp [keepsW]
      rw [this] at hy
      rcases hr : r y with _ | k
      · rw [hr] at hy
        simp [actives] at hy
      · rw [hr] at hy
        simp [actives] at hy
        simp [Sq_mass]
        omega
    obtain ⟨k, hk⟩ := Sq_mass_two (le_trans h1 (le_trans (Nat.le_add_right _ _) h.2))
    simp [hk, actives]
  · rw [Sq_rank_pos]
    exact le_trans ((Sq_rank_pos _).1 (lt_of_le_of_lt (Nat.zero_le _) hy)) (h.1 y hyv)

/-- Both states use the same instruction and bit. -/
lemma Sq_Dom_same {v : Site d} {i c : ℕ} {r q : Site d → Option ℕ} (h : Sq_Dom v i c r q)
    (y : Site d) (hy : keepsW {v} y < actives (r y)) (I : Instr d) (b : Bool) :
    Sq_Dom v i c (useK nbr y I b r) (useK nbr y I b q) := by
  have hq : 0 < actives (q y) := Sq_Dom_legal h y hy
  have hv2 : y = v → (∃ k, r v = some (k + 2)) ∧ ∃ k, q v = some (k + 2) := by
    intro hyv
    subst hyv
    have h1 : 2 ≤ Sq_mass (r y) := by
      have : keepsW {y} y = 1 := by simp [keepsW]
      rw [this] at hy
      rcases hr : r y with _ | k
      · rw [hr] at hy
        simp [actives] at hy
      · rw [hr] at hy
        simp [actives] at hy
        simp [Sq_mass]
        omega
    exact ⟨Sq_mass_two h1,
      Sq_mass_two (le_trans h1 (le_trans (Nat.le_add_right _ _) h.2))⟩
  cases I with
  | none =>
    refine ⟨fun w hw => ?_, ?_⟩
    · rw [Sq_use_none, Sq_use_none]
      split_ifs with hwy
      · exact Sq_rank_sleepTry (h.1 y (hwy ▸ hw))
      · exact h.1 w hw
    · have hsame : ∀ s : Site d → Option ℕ, (y = v → ∃ k, s v = some (k + 2)) →
          useK nbr y none b s v = s v := by
        intro s hs
        rw [Sq_use_none]
        split_ifs with hvy
        · subst hvy
          obtain ⟨k, hk⟩ := hs rfl
          rw [hk]
          rfl
        · rfl
      rw [hsame r fun hyv => (hv2 hyv).1, hsame q fun hyv => (hv2 hyv).2]
      exact h.2
  | some f =>
    refine ⟨fun w hw => ?_, ?_⟩
    · rw [Sq_use_some, Sq_use_some]
      split_ifs with hwy hb
      · exact Sq_rank_dep (h.1 y (hwy ▸ hw))
      · exact Sq_rank_arrive (h.1 w hw)
      · exact h.1 w hw
    · rw [Sq_use_some, Sq_use_some]
      have h2 := h.2
      generalize (if c ≤ i then 1 else 0 : ℕ) = n at h2 ⊢
      by_cases hvy : v = y
      · obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := hv2 hvy.symm
        subst hvy
        rw [ite_eq_left rfl, ite_eq_left rfl, hk, hl]
        rw [hk, hl] at h2
        simp only [actives, Sq_mass, Option.getD_some] at h2 ⊢
        omega
      · rw [ite_eq_right hvy, ite_eq_right hvy]
        split_ifs with hb
        · rw [Sq_mass_arrive, Sq_mass_arrive]
          omega
        · exact h2

/-- The `i`-th instruction at `x`: a jump back to `v` for one state, a sleep for the other. -/
lemma Sq_Dom_cut {v : Site d} {e : Fin d × Bool} {i : ℕ} {r q : Site d → Option ℕ}
    (h : Sq_Dom v i i r q) (hy : 0 < actives (r (nbr v e))) :
    Sq_Dom v i (i + 1) (useK nbr (nbr v e) (some (Sq_back e)) true r)
      (useK nbr (nbr v e) none false q) := by
  have hxv : nbr v e ≠ v := Sq_nbr_ne v e
  have hback : nbr (nbr v e) (Sq_back e) = v := (Sq_nbr_back v e _).2 rfl
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [Sq_use_some, Sq_use_none, hback]
    by_cases hwx : w = nbr v e
    · rw [ite_eq_left hwx, ite_eq_left hwx]
      exact Sq_rank_dep_sleep hy (h.1 _ hxv)
    · rw [ite_eq_right hwx, ite_eq_right hwx, ite_eq_right (fun hb => hw hb.2)]
      exact h.1 w hw
  · rw [Sq_use_some, Sq_use_none, hback, ite_eq_right hxv.symm, ite_eq_right hxv.symm,
      ite_eq_left (And.intro rfl rfl), Sq_mass_arrive, ite_eq_right (by omega : ¬ i + 1 ≤ i)]
    have h2 := h.2
    rw [ite_eq_left (le_refl i)] at h2
    omega

/-! ### The two runs -/

/-- The state and counts of the dominating walk, in the coordinates of the first. -/
def Sq_walk (ξ : Sq_Xi d) (x : Site d) (l : List (Site d)) :
    (Site d → Option ℕ) × (Site d → ℕ) :=
  l.foldl (toppleK nbr ((fun _ => false, ξ.1), ξ.2))
    (fun y => if y = x then some 2 else none, fun _ => 0)

lemma Sq_walk_snoc (ξ : Sq_Xi d) (x : Site d) (l : List (Site d)) (a : Site d) :
    Sq_walk ξ x (l ++ [a]) = toppleK nbr ((fun _ => false, ξ.1), ξ.2) (Sq_walk ξ x l) a := by
  simp [Sq_walk]

/-- Every site of `l` has an active particle in the dominating walk when its turn comes. -/
def Sq_walkLegal (ξ : Sq_Xi d) (x : Site d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (hk : k < l.length), 0 < actives ((Sq_walk ξ x (l.take k)).1 l[k])

/-- `l` is a list of the weak stabilization with `v` held, after `v` has been toppled. -/
def Sq_weak (η : Site d → Option ℕ) (ξ : Sq_Xi d) (v : Site d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (hk : k < l.length),
    keepsW {v} l[k] < actives ((runFrom η ξ (v :: l.take k)).1 l[k])

lemma Sq_weak_prefix {η : Site d → Option ℕ} {ξ : Sq_Xi d} {v : Site d} {l : List (Site d)}
    {a : Site d} (h : Sq_weak η ξ v (l ++ [a])) :
    Sq_weak η ξ v l ∧ keepsW {v} a < actives ((runFrom η ξ (v :: l)).1 a) := by
  constructor
  · intro k hk
    have := h k (by rw [List.length_append]; omega)
    rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at this
  · have := h l.length (by simp)
    rwa [List.take_left, List.getElem_append_right (le_refl _), List.getElem_singleton] at this

/-- The run of `l` after `v` against the walk from `x`. -/
lemma Sq_runs (η : Site d → Option ℕ) (ξ : Sq_Xi d) (v : Site d) (e : Fin d × Bool) (i : ℕ)
    (hη : HeldState v η) (h0 : Sq_hit ξ v e 0) (hi : Sq_hit ξ (nbr v e) (Sq_back e) i)
    (l : List (Site d)) (hl : Sq_weak η ξ v l) :
    let x := nbr v e
    let ξ' := Sq_cut x i (Sq_shift v ξ)
    (∀ y, (runFrom η ξ (v :: l)).2 y = l.count y + if y = v then 1 else 0) ∧
      (∀ y, (Sq_walk ξ' x l).2 y = l.count y) ∧
      Sq_Dom v i (l.count x) (runFrom η ξ (v :: l)).1 (Sq_walk ξ' x l).1 ∧
      Sq_walkLegal ξ' x l ∧
      ∀ w, w ≠ v → (∀ k ≤ l.length, actives ((runFrom η ξ (v :: l.take k)).1 w) = 0) →
        (runFrom η ξ (v :: l)).1 w = (runFrom η ξ [v]).1 w := by
  intro x ξ'
  have hxv : x ≠ v := Sq_nbr_ne v e
  induction l using List.reverseRecOn with
  | nil =>
    have hr : runFrom η ξ [v]
        = (useK nbr v (some e) true η, Function.update (fun _ => 0) v 1) := by
      simp [runFrom, toppleK, h0.1, h0.2]
    have hv : η v = some 1 := hη.1
    refine ⟨fun y => ?_, fun y => by simp [Sq_walk], ⟨fun y hy => ?_, ?_⟩,
      fun k hk => absurd hk (by simp), fun w _ _ => rfl⟩
    · rw [hr]
      simp [Function.update_apply]
    · rw [hr]
      simp only [Sq_walk, List.foldl_nil]
      rw [Sq_use_some, ite_eq_right hy]
      have h1 := hη.2 y hy
      by_cases hyx : y = x
      · rw [ite_eq_left (And.intro rfl hyx), ite_eq_left hyx]
        rcases hy' : η y with _ | k
        · simp [arrive, Sq_rank]
        · rw [hy'] at h1
          simp [actives] at h1
          simp [arrive, Sq_rank, h1]
      · rw [ite_eq_right (fun h => hyx h.2), ite_eq_right hyx]
        rcases hy' : η y with _ | k
        · simp [Sq_rank]
        · rw [hy'] at h1
          simp [actives] at h1
          simp [Sq_rank, h1]
    · rw [hr]
      simp only [Sq_walk, List.foldl_nil, List.count_nil, zero_le, ite_true]
      rw [Sq_use_some, ite_eq_left rfl, ite_eq_right hxv.symm, hv]
      simp [actives, Sq_mass]
  | append_singleton l a ih =>
    obtain ⟨hlw, ha⟩ := Sq_weak_prefix hl
    obtain ⟨hc, hc', hD, hL, hU⟩ := ih hlw
    have hr : runFrom η ξ (v :: (l ++ [a]))
        = toppleK nbr ((fun _ => false, ξ.1), ξ.2) (runFrom η ξ (v :: l)) a := by
      rw [← List.cons_append, Sq_runFrom_snoc]
    have hcount : ∀ y, (l ++ [a]).count y = l.count y + if y = a then 1 else 0 := by
      intro y
      rw [List.count_append, List.count_singleton]
      by_cases h : y = a
      · simp [h]
      · simp [h, Ne.symm h]
    have hstep : Sq_Dom v i ((l ++ [a]).count x)
        (runFrom η ξ (v :: (l ++ [a]))).1 (Sq_walk ξ' x (l ++ [a])).1 := by
      rw [hr, Sq_walk_snoc]
      simp only [toppleK, hc a, hc' a]
      by_cases hcut : a = x ∧ l.count x = i
      · obtain ⟨hax, hci⟩ := hcut
        have hcx : (l ++ [a]).count x = i + 1 := by
          rw [hcount, hci, ite_eq_left hax.symm]
        have hav : ¬ a = v := hax ▸ hxv
        have hi1 : ξ.1 a (l.count a + if a = v then 1 else 0) = some (Sq_back e) := by
          rw [ite_eq_right hav, add_zero, hax, hci]
          exact hi.1
        have hi2 : ξ.2 a (l.count a + if a = v then 1 else 0) = true := by
          rw [ite_eq_right hav, add_zero, hax, hci]
          exact hi.2
        have hd1 : ξ'.1 a (l.count a) = none := by
          simp only [ξ', Sq_cut]
          exact ite_eq_left ⟨hax, by rw [hax, hci]⟩
        have hd2 : ξ'.2 a (l.count a) = false := by
          simp only [ξ', Sq_cut]
          exact ite_eq_left ⟨hax, by rw [hax, hci]⟩
        rw [hi1, hi2, hd1, hd2, hcx, hax]
        refine Sq_Dom_cut (e := e) (hci ▸ hD) ?_
        rw [hax] at ha
        exact lt_of_le_of_lt (Nat.zero_le _) ha
      · have hnc : ¬ (a = x ∧ l.count a = i) := fun h => hcut ⟨h.1, h.1 ▸ h.2⟩
        have hidx : (if a = v then l.count a + 1 else l.count a)
            = l.count a + if a = v then 1 else 0 := by
          split_ifs <;> simp
        have hd1 : ξ'.1 a (l.count a) = ξ.1 a (l.count a + if a = v then 1 else 0) := by
          simp only [ξ', Sq_cut, Sq_shift]
          rw [ite_eq_right hnc, hidx]
        have hd2 : ξ'.2 a (l.count a) = ξ.2 a (l.count a + if a = v then 1 else 0) := by
          simp only [ξ', Sq_cut, Sq_shift]
          rw [ite_eq_right hnc, hidx]
        rw [hd1, hd2]
        have h := Sq_Dom_same hD a ha (ξ.1 a (l.count a + if a = v then 1 else 0))
          (ξ.2 a (l.count a + if a = v then 1 else 0))
        refine ⟨h.1, ?_⟩
        have hiff : ((l ++ [a]).count x ≤ i) ↔ (l.count x ≤ i) := by
          rw [hcount]
          by_cases hax : x = a
          · have : l.count x ≠ i := fun h => hcut ⟨hax.symm, h⟩
            rw [ite_eq_left hax]
            omega
          · rw [ite_eq_right hax, add_zero]
        simp only [hiff]
        exact h.2
    refine ⟨fun y => ?_, fun y => ?_, hstep, ?_, ?_⟩
    · rw [hr, hcount]
      simp only [toppleK, Function.update_apply]
      by_cases hy : y = a
      · rw [ite_eq_left hy, ite_eq_left hy, hc a, hy]
        omega
      · rw [ite_eq_right hy, ite_eq_right hy, hc y, add_zero]
    · rw [Sq_walk_snoc, hcount]
      simp only [toppleK, Function.update_apply]
      by_cases hy : y = a
      · rw [ite_eq_left hy, ite_eq_left hy, hc' a, hy]
      · rw [ite_eq_right hy, ite_eq_right hy, hc' y, add_zero]
    · intro k hk
      rcases Nat.lt_or_ge k l.length with h | h
      · rw [List.take_append_of_le_length h.le, List.getElem_append_left h]
        exact hL k h
      · have hk' : k = l.length := by
          rw [List.length_append] at hk
          simp at hk
          omega
        subst hk'
        rw [List.take_left, List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
        exact Sq_Dom_legal hD a ha
    · intro w hw h0'
      have hU' : (runFrom η ξ (v :: l)).1 w = (runFrom η ξ [v]).1 w := by
        refine hU w hw fun k hk => ?_
        have := h0' k (by rw [List.length_append]; omega)
        rwa [List.take_append_of_le_length hk] at this
      rw [← hU']
      have hend := h0' (l ++ [a]).length (le_refl _)
      rw [List.take_length] at hend
      have hbefore := h0' l.length (by rw [List.length_append]; omega)
      rw [List.take_left] at hbefore
      have hwa : w ≠ a := by
        intro h
        rw [h] at hbefore
        rw [hbefore] at ha
        exact Nat.not_lt_zero _ ha
      have harr : ∀ o : Option ℕ, actives (arrive o) ≠ 0 := by
        intro o
        cases o <;> simp [arrive, actives]
      rw [hr] at hend ⊢
      simp only [toppleK] at hend ⊢
      generalize ξ.1 a ((runFrom η ξ (v :: l)).2 a) = I at hend ⊢
      generalize ξ.2 a ((runFrom η ξ (v :: l)).2 a) = b at hend ⊢
      cases I with
      | none => rw [Sq_use_none, ite_eq_right hwa]
      | some f =>
        rw [Sq_use_some, ite_eq_right hwa] at hend ⊢
        split_ifs at hend ⊢ with hb
        · exact absurd hend (harr _)
        · rfl

/-! ### The walk seen from `x` -/

lemma Sq_nbr_sub (y x : Site d) (p : Fin d × Bool) : nbr (y - x) p = nbr y p - x := by
  funext k
  simp only [nbr, Pi.sub_apply, Function.update_apply]
  split_ifs with h
  all_goals first | (subst h; ring) | rfl

lemma Sq_use_sub (y x : Site d) (I : Instr d) (b : Bool) (η : Site d → Option ℕ) :
    useK nbr (y - x) I b (fun z => η (z + x)) = fun z => useK nbr y I b η (z + x) := by
  funext z
  have h1 : (z = y - x) ↔ (z + x = y) := eq_sub_iff_add_eq
  cases I with
  | none =>
    rw [Sq_use_none, Sq_use_none, sub_add_cancel]
    simp only [h1]
  | some f =>
    have h2 : (z = nbr (y - x) f) ↔ (z + x = nbr y f) := by
      rw [Sq_nbr_sub]
      exact eq_sub_iff_add_eq
    rw [Sq_use_some, Sq_use_some, sub_add_cancel]
    simp only [h1, h2]

/-- The walk of `Sq_env` is the walk `Sq_walk`, translated. -/
lemma Sq_env_run (ξ : Sq_Xi d) (x : Site d) (l : List (Site d)) :
    (runListK nbr (δ₀ d) (Sq_env x ξ) (l.map (· - x))).1 = (fun z => (Sq_walk ξ x l).1 (z + x)) ∧
      (runListK nbr (δ₀ d) (Sq_env x ξ) (l.map (· - x))).2
        = fun z => (Sq_walk ξ x l).2 (z + x) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨?_, rfl⟩
    funext z
    have h1 : (z + x = x) ↔ z = 0 := by simp
    change arrive^[δ₀ d z] none = if z + x = x then some 2 else none
    simp only [h1]
    by_cases hz : z = 0
    · subst hz
      simp [δ₀, arrive]
    · rw [ite_eq_right hz]
      have : δ₀ d z = 0 := by
        rw [δ₀, Finsupp.single_apply]
        exact ite_eq_right (Ne.symm hz)
      rw [this]
      rfl
  | append_singleton l a ih =>
    have h : runListK nbr (δ₀ d) (Sq_env x ξ) ((l ++ [a]).map (· - x))
        = toppleK nbr (Sq_env x ξ) (runListK nbr (δ₀ d) (Sq_env x ξ) (l.map (· - x))) (a - x) := by
      simp [runListK]
    rw [h, Sq_walk_snoc]
    simp only [toppleK, ih.1, ih.2]
    have hI : (Sq_env x ξ).1.2 (a - x) ((Sq_walk ξ x l).2 (a - x + x))
        = ξ.1 a ((Sq_walk ξ x l).2 a) := by
      simp [Sq_env]
    have hb : (Sq_env x ξ).2 (a - x) ((Sq_walk ξ x l).2 (a - x + x))
        = ξ.2 a ((Sq_walk ξ x l).2 a) := by
      simp [Sq_env]
    refine ⟨?_, ?_⟩
    · rw [hI, hb, Sq_use_sub]
    · funext z
      simp only [Function.update_apply, sub_add_cancel]
      have h1 : (z = a - x) ↔ (z + x = a) := eq_sub_iff_add_eq
      simp only [h1]

/-- A site with an active particle in the legal walk from `x` is visited. -/
lemma Sq_env_visited (ξ : Sq_Xi d) (x : Site d) (l : List (Site d)) (hl : Sq_walkLegal ξ x l)
    (w : Site d) (hw : 0 < actives ((Sq_walk ξ x l).1 w)) :
    w - x ∈ VisitedK nbr (δ₀ d) (Sq_env x ξ) := by
  refine ⟨l.map (· - x), fun k hk => ?_, ?_⟩
  · have hk' : k < l.length := by simpa using hk
    rw [List.getElem_map, ← List.map_take, (Sq_env_run ξ x _).1]
    simpa using hl k hk'
  · rw [(Sq_env_run ξ x _).1]
    simpa using hw

/-! ### The changed bits -/

/-- The number of sites around `v` whose bit differs. -/
def Sq_changed (v : Site d) (η η' : Site d → Option ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin d × Bool => occW η' (nbr v f) ≠ occW η (nbr v f)).card

lemma Sq_exc_dom (η : Site d → Option ℕ) (ξ : Sq_Xi d) (v : Site d) (e : Fin d × Bool) (i : ℕ)
    (hη : HeldState v η) (h0 : Sq_hit ξ v e 0) (hi : Sq_hit ξ (nbr v e) (Sq_back e) i)
    (l : List (Site d)) (hl : Sq_weak η ξ v l) :
    (Sq_changed v η (runFrom η ξ (v :: l)).1 : ℕ∞)
      ≤ RK nbr (δ₀ d) (Sq_env (nbr v e) (Sq_cut (nbr v e) i (Sq_shift v ξ))) := by
  set x := nbr v e with hx
  set κ := Sq_env x (Sq_cut x i (Sq_shift v ξ)) with hκ
  have key : ∀ f : Fin d × Bool,
      occW (runFrom η ξ (v :: l)).1 (nbr v f) ≠ occW η (nbr v f) →
        nbr v f - x ∈ VisitedK nbr (δ₀ d) κ := by
    intro f hf
    by_cases hfx : nbr v f = x
    · refine Sq_env_visited _ x [] (fun k hk => absurd hk (by simp)) (nbr v f) ?_
      simp [Sq_walk, hfx, actives]
    · have hfv : nbr v f ≠ v := Sq_nbr_ne v f
      have hstart : (runFrom η ξ [v]).1 (nbr v f) = η (nbr v f) := by
        have hr : (runFrom η ξ [v]).1 = useK nbr v (some e) true η := by
          simp [runFrom, toppleK, h0.1, h0.2]
        rw [hr, Sq_use_some, ite_eq_right hfv, ite_eq_right (fun h => hfx h.2)]
      obtain ⟨k, hk, hpos⟩ : ∃ k ≤ l.length,
          0 < actives ((runFrom η ξ (v :: l.take k)).1 (nbr v f)) := by
        by_contra hcon
        have h := (Sq_runs η ξ v e i hη h0 hi l hl).2.2.2.2 (nbr v f) hfv fun k hk => by
          by_contra h
          exact hcon ⟨k, hk, Nat.pos_of_ne_zero h⟩
        apply hf
        unfold occW
        rw [h, hstart]
      have hlk : Sq_weak η ξ v (l.take k) := by
        intro j hj
        have hj' : j < l.length := lt_of_lt_of_le hj (by simp)
        have hjk : j ≤ k := by
          rw [List.length_take] at hj
          omega
        rw [List.getElem_take, List.take_take, min_eq_left hjk]
        exact hl j hj'
      have h := Sq_runs η ξ v e i hη h0 hi (l.take k) hlk
      refine Sq_env_visited _ x (l.take k) h.2.2.2.1 (nbr v f) ?_
      rw [Sq_rank_pos] at hpos ⊢
      exact le_trans hpos (h.2.2.1.1 _ hfv)
  unfold RK Sq_changed
  have hinj : Function.Injective fun f : Fin d × Bool => nbr v f - x :=
    fun a b h => Sq_nbr_inj (sub_left_injective h)
  rw [← Finset.card_image_of_injective _ hinj, ← Set.encard_coe_eq_coe_finsetCard]
  refine Set.encard_le_encard fun z hz => ?_
  rw [Finset.coe_image] at hz
  obtain ⟨f, hf, rfl⟩ := hz
  exact key f (by simpa using hf)

/-! ### Measurability -/

lemma Sq_meas_visited (z : Site d) :
    MeasurableSet {κ : KEnv d | z ∈ VisitedK nbr (δ₀ d) κ} := by
  have h : {κ : KEnv d | z ∈ VisitedK nbr (δ₀ d) κ}
      = ⋃ l : List (Site d),
          (⋂ (k : ℕ) (hk : k < l.length),
              {κ | 0 < actives ((runListK nbr (δ₀ d) κ (l.take k)).1 l[k])})
            ∩ {κ | 0 < actives ((runListK nbr (δ₀ d) κ l).1 z)} := by
    ext κ
    simp only [VisitedK, LegalK, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter]
  rw [h]
  refine MeasurableSet.iUnion fun l => (MeasurableSet.iInter fun k => MeasurableSet.iInter
    fun hk => ?_).inter ?_
  · exact ReleaseLaw.measurableSet_run (l.take k) l[k] fun c => 0 < actives c
  · exact ReleaseLaw.measurableSet_run l z fun c => 0 < actives c

lemma Sq_meas_RK :
    Measurable fun κ : KEnv d => ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) := by
  have h : (fun κ : KEnv d => ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞))
      = fun κ => ∑' z : Site d,
          Set.indicator {κ : KEnv d | z ∈ VisitedK nbr (δ₀ d) κ} (fun _ => (1 : ℝ≥0∞)) κ := by
    funext κ
    rw [RK, ← ENNReal.tsum_set_one, tsum_subtype (VisitedK nbr (δ₀ d) κ) fun _ => (1 : ℝ≥0∞)]
    rfl
  rw [h]
  exact Measurable.tsum fun z => measurable_const.indicator (Sq_meas_visited z)

lemma Sq_meas_env (x : Site d) : Measurable fun ξ : Sq_Xi d => Sq_env x ξ := by
  unfold Sq_env
  fun_prop

lemma Sq_meas_shift (v : Site d) : Measurable fun ξ : Sq_Xi d => Sq_shift v ξ := by
  unfold Sq_shift
  fun_prop

lemma Sq_meas_cut (x : Site d) (i : ℕ) : Measurable fun ξ : Sq_Xi d => Sq_cut x i ξ := by
  have h1 : Measurable fun ξ : Sq_Xi d => (Sq_cut x i ξ).1 := by
    refine measurable_pi_iff.2 fun y => measurable_pi_iff.2 fun j => ?_
    simp only [Sq_cut]
    split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply y).comp measurable_fst)
  have h2 : Measurable fun ξ : Sq_Xi d => (Sq_cut x i ξ).2 := by
    refine measurable_pi_iff.2 fun y => measurable_pi_iff.2 fun j => ?_
    simp only [Sq_cut]
    split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply y).comp measurable_snd)
  exact h1.prodMk h2

/-! ### One instruction which the rest does not read -/

/-- Replace the `j`-th entry of the stack at `y`. -/
def Sq_set {α : Type*} (s : Site d → ℕ → α) (y : Site d) (j : ℕ) (a : α) : Site d → ℕ → α :=
  Function.update s y (Function.update (s y) j a)

lemma Sq_resample {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (y : Site d) (j : ℕ) (A : Set α) (hA : MeasurableSet A) (H : (Site d → ℕ → α) → ℝ≥0∞)
    (hH : Measurable H) (hinv : ∀ s a, H (Sq_set s y j a) = H s) :
    ∫⁻ s, Set.indicator {s : Site d → ℕ → α | s y j ∈ A} H s
        ∂(Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => μ)
      = μ A * ∫⁻ s, H s ∂(Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => μ) := by
  set ν := Measure.infinitePi fun _ : ℕ => μ with hν
  set S := Measure.infinitePi fun _ : Site d => ν with hS
  have outer : ∀ f : (Site d → ℕ → α) → ℝ≥0∞, Measurable f →
      ∫⁻ s, f s ∂S = ∫⁻ s, ∫⁻ t, f (Function.update s y t) ∂ν ∂S := by
    intro f hf
    have h := ReleaseLaw.measurePreserving_update_infinitePi (fun _ : Site d => ν) y
    rw [← hS] at h
    conv_lhs => rw [← h.map_eq]
    rw [lintegral_map hf h.measurable, lintegral_prod _ (by fun_prop)]
  have inner : ∀ g : (ℕ → α) → ℝ≥0∞, Measurable g →
      ∫⁻ t, g t ∂ν = ∫⁻ t, ∫⁻ a, g (Function.update t j a) ∂μ ∂ν := by
    intro g hg
    have h := ReleaseLaw.measurePreserving_update_infinitePi (fun _ : ℕ => μ) j
    rw [← hν] at h
    conv_lhs => rw [← h.map_eq]
    rw [lintegral_map hg h.measurable, lintegral_prod _ (by fun_prop)]
  set f := Set.indicator {s : Site d → ℕ → α | s y j ∈ A} H with hf
  have hfm : Measurable f := by
    refine hH.indicator ?_
    exact ((measurable_pi_apply j).comp (measurable_pi_apply y)) hA
  have step : ∀ s : Site d → ℕ → α,
      ∫⁻ t, f (Function.update s y t) ∂ν = μ A * ∫⁻ t, H (Function.update s y t) ∂ν := by
    intro s
    have hu : Measurable fun t : ℕ → α => Function.update s y t := measurable_update s
    rw [inner (fun t => f (Function.update s y t)) (hfm.comp hu),
      ← lintegral_const_mul _ (show Measurable fun t => H (Function.update s y t) from hH.comp hu)]
    refine lintegral_congr fun t => ?_
    have e : ∀ a, f (Function.update s y (Function.update t j a))
        = A.indicator (fun _ => H (Function.update s y t)) a := by
      intro a
      have h1 : Function.update s y (Function.update t j a)
          = Sq_set (Function.update s y t) y j a := by
        rw [Sq_set, Function.update_self, Function.update_idem]
      have h2 : Function.update s y (Function.update t j a) y j = a := by simp
      by_cases ha : a ∈ A
      · have hm : Function.update s y (Function.update t j a)
            ∈ {s : Site d → ℕ → α | s y j ∈ A} := by
          rw [Set.mem_ofPred_eq, h2]
          exact ha
        rw [hf, Set.indicator_of_mem hm, Set.indicator_of_mem ha, h1, hinv]
      · have hm : Function.update s y (Function.update t j a)
            ∉ {s : Site d → ℕ → α | s y j ∈ A} := by
          rw [Set.mem_ofPred_eq, h2]
          exact ha
        rw [hf, Set.indicator_of_notMem hm, Set.indicator_of_notMem ha]
    simp only [e]
    rw [lintegral_indicator_const hA, mul_comm]
  have hHu : Measurable fun q : (Site d → ℕ → α) × (ℕ → α) => H (Function.update q.1 y q.2) :=
    hH.comp measurable_update'
  rw [outer f hfm, lintegral_congr step,
    lintegral_const_mul _ (Measurable.lintegral_prod_right' hHu), ← outer H hH]

/-- The same for one instruction and one bit together. -/
lemma Sq_resample2 (lam p : ℝ) [IsProbabilityMeasure (instrLaw d lam)] (y : Site d) (j : ℕ)
    (A : Set (Instr d)) (B : Set Bool) (hA : MeasurableSet A) (H : Sq_Xi d → ℝ≥0∞)
    (hH : Measurable H) (h1 : ∀ (ξ : Sq_Xi d) a, H (Sq_set ξ.1 y j a, ξ.2) = H ξ)
    (h2 : ∀ (ξ : Sq_Xi d) b, H (ξ.1, Sq_set ξ.2 y j b) = H ξ) :
    ∫⁻ ξ, Set.indicator {ξ : Sq_Xi d | ξ.1 y j ∈ A ∧ ξ.2 y j ∈ B} H ξ ∂stackLaw d lam p
      = instrLaw d lam A * coin01 p B * ∫⁻ ξ, H ξ ∂stackLaw d lam p := by
  unfold stackLaw
  set S := Measure.infinitePi fun _ : Site d =>
    Measure.infinitePi fun _ : ℕ => instrLaw d lam with hS
  set Q := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p with hQ
  set f := Set.indicator {ξ : Sq_Xi d | ξ.1 y j ∈ A ∧ ξ.2 y j ∈ B} H with hf
  have hfm : Measurable f := by
    refine hH.indicator ?_
    exact (((measurable_pi_apply j).comp ((measurable_pi_apply y).comp measurable_fst)) hA).inter
      (((measurable_pi_apply j).comp ((measurable_pi_apply y).comp measurable_snd))
        (MeasurableSet.of_discrete (s := B)))
  have hG : Measurable fun s => ∫⁻ b, H (s, b) ∂Q := Measurable.lintegral_prod_right' hH
  have step : ∀ s : Site d → ℕ → Instr d, ∫⁻ b, f (s, b) ∂Q
      = coin01 p B * Set.indicator {s : Site d → ℕ → Instr d | s y j ∈ A}
          (fun s => ∫⁻ b, H (s, b) ∂Q) s := by
    intro s
    by_cases hs : s y j ∈ A
    · have e : ∀ b : Site d → ℕ → Bool, f (s, b)
          = Set.indicator {b : Site d → ℕ → Bool | b y j ∈ B} (fun b => H (s, b)) b := by
        intro b
        by_cases hb : b y j ∈ B
        · rw [hf, Set.indicator_of_mem (show (s, b) ∈ {ξ : Sq_Xi d | ξ.1 y j ∈ A ∧ ξ.2 y j ∈ B}
            from ⟨hs, hb⟩), Set.indicator_of_mem (show b ∈ {b : Site d → ℕ → Bool | b y j ∈ B}
            from hb)]
        · rw [hf, Set.indicator_of_notMem (show (s, b) ∉ {ξ : Sq_Xi d | ξ.1 y j ∈ A ∧ ξ.2 y j ∈ B}
            from fun h => hb h.2), Set.indicator_of_notMem
            (show b ∉ {b : Site d → ℕ → Bool | b y j ∈ B} from hb)]
      simp only [e]
      rw [Set.indicator_of_mem (show s ∈ {s : Site d → ℕ → Instr d | s y j ∈ A} from hs), hQ]
      exact Sq_resample (coin01 p) y j B MeasurableSet.of_discrete (fun b => H (s, b))
        (hH.comp measurable_prodMk_left) fun b c => h2 (s, b) c
    · have e : ∀ b : Site d → ℕ → Bool, f (s, b) = 0 := by
        intro b
        rw [hf]
        exact Set.indicator_of_notMem (fun h => hs h.1) _
      simp only [e, lintegral_zero]
      rw [Set.indicator_of_notMem (show s ∉ {s : Site d → ℕ → Instr d | s y j ∈ A} from hs),
        mul_zero]
  rw [lintegral_prod _ hfm.aemeasurable, lintegral_congr step]
  have hGi : Measurable (Set.indicator {s : Site d → ℕ → Instr d | s y j ∈ A}
      (fun s => ∫⁻ b, H (s, b) ∂Q)) :=
    hG.indicator (((measurable_pi_apply j).comp (measurable_pi_apply y)) hA)
  rw [lintegral_const_mul _ hGi, hS,
    Sq_resample (instrLaw d lam) y j A hA (fun s => ∫⁻ b, H (s, b) ∂Q) hG
      (fun s a => lintegral_congr fun b => h1 (s, b) a), ← hS,
    lintegral_prod _ hH.aemeasurable]
  ring

/-! ### The walk on the changed stacks -/

/-- A sleep does not read its bit. -/
lemma Sq_run_congr (κ κ' : KEnv d) (ha : κ.1.1 = κ'.1.1) (hi : ∀ z j, κ.1.2 z j = κ'.1.2 z j)
    (hb : ∀ z j, κ.1.2 z j ≠ none → κ.2 z j = κ'.2 z j) (l : List (Site d)) :
    runListK nbr (δ₀ d) κ l = runListK nbr (δ₀ d) κ' l := by
  have hstep : ∀ s x, toppleK nbr κ s x = toppleK nbr κ' s x := by
    intro s x
    unfold toppleK
    rw [← hi]
    rcases h : κ.1.2 x (s.2 x) with _ | f
    · rfl
    · rw [hb x (s.2 x) (by rw [h]; exact Option.some_ne_none f)]
  unfold runListK
  rw [ha, funext fun s => funext fun x => hstep s x]

lemma Sq_RK_congr (κ κ' : KEnv d) (ha : κ.1.1 = κ'.1.1) (hi : ∀ z j, κ.1.2 z j = κ'.1.2 z j)
    (hb : ∀ z j, κ.1.2 z j ≠ none → κ.2 z j = κ'.2 z j) :
    RK nbr (δ₀ d) κ = RK nbr (δ₀ d) κ' := by
  have h := Sq_run_congr κ κ' ha hi hb
  unfold RK VisitedK LegalK
  simp only [h]

/-- The cut at a sleep changes nothing. -/
lemma Sq_RK_cut (x y : Site d) (i : ℕ) (ξ : Sq_Xi d) (h : ξ.1 y i = none) :
    RK nbr (δ₀ d) (Sq_env x (Sq_cut y i ξ)) = RK nbr (δ₀ d) (Sq_env x ξ) := by
  have h1 : ∀ z j, (Sq_cut y i ξ).1 z j = ξ.1 z j := by
    intro z j
    simp only [Sq_cut]
    split_ifs with hc
    · rw [hc.1, hc.2, h]
    · rfl
  refine Sq_RK_congr _ _ rfl (fun z j => h1 _ _) fun z j hne => ?_
  have hne' : (Sq_cut y i ξ).1 (z + x) j ≠ none := hne
  change (Sq_cut y i ξ).2 (z + x) j = ξ.2 (z + x) j
  simp only [Sq_cut] at hne' ⊢
  split_ifs at hne' ⊢ with hc
  · exact absurd rfl hne'
  · rfl

/-! ### Reindexing the stacks -/

/-- Dropping the first entry at `v` and translating by `x` preserves independent stacks. -/
lemma Sq_move {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (v x : Site d) :
    MeasurePreserving
      (fun s : Site d → ℕ → α => fun z j => s (z + x) (if z + x = v then j + 1 else j))
      (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => μ)
      (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => μ) := by
  set ν := Measure.infinitePi fun _ : ℕ => μ with hν
  have hg : ∀ y : Site d, MeasurePreserving
      (fun t : ℕ → α => fun j => t (if y = v then j + 1 else j)) ν ν := by
    intro y
    refine ⟨by fun_prop, ArwStacks.infinitePi_comp_inj μ
      (fun j => if y = v then j + 1 else j) fun a b h => ?_⟩
    simp only at h
    split_ifs at h <;> omega
  have h1 : MeasurePreserving
      (fun s : Site d → ℕ → α => fun y j => s y (if y = v then j + 1 else j))
      (Measure.infinitePi fun _ : Site d => ν) (Measure.infinitePi fun _ : Site d => ν) := by
    refine ⟨by fun_prop, ?_⟩
    have h := Measure.infinitePi_map_pi (μ := fun _ : Site d => ν)
      (f := fun y (t : ℕ → α) => fun j => t (if y = v then j + 1 else j))
      (fun y => (hg y).measurable)
    rw [h]
    exact congrArg _ (funext fun y => (hg y).map_eq)
  have h2 : MeasurePreserving (fun s : Site d → ℕ → α => fun z => s (z + x))
      (Measure.infinitePi fun _ : Site d => ν) (Measure.infinitePi fun _ : Site d => ν) :=
    ⟨by fun_prop, ArwStacks.infinitePi_comp_inj ν (fun z : Site d => z + x) (add_left_injective x)⟩
  exact h2.comp h1

/-- The walk of `Sq_env x (Sq_shift v ξ)` is a walk with all sleepers present. -/
lemma Sq_law (lam p : ℝ) (hd : 0 < d) (hlam : 0 < lam) (v x : Site d)
    (g : KEnv d → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ξ, g (Sq_env x (Sq_shift v ξ)) ∂stackLaw d lam p = ∫⁻ κ, g κ ∂lawK d lam 1 p := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set S := Measure.infinitePi fun _ : Site d =>
    Measure.infinitePi fun _ : ℕ => instrLaw d lam with hS
  set Q := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p with hQ
  have hT : MeasurePreserving (fun ξ : Sq_Xi d => (Sq_env x (Sq_shift v ξ)).1.2 |> fun a =>
      (a, (Sq_env x (Sq_shift v ξ)).2)) (S.prod Q) (S.prod Q) :=
    (Sq_move (instrLaw d lam) v x).prod (Sq_move (coin01 p) v x)
  have hcoin : coin (1 : ℝ) = Measure.dirac true := by simp [coin]
  have hb : (Measure.infinitePi fun _ : Site d => coin (1 : ℝ))
      = Measure.dirac fun _ => true := by
    rw [hcoin]
    exact Measure.infinitePi_dirac _
  have hmap : Measurable fun ξ : Sq_Xi d => (((fun _ => true, ξ.1), ξ.2) : KEnv d) := by
    fun_prop
  have hlaw : lawK d lam 1 p
      = (S.prod Q).map fun ξ : Sq_Xi d => (((fun _ => true, ξ.1), ξ.2) : KEnv d) := by
    change ((Measure.infinitePi fun _ : Site d => coin (1 : ℝ)).prod S).prod Q = _
    rw [hb, Measure.dirac_prod]
    conv_lhs => enter [2]; rw [← Measure.map_id (μ := Q)]
    rw [Measure.map_prod_map _ _ measurable_prodMk_left measurable_id]
    rfl
  have hst : stackLaw d lam p = S.prod Q := rfl
  rw [hst, hlaw, lintegral_map hg hmap]
  exact hT.lintegral_comp (hg.comp hmap)

/-! ### The moments -/

/-- At most one of the first `n` instructions at `x` is a jump. -/
def Sq_few (ξ : Sq_Xi d) (x : Site d) (n : ℕ) : Prop :=
  ∀ j < n, ∀ k < n, ξ.1 x j ≠ none → ξ.1 x k ≠ none → j = k

lemma Sq_meas_few (x : Site d) (n : ℕ) : MeasurableSet {ξ : Sq_Xi d | Sq_few ξ x n} := by
  have h : {ξ : Sq_Xi d | Sq_few ξ x n} = ⋂ j ∈ Finset.range n, ⋂ k ∈ Finset.range n,
      (({ξ : Sq_Xi d | ξ.1 x j ∈ ({none}ᶜ : Set (Instr d))}
        ∩ {ξ : Sq_Xi d | ξ.1 x k ∈ ({none}ᶜ : Set (Instr d))})ᶜ
        ∪ {_ξ | j = k}) := by
    ext ξ
    simp only [Sq_few, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_union,
      Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_singleton_iff, not_and_or, not_not]
    refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun k =>
      forall_congr' fun _ => ?_
    tauto
  rw [h]
  refine MeasurableSet.biInter (Finset.range n).countable_toSet fun j _ =>
    MeasurableSet.biInter (Finset.range n).countable_toSet fun k _ => ?_
  exact ((Sq_meas_instr x j _).inter (Sq_meas_instr x k _)).compl.union (MeasurableSet.const _)

/-- The probability that the instructions in `t` are all sleeps. -/
lemma Sq_allSleep (lam p : ℝ) [IsProbabilityMeasure (instrLaw d lam)] (x : Site d)
    (t : Finset ℕ) :
    stackLaw d lam p {ξ | ∀ j ∈ t, ξ.1 x j = none} = ENNReal.ofReal (sOf lam) ^ t.card := by
  have h := Sq_cyl2 d lam p {x} (fun _ => t) (fun _ _ => {none}) fun _ _ => Set.univ
  have e : {ξ : Sq_Xi d | ∀ j ∈ t, ξ.1 x j = none}
      = {ξ | ∀ z ∈ ({x} : Finset (Site d)), ∀ j ∈ t,
          ξ.1 z j ∈ ({none} : Set (Instr d)) ∧ ξ.2 z j ∈ Set.univ} := by
    ext ξ
    simp
  rw [e, h]
  simp only [Sq_instr_none, Sq_coin_univ, mul_one, Finset.prod_const,
      Finset.card_singleton, pow_one]

lemma Sq_few_le (lam p : ℝ) [IsProbabilityMeasure (instrLaw d lam)] (x : Site d) (n : ℕ) :
    stackLaw d lam p {ξ | Sq_few ξ x n} ≤ 2 * ENNReal.ofReal (sOf lam) ^ (n / 2) := by
  have hsub : {ξ : Sq_Xi d | Sq_few ξ x n}
      ⊆ {ξ | ∀ j ∈ Finset.range (n / 2), ξ.1 x j = none}
        ∪ {ξ | ∀ j ∈ Finset.Ico (n / 2) (n / 2 + n / 2), ξ.1 x j = none} := by
    intro ξ h
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_forall] at hc
    obtain ⟨⟨j, hj, hj'⟩, ⟨k, hk, hk'⟩⟩ := hc
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Ico] at hk
    have := h j (by omega) k (by omega) hj' hk'
    omega
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Sq_allSleep, Sq_allSleep, Finset.card_range, Nat.card_Ico, two_mul,
    Nat.add_sub_cancel_left]

/-- The number of sleeps at `x` before the second jump. -/
noncomputable def Sq_M (ξ : Sq_Xi d) (x : Site d) : ℝ≥0∞ :=
  ∑' i : ℕ, Set.indicator {ξ : Sq_Xi d | ξ.1 x i = none ∧ Sq_few ξ x i} (fun _ => 1) ξ

/-- A bound for the second moment of `Sq_M`. -/
noncomputable def Sq_B (lam : ℝ) : ℝ≥0∞ :=
  2 * (1 + (1 - ENNReal.ofReal (Real.sqrt (Real.sqrt (sOf lam))))⁻¹) ^ 2

lemma Sq_B_ne_top (lam : ℝ) (hlam : 0 < lam) : Sq_B lam ≠ ∞ := by
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  have hq : ENNReal.ofReal (Real.sqrt (Real.sqrt (sOf lam))) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    have h1 : Real.sqrt (sOf lam) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      simpa using hs1
    rw [Real.sqrt_lt' one_pos]
    simpa using h1
  have h : (1 - ENNReal.ofReal (Real.sqrt (Real.sqrt (sOf lam))))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq).ne'
  unfold Sq_B
  exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨by simp, h⟩))

lemma Sq_M_sq (lam p : ℝ) (hlam : 0 < lam) [IsProbabilityMeasure (instrLaw d lam)]
    (x : Site d) :
    ∫⁻ ξ, Sq_M ξ x ^ 2 ∂stackLaw d lam p ≤ Sq_B lam := by
  set q := ENNReal.ofReal (Real.sqrt (Real.sqrt (sOf lam))) with hq
  have hs0 := Sq_sOf_nonneg lam hlam
  have hs1 : sOf lam ≤ 1 := by
    unfold sOf
    rw [div_le_one (by linarith)]
    linarith
  have hq1 : q ≤ 1 := by
    rw [hq, ENNReal.ofReal_le_one]
    have h1 : Real.sqrt (sOf lam) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hs1
    simpa using Real.sqrt_le_sqrt h1
  have hq4 : ENNReal.ofReal (sOf lam) = q ^ 4 := by
    rw [hq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    congr 1
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hs0]
  set E : ℕ → Set (Sq_Xi d) := fun i => {ξ | ξ.1 x i = none ∧ Sq_few ξ x i} with hE
  have hEm : ∀ i, MeasurableSet (E i) := fun i =>
    (Sq_meas_instr x i {none}).inter (Sq_meas_few x i)
  have hpair : ∀ i k, stackLaw d lam p (E i ∩ E k) ≤ 2 * (q ^ (i - 1) * q ^ (k - 1)) := by
    intro i k
    have h1 : E i ∩ E k ⊆ {ξ | Sq_few ξ x (max i k)} := by
      intro ξ h
      rcases le_total i k with hik | hik
      · rw [max_eq_right hik]
        exact h.2.2
      · rw [max_eq_left hik]
        exact h.1.2
    refine (measure_mono h1).trans ((Sq_few_le lam p x _).trans ?_)
    rw [hq4, ← pow_mul, ← pow_add]
    refine mul_le_mul_right (pow_le_pow_of_le_one zero_le hq1 ?_) _
    omega
  have hser : ∑' i : ℕ, q ^ (i - 1) = 1 + (1 - q)⁻¹ := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp [ENNReal.tsum_geometric]
  have e : ∀ ξ : Sq_Xi d, Sq_M ξ x ^ 2
      = ∑' i : ℕ, ∑' k : ℕ, (E i ∩ E k).indicator (fun _ => (1 : ℝ≥0∞)) ξ := by
    intro ξ
    rw [sq, Sq_M, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun i => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← Set.inter_indicator_mul]
    simp only [mul_one]
    rfl
  have hm : ∀ i k, Measurable ((E i ∩ E k).indicator fun _ => (1 : ℝ≥0∞)) := fun i k =>
    measurable_const.indicator ((hEm i).inter (hEm k))
  simp only [e]
  rw [lintegral_tsum fun i => (Measurable.tsum fun k => hm i k).aemeasurable]
  have h2 : ∀ i, ∫⁻ ξ, ∑' k : ℕ, (E i ∩ E k).indicator (fun _ => (1 : ℝ≥0∞)) ξ
      ∂stackLaw d lam p ≤ 2 * (q ^ (i - 1) * (1 + (1 - q)⁻¹)) := by
    intro i
    rw [lintegral_tsum fun k => (hm i k).aemeasurable, ← hser, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [lintegral_indicator_const ((hEm i).inter (hEm k)), one_mul]
    exact hpair i k
  refine (ENNReal.tsum_le_tsum h2).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hser, Sq_B, ← hq, sq]

/-- The walk which bounds the excursion through `v + e`, with the cut at `i`. -/
noncomputable def Sq_K (v : Site d) (e : Fin d × Bool) (i : ℕ) (ξ : Sq_Xi d) : ℝ≥0∞ :=
  ((RK nbr (δ₀ d) (Sq_env (nbr v e) (Sq_cut (nbr v e) i (Sq_shift v ξ))) : ℕ∞) : ℝ≥0∞)

/-- The walks of the excursion, summed over the two-step returns. -/
noncomputable def Sq_G (v : Site d) (ξ : Sq_Xi d) : ℝ≥0∞ :=
  ∑ e : Fin d × Bool, ∑' i : ℕ,
    Set.indicator {ξ : Sq_Xi d | Sq_hit ξ v e 0 ∧ Sq_hit ξ (nbr v e) (Sq_back e) i ∧
      Sq_few ξ (nbr v e) i} (Sq_K v e i) ξ

lemma Sq_meas_K (v : Site d) (e : Fin d × Bool) (i : ℕ) : Measurable (Sq_K v e i) :=
  Sq_meas_RK.comp ((Sq_meas_env _).comp ((Sq_meas_cut _ _).comp (Sq_meas_shift _)))

lemma Sq_meas_G (v : Site d) : Measurable (Sq_G v) := by
  refine Finset.measurable_sum _ fun e _ => Measurable.tsum fun i => ?_
  exact (Sq_meas_K v e i).indicator
    ((Sq_meas_hit v e 0).inter ((Sq_meas_hit _ _ i).inter (Sq_meas_few _ i)))

lemma Sq_few_set (ξ : Sq_Xi d) (x y : Site d) (i j : ℕ) (a : Instr d)
    (h : x ≠ y ∨ i ≤ j) (b : Site d → ℕ → Bool) :
    Sq_few (Sq_set ξ.1 y j a, b) x i ↔ Sq_few ξ x i := by
  have e : ∀ k < i, Sq_set ξ.1 y j a x k = ξ.1 x k := by
    intro k hk
    unfold Sq_set
    rcases h with h | h
    · rw [Function.update_of_ne h]
    · by_cases hxy : x = y
      · subst hxy
        rw [Function.update_self, Function.update_of_ne (by omega)]
      · rw [Function.update_of_ne hxy]
  unfold Sq_few
  refine forall_congr' fun k => forall_congr' fun hk => forall_congr' fun k' =>
    forall_congr' fun hk' => ?_
  change (Sq_set ξ.1 y j a x k ≠ none → Sq_set ξ.1 y j a x k' ≠ none → k = k') ↔ _
  rw [e k hk, e k' hk']

/-- The cut and shifted stacks do not read the first entry of `v` nor the `i`-th of `x`. -/
lemma Sq_cut_set {α : Type*} (s : Site d → ℕ → α) (v x y : Site d) (i m : ℕ) (a c : α)
    (hy : (y = v ∧ m = 0) ∨ (y = x ∧ m = i)) (hxv : x ≠ v) :
    (fun z j => if z = x ∧ j = i then c
        else Sq_set s y m a z (if z = v then j + 1 else j))
      = fun z j => if z = x ∧ j = i then c else s z (if z = v then j + 1 else j) := by
  funext z j
  by_cases h : z = x ∧ j = i
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    unfold Sq_set
    by_cases hzy : z = y
    · rw [hzy, Function.update_self, Function.update_of_ne]
      rcases hy with ⟨hyv, hm⟩ | ⟨hyx, hm⟩
      · rw [ite_eq_left hyv, hm]
        omega
      · rw [ite_eq_right (hyx ▸ hxv), hm]
        exact fun hj => h ⟨hzy.trans hyx, hj⟩
    · rw [Function.update_of_ne hzy]

lemma Sq_exc_int (hW : WalkFiniteGoal) (lam : ℝ) (hlam : 0 < lam) (p : ℝ) (hp0 : 0 < p)
    (hp8 : p < 1 / 8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (v : Site d), 0 < d →
      ∫⁻ ξ, Sq_G v ξ ∂stackLaw d lam p ≤ ENNReal.ofReal (C * tauOf d) := by
  obtain ⟨CW, hCW⟩ := hW lam hlam p hp0 hp8 2
  have hs0 : 0 < sOf lam := by
    unfold sOf
    positivity
  set s := ENNReal.ofReal (sOf lam) with hs
  have hsne : s ≠ 0 := (ENNReal.ofReal_pos.2 hs0).ne'
  have hsinv : s⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hsne
  set B := Sq_B lam + ENNReal.ofReal CW with hB
  have hBne : s⁻¹ * B ≠ ∞ :=
    ENNReal.mul_ne_top hsinv (ENNReal.add_ne_top.2 ⟨Sq_B_ne_top lam hlam, ENNReal.ofReal_ne_top⟩)
  refine ⟨(s⁻¹ * B).toReal, ENNReal.toReal_nonneg, fun d v hd => ?_⟩
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  set c := ENNReal.ofReal (uOf lam * tauOf d) * ENNReal.ofReal p with hc
  -- one return
  have hterm : ∀ (e : Fin d × Bool),
      ∑' i : ℕ, ∫⁻ ξ, Set.indicator {ξ : Sq_Xi d | Sq_hit ξ v e 0 ∧
          Sq_hit ξ (nbr v e) (Sq_back e) i ∧ Sq_few ξ (nbr v e) i} (Sq_K v e i) ξ
        ∂stackLaw d lam p ≤ c * c * (s⁻¹ * B) := by
    intro e
    set x := nbr v e with hx
    have hxv : x ≠ v := Sq_nbr_ne v e
    set H : ℕ → Sq_Xi d → ℝ≥0∞ := fun i =>
      Set.indicator {ξ : Sq_Xi d | Sq_few ξ x i} (Sq_K v e i) with hH
    have hHm : ∀ i, Measurable (H i) := fun i => (Sq_meas_K v e i).indicator (Sq_meas_few x i)
    have hK1 : ∀ (i : ℕ) (ξ : Sq_Xi d) (y : Site d) (m : ℕ) (a : Instr d),
        ((y = v ∧ m = 0) ∨ (y = x ∧ m = i)) → Sq_K v e i (Sq_set ξ.1 y m a, ξ.2) = Sq_K v e i ξ := by
      intro i ξ y m a hy
      have h : Sq_cut x i (Sq_shift v (Sq_set ξ.1 y m a, ξ.2)) = Sq_cut x i (Sq_shift v ξ) :=
        Prod.ext (Sq_cut_set ξ.1 v x y i m a none hy hxv) rfl
      unfold Sq_K
      rw [← hx, h]
    have hK2 : ∀ (i : ℕ) (ξ : Sq_Xi d) (y : Site d) (m : ℕ) (b : Bool),
        ((y = v ∧ m = 0) ∨ (y = x ∧ m = i)) → Sq_K v e i (ξ.1, Sq_set ξ.2 y m b) = Sq_K v e i ξ := by
      intro i ξ y m b hy
      have h : Sq_cut x i (Sq_shift v (ξ.1, Sq_set ξ.2 y m b)) = Sq_cut x i (Sq_shift v ξ) :=
        Prod.ext rfl (Sq_cut_set ξ.2 v x y i m b false hy hxv)
      unfold Sq_K
      rw [← hx, h]
    have hH1 : ∀ (i : ℕ) (ξ : Sq_Xi d) (y : Site d) (m : ℕ) (a : Instr d),
        ((y = v ∧ m = 0) ∨ (y = x ∧ m = i)) → H i (Sq_set ξ.1 y m a, ξ.2) = H i ξ := by
      intro i ξ y m a hy
      have hfew : Sq_few (Sq_set ξ.1 y m a, ξ.2) x i ↔ Sq_few ξ x i := by
        refine Sq_few_set ξ x y i m a ?_ ξ.2
        rcases hy with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Or.inl hxv
        · exact Or.inr (le_refl _)
      by_cases h : Sq_few ξ x i
      · simp only [hH]
        rw [Set.indicator_of_mem (show _ ∈ {ξ : Sq_Xi d | Sq_few ξ x i} from hfew.2 h),
          Set.indicator_of_mem (show ξ ∈ {ξ : Sq_Xi d | Sq_few ξ x i} from h), hK1 i ξ y m a hy]
      · simp only [hH]
        rw [Set.indicator_of_notMem (show _ ∉ {ξ : Sq_Xi d | Sq_few ξ x i} from
            fun h' => h (hfew.1 h')),
          Set.indicator_of_notMem (show ξ ∉ {ξ : Sq_Xi d | Sq_few ξ x i} from h)]
    have hH2 : ∀ (i : ℕ) (ξ : Sq_Xi d) (y : Site d) (m : ℕ) (b : Bool),
        ((y = v ∧ m = 0) ∨ (y = x ∧ m = i)) → H i (ξ.1, Sq_set ξ.2 y m b) = H i ξ := by
      intro i ξ y m b hy
      by_cases h : Sq_few ξ x i
      · simp only [hH]
        rw [Set.indicator_of_mem (show (ξ.1, Sq_set ξ.2 y m b) ∈ {ξ : Sq_Xi d | Sq_few ξ x i}
            from h),
          Set.indicator_of_mem (show ξ ∈ {ξ : Sq_Xi d | Sq_few ξ x i} from h), hK2 i ξ y m b hy]
      · simp only [hH]
        rw [Set.indicator_of_notMem (show (ξ.1, Sq_set ξ.2 y m b) ∉ {ξ : Sq_Xi d | Sq_few ξ x i}
            from h),
          Set.indicator_of_notMem (show ξ ∉ {ξ : Sq_Xi d | Sq_few ξ x i} from h)]
    -- the two hits are independent of the rest
    have hi : ∀ i : ℕ, ∫⁻ ξ, Set.indicator {ξ : Sq_Xi d | Sq_hit ξ v e 0 ∧
          Sq_hit ξ x (Sq_back e) i ∧ Sq_few ξ x i} (Sq_K v e i) ξ ∂stackLaw d lam p
        = c * c * ∫⁻ ξ, H i ξ ∂stackLaw d lam p := by
      intro i
      set H' : Sq_Xi d → ℝ≥0∞ := Set.indicator
        {ξ : Sq_Xi d | ξ.1 x i ∈ ({some (Sq_back e)} : Set (Instr d)) ∧
          ξ.2 x i ∈ ({true} : Set Bool)} (H i) with hH'
      have hH'm : Measurable H' := (hHm i).indicator
        ((Sq_meas_instr x i _).inter
          (((measurable_pi_apply i).comp ((measurable_pi_apply x).comp measurable_snd))
            (MeasurableSet.of_discrete (s := ({true} : Set Bool)))))
      have e1 : Set.indicator {ξ : Sq_Xi d | Sq_hit ξ v e 0 ∧ Sq_hit ξ x (Sq_back e) i ∧
            Sq_few ξ x i} (Sq_K v e i)
          = Set.indicator {ξ : Sq_Xi d | ξ.1 v 0 ∈ ({some e} : Set (Instr d)) ∧
              ξ.2 v 0 ∈ ({true} : Set Bool)} H' := by
        rw [hH', hH]
        simp only [Set.indicator_indicator]
        congr 1
      have h1 : ∀ (ξ : Sq_Xi d) (a : Instr d), H' (Sq_set ξ.1 v 0 a, ξ.2) = H' ξ := by
        intro ξ a
        have hv : Sq_set ξ.1 v 0 a x i = ξ.1 x i := by
          unfold Sq_set
          rw [Function.update_of_ne hxv]
        have h := hH1 i ξ v 0 a (Or.inl ⟨rfl, rfl⟩)
        simp only [hH', Set.indicator_apply, Set.mem_ofPred_eq, hv, h]
      have h2 : ∀ (ξ : Sq_Xi d) (b : Bool), H' (ξ.1, Sq_set ξ.2 v 0 b) = H' ξ := by
        intro ξ b
        have hv : Sq_set ξ.2 v 0 b x i = ξ.2 x i := by
          unfold Sq_set
          rw [Function.update_of_ne hxv]
        have h := hH2 i ξ v 0 b (Or.inl ⟨rfl, rfl⟩)
        simp only [hH', Set.indicator_apply, Set.mem_ofPred_eq, hv, h]
      rw [e1, Sq_resample2 lam p v 0 {some e} {true} MeasurableSet.of_discrete H' hH'm h1 h2, hH',
        Sq_resample2 lam p x i {some (Sq_back e)} {true} MeasurableSet.of_discrete (H i) (hHm i)
          (fun ξ a => hH1 i ξ x i a (Or.inr ⟨rfl, rfl⟩))
          (fun ξ b => hH2 i ξ x i b (Or.inr ⟨rfl, rfl⟩)),
        Sq_instr_some d lam hlam, Sq_instr_some d lam hlam, Sq_coin_true p hp]
      simp only [hc]
      ring
    -- and so is the sleep at `i`
    have hsleep : ∀ i : ℕ, s * ∫⁻ ξ, H i ξ ∂stackLaw d lam p
        = ∫⁻ ξ, Set.indicator {ξ : Sq_Xi d | ξ.1 x i = none ∧ Sq_few ξ x i} (fun _ => 1) ξ
            * ((RK nbr (δ₀ d) (Sq_env x (Sq_shift v ξ)) : ℕ∞) : ℝ≥0∞) ∂stackLaw d lam p := by
      intro i
      have h := Sq_resample2 lam p x i {none} Set.univ MeasurableSet.of_discrete (H i) (hHm i)
        (fun ξ a => hH1 i ξ x i a (Or.inr ⟨rfl, rfl⟩))
        (fun ξ b => hH2 i ξ x i b (Or.inr ⟨rfl, rfl⟩))
      rw [Sq_instr_none, Sq_coin_univ, mul_one, ← hs] at h
      rw [← h]
      refine lintegral_congr fun ξ => ?_
      by_cases h1 : ξ.1 x i = none
      · have hmem : ξ ∈ {ξ : Sq_Xi d | ξ.1 x i ∈ ({none} : Set (Instr d)) ∧ ξ.2 x i ∈ Set.univ} :=
          ⟨h1, Set.mem_univ _⟩
        rw [Set.indicator_of_mem hmem]
        by_cases h2 : Sq_few ξ x i
        · have hcut : Sq_K v e i ξ
              = ((RK nbr (δ₀ d) (Sq_env x (Sq_shift v ξ)) : ℕ∞) : ℝ≥0∞) := by
            unfold Sq_K
            rw [← hx, Sq_RK_cut x x i (Sq_shift v ξ)]
            simp only [Sq_shift, ite_eq_right hxv]
            exact h1
          simp only [hH]
          rw [Set.indicator_of_mem (show ξ ∈ {ξ : Sq_Xi d | Sq_few ξ x i} from h2),
            Set.indicator_of_mem (show ξ ∈ {ξ : Sq_Xi d | ξ.1 x i = none ∧ Sq_few ξ x i} from
              ⟨h1, h2⟩), hcut, one_mul]
        · simp only [hH]
          rw [Set.indicator_of_notMem (show ξ ∉ {ξ : Sq_Xi d | Sq_few ξ x i} from h2),
            Set.indicator_of_notMem (show ξ ∉ {ξ : Sq_Xi d | ξ.1 x i = none ∧ Sq_few ξ x i} from
              fun h => h2 h.2), zero_mul]
      · rw [Set.indicator_of_notMem (show ξ ∉ {ξ : Sq_Xi d |
            ξ.1 x i ∈ ({none} : Set (Instr d)) ∧ ξ.2 x i ∈ Set.univ} from fun h => h1 h.1),
          Set.indicator_of_notMem (show ξ ∉ {ξ : Sq_Xi d | ξ.1 x i = none ∧ Sq_few ξ x i} from
            fun h => h1 h.1), zero_mul]
    -- the sum over `i`
    have hsum : s * ∑' i : ℕ, ∫⁻ ξ, H i ξ ∂stackLaw d lam p ≤ B := by
      set R : Sq_Xi d → ℝ≥0∞ := fun ξ =>
        ((RK nbr (δ₀ d) (Sq_env x (Sq_shift v ξ)) : ℕ∞) : ℝ≥0∞) with hR
      have hRm : Measurable R := Sq_meas_RK.comp ((Sq_meas_env _).comp (Sq_meas_shift _))
      have hMm : ∀ i : ℕ, Measurable (Set.indicator
          {ξ : Sq_Xi d | ξ.1 x i = none ∧ Sq_few ξ x i} fun _ => (1 : ℝ≥0∞)) := fun i =>
        measurable_const.indicator ((Sq_meas_instr x i {none}).inter (Sq_meas_few x i))
      rw [← ENNReal.tsum_mul_left]
      simp only [hsleep]
      rw [← lintegral_tsum fun i => ?_]
      · have h1 : ∀ ξ : Sq_Xi d, ∑' i : ℕ, Set.indicator
              {ξ : Sq_Xi d | ξ.1 x i = none ∧ Sq_few ξ x i} (fun _ => (1 : ℝ≥0∞)) ξ * R ξ
            ≤ Sq_M ξ x ^ 2 + R ξ ^ 2 := by
          intro ξ
          rw [ENNReal.tsum_mul_right, ← Sq_M]
          rcases le_total (Sq_M ξ x) (R ξ) with h | h
          · exact le_add_left (by rw [sq]; exact mul_le_mul_left h _)
          · exact le_add_right (by rw [sq]; exact mul_le_mul_right h _)
        have h2 : ∫⁻ ξ, R ξ ^ 2 ∂stackLaw d lam p ≤ ENNReal.ofReal CW := by
          have h := Sq_law lam p hd hlam v x
            (fun κ => ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) ^ 2) (Sq_meas_RK.pow_const 2)
          rw [hR]
          rw [h]
          exact (hCW d 1 hd ⟨zero_le_one, le_refl 1⟩).2
        refine (lintegral_mono h1).trans ?_
        rw [lintegral_add_right _ (hRm.pow_const 2), hB]
        exact add_le_add (Sq_M_sq lam p hlam x) h2
      · exact ((hMm i).mul hRm).aemeasurable
    calc ∑' i : ℕ, ∫⁻ ξ, Set.indicator {ξ : Sq_Xi d | Sq_hit ξ v e 0 ∧
              Sq_hit ξ x (Sq_back e) i ∧ Sq_few ξ x i} (Sq_K v e i) ξ ∂stackLaw d lam p
        = c * c * ∑' i : ℕ, ∫⁻ ξ, H i ξ ∂stackLaw d lam p := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr hi
      _ ≤ c * c * (s⁻¹ * B) := by
          refine mul_le_mul_right ?_ _
          calc ∑' i : ℕ, ∫⁻ ξ, H i ξ ∂stackLaw d lam p
              = s⁻¹ * (s * ∑' i : ℕ, ∫⁻ ξ, H i ξ ∂stackLaw d lam p) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hsne ENNReal.ofReal_ne_top, one_mul]
            _ ≤ s⁻¹ * B := mul_le_mul_right hsum _
  -- the sum over the directions
  have hG : ∫⁻ ξ, Sq_G v ξ ∂stackLaw d lam p
      ≤ ∑ _e : Fin d × Bool, c * c * (s⁻¹ * B) := by
    have hm : ∀ (e : Fin d × Bool) (i : ℕ), Measurable (Set.indicator
        {ξ : Sq_Xi d | Sq_hit ξ v e 0 ∧ Sq_hit ξ (nbr v e) (Sq_back e) i ∧
          Sq_few ξ (nbr v e) i} (Sq_K v e i)) := fun e i =>
      (Sq_meas_K v e i).indicator
        ((Sq_meas_hit v e 0).inter ((Sq_meas_hit _ _ i).inter (Sq_meas_few _ i)))
    unfold Sq_G
    rw [lintegral_finsetSum _ fun e _ => Measurable.tsum fun i => hm e i]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [lintegral_tsum fun i => (hm e i).aemeasurable]
    exact hterm e
  refine hG.trans ?_
  have hτ := Sq_tau_pos d hd
  have hu0 := (Sq_uOf_pos lam hlam).le
  have hcle : c ≤ ENNReal.ofReal (tauOf d) := by
    rw [hc, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu1 : uOf lam ≤ 1 := by
      unfold uOf
      linarith [Sq_sOf_nonneg lam hlam]
    have h1 : uOf lam * tauOf d ≤ tauOf d := by
      simpa using mul_le_mul_of_nonneg_right hu1 hτ.le
    calc uOf lam * tauOf d * p ≤ tauOf d * 1 := mul_le_mul h1 hp.2 hp.1 hτ.le
      _ = tauOf d := mul_one _
  have hcount : (Fintype.card (Fin d × Bool) : ℝ≥0∞) * ENNReal.ofReal (tauOf d) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    have : (d : ℝ) ≠ 0 := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, tauOf]
    push_cast
    field_simp
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (Fintype.card (Fin d × Bool) : ℝ≥0∞) * (c * c * (s⁻¹ * B))
      ≤ (Fintype.card (Fin d × Bool) : ℝ≥0∞)
          * (ENNReal.ofReal (tauOf d) * ENNReal.ofReal (tauOf d) * (s⁻¹ * B)) := by
        gcongr
    _ = ((Fintype.card (Fin d × Bool) : ℝ≥0∞) * ENNReal.ofReal (tauOf d))
          * (ENNReal.ofReal (tauOf d) * (s⁻¹ * B)) := by ring
    _ = ENNReal.ofReal ((s⁻¹ * B).toReal * tauOf d) := by
        rw [hcount, one_mul, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hBne, mul_comm]


end ArwHighDim.Seeded
