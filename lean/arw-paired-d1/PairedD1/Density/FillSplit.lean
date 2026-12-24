/-
`FillSplit` (l.139, l.308): the filling followed by the stabilization of `1_V` with the phases of
the filling is the stabilization.

All three runs are lists of single departures. A departure rule which stays true when the site holds
more particles has a least action principle: no legal list uses a site more often than a legal list
which ends in a stable state. The rules used are the filling (two particles), the phases (l.139),
and the phases shifted by the departures of the filling. A toppling is two departures.
-/
import PairedD1.Density.Statements
import ArwDensity.Conservation

open ArwMonotonicity ArwDensity ArwPoint
open scoped Classical

namespace ArwPaired

/-! ### Single departures -/

lemma FillSplit_snoc (ω : SStacks 1) (l : List (Site 1)) (b : Site 1) :
    mRun ω (l ++ [b]) = mStep ω.2 (mRun ω l) b := by
  simp [mRun, List.foldl_append]

lemma FillSplit_dep (ω : SStacks 1) (l : List (Site 1)) (x : Site 1) :
    (mRun ω l).2 x = l.count x := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [FillSplit_snoc, List.count_append, List.count_singleton]
    by_cases h : x = b
    · subst h
      simp [mStep, ih]
    · simp [mStep, Function.update_of_ne h, ih, Ne.symm h]

lemma FillSplit_mem_nbrs {x b : Site 1} {p : Fin 1 × Bool} (h : nbr b p = x) :
    b ∈ nbrs x := by
  refine Finset.mem_image.2 ⟨(p.1, !p.2), Finset.mem_univ _, ?_⟩
  subst h
  funext j
  obtain ⟨i, s⟩ := p
  by_cases hj : j = i
  · subst hj
    cases s <;> simp [nbr]
  · simp [nbr, Function.update_of_ne hj]

lemma FillSplit_arr_snoc (a : Site 1 → ℕ → Fin 1 × Bool) (l : List (Site 1))
    (b x : Site 1) (F : Finset (Site 1)) :
    arrivals a (fun y => (l ++ [b]).count y) F x
      = arrivals a (fun y => l.count y) F x
        + if b ∈ F then (if nbr b (a b (l.count b)) = x then 1 else 0) else 0 := by
  have h : ∀ y, ((Finset.range ((l ++ [b]).count y)).filter fun k => nbr y (a y k) = x).card
      = ((Finset.range (l.count y)).filter fun k => nbr y (a y k) = x).card
        + if y = b then (if nbr b (a b (l.count b)) = x then 1 else 0) else 0 := by
    intro y
    by_cases hy : y = b
    · subst hy
      rw [List.count_append, List.count_singleton_self, Finset.range_add_one, Finset.filter_insert,
        ite_eq_left rfl]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    · simp [Ne.symm hy, hy]
  simp only [arrivals, h, Finset.sum_add_distrib, Finset.sum_ite_eq']

lemma FillSplit_arr_mono (a : Site 1 → ℕ → Fin 1 × Bool) {u v : Site 1 → ℕ}
    (h : ∀ y, u y ≤ v y) (F : Finset (Site 1)) (x : Site 1) :
    arrivals a u F x ≤ arrivals a v F x :=
  Finset.sum_le_sum fun y _ => Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono (h y)))

/-- Every site of `l` is in `V` and the rule `P` of the site, particles and departures so far,
holds when its turn comes. -/
def FillSplit_Leg (P : Site 1 → ℕ → ℕ → Prop) (V : Finset (Site 1)) (ω : SStacks 1)
    (l : List (Site 1)) : Prop :=
  ∀ (k : ℕ) (hk : k < l.length), l[k] ∈ V ∧
    P l[k] ((mRun ω (l.take k)).1 l[k]) ((mRun ω (l.take k)).2 l[k])

lemma FillSplit_leg_nil (P : Site 1 → ℕ → ℕ → Prop) (V : Finset (Site 1))
    (ω : SStacks 1) : FillSplit_Leg P V ω [] := fun k hk => by simp at hk

lemma FillSplit_leg_snoc (P : Site 1 → ℕ → ℕ → Prop) (V : Finset (Site 1))
    (ω : SStacks 1) (l : List (Site 1)) (b : Site 1) :
    FillSplit_Leg P V ω (l ++ [b]) ↔
      FillSplit_Leg P V ω l ∧ b ∈ V ∧ P b ((mRun ω l).1 b) (l.count b) := by
  rw [← FillSplit_dep ω l b]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · have := h l.length (by simp)
      simpa using this
  · rintro ⟨h, hb⟩ k hk
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
      exact h k hk'
    · simpa using hb

lemma FillSplit_leg_congr {P Q : Site 1 → ℕ → ℕ → Prop} {V : Finset (Site 1)}
    (h : ∀ x ∈ V, ∀ i d, P x i d ↔ Q x i d) (ω : SStacks 1) (l : List (Site 1)) :
    FillSplit_Leg P V ω l ↔ FillSplit_Leg Q V ω l :=
  forall₂_congr fun _ _ => and_congr_right fun hb => h _ hb _ _

lemma FillSplit_length {V : Finset (Site 1)} {l : List (Site 1)} (hV : ∀ y ∈ l, y ∈ V)
    (B : Site 1 → ℕ) (hB : ∀ y, l.count y ≤ B y) : l.length ≤ ∑ y ∈ V, B y := by
  have h : ∑ y ∈ V, l.count y = l.length := by
    simpa using Multiset.sum_count_eq_card (s := V) (m := (l : Multiset (Site 1))) (by simpa using hV)
  rw [← h]
  exact Finset.sum_le_sum fun y _ => hB y

lemma FillSplit_mem {P : Site 1 → ℕ → ℕ → Prop} {V : Finset (Site 1)} {ω : SStacks 1}
    {l : List (Site 1)} (hl : FillSplit_Leg P V ω l) : ∀ y ∈ l, y ∈ V := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
  exact (hl k hk).1

/-- The count of the particles. -/
lemma FillSplit_balance {P : Site 1 → ℕ → ℕ → Prop} (hP : ∀ x i d, P x i d → 1 ≤ i)
    {V : Finset (Site 1)} {ω : SStacks 1} {l : List (Site 1)} (hl : FillSplit_Leg P V ω l)
    (x : Site 1) :
    (mRun ω l).1 x + l.count x = ω.1 x + arrivals ω.2 (fun y => l.count y) (nbrs x) x := by
  induction l using List.reverseRecOn generalizing x with
  | nil => simp [mRun, arrivals]
  | append_singleton l b ih =>
    rw [FillSplit_leg_snoc] at hl
    obtain ⟨h0, -, hb⟩ := hl
    have h1 := hP _ _ _ hb
    have ih := ih h0 x
    rw [FillSplit_snoc, FillSplit_arr_snoc, List.count_append, List.count_singleton]
    simp only [mStep, FillSplit_dep]
    have hne : nbr b (ω.2 b (l.count b)) ≠ b := nbr_ne b _
    by_cases hx : x = nbr b (ω.2 b (l.count b))
    · have hm : b ∈ nbrs x := FillSplit_mem_nbrs hx.symm
      have hxb : x ≠ b := hx ▸ hne
      rw [ite_eq_left hm, ite_eq_left hx.symm, ← hx, Function.update_self,
        Function.update_of_ne hxb]
      simp [Ne.symm hxb]
      omega
    · rw [Function.update_of_ne hx, ite_eq_right (Ne.symm hx), ite_self]
      by_cases hxb : x = b
      · subst hxb
        simp
        omega
      · rw [Function.update_of_ne hxb]
        simp [Ne.symm hxb]
        omega

/-- Least action. -/
lemma FillSplit_least {P P' : Site 1 → ℕ → ℕ → Prop} (hP : ∀ x i d, P x i d → 1 ≤ i)
    (hP' : ∀ x i d, P' x i d → 1 ≤ i) (hm : ∀ x i i' d, i ≤ i' → P x i d → P x i' d)
    {V : Finset (Site 1)} {ω : SStacks 1} {l l' : List (Site 1)} (hl : FillSplit_Leg P V ω l)
    (hl' : FillSplit_Leg P' V ω l') (hst : ∀ x ∈ V, ¬ P x ((mRun ω l').1 x) (l'.count x))
    (x : Site 1) : l.count x ≤ l'.count x := by
  induction l using List.reverseRecOn generalizing x with
  | nil => simp
  | append_singleton l b ih =>
    have hall := hl
    rw [FillSplit_leg_snoc] at hl
    obtain ⟨h0, hbV, hb⟩ := hl
    rw [List.count_append, List.count_singleton]
    by_cases hx : b = x
    · subst hx
      have hle := ih h0 b
      by_contra hcon
      simp at hcon
      have hc : l.count b = l'.count b := by omega
      have e1 := FillSplit_balance hP h0 b
      have e2 := FillSplit_balance hP' hl' b
      have e3 := FillSplit_arr_mono ω.2 (u := fun y => l.count y) (v := fun y => l'.count y)
        (fun y => ih h0 y) (nbrs b) b
      exact hst b hbV (hm _ _ _ _ (by omega) (hc ▸ hb))
    · simpa [hx] using ih h0 x

/-- A longest legal list cannot be continued. -/
lemma FillSplit_longest (Q : List (Site 1) → Prop) (l₁ : List (Site 1)) (h1 : Q l₁) (N : ℕ)
    (hN : ∀ m, Q (l₁ ++ m) → m.length ≤ N) :
    ∃ m, Q (l₁ ++ m) ∧ ∀ b, ¬ Q (l₁ ++ m ++ [b]) := by
  let S : ℕ → Prop := fun n => ∃ m : List (Site 1), m.length = n ∧ Q (l₁ ++ m)
  have h0 : S 0 := ⟨[], rfl, by rwa [List.append_nil]⟩
  obtain ⟨m, hm, hQ⟩ : S (Nat.findGreatest S N) := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨m, hQ, fun b hb => ?_⟩
  rw [List.append_assoc] at hb
  have hle : m.length + 1 ≤ Nat.findGreatest S N :=
    Nat.le_findGreatest (by simpa using hN _ hb) ⟨m ++ [b], by simp, hb⟩
  omega

lemma FillSplit_stable (P : Site 1 → ℕ → ℕ → Prop) (V : Finset (Site 1)) (ω : SStacks 1)
    (l₁ : List (Site 1)) (h1 : FillSplit_Leg P V ω l₁) (N : ℕ)
    (hN : ∀ m, FillSplit_Leg P V ω (l₁ ++ m) → m.length ≤ N) :
    ∃ m, FillSplit_Leg P V ω (l₁ ++ m) ∧
      ∀ b ∈ V, ¬ P b ((mRun ω (l₁ ++ m)).1 b) ((l₁ ++ m).count b) := by
  obtain ⟨m, hm, hmax⟩ := FillSplit_longest (FillSplit_Leg P V ω) l₁ h1 N hN
  exact ⟨m, hm, fun b hb h => hmax b ((FillSplit_leg_snoc _ _ _ _ _).2 ⟨hm, hb, h⟩)⟩

/-! ### Restart, and dependence on the particles -/

/-- The stacks after the list `l`. -/
noncomputable def FillSplit_rest (ω : SStacks 1) (l : List (Site 1)) : SStacks 1 :=
  ((mRun ω l).1, shiftArr (fun y => l.count y) ω.2)

lemma FillSplit_restart (ω : SStacks 1) (l m : List (Site 1)) :
    (mRun ω (l ++ m)).1 = (mRun (FillSplit_rest ω l) m).1 := by
  induction m using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    rfl
  | append_singleton m b ih =>
    have e : (FillSplit_rest ω l).2 b ((mRun (FillSplit_rest ω l) m).2 b)
        = ω.2 b ((mRun ω (l ++ m)).2 b) := by
      rw [FillSplit_dep, FillSplit_dep, List.count_append]
      rfl
    rw [← List.append_assoc, FillSplit_snoc, FillSplit_snoc]
    simp only [mStep]
    rw [e, ih]

lemma FillSplit_leg_restart (P : Site 1 → ℕ → ℕ → Prop) (V : Finset (Site 1))
    (ω : SStacks 1) (l m : List (Site 1)) :
    FillSplit_Leg P V ω (l ++ m) ↔ FillSplit_Leg P V ω l ∧
      FillSplit_Leg (fun x i d => P x i (l.count x + d)) V (FillSplit_rest ω l) m := by
  induction m using List.reverseRecOn with
  | nil => simp [FillSplit_leg_nil]
  | append_singleton m b ih =>
    rw [← List.append_assoc, FillSplit_leg_snoc, FillSplit_leg_snoc, ih, FillSplit_restart,
      List.count_append, and_assoc]

lemma FillSplit_agree (V : Finset (Site 1)) (ν ν' : Site 1 → ℕ)
    (a : Site 1 → ℕ → Fin 1 × Bool) (h : ∀ x ∈ V, ν x = ν' x) (m : List (Site 1)) :
    ∀ x ∈ V, (mRun (ν, a) m).1 x = (mRun (ν', a) m).1 x := by
  induction m using List.reverseRecOn with
  | nil => exact h
  | append_singleton m b ih =>
    intro x hx
    rw [FillSplit_snoc, FillSplit_snoc]
    simp only [mStep, FillSplit_dep]
    have hne : nbr b (a b (m.count b)) ≠ b := nbr_ne b _
    by_cases hy : x = nbr b (a b (m.count b))
    · subst hy
      simp only [Function.update_self, Function.update_of_ne hne]
      rw [ih _ hx]
    · simp only [Function.update_of_ne hy]
      by_cases hxb : x = b
      · subst hxb
        simp only [Function.update_self]
        rw [ih _ hx]
      · simp only [Function.update_of_ne hxb]
        exact ih _ hx

lemma FillSplit_leg_agree (P : Site 1 → ℕ → ℕ → Prop) (V : Finset (Site 1))
    (ν ν' : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) (h : ∀ x ∈ V, ν x = ν' x)
    (m : List (Site 1)) : FillSplit_Leg P V (ν, a) m ↔ FillSplit_Leg P V (ν', a) m := by
  refine forall₂_congr fun k hk => and_congr_right fun hb => ?_
  rw [FillSplit_agree V ν ν' a h _ _ hb, FillSplit_dep, FillSplit_dep]

lemma FillSplit_more (ν ν' : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool)
    (h : ∀ x, ν x ≤ ν' x) (m : List (Site 1)) :
    ∀ x, (mRun (ν, a) m).1 x ≤ (mRun (ν', a) m).1 x := by
  induction m using List.reverseRecOn with
  | nil => exact h
  | append_singleton m b ih =>
    intro x
    rw [FillSplit_snoc, FillSplit_snoc]
    simp only [mStep, FillSplit_dep]
    have hne : nbr b (a b (m.count b)) ≠ b := nbr_ne b _
    by_cases hy : x = nbr b (a b (m.count b))
    · subst hy
      simp only [Function.update_self, Function.update_of_ne hne]
      exact Nat.add_le_add_right (ih _) 1
    · simp only [Function.update_of_ne hy]
      by_cases hxb : x = b
      · subst hxb
        simp only [Function.update_self]
        exact Nat.sub_le_sub_right (ih _) 1
      · simp only [Function.update_of_ne hxb]
        exact ih _

/-! ### The filling -/

/-- A site may send a particle if it holds two. -/
def FillSplit_two : Site 1 → ℕ → ℕ → Prop := fun _ i _ => 2 ≤ i

/-- The rule of the phases, all `0` at the start (l.139). -/
def FillSplit_phase : Site 1 → ℕ → ℕ → Prop := fun _ i d => 2 ≤ i ∨ (1 ≤ i ∧ d % 2 = 1)

lemma FillSplit_turn (η : Site 1 → ℕ) (b : Site 1) (p : Fin 1 × Bool) :
    useInstr 1 b (some p) (fun z => some (η z))
      = fun z => some (Function.update (Function.update η b (η b - 1)) (nbr b p)
          (Function.update η b (η b - 1) (nbr b p) + 1) z) := by
  have e : Function.update (fun z => some (η z)) b (some (actives (some (η b)) - 1))
      = fun z => some (Function.update η b (η b - 1) z) := by
    funext z
    simp only [Function.update_apply, actives, Option.getD_some]
    split_ifs <;> rfl
  simp only [useInstr]
  rw [e]
  funext z
  simp only [Function.update_apply, arrive]
  split_ifs <;> rfl

lemma FillSplit_runList (ω : SStacks 1) (l : List (Site 1)) :
    runList 1 (ω.1, fun y k => some (ω.2 y k)) l
      = (fun z => some ((mRun ω l).1 z), (mRun ω l).2) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [runList_snoc, ih, FillSplit_snoc]
    dsimp only [toppleAt]
    rw [FillSplit_turn]
    rfl

lemma FillSplit_fOdo (V : Finset (Site 1)) (ω : SStacks 1) (x : Site 1) :
    fOdo V ω x
      = ⨆ (l : List (Site 1)) (_ : FillSplit_Leg FillSplit_two V ω l), (l.count x : ℕ∞) := by
  have h : ∀ l : List (Site 1), (∀ (k : ℕ) (hk : k < l.length), l[k] ∈ V ∧
      2 ≤ actives ((runList 1 (ω.1, fun y k => some (ω.2 y k)) (l.take k)).1 l[k]))
        = FillSplit_Leg FillSplit_two V ω l := by
    intro l
    simp only [FillSplit_runList]
    rfl
  unfold fOdo fillOdo
  simp only [h]

/-! ### Topplings -/

/-- Every turn of `l`, twice. -/
def FillSplit_twice (l : List (Site 1)) : List (Site 1) := l.flatMap fun x => [x, x]

lemma FillSplit_twice_snoc (l : List (Site 1)) (b : Site 1) :
    FillSplit_twice (l ++ [b]) = (FillSplit_twice l ++ [b]) ++ [b] := by
  simp [FillSplit_twice, List.flatMap_append]

lemma FillSplit_twice_count (l : List (Site 1)) (z : Site 1) :
    (FillSplit_twice l).count z = 2 * l.count z := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [FillSplit_twice_snoc]
    simp only [List.count_append, ih]
    omega

lemma FillSplit_pair (a : Site 1 → ℕ → Fin 1 × Bool)
    (s : (Site 1 → ℕ) × (Site 1 → ℕ)) (b : Site 1) :
    mStep a (mStep a s b) b = sTopple 1 a s b := by
  obtain ⟨η, c⟩ := s
  have h1 : nbr b (a b (c b)) ≠ b := nbr_ne b _
  have e : Function.update (Function.update (Function.update η b (η b - 1)) (nbr b (a b (c b)))
        (Function.update η b (η b - 1) (nbr b (a b (c b))) + 1)) b
        (Function.update (Function.update η b (η b - 1)) (nbr b (a b (c b)))
          (Function.update η b (η b - 1) (nbr b (a b (c b))) + 1) b - 1)
      = Function.update (Function.update η b (η b - 2)) (nbr b (a b (c b)))
          (Function.update η b (η b - 2) (nbr b (a b (c b))) + 1) := by
    have h2 : η b - 1 - 1 = η b - 2 := by omega
    funext w
    by_cases hwb : w = b
    · subst hwb
      simp [Function.update_of_ne (Ne.symm h1), h2]
    · by_cases hwa : w = nbr b (a b (c b))
      · subst hwa
        simp [Function.update_of_ne h1]
      · simp [Function.update_of_ne hwb, Function.update_of_ne hwa]
  have ec : Function.update (Function.update c b (c b + 1)) b
      (Function.update c b (c b + 1) b + 1) = Function.update c b (c b + 2) := by
    rw [Function.update_self, Function.update_idem]
  dsimp only [mStep, sTopple]
  rw [ec, e, Function.update_self]

lemma FillSplit_sRun_snoc (ω : SStacks 1) (l : List (Site 1)) (b : Site 1) :
    sRun 1 ω (l ++ [b]) = sTopple 1 ω.2 (sRun 1 ω l) b := by
  simp [sRun, List.foldl_append]

lemma FillSplit_twice_run (ω : SStacks 1) (l : List (Site 1)) :
    mRun ω (FillSplit_twice l) = sRun 1 ω l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [FillSplit_twice_snoc, FillSplit_snoc, FillSplit_snoc, ih, FillSplit_sRun_snoc,
      FillSplit_pair]

lemma FillSplit_sleg_snoc (V : Finset (Site 1)) (ω : SStacks 1) (l : List (Site 1))
    (b : Site 1) :
    SLegal 1 V ω (l ++ [b]) ↔ SLegal 1 V ω l ∧ b ∈ V ∧ 2 ≤ (sRun 1 ω l).1 b := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · have := h l.length (by simp)
      simpa using this
  · rintro ⟨h, hb⟩ k hk
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
      exact h k hk'
    · simpa using hb

lemma FillSplit_twice_leg (V : Finset (Site 1)) (ω : SStacks 1) (l : List (Site 1))
    (hl : SLegal 1 V ω l) : FillSplit_Leg FillSplit_phase V ω (FillSplit_twice l) := by
  induction l using List.reverseRecOn with
  | nil => exact FillSplit_leg_nil _ _ _
  | append_singleton l b ih =>
    rw [FillSplit_sleg_snoc] at hl
    obtain ⟨h0, hbV, hb⟩ := hl
    rw [← FillSplit_twice_run] at hb
    rw [FillSplit_twice_snoc, FillSplit_leg_snoc, FillSplit_leg_snoc]
    refine ⟨⟨ih h0, hbV, Or.inl hb⟩, hbV, Or.inr ⟨?_, ?_⟩⟩
    · have hne : b ≠ nbr b (ω.2 b ((mRun ω (FillSplit_twice l)).2 b)) := (nbr_ne b _).symm
      rw [FillSplit_snoc]
      simp only [mStep, Function.update_of_ne hne, Function.update_self]
      omega
    · rw [List.count_append, List.count_singleton_self, FillSplit_twice_count]
      omega

/-! ### The proof -/

theorem FillSplit_holds : FillSplit := by
  intro V ω hF hS hfill x hx
  have two1 : ∀ (y : Site 1) (i d : ℕ), FillSplit_two y i d → 1 ≤ i := fun _ i _ h => by
    change 2 ≤ i at h
    omega
  have twom : ∀ (y : Site 1) (i i' d : ℕ), i ≤ i' → FillSplit_two y i d → FillSplit_two y i' d :=
    fun _ _ _ _ h h2 => le_trans (show 2 ≤ _ from h2) h
  have ph1 : ∀ (y : Site 1) (i d : ℕ), FillSplit_phase y i d → 1 ≤ i := fun _ i _ h => by
    rcases h with h | h
    · omega
    · exact h.1
  have phm : ∀ (y : Site 1) (i i' d : ℕ), i ≤ i' → FillSplit_phase y i d →
      FillSplit_phase y i' d := fun _ _ _ _ h h2 =>
    h2.imp (fun h3 => le_trans h3 h) (fun h3 => ⟨le_trans h3.1 h, h3.2⟩)
  -- the filling lists of `ω` are short
  have hcount : ∀ l, FillSplit_Leg FillSplit_two V ω l → ∀ y, l.count y ≤ (fOdo V ω y).toNat := by
    intro l hl y
    have h : (l.count y : ℕ∞) ≤ fOdo V ω y := by
      rw [FillSplit_fOdo]
      exact le_iSup₂ (f := fun (l : List (Site 1)) (_ : FillSplit_Leg FillSplit_two V ω l) =>
        (l.count y : ℕ∞)) l hl
    simpa using ENat.toNat_le_toNat h (hF y)
  have hlen : ∀ l, FillSplit_Leg FillSplit_two V ω l → l.length ≤ ∑ y ∈ V, (fOdo V ω y).toNat :=
    fun l hl => FillSplit_length (FillSplit_mem hl) _ (hcount l hl)
  have hhalf : ∀ y, (half ω).1 y ≤ ω.1 y := fun y => Nat.div_le_self _ _
  have hup : ∀ l, FillSplit_Leg FillSplit_two V (half ω) l → FillSplit_Leg FillSplit_two V ω l := by
    intro l hl k hk
    refine ⟨(hl k hk).1, ?_⟩
    change 2 ≤ _
    exact le_trans (hl k hk).2 (FillSplit_more (half ω).1 ω.1 ω.2 hhalf _ _)
  -- the filling of the first half
  obtain ⟨l₁, h1, hst1⟩ := FillSplit_stable FillSplit_two V (half ω) [] (FillSplit_leg_nil _ _ _)
    (∑ y ∈ V, (fOdo V ω y).toNat) (fun m hm => hlen m (hup m hm))
  rw [List.nil_append] at h1 hst1
  have hf1 : ∀ y, fOdo V (half ω) y = (l₁.count y : ℕ∞) := by
    intro y
    rw [FillSplit_fOdo]
    refine le_antisymm (iSup₂_le fun l hl => ?_)
      (le_iSup₂ (f := fun (l : List (Site 1)) (_ : FillSplit_Leg FillSplit_two V (half ω) l) =>
        (l.count y : ℕ∞)) l₁ h1)
    exact_mod_cast FillSplit_least two1 two1 twom hl h1 hst1 y
  have hone : ∀ y ∈ V, (mRun (half ω) l₁).1 y = 1 := by
    intro y hy
    have h := hfill y hy
    have e : (fun z => (fOdo V (half ω) z).toNat) = fun z => l₁.count z := by
      funext z
      rw [hf1, ENat.toNat_natCast]
    rw [e] at h
    unfold endConf at h
    rw [← FillSplit_balance two1 h1 y] at h
    dsimp only at h
    omega
  -- the filling of all particles
  have h1ω := hup _ h1
  obtain ⟨m₀, h0, hst0⟩ := FillSplit_stable FillSplit_two V ω l₁ h1ω
    (∑ y ∈ V, (fOdo V ω y).toNat) (fun m hm => by
      have := hlen _ hm
      rw [List.length_append] at this
      omega)
  have hpos : ∀ m, FillSplit_Leg FillSplit_two V ω (l₁ ++ m) → ∀ y ∈ V,
      1 ≤ (mRun ω (l₁ ++ m)).1 y := by
    intro m
    induction m using List.reverseRecOn with
    | nil =>
      intro _ y hy
      rw [List.append_nil]
      have h := FillSplit_more (half ω).1 ω.1 ω.2 hhalf l₁ y
      change (mRun (half ω) l₁).1 y ≤ (mRun ω l₁).1 y at h
      rw [hone y hy] at h
      exact h
    | append_singleton m b ih =>
      intro hm y hy
      rw [← List.append_assoc] at hm ⊢
      rw [FillSplit_leg_snoc] at hm
      obtain ⟨hm, -, hb⟩ := hm
      change 2 ≤ _ at hb
      have h := ih hm y hy
      have hne : nbr b (ω.2 b ((mRun ω (l₁ ++ m)).2 b)) ≠ b := nbr_ne b _
      rw [FillSplit_snoc]
      simp only [mStep]
      by_cases hz : y = nbr b (ω.2 b ((mRun ω (l₁ ++ m)).2 b))
      · rw [← hz, Function.update_self]
        omega
      · rw [Function.update_of_ne hz]
        by_cases hyb : y = b
        · subst hyb
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hyb]
          exact h
  set l₀ := l₁ ++ m₀ with hl₀
  have hη : ∀ y ∈ V, (mRun ω l₀).1 y = 1 := by
    intro y hy
    have h2 := hpos m₀ h0 y hy
    have h3 := hst0 y hy
    change 1 ≤ (mRun ω l₀).1 y at h2
    change ¬ 2 ≤ (mRun ω l₀).1 y at h3
    omega
  have hf0 : ∀ y, fOdo V ω y = (l₀.count y : ℕ∞) := by
    intro y
    rw [FillSplit_fOdo]
    refine le_antisymm (iSup₂_le fun l hl => ?_)
      (le_iSup₂ (f := fun (l : List (Site 1)) (_ : FillSplit_Leg FillSplit_two V ω l) =>
        (l.count y : ℕ∞)) l₀ h0)
    exact_mod_cast FillSplit_least two1 two1 twom hl h0 hst0 y
  -- the stabilization
  have hsc : ∀ l, SLegal 1 V ω l → ∀ y, l.count y ≤ (sOdoV 1 V ω y).toNat := by
    intro l hl y
    have h : (l.count y : ℕ∞) ≤ sOdoV 1 V ω y := by
      refine le_trans ?_ (le_iSup₂ (f := fun (l : List (Site 1)) (_ : SLegal 1 V ω l) =>
        2 * (l.count y : ℕ∞)) l hl)
      exact_mod_cast (by omega : l.count y ≤ 2 * l.count y)
    simpa using ENat.toNat_le_toNat h (hS y)
  obtain ⟨s, hs, hsmax⟩ := FillSplit_longest (SLegal 1 V ω) [] (fun k hk => by simp at hk)
    (∑ y ∈ V, (sOdoV 1 V ω y).toNat) (fun m hm => by
      rw [List.nil_append] at hm
      refine FillSplit_length (fun y hy => ?_) _ (hsc m hm)
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
      exact (hm k hk).1)
  rw [List.nil_append] at hs hsmax
  set t := FillSplit_twice s with ht
  have htleg : FillSplit_Leg FillSplit_phase V ω t := FillSplit_twice_leg V ω s hs
  have htst : ∀ y ∈ V, ¬ FillSplit_phase y ((mRun ω t).1 y) (t.count y) := by
    intro y hy h
    have h2 : (mRun ω t).1 y ≤ 1 := by
      rw [ht, FillSplit_twice_run]
      by_contra hcon
      exact hsmax y ((FillSplit_sleg_snoc _ _ _ _).2 ⟨hs, hy, by omega⟩)
    have h3 : t.count y = 2 * s.count y := FillSplit_twice_count s y
    change 2 ≤ _ ∨ _ at h
    omega
  have hw : ∀ y, sOdoV 1 V ω y = (t.count y : ℕ∞) := by
    intro y
    rw [ht, FillSplit_twice_count]
    push_cast
    refine le_antisymm (iSup₂_le fun l hl => ?_)
      (le_iSup₂ (f := fun (l : List (Site 1)) (_ : SLegal 1 V ω l) => 2 * (l.count y : ℕ∞)) s hs)
    have h := FillSplit_least ph1 ph1 phm (FillSplit_twice_leg V ω l hl) htleg htst y
    rw [ht, FillSplit_twice_count, FillSplit_twice_count] at h
    exact_mod_cast h
  -- the rest of the stabilization after the filling
  have h0ph : FillSplit_Leg FillSplit_phase V ω l₀ := fun k hk =>
    ⟨(h0 k hk).1, Or.inl (h0 k hk).2⟩
  set Q : Site 1 → ℕ → ℕ → Prop := fun y i d => FillSplit_phase y i (l₀.count y + d) with hQ
  have hrestlen : ∀ m, FillSplit_Leg Q V (FillSplit_rest ω l₀) m →
      m.length ≤ ∑ y ∈ V, t.count y := by
    intro m hm
    have h := (FillSplit_leg_restart _ _ _ _ _).2 ⟨h0ph, hm⟩
    have := FillSplit_length (FillSplit_mem h) _ (FillSplit_least ph1 ph1 phm h htleg htst)
    rw [List.length_append] at this
    omega
  obtain ⟨m, hm, hmst⟩ := FillSplit_stable Q V (FillSplit_rest ω l₀) [] (FillSplit_leg_nil _ _ _)
    (∑ y ∈ V, t.count y) (fun m hm => hrestlen m hm)
  rw [List.nil_append] at hm hmst
  have hboth := (FillSplit_leg_restart _ _ _ _ _).2 ⟨h0ph, hm⟩
  have hbothst : ∀ y ∈ V, ¬ FillSplit_phase y ((mRun ω (l₀ ++ m)).1 y) ((l₀ ++ m).count y) := by
    intro y hy
    rw [FillSplit_restart, List.count_append]
    exact hmst y hy
  have hsum : ∀ y, l₀.count y + m.count y = t.count y := by
    intro y
    rw [← List.count_append]
    exact le_antisymm (FillSplit_least ph1 ph1 phm hboth htleg htst y)
      (FillSplit_least ph1 ph1 phm htleg hboth hbothst y)
  -- the runs with the phases of the filling
  have hrarr : restArr V ω = (FillSplit_rest ω l₀).2 := by
    unfold restArr FillSplit_rest
    congr 1
    funext y
    rw [hf0, ENat.toNat_natCast]
  set h := extBits V (parOf V ω) with hh
  have hbit : ∀ y ∈ V, (h y).toNat = l₀.count y % 2 := by
    intro y hy
    have e : h y = decide (l₀.count y % 2 = 1) := by
      rw [hh]
      unfold extBits
      rw [dite_eq_left hy]
      unfold parOf
      rw [hf0, ENat.toNat_natCast]
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one (l₀.count y) with h2 | h2 <;> simp [h2]
  have hPQ : ∀ m', PLegal V h (fun _ => 1, restArr V ω) m' ↔
      FillSplit_Leg Q V (FillSplit_rest ω l₀) m' := by
    intro m'
    change FillSplit_Leg (fun y i d => 2 ≤ i ∨ (1 ≤ i ∧ ((h y).toNat + d) % 2 = 1)) V
      (fun _ => 1, restArr V ω) m' ↔ _
    rw [hrarr, FillSplit_leg_agree _ V (fun _ => 1) (mRun ω l₀).1 _ (fun y hy => (hη y hy).symm)]
    refine FillSplit_leg_congr (fun y hy i d => ?_) _ _
    have e : ((h y).toNat + d) % 2 = (l₀.count y + d) % 2 := by
      rw [hbit y hy]
      omega
    rw [e]
    rfl
  have hp : ∀ y, pOdo V h (fun _ => 1, restArr V ω) y = (m.count y : ℕ∞) := by
    intro y
    refine le_antisymm (iSup₂_le fun m' hm' => ?_)
      (le_iSup₂ (f := fun (l : List (Site 1)) (_ : PLegal V h (fun _ => 1, restArr V ω) l) =>
        (l.count y : ℕ∞)) m ((hPQ m).2 hm))
    have h2 := (FillSplit_leg_restart _ _ _ _ _).2 ⟨h0ph, (hPQ m').1 hm'⟩
    have h3 := FillSplit_least ph1 ph1 phm h2 htleg htst y
    rw [List.count_append, ← hsum] at h3
    exact_mod_cast Nat.le_of_add_le_add_left h3
  refine ⟨?_, ?_⟩
  · rw [hw, hf0, hp, ← hsum]
    push_cast
    rfl
  · have hodo : ∀ y, odoOn ↑V ω y = sOdoV 1 V ω y := by
      intro y
      refine le_antisymm (iSup₂_le fun W hW => iSup₂_le fun l hl => ?_)
        (le_iSup₂ (f := fun (W : Finset (Site 1)) (_ : (↑W : Set (Site 1)) ⊆ ↑V) =>
          sOdoV 1 W ω y) V subset_rfl)
      exact le_iSup₂ (f := fun (l : List (Site 1)) (_ : SLegal 1 V ω l) => 2 * (l.count y : ℕ∞))
        l (fun k hk => ⟨hW (hl k hk).1, (hl k hk).2⟩)
    have eL : (fun y => (odoOn ↑V ω y).toNat) = fun y => t.count y := by
      funext y
      rw [hodo, hw, ENat.toNat_natCast]
    have eR : (fun y => (pOdo V h (fun _ => 1, restArr V ω) y).toNat) = fun y => m.count y := by
      funext y
      rw [hp, ENat.toNat_natCast]
    have hm1 : FillSplit_Leg Q V (fun _ => 1, restArr V ω) m := by
      rw [hrarr, FillSplit_leg_agree _ V (fun _ => 1) (mRun ω l₀).1 _ (fun y hy => (hη y hy).symm)]
      exact hm
    have Q1 : ∀ (y : Site 1) (i d : ℕ), Q y i d → 1 ≤ i := fun y i d h => ph1 y i _ h
    have b1 := FillSplit_balance Q1 hm1 x
    have b2 := FillSplit_balance ph1 htleg x
    have b3 := FillSplit_balance ph1 hboth x
    have e3 : (fun y => (l₀ ++ m).count y) = fun y => t.count y := by
      funext y
      rw [List.count_append, hsum]
    have e4 : (mRun (fun _ => 1, restArr V ω) m).1 x = (mRun ω (l₀ ++ m)).1 x := by
      rw [FillSplit_restart, hrarr]
      exact FillSplit_agree V (fun _ => 1) (mRun ω l₀).1 _ (fun y hy => (hη y hy).symm) m x hx
    rw [e3, List.count_append, hsum] at b3
    change endConf ω.1 ω.2 (fun y => (odoOn ↑V ω y).toNat) x
      = endConf (fun _ => 1) (restArr V ω) (fun y => (pOdo V h (fun _ => 1, restArr V ω) y).toNat) x
    rw [eL, eR]
    unfold endConf
    change _ = 1 + arrivals (restArr V ω) (fun y => m.count y) (nbrs x) x - m.count x
    change (mRun (fun _ => 1, restArr V ω) m).1 x + m.count x
      = 1 + arrivals (restArr V ω) (fun y => m.count y) (nbrs x) x at b1
    dsimp only
    omega

end ArwPaired

#print axioms ArwPaired.FillSplit_holds
