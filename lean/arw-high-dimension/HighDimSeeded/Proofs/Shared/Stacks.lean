/-
Legal lists of topplings for the walk with retention on the lattice, started from one particle at
the origin: the numbers of jumps, conservation of particles, when a site is asleep, comparison of
a legal list with a solution of the equations of the numbers of jumps, and stabilizing lists.
-/
import HighDimSeeded.TailPieces
import ArwDensity.Conservation

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

variable {d : ℕ}

/-! ## Totals of finite counts -/

lemma sum_mono {u v : Site d →₀ ℕ} (h : ∀ y, u y ≤ v y) :
    (u.sum fun _ n => n) ≤ v.sum fun _ n => n := by
  classical
  exact Finsupp.sum_le_sum_index h (fun _ _ => monotone_id) fun _ _ => rfl

lemma apply_le_sum (u : Site d →₀ ℕ) (y : Site d) : u y ≤ u.sum fun _ n => n := by
  by_cases h : u y = 0
  · omega
  exact Finset.single_le_sum (f := fun a => u a) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.2 h)

lemma eq_of_le_sum {u v : Site d →₀ ℕ} (h : ∀ y, u y ≤ v y)
    (hs : (v.sum fun _ n => n) ≤ u.sum fun _ n => n) : ∀ y, u y = v y := by
  intro y
  have hv : v = u + (v - u) := (add_tsub_cancel_of_le (show u ≤ v from h)).symm
  have h2 : (v.sum fun _ n => n) = (u.sum fun _ n => n) + (v - u).sum fun _ n => n := by
    conv_lhs => rw [hv]
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
  have h3 := apply_le_sum (v - u) y
  rw [Finsupp.tsub_apply] at h3
  have := h y
  omega

/-! ## Arrivals and jumps of the sites -/

/-- The number of jumps among the first `c` instructions. -/
noncomputable def jc (I : ℕ → Instr d) (c : ℕ) : ℕ := Nat.count (fun i => I i ≠ none) c

lemma jc_succ_none {I : ℕ → Instr d} {c : ℕ} (h : I c = none) : jc I (c + 1) = jc I c := by
  simp [jc, Nat.count_succ, h]

lemma jc_succ_some {I : ℕ → Instr d} {c : ℕ} {e : Fin d × Bool} (h : I c = some e) :
    jc I (c + 1) = jc I c + 1 := by
  simp [jc, Nat.count_succ, h]

lemma jumpAt_jc {I : ℕ → Instr d} {c : ℕ} (h : I c ≠ none) : jumpAt I (jc I c) = c :=
  Nat.nth_count (p := fun i => I i ≠ none) h

lemma add_nbr_zero (a : Site d) (e : Fin d × Bool) : a + nbr 0 e = nbr a e := by
  funext i
  by_cases hi : i = e.1
  · subst hi
    simp [nbr]
  · simp [nbr, hi]

lemma inflow_eq_sum (κ : KEnv d) (u : Site d →₀ ℕ) (x : Site d) (s : Finset (Site d))
    (hs : u.support ⊆ s) :
    inflow κ u x = (if x = 0 then 1 else 0) + ∑ y ∈ s, ((Finset.range (u y)).filter fun i =>
      y + jumpDir (κ.1.2 y) i = x ∧ κ.2 y (jumpAt (κ.1.2 y) i) = true).card := by
  unfold inflow
  rw [Finset.sum_subset hs]
  intro y _ hy
  simp [Finsupp.notMem_support_iff.1 hy]

lemma inflow_mono (κ : KEnv d) {u v : Site d →₀ ℕ} (h : ∀ y, u y ≤ v y) (x : Site d) :
    inflow κ u x ≤ inflow κ v x := by
  classical
  rw [inflow_eq_sum κ u x _ (Finset.subset_union_left (s₂ := v.support)),
    inflow_eq_sum κ v x _ (Finset.subset_union_right (s₁ := u.support))]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun y _ => Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono (h y)))) _

/-- One more jump at `a`. -/
lemma inflow_add_single (κ : KEnv d) (u v : Site d →₀ ℕ) (a x : Site d)
    (hva : v a = u a + 1) (hv : ∀ y, y ≠ a → v y = u y) :
    inflow κ v x = inflow κ u x +
      if a + jumpDir (κ.1.2 a) (u a) = x ∧ κ.2 a (jumpAt (κ.1.2 a) (u a)) = true
      then 1 else 0 := by
  classical
  set s := insert a (u.support ∪ v.support) with hs
  have ha : a ∈ s := Finset.mem_insert_self _ _
  rw [inflow_eq_sum κ u x s (fun y hy => by simp only [hs, Finset.mem_insert, Finset.mem_union,
      hy, true_or, or_true]),
    inflow_eq_sum κ v x s (fun y hy => by simp only [hs, Finset.mem_insert, Finset.mem_union,
      hy, or_true]), add_assoc]
  congr 1
  rw [← Finset.add_sum_erase s _ ha, ← Finset.add_sum_erase s _ ha]
  have h1 : ∑ y ∈ s.erase a, ((Finset.range (v y)).filter fun i =>
        y + jumpDir (κ.1.2 y) i = x ∧ κ.2 y (jumpAt (κ.1.2 y) i) = true).card
      = ∑ y ∈ s.erase a, ((Finset.range (u y)).filter fun i =>
        y + jumpDir (κ.1.2 y) i = x ∧ κ.2 y (jumpAt (κ.1.2 y) i) = true).card :=
    Finset.sum_congr rfl fun y hy => by rw [hv y (Finset.ne_of_mem_erase hy)]
  have h2 : ((Finset.range (v a)).filter fun i =>
        a + jumpDir (κ.1.2 a) i = x ∧ κ.2 a (jumpAt (κ.1.2 a) i) = true).card
      = ((Finset.range (u a)).filter fun i =>
        a + jumpDir (κ.1.2 a) i = x ∧ κ.2 a (jumpAt (κ.1.2 a) i) = true).card +
        if a + jumpDir (κ.1.2 a) (u a) = x ∧ κ.2 a (jumpAt (κ.1.2 a) (u a)) = true
        then 1 else 0 := by
    rw [hva, Finset.range_add_one, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rw [add_zero]
  rw [h1, h2]
  omega

/-! ## Topplings -/

/-- The configuration after the topplings `l`. -/
noncomputable def confL (α : Site d →₀ ℕ) (κ : KEnv d) (l : List (Site d)) : Conf (Site d) :=
  (runListK nbr α κ l).1

lemma runListK_snoc (α : Site d →₀ ℕ) (κ : KEnv d) (l : List (Site d)) (a : Site d) :
    runListK nbr α κ (l ++ [a]) = toppleK nbr κ (runListK nbr α κ l) a := by
  simp [runListK, List.foldl_append]

lemma counter_eq_count (α : Site d →₀ ℕ) (κ : KEnv d) (l : List (Site d)) (x : Site d) :
    (runListK nbr α κ l).2 x = l.count x := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [runListK_snoc, toppleK, List.count_append, List.count_singleton]
    by_cases h : x = a
    · subst h
      simp [ih]
    · simp [Function.update_of_ne h, ih, Ne.symm h]

lemma confL_snoc (α : Site d →₀ ℕ) (κ : KEnv d) (l : List (Site d)) (a : Site d) :
    confL α κ (l ++ [a]) = useK nbr a (κ.1.2 a (l.count a)) (κ.2 a (l.count a))
      (confL α κ l) := by
  unfold confL
  rw [runListK_snoc, toppleK]
  simp only [counter_eq_count]

lemma legalK_nil (α : Site d →₀ ℕ) (κ : KEnv d) : LegalK nbr α κ [] := fun k hk => by
  simp at hk

lemma legalK_snoc (α : Site d →₀ ℕ) (κ : KEnv d) (l : List (Site d)) (a : Site d) :
    LegalK nbr α κ (l ++ [a]) ↔ LegalK nbr α κ l ∧ 0 < actives (confL α κ l a) := by
  unfold LegalK confL
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · have := h l.length (by simp)
      simpa using this
  · rintro ⟨h, ha⟩ k hk
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
      exact h k hk'
    · simpa using ha

/-- The numbers of jumps of the sites after the topplings `l`. -/
noncomputable def odoL (κ : KEnv d) (l : List (Site d)) : Site d →₀ ℕ :=
  Finsupp.onFinset l.toFinset (fun y => jc (κ.1.2 y) (l.count y)) fun y hy => by
    rw [List.mem_toFinset]
    by_contra h
    exact hy (by simp [jc, List.count_eq_zero_of_not_mem h])

@[simp] lemma odoL_apply (κ : KEnv d) (l : List (Site d)) (y : Site d) :
    odoL κ l y = jc (κ.1.2 y) (l.count y) := rfl

lemma sum_odoL (κ : KEnv d) (l : List (Site d)) :
    ((odoL κ l).sum fun _ n => n) = jumpCountK κ l := by
  unfold jumpCountK Finsupp.sum
  rw [Finset.sum_subset (s₁ := (odoL κ l).support) (s₂ := l.toFinset)
    Finsupp.support_onFinset_subset (fun y _ hy => Finsupp.notMem_support_iff.1 hy)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [odoL_apply, jc, Nat.count_eq_card_filter_range]

lemma odoL_snoc_ne (κ : KEnv d) (l : List (Site d)) {a y : Site d} (h : y ≠ a) :
    odoL κ (l ++ [a]) y = odoL κ l y := by
  simp [List.count_append, Ne.symm h]

lemma odoL_snoc_self (κ : KEnv d) (l : List (Site d)) (a : Site d) :
    odoL κ (l ++ [a]) a = jc (κ.1.2 a) (l.count a + 1) := by
  simp [List.count_append]

lemma odoL_snoc_none (κ : KEnv d) (l : List (Site d)) (a : Site d)
    (h : κ.1.2 a (l.count a) = none) : odoL κ (l ++ [a]) = odoL κ l := by
  ext y
  by_cases hy : y = a
  · subst hy
    rw [odoL_snoc_self, jc_succ_none h, odoL_apply]
  · exact odoL_snoc_ne κ l hy

lemma inflow_snoc_some (κ : KEnv d) (l : List (Site d)) (a x : Site d) (e : Fin d × Bool)
    (h : κ.1.2 a (l.count a) = some e) :
    inflow κ (odoL κ (l ++ [a])) x = inflow κ (odoL κ l) x +
      if nbr a e = x ∧ κ.2 a (l.count a) = true then 1 else 0 := by
  have hj : jumpAt (κ.1.2 a) (odoL κ l a) = l.count a :=
    jumpAt_jc (by rw [h]; exact Option.some_ne_none e)
  have hdir : jumpDir (κ.1.2 a) (odoL κ l a) = nbr 0 e := by
    unfold jumpDir
    rw [hj, h]
  rw [inflow_add_single κ (odoL κ l) (odoL κ (l ++ [a])) a x
    (by rw [odoL_snoc_self, jc_succ_some h, odoL_apply]) (fun y hy => odoL_snoc_ne κ l hy),
    hj, hdir, add_nbr_zero]

/-! ## Particles are conserved, and when a site is asleep -/

/-- The sites start with the sleepers of `κ` and the particles of `α`; `α` is one particle at
the origin. -/
noncomputable abbrev α0 (d : ℕ) : Site d →₀ ℕ := Finsupp.single 0 1

lemma confL_nil (κ : KEnv d) (x : Site d) :
    confL (α0 d) κ [] x =
      if x = 0 then arrive (if κ.1.1 x then none else some 0)
      else if κ.1.1 x then none else some 0 := by
  simp only [confL, runListK, List.foldl_nil, initK, α0, Finsupp.single_apply]
  by_cases h : x = 0
  · subst h
    simp
  · simp [h, Ne.symm h]

private lemma exists_succ_of_active {o : Option ℕ} (h : 0 < actives o) :
    ∃ j, o = some (j + 1) := by
  cases o with
  | none => simp [actives] at h
  | some i =>
    simp only [actives, Option.getD_some] at h
    exact ⟨i - 1, by congr 1; omega⟩

lemma particlesK (κ : KEnv d) (l : List (Site d)) (hl : LegalK nbr (α0 d) κ l) (x : Site d) :
    count (confL (α0 d) κ l x) + odoL κ l x
      = (κ.1.1 x).toNat + inflow κ (odoL κ l) x := by
  induction l using List.reverseRecOn generalizing x with
  | nil =>
    have h0 : odoL κ [] = 0 := by
      ext y
      simp [jc]
    have h1 : inflow κ (0 : Site d →₀ ℕ) x = if x = 0 then 1 else 0 := by
      simp [inflow]
    rw [h0, h1, confL_nil, Finsupp.zero_apply, add_zero]
    by_cases h : x = 0
    · rw [ite_eq_left h, ite_eq_left h, count_arrive']
      cases κ.1.1 x <;> rfl
    · rw [ite_eq_right h, ite_eq_right h]
      cases κ.1.1 x <;> rfl
  | append_singleton l a ih =>
    obtain ⟨hl', ha⟩ := (legalK_snoc _ _ _ _).1 hl
    have ih := ih hl'
    rw [confL_snoc]
    cases hins : κ.1.2 a (l.count a) with
    | none =>
      rw [odoL_snoc_none κ l a hins]
      have : count (useK nbr a none (κ.2 a (l.count a)) (confL (α0 d) κ l) x)
          = count (confL (α0 d) κ l x) := by
        by_cases hx : x = a
        · subst hx
          simp [useK, count_sleepTry]
        · simp [useK, Function.update_of_ne hx]
      rw [this]
      exact ih x
    | some e =>
      rw [inflow_snoc_some κ l a x e hins]
      obtain ⟨j, hj⟩ := exists_succ_of_active ha
      have hstate : count (useK nbr a (some e) (κ.2 a (l.count a)) (confL (α0 d) κ l) x)
            + (if x = a then 1 else 0)
          = count (confL (α0 d) κ l x) +
            (if nbr a e = x ∧ κ.2 a (l.count a) = true then 1 else 0) := by
        have hne := nbr_ne a e
        cases hk : κ.2 a (l.count a)
        · by_cases hx : x = a
          · subst hx
            simp [useK, hj, actives, count]
          · simp [useK, hx]
        · by_cases hx : x = a
          · subst hx
            simp [useK, hj, actives, count, Function.update_of_ne hne.symm, hne]
          · by_cases hn : nbr a e = x
            · subst hn
              simp [useK, hne, count_arrive']
            · simp [useK, hx, hn, Function.update_of_ne (Ne.symm hn)]
      have hodo : odoL κ (l ++ [a]) x = odoL κ l x + if x = a then 1 else 0 := by
        by_cases hx : x = a
        · subst hx
          rw [ite_eq_left rfl, odoL_snoc_self, jc_succ_some hins, odoL_apply]
        · rw [ite_eq_right hx, odoL_snoc_ne κ l hx, add_zero]
      rw [hodo]
      have := ih x
      omega

/-- The last use at `x` was a sleep, or `x` was never used and held a sleeper at the start. -/
def DozingK (κ : KEnv d) (x : Site d) (c : ℕ) : Prop :=
  if c = 0 then confL (α0 d) κ [] x = none else κ.1.2 x (c - 1) = none

lemma asleepK (κ : KEnv d) (l : List (Site d)) (hl : LegalK nbr (α0 d) κ l) (x : Site d) :
    (DozingK κ x (l.count x) →
        confL (α0 d) κ l x = none ∨ 2 ≤ count (confL (α0 d) κ l x)) ∧
      (confL (α0 d) κ l x = none → DozingK κ x (l.count x)) := by
  induction l using List.reverseRecOn generalizing x with
  | nil => exact ⟨fun h => Or.inl (by simpa [DozingK] using h),
      fun h => by simpa [DozingK] using h⟩
  | append_singleton l a ih =>
    obtain ⟨hl', ha⟩ := (legalK_snoc _ _ _ _).1 hl
    have ih := ih hl'
    obtain ⟨j, hj⟩ := exists_succ_of_active ha
    rw [confL_snoc, List.count_append, List.count_singleton]
    by_cases hx : x = a
    · subst hx
      have hdz : DozingK κ x (l.count x + if (x == x) = true then 1 else 0)
          ↔ κ.1.2 x (l.count x) = none := by simp [DozingK]
      rw [hdz]
      cases e : κ.1.2 x (l.count x) with
      | none =>
        have h2 : useK nbr x none (κ.2 x (l.count x)) (confL (α0 d) κ l) x
            = sleepTry (some (j + 1)) := by simp [useK, hj]
        rw [h2]
        refine ⟨fun _ => ?_, fun _ => rfl⟩
        cases j with
        | zero => exact Or.inl rfl
        | succ i => exact Or.inr (by simp [sleepTry, count])
      | some p =>
        have h2 : useK nbr x (some p) (κ.2 x (l.count x)) (confL (α0 d) κ l) x = some j := by
          have hne := nbr_ne x p
          cases κ.2 x (l.count x) <;>
            simp [useK, hj, actives, Function.update_of_ne hne.symm]
        rw [h2]
        exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    · have h0 : (if (a == x) = true then 1 else 0) = 0 := by simp [Ne.symm hx]
      rw [h0, add_zero]
      have h1 : useK nbr a (κ.1.2 a (l.count a)) (κ.2 a (l.count a)) (confL (α0 d) κ l) x
            = confL (α0 d) κ l x ∨
          useK nbr a (κ.1.2 a (l.count a)) (κ.2 a (l.count a)) (confL (α0 d) κ l) x
            = arrive (confL (α0 d) κ l x) := by
        cases e : κ.1.2 a (l.count a) with
        | none => exact Or.inl (by simp [useK, Function.update_of_ne hx])
        | some p =>
          cases κ.2 a (l.count a)
          · exact Or.inl (by simp [useK, Function.update_of_ne hx])
          · by_cases hp : nbr a p = x
            · subst hp
              exact Or.inr (by simp [useK, Function.update_of_ne hx])
            · exact Or.inl (by
                simp [useK, Function.update_of_ne (Ne.symm hp), Function.update_of_ne hx])
      rcases h1 with h1 | h1
      · rw [h1]
        exact ih x
      · rw [h1]
        refine ⟨fun h => Or.inr ?_, fun h => ?_⟩
        · rw [count_arrive']
          rcases (ih x).1 h with h' | h'
          · rw [h']
            simp [count]
          · omega
        · cases e : confL (α0 d) κ l x <;> simp [e, arrive] at h

/-- A site with an active particle has had an arrival. -/
lemma inflow_pos_of_active (κ : KEnv d) (l : List (Site d)) (hl : LegalK nbr (α0 d) κ l)
    (x : Site d) (ha : 0 < actives (confL (α0 d) κ l x)) : 0 < inflow κ (odoL κ l) x := by
  by_contra h
  have h0 : inflow κ (odoL κ l) x = 0 := by omega
  have hx : x ≠ 0 := by
    intro hx
    unfold inflow at h0
    simp [hx] at h0
  have hc := particlesK κ l hl x
  obtain ⟨i, hi, hi0⟩ : ∃ i, confL (α0 d) κ l x = some i ∧ 0 < i := by
    cases e : confL (α0 d) κ l x with
    | none => rw [e] at ha; simp [actives] at ha
    | some i =>
      rw [e] at ha
      exact ⟨i, rfl, by simpa [actives] using ha⟩
  rw [hi, h0, add_zero] at hc
  simp only [count] at hc
  have hb : κ.1.1 x = true ∧ i = 1 ∧ odoL κ l x = 0 := by
    cases hb : κ.1.1 x <;> rw [hb] at hc <;> simp at hc
    · omega
    · exact ⟨rfl, by omega, by rw [odoL_apply]; omega⟩
  obtain ⟨hb, rfl, hj⟩ := hb
  have hdz : DozingK κ x (l.count x) := by
    unfold DozingK
    split_ifs with hc0
    · rw [confL_nil, ite_eq_right hx, hb]
      rfl
    · by_contra hn
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hn
      have h2 := jc_succ_some he
      rw [show l.count x - 1 + 1 = l.count x by omega, ← odoL_apply, hj] at h2
      omega
  rcases (asleepK κ l hl x).1 hdz with h' | h'
  · rw [hi] at h'
    simp at h'
  · rw [hi] at h'
    simp [count] at h'

/-! ## Every solution bounds every legal list -/

lemma siteJumps_le (seed : Bool) (κ : KEnv d) (x : Site d) (ℓ : ℕ) :
    siteJumps seed κ x ℓ ≤ ℓ + ((seedEnv seed κ).1.1 x).toNat := by
  unfold siteJumps
  split
  · omega
  · exact Nat.sub_le _ _

lemma le_siteJumps (seed : Bool) (κ : KEnv d) (x : Site d) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ℓ + ((seedEnv seed κ).1.1 x).toNat - 1 ≤ siteJumps seed κ x ℓ := by
  unfold siteJumps
  rw [ite_eq_right (by omega)]
  have := Bool.toNat_le (gapBit (κ.1.2 x) (ℓ + ((seedEnv seed κ).1.1 x).toNat - 1))
  omega

lemma siteJumps_mono (seed : Bool) (κ : KEnv d) (x : Site d) :
    Monotone (siteJumps seed κ x) := by
  intro m n h
  rcases eq_or_lt_of_le h with rfl | h'
  · exact le_rfl
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [siteJumps]
  have h1 := siteJumps_le seed κ x m
  have h2 := le_siteJumps seed κ x (show 0 < n by omega)
  omega

lemma seedEnv_stack (seed : Bool) (κ : KEnv d) : (seedEnv seed κ).1.2 = κ.1.2 := by
  cases seed <;> rfl

lemma seedEnv_keep (seed : Bool) (κ : KEnv d) : (seedEnv seed κ).2 = κ.2 := by
  cases seed <;> rfl

lemma inflow_seedEnv (seed : Bool) (κ : KEnv d) (u : Site d →₀ ℕ) (x : Site d) :
    inflow (seedEnv seed κ) u x = inflow κ u x := by
  unfold inflow
  rw [seedEnv_stack, seedEnv_keep]

lemma odoL_seedEnv (seed : Bool) (κ : KEnv d) (l : List (Site d)) :
    odoL (seedEnv seed κ) l = odoL κ l := by
  ext y
  rw [odoL_apply, odoL_apply, seedEnv_stack]

lemma odoL_le_solution (seed : Bool) (κ : KEnv d) (u : Site d →₀ ℕ) (hu : IsOdo seed κ u)
    (l : List (Site d)) (hl : LegalK nbr (α0 d) (seedEnv seed κ) l) (x : Site d) :
    odoL κ l x ≤ u x := by
  induction l using List.reverseRecOn generalizing x with
  | nil => simp [jc]
  | append_singleton l a ih =>
    obtain ⟨hl', ha⟩ := (legalK_snoc _ _ _ _).1 hl
    have ih := ih hl'
    by_cases hx : x = a
    swap
    · rw [odoL_snoc_ne κ l hx]
      exact ih x
    subst hx
    cases hins : κ.1.2 x (l.count x) with
    | none =>
      rw [odoL_snoc_none κ l x hins]
      exact ih x
    | some e =>
      rw [odoL_snoc_self, jc_succ_some hins]
      by_contra hlt
      have hpos := inflow_pos_of_active (seedEnv seed κ) l hl' x ha
      have hc := particlesK (seedEnv seed κ) l hl' x
      rw [odoL_seedEnv, inflow_seedEnv] at hc hpos
      have hmono : inflow κ (odoL κ l) x ≤ inflow κ u x := inflow_mono κ ih x
      have hcount : 1 ≤ count (confL (α0 d) (seedEnv seed κ) l x) := by
        cases e : confL (α0 d) (seedEnv seed κ) l x with
        | none => simp [count]
        | some i =>
          rw [e] at ha
          have : 0 < i := by simpa [actives] using ha
          simp only [count]
          omega
      have hux := hu x
      have hlow := le_siteJumps seed κ x (show 0 < inflow κ u x by omega)
      have hn : odoL κ l x = jc (κ.1.2 x) (l.count x) := rfl
      -- the number of jumps so far is `L + a - 1`, the last arrival is in, and a sleep is due
      have h1 : odoL κ l x = u x := by omega
      have h2 : u x = inflow κ u x + ((seedEnv seed κ).1.1 x).toNat - 1 := by omega
      have h3 : count (confL (α0 d) (seedEnv seed κ) l x) = 1 := by omega
      have h4 : gapBit (κ.1.2 x) (odoL κ l x) = true := by
        have h5 : u x = siteJumps seed κ x (inflow κ u x) := hux
        unfold siteJumps at h5
        rw [ite_eq_right (by omega),
          show inflow κ u x + ((seedEnv seed κ).1.1 x).toNat - 1 = odoL κ l x by omega] at h5
        cases hg : gapBit (κ.1.2 x) (odoL κ l x)
        · rw [hg] at h5
          simp only [Bool.toNat_false, Nat.sub_zero] at h5
          omega
        · rfl
      have hjat : jumpAt (κ.1.2 x) (odoL κ l x) = l.count x :=
        jumpAt_jc (by rw [hins]; exact Option.some_ne_none e)
      unfold gapBit at h4
      rw [decide_eq_true_eq, hjat] at h4
      have hc0 : l.count x ≠ 0 := by omega
      have hprev : κ.1.2 x (l.count x - 1) = none := by
        by_contra hne
        obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 hne
        have h6 := jc_succ_some he'
        rw [show l.count x - 1 + 1 = l.count x by omega, ← hn] at h6
        have h7 : jumpAt (κ.1.2 x) (odoL κ l x - 1) = l.count x - 1 := by
          rw [show odoL κ l x - 1 = jc (κ.1.2 x) (l.count x - 1) by omega]
          exact jumpAt_jc hne
        rw [ite_eq_right (by omega), h7] at h4
        omega
      have hdz : DozingK (seedEnv seed κ) x (l.count x) := by
        unfold DozingK
        rw [ite_eq_right hc0, seedEnv_stack]
        exact hprev
      rcases (asleepK _ l hl' x).1 hdz with h' | h'
      · rw [h'] at ha
        simp [actives] at ha
      · omega

/-- Before any toppling only the origin has received a particle. -/
private lemma eq_zero_of_inflow_nil (κ : KEnv d) {x : Site d}
    (hx : 0 < inflow κ (odoL κ []) x) : x = 0 := by
  have h0 : odoL κ [] = 0 := by
    ext y
    simp [jc]
  by_contra h
  rw [h0] at hx
  simp [inflow, h] at hx

/-! ## A stabilizing list, if the number of jumps is finite -/

/-- The sites within `n` steps of the origin. -/
noncomputable def ballS (d : ℕ) : ℕ → Finset (Site d)
  | 0 => {0}
  | n + 1 => ballS d n ∪ (ballS d n ×ˢ Finset.univ).image fun p => nbr p.1 p.2

lemma ballS_mono : Monotone (ballS d) :=
  monotone_nat_of_le_succ fun _ => Finset.subset_union_left

lemma mem_ballS (κ : KEnv d) (l : List (Site d)) (hl : LegalK nbr (α0 d) κ l) (x : Site d)
    (hx : 0 < inflow κ (odoL κ l) x) : x ∈ ballS d (jumpCountK κ l) := by
  induction l using List.reverseRecOn generalizing x with
  | nil =>
    have h1 : x = 0 := eq_zero_of_inflow_nil κ hx
    exact ballS_mono (Nat.zero_le _) (by rw [h1]; exact Finset.mem_singleton_self 0)
  | append_singleton l a ih =>
    obtain ⟨hl', ha⟩ := (legalK_snoc _ _ _ _).1 hl
    have ih := ih hl'
    have hle : ∀ y, odoL κ l y ≤ odoL κ (l ++ [a]) y := fun y => by
      rw [odoL_apply, odoL_apply]
      exact Nat.count_monotone _ (by rw [List.count_append]; omega)
    have hsum : jumpCountK κ l ≤ jumpCountK κ (l ++ [a]) := by
      rw [← sum_odoL, ← sum_odoL]
      exact sum_mono hle
    cases hins : κ.1.2 a (l.count a) with
    | none =>
      rw [odoL_snoc_none κ l a hins] at hx
      exact ballS_mono hsum (ih x hx)
    | some e =>
      rw [inflow_snoc_some κ l a x e hins] at hx
      by_cases h : nbr a e = x ∧ κ.2 a (l.count a) = true
      swap
      · rw [ite_eq_right h, add_zero] at hx
        exact ballS_mono hsum (ih x hx)
      have hlt : jumpCountK κ l + 1 ≤ jumpCountK κ (l ++ [a]) := by
        rw [← sum_odoL, ← sum_odoL]
        have : (odoL κ l + Finsupp.single a 1).sum (fun _ n => n)
            = (odoL κ l).sum (fun _ n => n) + 1 := by
          rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl]
        rw [← this]
        have heq : odoL κ (l ++ [a]) = odoL κ l + Finsupp.single a 1 := by
          ext y
          rw [Finsupp.add_apply, Finsupp.single_apply]
          by_cases hy : y = a
          · subst hy
            rw [ite_eq_left rfl, odoL_snoc_self, jc_succ_some hins, odoL_apply]
          · rw [ite_eq_right (Ne.symm hy), add_zero, odoL_snoc_ne κ l hy]
        rw [heq]
      refine ballS_mono hlt ?_
      have hmem := ih a (inflow_pos_of_active κ l hl' a ha)
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, e), ?_, h.1⟩)
      exact Finset.mem_product.2 ⟨hmem, Finset.mem_univ _⟩

lemma exists_stable (κ : KEnv d) (hinf : ∀ x, {i | κ.1.2 x i ≠ none}.Infinite) (N : ℕ)
    (hN : ∀ l, LegalK nbr (α0 d) κ l → jumpCountK κ l ≤ N) :
    ∃ l, LegalK nbr (α0 d) κ l ∧ ∀ x, actives (confL (α0 d) κ l x) = 0 := by
  classical
  set M := ∑ y ∈ ballS d N, jumpAt (κ.1.2 y) N with hM
  have hlen : ∀ l, LegalK nbr (α0 d) κ l → l.length ≤ M := by
    intro l hl
    have hsub : l.toFinset ⊆ ballS d N := by
      intro x hx
      rw [List.mem_toFinset] at hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
      have hsplit : l.take k ++ [l[k]] ++ l.drop (k + 1) = l := by
        rw [List.take_concat_get' l k hk, List.take_append_drop]
      have hpre : LegalK nbr (α0 d) κ (l.take k) := by
        intro j hj
        have hj' : j < k := by
          rw [List.length_take] at hj
          omega
        have := hl j (by omega)
        rwa [List.getElem_take, List.take_take, min_eq_left hj'.le]
      have h1 := mem_ballS κ _ hpre _ (inflow_pos_of_active κ _ hpre _ (hl k hk))
      refine ballS_mono (le_trans ?_ (hN l hl)) h1
      rw [← sum_odoL, ← sum_odoL]
      refine sum_mono fun y => ?_
      rw [odoL_apply, odoL_apply]
      exact Nat.count_monotone _ ((List.take_sublist k l).count_le y)
    have hcount : ∀ y, l.count y ≤ jumpAt (κ.1.2 y) N := by
      intro y
      have h1 : jc (κ.1.2 y) (l.count y) ≤ N := by
        refine le_trans ?_ (hN l hl)
        rw [← sum_odoL, ← odoL_apply]
        exact apply_le_sum _ y
      by_contra hlt
      have h2 := Nat.count_monotone (fun i => κ.1.2 y i ≠ none)
        (show jumpAt (κ.1.2 y) N + 1 ≤ l.count y by omega)
      unfold jumpAt at h2
      rw [Nat.count_nth_succ_of_infinite (hinf y)] at h2
      unfold jc at h1
      omega
    calc l.length = ∑ y ∈ l.toFinset, l.count y := (List.sum_toFinset_count_eq_length l).symm
      _ ≤ ∑ y ∈ l.toFinset, jumpAt (κ.1.2 y) N := Finset.sum_le_sum fun y _ => hcount y
      _ ≤ M := Finset.sum_le_sum_of_subset hsub
  -- a legal list of the largest length
  let P : ℕ → Prop := fun n => ∃ l, LegalK nbr (α0 d) κ l ∧ l.length = n
  have h0 : P 0 := ⟨[], legalK_nil _ _, rfl⟩
  obtain ⟨l, hl, hlen'⟩ : P (Nat.findGreatest P M) :=
    Nat.findGreatest_spec (Nat.zero_le M) h0
  refine ⟨l, hl, fun x => ?_⟩
  by_contra hx
  have hl1 : LegalK nbr (α0 d) κ (l ++ [x]) :=
    (legalK_snoc _ _ _ _).2 ⟨hl, Nat.pos_of_ne_zero hx⟩
  have h1 : (l ++ [x]).length ≤ Nat.findGreatest P M :=
    Nat.le_findGreatest (hlen _ hl1) ⟨_, hl1, rfl⟩
  rw [List.length_append, List.length_singleton] at h1
  omega

/-- At a stabilizing list the numbers of jumps are at least what the arrivals ask for. -/
lemma siteJumps_le_of_stable (seed : Bool) (κ : KEnv d)
    (hinf : ∀ x, {i | κ.1.2 x i ≠ none}.Infinite) (l : List (Site d))
    (hl : LegalK nbr (α0 d) (seedEnv seed κ) l)
    (hs : ∀ x, actives (confL (α0 d) (seedEnv seed κ) l x) = 0) (x : Site d) :
    siteJumps seed κ x (inflow κ (odoL κ l) x) ≤ odoL κ l x := by
  have hc := particlesK (seedEnv seed κ) l hl x
  rw [odoL_seedEnv, inflow_seedEnv] at hc
  have hup := siteJumps_le seed κ x (inflow κ (odoL κ l) x)
  cases e : confL (α0 d) (seedEnv seed κ) l x with
  | some i =>
    have hi : i = 0 := by
      have := hs x
      rwa [e] at this
    rw [e, hi] at hc
    simp only [count] at hc
    omega
  | none =>
    rw [e] at hc
    simp only [count] at hc
    have hdz := (asleepK _ l hl x).2 e
    unfold DozingK at hdz
    by_cases hL : inflow κ (odoL κ l) x = 0
    · simp [hL, siteJumps]
    have hb := Bool.toNat_le ((seedEnv seed κ).1.1 x)
    split_ifs at hdz with hc0
    · exfalso
      rw [confL_nil] at hdz
      split_ifs at hdz with hx hb1 hb1
      all_goals first
        | (simp [arrive] at hdz; done)
        | skip
      have : odoL κ l x = 0 := by simp [hc0, jc]
      have h1 : ((seedEnv seed κ).1.1 x).toNat = 1 := by rw [hb1]; rfl
      omega
    · rw [seedEnv_stack] at hdz
      unfold siteJumps
      rw [ite_eq_right hL,
        show inflow κ (odoL κ l) x + ((seedEnv seed κ).1.1 x).toNat - 1 = odoL κ l x by omega]
      have hg : gapBit (κ.1.2 x) (odoL κ l x) = true := by
        set n := odoL κ l x with hn
        have h1 : jc (κ.1.2 x) (l.count x - 1) = n := by
          have h2 := jc_succ_none hdz
          rw [show l.count x - 1 + 1 = l.count x by omega, ← odoL_apply, ← hn] at h2
          exact h2.symm
        have h3 : l.count x ≤ jumpAt (κ.1.2 x) n := by
          have h4 : Nat.count (fun i => κ.1.2 x i ≠ none) (l.count x) ≤ n := by
            rw [hn, odoL_apply, jc]
          exact (Nat.count_le_iff_le_nth (p := fun i => κ.1.2 x i ≠ none) (hinf x)).1 h4
        unfold gapBit
        rw [decide_eq_true_eq]
        split_ifs with hn0
        · omega
        · have h5 : jumpAt (κ.1.2 x) (n - 1) < l.count x - 1 := by
            refine Nat.nth_lt_of_lt_count ?_
            change n - 1 < jc (κ.1.2 x) (l.count x - 1)
            omega
          omega
      rw [hg]
      simp only [Bool.toNat_true]
      omega

lemma isOdo_of_stable (seed : Bool) (κ : KEnv d)
    (hinf : ∀ x, {i | κ.1.2 x i ≠ none}.Infinite) (l : List (Site d))
    (hl : LegalK nbr (α0 d) (seedEnv seed κ) l)
    (hs : ∀ x, actives (confL (α0 d) (seedEnv seed κ) l x) = 0) :
    IsOdo seed κ (odoL κ l) := by
  classical
  -- the least total among the vectors below `odoL` which ask for no more than they have
  let P : ℕ → Prop := fun n => ∃ w : Site d →₀ ℕ, (∀ x, w x ≤ odoL κ l x) ∧
    (∀ x, siteJumps seed κ x (inflow κ w x) ≤ w x) ∧ (w.sum fun _ m => m) = n
  have hP : ∃ n, P n := ⟨_, odoL κ l, fun _ => le_rfl,
    siteJumps_le_of_stable seed κ hinf l hl hs, rfl⟩
  obtain ⟨w, hw1, hw2, hw3⟩ := Nat.find_spec hP
  let w' : Site d →₀ ℕ := Finsupp.onFinset w.support
    (fun x => siteJumps seed κ x (inflow κ w x)) fun x hx => by
      rw [Finsupp.mem_support_iff]
      intro h
      have := hw2 x
      omega
  have hle : ∀ x, w' x ≤ w x := hw2
  have hsum : (w'.sum fun _ m => m) = (w.sum fun _ m => m) := by
    refine le_antisymm (sum_mono hle) ?_
    rw [hw3]
    exact Nat.find_min' hP ⟨w', fun x => (hle x).trans (hw1 x),
      fun x => siteJumps_mono seed κ x (inflow_mono κ hle x), rfl⟩
  have heq : ∀ x, w' x = w x := eq_of_le_sum hle hsum.ge
  have hw : IsOdo seed κ w := fun x => (heq x).symm
  have h : odoL κ l = w := Finsupp.ext fun x =>
    le_antisymm (odoL_le_solution seed κ w hw l hl x) (hw1 x)
  rwa [h]

/-! ## The two equalities -/

lemma visited_of_inflow (κ : KEnv d) (l : List (Site d)) (hl : LegalK nbr (α0 d) κ l)
    (x : Site d) (hx : 0 < inflow κ (odoL κ l) x) : x ∈ VisitedK nbr (α0 d) κ := by
  induction l using List.reverseRecOn with
  | nil =>
    have h1 : x = 0 := eq_zero_of_inflow_nil κ hx
    refine ⟨[], legalK_nil _ _, ?_⟩
    change 0 < actives (confL (α0 d) κ [] x)
    rw [confL_nil, ite_eq_left h1]
    cases κ.1.1 x <;> simp [arrive, actives]
  | append_singleton l a ih =>
    have hl' := ((legalK_snoc _ _ _ _).1 hl).1
    cases hins : κ.1.2 a (l.count a) with
    | none =>
      rw [odoL_snoc_none κ l a hins] at hx
      exact ih hl' hx
    | some e =>
      rw [inflow_snoc_some κ l a x e hins] at hx
      by_cases h : nbr a e = x ∧ κ.2 a (l.count a) = true
      swap
      · rw [ite_eq_right h, add_zero] at hx
        exact ih hl' hx
      refine ⟨l ++ [a], hl, ?_⟩
      change 0 < actives (confL (α0 d) κ (l ++ [a]) x)
      have hne := nbr_ne a e
      rw [confL_snoc, hins, ← h.1, h.2]
      simp only [useK, ite_true, Function.update_self]
      cases Function.update (confL (α0 d) κ l) a (some (actives (confL (α0 d) κ l a) - 1))
        (nbr a e) <;> simp [arrive, actives]

end ArwHighDim.Seeded
