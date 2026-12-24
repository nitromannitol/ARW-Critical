/-
Facts about the walk which jumps along the direction stacks until it leaves `{1, ..., n}`.
No probability here.
-/
import ArwInterface.ConsPieces

namespace ArwInterface

/-- The direction stacks which are left when `c j` signs have been used at each `j`. -/
def shiftSig (c : ℕ → ℕ) (σ : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun j k => σ j (k + c j)

lemma walkPath_zero (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) :
    walkPath n σ x c 0 = (x, c) := rfl

lemma walkPath_succ (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) (t : ℕ) :
    walkPath n σ x c (t + 1) = walkStep n σ (walkPath n σ x c t) := by
  simp only [walkPath, Function.iterate_succ_apply']

/-- The first step first. -/
lemma walkPath_succ_first (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) (t : ℕ) :
    walkPath n σ x c (t + 1)
      = walkPath n σ (walkStep n σ (x, c)).1 (walkStep n σ (x, c)).2 t := by
  simp only [walkPath, Function.iterate_succ_apply, Prod.mk.eta]

lemma walkPath_shift (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) (t : ℕ) :
    walkPath n σ x c t = ((walkPath n (shiftSig c σ) x 0 t).1,
      c + (walkPath n (shiftSig c σ) x 0 t).2) := by
  induction t with
  | zero => simp [walkPath_zero]
  | succ t ih =>
    rw [walkPath_succ, walkPath_succ, ih]
    generalize walkPath n (shiftSig c σ) x 0 t = q
    obtain ⟨p, d⟩ := q
    by_cases hp : p ∈ Finset.Icc 1 n
    · have hs : σ p (c p + d p) = shiftSig c σ p (d p) := by
        simp [shiftSig, Nat.add_comm]
      simp only [walkStep, ite_eq_left hp, Pi.add_apply, hs, Prod.mk.injEq, true_and]
      funext j
      by_cases hj : j = p
      · subst hj
        simp [Nat.add_assoc]
      · simp [Function.update_of_ne hj]
    · simp only [walkStep, ite_eq_right hp]

lemma walkEnds_shift (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) :
    WalkEnds n σ x c ↔ WalkEnds n (shiftSig c σ) x 0 := by
  unfold WalkEnds
  refine exists_congr fun t => ?_
  rw [walkPath_shift]

lemma walkAfter_shift (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) :
    walkAfter n σ x c = c + walkAfter n (shiftSig c σ) x 0 := by
  classical
  by_cases h : WalkEnds n σ x c
  · have h' := (walkEnds_shift n σ x c).1 h
    have hf : Nat.find h = Nat.find h' :=
      Nat.find_congr' fun {t} => by rw [walkPath_shift]
    unfold walkAfter
    rw [dite_eq_left h, dite_eq_left h', hf, walkPath_shift]
  · have h' := mt (walkEnds_shift n σ x c).2 h
    unfold walkAfter
    rw [dite_eq_right h, dite_eq_right h', add_zero]

lemma le_walkAfter (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) : c ≤ walkAfter n σ x c := by
  rw [walkAfter_shift]
  exact le_self_add

/-! ### Lists of particles -/

lemma usedAfter_nil (n : ℕ) (σ : ℕ → ℕ → ℤ) : usedAfter n σ [] = 0 := rfl

lemma usedAfter_concat (n : ℕ) (σ : ℕ → ℕ → ℤ) (l : List ℕ) (x : ℕ) :
    usedAfter n σ (l ++ [x]) = walkAfter n σ x (usedAfter n σ l) := by
  simp only [usedAfter, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma usedAfter_take_succ (n : ℕ) (σ : ℕ → ℕ → ℤ) (l : List ℕ) (r : ℕ) (h : r < l.length) :
    usedAfter n σ (l.take (r + 1)) = usedAfter n σ (l.take r)
      + walkAfter n (shiftSig (usedAfter n σ (l.take r)) σ) l[r] 0 := by
  rw [List.take_succ_eq_append_getElem h, usedAfter_concat, walkAfter_shift]

lemma visits_singleton (n : ℕ) (σ : ℕ → ℕ → ℤ) (x j : ℕ) :
    visits n σ [x] 0 j = walkAfter n σ x 0 j := by
  have h : usedAfter n σ [x] = walkAfter n σ x 0 := rfl
  simp [visits, h, usedAfter_nil]

/-- The visits of one particle of the list are the visits of a single walk on the stacks which are
left to it. -/
lemma visits_eq_single (n : ℕ) (σ : ℕ → ℕ → ℤ) (l : List ℕ) (r j : ℕ) (h : r < l.length) :
    visits n σ l r j
      = visits n (shiftSig (usedAfter n σ (l.take r)) σ) [l[r]] 0 j := by
  rw [visits_singleton, visits, usedAfter_take_succ n σ l r h, Pi.add_apply,
    Nat.add_sub_cancel_left]

lemma usedAfter_take_mono (n : ℕ) (σ : ℕ → ℕ → ℤ) (l : List ℕ) (j : ℕ) :
    Monotone fun r => usedAfter n σ (l.take r) j := by
  refine monotone_nat_of_le_succ fun r => ?_
  by_cases h : r < l.length
  · rw [usedAfter_take_succ n σ l r h]
    exact Nat.le_add_right _ _
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

lemma usedAfter_eq_sum_visits (n : ℕ) (σ : ℕ → ℕ → ℤ) (l : List ℕ) (j : ℕ) :
    usedAfter n σ l j = ∑ r ∈ Finset.range l.length, visits n σ l r j := by
  unfold visits
  rw [Finset.sum_range_tsub (usedAfter_take_mono n σ l j)]
  simp [usedAfter_nil]

/-! ### The walk reads only the signs which it uses -/

lemma walkPath_counts_mono (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) :
    Monotone fun t => (walkPath n σ x c t).2 := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [walkPath_succ]
  generalize walkPath n σ x c t = q
  obtain ⟨p, d⟩ := q
  unfold walkStep
  split_ifs
  · intro j
    by_cases hj : j = p
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  · exact le_rfl

/-- A particle which has left stays where it is. -/
lemma walkPath_of_exit (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) {T t : ℕ}
    (hT : (walkPath n σ x c T).1 ∉ Finset.Icc 1 n) (h : T ≤ t) :
    walkPath n σ x c t = walkPath n σ x c T := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    rw [walkPath_succ, ih]
    unfold walkStep
    rw [ite_eq_right hT]

lemma walkAfter_eq_of_exit (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) {t : ℕ}
    (ht : (walkPath n σ x c t).1 ∉ Finset.Icc 1 n) :
    walkAfter n σ x c = (walkPath n σ x c t).2 := by
  classical
  have h : WalkEnds n σ x c := ⟨t, ht⟩
  unfold walkAfter
  rw [dite_eq_left h,
    walkPath_of_exit n σ x c (Nat.find_spec h) (Nat.find_min' h ht)]

lemma counts_le_walkAfter (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ)
    (h : WalkEnds n σ x c) (t : ℕ) : (walkPath n σ x c t).2 ≤ walkAfter n σ x c := by
  obtain ⟨T, hT⟩ := h
  rw [walkAfter_eq_of_exit n σ x c hT]
  rcases le_total t T with h | h
  · exact walkPath_counts_mono n σ x c h
  · rw [walkPath_of_exit n σ x c hT h]

/-- Two families of stacks which agree on the signs used by the first one give the same walk. -/
lemma walkPath_congr (n : ℕ) (σ σ' : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) (h : WalkEnds n σ x c)
    (hag : ∀ j k, k < walkAfter n σ x c j → σ' j k = σ j k) (t : ℕ) :
    walkPath n σ' x c t = walkPath n σ x c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hle := counts_le_walkAfter n σ x c h (t + 1)
    rw [walkPath_succ n σ' x c t, ih, walkPath_succ n σ x c t]
    rw [walkPath_succ n σ x c t] at hle
    revert hle
    generalize walkPath n σ x c t = q
    obtain ⟨p, d⟩ := q
    intro hle
    unfold walkStep at hle ⊢
    by_cases hp : p ∈ Finset.Icc 1 n
    · rw [ite_eq_left hp] at hle
      have hlt : d p < walkAfter n σ x c p := by
        have := hle p
        simp at this
        omega
      simp only [ite_eq_left hp, hag p (d p) hlt]
    · simp only [ite_eq_right hp]

lemma walk_congr (n : ℕ) (σ σ' : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) (h : WalkEnds n σ x c)
    (hag : ∀ j k, k < walkAfter n σ x c j → σ' j k = σ j k) :
    WalkEnds n σ' x c ∧ walkAfter n σ' x c = walkAfter n σ x c := by
  have hp := walkPath_congr n σ σ' x c h hag
  obtain ⟨T, hT⟩ := h
  have hT' : (walkPath n σ' x c T).1 ∉ Finset.Icc 1 n := by rwa [hp]
  refine ⟨⟨T, hT'⟩, ?_⟩
  rw [walkAfter_eq_of_exit n σ' x c hT', walkAfter_eq_of_exit n σ x c hT, hp]

lemma allWalksEnd_concat (n : ℕ) (σ : ℕ → ℕ → ℤ) (l : List ℕ) (x : ℕ) :
    AllWalksEnd n σ (l ++ [x]) ↔ AllWalksEnd n σ l ∧ WalkEnds n σ x (usedAfter n σ l) := by
  constructor
  · intro h
    refine ⟨fun r hr => ?_, ?_⟩
    · have := h r (by simp; omega)
      rwa [List.getElem_append_left hr, List.take_append_of_le_length hr.le] at this
    · have := h l.length (by simp)
      simpa using this
  · rintro ⟨h, hx⟩ r hr
    rcases Nat.lt_or_ge r l.length with hr' | hr'
    · rw [List.getElem_append_left hr', List.take_append_of_le_length hr'.le]
      exact h r hr'
    · have : r = l.length := by
        simp at hr
        omega
      subst this
      simpa using hx

/-- The same for a list of particles. -/
lemma usedAfter_congr (n : ℕ) (σ σ' : ℕ → ℕ → ℤ) (l : List ℕ) (h : AllWalksEnd n σ l)
    (hag : ∀ j k, k < usedAfter n σ l j → σ' j k = σ j k) :
    AllWalksEnd n σ' l ∧ usedAfter n σ' l = usedAfter n σ l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun r hr => absurd hr (by simp), rfl⟩
  | append_singleton l x ih =>
    obtain ⟨hl, hx⟩ := (allWalksEnd_concat n σ l x).1 h
    rw [usedAfter_concat] at hag
    obtain ⟨hl', he⟩ := ih hl fun j k hk =>
      hag j k (hk.trans_le (le_walkAfter n σ x (usedAfter n σ l) j))
    obtain ⟨hx', he'⟩ := walk_congr n σ σ' x (usedAfter n σ l) hx hag
    refine ⟨(allWalksEnd_concat n σ' l x).2 ⟨hl', he ▸ hx'⟩, ?_⟩
    rw [usedAfter_concat, usedAfter_concat, he, he']

/-! ### No sign is used outside the interval -/

lemma walkPath_counts_outside (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) {j : ℕ}
    (hj : j ∉ Finset.Icc 1 n) (t : ℕ) : (walkPath n σ x c t).2 j = c j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [walkPath_succ, ← ih]
    generalize walkPath n σ x c t = q
    obtain ⟨p, d⟩ := q
    unfold walkStep
    split_ifs with hp
    · have : j ≠ p := fun e => hj (e ▸ hp)
      simp [Function.update_of_ne this]
    · rfl

lemma walkAfter_outside (n : ℕ) (σ : ℕ → ℕ → ℤ) (x : ℕ) (c : ℕ → ℕ) {j : ℕ}
    (hj : j ∉ Finset.Icc 1 n) : walkAfter n σ x c j = c j := by
  unfold walkAfter
  split_ifs
  · exact walkPath_counts_outside n σ x c hj _
  · rfl

lemma usedAfter_outside (n : ℕ) (σ : ℕ → ℕ → ℤ) (l : List ℕ) {j : ℕ}
    (hj : j ∉ Finset.Icc 1 n) : usedAfter n σ l j = 0 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => rw [usedAfter_concat, walkAfter_outside n σ x _ hj, ih]

end ArwInterface
