/-
The number of jumps of a site after a legal list which leaves it stable, in terms of the number of
arrivals. At a held site one particle stays. Elsewhere the site ends asleep exactly when the first
instruction after all jumps but the last possible one is a sleep.
-/
import LongRange.StageBModelPieces

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace GapCountFacts

variable {V : Type} [DecidableEq V]

lemma arrivals_snoc (s : MStacks V) (l : List V) (b x : V) :
    arrivals s (l ++ [b]) x
      = arrivals s l x + (if s b (l.count b) = some (some x) then 1 else 0) := by
  have hT : ∀ l' : List V, l'.toFinset ⊆ insert b l.toFinset → arrivals s l' x
      = ∑ y ∈ insert b l.toFinset,
          ((Finset.range (l'.count y)).filter fun j => s y j = some (some x)).card := by
    intro l' h
    refine Finset.sum_subset h fun y _ hy => ?_
    rw [List.count_eq_zero.2 fun H => hy (List.mem_toFinset.2 H)]
    simp
  have key : ∀ y, ((Finset.range ((l ++ [b]).count y)).filter fun j => s y j = some (some x)).card
      = ((Finset.range (l.count y)).filter fun j => s y j = some (some x)).card
        + (if y = b then if s b (l.count b) = some (some x) then 1 else 0 else 0) := by
    intro y
    by_cases hy : y = b
    · subst hy
      rw [List.count_append, List.count_singleton_self, Finset.range_add_one, Finset.filter_insert,
        ite_eq_left rfl]
      split
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    · rw [List.count_append, List.count_singleton, ite_eq_right (by simpa using Ne.symm hy),
        add_zero, ite_eq_right hy, add_zero]
  rw [hT (l ++ [b]) (by intro y; simp), hT l (Finset.subset_insert _ _),
    Finset.sum_congr rfl fun y _ => key y, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_insert_self _ _)]

lemma arrivals_le (s : MStacks V) (l l' : List V) (x : V) :
    arrivals s l x ≤ arrivals s (l ++ l') x := by
  induction l' using List.reverseRecOn with
  | nil => simp
  | append_singleton l' b ih =>
    rw [← List.append_assoc, arrivals_snoc]
    exact ih.trans (Nat.le_add_right _ _)

/-- A move elsewhere which does not jump to `x` leaves the state of `x`. -/
lemma move_other {b x : V} (hb : b ≠ x) (m : Move V) (hm : m ≠ some (some x)) (η : Conf V) :
    move b m η x = η x := by
  rcases m with _ | _ | z
  · show attempt η b x = η x
    simp [attempt, Ne.symm hb]
  · show leave η b x = η x
    simp [leave, Ne.symm hb]
  · have hz : x ≠ z := fun h => hm (by rw [h])
    show jump η b z x = η x
    simp [jump, leave, hz, Ne.symm hb]

/-- A jump to `x` leaves a particle which is not asleep. -/
lemma move_to (b x : V) (η : Conf V) :
    ∃ n, move b (some (some x)) η x = some (n + 1) := by
  show ∃ n, jump η b x x = some (n + 1)
  rw [jump, Function.update_self]
  cases leave η b x with
  | none => exact ⟨1, rfl⟩
  | some k => exact ⟨k, rfl⟩

variable (hR : RunPiece) (s : MStacks V) (η : Conf V) (θ : V → ℕ∞) (hθ : ∀ x, 1 ≤ θ x)
include hR

lemma legal_left (l l' : List V) (h : TLegal θ s η (l ++ l')) : TLegal θ s η l := by
  induction l' using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton l' b ih =>
    rw [← List.append_assoc] at h
    exact ih (((hR V s η).2.2.1 θ _ b).1 h).1

include hθ

/-- A site without an active particle which receives nothing more is left as it is. -/
lemma frozen (x : V) (l l' : List V) (h : TLegal θ s η (l ++ l'))
    (h0 : actives ((mrun s η l).1 x) = 0) (ha : arrivals s (l ++ l') x = arrivals s l x) :
    (mrun s η (l ++ l')).1 x = (mrun s η l).1 x ∧ (l ++ l').count x = l.count x := by
  induction l' using List.reverseRecOn with
  | nil => simp
  | append_singleton l' b ih =>
    rw [← List.append_assoc] at h ha ⊢
    obtain ⟨h1, h2⟩ := ((hR V s η).2.2.1 θ _ b).1 h
    rw [arrivals_snoc] at ha
    have hle := arrivals_le s l l' x
    have hm : s b ((l ++ l').count b) ≠ some (some x) := by
      intro e
      rw [ite_eq_left e] at ha
      omega
    rw [ite_eq_right hm, add_zero] at ha
    obtain ⟨i1, i2⟩ := ih h1 ha
    have hb : b ≠ x := by
      rintro rfl
      rw [i1, h0] at h2
      exact absurd ((hθ b).trans h2) (by simp)
    refine ⟨?_, ?_⟩
    · rw [(hR V s η).2.1, move_other hb _ hm, i1]
    · rw [List.count_append, List.count_singleton, ite_eq_right (by simpa using hb), add_zero, i2]

omit hθ in
/-- A sleeper was asleep from the start, or the last instruction used there was a sleep. -/
lemma asleep (x : V) (l : List V) (h : TLegal θ s η l) (h0 : (mrun s η l).1 x = none) :
    (l.count x = 0 ∧ η x = none ∧ arrivals s l x = 0) ∨
      ∃ k, l.count x = k + 1 ∧ s x k = none := by
  induction l using List.reverseRecOn with
  | nil => exact Or.inl ⟨rfl, h0, by simp [arrivals]⟩
  | append_singleton l b ih =>
    obtain ⟨h1, h2⟩ := ((hR V s η).2.2.1 θ l b).1 h
    rw [(hR V s η).2.1] at h0
    have hm : s b (l.count b) ≠ some (some x) := by
      intro e
      rw [e] at h0
      obtain ⟨n, hn⟩ := move_to b x (mrun s η l).1
      rw [hn] at h0
      exact absurd h0 (by simp)
    by_cases hb : b = x
    · subst hb
      right
      refine ⟨l.count b, by simp, ?_⟩
      rcases hc : s b (l.count b) with _ | _ | z
      · rfl
      · rw [hc] at h0
        change leave (mrun s η l).1 b b = none at h0
        simp [leave] at h0
      · rw [hc] at h0 hm
        have hz : b ≠ z := fun e => hm (by rw [e])
        change jump (mrun s η l).1 b z b = none at h0
        simp [jump, leave, hz] at h0
    · rw [move_other hb _ hm] at h0
      have hc : (l ++ [b]).count x = l.count x := by
        rw [List.count_append, List.count_singleton, ite_eq_right (by simpa using hb), add_zero]
      rw [hc, arrivals_snoc, ite_eq_right hm, add_zero]
      exact ih h1 h0

end GapCountFacts

open GapCountFacts in
theorem GapCountPiece_holds : GapCountPiece := by
  intro hR
  refine ⟨fun b a n => ⟨?_, ?_⟩, ?_⟩
  · unfold gapCount
    by_cases hn : n = 0
    · simp [hn]
    rw [ite_eq_right hn, ite_eq_right (Nat.succ_ne_zero n),
      show n + 1 + a.toNat - 1 = n + a.toNat by omega]
    have := Bool.toNat_le (b (n + a.toNat))
    omega
  · unfold gapCount
    by_cases hn : n = 0
    · simp [hn]
    rw [ite_eq_right hn, ite_eq_right hn]
    have := Bool.toNat_le (b (n + true.toNat - 1))
    simp only [Bool.toNat_false, Bool.toNat_true] at this ⊢
    omega
  intro V _ s β a S l x hl hst
  have hθ : ∀ y, 1 ≤ held S y := by
    intro y
    unfold held
    split
    · exact one_le_two
    · exact le_rfl
  have hinit : ArwMonotonicity.count (initConf β a x) = β x + (a x).toNat := by
    unfold initConf
    by_cases h : β x = 0
    · rw [ite_eq_left h]
      cases a x <;> simp [ArwMonotonicity.count, h]
    · rw [ite_eq_right h]
      cases a x <;> simp [ArwMonotonicity.count]
  have bal : ∀ l', TLegal (held S) s (initConf β a) l' →
      ArwMonotonicity.count ((mrun s (initConf β a) l').1 x) + departures s x (l'.count x)
        = β x + (a x).toNat + arrivals s l' x := by
    intro l' hl'
    rw [(hR V s (initConf β a)).2.2.2.1 (held S) l' hθ hl' x, hinit]
  have hbal := bal l hl
  unfold gapCount
  by_cases hm : β x + arrivals s l x = 0
  · rw [ite_eq_left hm]
    have h0 : actives (initConf β a x) = 0 := by
      unfold initConf
      rw [ite_eq_left (by omega : β x = 0)]
      cases a x <;> rfl
    have h := frozen hR s (initConf β a) (held S) hθ x [] l hl h0
      (by
        have : arrivals s ([] : List V) x = 0 := by simp [arrivals]
        rw [List.nil_append, this]
        omega)
    rw [List.nil_append, List.count_nil] at h
    rw [h.2]
    simp [departures]
  rw [ite_eq_right hm]
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    have keep : ∀ l', TLegal (held S) s (initConf β a) l' → 1 ≤ β x + arrivals s l' x →
        1 ≤ ArwMonotonicity.count ((mrun s (initConf β a) l').1 x) := by
      intro l'
      induction l' using List.reverseRecOn with
      | nil =>
        intro _ h
        have : arrivals s ([] : List V) x = 0 := by simp [arrivals]
        change 1 ≤ ArwMonotonicity.count (initConf β a x)
        omega
      | append_singleton l' b ih =>
        intro hl' h
        obtain ⟨h1, h2⟩ := ((hR V s _).2.2.1 _ l' b).1 hl'
        rw [(hR V s _).2.1]
        by_cases hmx : s b (l'.count b) = some (some x)
        · obtain ⟨n, hn⟩ := move_to b x (mrun s (initConf β a) l').1
          rw [hmx, hn]
          exact Nat.succ_le_succ (Nat.zero_le _)
        by_cases hb : b = x
        · subst hb
          rw [held, ite_eq_left hx] at h2
          have h2' : 2 ≤ actives ((mrun s (initConf β a) l').1 b) := by exact_mod_cast h2
          obtain ⟨n, hn⟩ : ∃ n, (mrun s (initConf β a) l').1 b = some (n + 2) := by
            cases hc : (mrun s (initConf β a) l').1 b with
            | none => rw [hc] at h2'; simp [actives] at h2'
            | some k =>
              rw [hc] at h2'
              change 2 ≤ k at h2'
              exact ⟨k - 2, by congr 1; omega⟩
          rcases hc : s b (l'.count b) with _ | _ | z
          · change 1 ≤ ArwMonotonicity.count (attempt (mrun s (initConf β a) l').1 b b)
            simp [attempt, hn, sleepTry, ArwMonotonicity.count]
          · change 1 ≤ ArwMonotonicity.count (leave (mrun s (initConf β a) l').1 b b)
            simp [leave, hn, actives, ArwMonotonicity.count]
          · have hz : b ≠ z := fun e => hmx (by rw [hc, e])
            change 1 ≤ ArwMonotonicity.count (jump (mrun s (initConf β a) l').1 b z b)
            simp [jump, leave, hz, hn, actives, ArwMonotonicity.count]
        · rw [move_other hb _ hmx]
          rw [arrivals_snoc, ite_eq_right hmx, add_zero] at h
          exact ih h1 h
    have h1 := keep l hl (by omega)
    have h2 : ArwMonotonicity.count ((mrun s (initConf β a) l).1 x) ≤ 1 := by
      rw [held, ite_eq_left hx] at hst
      have : actives ((mrun s (initConf β a) l).1 x) < 2 := by exact_mod_cast hst
      cases hc : (mrun s (initConf β a) l).1 x with
      | none => exact le_rfl
      | some k =>
        rw [hc] at this
        change k < 2 at this
        change k ≤ 1
        omega
    simp only [Bool.toNat_true]
    omega
  rw [ite_eq_right hx]
  -- the jumps of `x` are counted by `Nat.count`
  set P : ℕ → Prop := fun i => s x i ≠ none with hP
  have hdep : ∀ n, departures s x n = Nat.count P n := fun n => by
    rw [Nat.count_eq_card_filter_range]
    rfl
  have pos : ∀ j k, j ≤ Nat.count P k →
      Nat.count P (if j = 0 then 0 else Nat.nth P (j - 1) + 1) = j
        ∧ (if j = 0 then 0 else Nat.nth P (j - 1) + 1) ≤ k := by
    intro j k hj
    cases j with
    | zero => simp
    | succ j =>
      have hlt : Nat.nth P j < k := Nat.nth_lt_of_lt_count (by omega)
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      refine ⟨Nat.count_nth_succ fun hf => ?_, hlt⟩
      have := Nat.count_le_card hf k
      omega
  have h0 : actives ((mrun s (initConf β a) l).1 x) = 0 := by
    rw [held, ite_eq_right hx] at hst
    have : actives ((mrun s (initConf β a) l).1 x) < 1 := by exact_mod_cast hst
    omega
  cases hc : (mrun s (initConf β a) l).1 x with
  | none =>
    rw [hc] at hbal
    change 1 + departures s x (l.count x) = _ at hbal
    have hj : β x + arrivals s l x + (a x).toNat - 1 = departures s x (l.count x) := by omega
    rw [hj]
    obtain ⟨-, hi, ha⟩ | ⟨k, hk, hsk⟩ := asleep hR s _ (held S) x l hl hc
    · have : β x = 0 := by
        by_contra h
        rw [initConf, ite_eq_right h] at hi
        exact absurd hi (by simp)
      omega
    have hb : gapBit (s x) (departures s x (l.count x)) = true := by
      have hsame : Nat.count P (k + 1) = Nat.count P k :=
        Nat.count_succ_eq_count (by simp [hP, hsk])
      rw [hdep, hk, hsame]
      obtain ⟨q1, q2⟩ := pos (Nat.count P k) k le_rfl
      unfold gapBit
      change (s x (if Nat.count P k = 0 then 0 else Nat.nth P (Nat.count P k - 1) + 1)).isNone = true
      set q := if Nat.count P k = 0 then 0 else Nat.nth P (Nat.count P k - 1) + 1 with hq
      rw [Option.isNone_iff_eq_none]
      by_contra hne
      have h1 : Nat.count P (q + 1) = Nat.count P q + 1 := Nat.count_succ_eq_succ_count (p := P) hne
      have h2 := Nat.count_monotone P (show q + 1 ≤ k + 1 by omega)
      omega
    rw [hb]
    simp only [Bool.toNat_true]
    omega
  | some n =>
    rw [hc] at h0 hbal
    change n = 0 at h0
    subst h0
    change 0 + departures s x (l.count x) = _ at hbal
    have hb : gapBit (s x) (β x + arrivals s l x + (a x).toNat - 1) = false := by
      rw [Bool.eq_false_iff]
      intro hb
      set j := β x + arrivals s l x + (a x).toNat - 1 with hj
      have hjk : j + 1 = Nat.count P (l.count x) := by rw [← hdep]; omega
      obtain ⟨q1, q2⟩ := pos j (l.count x) (by omega)
      unfold gapBit at hb
      change (s x (if j = 0 then 0 else Nat.nth P (j - 1) + 1)).isNone = true at hb
      set q := if j = 0 then 0 else Nat.nth P (j - 1) + 1 with hq
      rw [Option.isNone_iff_eq_none] at hb
      have hqk : q < l.count x := by
        refine lt_of_le_of_ne q2 fun e => ?_
        rw [e] at q1
        omega
      -- the toppling of `x` which uses instruction `q`
      have split : ∀ l : List V, q < l.count x →
          ∃ l₁ l₂, l = l₁ ++ [x] ++ l₂ ∧ l₁.count x = q := by
        intro l
        induction l using List.reverseRecOn with
        | nil => simp
        | append_singleton l b ih =>
          intro h
          by_cases h' : q < l.count x
          · obtain ⟨l₁, l₂, e, hq⟩ := ih h'
            exact ⟨l₁, l₂ ++ [b], by rw [e, List.append_assoc], hq⟩
          · rw [List.count_append, List.count_singleton] at h
            split at h
            · rename_i hbx
              have hbx : b = x := by simpa using hbx
              exact ⟨l, [], by rw [hbx, List.append_nil], by omega⟩
            · omega
      obtain ⟨l₁, l₂, e, hl₁⟩ := split l hqk
      have hlegal : TLegal (held S) s (initConf β a) (l₁ ++ [x]) :=
        legal_left hR s _ (held S) _ l₂ (e ▸ hl)
      obtain ⟨h1, h2⟩ := ((hR V s _).2.2.1 _ l₁ x).1 hlegal
      have hact : 1 ≤ actives ((mrun s (initConf β a) l₁).1 x) := by
        exact_mod_cast (hθ x).trans h2
      have hb1 := bal l₁ h1
      rw [hl₁, hdep, q1] at hb1
      have hmono : arrivals s (l₁ ++ [x]) x ≤ arrivals s l x := by
        rw [e]
        exact arrivals_le _ _ _ _
      have hsn : arrivals s (l₁ ++ [x]) x = arrivals s l₁ x := by
        rw [arrivals_snoc, hl₁, hb]
        simp
      obtain ⟨hone, harr⟩ : (mrun s (initConf β a) l₁).1 x = some 1
          ∧ arrivals s l₁ x = arrivals s l x := by
        cases hc1 : (mrun s (initConf β a) l₁).1 x with
        | none => rw [hc1] at hact; simp [actives] at hact
        | some k =>
          rw [hc1] at hact hb1
          change 1 ≤ k at hact
          change k + j = _ at hb1
          exact ⟨by congr 1; omega, by omega⟩
      have hsleep : (mrun s (initConf β a) (l₁ ++ [x])).1 x = none := by
        rw [(hR V s _).2.1, hl₁, hb]
        change attempt (mrun s (initConf β a) l₁).1 x x = none
        simp [attempt, hone, sleepTry]
      have h := (frozen hR s (initConf β a) (held S) hθ x (l₁ ++ [x]) l₂ (e ▸ hl)
        (by rw [hsleep]; rfl) (by rw [← e, hsn, harr])).1
      rw [← e, hc, hsleep] at h
      exact absurd h (by simp)
    rw [hb]
    simp only [Bool.toNat_false]
    omega

end ArwLongrange
