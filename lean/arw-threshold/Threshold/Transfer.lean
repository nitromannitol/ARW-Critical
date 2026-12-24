import Threshold.Pieces

/-!
# More sleepers, or deleted sleeps, give more activity

The first half orders the states of a site as `some 0 < none < some 1 < some 2 < ...`: every change
of a state by one instruction is monotone for this order. The second half follows a legal list and
leaves out the sleep instructions at the sites of `W`.
-/

open ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

/-- The place of a state in the order `some 0 < none < some 1 < some 2 < ...`. -/
private def rank : Option ℕ → ℕ
  | none => 1
  | some 0 => 0
  | some (k + 1) => k + 2

private lemma actives_rank (o : Option ℕ) : actives o = rank o - 1 := by
  rcases o with _ | _ | k <;> rfl

private lemma rank_some_mono {m n : ℕ} (h : m ≤ n) : rank (some m) ≤ rank (some n) := by
  rcases m with _ | m <;> rcases n with _ | n <;> simp only [rank] <;> omega

private lemma rank_arrive_mono {a b : Option ℕ} (h : rank a ≤ rank b) :
    rank (arrive a) ≤ rank (arrive b) := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [rank, arrive] at h ⊢
  all_goals omega

private lemma rank_sleepTry_mono {a b : Option ℕ} (h : rank a ≤ rank b) :
    rank (sleepTry a) ≤ rank (sleepTry b) := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;>
    simp [rank, sleepTry] at h ⊢
  all_goals omega

private lemma rank_update_mono {f g : Site d → Option ℕ} (h : ∀ y, rank (f y) ≤ rank (g y))
    (x : Site d) {a b : Option ℕ} (hab : rank a ≤ rank b) (y : Site d) :
    rank (Function.update f x a y) ≤ rank (Function.update g x b y) := by
  rcases eq_or_ne y x with rfl | hy
  · simpa using hab
  · simpa [Function.update_of_ne hy] using h y

private lemma rank_useInstr_mono {f g : Site d → Option ℕ} (h : ∀ y, rank (f y) ≤ rank (g y))
    (x : Site d) (i : Instr d) (y : Site d) :
    rank (useInstr d x i f y) ≤ rank (useInstr d x i g y) := by
  rcases i with _ | p
  · exact rank_update_mono h x (rank_sleepTry_mono (h x)) y
  · have hx : actives (f x) ≤ actives (g x) := by
      rw [actives_rank, actives_rank]; exact Nat.sub_le_sub_right (h x) 1
    have h1 := rank_update_mono h x (rank_some_mono (Nat.sub_le_sub_right hx 1))
    exact rank_update_mono h1 (nbr x p) (rank_arrive_mono (h1 (nbr x p))) y

/-- Two runs of one list with equal counters keep the order of the states. -/
private lemma rank_foldl_mono (ω : Env d) (l : List (Site d))
    (s t : (Site d → Option ℕ) × (Site d → ℕ)) (hc : s.2 = t.2)
    (h : ∀ y, rank (s.1 y) ≤ rank (t.1 y)) (y : Site d) :
    rank ((l.foldl (toppleAt d (stk ω)) s).1 y)
      ≤ rank ((l.foldl (toppleAt d (stk ω)) t).1 y) := by
  induction l generalizing s t with
  | nil => exact h y
  | cons a l ih =>
    refine ih _ _ ?_ fun z => ?_
    · simp only [toppleAt, hc]
    · simp only [toppleAt, hc]
      exact rank_useInstr_mono h a _ z

private lemma actives_more_sleepers (ω : Env d) (a : Site d → Bool)
    (ha : ∀ x, ω.1 x = true → a x = true) (l : List (Site d)) (y : Site d) :
    actives ((runList ω l).1 y) ≤ actives ((runList (a, ω.2) l).1 y) := by
  rw [actives_rank, actives_rank]
  refine Nat.sub_le_sub_right (rank_foldl_mono ω l (initState ω.1, fun _ => 0)
    (initState a, fun _ => 0) rfl (fun z => ?_) y) 1
  change rank (initState ω.1 z) ≤ rank (initState a z)
  unfold initState
  split_ifs with h0 h1 h2
  · exact le_rfl
  · exact le_rfl
  · exact absurd (ha z h1) h2
  · simp [rank]
  · exact le_rfl

private lemma runList_snoc (ω : Env d) (l : List (Site d)) (a : Site d) :
    runList ω (l ++ [a]) = toppleAt d (stk ω) (runList ω l) a := by
  simp [runList, List.foldl_append]

private lemma legalFor_snoc (th : Site d → ℕ∞) (ω : Env d) (l : List (Site d)) (a : Site d) :
    LegalFor th ω (l ++ [a]) ↔
      LegalFor th ω l ∧ th a ≤ (actives ((runList ω l).1 a) : ℕ∞) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · simpa using h l.length (by simp)
  · rintro ⟨h1, h2⟩ k hk
    rcases lt_or_ge k l.length with hk' | hk'
    · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
      exact h1 k hk'
    · obtain rfl : k = l.length := by
        rw [List.length_append, List.length_singleton] at hk; omega
      simpa using h2

/-- The run `s` of a list in `ω` and the run `t` of the shortened list without the sleeps at `W`:
the states agree, except that a sleeper of `s` at a site of `W` may still be active in `t`, and at a
site of `W` the counter of `t` counts the jumps only. -/
private def Shortened (W : Finset (Site d)) (ω : Env d)
    (s t : (Site d → Option ℕ) × (Site d → ℕ)) : Prop :=
  (∀ y, t.1 y = s.1 y ∨ y ∈ W ∧ s.1 y = none ∧ t.1 y = some 1) ∧
    ∀ y, t.2 y = if y ∈ W then Nat.count (fun i => ω.2 y i ≠ none) (s.2 y) else s.2 y

/-- A sleep at a site of `W` is left out. -/
private lemma shortened_skip {W : Finset (Site d)} {ω : Env d}
    {s t : (Site d → Option ℕ) × (Site d → ℕ)} (h : Shortened W ω s t) {a : Site d}
    (ha : t.1 a = s.1 a) (haW : a ∈ W) (hi : ω.2 a (s.2 a) = none) :
    Shortened W ω (toppleAt d (stk ω) s a) t := by
  have hs : toppleAt d (stk ω) s a
      = (Function.update s.1 a (sleepTry (s.1 a)), Function.update s.2 a (s.2 a + 1)) := by
    simp only [toppleAt, stk, hi, useInstr]
  rw [hs]
  refine ⟨fun y => ?_, fun y => ?_⟩
  · rcases eq_or_ne y a with rfl | hy
    · simp only [Function.update_self]
      by_cases h1 : s.1 y = some 1
      · exact Or.inr ⟨haW, by rw [h1]; rfl, ha.trans h1⟩
      · refine Or.inl (ha.trans ?_)
        unfold sleepTry
        split
        · contradiction
        · rfl
    · simpa only [Function.update_of_ne hy] using h.1 y
  · dsimp only
    rcases eq_or_ne y a with rfl | hy
    · have := h.2 y
      rw [ite_eq_left haW] at this ⊢
      rw [this, Function.update_self, Nat.count_succ, ite_eq_right (not_not.2 hi), add_zero]
    · simpa only [Function.update_of_ne hy] using h.2 y

/-- Every other toppling is made in both runs, with the same instruction. -/
private lemma shortened_apply {W : Finset (Site d)} {ω : Env d}
    {s t : (Site d → Option ℕ) × (Site d → ℕ)} (h : Shortened W ω s t) {a : Site d}
    (ha : t.1 a = s.1 a) (hi : a ∈ W → ω.2 a (s.2 a) ≠ none) :
    Shortened W ω (toppleAt d (stk ω) s a) (toppleAt d (stk (noSleep W ω)) t a) := by
  have hins : (noSleep W ω).2 a (t.2 a) = ω.2 a (s.2 a) := by
    have := h.2 a
    by_cases haW : a ∈ W
    · rw [ite_eq_left haW] at this
      simp only [noSleep, ite_eq_left haW, nthJump, this]
      rw [Nat.nth_count (p := fun i => ω.2 a i ≠ none) (hi haW)]
    · rw [ite_eq_right haW] at this
      simp only [noSleep, ite_eq_right haW, this]
  refine ⟨fun y => ?_, fun y => ?_⟩
  · simp only [toppleAt, stk, hins]
    cases hcase : ω.2 a (s.2 a) with
    | none =>
      simp only [useInstr]
      rcases eq_or_ne y a with rfl | hy
      · simp [ha]
      · simpa only [Function.update_of_ne hy] using h.1 y
    | some p =>
      simp only [useInstr, ha]
      set f := Function.update s.1 a (some (actives (s.1 a) - 1)) with hf
      set g := Function.update t.1 a (some (actives (s.1 a) - 1)) with hg
      have hfg : ∀ z, g z = f z ∨ z ∈ W ∧ f z = none ∧ g z = some 1 := by
        intro z
        rcases eq_or_ne z a with rfl | hz
        · simp [hf, hg]
        · simpa only [hf, hg, Function.update_of_ne hz] using h.1 z
      rcases eq_or_ne y (nbr a p) with rfl | hy
      · simp only [Function.update_self]
        refine Or.inl ?_
        rcases hfg (nbr a p) with e | ⟨_, e1, e2⟩
        · rw [e]
        · rw [e1, e2]; rfl
      · simpa only [Function.update_of_ne hy] using hfg y
  · simp only [toppleAt, stk]
    rcases eq_or_ne y a with rfl | hy
    · simp only [Function.update_self]
      have := h.2 y
      by_cases haW : y ∈ W
      · rw [ite_eq_left haW] at this ⊢
        rw [this, Nat.count_succ, ite_eq_left (hi haW)]
      · rw [ite_eq_right haW] at this ⊢
        rw [this]
    · simpa only [Function.update_of_ne hy] using h.2 y

private lemma exists_shortened (W : Finset (Site d)) (ω : Env d) (th : Site d → ℕ∞)
    (hth : ∀ x, 1 ≤ th x) (l : List (Site d)) (hl : LegalFor th ω l) :
    ∃ m, LegalFor th (noSleep W ω) m ∧
      Shortened W ω (runList ω l) (runList (noSleep W ω) m) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨[], fun k hk => absurd hk (Nat.not_lt_zero k), fun _ => Or.inl rfl, fun y => ?_⟩
    simp [runList]
  | append_singleton l a ih =>
    obtain ⟨hl', ha⟩ := (legalFor_snoc th ω l a).1 hl
    obtain ⟨m, hm, hR⟩ := ih hl'
    have hpos : 0 < actives ((runList ω l).1 a) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one ((hth a).trans ha)
    have heq : (runList (noSleep W ω) m).1 a = (runList ω l).1 a := by
      rcases hR.1 a with e | ⟨_, e, _⟩
      · exact e
      · rw [e] at hpos; exact absurd hpos (lt_irrefl 0)
    rw [runList_snoc]
    by_cases hskip : a ∈ W ∧ ω.2 a ((runList ω l).2 a) = none
    · exact ⟨m, hm, shortened_skip hR heq hskip.1 hskip.2⟩
    · refine ⟨m ++ [a], (legalFor_snoc _ _ m a).2 ⟨hm, by rw [heq]; exact ha⟩, ?_⟩
      rw [runList_snoc]
      exact shortened_apply hR heq fun haW hn => hskip ⟨haW, hn⟩

theorem TransferPiece_holds : TransferPiece := by
  intro d ω _
  refine ⟨fun a ha th _ l hl => ?_, fun W th hth l hl => ?_⟩
  · refine ⟨fun k hk => (hl k hk).trans ?_, actives_more_sleepers ω a ha l⟩
    exact_mod_cast actives_more_sleepers ω a ha (l.take k) _
  · obtain ⟨m, hm, hR⟩ := exists_shortened W ω th hth l hl
    refine ⟨m, hm, fun x => ?_, fun hW => funext fun y => ?_⟩
    · rcases hR.1 x with e | ⟨_, e1, e2⟩
      · rw [e]
      · rw [e1, e2]; exact Nat.zero_le _
    · rcases hR.1 y with e | ⟨hy, e1, _⟩
      · exact e
      · exact absurd e1 (hW y hy)

end ArwThreshold
