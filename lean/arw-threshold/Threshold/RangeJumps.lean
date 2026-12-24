/-
The range is at most the number of jumps plus one (l. 228): every visited site but the origin was
entered by a jump.
-/
import Threshold.ExplorationRun
import Threshold.WeakRunBase

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

open Explore

variable {d : ℕ}

private lemma jumpCount_eq_sum (ω : Env d) (l : List (Site d)) (S : Finset (Site d))
    (h : l.toFinset ⊆ S) : jumpCount ω l = ∑ x ∈ S, jumpsOut d (stk ω) x (l.count x) := by
  refine Finset.sum_subset h fun x _ hx => ?_
  rw [List.count_eq_zero.2 (by simpa using hx)]
  simp [jumpsOut]

/-- One toppling adds a jump exactly when the instruction used is not a sleep. -/
private lemma jumpCount_snoc (ω : Env d) (l : List (Site d)) (y : Site d) :
    jumpCount ω (l ++ [y])
      = jumpCount ω l + if ω.2 y (l.count y) = none then 0 else 1 := by
  have h1 : (l ++ [y]).toFinset = insert y l.toFinset := by
    ext x
    simp
  have h2 : ∀ x, jumpsOut d (stk ω) x ((l ++ [y]).count x)
      = jumpsOut d (stk ω) x (l.count x)
        + if x = y then (if ω.2 y (l.count y) = none then 0 else 1) else 0 := by
    intro x
    by_cases hx : x = y
    · subst hx
      rw [List.count_append, List.count_singleton_self, ite_eq_left rfl]
      unfold jumpsOut stk
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]
      simp [ite_not]
    · rw [List.count_append, List.count_eq_zero.2 (show x ∉ [y] by simpa using hx), add_zero,
        ite_eq_right hx, add_zero]
  rw [jumpCount_eq_sum ω (l ++ [y]) (insert y l.toFinset) h1.le,
    jumpCount_eq_sum ω l (insert y l.toFinset) (Finset.subset_insert _ _)]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]

/-- With `n` the largest number of jumps, a legal list with `n` jumps meets only sleep
instructions at its active sites. -/
private lemma top_snoc {ω : Env d} {n : ℕ} (hmax : ∀ l, Legal ω l → jumpCount ω l ≤ n)
    {m : List (Site d)} (hm : Legal ω m) (hn : jumpCount ω m = n) {y : Site d}
    (hy : 0 < act ω m y) :
    ω.2 y (m.count y) = none ∧ Legal ω (m ++ [y]) ∧ jumpCount ω (m ++ [y]) = n := by
  have hl := legal_snoc hm hy
  have h := hmax _ hl
  rw [jumpCount_snoc, hn] at h
  have h0 : ω.2 y (m.count y) = none := by
    by_contra h0
    rw [ite_eq_right h0] at h
    omega
  refine ⟨h0, hl, ?_⟩
  rw [jumpCount_snoc, hn, ite_eq_left h0, add_zero]

/-- By `Good`, no site of such a list holds two particles, so one toppling puts an active site to
sleep. -/
private lemma top_sleep {ω : Env d} (hd : 1 ≤ d) (hG : Good ω) {n : ℕ}
    (hmax : ∀ l, Legal ω l → jumpCount ω l ≤ n) {m : List (Site d)} (hm : Legal ω m)
    (hn : jumpCount ω m = n) {y : Site d} (hy : 0 < act ω m y) :
    (runList ω (m ++ [y])).1 = Function.update (runList ω m).1 y none := by
  have hstep : ∀ l : List (Site d), ω.2 y (l.count y) = none →
      (runList ω (l ++ [y])).1
        = Function.update (runList ω l).1 y (sleepTry ((runList ω l).1 y)) := by
    intro l h
    rw [Weak.state_append_one, h]
    rfl
  have h1 : (runList ω m).1 y = some 1 := by
    by_contra h1
    have hkeep : sleepTry ((runList ω m).1 y) = (runList ω m).1 y := by
      rcases h : (runList ω m).1 y with _ | k
      · rfl
      · rcases k with _ | _ | k
        · rfl
        · exact absurd h h1
        · rfl
    have hrep : ∀ k, Legal ω (m ++ List.replicate k y) ∧
        jumpCount ω (m ++ List.replicate k y) = n ∧
        (runList ω (m ++ List.replicate k y)).1 = (runList ω m).1 ∧
        (m ++ List.replicate k y).count y = m.count y + k := by
      intro k
      induction k with
      | zero => simp [hm, hn]
      | succ k ih =>
        obtain ⟨hl, hj, hs, hc⟩ := ih
        have hy' : 0 < act ω (m ++ List.replicate k y) y := by
          unfold act at hy ⊢
          rwa [hs]
        obtain ⟨h0, hl', hj'⟩ := top_snoc hmax hl hj hy'
        rw [List.replicate_succ', ← List.append_assoc]
        refine ⟨hl', hj', ?_, ?_⟩
        · rw [hstep _ h0, hs, hkeep, Function.update_eq_self]
        · rw [List.count_append, hc, List.count_singleton_self, add_assoc]
    have hinf := hG y (⟨0, hd⟩, true)
    obtain ⟨j, hj, hlt⟩ := hinf.exists_gt (m.count y)
    obtain ⟨hl, hjc, hs, hc⟩ := hrep (j - m.count y)
    have hy' : 0 < act ω (m ++ List.replicate (j - m.count y) y) y := by
      unfold act at hy ⊢
      rwa [hs]
    have h0 := (top_snoc hmax hl hjc hy').1
    rw [hc, Nat.add_sub_cancel' hlt.le, show ω.2 y j = some (⟨0, hd⟩, true) from hj] at h0
    exact Option.some_ne_none _ h0
  have h0 := (top_snoc hmax hm hn hy).1
  rw [hstep m h0, h1]
  rfl

/-- The sites which may be active after `m`. -/
private def near (m : List (Site d)) : Finset (Site d) :=
  insert 0 ((m.toFinset ×ˢ Finset.univ).image fun q => nbr q.1 q.2)

private lemma mem_near {ω : Env d} {m : List (Site d)} {x : Site d} (h : 0 < act ω m x) :
    x ∈ near m := by
  rcases arrival ω x m h with rfl | ⟨y, j, p, hj, -, rfl⟩
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(y, p), ?_, rfl⟩)
    have : y ∈ m := List.count_pos_iff.1 (by omega)
    simpa using this

/-- A legal list with the largest number of jumps extends to a stable one. -/
private lemma top_stable {ω : Env d} (hd : 1 ≤ d) (hG : Good ω) {n : ℕ}
    (hmax : ∀ l, Legal ω l → jumpCount ω l ≤ n) (k : ℕ) :
    ∀ m : List (Site d), Legal ω m → jumpCount ω m = n →
      ((near m).filter fun x => 0 < act ω m x).card ≤ k →
      ∃ m', Legal ω m' ∧ jumpCount ω m' = n ∧ ∀ x, act ω m' x = 0 := by
  induction k with
  | zero =>
    intro m hm hn hk
    refine ⟨m, hm, hn, fun x => Nat.eq_zero_of_not_pos fun h => ?_⟩
    have : x ∈ (near m).filter fun x => 0 < act ω m x := Finset.mem_filter.2 ⟨mem_near h, h⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hk)] at this
    exact Finset.notMem_empty _ this
  | succ k ih =>
    intro m hm hn hk
    by_cases hall : ∀ x, act ω m x = 0
    · exact ⟨m, hm, hn, hall⟩
    obtain ⟨y, hy⟩ := not_forall.1 hall
    have hy' : 0 < act ω m y := Nat.pos_of_ne_zero hy
    obtain ⟨-, hl, hj⟩ := top_snoc hmax hm hn hy'
    refine ih _ hl hj ?_
    have hs := top_sleep hd hG hmax hm hn hy'
    have hsub : ((near (m ++ [y])).filter fun x => 0 < act ω (m ++ [y]) x)
        ⊆ ((near m).filter fun x => 0 < act ω m x).erase y := by
      intro x hx
      have h := (Finset.mem_filter.1 hx).2
      unfold act at h
      rw [hs, Function.update_apply] at h
      split_ifs at h with hxy
      · exact absurd h (by simp [actives])
      · exact Finset.mem_erase.2 ⟨hxy, Finset.mem_filter.2 ⟨mem_near h, h⟩⟩
    have hmem : y ∈ (near m).filter fun x => 0 < act ω m x :=
      Finset.mem_filter.2 ⟨mem_near hy', hy'⟩
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hmem)
    omega

/-- On good environments the range is at most the number of jumps plus one. -/
private lemma range_le_jumps (hLA : LeastActionPiece) (hd : 1 ≤ d) {ω : Env d} (hG : Good ω) :
    R ω ≤ J ω + 1 := by
  rcases eq_or_ne (J ω) ⊤ with htop | htop
  · rw [htop, top_add]
    exact le_top
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 htop
  have hle : ∀ l, Legal ω l → jumpCount ω l ≤ N := by
    intro l hl
    have h : (jumpCount ω l : ℕ∞) ≤ J ω :=
      le_iSup₂ (f := fun l (_ : Legal ω l) => (jumpCount ω l : ℕ∞)) l hl
    rw [← hN] at h
    exact_mod_cast h
  classical
  have hnil : Legal ω [] := fun k hk => absurd hk (Nat.not_lt_zero _)
  set n := Nat.findGreatest (fun k => ∃ l, Legal ω l ∧ jumpCount ω l = k) N with hndef
  have hmax : ∀ l, Legal ω l → jumpCount ω l ≤ n := fun l hl =>
    Nat.le_findGreatest (hle l hl) ⟨l, hl, rfl⟩
  obtain ⟨m, hm, hmn⟩ : ∃ l, Legal ω l ∧ jumpCount ω l = n :=
    Nat.findGreatest_spec (P := fun k => ∃ l, Legal ω l ∧ jumpCount ω l = k)
      (hle [] hnil) ⟨[], hnil, rfl⟩
  obtain ⟨s, hs, hsn, hst⟩ := top_stable hd hG hmax _ m hm hmn le_rfl
  have hfor : ∀ l, Legal ω l → LegalFor (fun _ => 1) ω l := fun l hl k hk =>
    Nat.one_le_cast.2 (hl k hk)
  have hstable : StableFor (fun _ => 1) ω s := by
    intro x
    change (act ω s x : ℕ∞) < 1
    rw [hst x]
    exact zero_lt_one
  set T := s.toFinset.biUnion fun y =>
    ((Finset.range (s.count y)).filter fun j => ω.2 y j ≠ none).image
      fun j => (ω.2 y j).elim 0 (nbr y) with hT
  have hsub : Visited ω ⊆ ↑(insert 0 T) := by
    rintro x ⟨l, hl, hx⟩
    rw [Finset.coe_insert]
    rcases arrival ω x l hx with h0 | ⟨y, j, p, hj, hp, e⟩
    · exact Or.inl h0
    have hcount := (hLA d (fun _ => 1) ω (fun _ => le_rfl) l s (hfor l hl) (hfor s hs)
      hstable).1 y
    have hys : y ∈ s := List.count_pos_iff.1 (by omega)
    refine Or.inr (Finset.mem_biUnion.2 ⟨y, List.mem_toFinset.2 hys, ?_⟩)
    refine Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩, ?_⟩
    · rw [hp]
      exact Option.some_ne_none _
    · rw [hp]
      exact e
  have hcard : T.card ≤ n := by
    rw [← hsn]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y _ => Finset.card_image_le)
  have hnN : n ≤ N := Nat.findGreatest_le _
  have h : R ω ≤ ((N + 1 : ℕ) : ℕ∞) := by
    unfold R
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.2 ((Finset.card_insert_le _ _).trans (by omega))
  rwa [← hN, ← Nat.cast_one, ← Nat.cast_add]

/-- Every visited site but the origin was entered by a jump. -/
theorem RangeJumpsPiece_holds : RangeJumpsPiece := by
  intro hLA hG _ d lam ρ hd hlam hρ
  filter_upwards [hG d lam ρ hd hlam hρ] with ω hω
  exact range_le_jumps hLA hd hω

end ArwThreshold
