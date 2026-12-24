/-
The weak run at a vertex of the tree of a walk without repeated axes: the visited neighbours are
the parent and the compulsory child, with their final bits.
-/
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.WalkMatch

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

namespace TreeWeak

variable {d : ℕ}

/-! ## Neighbours and jumps -/

lemma nbr_eq_add (y : Site d) (e : Fin d × Bool) : nbr y e = y + nbr (0 : Site d) e := by
  funext i
  by_cases h : i = e.1
  · subst h
    simp [nbr]
  · simp [nbr, Function.update_of_ne h]

lemma nbr_ne_self (y : Site d) (e : Fin d × Bool) : nbr y e ≠ y := by
  intro h
  have h1 := congrFun h e.1
  simp only [nbr, Function.update_self] at h1
  cases hb : e.2 <;> rw [hb] at h1 <;> simp at h1

lemma nbr_inj (y : Site d) : Function.Injective (nbr y) := by
  intro p q h
  have h1 : p.1 = q.1 := by
    by_contra hne
    have h2 := congrFun h p.1
    simp only [nbr, Function.update_self, Function.update_of_ne hne] at h2
    cases hb : p.2 <;> rw [hb] at h2 <;> simp at h2
  have h2 := congrFun h p.1
  simp only [nbr, Function.update_self] at h2
  rw [← h1, Function.update_self] at h2
  refine Prod.ext h1 ?_
  cases hp : p.2 <;> cases hq : q.2 <;> rw [hp, hq] at h2 <;> simp at h2 ⊢

variable (I : ℕ → Instr d) (hI : {i | I i ≠ none}.Infinite)

include hI in
lemma jump_at (n : ℕ) : ∃ e, I (jumpAt I n) = some e := by
  have h : I (jumpAt I n) ≠ none := Nat.nth_mem_of_infinite (p := fun i => I i ≠ none) hI n
  exact Option.ne_none_iff_exists'.1 h

include hI in
lemma jumpAt_lt {m n : ℕ} (h : m < n) : jumpAt I m < jumpAt I n :=
  Nat.nth_strictMono (p := fun i => I i ≠ none) hI h

lemma eq_jumpAt_of_ne {m : ℕ} (h : I m ≠ none) : ∃ c, jumpAt I c = m := by
  classical
  exact ⟨Nat.count (fun i => I i ≠ none) m, Nat.nth_count (p := fun i => I i ≠ none) h⟩

include hI in
lemma none_of_lt_zero {m : ℕ} (h : m < jumpAt I 0) : I m = none := by
  by_contra hm
  obtain ⟨c, hc⟩ := eq_jumpAt_of_ne I hm
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · omega
  · have := jumpAt_lt I hI hc0
    omega

include hI in
lemma none_of_gap_one (h : jumpAt I 0 + 1 < jumpAt I 1) : I (jumpAt I 0 + 1) = none := by
  by_contra hm
  obtain ⟨c, hc⟩ := eq_jumpAt_of_ne I hm
  rcases Nat.lt_trichotomy c 1 with h1 | rfl | h1
  · obtain rfl : c = 0 := by omega
    omega
  · omega
  · have := jumpAt_lt I hI h1
    omega

/-! ## Legal runs -/

/-- `l` is legal from the state `s` with `v` held, and leads to the state `s'`. -/
def Run (κ : KEnv d) (v : Site d) (s : (Site d → Option ℕ) × (Site d → ℕ)) (l : List (Site d))
    (s' : (Site d → Option ℕ) × (Site d → ℕ)) : Prop :=
  (∀ (k : ℕ) (h : k < l.length),
      keepsW {v} l[k] < actives (((l.take k).foldl (toppleK nbr κ) s).1 l[k])) ∧
    l.foldl (toppleK nbr κ) s = s'

variable {κ : KEnv d} {v : Site d}

lemma run_nil (s : (Site d → Option ℕ) × (Site d → ℕ)) : Run κ v s [] s :=
  ⟨fun k h => absurd h (by simp), rfl⟩

lemma run_one {s s' : (Site d → Option ℕ) × (Site d → ℕ)} {x : Site d}
    (h : keepsW {v} x < actives (s.1 x)) (hs : toppleK nbr κ s x = s') : Run κ v s [x] s' := by
  refine ⟨fun k hk => ?_, by simpa using hs⟩
  obtain rfl : k = 0 := by simpa using hk
  simpa using h

lemma run_append {s s' s'' : (Site d → Option ℕ) × (Site d → ℕ)} {l l' : List (Site d)}
    (h : Run κ v s l s') (h' : Run κ v s' l' s'') : Run κ v s (l ++ l') s'' := by
  refine ⟨fun k hk => ?_, by rw [List.foldl_append, h.2, h'.2]⟩
  by_cases hkl : k < l.length
  · rw [List.getElem_append_left hkl, List.take_append_of_le_length hkl.le]
    exact h.1 k hkl
  · have hk' : k - l.length < l'.length := by
      rw [List.length_append] at hk
      omega
    rw [List.getElem_append_right (by omega), List.take_append,
      List.take_of_length_le (by omega), List.foldl_append, h.2]
    exact h'.1 _ hk'

/-- Sleep instructions at a site with two active particles change only the count. -/
lemma run_sleeps (s : (Site d → Option ℕ) × (Site d → ℕ)) (y : Site d) (h2 : s.1 y = some 2)
    (t : ℕ) (hn : ∀ i < t, κ.1.2 y (s.2 y + i) = none) :
    Run κ v s (List.replicate t y) (s.1, Function.update s.2 y (s.2 y + t)) := by
  induction t with
  | zero => simpa using run_nil s
  | succ t ih =>
    rw [List.replicate_succ']
    refine run_append (ih fun i hi => hn i (by omega)) (run_one ?_ ?_)
    · have : keepsW {v} y ≤ 1 := by
        unfold keepsW
        split_ifs <;> omega
      simp only [h2, actives, Option.getD_some]
      omega
    · have h0 : κ.1.2 y (s.2 y + t) = none := hn t (by omega)
      have h1 : Function.update s.1 y (sleepTry (s.1 y)) = s.1 := by
        rw [h2]
        simp only [sleepTry]
        rw [← h2, Function.update_eq_self]
      simp only [toppleK, Function.update_self, useK, h0, h1, Function.update_idem]
      rfl

/-- The configuration after a jump from `y` along `e` which leaves `n` particles. -/
def jumpConf (η : Site d → Option ℕ) (y : Site d) (n : ℕ) (e : Fin d × Bool) (keep : Bool) :
    Site d → Option ℕ :=
  if keep then
    Function.update (Function.update η y (some n)) (nbr y e) (arrive (η (nbr y e)))
  else Function.update η y (some n)

lemma run_jump (s : (Site d → Option ℕ) × (Site d → ℕ)) (y : Site d) (n c : ℕ)
    (e : Fin d × Bool) (hy : s.1 y = some (n + 1)) (hv : keepsW {v} y < n + 1)
    (hc : s.2 y = c) (he : κ.1.2 y c = some e) :
    Run κ v s [y] (jumpConf s.1 y n e (κ.2 y c), Function.update s.2 y (c + 1)) := by
  refine run_one (by simpa [hy, actives] using hv) ?_
  simp only [toppleK, useK, hc, he, hy, jumpConf, actives, Option.getD_some,
    Nat.add_sub_cancel, Function.update_of_ne (nbr_ne_self y e)]

lemma run_sleep (s : (Site d → Option ℕ) × (Site d → ℕ)) (y : Site d) (c : ℕ)
    (hy : s.1 y = some 1) (hv : keepsW {v} y < 1) (hc : s.2 y = c) (he : κ.1.2 y c = none) :
    Run κ v s [y] (Function.update s.1 y none, Function.update s.2 y (c + 1)) := by
  refine run_one (by simpa [hy, actives] using hv) ?_
  simp only [toppleK, useK, hc, he, hy, sleepTry]

/-- A site which is not toppled and has an active particle keeps one. -/
lemma actives_pos_foldl (x : Site d) (l : List (Site d)) (hx : x ∉ l)
    (s : (Site d → Option ℕ) × (Site d → ℕ)) (h : 0 < actives (s.1 x)) :
    0 < actives ((l.foldl (toppleK nbr κ) s).1 x) := by
  induction l generalizing s with
  | nil => simpa using h
  | cons z l ih =>
    rw [List.mem_cons, not_or] at hx
    refine ih hx.2 _ ?_
    have harr : ∀ o : Option ℕ, 0 < actives (arrive o) := by
      intro o
      cases o <;> simp [arrive, actives]
    simp only [toppleK, useK]
    rcases κ.1.2 z (s.2 z) with _ | e
    · dsimp only
      rwa [Function.update_of_ne hx.1]
    · dsimp only
      split_ifs
      · rw [Function.update_apply]
        split_ifs
        · exact harr _
        · rwa [Function.update_of_ne hx.1]
      · rwa [Function.update_of_ne hx.1]

/-! ## The tree of the walk -/

variable (κ) (ω' : Marks d)

/-- The sleeper bit at the position of `j`. -/
noncomputable def aW (j : ℕ) : Bool := κ.1.1 (pos (walkMarks false κ ω') j)

/-- The new sleeper bit at the position of `j`. -/
noncomputable def bW (j : ℕ) : Bool :=
  gapBit (κ.1.2 (pos (walkMarks false κ ω') j)) (aW κ ω' j).toNat

variable (hinj : Set.InjOn (pos (walkMarks false κ ω'))
  {k | Alive false ⊤ (walkMarks false κ ω') k})

lemma used_zero (K : ℕ) (y : Site d) (h : (walkAfter false κ ω' K).bit y = none) :
    (walkAfter false κ ω' K).used y = 0 := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [walkAfter_succ] at h ⊢
    rcases hinto : intoW ω' (walkAfter false κ ω' K) K with _ | ⟨z, e, keep⟩
    · rw [walkStep_none _ _ _ _ _ hinto] at h ⊢
      exact ih h
    · by_cases hk : K = 0 ∨ keep = true
      · rw [walkStep_proc _ _ _ _ _ _ _ _ hinto hk] at h ⊢
        simp only [procW] at h ⊢
        by_cases hyz : y = z
        · subst hyz
          simp at h
        · rw [Function.update_of_ne hyz] at h ⊢
          exact ih h
      · rw [walkStep_kill _ _ _ _ _ _ _ _ hinto hk] at h ⊢
        exact ih h

include hinj in
/-- A vertex of the tree is processed at a site which was not visited before. -/
lemma facts {j : ℕ} (ha : Alive false ⊤ (walkMarks false κ ω') j) :
    (walkMarks false κ ω' j).2.1 = bW κ ω' j ∧
    (data false ⊤ (walkMarks false κ ω') j).2 = aW κ ω' j ∧
    (walkAfter false κ ω' (j + 1)).node j =
      some (pos (walkMarks false κ ω') j,
        (List.range (1 + (aW κ ω' j).toNat - (bW κ ω' j).toNat)).map
          (outW κ (pos (walkMarks false κ ω') j))) := by
  have I := matchInv false κ ω' j
  have I' := matchInv false κ ω' (j + 1)
  obtain ⟨y, e, keep, hinto, hk⟩ : ∃ y e keep,
      intoW ω' (walkAfter false κ ω' j) j = some (y, e, keep) ∧ (j = 0 ∨ keep = true) := by
    by_cases hj : j = 0
    · exact ⟨0, (ω' 0).1, (ω' 0).2.2.2, by simp [intoW, hj], Or.inl hj⟩
    · obtain ⟨y, e, h, ht⟩ := into_of_alive false κ ω' I hj ha
      exact ⟨y, e, _, h, Or.inr ht⟩
  have hstep : walkAfter false κ ω' (j + 1) =
      procW false κ ω' (walkAfter false κ ω' j) j y e keep := by
    rw [walkAfter_succ, walkStep_proc _ _ _ _ _ _ _ _ hinto hk]
  have hnode : (walkAfter false κ ω' (j + 1)).node j =
      some (y, listW false κ (walkAfter false κ ω' j) y j) := by
    rw [hstep]
    simp [procW]
  obtain rfl : pos (walkMarks false κ ω') j = y :=
    (I'.node j (Nat.lt_succ_self j) _ _ hnode).1
  have hbit : (walkAfter false κ ω' j).bit (pos (walkMarks false κ ω') j) = none := by
    rcases h : (walkAfter false κ ω' j).bit (pos (walkMarks false κ ω') j) with _ | b
    · rfl
    · obtain ⟨i, hi, hia, hip, -⟩ := I.visited _ b h
      exact absurd (hinj hia ha hip) (by omega)
  have hused := used_zero κ ω' j _ hbit
  have hold : oldW false κ (walkAfter false κ ω' j) (pos (walkMarks false κ ω') j) j
      = aW κ ω' j := by
    simp [oldW, hbit, aW]
  have hfresh : freshW false κ (walkAfter false κ ω' j) (pos (walkMarks false κ ω') j) j
      = bW κ ω' j := by
    simp [freshW, hold, hused, bW]
  have hmark : walkMarks false κ ω' j =
      (procW false κ ω' (walkAfter false κ ω' j) j (pos (walkMarks false κ ω') j)
        e keep).mark j := by
    rw [walkMarks_eq false κ ω' (Nat.lt_succ_self j), hstep]
  have hm1 : (walkMarks false κ ω' j).2.1 = bW κ ω' j := by
    conv_lhs => rw [hmark]
    simp only [procW, Function.update_self, hfresh]
  have hm2 : (walkMarks false κ ω' j).2.2.1 = aW κ ω' j := by
    conv_lhs => rw [hmark]
    simp only [procW, Function.update_self, hbit, Option.isNone_none, Bool.false_and,
      Bool.not_false, Bool.and_self, ite_true, aW]
  refine ⟨hm1, ?_, ?_⟩
  · rw [data_old]
    have hempty : ¬ (priorW false (walkMarks false κ ω') j).Nonempty := by
      rintro ⟨i, hi⟩
      simp only [priorW, Finset.mem_filter, Finset.mem_range] at hi
      exact absurd (hinj hi.2.1 ha hi.2.2) (by omega)
    rw [dite_eq_right hempty]
    simpa using hm2
  · rw [hnode]
    congr 2
    simp only [listW, hold, hfresh, hused, Nat.zero_add]
    cases aW κ ω' j <;> cases bW κ ω' j <;> simp [List.range_succ]

include hinj in
/-- The step and the retention of a child of a vertex of the tree. -/
lemma child {j c : ℕ} (ha : Alive false ⊤ (walkMarks false κ ω') j) (hc0 : c ≠ 0)
    (hp : parent c = j) (hlt : childNo c < 1 + (aW κ ω' j).toNat - (bW κ ω' j).toNat) :
    (walkMarks false κ ω' c).1 = jumpDir (κ.1.2 (pos (walkMarks false κ ω') j)) (childNo c) ∧
    (walkMarks false κ ω' c).2.2.2 = κ.2 (pos (walkMarks false κ ω') j)
      (jumpAt (κ.1.2 (pos (walkMarks false κ ω') j)) (childNo c)) := by
  have hjc : j < c := by
    unfold parent at hp
    omega
  have hnode : (walkAfter false κ ω' c).node j = (walkAfter false κ ω' (j + 1)).node j :=
    (walkAfter_stable false κ ω' hjc).1
  have hinto : intoW ω' (walkAfter false κ ω' c) c =
      some (pos (walkMarks false κ ω') j +
          jumpDir (κ.1.2 (pos (walkMarks false κ ω') j)) (childNo c),
        jumpDir (κ.1.2 (pos (walkMarks false κ ω') j)) (childNo c),
        κ.2 (pos (walkMarks false κ ω') j)
          (jumpAt (κ.1.2 (pos (walkMarks false κ ω') j)) (childNo c))) := by
    unfold intoW
    rw [ite_eq_right hc0, hp, hnode, (facts κ ω' hinj ha).2.2]
    simp [List.getElem?_map, List.getElem?_range hlt, outW]
  have hmark : walkMarks false κ ω' c = (walkAfter false κ ω' (c + 1)).mark c :=
    walkMarks_eq false κ ω' (Nat.lt_succ_self c)
  rw [walkAfter_succ] at hmark
  by_cases hk : c = 0 ∨ κ.2 (pos (walkMarks false κ ω') j)
      (jumpAt (κ.1.2 (pos (walkMarks false κ ω') j)) (childNo c)) = true
  · rw [walkStep_proc _ _ _ _ _ _ _ _ hinto hk] at hmark
    constructor
    · conv_lhs => rw [hmark]
      simp only [procW, Function.update_self]
    · conv_lhs => rw [hmark]
      simp only [procW, Function.update_self, ite_eq_right hc0]
  · rw [walkStep_kill _ _ _ _ _ _ _ _ hinto hk] at hmark
    rw [not_or, Bool.not_eq_true] at hk
    constructor
    · conv_lhs => rw [hmark]
      simp only [Function.update_self]
    · conv_lhs => rw [hmark]
      simp only [Function.update_self, hk.2]

include hinj in
/-- A child of a vertex of the tree belongs to the tree if it is one of the jumps and is
retained. -/
lemma alive_child {j c : ℕ} (hc0 : c ≠ 0) (hp : parent c = j)
    (ha : Alive false ⊤ (walkMarks false κ ω') j) :
    Alive false ⊤ (walkMarks false κ ω') c ↔
      childNo c < 1 + (aW κ ω' j).toNat - (bW κ ω' j).toNat ∧
        κ.2 (pos (walkMarks false κ ω') j)
          (jumpAt (κ.1.2 (pos (walkMarks false κ ω') j)) (childNo c)) = true := by
  rw [Index.alive_iff false ⊤ _ hc0, hp, (facts κ ω' hinj ha).1, (facts κ ω' hinj ha).2.1]
  constructor
  · rintro ⟨-, hr, hlt⟩
    have hlt' : childNo c < 1 + (aW κ ω' j).toNat - (bW κ ω' j).toNat := by omega
    exact ⟨hlt', (child κ ω' hinj ha hc0 hp hlt').2 ▸ hr⟩
  · rintro ⟨hlt, hr⟩
    exact ⟨ha, (child κ ω' hinj ha hc0 hp hlt).2.trans hr, by omega⟩

lemma alive_parent {c : ℕ} (hc0 : c ≠ 0) (h : Alive false ⊤ (walkMarks false κ ω') c) :
    Alive false ⊤ (walkMarks false κ ω') (parent c) :=
  ((Index.alive_iff false ⊤ _ hc0).1 h).1

lemma pos_child (ω : Marks d) {c : ℕ} (hc : c ≠ 0) : pos ω c = pos ω (parent c) + (ω c).1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  rw [Nat.succ_eq_add_one, pos]

/-! ## The axes -/

/-- The vertices other than the root on the path from the root to `j`. -/
def pathF : ℕ → Finset ℕ
  | 0 => ∅
  | j + 1 => insert (j + 1) (pathF (parent (j + 1)))
  termination_by j => j
  decreasing_by unfold parent; omega

lemma pathF_zero : pathF 0 = ∅ := by rw [pathF]

lemma pathF_of_ne {j : ℕ} (hj : j ≠ 0) : pathF j = insert j (pathF (parent j)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [Nat.succ_eq_add_one, pathF]

lemma pathF_le (j : ℕ) : ∀ t ∈ pathF j, t ≤ j ∧ t ≠ 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro t ht
    by_cases hj : j = 0
    · subst hj
      simp [pathF_zero] at ht
    · rw [pathF_of_ne hj, Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exact ⟨le_rfl, hj⟩
      · have h := ih _ (Index.parent_lt hj) t ht
        have := Index.parent_lt hj
        exact ⟨by omega, h.2⟩

lemma pathF_mem_subset (j : ℕ) : ∀ t ∈ pathF j, pathF t ⊆ pathF j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro t ht
    by_cases hj : j = 0
    · subst hj
      simp [pathF_zero] at ht
    · rw [pathF_of_ne hj, Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exact subset_rfl
      · rw [pathF_of_ne hj]
        exact (ih _ (Index.parent_lt hj) t ht).trans (Finset.subset_insert _ _)

lemma pos_eq_sum (ω : Marks d) (j : ℕ) : pos ω j = ∑ t ∈ pathF j, (ω t).1 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j = 0
    · subst hj
      simp [pathF_zero, pos]
    · have hnot : j ∉ pathF (parent j) := fun h => by
        have := (pathF_le _ _ h).1
        have := Index.parent_lt hj
        omega
      rw [pathF_of_ne hj, Finset.sum_insert hnot, pos_child ω hj, ih _ (Index.parent_lt hj), add_comm]

lemma alive_path (j : ℕ) (h : Alive false ⊤ (walkMarks false κ ω') j) :
    ∀ t ∈ pathF j, Alive false ⊤ (walkMarks false κ ω') t := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro t ht
    by_cases hj : j = 0
    · subst hj
      simp [pathF_zero] at ht
    · rw [pathF_of_ne hj, Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exact h
      · exact ih _ (Index.parent_lt hj) (alive_parent κ ω' hj h) t ht

lemma alive_retained (j : ℕ) (h : Alive false ⊤ (walkMarks false κ ω') j) :
    Retained (walkMarks false κ ω') j :=
  Index.retained_of_alive false ⊤ _ j h

variable (hinf : ∀ x : Site d, {i | κ.1.2 x i ≠ none}.Infinite)
  (hax : axisReps (walkMarks false κ ω') = 0)

include hinj hinf in
/-- The step of a vertex of the tree is a unit step. -/
lemma unit_step {c : ℕ} (hc : c ≠ 0) (h : Alive false ⊤ (walkMarks false κ ω') c) :
    ∃ e, (walkMarks false κ ω' c).1 = nbr (0 : Site d) e := by
  have hp := alive_parent κ ω' hc h
  have hlt := ((alive_child κ ω' hinj hc rfl hp).1 h).1
  obtain ⟨e, he⟩ := jump_at _ (hinf (pos (walkMarks false κ ω') (parent c))) (childNo c)
  refine ⟨e, ?_⟩
  rw [(child κ ω' hinj hp hc rfl hlt).1, jumpDir, he]

lemma abs_nbr_zero (e : Fin d × Bool) (i : Fin d) :
    (nbr (0 : Site d) e i).natAbs = if i = e.1 then 1 else 0 := by
  by_cases h : i = e.1
  · subst h
    cases hb : e.2 <;> simp [nbr, hb]
  · simp [nbr, h]

include hinj hinf hax in
/-- Two vertices of the tree whose positions are adjacent are parent and child. -/
lemma adj {i j : ℕ} (hi : Alive false ⊤ (walkMarks false κ ω') i)
    (hj : Alive false ⊤ (walkMarks false κ ω') j) (e : Fin d × Bool)
    (h : nbr (pos (walkMarks false κ ω') j) e = pos (walkMarks false κ ω') i) :
    (i ≠ 0 ∧ parent i = j) ∨ (j ≠ 0 ∧ parent j = i) := by
  set ω := walkMarks false κ ω' with hω
  set A := pathF i \ pathF j with hA
  set B := pathF j \ pathF i with hB
  have halive : ∀ t ∈ A ∪ B, t ≠ 0 ∧ Alive false ⊤ ω t := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht | ht
    · have := (Finset.mem_sdiff.1 ht).1
      exact ⟨(pathF_le _ _ this).2, alive_path κ ω' i hi t this⟩
    · have := (Finset.mem_sdiff.1 ht).1
      exact ⟨(pathF_le _ _ this).2, alive_path κ ω' j hj t this⟩
  have hdisj : ∀ s ∈ A ∪ B, ∀ t ∈ A ∪ B, s ≠ t → ∀ c : Fin d, (ω s).1 c ≠ 0 → (ω t).1 c = 0 := by
    intro s hs t ht hst c hsc
    by_contra htc
    have key : ∀ s t, s ∈ A ∪ B → t ∈ A ∪ B → s < t → (ω s).1 c ≠ 0 → (ω t).1 c ≠ 0 →
        False := by
      intro s t hs ht hlt hsc htc
      have hmem : t ∈ {k : ℕ | k ≠ 0 ∧ Retained ω k ∧
          ∃ j < k, j ≠ 0 ∧ Retained ω j ∧ ∃ i : Fin d, (ω j).1 i ≠ 0 ∧ (ω k).1 i ≠ 0} :=
        ⟨(halive t ht).1, alive_retained κ ω' t (halive t ht).2, s, hlt, (halive s hs).1,
          alive_retained κ ω' s (halive s hs).2, c, hsc, htc⟩
      unfold axisReps at hax
      rw [Set.encard_eq_zero] at hax
      rw [hax] at hmem
      exact hmem
    rcases lt_or_gt_of_ne hst with hlt | hlt
    · exact key s t hs ht hlt hsc htc
    · exact key t s ht hs hlt htc hsc
  have hsum : pos ω i - pos ω j = ∑ t ∈ A, (ω t).1 - ∑ t ∈ B, (ω t).1 := by
    rw [pos_eq_sum, pos_eq_sum, hA, hB, ← Finset.sum_sdiff_sub_sum_sdiff]
  have hdAB : Disjoint A B := disjoint_sdiff_sdiff
  have hcoord : ∀ c, ((pos ω i - pos ω j) c).natAbs = ∑ t ∈ A ∪ B, ((ω t).1 c).natAbs := by
    intro c
    rw [hsum, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
    by_cases hex : ∃ s ∈ A ∪ B, (ω s).1 c ≠ 0
    · obtain ⟨s, hs, hsc⟩ := hex
      have h0 : ∀ t ∈ A ∪ B, t ≠ s → (ω t).1 c = 0 := fun t ht hts =>
        hdisj s hs t ht (Ne.symm hts) c hsc
      rw [Finset.sum_eq_single_of_mem (f := fun t => ((ω t).1 c).natAbs) s hs
        (fun t ht hts => by rw [h0 t ht hts]; rfl)]
      rcases Finset.mem_union.1 hs with hsA | hsB
      · rw [Finset.sum_eq_single_of_mem (s := A) s hsA
            (fun t ht hts => h0 t (Finset.mem_union_left _ ht) hts),
          Finset.sum_eq_zero (s := B) (fun t ht => h0 t (Finset.mem_union_right _ ht)
            (fun hts => Finset.disjoint_left.1 hdAB hsA (hts ▸ ht))), sub_zero]
      · rw [Finset.sum_eq_single_of_mem (s := B) s hsB
            (fun t ht hts => h0 t (Finset.mem_union_right _ ht) hts),
          Finset.sum_eq_zero (s := A) (fun t ht => h0 t (Finset.mem_union_left _ ht)
            (fun hts => Finset.disjoint_left.1 hdAB (hts ▸ ht) hsB)), zero_sub, Int.natAbs_neg]
    · push Not at hex
      rw [Finset.sum_eq_zero (s := A) fun t ht => hex t (Finset.mem_union_left _ ht),
        Finset.sum_eq_zero (s := B) fun t ht => hex t (Finset.mem_union_right _ ht),
        Finset.sum_eq_zero fun t ht => by rw [hex t ht]; rfl]
      rfl
  have hcard : (A ∪ B).card = 1 := by
    have h1 : ∑ c, ((pos ω i - pos ω j) c).natAbs = 1 := by
      have h0 : pos ω i - pos ω j = nbr (0 : Site d) e := by
        rw [← h, nbr_eq_add]
        abel
      rw [Finset.sum_congr rfl fun c _ => by rw [h0, abs_nbr_zero e c]]
      simp
    have h2 : ∀ t ∈ A ∪ B, ∑ c, ((ω t).1 c).natAbs = 1 := by
      intro t ht
      obtain ⟨e', he'⟩ := unit_step κ ω' hinj hinf (halive t ht).1 (halive t ht).2
      rw [← hω] at he'
      simp [he', abs_nbr_zero]
    rw [Finset.sum_congr rfl fun c _ => hcoord c, Finset.sum_comm, Finset.sum_congr rfl h2] at h1
    simpa using h1
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hcard
  have step : ∀ i j : ℕ, t ∈ pathF i → t ∉ pathF j → pathF i \ pathF j = {t} →
      pathF j \ pathF i = ∅ → i ≠ 0 ∧ parent i = j := by
    intro i j hti htj h1 h2
    have hi0 : i ≠ 0 := by
      intro h0
      rw [h0, pathF_zero] at hti
      simp at hti
    have hsub : pathF j ⊆ pathF i := Finset.sdiff_eq_empty_iff_subset.1 h2
    have hit : i = t := by
      by_contra hne
      have hiP : i ∈ pathF i := by
        rw [pathF_of_ne hi0]
        exact Finset.mem_insert_self _ _
      have hij : i ∈ pathF j := by
        by_contra hij
        have : i ∈ pathF i \ pathF j := Finset.mem_sdiff.2 ⟨hiP, hij⟩
        rw [h1, Finset.mem_singleton] at this
        exact hne this
      exact htj (pathF_mem_subset j i hij hti)
    subst hit
    refine ⟨hi0, ?_⟩
    have hnot : i ∉ pathF (parent i) := fun h => by
      have := (pathF_le _ _ h).1
      have := Index.parent_lt hi0
      omega
    have hPj : pathF j = pathF (parent i) := by
      ext s
      constructor
      · intro hs
        have := hsub hs
        rw [pathF_of_ne hi0, Finset.mem_insert] at this
        rcases this with rfl | this
        · exact absurd hs htj
        · exact this
      · intro hs
        by_contra hsj
        have hsi : s ∈ pathF i := by
          rw [pathF_of_ne hi0]
          exact Finset.mem_insert_of_mem hs
        have : s ∈ pathF i \ pathF j := Finset.mem_sdiff.2 ⟨hsi, hsj⟩
        rw [h1, Finset.mem_singleton] at this
        exact hnot (this ▸ hs)
    have hmax : ∀ a b : ℕ, pathF a = pathF b → a ≤ b := by
      intro a b hab
      by_cases ha : a = 0
      · omega
      · have : a ∈ pathF b := by
          rw [← hab, pathF_of_ne ha]
          exact Finset.mem_insert_self _ _
        exact (pathF_le _ _ this).1
    exact le_antisymm (hmax _ _ hPj.symm) (hmax _ _ hPj)
  have htm : t ∈ A ∪ B := by
    rw [ht]
    exact Finset.mem_singleton_self t
  rcases Finset.mem_union.1 htm with htA | htB
  · have hA1 : A = {t} := Finset.Subset.antisymm (ht ▸ Finset.subset_union_left)
      (Finset.singleton_subset_iff.2 htA)
    have hB0 : B = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
      have : s ∈ A ∪ B := Finset.mem_union_right _ hs
      rw [ht, Finset.mem_singleton] at this
      exact Finset.disjoint_left.1 hdAB htA (this ▸ hs)
    exact Or.inl (step i j (Finset.mem_sdiff.1 htA).1 (Finset.mem_sdiff.1 htA).2 hA1 hB0)
  · have hB1 : B = {t} := Finset.Subset.antisymm (ht ▸ Finset.subset_union_right)
      (Finset.singleton_subset_iff.2 htB)
    have hA0 : A = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
      have : s ∈ A ∪ B := Finset.mem_union_left _ hs
      rw [ht, Finset.mem_singleton] at this
      exact Finset.disjoint_left.1 hdAB (this ▸ hs) htB
    exact Or.inr (step j i (Finset.mem_sdiff.1 htB).1 (Finset.mem_sdiff.1 htB).2 hB1 hA0)

/-! ## The weak run at the vertex `k` -/

variable (k : ℕ)

/-- The vertices which take part in the weak run at `k`. -/
def Part (j : ℕ) : Prop :=
  Alive false ⊤ (walkMarks false κ ω') j ∧
    ∀ t ∈ pathF j, parent t = k → childNo t = 0 ∧ aW κ ω' k = true

lemma part_zero : Part κ ω' k 0 :=
  ⟨alive_root_top false _, fun t ht => by simp [pathF_zero] at ht⟩

lemma part_iff {c : ℕ} (hc : c ≠ 0) :
    Part κ ω' k c ↔ Alive false ⊤ (walkMarks false κ ω') c ∧ Part κ ω' k (parent c) ∧
      (parent c = k → childNo c = 0 ∧ aW κ ω' k = true) := by
  unfold Part
  rw [pathF_of_ne hc]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, ⟨alive_parent κ ω' hc ha, fun t ht => h t (Finset.mem_insert_of_mem ht)⟩,
      h c (Finset.mem_insert_self _ _)⟩
  · rintro ⟨ha, hp, h⟩
    refine ⟨ha, fun t ht => ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact h
    · exact hp.2 t ht

/-- The sleeper bits before any particle has arrived. -/
def init0 (x : Site d) : Option ℕ := if κ.1.1 x then none else some 0

/-- The number of instructions used by the vertex `j` in the weak run at `k`. -/
noncomputable def cnt (j : ℕ) : ℕ :=
  if j = k then
    (if aW κ ω' k then jumpAt (κ.1.2 (pos (walkMarks false κ ω') k)) 0 + 1 else 0)
  else if bW κ ω' j then
    (if aW κ ω' j then jumpAt (κ.1.2 (pos (walkMarks false κ ω') j)) 0 + 2 else 1)
  else jumpAt (κ.1.2 (pos (walkMarks false κ ω') j)) (aW κ ω' j).toNat + 1

/-- The final state of the site of `j`. -/
noncomputable def fin (j : ℕ) : Option ℕ :=
  if j = k then some 1 else if bW κ ω' j then none else some 0

/-- The state after the vertices below `K` have been toppled. -/
structure Inv (K : ℕ) (s : (Site d → Option ℕ) × (Site d → ℕ)) : Prop where
  on : ∀ j, Part κ ω' k j → s.1 (pos (walkMarks false κ ω') j) =
    if j < K then fin κ ω' k j
    else if j = 0 ∨ parent j < K then arrive (init0 κ (pos (walkMarks false κ ω') j))
    else init0 κ (pos (walkMarks false κ ω') j)
  off : ∀ x, (∀ j, Part κ ω' k j → pos (walkMarks false κ ω') j ≠ x) →
    s.1 x = init0 κ x ∧ s.2 x = 0
  num : ∀ j, Part κ ω' k j → s.2 (pos (walkMarks false κ ω') j) =
    if j < K then cnt κ ω' k j else 0

include hinj in
lemma inv_zero : Inv κ ω' k 0 (initK (δ₀ d) κ.1.1, fun _ => 0) := by
  have h0 : pos (walkMarks false κ ω') 0 = 0 := by rw [pos]
  have hinit : ∀ x : Site d, x ≠ 0 → initK (δ₀ d) κ.1.1 x = init0 κ x := by
    intro x hx
    simp [initK, δ₀, Finsupp.single_eq_of_ne hx, init0]
  refine ⟨fun j hj => ?_, fun x hx => ⟨hinit x fun h => ?_, rfl⟩, fun j _ => by simp⟩
  · rw [ite_eq_right (Nat.not_lt_zero j)]
    by_cases hj0 : j = 0
    · subst hj0
      simp [h0, initK, δ₀, init0]
    · rw [ite_eq_right (by omega)]
      exact hinit _ fun h => hj0 (hinj hj.1 (alive_root_top false _) (h.trans h0.symm))
  · exact hx 0 (part_zero κ ω' k) (h0.trans h.symm)

/-- The number of jumps of the vertex `j` in the weak run at `k`. -/
noncomputable def jumps (j : ℕ) : ℕ :=
  if j = k then (aW κ ω' k).toNat else 1 + (aW κ ω' j).toNat - (bW κ ω' j).toNat

/-- The jump number `i` from the position of `j` is retained. -/
def Ret (j i : ℕ) : Prop :=
  κ.2 (pos (walkMarks false κ ω') j)
    (jumpAt (κ.1.2 (pos (walkMarks false κ ω') j)) i) = true

include hinj in
/-- A retained jump of the weak run leads to a child which takes part. -/
lemma jump_child {K i : ℕ} (hK : Part κ ω' k K) (hi : i < jumps κ ω' k K) (hr : Ret κ ω' K i)
    (e : Fin d × Bool) (he : κ.1.2 (pos (walkMarks false κ ω') K)
      (jumpAt (κ.1.2 (pos (walkMarks false κ ω') K)) i) = some e) :
    Part κ ω' k (2 * K + 1 + i) ∧
      pos (walkMarks false κ ω') (2 * K + 1 + i) = nbr (pos (walkMarks false κ ω') K) e := by
  have hi' : i < 1 + (aW κ ω' K).toNat - (bW κ ω' K).toNat ∧
      (K = k → i = 0 ∧ aW κ ω' k = true) := by
    unfold jumps at hi
    split_ifs at hi with hk
    · subst hk
      have h2 := Bool.toNat_le (aW κ ω' K)
      have h3 := Bool.toNat_le (bW κ ω' K)
      have ha : aW κ ω' K = true := by
        cases h : aW κ ω' K
        · rw [h] at hi
          simp at hi
        · rfl
      exact ⟨by omega, fun _ => ⟨by omega, ha⟩⟩
    · exact ⟨hi, fun h => absurd h hk⟩
  have hi2 : i < 2 := by
    have := Bool.toNat_le (aW κ ω' K)
    omega
  have hc0 : 2 * K + 1 + i ≠ 0 := by omega
  have hp : parent (2 * K + 1 + i) = K := by
    unfold parent
    omega
  have hcn : childNo (2 * K + 1 + i) = i := by
    unfold childNo
    omega
  have halive : Alive false ⊤ (walkMarks false κ ω') (2 * K + 1 + i) := by
    rw [alive_child κ ω' hinj hc0 hp hK.1, hcn]
    exact ⟨hi'.1, hr⟩
  refine ⟨(part_iff κ ω' k hc0).2 ⟨halive, hp.symm ▸ hK, fun h => ?_⟩, ?_⟩
  · rw [hp] at h
    rw [hcn]
    exact hi'.2 h
  · have hstep := (child κ ω' hinj hK.1 hc0 hp (hcn.symm ▸ hi'.1)).1
    rw [pos_child _ hc0, hp, hstep, hcn, jumpDir, he, nbr_eq_add (pos (walkMarks false κ ω') K)]

include hinj in
/-- One jump of the weak run. -/
lemma jump_step {K i n : ℕ} (hK : Part κ ω' k K) (hi : i < jumps κ ω' k K) (v : Site d)
    (s : (Site d → Option ℕ) × (Site d → ℕ)) (e : Fin d × Bool)
    (he : κ.1.2 (pos (walkMarks false κ ω') K)
      (jumpAt (κ.1.2 (pos (walkMarks false κ ω') K)) i) = some e)
    (hy : s.1 (pos (walkMarks false κ ω') K) = some (n + 1))
    (hv : keepsW {v} (pos (walkMarks false κ ω') K) < n + 1)
    (hc : s.2 (pos (walkMarks false κ ω') K)
      = jumpAt (κ.1.2 (pos (walkMarks false κ ω') K)) i) :
    ∃ s', Run κ v s [pos (walkMarks false κ ω') K] s' ∧
      s'.1 (pos (walkMarks false κ ω') K) = some n ∧
      (Ret κ ω' K i → s'.1 (pos (walkMarks false κ ω') (2 * K + 1 + i))
        = arrive (s.1 (pos (walkMarks false κ ω') (2 * K + 1 + i)))) ∧
      (∀ x, x ≠ pos (walkMarks false κ ω') K →
        (Ret κ ω' K i → x ≠ pos (walkMarks false κ ω') (2 * K + 1 + i)) → s'.1 x = s.1 x) ∧
      s'.2 = Function.update s.2 (pos (walkMarks false κ ω') K)
        (jumpAt (κ.1.2 (pos (walkMarks false κ ω') K)) i + 1) := by
  refine ⟨_, run_jump s _ n _ e hy hv hc he, ?_, fun hr => ?_, fun x hx hxr => ?_, rfl⟩
  · simp only [jumpConf]
    split_ifs
    · rw [Function.update_of_ne (nbr_ne_self _ e).symm, Function.update_self]
    · rw [Function.update_self]
  · rw [(jump_child κ ω' hinj k hK hi hr e he).2]
    have hr' := hr
    unfold Ret at hr'
    simp only [jumpConf]
    rw [ite_eq_left hr', Function.update_self]
  · simp only [jumpConf]
    split_ifs with hr
    · have hx' := hxr hr
      rw [(jump_child κ ω' hinj k hK hi hr e he).2] at hx'
      rw [Function.update_of_ne hx', Function.update_of_ne hx]
    · rw [Function.update_of_ne hx]

include hinj hinf in
/-- The topplings of the vertex `K`, from a state where one particle has arrived at it. -/
lemma toppled (K : ℕ) (hK : Part κ ω' k K) (hka : Alive false ⊤ (walkMarks false κ ω') k)
    (s : (Site d → Option ℕ) × (Site d → ℕ))
    (hy : s.1 (pos (walkMarks false κ ω') K)
      = arrive (init0 κ (pos (walkMarks false κ ω') K)))
    (hc : s.2 (pos (walkMarks false κ ω') K) = 0) :
    ∃ s', Run κ (pos (walkMarks false κ ω') k) s
        (List.replicate (cnt κ ω' k K) (pos (walkMarks false κ ω') K)) s' ∧
      s'.1 (pos (walkMarks false κ ω') K) = fin κ ω' k K ∧
      (∀ i < jumps κ ω' k K, Ret κ ω' K i →
        s'.1 (pos (walkMarks false κ ω') (2 * K + 1 + i))
          = arrive (s.1 (pos (walkMarks false κ ω') (2 * K + 1 + i)))) ∧
      (∀ x, x ≠ pos (walkMarks false κ ω') K →
        (∀ i < jumps κ ω' k K, Ret κ ω' K i →
          x ≠ pos (walkMarks false κ ω') (2 * K + 1 + i)) → s'.1 x = s.1 x) ∧
      s'.2 = Function.update s.2 (pos (walkMarks false κ ω') K) (cnt κ ω' k K) := by
  set y := pos (walkMarks false κ ω') K with hydef
  set J := κ.1.2 y with hJ
  have hJinf : {i | J i ≠ none}.Infinite := hinf y
  have haK : aW κ ω' K = κ.1.1 y := rfl
  have hbK : bW κ ω' K = gapBit J (aW κ ω' K).toNat := rfl
  have hy1 : s.1 y = some (1 + (aW κ ω' K).toNat) := by
    rw [hy, haK, init0]
    cases κ.1.1 y <;> rfl
  have hkeep : K ≠ k → keepsW {pos (walkMarks false κ ω') k} y = 0 := by
    intro h
    unfold keepsW
    exact ite_eq_right fun h' => h (hinj hK.1 hka h')
  have hkeep1 : keepsW {pos (walkMarks false κ ω') k} y ≤ 1 := by
    unfold keepsW
    split_ifs <;> omega
  -- the two kinds of last instruction
  have last : ∀ (s1 : (Site d → Option ℕ) × (Site d → ℕ)) (u : ℕ), K ≠ k →
      s1.1 y = some 1 → s1.2 y = u → bW κ ω' K = true → J u = none →
      ∃ s', Run κ (pos (walkMarks false κ ω') k) s1 [y] s' ∧ s'.1 y = none ∧
        (∀ x, x ≠ y → s'.1 x = s1.1 x) ∧ s'.2 = Function.update s1.2 y (u + 1) := by
    intro s1 u hk h1 h2 _ h3
    refine ⟨_, run_sleep s1 y u h1 (by rw [hkeep hk]; omega) h2 h3, ?_, fun x hx => ?_, rfl⟩
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne hx _ _
  cases ha : aW κ ω' K with
  | false =>
    by_cases hk : K = k
    · have hj : jumps κ ω' k K = 0 := by
        rw [jumps, ite_eq_left hk, ← hk, ha]
        rfl
      have hc0 : cnt κ ω' k K = 0 := by
        rw [cnt, ite_eq_left hk, ← hk, ha]
        rfl
      refine ⟨s, by rw [hc0]; exact run_nil s, ?_, fun i hi => by omega, fun x _ _ => rfl, ?_⟩
      · rw [hy1, ha, fin, ite_eq_left hk]
        rfl
      · rw [hc0, ← hc, Function.update_eq_self]
    · have h1 : s.1 y = some 1 := by rw [hy1, ha]; rfl
      cases hb : bW κ ω' K with
      | true =>
        have hJ0 : J 0 = none := by
          rw [hbK, ha] at hb
          exact none_of_lt_zero J hJinf (by simpa [gapBit] using hb)
        have hj : jumps κ ω' k K = 0 := by
          rw [jumps, ite_eq_right hk, ha, hb]
          rfl
        have hc1 : cnt κ ω' k K = 1 := by
          rw [cnt, ite_eq_right hk, hb, ha]
          rfl
        obtain ⟨s', hrun, h2, h3, h4⟩ := last s 0 hk h1 hc hb hJ0
        refine ⟨s', by rw [hc1]; exact hrun, ?_, fun i hi => by omega, fun x hx _ => h3 x hx, ?_⟩
        · rw [h2, fin, ite_eq_right hk, hb]
          rfl
        · rw [h4, hc1]
      | false =>
        have hJ0 : jumpAt J 0 = 0 := by
          rw [hbK, ha] at hb
          simpa [gapBit] using hb
        have hj : jumps κ ω' k K = 1 := by
          rw [jumps, ite_eq_right hk, ha, hb]
          rfl
        have hc1 : cnt κ ω' k K = jumpAt J 0 + 1 := by
          rw [cnt, ite_eq_right hk, hb, ha]
          rfl
        obtain ⟨e, he⟩ := jump_at J hJinf 0
        obtain ⟨s', hrun, h2, h3, h4, h5⟩ := jump_step κ ω' hinj k (n := 0) hK
          (i := 0) (by omega) (pos (walkMarks false κ ω') k) s e he h1
          (by rw [← hydef, hkeep hk]; omega) (by rw [← hydef, ← hJ, hJ0]; exact hc)
        refine ⟨s', ?_, ?_, fun i hi hr => ?_, fun x hx hxr => h4 x hx (hxr 0 (by omega)), ?_⟩
        · rw [hc1, hJ0]
          exact hrun
        · rw [h2, fin, ite_eq_right hk, hb]
          rfl
        · obtain rfl : i = 0 := by omega
          exact h3 hr
        · rw [h5, hc1]
  | true =>
    have h2 : s.1 y = some 2 := by rw [hy1, ha]; rfl
    have hjpos : 0 < jumps κ ω' k K := by
      unfold jumps
      split_ifs with hk
      · rw [← hk, ha]
        decide
      · rw [ha]
        cases bW κ ω' K <;> decide
    have hsl := run_sleeps (κ := κ) (v := pos (walkMarks false κ ω') k) s y h2 (jumpAt J 0)
      (fun i hi => by
        rw [hc, Nat.zero_add]
        exact none_of_lt_zero J hJinf hi)
    rw [hc, Nat.zero_add] at hsl
    obtain ⟨e, he⟩ := jump_at J hJinf 0
    obtain ⟨s1, hrun1, g1, g2, g3, g4⟩ := jump_step κ ω' hinj k (n := 1) hK
      (i := 0) hjpos (pos (walkMarks false κ ω') k)
      (s.1, Function.update s.2 y (jumpAt J 0)) e he h2
      (by rw [← hydef]; omega) (Function.update_self _ _ _)
    rw [← hydef] at hrun1 g1 g3 g4
    rw [← hJ] at g4
    dsimp only at g2 g3 g4
    rw [Function.update_idem] at g4
    have hrun := run_append hsl hrun1
    rw [← List.replicate_succ'] at hrun
    by_cases hk : K = k
    · have hj : jumps κ ω' k K = 1 := by
        rw [jumps, ite_eq_left hk, ← hk, ha]
        rfl
      have hc1 : cnt κ ω' k K = jumpAt J 0 + 1 := by
        rw [cnt, ite_eq_left hk, ← hk, ha]
        rfl
      refine ⟨s1, by rw [hc1]; exact hrun, ?_, fun i hi hr => ?_,
        fun x hx hxr => g3 x hx (hxr 0 hjpos), by rw [g4, hc1]⟩
      · rw [g1, fin, ite_eq_left hk]
      · obtain rfl : i = 0 := by omega
        exact g2 hr
    · have hc2 : s1.2 y = jumpAt J 0 + 1 := by rw [g4, Function.update_self]
      cases hb : bW κ ω' K with
      | true =>
        have hJ1 : J (jumpAt J 0 + 1) = none := by
          rw [hbK, ha] at hb
          exact none_of_gap_one J hJinf (by simpa [gapBit] using hb)
        have hj : jumps κ ω' k K = 1 := by
          rw [jumps, ite_eq_right hk, ha, hb]
          rfl
        have hc3 : cnt κ ω' k K = jumpAt J 0 + 1 + 1 := by
          rw [cnt, ite_eq_right hk, hb, ha]
          rfl
        obtain ⟨s', hrun2, f1, f2, f3⟩ := last s1 _ hk g1 hc2 hb hJ1
        refine ⟨s', ?_, ?_, fun i hi hr => ?_, fun x hx hxr => ?_, ?_⟩
        · rw [hc3, List.replicate_succ']
          exact run_append hrun hrun2
        · rw [f1, fin, ite_eq_right hk, hb]
          rfl
        · obtain rfl : i = 0 := by omega
          have hne : pos (walkMarks false κ ω') (2 * K + 1 + 0) ≠ y := by
            rw [(jump_child κ ω' hinj k hK hjpos hr e he).2]
            exact nbr_ne_self _ _
          rw [f2 _ hne]
          exact g2 hr
        · rw [f2 x hx]
          exact g3 x hx (hxr 0 hjpos)
        · rw [f3, g4, Function.update_idem, hc3]
      | false =>
        have hJ1 : jumpAt J 1 = jumpAt J 0 + 1 := by
          rw [hbK, ha] at hb
          have h3 : ¬ jumpAt J 0 + 1 < jumpAt J 1 := by simpa [gapBit] using hb
          have := jumpAt_lt J hJinf (Nat.zero_lt_one)
          omega
        have hj : jumps κ ω' k K = 2 := by
          rw [jumps, ite_eq_right hk, ha, hb]
          rfl
        have hc3 : cnt κ ω' k K = jumpAt J 0 + 1 + 1 := by
          rw [cnt, ite_eq_right hk, hb, ha, ← hydef, ← hJ]
          exact congrArg (· + 1) hJ1
        obtain ⟨e', he'⟩ := jump_at J hJinf 1
        obtain ⟨s', hrun2, f1, f3, f2, f4⟩ := jump_step κ ω' hinj k (n := 0) hK
          (i := 1) (by omega) (pos (walkMarks false κ ω') k) s1 e' he' g1
          (by rw [← hydef, hkeep hk]; omega) (by rw [← hydef, ← hJ, hJ1]; exact hc2)
        rw [← hydef] at hrun2 f1 f2 f4
        rw [← hJ, hJ1] at f4
        have hr0 : Ret κ ω' K 0 → pos (walkMarks false κ ω') (2 * K + 1 + 0)
            = nbr y e := fun hr => (jump_child κ ω' hinj k hK hjpos hr e he).2
        have hr1 : Ret κ ω' K 1 → pos (walkMarks false κ ω') (2 * K + 1 + 1)
            = nbr y e' := fun hr => (jump_child κ ω' hinj k hK (by omega) hr e' he').2
        have hne01 : Ret κ ω' K 0 → Ret κ ω' K 1 →
            pos (walkMarks false κ ω') (2 * K + 1 + 0)
              ≠ pos (walkMarks false κ ω') (2 * K + 1 + 1) := by
          intro h0 h1 h
          have := hinj (jump_child κ ω' hinj k hK hjpos h0 e he).1.1
            (jump_child κ ω' hinj k hK (by omega) h1 e' he').1.1 h
          omega
        refine ⟨s', ?_, ?_, fun i hi hr => ?_, fun x hx hxr => ?_, ?_⟩
        · rw [hc3, List.replicate_succ']
          exact run_append hrun hrun2
        · rw [f1, fin, ite_eq_right hk, hb]
          rfl
        · have hi01 : i = 0 ∨ i = 1 := by omega
          rcases hi01 with rfl | rfl
          · rw [f2 _ (by rw [hr0 hr]; exact nbr_ne_self _ _) (fun h1 => hne01 hr h1)]
            exact g2 hr
          · rw [f3 hr, g3 _ (by rw [hr1 hr]; exact nbr_ne_self _ _)
              (fun h0 => (hne01 h0 hr).symm)]
        · rw [f2 x hx (hxr 1 (by omega))]
          exact g3 x hx (hxr 0 hjpos)
        · rw [f4, g4, Function.update_idem, hc3]

include hinj hinf in
/-- One step: the vertex `K` is toppled. -/
lemma step (K : ℕ) (hK : Part κ ω' k K) (hka : Alive false ⊤ (walkMarks false κ ω') k)
    (s : (Site d → Option ℕ) × (Site d → ℕ)) (hs : Inv κ ω' k K s) :
    ∃ s', Run κ (pos (walkMarks false κ ω') k) s
        (List.replicate (cnt κ ω' k K) (pos (walkMarks false κ ω') K)) s' ∧
      Inv κ ω' k (K + 1) s' := by
  have hy : s.1 (pos (walkMarks false κ ω') K)
      = arrive (init0 κ (pos (walkMarks false κ ω') K)) := by
    rw [hs.on K hK, ite_eq_right (lt_irrefl K), ite_eq_left]
    rcases Nat.eq_zero_or_pos K with h | h
    · exact Or.inl h
    · exact Or.inr (Index.parent_lt h.ne')
  have hc : s.2 (pos (walkMarks false κ ω') K) = 0 := by
    rw [hs.num K hK, ite_eq_right (lt_irrefl K)]
  obtain ⟨s', hrun, h1, h2, h3, h4⟩ := toppled κ ω' hinj hinf k K hK hka s hy hc
  refine ⟨s', hrun, ?_⟩
  have hch : ∀ i < jumps κ ω' k K, Ret κ ω' K i → Part κ ω' k (2 * K + 1 + i) := by
    intro i hi hr
    obtain ⟨e, he⟩ := jump_at _ (hinf (pos (walkMarks false κ ω') K)) i
    exact (jump_child κ ω' hinj k hK hi hr e he).1
  have hne : ∀ j, Part κ ω' k j → j ≠ K →
      pos (walkMarks false κ ω') j ≠ pos (walkMarks false κ ω') K :=
    fun j hj hjK h => hjK (hinj hj.1 hK.1 h)
  refine ⟨fun j hj => ?_, fun x hx => ?_, fun j hj => ?_⟩
  · by_cases hjK : j = K
    · subst hjK
      rw [h1, ite_eq_left (Nat.lt_succ_self j)]
    by_cases hnew : ∃ i, i < jumps κ ω' k K ∧ Ret κ ω' K i ∧ j = 2 * K + 1 + i
    · obtain ⟨i, hi, hr, rfl⟩ := hnew
      have hp : parent (2 * K + 1 + i) = K := by
        have : i < 2 := by
          unfold jumps at hi
          have := Bool.toNat_le (aW κ ω' K)
          have := Bool.toNat_le (aW κ ω' k)
          split_ifs at hi <;> omega
        unfold parent
        omega
      rw [h2 i hi hr, hs.on _ hj, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (Or.inr (by omega))]
    · have hsame : s'.1 (pos (walkMarks false κ ω') j) = s.1 (pos (walkMarks false κ ω') j) := by
        refine h3 _ (hne j hj hjK) fun i hi hr h => hnew ⟨i, hi, hr, ?_⟩
        exact hinj hj.1 (hch i hi hr).1 h
      have hpar : j ≠ 0 → parent j ≠ K := by
        intro hj0 hp
        have hcj : j = 2 * K + 1 + childNo j := by
          unfold parent at hp
          unfold childNo
          omega
        have hlt := (alive_child κ ω' hinj hj0 hp hK.1).1 hj.1
        refine hnew ⟨childNo j, ?_, hlt.2, hcj⟩
        unfold jumps
        split_ifs with hk
        · have := ((part_iff κ ω' k hj0).1 hj).2.2 (hp.trans hk)
          rw [this.1, this.2]
          decide
        · exact hlt.1
      have e1 : j < K + 1 ↔ j < K := by omega
      have e2 : (j = 0 ∨ parent j < K + 1) ↔ (j = 0 ∨ parent j < K) := by
        rcases eq_or_ne j 0 with h | h
        · simp [h]
        · have := hpar h
          omega
      rw [hsame, hs.on j hj]
      simp only [e1, e2]
  · have hxK : x ≠ pos (walkMarks false κ ω') K := fun h => hx K hK h.symm
    have h5 := h3 x hxK fun i hi hr h => hx _ (hch i hi hr) h.symm
    refine ⟨h5.trans (hs.off x hx).1, ?_⟩
    rw [h4, Function.update_of_ne hxK]
    exact (hs.off x hx).2
  · rw [h4]
    by_cases hjK : j = K
    · subst hjK
      rw [Function.update_self, ite_eq_left (Nat.lt_succ_self j)]
    · rw [Function.update_of_ne (hne j hj hjK), hs.num j hj]
      have e1 : j < K + 1 ↔ j < K := by omega
      simp only [e1]

/-- The topplings of the vertices below `K`. -/
noncomputable def lst (K : ℕ) : List (Site d) :=
  open scoped Classical in
  (List.range K).flatMap fun j =>
    if Part κ ω' k j then List.replicate (cnt κ ω' k j) (pos (walkMarks false κ ω') j) else []

open scoped Classical in
lemma lst_succ (K : ℕ) : lst κ ω' k (K + 1) = lst κ ω' k K ++
    (if Part κ ω' k K then List.replicate (cnt κ ω' k K) (pos (walkMarks false κ ω') K)
      else []) := by
  simp [lst, List.range_succ, List.flatMap_append]

lemma lst_prefix {j K : ℕ} (h : j ≤ K) : lst κ ω' k j <+: lst κ ω' k K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ K _ ih =>
    rw [lst_succ]
    exact ih.trans (List.prefix_append _ _)

lemma mem_lst {K : ℕ} {x : Site d} (h : x ∈ lst κ ω' k K) :
    ∃ j, Part κ ω' k j ∧ pos (walkMarks false κ ω') j = x := by
  classical
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
  split_ifs at hj with hp
  · exact ⟨j, hp, (List.eq_of_mem_replicate hj).symm⟩
  · simp at hj

include hinj hinf in
lemma runs (hka : Alive false ⊤ (walkMarks false κ ω') k) (K : ℕ) :
    ∃ s, Run κ (pos (walkMarks false κ ω') k) (initK (δ₀ d) κ.1.1, fun _ => 0)
      (lst κ ω' k K) s ∧ Inv κ ω' k K s := by
  classical
  induction K with
  | zero => exact ⟨_, run_nil _, inv_zero κ ω' hinj k⟩
  | succ K ih =>
    obtain ⟨s, hrun, hs⟩ := ih
    by_cases hK : Part κ ω' k K
    · obtain ⟨s', hrun', hs'⟩ := step κ ω' hinj hinf k K hK hka s hs
      refine ⟨s', ?_, hs'⟩
      rw [lst_succ, ite_eq_left hK]
      exact run_append hrun hrun'
    · refine ⟨s, by rw [lst_succ, ite_eq_right hK, List.append_nil]; exact hrun,
        fun j hj => ?_, hs.off, fun j hj => ?_⟩
      · have hjK : j ≠ K := fun h => hK (h ▸ hj)
        have hpar : j ≠ 0 → parent j ≠ K := fun hj0 h =>
          hK (h ▸ ((part_iff κ ω' k hj0).1 hj).2.1)
        have e1 : j < K + 1 ↔ j < K := by omega
        have e2 : (j = 0 ∨ parent j < K + 1) ↔ (j = 0 ∨ parent j < K) := by
          rcases eq_or_ne j 0 with h | h
          · simp [h]
          · have := hpar h
            omega
        rw [hs.on j hj]
        simp only [e1, e2]
      · have hjK : j ≠ K := fun h => hK (h ▸ hj)
        have e1 : j < K + 1 ↔ j < K := by omega
        rw [hs.num j hj]
        simp only [e1]

include hinj hinf in
/-- The visited sites and the final state of the weak run at `k`. -/
lemma weak (hleast : LeastWStmt) (hka : Alive false ⊤ (walkMarks false κ ω') k)
    (hfin : {j | Alive false ⊤ (walkMarks false κ ω') j}.Finite) :
    (∀ x, x ∈ VisitedW nbr Set.univ {pos (walkMarks false κ ω') k} (δ₀ d) κ ↔
      ∃ j, Part κ ω' k j ∧ pos (walkMarks false κ ω') j = x) ∧
    ∀ j, Part κ ω' k j →
      (holdK nbr Set.univ {pos (walkMarks false κ ω') k} (δ₀ d) κ).1
        (pos (walkMarks false κ ω') j) = fin κ ω' k j := by
  set v := pos (walkMarks false κ ω') k with hv
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hlt : ∀ j, Part κ ω' k j → j < N + 1 := fun j hj => Nat.lt_succ_of_le (hN hj.1)
  obtain ⟨s, hrun, hs⟩ := runs κ ω' hinj hinf k hka (N + 1)
  rw [← hv] at hrun
  have hrl : runListK nbr (δ₀ d) κ (lst κ ω' k (N + 1)) = s := hrun.2
  have hfinal : ∀ j, Part κ ω' k j → s.1 (pos (walkMarks false κ ω') j) = fin κ ω' k j :=
    fun j hj => by rw [hs.on j hj, ite_eq_left (hlt j hj)]
  have hleg : LegalW nbr Set.univ {v} (δ₀ d) κ (lst κ ω' k (N + 1)) :=
    fun t ht => ⟨Set.mem_univ _, hrun.1 t ht⟩
  have hst : StableW nbr Set.univ {v} (δ₀ d) κ (lst κ ω' k (N + 1)) := by
    intro x _
    rw [hrl]
    by_cases hx : ∃ j, Part κ ω' k j ∧ pos (walkMarks false κ ω') j = x
    · obtain ⟨j, hj, rfl⟩ := hx
      rw [hfinal j hj, fin]
      split_ifs with h1
      · have h2 : keepsW {v} (pos (walkMarks false κ ω') j) = 1 := by
          unfold keepsW
          exact ite_eq_left (show pos (walkMarks false κ ω') j = v by rw [h1])
        rw [h2]
        exact le_rfl
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · rw [(hs.off x fun j hj h => hx ⟨j, hj, h⟩).1, init0]
      split_ifs <;> exact Nat.zero_le _
  obtain ⟨-, hhold, hvis⟩ := hleast (Site d) d nbr Set.univ {v} (δ₀ d) κ _ hleg hst
  refine ⟨fun x => ?_, fun j hj => by rw [hhold, hrl]; exact hfinal j hj⟩
  rw [hvis]
  constructor
  · rintro ⟨-, t, -, hpos⟩
    by_contra hx
    have hnot : x ∉ (lst κ ω' k (N + 1)).drop t := fun h =>
      hx (mem_lst κ ω' k (List.mem_of_mem_drop h))
    have h1 := actives_pos_foldl (κ := κ) x _ hnot _ hpos
    unfold runListK at h1
    rw [← List.foldl_append, List.take_append_drop] at h1
    change 0 < actives ((runListK nbr (δ₀ d) κ (lst κ ω' k (N + 1))).1 x) at h1
    rw [hrl, (hs.off x fun j hj h => hx ⟨j, hj, h⟩).1, init0] at h1
    split_ifs at h1 <;> exact absurd h1 (lt_irrefl 0)
  · rintro ⟨j, hj, rfl⟩
    have hpre := lst_prefix κ ω' k (hlt j hj).le
    obtain ⟨s', hrun', hs'⟩ := runs κ ω' hinj hinf k hka j
    refine ⟨Set.mem_univ _, (lst κ ω' k j).length, hpre.length_le, ?_⟩
    have h1 : runListK nbr (δ₀ d) κ (lst κ ω' k j) = s' := hrun'.2
    rw [← List.prefix_iff_eq_take.1 hpre, h1, hs'.on j hj, ite_eq_right (lt_irrefl j),
      ite_eq_left]
    · unfold init0
      split_ifs <;> exact Nat.succ_pos _
    · rcases Nat.eq_zero_or_pos j with h | h
      · exact Or.inl h
      · exact Or.inr (Index.parent_lt h.ne')

/-! ## Names that other files use -/

lemma parent_lt {j : ℕ} (hj : j ≠ 0) : parent j < j := Index.parent_lt hj

end TreeWeak

open TreeWeak in
theorem TreeWeakStmt_holds : TreeWeakStmt := by
  intro hleast htree d κ ω' hd hinf ω hfin hax
  obtain ⟨hinj, hvis⟩ := htree d κ ω' hd hinf hfin hax
  refine ⟨hinj, hvis, fun k hk r => ?_⟩
  classical
  obtain ⟨hV, hF⟩ := weak κ ω' hinj hinf k hleast hk hfin
  have hkP : Part κ ω' k k := by
    refine ⟨hk, fun t ht h => ?_⟩
    have h1 := pathF_le k t ht
    have h2 := Index.parent_lt h1.2
    omega
  set A : Finset ℕ := if k = 0 then ∅ else {parent k} with hA
  set B : Finset ℕ :=
    if aW κ ω' k = true ∧ Alive false ⊤ ω (2 * k + 1) then {2 * k + 1} else ∅ with hB
  have hchild : parent (2 * k + 1) = k ∧ childNo (2 * k + 1) = 0 := by
    unfold parent childNo
    omega
  have memA : ∀ i ∈ A, k ≠ 0 ∧ i = parent k := by
    intro i hi
    rw [hA] at hi
    split_ifs at hi with h
    · simp at hi
    · exact ⟨h, Finset.mem_singleton.1 hi⟩
  have memB : ∀ i ∈ B, i = 2 * k + 1 ∧ aW κ ω' k = true ∧ Alive false ⊤ ω (2 * k + 1) := by
    intro i hi
    rw [hB] at hi
    split_ifs at hi with h
    · exact ⟨Finset.mem_singleton.1 hi, h⟩
    · simp at hi
  have hmem : ∀ i ∈ A ∪ B, Part κ ω' k i ∧ i ≠ k ∧
      ∃ e : Fin d × Bool, nbr (pos ω k) e = pos ω i := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨hk0, rfl⟩ := memA i hi
      obtain ⟨e, he⟩ := unit_step κ ω' hinj hinf hk0 hk
      refine ⟨((part_iff κ ω' k hk0).1 hkP).2.1, (Index.parent_lt hk0).ne, (e.1, !e.2), ?_⟩
      have h1 := pos_child ω hk0
      have h2 : (ω k).1 = nbr 0 e := he
      rw [h1, h2]
      funext c
      rcases eq_or_ne c e.1 with rfl | hc
      · cases hb : e.2 <;> simp [nbr, hb]
      · simp [nbr, Function.update_of_ne hc]
    · obtain ⟨rfl, ha, hal⟩ := memB i hi
      have h0 : 2 * k + 1 ≠ 0 := by omega
      obtain ⟨e, he⟩ := unit_step κ ω' hinj hinf h0 hal
      refine ⟨(part_iff κ ω' k h0).2 ⟨hal, hchild.1.symm ▸ hkP, fun _ => ⟨hchild.2, ha⟩⟩,
        by omega, e, ?_⟩
      have h2 : (ω (2 * k + 1)).1 = nbr 0 e := he
      rw [pos_child ω h0, hchild.1, h2, nbr_eq_add]
  have hset : (Finset.univ.filter fun e : Fin d × Bool =>
        nbr (pos ω k) e ∈ VisitedW nbr Set.univ {pos ω k} (δ₀ d) κ).image (nbr (pos ω k))
      = (A ∪ B).image (pos ω) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨j, hj, hje⟩ := (hV _).1 he
      refine ⟨j, Finset.mem_union.2 ?_, hje⟩
      rcases adj κ ω' hinj hinf hax hj.1 hk e hje.symm with ⟨hj0, hp⟩ | ⟨hk0, hp⟩
      · have h1 := ((part_iff κ ω' k hj0).1 hj).2.2 hp
        have h2 : j = 2 * k + 1 := by
          have := h1.1
          unfold parent at hp
          unfold childNo at this
          omega
        refine Or.inr ?_
        rw [hB, ite_eq_left ⟨h1.2, h2 ▸ hj.1⟩, h2]
        exact Finset.mem_singleton_self _
      · refine Or.inl ?_
        rw [hA, ite_eq_right hk0, hp]
        exact Finset.mem_singleton_self _
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hP, -, e, he⟩ := hmem i hi
      exact ⟨e, (hV _).2 ⟨i, hP, he.symm⟩, he⟩
  have hocc : ∀ i ∈ A ∪ B,
      occW (holdK nbr Set.univ {pos ω k} (δ₀ d) κ).1 (pos ω i) = (ω i).2.1 := by
    intro i hi
    obtain ⟨hP, hik, -⟩ := hmem i hi
    have h1 : (ω i).2.1 = bW κ ω' i := (facts κ ω' hinj hP.1).1
    unfold occW
    rw [hF i hP, fin, ite_eq_right hik, h1]
    cases bW κ ω' i <;> rfl
  have hinjT : Set.InjOn (pos ω) ((A ∪ B : Finset ℕ) : Set ℕ) := fun i hi j hj h =>
    hinj (hmem i hi).1.1 (hmem j hj).1.1 h
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.2 fun i hiA hiB => ?_
    have h1 := (memA i hiA)
    have h2 := (memB i hiB).1
    have := Index.parent_lt h1.1
    omega
  rw [← Finset.sum_filter, ← Finset.sum_image (s := Finset.univ.filter _)
      (f := fun x => ((occW (holdK nbr Set.univ {pos ω k} (δ₀ d) κ).1 x).toNat : ℝ) - r)
      (g := nbr (pos ω k)) (nbr_inj _).injOn, hset, Finset.sum_image hinjT,
    Finset.sum_congr rfl (fun i hi => by rw [hocc i hi]), Finset.sum_union hdisj]
  have hold : (data false ⊤ ω k).2 = aW κ ω' k := (facts κ ω' hinj hk).2.1
  unfold treeNb
  rw [hold]
  congr 1
  · rw [hA]
    split_ifs <;> simp
  · rw [hB]
    by_cases h : aW κ ω' k = true ∧ Alive false ⊤ ω (2 * k + 1)
    · rw [ite_eq_left h, ite_eq_left h, Finset.sum_singleton]
    · rw [ite_eq_right h, ite_eq_right h, Finset.sum_empty]

end ArwHighDim.Seeded
