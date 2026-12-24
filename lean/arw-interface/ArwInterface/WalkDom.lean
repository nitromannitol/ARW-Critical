/-
Activated random walk in dimension one, the driven odometer: the run uses at most as many jump
instructions at each site as the walk out of all particles (least action), and the run ends.

The proof counts. Along the run and along the walks, the particles at a site plus the jumps made
from it equal the particles which started there plus the jumps into it. A site which has an active
particle in the run therefore has used fewer jumps than the walk out, as long as this holds at its
neighbours.
-/
import ArwInterface.ConsPieces

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwInterface

namespace RunCount

/-! ### Signs and the jumps into a site -/

/-- The number of the first `k` signs at `y` which point to the right. -/
def rights (σ : ℕ → ℕ → ℤ) (y k : ℕ) : ℕ := ((Finset.range k).filter fun i => σ y i = 1).card

/-- The number of the first `k` signs at `y` which point to the left. -/
def lefts (σ : ℕ → ℕ → ℤ) (y k : ℕ) : ℕ := ((Finset.range k).filter fun i => σ y i = -1).card

/-- The number of jumps into `j` when `c y` signs have been used at each site `y`. -/
def inn (σ : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (j : ℕ) : ℕ :=
  rights σ (j - 1) (c (j - 1)) + lefts σ (j + 1) (c (j + 1))

lemma rights_succ (σ : ℕ → ℕ → ℤ) (y k : ℕ) :
    rights σ y (k + 1) = rights σ y k + if σ y k = 1 then 1 else 0 := by
  unfold rights
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma lefts_succ (σ : ℕ → ℕ → ℤ) (y k : ℕ) :
    lefts σ y (k + 1) = lefts σ y k + if σ y k = -1 then 1 else 0 := by
  unfold lefts
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma inn_zero (σ : ℕ → ℕ → ℤ) (j : ℕ) : inn σ (fun _ => 0) j = 0 := by
  simp [inn, rights, lefts]

lemma inn_mono (σ : ℕ → ℕ → ℤ) {c c' : ℕ → ℕ} (h : ∀ y, c y ≤ c' y) (j : ℕ) :
    inn σ c j ≤ inn σ c' j :=
  add_le_add
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (h _))))
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (h _))))

/-- The effect of one more sign at `x` on the jumps into `j`. -/
lemma inn_update (σ : ℕ → ℕ → ℤ) (c : ℕ → ℕ) {x j : ℕ} (hj : 1 ≤ j) :
    inn σ (Function.update c x (c x + 1)) j
      = inn σ c j + (if x + 1 = j ∧ σ x (c x) = 1 then 1 else 0)
        + (if x = j + 1 ∧ σ x (c x) = -1 then 1 else 0) := by
  have hr : rights σ (j - 1) (Function.update c x (c x + 1) (j - 1))
      = rights σ (j - 1) (c (j - 1)) + if x + 1 = j ∧ σ x (c x) = 1 then 1 else 0 := by
    by_cases h : j - 1 = x
    · have hx : x + 1 = j := by omega
      rw [h, Function.update_self, rights_succ]
      simp [hx]
    · have hx : x + 1 ≠ j := by omega
      rw [Function.update_of_ne h]
      simp [hx]
  have hl : lefts σ (j + 1) (Function.update c x (c x + 1) (j + 1))
      = lefts σ (j + 1) (c (j + 1)) + if x = j + 1 ∧ σ x (c x) = -1 then 1 else 0 := by
    by_cases h : j + 1 = x
    · rw [h, Function.update_self, lefts_succ]
      simp
    · have hx : x ≠ j + 1 := fun e => h e.symm
      rw [Function.update_of_ne h]
      simp [hx]
  unfold inn
  rw [hr, hl]
  omega

/-! ### The walk out -/

/-- One step of a walk keeps the count at each site of `{1, ..., n}`. -/
lemma walkStep_count {n : ℕ} {σ : ℕ → ℕ → ℤ} (hσ : ∀ y k, σ y k = 1 ∨ σ y k = -1)
    (q : ℕ × (ℕ → ℕ)) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    (walkStep n σ q).2 j + (if (walkStep n σ q).1 = j then 1 else 0) + inn σ q.2 j
      = q.2 j + (if q.1 = j then 1 else 0) + inn σ (walkStep n σ q).2 j := by
  obtain ⟨x, c⟩ := q
  rw [Finset.mem_Icc] at hj
  by_cases hx : x ∈ Finset.Icc 1 n
  swap
  · have h0 : walkStep n σ (x, c) = (x, c) := ite_eq_right hx
    rw [h0]
  have h1 : walkStep n σ (x, c)
      = (((x : ℤ) + σ x (c x)).toNat, Function.update c x (c x + 1)) := ite_eq_left hx
  have hc : Function.update c x (c x + 1) j = c j + if x = j then 1 else 0 := by
    by_cases h : j = x
    · subst h
      simp
    · rw [Function.update_of_ne h]
      simp [Ne.symm h]
  rw [Finset.mem_Icc] at hx
  rw [h1]
  dsimp only
  rw [inn_update σ c hj.1, hc]
  rcases hσ x (c x) with h | h
  · have e : ((x : ℤ) + σ x (c x)).toNat = x + 1 := by
      rw [h]
      exact Int.toNat_natCast (x + 1)
    rw [e, h]
    by_cases h2 : x = j <;> by_cases h3 : x + 1 = j <;> by_cases h4 : x = j + 1 <;>
      simp [h2, h3, h4] <;> omega
  · have e : ((x : ℤ) + σ x (c x)).toNat = x - 1 := by
      rw [h, ← sub_eq_add_neg]
      exact Int.toNat_sub x 1
    rw [e, h]
    by_cases h2 : x = j <;> by_cases h3 : x - 1 = j <;> by_cases h4 : x = j + 1 <;>
      simp [h2, h3, h4] <;> omega

/-- One whole walk. -/
lemma walkAfter_count {n : ℕ} {σ : ℕ → ℕ → ℤ} (hσ : ∀ y k, σ y k = 1 ∨ σ y k = -1)
    {x : ℕ} {c : ℕ → ℕ} (h : WalkEnds n σ x c) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    walkAfter n σ x c j + inn σ c j
      = c j + (if x = j then 1 else 0) + inn σ (walkAfter n σ x c) j := by
  have key : ∀ t, (walkPath n σ x c t).2 j + (if (walkPath n σ x c t).1 = j then 1 else 0)
        + inn σ c j
      = c j + (if x = j then 1 else 0) + inn σ (walkPath n σ x c t).2 j := by
    intro t
    induction t with
    | zero => by_cases h : x = j <;> simp [walkPath, h]
    | succ t ih =>
      have hs : walkPath n σ x c (t + 1) = walkStep n σ (walkPath n σ x c t) := by
        simp only [walkPath, Function.iterate_succ_apply']
      have h1 := walkStep_count hσ (walkPath n σ x c t) hj
      rw [hs]
      omega
  classical
  unfold walkAfter
  rw [dite_eq_left h]
  have hend : (walkPath n σ x c (Nat.find h)).1 ≠ j := fun e => Nat.find_spec h (e ▸ hj)
  have := key (Nat.find h)
  rw [ite_eq_right hend, add_zero] at this
  exact this

lemma usedAfter_concat (n : ℕ) (σ : ℕ → ℕ → ℤ) (l : List ℕ) (x : ℕ) :
    usedAfter n σ (l ++ [x]) = walkAfter n σ x (usedAfter n σ l) := by
  simp [usedAfter, List.foldl_append]

/-- After the walk out, the number of visits to `j` is the number of particles which started at
`j` plus the number of jumps into `j`. -/
lemma usedAfter_count {n : ℕ} {σ : ℕ → ℕ → ℤ} (hσ : ∀ y k, σ y k = 1 ∨ σ y k = -1)
    (l : List ℕ) (h : AllWalksEnd n σ l) {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    usedAfter n σ l j = l.count j + inn σ (usedAfter n σ l) j := by
  induction l using List.reverseRecOn with
  | nil =>
    have h0 : usedAfter n σ [] = fun _ => 0 := rfl
    rw [h0, inn_zero]
    rfl
  | append_singleton l x ih =>
    have hl : AllWalksEnd n σ l := fun r hr => by
      have := h r (by simp; omega)
      rwa [List.getElem_append_left hr, List.take_append_of_le_length hr.le] at this
    have hx : WalkEnds n σ x (usedAfter n σ l) := by
      have := h l.length (by simp)
      simpa using this
    have h1 := walkAfter_count hσ hx hj
    have h2 := ih hl
    rw [usedAfter_concat, List.count_append, List.count_singleton]
    simp only [beq_iff_eq]
    omega

/-! ### The run -/

lemma mem_dom {n : ℕ} {x : Site 1} : x ∈ dom n ↔ ∃ j ∈ Finset.Icc 1 n, x = pt j := by
  unfold dom ArwHyper.seg
  simp only [Finset.mem_map, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.toNat, by omega, ?_⟩
    funext i
    show z = ((z.toNat : ℕ) : ℤ)
    omega
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(j : ℤ), by omega, rfl⟩

lemma pt_inj {i j : ℕ} : pt i = pt j ↔ i = j := by
  constructor
  · intro h
    have := congrFun h 0
    simpa [pt] using this
  · rintro rfl
    rfl

lemma pt_mem_dom {n j : ℕ} : pt j ∈ dom n ↔ j ∈ Finset.Icc 1 n := by
  rw [mem_dom]
  constructor
  · rintro ⟨i, hi, h⟩
    rwa [pt_inj.1 h]
  · exact fun h => ⟨j, h, rfl⟩

/-- The number of particles at a site with this state. -/
def parts : Option ℕ → ℕ
  | none => 1
  | some k => k

lemma parts_arrive (o : Option ℕ) : parts (arrive o) = parts o + 1 := by
  cases o <;> rfl

lemma parts_sleepTry (o : Option ℕ) : parts (sleepTry o) = parts o := by
  rcases o with _ | _ | _ | k <;> rfl

lemma actives_le_parts (o : Option ℕ) : actives o ≤ parts o := by
  cases o <;> simp [actives, parts]

/-- The number of jumps among the instructions used at `j`. -/
def jumps (ins : Site 1 → ℕ → Instr 1) (used : Site 1 → ℕ) (j : ℕ) : ℕ :=
  Nat.count (fun t => ins (pt j) t ≠ none) (used (pt j))

lemma jumps_eq_jumpsOut (ins : Site 1 → ℕ → Instr 1) (used : Site 1 → ℕ) (j : ℕ) :
    jumps ins used j = jumpsOut 1 (0, ins) (pt j) (used (pt j)) := by
  unfold jumps jumpsOut
  rw [Nat.count_eq_card_filter_range]

/-- The particles which have been at `j` from the start or by an addition. -/
def started (n : ℕ) (ω : Sample n) (s : State) (j : ℕ) : ℕ :=
  modelXi n j ω + ((Finset.range s.2.2).filter fun r => modelX n r ω = j).card

/-- The facts which hold along the run, for every sample. -/
structure Good (n : ℕ) (ω : Sample n) (s : State) : Prop where
  added : s.2.2 ≤ n
  outside : ∀ x, x ∉ dom n → s.2.1 x = 0
  balance : ∀ j ∈ Finset.Icc 1 n,
    parts (s.1 (pt j)) + jumps ω.2.2 s.2.1 j
      = started n ω s j + inn (sigOf ω.2.2) (jumps ω.2.2 s.2.1) j

lemma good_start (n : ℕ) (ω : Sample n) : Good n ω (startState n ω.1) := by
  have h0 : jumps ω.2.2 (startState n ω.1).2.1 = fun _ => 0 := by
    funext j
    simp [jumps, startState]
  refine ⟨Nat.zero_le _, fun x _ => rfl, fun j hj => ?_⟩
  rw [h0, inn_zero]
  have hmem : pt j ∈ dom n := pt_mem_dom.2 hj
  have h1 : (startState n ω.1).2.2 = 0 := rfl
  simp only [started, modelXi, h1, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
    add_zero, dite_eq_left hmem]
  simp only [startState, dite_eq_left hmem, ofPattern]
  split_ifs <;> rfl

lemma firstActive_some {n : ℕ} {η : Site 1 → Option ℕ} {x : Site 1}
    (h : firstActive n η = some x) : x ∈ dom n ∧ 0 < actives (η x) := by
  unfold firstActive at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  simp only [List.mem_map, List.mem_range] at h2
  obtain ⟨k, hk, rfl⟩ := h2
  exact ⟨pt_mem_dom.2 (by rw [Finset.mem_Icc]; omega), by simpa using h1⟩

lemma firstActive_none {n : ℕ} {η : Site 1 → Option ℕ} (h : firstActive n η = none) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 n) : actives (η (pt j)) = 0 := by
  unfold firstActive at h
  rw [Finset.mem_Icc] at hj
  have := List.find?_eq_none.1 h (pt j) (by
    simp only [List.mem_map, List.mem_range]
    exact ⟨j - 1, by omega, by congr 1; omega⟩)
  simpa using this

lemma nbr_pt_right (k : ℕ) (i : Fin 1) : nbr (pt k) (i, true) = pt (k + 1) := by
  funext l
  have h1 : l = i := Subsingleton.elim _ _
  subst h1
  simp [nbr, pt]

lemma nbr_pt_left {k : ℕ} (hk : 1 ≤ k) (i : Fin 1) : nbr (pt k) (i, false) = pt (k - 1) := by
  funext l
  have h1 : l = i := Subsingleton.elim _ _
  subst h1
  simp [nbr, pt]
  omega

/-- A toppling at `pt k`: what happens to the particles and to the numbers of jumps. -/
lemma topple_effect (n : ℕ) (ω : Sample n) (s : State) {k : ℕ} (hk : 1 ≤ k)
    (hact : 0 < actives (s.1 (pt k))) {j : ℕ} (hj : 1 ≤ j) :
    let t := toppleAt 1 (0, ω.2.2) (s.1, s.2.1) (pt k)
    let K := jumps ω.2.2 s.2.1
    let K' := jumps ω.2.2 t.2
    parts (t.1 (pt j)) + K' j + inn (sigOf ω.2.2) K j
      = parts (s.1 (pt j)) + K j + inn (sigOf ω.2.2) K' j := by
  intro t K K'
  have ht2 : t.2 = Function.update s.2.1 (pt k) (s.2.1 (pt k) + 1) := rfl
  cases hins : ω.2.2 (pt k) (s.2.1 (pt k)) with
  | none =>
    have hK : K' = K := by
      funext y
      simp only [K', K, jumps, ht2]
      by_cases h : y = k
      · subst h
        rw [Function.update_self, Nat.count_succ]
        simp [hins]
      · rw [Function.update_of_ne (fun e => h (pt_inj.1 e))]
    have ht1 : t.1 = Function.update s.1 (pt k) (sleepTry (s.1 (pt k))) := by
      simp [t, toppleAt, useInstr, hins]
    have hp : parts (t.1 (pt j)) = parts (s.1 (pt j)) := by
      rw [ht1]
      by_cases h : j = k
      · subst h
        rw [Function.update_self, parts_sleepTry]
      · rw [Function.update_of_ne (fun e => h (pt_inj.1 e))]
    rw [hK, hp]
  | some q =>
    have hK : K' = Function.update K k (K k + 1) := by
      funext y
      simp only [K', K, jumps, ht2]
      by_cases h : y = k
      · subst h
        rw [Function.update_self, Function.update_self, Nat.count_succ]
        simp [hins]
      · rw [Function.update_of_ne h, Function.update_of_ne (fun e => h (pt_inj.1 e))]
        rfl
    have hsig : sigOf ω.2.2 k (K k) = if q.2 then 1 else -1 := by
      have h1 : Nat.nth (fun t => ω.2.2 (pt k) t ≠ none) (K k) = s.2.1 (pt k) :=
        Nat.nth_count (p := fun t => ω.2.2 (pt k) t ≠ none) (by simp [hins])
      unfold sigOf
      rw [h1, hins]
      rfl
    obtain ⟨y, hy, hyk, hyr, hyl⟩ : ∃ y : ℕ, nbr (pt k) q = pt y ∧ y ≠ k ∧
        ((y = j) ↔ (k + 1 = j ∧ q.2 = true) ∨ (k = j + 1 ∧ q.2 = false)) ∧ True := by
      obtain ⟨i, b⟩ := q
      cases b
      · exact ⟨k - 1, nbr_pt_left hk i, by omega, by simp; omega, trivial⟩
      · exact ⟨k + 1, nbr_pt_right k i, by omega, by simp, trivial⟩
    have ht1 : t.1 = Function.update
        (Function.update s.1 (pt k) (some (actives (s.1 (pt k)) - 1))) (pt y)
        (arrive (Function.update s.1 (pt k) (some (actives (s.1 (pt k)) - 1)) (pt y))) := by
      simp [t, toppleAt, useInstr, hins, hy]
    have hp : parts (t.1 (pt j)) + (if j = k then 1 else 0)
        = parts (s.1 (pt j)) + (if y = j then 1 else 0) := by
      have hne : pt y ≠ pt k := fun e => hyk (pt_inj.1 e)
      rw [ht1]
      by_cases h1 : j = k
      · subst h1
        rw [Function.update_of_ne hne.symm, Function.update_self, ite_eq_left rfl, ite_eq_right hyk]
        obtain ⟨a, ha⟩ : ∃ a, s.1 (pt j) = some (a + 1) := by
          cases hs : s.1 (pt j) with
          | none => simp [hs, actives] at hact
          | some a =>
            refine ⟨a - 1, ?_⟩
            simp [hs, actives] at hact
            congr 1
            omega
        simp [ha, actives, parts]
      · rw [ite_eq_right h1, add_zero]
        by_cases h2 : y = j
        · subst h2
          rw [Function.update_self, parts_arrive, ite_eq_left rfl,
            Function.update_of_ne (fun e => h1 (pt_inj.1 e))]
        · rw [Function.update_of_ne (fun e => h2 (pt_inj.1 e).symm),
            Function.update_of_ne (fun e => h1 (pt_inj.1 e)), ite_eq_right h2, add_zero]
    have hK' : K' j = K j + if j = k then 1 else 0 := by
      rw [hK]
      by_cases h : j = k
      · subst h
        simp
      · rw [Function.update_of_ne h, ite_eq_right h, add_zero]
    have hinn : inn (sigOf ω.2.2) K' j = inn (sigOf ω.2.2) K j + if y = j then 1 else 0 := by
      rw [hK, inn_update _ _ hj, hsig]
      by_cases h : y = j
      · rcases hyr.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h3 : k ≠ j + 1 := by omega
          simp [h, h1, h2, h3]
        · simp [h, h1, h2]
      · have h1 : ¬(k + 1 = j ∧ q.2 = true) := fun e => h (hyr.2 (Or.inl e))
        have h2 : ¬(k = j + 1 ∧ q.2 = false) := fun e => h (hyr.2 (Or.inr e))
        rw [ite_eq_right h, ite_eq_right, ite_eq_right]
        · cases hq : q.2
          · simpa [hq] using h2
          · simp
        · cases hq : q.2
          · simp
          · simpa [hq] using h1
    omega

lemma good_step {n : ℕ} {ω : Sample n} {s : State} (h : Good n ω s) : Good n ω (step n ω s) := by
  unfold step
  split
  next x hx =>
    obtain ⟨hmem, hact⟩ := firstActive_some hx
    obtain ⟨k, hk, rfl⟩ := mem_dom.1 hmem
    refine ⟨h.added, fun y hy => ?_, fun j hj => ?_⟩
    · show Function.update s.2.1 (pt k) (s.2.1 (pt k) + 1) y = 0
      rw [Function.update_of_ne (fun e : y = pt k => hy (e ▸ hmem))]
      exact h.outside y hy
    · have h1 := topple_effect n ω s (Finset.mem_Icc.1 hk).1 hact (Finset.mem_Icc.1 hj).1
      have h2 := h.balance j hj
      simp only [started] at h2 ⊢
      omega
  next hnone =>
    split
    next hlt =>
      refine ⟨hlt, h.outside, fun j hj => ?_⟩
      have h2 := h.balance j hj
      set r : Fin n := ⟨s.2.2, hlt⟩ with hr
      have hX : ((ω.2.1 r : Site 1) = pt j) ↔ modelX n s.2.2 ω = j := by
        obtain ⟨i, hi, he⟩ := mem_dom.1 (ω.2.1 r).2
        have : modelX n s.2.2 ω = i := by
          simp only [modelX, dite_eq_left hlt, ← hr, he]
          simp [pt]
        rw [this, he, pt_inj]
      have hp : parts (Function.update s.1 (ω.2.1 r : Site 1) (arrive (s.1 (ω.2.1 r))) (pt j))
          = parts (s.1 (pt j)) + if modelX n s.2.2 ω = j then 1 else 0 := by
        by_cases hc : (ω.2.1 r : Site 1) = pt j
        · rw [ite_eq_left (hX.1 hc), hc, Function.update_self, parts_arrive]
        · rw [ite_eq_right (fun e => hc (hX.2 e)), Function.update_of_ne (Ne.symm hc), add_zero]
      have hs : ((Finset.range (s.2.2 + 1)).filter fun r => modelX n r ω = j).card
          = ((Finset.range s.2.2).filter fun r => modelX n r ω = j).card
            + if modelX n s.2.2 ω = j then 1 else 0 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs
        · rw [Finset.card_insert_of_notMem (by simp)]
        · rfl
      simp only [started] at h2 ⊢
      rw [hp, hs]
      omega
    next => exact h

lemma good_run (n : ℕ) (ω : Sample n) (t : ℕ) : Good n ω (run n ω t) := by
  induction t with
  | zero => exact good_start n ω
  | succ t ih =>
    have : run n ω (t + 1) = step n ω (run n ω t) := by
      simp only [run, Function.iterate_succ_apply']
    rw [this]
    exact good_step ih

/-! ### The run stays below the walk out -/

lemma sig_of_infinite {ins : Site 1 → ℕ → Instr 1}
    (hinf : ∀ x : Site 1, {t | ins x t ≠ none}.Infinite) (j k : ℕ) :
    sigOf ins j k = 1 ∨ sigOf ins j k = -1 := by
  have h : ins (pt j) (Nat.nth (fun t => ins (pt j) t ≠ none) k) ≠ none :=
    Nat.nth_mem_of_infinite (p := fun t => ins (pt j) t ≠ none) (hinf (pt j)) k
  unfold sigOf
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h
  rw [hq]
  cases h2 : q.2 <;> simp [signOf, h2]

/-- The particles which have started at `j` are among those of the list of the walk out. -/
lemma started_le_count {n : ℕ} {ω : Sample n} {s : State} (hs : s.2.2 ≤ n) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 n) : started n ω s j ≤ (startList ω.1 ω.2.1).count j := by
  unfold started startList
  rw [List.count_append]
  refine add_le_add ?_ ?_
  · have hmem : pt j ∈ dom n := pt_mem_dom.2 hj
    unfold modelXi
    rw [dite_eq_left hmem]
    split_ifs with h
    · refine List.count_pos_iff.2 (List.mem_filter.2 ⟨?_, by simp [hmem, h]⟩)
      rw [Finset.mem_Icc] at hj
      simp only [List.mem_map, List.mem_range]
      exact ⟨j - 1, by omega, by omega⟩
    · exact Nat.zero_le _
  · have h1 : ((Finset.range s.2.2).filter fun r => modelX n r ω = j).card
        ≤ ((Finset.range n).filter fun r => modelX n r ω = j).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hs))
    have h2 : ((Finset.range n).filter fun r => modelX n r ω = j).card
        = (Finset.univ.filter fun r : Fin n => j = ((ω.2.1 r : Site 1) 0).toNat).card := by
      rw [← Finset.card_map Fin.valEmbedding]
      congr 1
      ext r
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨hr, h⟩
        refine ⟨⟨r, hr⟩, ?_, rfl⟩
        simp only [modelX, dite_eq_left hr] at h
        exact h.symm
      · rintro ⟨a, ha, rfl⟩
        refine ⟨a.2, ?_⟩
        simp only [modelX, dite_eq_left a.2, Fin.eta]
        exact ha.symm
    have h3 : (List.ofFn fun r : Fin n => ((ω.2.1 r : Site 1) 0).toNat).count j
        = (Finset.univ.filter fun r : Fin n => j = ((ω.2.1 r : Site 1) 0).toNat).card := by
      rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map]
      rfl
    omega

/-- Least action: the run never uses more jumps at a site than the walk out. -/
lemma jumps_le_used {n : ℕ} {ω : Sample n}
    (hinf : ∀ x : Site 1, {t | ω.2.2 x t ≠ none}.Infinite)
    (hends : AllWalksEnd n (sigOf ω.2.2) (startList ω.1 ω.2.1)) (t j : ℕ) :
    jumps ω.2.2 (run n ω t).2.1 j
      ≤ usedAfter n (sigOf ω.2.2) (startList ω.1 ω.2.1) j := by
  set W := usedAfter n (sigOf ω.2.2) (startList ω.1 ω.2.1) with hW
  induction t generalizing j with
  | zero => simp [run, startState, jumps]
  | succ t ih =>
    have hg := good_run n ω t
    have hrun : run n ω (t + 1) = step n ω (run n ω t) := by
      simp only [run, Function.iterate_succ_apply']
    rw [hrun]
    set s := run n ω t with hs
    unfold step
    split
    next x hx =>
      obtain ⟨hmem, hact⟩ := firstActive_some hx
      obtain ⟨k, hk, rfl⟩ := mem_dom.1 hmem
      show jumps ω.2.2 (Function.update s.2.1 (pt k) (s.2.1 (pt k) + 1)) j ≤ W j
      by_cases h : j = k
      · subst h
        have h1 := hg.balance j hk
        have h2 := usedAfter_count (sig_of_infinite hinf) _ hends hk
        rw [← hW] at h2
        have h3 := inn_mono (sigOf ω.2.2) ih j
        have h4 := started_le_count (ω := ω) hg.added hk
        have h5 := (Nat.lt_of_lt_of_le hact (actives_le_parts _))
        have h6 : jumps ω.2.2 (Function.update s.2.1 (pt j) (s.2.1 (pt j) + 1)) j
            ≤ jumps ω.2.2 s.2.1 j + 1 := by
          simp only [jumps, Function.update_self, Nat.count_succ]
          split_ifs <;> omega
        omega
      · have : jumps ω.2.2 (Function.update s.2.1 (pt k) (s.2.1 (pt k) + 1)) j
            = jumps ω.2.2 s.2.1 j := by
          simp only [jumps, Function.update_of_ne (fun e => h (pt_inj.1 e))]
        rw [this]
        exact ih j
    next =>
      split
      · exact ih j
      · exact ih j

/-- The run ends if the walk out ends. -/
lemma run_done {n : ℕ} {ω : Sample n}
    (hinf : ∀ x : Site 1, {t | ω.2.2 x t ≠ none}.Infinite)
    (hends : AllWalksEnd n (sigOf ω.2.2) (startList ω.1 ω.2.1)) : ∃ t, Done n (run n ω t) := by
  by_contra hcon
  rw [not_exists] at hcon
  set W := usedAfter n (sigOf ω.2.2) (startList ω.1 ω.2.1) with hW
  set N : ℕ → ℕ := fun j => Nat.nth (fun t => ω.2.2 (pt j) t ≠ none) (W j) + 1 with hN
  have hused : ∀ t j, (run n ω t).2.1 (pt j) ≤ N j := by
    intro t j
    by_contra hlt
    have h1 := jumps_le_used hinf hends t j
    have h2 : Nat.count (fun t => ω.2.2 (pt j) t ≠ none) (N j) = W j + 1 :=
      Nat.count_nth_succ_of_infinite (p := fun t => ω.2.2 (pt j) t ≠ none) (hinf (pt j)) (W j)
    have h3 := Nat.count_monotone (fun t => ω.2.2 (pt j) t ≠ none)
      (show N j ≤ (run n ω t).2.1 (pt j) by omega)
    unfold jumps at h1
    rw [← hW] at h1
    omega
  let pot : State → ℕ := fun s => (∑ j ∈ Finset.Icc 1 n, s.2.1 (pt j)) + s.2.2
  have hstep : ∀ t, pot (run n ω (t + 1)) = pot (run n ω t) + 1 := by
    intro t
    have hrun : run n ω (t + 1) = step n ω (run n ω t) := by
      simp only [run, Function.iterate_succ_apply']
    have hg := good_run n ω t
    have hnd := hcon t
    rw [hrun]
    set s := run n ω t with hs
    unfold step
    split
    next x hx =>
      obtain ⟨hmem, -⟩ := firstActive_some hx
      obtain ⟨k, hk, rfl⟩ := mem_dom.1 hmem
      have hsum : ∑ j ∈ Finset.Icc 1 n,
            Function.update s.2.1 (pt k) (s.2.1 (pt k) + 1) (pt j)
          = (∑ j ∈ Finset.Icc 1 n, s.2.1 (pt j)) + 1 := by
        have : ∀ j ∈ Finset.Icc 1 n,
            Function.update s.2.1 (pt k) (s.2.1 (pt k) + 1) (pt j)
              = s.2.1 (pt j) + if j = k then 1 else 0 := by
          intro j _
          by_cases h : j = k
          · subst h
            simp
          · rw [Function.update_of_ne (fun e => h (pt_inj.1 e)), ite_eq_right h, add_zero]
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hk]
      show (∑ j ∈ Finset.Icc 1 n, Function.update s.2.1 (pt k) (s.2.1 (pt k) + 1) (pt j))
        + s.2.2 = pot s + 1
      rw [hsum]
      simp only [pot]
      omega
    next hnone =>
      split
      next => rfl
      next hlt => exact absurd ⟨hnone, le_antisymm hg.added (not_lt.1 hlt)⟩ hnd
  have hge : ∀ t, t ≤ pot (run n ω t) := by
    intro t
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      rw [hstep]
      omega
  have hle : ∀ t, pot (run n ω t) ≤ (∑ j ∈ Finset.Icc 1 n, N j) + n := fun t =>
    add_le_add (Finset.sum_le_sum fun j _ => hused t j) (good_run n ω t).added
  have h1 := hge ((∑ j ∈ Finset.Icc 1 n, N j) + n + 1)
  have h2 := hle ((∑ j ∈ Finset.Icc 1 n, N j) + n + 1)
  omega

end RunCount

open RunCount

/-- Least action: if the walk out of all particles ends, the run ends and `u_j` is at most the
number of visits to `j` in the walk out. -/
theorem walkDom_holds : WalkDom := by
  intro n ω hinf hends
  have hdone := run_done hinf hends
  refine ⟨hdone, fun j _ => ?_⟩
  classical
  have hfinal : final n ω = run n ω (Nat.find hdone) := by
    unfold final
    rw [dite_eq_left hdone]
  unfold modelU
  rw [hfinal, ← jumps_eq_jumpsOut]
  exact jumps_le_used hinf hends _ j

end ArwInterface
