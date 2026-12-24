/-
The processed vertices of the walk are the vertices of the tree with full history, at the same
positions and with the same numbers of jumps.
-/
import HighDimSeeded.TailPieces
import HighDimSeeded.Proofs.Shared.Index

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

variable {d : ℕ}

/-! ## The steps of the walk -/

/-- How the walk reaches the vertex `k`: position, step and retention. -/
noncomputable def intoW (ω' : Marks d) (s : WalkSt d) (k : ℕ) : Option (Site d × Site d × Bool) :=
  if k = 0 then some (0, (ω' 0).1, (ω' 0).2.2.2)
  else (s.node (parent k)).bind fun nd =>
    (nd.2[childNo k]?).map fun e => (nd.1 + e.1, e.1, e.2)

/-- The old bit which the walk finds at `y`. -/
def oldW (seed : Bool) (κ : KEnv d) (s : WalkSt d) (y : Site d) (k : ℕ) : Bool :=
  (s.bit y).getD (if seed && decide (k = 0) then false else κ.1.1 y)

/-- The fresh bit which the walk draws at `y`. -/
noncomputable def freshW (seed : Bool) (κ : KEnv d) (s : WalkSt d) (y : Site d) (k : ℕ) : Bool :=
  gapBit (κ.1.2 y) (s.used y + (oldW seed κ s y k).toNat)

/-- The jump number `m` of `y`: step and retention. -/
noncomputable def outW (κ : KEnv d) (y : Site d) (m : ℕ) : Site d × Bool :=
  (jumpDir (κ.1.2 y) m, κ.2 y (jumpAt (κ.1.2 y) m))

/-- The jumps emitted by a vertex processed at `y`. -/
noncomputable def listW (seed : Bool) (κ : KEnv d) (s : WalkSt d) (y : Site d) (k : ℕ) :
    List (Site d × Bool) :=
  (if oldW seed κ s y k then [outW κ y (s.used y)] else []) ++
    (if freshW seed κ s y k then [] else [outW κ y (s.used y + (oldW seed κ s y k).toNat)])

/-- The state after a vertex is processed at `y`. -/
noncomputable def procW (seed : Bool) (κ : KEnv d) (ω' : Marks d) (s : WalkSt d) (k : ℕ)
    (y e : Site d) (keep : Bool) : WalkSt d :=
  { used := Function.update s.used y (s.used y + (oldW seed κ s y k).toNat +
      (!freshW seed κ s y k).toNat)
    bit := Function.update s.bit y (some (freshW seed κ s y k))
    node := Function.update s.node k (some (y, listW seed κ s y k))
    mark := Function.update s.mark k (e, freshW seed κ s y k,
      if (s.bit y).isNone && !(seed && decide (k = 0)) then κ.1.1 y else (ω' k).2.2.1,
      if k = 0 then (ω' 0).2.2.2 else keep) }

variable (seed : Bool) (κ : KEnv d) (ω' : Marks d)

lemma walkStep_none (s : WalkSt d) (k : ℕ) (h : intoW ω' s k = none) :
    walkStep seed κ ω' s k = { s with mark := Function.update s.mark k (ω' k) } := by
  unfold intoW at h
  unfold walkStep
  simp only [h]

lemma walkStep_proc (s : WalkSt d) (k : ℕ) (y e : Site d) (keep : Bool)
    (h : intoW ω' s k = some (y, e, keep)) (hk : k = 0 ∨ keep = true) :
    walkStep seed κ ω' s k = procW seed κ ω' s k y e keep := by
  unfold intoW at h
  unfold walkStep
  simp only [h]
  rw [ite_eq_left hk]
  rfl

lemma walkStep_kill (s : WalkSt d) (k : ℕ) (y e : Site d) (keep : Bool)
    (h : intoW ω' s k = some (y, e, keep)) (hk : ¬ (k = 0 ∨ keep = true)) :
    walkStep seed κ ω' s k =
      { s with mark := Function.update s.mark k (e, (ω' k).2.1, (ω' k).2.2.1, false) } := by
  unfold intoW at h
  unfold walkStep
  simp only [h]
  rw [ite_eq_right hk]

lemma walkStep_ne (s : WalkSt d) {j k : ℕ} (hjk : j ≠ k) :
    (walkStep seed κ ω' s k).node j = s.node j ∧
      (walkStep seed κ ω' s k).mark j = s.mark j := by
  rcases h : intoW ω' s k with _ | ⟨y, e, keep⟩
  · rw [walkStep_none seed κ ω' s k h]
    exact ⟨rfl, Function.update_of_ne hjk _ _⟩
  · by_cases hk : k = 0 ∨ keep = true
    · rw [walkStep_proc seed κ ω' s k y e keep h hk]
      exact ⟨Function.update_of_ne hjk _ _, Function.update_of_ne hjk _ _⟩
    · rw [walkStep_kill seed κ ω' s k y e keep h hk]
      exact ⟨rfl, Function.update_of_ne hjk _ _⟩

lemma walkAfter_succ (K : ℕ) :
    walkAfter seed κ ω' (K + 1) = walkStep seed κ ω' (walkAfter seed κ ω' K) K := by
  simp [walkAfter, List.range_succ, List.foldl_append]

/-- The data of a processed vertex do not change later. -/
lemma walkAfter_stable {j K : ℕ} (h : j < K) :
    (walkAfter seed κ ω' K).node j = (walkAfter seed κ ω' (j + 1)).node j ∧
      (walkAfter seed κ ω' K).mark j = (walkAfter seed κ ω' (j + 1)).mark j := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · rw [walkAfter_succ]
      have h1 := walkStep_ne seed κ ω' (walkAfter seed κ ω' K) (Nat.ne_of_lt h')
      exact ⟨h1.1.trans (ih h').1, h1.2.trans (ih h').2⟩
    · exact ⟨rfl, rfl⟩

lemma walkAfter_node_none {j K : ℕ} (h : K ≤ j) : (walkAfter seed κ ω' K).node j = none := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [walkAfter_succ, (walkStep_ne seed κ ω' _ (by omega : j ≠ K)).1]
    exact ih (by omega)

lemma walkMarks_eq {j K : ℕ} (h : j < K) :
    walkMarks seed κ ω' j = (walkAfter seed κ ω' K).mark j :=
  ((walkAfter_stable seed κ ω' h).2).symm

/-! ## The tree with full history -/

lemma gen_eq_gen_parent_add_one {k : ℕ} (hk : k ≠ 0) : gen k = gen (parent k) + 1 :=
  Index.gen_parent_add_one hk

lemma parent_iterate_gen (k : ℕ) : parent^[gen k] k = 0 := Index.iterate_parent_gen k

lemma below_top (k j : ℕ) : Below (top ⊤ k) j := Index.below_top k j

/-- The earlier vertices at the position of `k`. -/
noncomputable def priorW (ω : Marks d) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun j => (data seed ⊤ ω j).1 = true ∧ pos ω j = pos ω k

lemma data_old (ω : Marks d) (k : ℕ) :
    (data seed ⊤ ω k).2 =
      if hp : (priorW seed ω k).Nonempty then (ω ((priorW seed ω k).max' hp)).2.1
      else if seed && k == 0 then false else (ω k).2.2.1 := by
  have h : (((Finset.range k).attach.filter fun j =>
      (data seed ⊤ ω j.1).1 = true ∧ Below (top ⊤ k) j.1 ∧ pos ω j.1 = pos ω k).map
      ⟨Subtype.val, Subtype.val_injective⟩) = priorW seed ω k := by
    ext j
    simp [priorW, Index.below_top]
    tauto
  rw [data]
  dsimp only
  simp only [h]

lemma alive_root_top (ω : Marks d) : Alive seed ⊤ ω 0 := Index.alive_zero seed ⊤ ω

lemma alive_iff (ω : Marks d) {k : ℕ} (hk : k ≠ 0) :
    Alive seed ⊤ ω k ↔ Alive seed ⊤ ω (parent k) ∧ (ω k).2.2.2 = true ∧
      childNo k + (ω (parent k)).2.1.toNat < 1 + (data seed ⊤ ω (parent k)).2.toNat :=
  Index.alive_iff seed ⊤ ω hk

/-! ## The walk and the tree together -/

/-- What holds after the vertices below `K` are processed. -/
structure MatchInv (K : ℕ) : Prop where
  alive : ∀ j < K, (Alive seed ⊤ (walkMarks seed κ ω') j ↔
    ((walkAfter seed κ ω' K).node j).isSome = true)
  node : ∀ j < K, ∀ (y : Site d) (l : List (Site d × Bool)),
    (walkAfter seed κ ω' K).node j = some (y, l) →
      pos (walkMarks seed κ ω') j = y ∧ emitted seed ⊤ (walkMarks seed κ ω') j = l.length
  unvisited : ∀ y, (walkAfter seed κ ω' K).bit y = none →
    ∀ j < K, Alive seed ⊤ (walkMarks seed κ ω') j → pos (walkMarks seed κ ω') j ≠ y
  visited : ∀ y b, (walkAfter seed κ ω' K).bit y = some b →
    ∃ j < K, Alive seed ⊤ (walkMarks seed κ ω') j ∧ pos (walkMarks seed κ ω') j = y ∧
      (walkMarks seed κ ω' j).2.1 = b ∧
      ∀ i < K, Alive seed ⊤ (walkMarks seed κ ω') i → pos (walkMarks seed κ ω') i = y → i ≤ j

/-- If the next vertex is alive in the tree, the walk reaches it and retains the jump. -/
lemma into_of_alive {K : ℕ} (I : MatchInv seed κ ω' K) (hK : K ≠ 0)
    (ha : Alive seed ⊤ (walkMarks seed κ ω') K) :
    ∃ y e, intoW ω' (walkAfter seed κ ω' K) K =
      some (y, e, (walkMarks seed κ ω' K).2.2.2) ∧ (walkMarks seed κ ω' K).2.2.2 = true := by
  obtain ⟨hp, hkeep, hlt⟩ := (Index.alive_iff seed ⊤ _ hK).1 ha
  have hpK : parent K < K := by unfold parent; omega
  obtain ⟨⟨yp, lp⟩, hn⟩ := Option.isSome_iff_exists.1 ((I.alive _ hpK).1 hp)
  have hlen := (I.node _ hpK yp lp hn).2
  have hc : childNo K < lp.length := by
    rw [← hlen]
    unfold emitted
    omega
  have hinto : intoW ω' (walkAfter seed κ ω' K) K =
      some (yp + (lp[childNo K]).1, (lp[childNo K]).1, (lp[childNo K]).2) := by
    simp [intoW, hK, hn, List.getElem?_eq_getElem hc]
  have hm : (walkMarks seed κ ω' K).2.2.2 = (lp[childNo K]).2 := by
    rw [walkMarks_eq seed κ ω' (Nat.lt_succ_self K), walkAfter_succ]
    by_cases hk : K = 0 ∨ (lp[childNo K]).2 = true
    · rw [walkStep_proc seed κ ω' _ K _ _ _ hinto hk]
      simp [procW, hK]
    · rw [walkStep_kill seed κ ω' _ K _ _ _ hinto hk]
      have : (lp[childNo K]).2 = false := by
        simpa using fun h => hk (Or.inr h)
      simp [this]
  exact ⟨_, _, by rw [hm]; exact hinto, hkeep⟩

/-- A step at which the walk processes nothing. -/
lemma matchInv_skip {K : ℕ} (I : MatchInv seed κ ω' K)
    (hnode : (walkAfter seed κ ω' (K + 1)).node = (walkAfter seed κ ω' K).node)
    (hbit : (walkAfter seed κ ω' (K + 1)).bit = (walkAfter seed κ ω' K).bit)
    (hdead : ¬ Alive seed ⊤ (walkMarks seed κ ω') K) : MatchInv seed κ ω' (K + 1) := by
  have hnone := walkAfter_node_none seed κ ω' (le_refl K)
  have hlt : ∀ j < K + 1, Alive seed ⊤ (walkMarks seed κ ω') j → j < K := by
    intro j hj ha
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact h
    · exact absurd ha hdead
  constructor
  · intro j hj
    rw [hnode]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact I.alive j h
    · simp [hnone, hdead]
  · intro j hj y l h
    rw [hnode] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
    · exact I.node j h' y l h
    · simp [hnone] at h
  · intro y h j hj ha
    rw [hbit] at h
    exact I.unvisited y h j (hlt j hj ha) ha
  · intro y b h
    rw [hbit] at h
    obtain ⟨j, hj, h1, h2, h3, h4⟩ := I.visited y b h
    exact ⟨j, by omega, h1, h2, h3, fun i hi ha => h4 i (hlt i hi ha) ha⟩

/-- A step at which the walk processes a vertex. -/
lemma matchInv_proc {K : ℕ} (I : MatchInv seed κ ω' K) (y e : Site d) (keep : Bool)
    (hinto : intoW ω' (walkAfter seed κ ω' K) K = some (y, e, keep))
    (hk : K = 0 ∨ keep = true) : MatchInv seed κ ω' (K + 1) := by
  set s := walkAfter seed κ ω' K with hs
  have hS : walkAfter seed κ ω' (K + 1) = procW seed κ ω' s K y e keep := by
    rw [walkAfter_succ, ← hs]
    exact walkStep_proc seed κ ω' _ K _ _ _ hinto hk
  set m := walkMarks seed κ ω' with hm
  have hmK : m K = (e, freshW seed κ s y K,
      if (s.bit y).isNone && !(seed && decide (K = 0)) then κ.1.1 y else (ω' K).2.2.1,
      if K = 0 then (ω' 0).2.2.2 else keep) := by
    rw [hm, walkMarks_eq seed κ ω' (Nat.lt_succ_self K), hS]
    simp [procW]
  -- position and existence
  have hpos : pos m K = y ∧ Alive seed ⊤ m K := by
    by_cases hK : K = 0
    · have hy : y = 0 := by
        rw [intoW, ite_eq_left hK] at hinto
        exact (Prod.mk.inj (Option.some.inj hinto)).1.symm
      rw [hK, hy]
      exact ⟨by rw [pos], alive_root_top seed m⟩
    · have hpK : parent K < K := by unfold parent; omega
      rw [intoW, ite_eq_right hK] at hinto
      obtain ⟨⟨yp, lp⟩, hn, h2⟩ := Option.bind_eq_some_iff.1 hinto
      obtain ⟨⟨e1, e2⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
      simp only [Prod.mk.injEq] at h4
      obtain ⟨hy, he, hkp⟩ := h4
      obtain ⟨hc, -⟩ := List.getElem?_eq_some_iff.1 h3
      obtain ⟨hpp, hlen⟩ := I.node _ hpK yp lp hn
      rw [← hm] at hpp hlen
      constructor
      · obtain ⟨i, rfl⟩ : ∃ i, K = i + 1 := ⟨K - 1, by omega⟩
        rw [pos, hpp, hmK, ← hy, he]
      · refine (Index.alive_iff seed ⊤ m hK).2 ⟨?_, ?_, ?_⟩
        · exact (I.alive _ hpK).2 (by rw [← hs, hn]; rfl)
        · rw [hmK]
          simp only [ite_eq_right hK]
          exact hk.resolve_left hK
        · rw [← hlen] at hc
          unfold emitted at hc
          have := Bool.toNat_le (m (parent K)).2.1
          omega
  -- the old bit
  have hold : (data seed ⊤ m K).2 = oldW seed κ s y K := by
    rw [data_old]
    unfold oldW
    rcases hb : s.bit y with _ | b
    · have hempty : ¬ (priorW seed m K).Nonempty := by
        rintro ⟨j, hj⟩
        simp only [priorW, Finset.mem_filter, Finset.mem_range] at hj
        exact I.unvisited y hb j hj.1 hj.2.1 (hj.2.2.trans hpos.1)
      rw [dite_eq_right hempty, hmK, hb]
      by_cases h0 : K = 0 <;> cases seed <;> simp [h0]
    · obtain ⟨j, hj, h1, h2, h3, h4⟩ := I.visited y b hb
      have hmem : j ∈ priorW seed m K := by
        simp only [priorW, Finset.mem_filter, Finset.mem_range]
        exact ⟨hj, h1, h2.trans hpos.1.symm⟩
      have hmax : (priorW seed m K).max' ⟨j, hmem⟩ = j := by
        refine le_antisymm (Finset.max'_le _ _ _ fun i hi => ?_) (Finset.le_max' _ _ hmem)
        simp only [priorW, Finset.mem_filter, Finset.mem_range] at hi
        exact h4 i hi.1 hi.2.1 (hi.2.2.trans hpos.1)
      rw [dite_eq_left ⟨j, hmem⟩, hmax, h3]
      rfl
  have hemit : emitted seed ⊤ m K = (listW seed κ s y K).length := by
    unfold emitted listW
    rw [hold, hmK]
    cases oldW seed κ s y K <;> cases freshW seed κ s y K <;> rfl
  -- the invariant
  have hnodeK : (walkAfter seed κ ω' (K + 1)).node K = some (y, listW seed κ s y K) := by
    rw [hS]
    simp [procW]
  have hnode : ∀ j < K, (walkAfter seed κ ω' (K + 1)).node j = s.node j := by
    intro j hj
    rw [hS]
    exact Function.update_of_ne (Nat.ne_of_lt hj) _ _
  constructor
  · intro j hj
    rw [← hm]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · rw [hnode j h]
      exact I.alive j h
    · rw [hnodeK]
      exact iff_of_true hpos.2 rfl
  · intro j hj y' l h
    rw [← hm]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
    · rw [hnode j h'] at h
      exact I.node j h' y' l h
    · rw [hnodeK] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hpos.1, hemit⟩
  · intro y' h j hj ha
    rw [← hm] at ha ⊢
    rw [hS] at h
    by_cases hy : y' = y
    · simp [procW, hy] at h
    · simp only [procW, Function.update_of_ne hy] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
      · exact I.unvisited y' h j h' ha
      · rw [hpos.1]
        exact Ne.symm hy
  · intro y' b h
    rw [← hm]
    rw [hS] at h
    by_cases hy : y' = y
    · subst hy
      simp only [procW, Function.update_self, Option.some.injEq] at h
      refine ⟨K, Nat.lt_succ_self K, hpos.2, hpos.1, ?_, fun i hi _ _ => by omega⟩
      rw [hmK, ← h]
    · simp only [procW, Function.update_of_ne hy] at h
      obtain ⟨j, hj, h1, h2, h3, h4⟩ := I.visited y' b h
      refine ⟨j, by omega, h1, h2, h3, fun i hi ha hp => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · exact h4 i h' ha hp
      · exact absurd (hp.symm.trans hpos.1) hy

lemma matchInv (K : ℕ) : MatchInv seed κ ω' K := by
  induction K with
  | zero =>
    refine ⟨fun j hj => by omega, fun j hj => by omega, fun _ _ j hj => by omega,
      fun y b h => ?_⟩
    simp [walkAfter] at h
  | succ K I =>
    rcases hinto : intoW ω' (walkAfter seed κ ω' K) K with _ | ⟨y, e, keep⟩
    · have hK : K ≠ 0 := by
        rintro rfl
        simp [intoW] at hinto
      have hS := walkStep_none seed κ ω' _ K hinto
      rw [← walkAfter_succ] at hS
      refine matchInv_skip seed κ ω' I (by rw [hS]) (by rw [hS]) fun ha => ?_
      obtain ⟨y, e, h, -⟩ := into_of_alive seed κ ω' I hK ha
      rw [hinto] at h
      exact absurd h (by simp)
    · by_cases hk : K = 0 ∨ keep = true
      · exact matchInv_proc seed κ ω' I y e keep hinto hk
      · have hK : K ≠ 0 := fun h => hk (Or.inl h)
        have hS := walkStep_kill seed κ ω' _ K _ _ _ hinto hk
        rw [← walkAfter_succ] at hS
        refine matchInv_skip seed κ ω' I (by rw [hS]) (by rw [hS]) fun ha => ?_
        obtain ⟨y', e', h, ht⟩ := into_of_alive seed κ ω' I hK ha
        rw [hinto, ht] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact hk (Or.inr h.2.2)

theorem WalkMatchStmt_holds : WalkMatchStmt := by
  intro d seed κ ω' k
  have I := matchInv seed κ ω' (k + 1)
  exact ⟨I.alive k (Nat.lt_succ_self k), I.node k (Nat.lt_succ_self k)⟩

end ArwHighDim.Seeded
