/-
The exploration of the tree: the number of vertices up to a level `N`, seen after `N + 1` processed
vertices; lookbacks which are at least the number of processed vertices; measurability in the marks.

Text: line 159.
-/
import LongRange.StageBSeed
import LongRange.Seed.ExploreMeasurable

open MeasureTheory ArwMonotonicity

namespace ArwLongrange.StageB.Laplace

variable {d : ℕ}

instance : Countable (Visit d) :=
  Function.Injective.countable (f := fun v : Visit d => (v.addr, v.pos, v.bit)) fun a b h => by
    cases a
    cases b
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

/-- One step: nothing happens, or the first vertex of the queue is processed and vertices one level
deeper are appended. -/
lemma keep_cases (K : Set (Site d)) (h : ℕ) (ω : List (Fin 2) → Mark d) (s : Exploration d) :
    (s.2 = [] ∧ exploreKeep K h ω s = s) ∨
      ∃ (w : List (Fin 2)) (x : Site d) (rest ch : List (List (Fin 2) × Site d)) (new : Bool),
        s.2 = (w, x) :: rest ∧
        exploreKeep K h ω s = (⟨w, x, new⟩ :: s.1, rest ++ ch) ∧
        ∀ c ∈ ch, c.1.length = w.length + 1 := by
  obtain ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩ := s
  · exact Or.inl ⟨rfl, rfl⟩
  refine Or.inr ⟨w, x, rest, _, _, rfl, rfl, fun c hc => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hc)
  simp

/-- After `n` steps: as long as the queue is not empty `n` vertices have been processed, and all
queued vertices have depth at most `n`. -/
lemma after_inv (K : Set (Site d)) (h n : ℕ) (ω : List (Fin 2) → Mark d) :
    ((after K h n ω).2 ≠ [] → (after K h n ω).1.length = n) ∧
      ∀ p ∈ (after K h n ω).2, p.1.length ≤ n := by
  induction n with
  | zero =>
    refine ⟨fun _ => rfl, fun p hp => ?_⟩
    change p ∈ [(([] : List (Fin 2)), (0 : Site d))] at hp
    rw [List.mem_singleton.1 hp]
    rfl
  | succ n ih =>
    rw [after_succ]
    rcases keep_cases K h ω (after K h n ω) with ⟨h0, e⟩ | ⟨w, x, rest, ch, new, h0, e, hch⟩
    · rw [e]
      exact ⟨fun h' => absurd h0 h', fun p hp => (ih.2 p hp).trans (Nat.le_succ n)⟩
    rw [e]
    have hne : (after K h n ω).2 ≠ [] := by
      rw [h0]
      exact List.cons_ne_nil _ _
    refine ⟨fun _ => congrArg Nat.succ (ih.1 hne), fun p hp => ?_⟩
    have hw : w.length ≤ n := ih.2 (w, x) (by rw [h0]; exact List.mem_cons_self)
    rcases List.mem_append.1 hp with hp | hp
    · exact (ih.2 p (by rw [h0]; exact List.mem_cons_of_mem _ hp)).trans (Nat.le_succ n)
    · rw [hch p hp]
      omega

lemma size_mono (K : Set (Site d)) (h : ℕ) (ω : List (Fin 2) → Mark d) :
    Monotone fun n => sizeAfter K h n ω := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [sizeAfter, after_succ]
  rcases keep_cases K h ω (after K h n ω) with ⟨-, e⟩ | ⟨w, x, rest, ch, new, h0, e, -⟩
  · rw [e]
  · rw [e, h0]
    simp only [List.length_cons, List.length_append]
    omega

/-- Once the queue is empty nothing changes. -/
lemma after_stop (K : Set (Site d)) (h : ℕ) (ω : List (Fin 2) → Mark d) {n m : ℕ} (hnm : n ≤ m)
    (hn : (after K h n ω).2 = []) : after K h m ω = after K h n ω := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    rw [after_succ, ih]
    rcases keep_cases K h ω (after K h n ω) with ⟨-, e⟩ | ⟨w, x, rest, ch, new, h0, -, -⟩
    · exact e
    · rw [hn] at h0
      exact absurd h0 (by simp)

/-- **Up to level `N` the size of the whole tree is seen after `N + 1` processed vertices**, also
when the lookback `g m` changes with the number of steps, as long as it gives the same first
`N + 1` steps. -/
lemma min_sup (K : Set (Site d)) (h N : ℕ) (g : ℕ → ℕ) (ω : List (Fin 2) → Mark d)
    (hg : ∀ m n, n ≤ m → n ≤ N + 1 → after K (g m) n ω = after K h n ω) :
    min (⨆ m : ℕ, ((sizeAfter K (g m) m ω - 1 : ℕ) : ℕ∞)) (N : ℕ∞)
      = ((min (sizeAfter K h (N + 1) ω - 1) N : ℕ) : ℕ∞) := by
  have hsize : ∀ m n, n ≤ m → n ≤ N + 1 → sizeAfter K (g m) n ω = sizeAfter K h n ω :=
    fun m n h1 h2 => by rw [sizeAfter, sizeAfter, hg m n h1 h2]
  have hat : sizeAfter K (g (N + 1)) (N + 1) ω = sizeAfter K h (N + 1) ω :=
    hsize _ _ le_rfl le_rfl
  have hge : ((sizeAfter K h (N + 1) ω - 1 : ℕ) : ℕ∞)
      ≤ ⨆ m : ℕ, ((sizeAfter K (g m) m ω - 1 : ℕ) : ℕ∞) := by
    refine le_iSup_of_le (N + 1) ?_
    rw [hat]
  have hcast : ((min (sizeAfter K h (N + 1) ω - 1) N : ℕ) : ℕ∞)
      = min ((sizeAfter K h (N + 1) ω - 1 : ℕ) : ℕ∞) (N : ℕ∞) :=
    Monotone.map_min (f := fun n : ℕ => (n : ℕ∞)) fun _ _ h => Nat.cast_le.2 h
  rw [hcast]
  by_cases hq : (after K h (N + 1) ω).2 = []
  · congr 1
    refine le_antisymm (iSup_le fun m => Nat.cast_le.2 (Nat.sub_le_sub_right ?_ 1)) hge
    rcases le_total m (N + 1) with hm | hm
    · rw [hsize m m le_rfl hm]
      exact size_mono K h ω hm
    · have h1 := hg m (N + 1) hm le_rfl
      have h2 := after_stop K (g m) ω hm (by rw [h1]; exact hq)
      rw [sizeAfter, h2, h1]
      exact le_rfl
  · have h1 := (after_inv K h (N + 1) ω).1 hq
    have h2 : N ≤ sizeAfter K h (N + 1) ω - 1 := by
      have := List.length_pos_iff.2 hq
      rw [sizeAfter]
      omega
    have h3 : (N : ℕ∞) ≤ ((sizeAfter K h (N + 1) ω - 1 : ℕ) : ℕ∞) := Nat.cast_le.2 h2
    rw [min_eq_right h3, min_eq_right (h3.trans hge)]

/-- Lookbacks which are at least the number of steps give the same exploration. -/
lemma after_lookback (K : Set (Site d)) (ω : List (Fin 2) → Mark d) {a b n : ℕ} (ha : n ≤ a)
    (hb : n ≤ b) : after K a n ω = after K b n ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [after_succ, after_succ, ← ih (by omega) (by omega)]
    have hinv := (after_inv K a n ω).2
    generalize after K a n ω = s at hinv ⊢
    obtain ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩ := s
    · rfl
    have hw : w.length ≤ n := hinv (w, x) List.mem_cons_self
    have h1 : w.length - a = 0 := by omega
    have h2 : w.length - b = 0 := by omega
    simp only [exploreKeep, h1, h2]

/-- One step reads the marks at the processed vertex and at its two children only. -/
lemma keep_congr (K : Set (Site d)) (h : ℕ) {ω ω' : List (Fin 2) → Mark d}
    {done : List (Visit d)} {w : List (Fin 2)} {x : Site d} {rest : List (List (Fin 2) × Site d)}
    (h0 : ω w = ω' w) (h1 : ∀ i : Fin 2, ω (w ++ [i]) = ω' (w ++ [i])) :
    exploreKeep K h ω (done, (w, x) :: rest) = exploreKeep K h ω' (done, (w, x) :: rest) := by
  classical
  simp only [exploreKeep, h0, h1]
  congr 2
  refine List.filter_congr fun c hc => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
  simp only [h1]

lemma measurableSet_keep (K : Set (Site d)) (h : ℕ) (s t : Exploration d) :
    MeasurableSet {ω : List (Fin 2) → Mark d | exploreKeep K h ω s = t} := by
  obtain ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩ := s
  · exact MeasurableSet.const ((done, []) = t)
  set T : (List (Fin 2) → Mark d) → Mark d × Mark d × Mark d :=
    fun ω => (ω w, ω (w ++ [0]), ω (w ++ [1])) with hT
  have hm : Measurable T := by
    refine (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have e : {ω | exploreKeep K h ω (done, (w, x) :: rest) = t}
      = T ⁻¹' (T '' {ω | exploreKeep K h ω (done, (w, x) :: rest) = t}) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) fun ω hω => ?_
    obtain ⟨ω', hω', e⟩ := hω
    simp only [hT, Prod.mk.injEq] at e
    obtain ⟨e0, e1, e2⟩ := e
    refine Eq.trans (keep_congr K h e0.symm fun i => ?_) hω'
    fin_cases i
    exacts [e1.symm, e2.symm]
  rw [e]
  exact hm (Set.to_countable _).measurableSet

/-- Every event of the exploration after `n` steps is measurable. -/
lemma measurableSet_after (K : Set (Site d)) (h n : ℕ) (S : Set (Exploration d)) :
    MeasurableSet {ω : List (Fin 2) → Mark d | after K h n ω ∈ S} := by
  have one : ∀ n (t : Exploration d),
      MeasurableSet {ω : List (Fin 2) → Mark d | after K h n ω = t} := by
    intro n
    induction n with
    | zero => exact fun t => MeasurableSet.const (([], [([], 0)]) = t)
    | succ n ih =>
      intro t
      have e : {ω : List (Fin 2) → Mark d | after K h (n + 1) ω = t}
          = ⋃ s : Exploration d, {ω | after K h n ω = s} ∩ {ω | exploreKeep K h ω s = t} := by
        ext ω
        simp [after_succ]
      rw [e]
      exact MeasurableSet.iUnion fun s => (ih s).inter (measurableSet_keep K h s t)
  have e : {ω : List (Fin 2) → Mark d | after K h n ω ∈ S}
      = ⋃ t ∈ S, {ω | after K h n ω = t} := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.biUnion S.to_countable fun t _ => one n t

end ArwLongrange.StageB.Laplace
