/-
The processed vertices of one trial (l.228-236 of polynomial.tex): they exist, are placed legally
and after their parents; the old bit which the tree reads at a processed vertex is the bit stored
by the processed vertices before it; and a vertex of the last generation with no discarded group on
the way has a processed parent.

The vertices of one group have consecutive indices, so no other group is processed between two of
them: hence the test for processing gives the same answer for all members of a group.
-/
import HighDimSeeded.UpperTrials
import HighDimSeeded.Proofs.Shared.Index

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

/-! ### Generations -/

private theorem kp_parent_mono {j k : ℕ} (hjk : j ≤ k) : parent j ≤ parent k := by
  unfold parent; omega

private theorem kp_iterate_mono (m : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    parent^[m] j ≤ parent^[m] k := by
  induction m with
  | zero => simpa using hjk
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact kp_parent_mono ih

private theorem kp_gen_top (h k : ℕ) : gen (top (h : ℕ∞) k) = gen k - min h (gen k) := by
  rw [Index.top_coe, Index.gen_iterate]

/-- The vertex of the generation of `v` lies below the top of `v` iff it has the same top. -/
private theorem kp_below_top (h v q : ℕ) (hg : gen q = gen v) :
    Below (top (h : ℕ∞) v) q ↔ top (h : ℕ∞) q = top (h : ℕ∞) v := by
  unfold Below
  rw [kp_gen_top, hg]
  have e : gen v - (gen v - min h (gen v)) = min h (gen v) := by omega
  rw [e, Index.top_coe h q, hg]
  exact and_iff_right (by omega)

/-! ### The order of processing -/

private def kpE {b : ℕ} (q p : Fin b × ℕ) : Prop :=
  gen q.2 < gen p.2 ∨ (gen q.2 = gen p.2 ∧ (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)))

private theorem kpE_irrefl {b : ℕ} (p : Fin b × ℕ) : ¬ kpE p p := by
  unfold kpE; simp

private theorem kpE_asymm {b : ℕ} {p q : Fin b × ℕ} (h1 : kpE p q) (h2 : kpE q p) : False := by
  unfold kpE at h1 h2
  simp only [Fin.lt_def, Fin.ext_iff] at h1 h2
  omega

private theorem kpE_same {b : ℕ} (i : Fin b) (j k : ℕ) : kpE (i, j) (i, k) ↔ j < k := by
  unfold kpE
  constructor
  · rintro (h | ⟨-, h | ⟨-, h⟩⟩)
    · by_contra hc
      have := Index.gen_mono (Nat.le_of_not_lt hc)
      dsimp only at h
      omega
    · exact absurd h (lt_irrefl _)
    · exact h
  · intro h
    rcases (Index.gen_mono h.le).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', Or.inr ⟨rfl, h⟩⟩

private theorem kp_mem_block (j v : ℕ) : v ∈ List.range' (2 ^ j - 1) (2 ^ j) ↔ gen v = j := by
  rw [List.mem_range'_1, Index.gen_eq_iff]
  have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have h4 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  omega

private theorem kp_mem_procOrder (b n : ℕ) (p : Fin b × ℕ) :
    p ∈ procOrder b n ↔ gen p.2 < n := by
  unfold procOrder
  simp only [List.mem_flatMap, List.mem_range, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨j, hj, i, v, hv, rfl⟩
    rw [kp_mem_block] at hv
    show gen v < n
    omega
  · intro h
    exact ⟨gen p.2, h, p.1, p.2, (kp_mem_block _ _).2 rfl, rfl⟩

private theorem kp_pairwise_procOrder (b n : ℕ) : (procOrder b n).Pairwise kpE := by
  unfold procOrder
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (R := (· < ·)) (fun h => (kpE_same i _ _).2 h) ?_
      apply List.pairwise_lt_range'
      exact Nat.one_pos
    · refine (List.pairwise_lt_finRange b).imp ?_
      intro i i' hii p hp q hq
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
      obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hq
      rw [kp_mem_block] at hv hv'
      exact Or.inr ⟨hv.trans hv'.symm, Or.inl hii⟩
  · refine List.pairwise_lt_range.imp ?_
    intro j j' hjj p hp q hq
    obtain ⟨i, -, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨i', -, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hq
    rw [kp_mem_block] at hv hv'
    exact Or.inl (show gen v < gen v' by omega)

/-! ### A greedy selection from a sorted list -/

section Greedy

variable {α : Type} (P : List α → α → Prop) [∀ l a, Decidable (P l a)]

private theorem kp_foldl_append (l : List α) :
    ∀ acc : List α, ∃ s, s.Sublist l ∧
      l.foldl (fun done p => if P done p then done ++ [p] else done) acc = acc ++ s := by
  induction l with
  | nil => exact fun acc => ⟨[], List.Sublist.refl _, by simp⟩
  | cons a l ih =>
    intro acc
    rw [List.foldl_cons]
    split
    · obtain ⟨s, hs, e⟩ := ih (acc ++ [a])
      exact ⟨a :: s, hs.cons_cons a, by rw [e]; simp⟩
    · obtain ⟨s, hs, e⟩ := ih acc
      exact ⟨s, hs.cons a, e⟩

/-- An element is selected iff it passes the test against the selected elements before it. -/
private theorem kp_greedy (r : α → α → Prop) [∀ q p, Decidable (r q p)]
    (hirr : ∀ a, ¬ r a a) (hasymm : ∀ a c, r a c → r c a → False)
    (l : List α) (hl : l.Pairwise r) (K : List α)
    (hK : K = l.foldl (fun done p => if P done p then done ++ [p] else done) []) :
    K.Sublist l ∧ ∀ p ∈ l, (p ∈ K ↔ P (K.filter fun q => decide (r q p)) p) := by
  constructor
  · obtain ⟨s, hs, e⟩ := kp_foldl_append P l []
    rw [hK, e]
    simpa using hs
  · intro p hp
    obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.1 hp
    obtain ⟨s0, hs0, e0⟩ := kp_foldl_append P pre []
    rw [List.nil_append] at e0
    rw [List.foldl_append, List.foldl_cons, e0] at hK
    obtain ⟨s1, hs1, e1⟩ := kp_foldl_append P post (if P s0 p then s0 ++ [p] else s0)
    rw [e1] at hK
    rw [List.pairwise_append, List.pairwise_cons] at hl
    obtain ⟨-, ⟨hpost, -⟩, hcross⟩ := hl
    have h0 : ∀ q ∈ s0, r q p := fun q hq => hcross q (hs0.subset hq) p List.mem_cons_self
    have h1 : ∀ q ∈ s1, r p q := fun q hq => hpost q (hs1.subset hq)
    have hf0 : s0.filter (fun q => decide (r q p)) = s0 :=
      List.filter_eq_self.2 fun q hq => decide_eq_true (h0 q hq)
    have hf1 : s1.filter (fun q => decide (r q p)) = [] :=
      List.filter_eq_nil_iff.2 fun q hq => by
        simpa using fun h => hasymm _ _ h (h1 q hq)
    have hp0 : p ∉ s0 := fun h => hirr p (h0 p h)
    have hp1 : p ∉ s1 := fun h => hirr p (h1 p h)
    have hfil : K.filter (fun q => decide (r q p)) = s0 := by
      rw [hK]
      split
      · rw [List.filter_append, List.filter_append, hf0, hf1,
          List.filter_cons_of_neg (by simpa using hirr p)]
        simp
      · rw [List.filter_append, hf0, hf1, List.append_nil]
    rw [hfil, hK]
    by_cases hP : P s0 p
    · rw [ite_eq_left hP]
      simp [hP]
    · rw [ite_eq_right hP]
      simp [hP, hp0, hp1]

end Greedy

private theorem kp_getLast {α : Type} {r : α → α → Prop} (_hirr : ∀ a, ¬ r a a)
    (hasymm : ∀ a c, r a c → r c a → False) {l : List α} (hl : l.Pairwise r) {a : α}
    (ha : a ∈ l) (hmax : ∀ c ∈ l, c ≠ a → r c a) : l.getLast? = some a := by
  rcases List.eq_nil_or_concat l with rfl | ⟨s, c, rfl⟩
  · simp at ha
  · rw [List.concat_eq_append] at hl ha hmax ⊢
    rw [List.getLast?_append, List.getLast?_singleton]
    simp only [Option.some_or, Option.some.injEq]
    by_contra hc
    have h1 : r c a := hmax c (by simp) hc
    have h2 : a ∈ s := by
      rcases List.mem_append.1 ha with h | h
      · exact h
      · exact absurd (List.mem_singleton.1 h).symm hc
    rw [List.pairwise_append] at hl
    exact hasymm _ _ h1 (hl.2.2 a h2 c (List.mem_singleton.2 rfl))

/-! ### The tree -/

open scoped Classical in
private theorem kp_data_snd {d : ℕ} (h : ℕ∞) (ω : Marks d) (k : ℕ) (s : Finset ℕ)
    (hs : ∀ j, j ∈ s ↔ j < k ∧ Alive false h ω j ∧ Below (top h k) j ∧ pos ω j = pos ω k) :
    (data false h ω k).2 = if hp : s.Nonempty then (ω (s.max' hp)).2.1 else (ω k).2.2.1 := by
  have e : ((((Finset.range k).attach.filter fun j =>
      (data false h ω j.1).1 = true ∧ Below (top h k) j.1 ∧ pos ω j.1 = pos ω k).map
      ⟨Subtype.val, Subtype.val_injective⟩) : Finset ℕ) = s := by
    ext j
    rw [hs, Finset.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Finset.mem_filter] at ha
      exact ⟨Finset.mem_range.1 a.2, ha.2⟩
    · rintro ⟨hj, hP⟩
      exact ⟨⟨j, Finset.mem_range.2 hj⟩, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hP⟩, rfl⟩
  rw [data.eq_1 false h ω k]
  simp only []
  rw [e]
  split
  · rfl
  · simp

/-! ### The processed vertices -/

theorem KeptStmt_holds : KeptStmt := by
  intro d b h n F U w L x ω hL hinj hF hw hU
  classical
  set K := keptList h n F U w L x ω with hKdef
  have hfold : K = (procOrder b n).foldl
      (fun done p => if Take h F U w L x ω done p then done ++ [p] else done) [] := by
    rw [hKdef]
    unfold keptList
    congr 1
  obtain ⟨hsub, hmem⟩ := kp_greedy (Take h F U w L x ω) kpE kpE_irrefl (fun _ _ => kpE_asymm)
    (procOrder b n) (kp_pairwise_procOrder b n) K hfold
  have hpw : K.Pairwise kpE := (kp_pairwise_procOrder b n).sublist hsub
  have hgen : ∀ p ∈ K, gen p.2 < n := fun p hp => (kp_mem_procOrder b n p).1 (hsub.subset hp)
  -- the parent comes before
  have hEpar : ∀ (i : Fin b) (a v : ℕ), a ≠ 0 → gen a = gen v → kpE (i, parent a) (i, v) := by
    intro i a v ha hav
    refine Or.inl ?_
    show gen (parent a) < gen v
    have : gen a ≠ 0 := fun h => ha (Index.gen_eq_zero.1 h)
    rw [Index.gen_parent]
    omega
  -- the test, with the whole list of processed vertices
  have hK : ∀ p : Fin b × ℕ, p ∈ K ↔ gen p.2 < n ∧ AliveT h ω p.1 p.2 ∧
      (p.2 = 0 ∨ (p.1, parent p.2) ∈ K) ∧
      ∀ a' : ℕ, gen a' = gen p.2 → top h a' = top h p.2 → AliveT h ω p.1 a' →
        (a' = 0 ∨ (p.1, parent a') ∈ K) →
          ¬ Forbid h F U w L (tpos x ω p.1 a') ∧
            ∀ q ∈ K, kpE q p → tpos x ω q.1 q.2 = tpos x ω p.1 a' →
              q.1 = p.1 ∧ Below (top h a') q.2 := by
    intro p
    -- a parent is in the list iff it is in the part before `p`
    have hpar : ∀ a : ℕ, gen a = gen p.2 →
        ((a = 0 ∨ (p.1, parent a) ∈ K.filter fun q => decide (kpE q p))
          ↔ (a = 0 ∨ (p.1, parent a) ∈ K)) := by
      intro a ha
      by_cases h0 : a = 0
      · simp [h0]
      · have := hEpar p.1 a p.2 h0 ha
        simp only [h0, false_or, List.mem_filter, decide_eq_true_eq]
        exact and_iff_left this
    have htake : Take h F U w L x ω (K.filter fun q => decide (kpE q p)) p ↔
        AliveT h ω p.1 p.2 ∧ (p.2 = 0 ∨ (p.1, parent p.2) ∈ K) ∧
        ∀ a' : ℕ, gen a' = gen p.2 → top h a' = top h p.2 → AliveT h ω p.1 a' →
          (a' = 0 ∨ (p.1, parent a') ∈ K) →
            ¬ Forbid h F U w L (tpos x ω p.1 a') ∧
              ∀ q ∈ K, kpE q p → tpos x ω q.1 q.2 = tpos x ω p.1 a' →
                q.1 = p.1 ∧ Below (top h a') q.2 := by
      unfold Take
      refine and_congr_right fun _ => and_congr (hpar p.2 rfl) ?_
      refine forall_congr' fun a' => imp_congr_right fun ha' => imp_congr_right fun _ =>
        imp_congr_right fun _ => imp_congr (hpar a' ha') (and_congr_right fun _ => ?_)
      constructor
      · intro H q hq hE
        exact H q (List.mem_filter.2 ⟨hq, decide_eq_true hE⟩)
      · intro H q hq
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hq
        exact H q h1 (of_decide_eq_true h2)
    constructor
    · intro hp
      have hg := hgen p hp
      exact ⟨hg, htake.1 ((hmem p ((kp_mem_procOrder b n p).2 hg)).1 hp)⟩
    · rintro ⟨hg, H⟩
      exact (hmem p ((kp_mem_procOrder b n p).2 hg)).2 (htake.2 H)
  -- a processed vertex takes its group with it
  have hgroup : ∀ (i : Fin b) (a j : ℕ), (i, a) ∈ K → gen j = gen a → top h j = top h a →
      AliveT h ω i j → (j = 0 ∨ (i, parent j) ∈ K) → (i, j) ∈ K := by
    intro i a j ha hg ht hal hpj
    obtain ⟨han, -, -, H⟩ := (hK (i, a)).1 ha
    refine (hK (i, j)).2 ⟨show gen j < n by rw [hg]; exact han, hal, hpj, ?_⟩
    intro a' ha'g ha't ha'al ha'p
    dsimp only at ha'g ha't ha'al ha'p ⊢
    obtain ⟨hforb, hcol⟩ := H a' (ha'g.trans hg) (ha't.trans ht) ha'al ha'p
    refine ⟨hforb, fun q hq hE hpos => ?_⟩
    by_cases hqa : kpE q (i, a)
    · exact hcol q hq hqa hpos
    -- `q` is processed between `a` and `j`, so it belongs to the group
    have hq1 : q.1 = i ∧ gen q.2 = gen a ∧ a ≤ q.2 ∧ q.2 < j := by
      unfold kpE at hE hqa
      dsimp only at hE hqa
      rw [hg] at hE
      simp only [Fin.lt_def, Fin.ext_iff] at hE hqa ⊢
      omega
    obtain ⟨hqi, hqg, haq, hqj⟩ := hq1
    refine ⟨hqi, ?_⟩
    rw [ha't, ht, kp_below_top h a q.2 hqg]
    have hjt : parent^[min h (gen a)] j = top (h : ℕ∞) a := by
      rw [← ht, Index.top_coe h j, hg]
    have h1 := kp_iterate_mono (min h (gen a)) haq
    have h2 := kp_iterate_mono (min h (gen a)) hqj.le
    rw [hjt] at h2
    rw [← Index.top_coe h a] at h1
    rw [Index.top_coe h q.2, hqg]
    exact le_antisymm h2 h1
  -- the ancestors of a processed vertex, and their groups
  have hanc : ∀ (i : Fin b) (v m : ℕ), (i, v) ∈ K → (i, parent^[m] v) ∈ K := by
    intro i v m hv
    induction m with
    | zero => simpa using hv
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ((hK _).1 ih).2.2.1 with h0 | h0
      · dsimp only at h0
        have : parent 0 = 0 := rfl
        rw [h0, this, ← h0]
        exact ih
      · exact h0
  have hclose : ∀ (i : Fin b) (v : ℕ), (i, v) ∈ K → ∀ m j : ℕ, gen j = m → m ≤ gen v →
      top h j = top h (parent^[gen v - m] v) → AliveT h ω i j → (i, j) ∈ K := by
    intro i v hv m
    induction m with
    | zero =>
      intro j hj _ _ _
      have hj0 : j = 0 := Index.gen_eq_zero.1 hj
      have h0 : parent^[gen v] v = 0 := Index.gen_eq_zero.1 (by rw [Index.gen_iterate]; omega)
      have := hanc i v (gen v) hv
      rw [h0] at this
      rwa [hj0]
    | succ m ih =>
      intro j hj hm ht hal
      have hj0 : j ≠ 0 := fun h0 => by
        rw [Index.gen_eq_zero.2 h0] at hj; omega
      have hag : gen (parent^[gen v - (m + 1)] v) = m + 1 := by rw [Index.gen_iterate]; omega
      refine hgroup i _ j (hanc i v _ hv) (by rw [hj, hag]) ht hal (Or.inr ?_)
      refine ih (parent j) (by rw [Index.gen_parent, hj]; omega) (by omega) ?_
        (Index.alive_parent false _ _ _ hal)
      have hsucc : parent^[gen v - m] v = parent (parent^[gen v - (m + 1)] v) := by
        rw [← Function.iterate_succ_apply' parent]
        congr 2
        omega
      -- the tops of the parents are the same ancestor of the common top
      have key : ∀ u : ℕ, gen u = m + 1 →
          top h (parent u) = parent^[min h m + 1 - min h (m + 1)] (top h u) := by
        intro u hu
        rw [Index.top_coe, Index.top_coe, Index.gen_parent, hu, Nat.add_sub_cancel,
          ← Function.iterate_succ_apply parent, ← Function.iterate_add_apply]
        congr 2
        omega
      rw [hsucc, key j hj, key _ hag, ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hpw.imp fun h e => by subst e; exact kpE_irrefl _ h
  · intro p hp
    obtain ⟨hg, hal, hpp, H⟩ := (hK p).1 hp
    exact ⟨hg, hal, (H p.2 rfl rfl hal hpp).1⟩
  · intro l₁ l₂ p hsplit
    have hp : p ∈ K := by rw [hsplit]; simp
    obtain ⟨hg, hal, hpp, H⟩ := (hK p).1 hp
    have hsp := hpw
    rw [hsplit, List.pairwise_append, List.pairwise_cons] at hsp
    obtain ⟨hpw1, ⟨hafter, -⟩, hcross⟩ := hsp
    -- the part before `p` is what comes before `p` in the order
    have hl1 : ∀ q, q ∈ l₁ ↔ q ∈ K ∧ kpE q p := by
      intro q
      constructor
      · intro hq
        exact ⟨by rw [hsplit]; exact List.mem_append_left _ hq, hcross q hq p List.mem_cons_self⟩
      · rintro ⟨hq, hE⟩
        rw [hsplit] at hq
        rcases List.mem_append.1 hq with h1 | h1
        · exact h1
        rcases List.mem_cons.1 h1 with rfl | h2
        · exact absurd hE (kpE_irrefl _)
        · exact absurd (hafter q h2) fun h => kpE_asymm h hE
    refine ⟨?_, ?_⟩
    · by_cases h0 : p.2 = 0
      · exact Or.inl h0
      · exact Or.inr ((hl1 _).2 ⟨hpp.resolve_left h0, hEpar p.1 p.2 p.2 h0 rfl⟩)
    set i := p.1 with hi
    set v := p.2 with hv
    have hpiv : p = (i, v) := rfl
    set s : Finset ℕ := (Finset.range v).filter fun j =>
      Alive false (h : ℕ∞) (ω i) j ∧ Below (top h v) j ∧ pos (ω i) j = pos (ω i) v with hs_def
    have hs : ∀ j, j ∈ s ↔ j < v ∧ Alive false (h : ℕ∞) (ω i) j ∧ Below (top h v) j ∧
        pos (ω i) j = pos (ω i) v := by
      intro j
      rw [hs_def, Finset.mem_filter, Finset.mem_range]
    rw [kp_data_snd _ _ _ s hs]
    set M := l₁.filter fun q => decide (tpos x ω q.1 q.2 = tpos x ω i v) with hM
    have hMs : ∀ q ∈ M, q.1 = i ∧ q.2 ∈ s := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq
      have hpos := of_decide_eq_true hq2
      obtain ⟨hqK, hqE⟩ := (hl1 q).1 hq1
      obtain ⟨hqi, hqb⟩ := (H v rfl rfl hal hpp).2 q hqK hqE hpos
      have hqv : q = (i, q.2) := by rw [← hqi]
      refine ⟨hqi, (hs q.2).2 ⟨?_, ?_, hqb, ?_⟩⟩
      · rw [hqv, hpiv, kpE_same] at hqE
        exact hqE
      · rw [← hqi]
        exact ((hK q).1 hqK).2.1
      · rw [hqi] at hpos
        exact add_left_cancel hpos
    have hsM : ∀ j ∈ s, (i, j) ∈ M := by
      intro j hj
      obtain ⟨hjv, hjal, hjb, hjpos⟩ := (hs j).1 hj
      have hgj : gen j ≤ gen v := Index.gen_mono hjv.le
      have hjK : (i, j) ∈ K := by
        refine hclose i v (by rw [← hpiv]; exact hp) (gen j) j rfl hgj ?_ hjal
        obtain ⟨hb1, hb2⟩ := hjb
        rw [kp_gen_top] at hb1 hb2
        -- both tops are the ancestor of the top of `v` at the same generation
        have e1 : top (h : ℕ∞) j
            = parent^[min h (gen j) - (gen j - (gen v - min h (gen v)))] (top h v) := by
          rw [← hb2, ← Function.iterate_add_apply, Index.top_coe h j]
          congr 2
          omega
        have e2 : top (h : ℕ∞) (parent^[gen v - gen j] v)
            = parent^[min h (gen j) - (gen j - (gen v - min h (gen v)))] (top h v) := by
          rw [Index.top_coe, Index.gen_iterate, Index.top_coe h v, ← Function.iterate_add_apply,
            ← Function.iterate_add_apply]
          have : gen v - (gen v - gen j) = gen j := by omega
          rw [this]
          refine congrArg (fun t => parent^[t] v) ?_
          omega
        rw [e1, e2]
      refine List.mem_filter.2 ⟨(hl1 _).2 ⟨hjK, ?_⟩, decide_eq_true ?_⟩
      · rw [hpiv, kpE_same]
        exact hjv
      · show x i + pos (ω i) j = x i + pos (ω i) v
        rw [hjpos]
    split
    · rename_i hne
      set m := s.max' hne with hm
      have hlast : M.getLast? = some (i, m) := by
        refine kp_getLast kpE_irrefl (fun _ _ => kpE_asymm) (hpw1.sublist List.filter_sublist)
          (hsM m (s.max'_mem hne)) fun q hq hqm => ?_
        obtain ⟨hqi, hqs⟩ := hMs q hq
        have hqv : q = (i, q.2) := by rw [← hqi]
        rw [hqv, kpE_same]
        refine lt_of_le_of_ne (s.le_max' _ hqs) fun h => hqm ?_
        rw [hqv, h]
      rw [hlast]
      rfl
    · rename_i hne
      have : M = [] := List.eq_nil_iff_forall_not_mem.2 fun q hq => hne ⟨q.2, (hMs q hq).2⟩
      rw [this]
      rfl
  · intro i z hz hal hint
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    refine Or.inr ?_
    have hn1 : 1 ≤ n := by
      have : gen z ≠ 0 := fun h => hz0 (Index.gen_eq_zero.1 h)
      omega
    -- every ancestor of `z` of a generation below `n` is processed
    have main : ∀ m, m < n → (i, parent^[n - m] z) ∈ K := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 : parent^[n - 0] z = 0 :=
          Index.gen_eq_zero.1 (by rw [Index.gen_iterate]; omega)
        rw [h0]
        have hroot : tpos x ω i 0 = x i := by
          unfold tpos
          simp [pos]
        refine (hK (i, 0)).2 ⟨?_, Index.alive_zero false _ _, Or.inl rfl, ?_⟩
        · show gen 0 < n
          rw [Index.gen_eq_zero.2 rfl]; omega
        intro a' ha' _ _ _
        have ha0 : a' = 0 := by
          refine Index.gen_eq_zero.1 (ha'.trans (Index.gen_eq_zero.2 rfl))
        subst ha0
        refine ⟨?_, fun q hq hE hpos => ?_⟩
        · rw [hroot]
          rintro (h1 | h1 | ⟨u, hu, h1⟩)
          · have := hw i
            linarith
          · exact hF i h1
          · exact absurd h1 (not_le.2 (hU i u hu))
        · -- only roots come before a root
          have hq0 : q.2 = 0 := by
            unfold kpE at hE
            dsimp only at hE
            rw [Index.gen_eq_zero.2 rfl] at hE
            refine Index.gen_eq_zero.1 ?_
            omega
          exfalso
          rw [hq0, hroot] at hpos
          have hqi : q.1 = i := by
            refine hinj ?_
            unfold tpos at hpos
            simpa [pos] using hpos
          have : q = (i, 0) := by rw [← hqi, ← hq0]
          rw [this] at hE
          exact kpE_irrefl _ hE
      | succ m ih =>
        intro hm
        set a := parent^[n - (m + 1)] z with ha
        have hag : gen a = m + 1 := by rw [ha, Index.gen_iterate]; omega
        have ha0 : a ≠ 0 := fun h => by
          rw [Index.gen_eq_zero.2 h] at hag; omega
        have hpa : parent a = parent^[n - m] z := by
          rw [ha, ← Function.iterate_succ_apply' parent]
          congr 2
          omega
        have hpK : (i, parent a) ∈ K := by rw [hpa]; exact ih (by omega)
        have hbelow : Below a z := by
          unfold Below
          refine ⟨by omega, ?_⟩
          have : gen z - gen a = n - (m + 1) := by omega
          rw [this]
        have haal : AliveT h ω i a := by
          have : ∀ k, AliveT h ω i (parent^[k] z) := by
            intro k
            induction k with
            | zero => simpa using hal
            | succ k ihk =>
              rw [Function.iterate_succ_apply']
              by_cases h0 : parent^[k] z = 0
              · have : parent 0 = 0 := rfl
                rw [h0, this]
                exact Index.alive_zero false _ _
              · exact Index.alive_parent false _ _ _ ihk
          exact this _
        refine (hK (i, a)).2 ⟨show gen a < n by omega, haal, Or.inr hpK, ?_⟩
        intro a' ha'g ha't ha'al _
        dsimp only at ha'g ha't ha'al ⊢
        have hgood := hint a hbelow (show 1 ≤ gen a by omega) (show gen a < n by omega)
          a' ha'g ha't ha'al
        dsimp only at hgood
        unfold BadV at hgood
        rw [not_or] at hgood
        obtain ⟨hforb, hnoc⟩ := hgood
        refine ⟨hforb, fun q hq hE hpos => ?_⟩
        by_cases hin : q.1 = i ∧ Below (top h a') q.2
        · exact hin
        exfalso
        refine hnoc ⟨q.1, q.2, ((hK q).1 hq).2.1, hpos, ?_, hin⟩
        -- `q` is earlier than `a'`: its group does not come between those of `a` and `a'`
        unfold kpE at hE
        dsimp only at hE
        rcases hE with hlt | ⟨hqg, hqi | ⟨hqi, hqa⟩⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, Or.inl hqi⟩
        refine Or.inr ⟨by omega, Or.inr ⟨hqi, ?_⟩⟩
        by_contra hcon
        have haq : a' ≤ q.2 := by
          rcases Nat.lt_or_ge q.2 a' with h1 | h1
          · exact absurd h1 hcon
          · exact h1
        refine hin ⟨hqi, ?_⟩
        have hqg' : gen q.2 = gen a' := by omega
        rw [kp_below_top h a' q.2 hqg']
        have hat : parent^[min h (gen a')] a = top (h : ℕ∞) a' := by
          rw [ha't, Index.top_coe h a, ha'g]
        have h1 := kp_iterate_mono (min h (gen a')) haq
        have h2 := kp_iterate_mono (min h (gen a')) hqa.le
        rw [hat] at h2
        rw [← Index.top_coe h a'] at h1
        rw [Index.top_coe h q.2, hqg']
        exact le_antisymm h2 h1
    have h1 := main (n - 1) (by omega)
    have : n - (n - 1) = 1 := by omega
    rw [this] at h1
    simpa using h1

end ArwHighDim.Seeded
