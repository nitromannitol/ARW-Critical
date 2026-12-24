import HighDimSeeded.UpperTrials

/-!
The strategy which processes the kept vertices of the trees.

The point is that the kept list is local: two families of slots which agree on the first `k` kept
vertices have the same first `k + 1` kept vertices. So the strategy evaluates `keptList` on the
table of the marks which it has read, filled with default marks elsewhere.
-/

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

namespace MachineProof

variable {d b : ℕ}

/-! ## The tree read from the slots -/

lemma parent_odd (k : ℕ) : parent (2 * k + 1) = k := by unfold parent; omega

lemma parent_even (k : ℕ) : parent (2 * k + 2) = k := by unfold parent; omega

lemma childNo_odd (k : ℕ) : childNo (2 * k + 1) = 0 := by unfold childNo; omega

lemma childNo_even (k : ℕ) : childNo (2 * k + 2) = 1 := by unfold childNo; omega

lemma child_cases {k : ℕ} (hk : k ≠ 0) : k = 2 * parent k + 1 ∨ k = 2 * parent k + 2 := by
  unfold parent; omega

lemma alive_zero (h : ℕ) (ω : Fin b → Marks d) (i : Fin b) : AliveT h ω i 0 := by
  unfold AliveT Alive
  rw [data]
  simp

lemma alive_iff (h : ℕ) (ω : Fin b → Marks d) (i : Fin b) {v : ℕ} (hv : v ≠ 0) :
    AliveT h ω i v ↔
      AliveT h ω i (parent v) ∧ (ω i v).2.2.2 = true ∧
        childNo v + (ω i (parent v)).2.1.toNat
          < 1 + (data false h (ω i) (parent v)).2.toNat := by
  unfold AliveT Alive
  conv_lhs => rw [data]
  simp [hv, and_assoc]

lemma pos_succ (ω : Marks d) {k : ℕ} (hk : k ≠ 0) :
    pos ω k = pos ω (parent k) + (ω k).1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pos]

lemma step_odd (ξ : Slot b → XMark d) (i : Fin b) (k : ℕ) :
    (treeOf ξ i (2 * k + 1)).1 = (ξ (.inl (i, k))).1 := by
  simp [treeOf, childNo_odd, parent_odd]

lemma step_even (ξ : Slot b → XMark d) (i : Fin b) (k : ℕ) :
    (treeOf ξ i (2 * k + 2)).1 = (ξ (.inl (i, k))).2.1 := by
  simp [treeOf, childNo_even, parent_even]

/-- A list of vertices which contains the parent of each of its members. -/
def Closed (A : List (Fin b × ℕ)) : Prop := ∀ q ∈ A, q.2 = 0 ∨ (q.1, parent q.2) ∈ A

lemma tpos_congr (x : Fin b → Site d) {A : List (Fin b × ℕ)} (hA : Closed A)
    {ξ ξ' : Slot b → XMark d} (hag : ∀ q ∈ A, ξ (.inl q) = ξ' (.inl q)) (i : Fin b) (v : ℕ)
    (hv : v = 0 ∨ (i, parent v) ∈ A) :
    tpos x (treeOf ξ) i v = tpos x (treeOf ξ') i v := by
  unfold tpos
  congr 1
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases h0 : v = 0
    · subst h0; simp [pos]
    have hp : (i, parent v) ∈ A := hv.resolve_left h0
    have hlt : parent v < v := by unfold parent; omega
    rw [pos_succ _ h0, pos_succ _ h0, ih _ hlt (hA _ hp)]
    congr 1
    simp only [treeOf, ite_eq_right h0, hag _ hp]

/-! ## Prefixes of the kept list -/

lemma prefix_foldl (h : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d)
    (ω : Fin b → Marks d) (P A : List (Fin b × ℕ)) :
    A <+: P.foldl (keptStep h F U w L x ω) A := by
  induction P generalizing A with
  | nil => exact List.prefix_refl _
  | cons p P ih =>
    refine List.IsPrefix.trans ?_ (ih _)
    unfold keptStep
    split_ifs
    · exact List.prefix_append _ _
    · exact List.prefix_refl _

lemma length_foldl (h : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d)
    (ω : Fin b → Marks d) (P A : List (Fin b × ℕ)) :
    (P.foldl (keptStep h F U w L x ω) A).length ≤ A.length + P.length := by
  induction P generalizing A with
  | nil => simp
  | cons p P ih =>
    refine le_trans (ih _) ?_
    unfold keptStep
    split_ifs <;> (simp; try omega)

/-! ## Locality -/

section Local

variable (h n : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d)

/-- The kept list of the trees read from `ξ`. -/
noncomputable def kept (ξ : Slot b → XMark d) : List (Fin b × ℕ) :=
  keptList h n F U w L x (treeOf ξ)

/-- What is used of `KeptStmt`. -/
structure Facts : Prop where
  nodup : ∀ ξ : Slot b → XMark d, (kept h n F U w L x ξ).Nodup
  mem : ∀ ξ : Slot b → XMark d, ∀ p ∈ kept h n F U w L x ξ,
    AliveT h (treeOf ξ) p.1 p.2 ∧ tpos x (treeOf ξ) p.1 p.2 ∉ F
  split : ∀ (ξ : Slot b → XMark d) (l₁ l₂ : List (Fin b × ℕ)) (p : Fin b × ℕ),
    kept h n F U w L x ξ = l₁ ++ p :: l₂ →
    (p.2 = 0 ∨ (p.1, parent p.2) ∈ l₁) ∧
    (data false h (treeOf ξ p.1) p.2).2 =
      ((l₁.filter fun q => decide (tpos x (treeOf ξ) q.1 q.2 = tpos x (treeOf ξ) p.1 p.2)).getLast?.map
        fun q => (treeOf ξ q.1 q.2).2.1).getD (treeOf ξ p.1 p.2).2.2.1

variable {h n F U w L x}

lemma Facts.closed (H : Facts h n F U w L x) {ξ : Slot b → XMark d} {A : List (Fin b × ℕ)}
    (hA : A <+: kept h n F U w L x ξ) : Closed A := by
  intro q hq
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hq
  obtain ⟨t, ht⟩ := hA
  have := (H.split ξ l₁ (l₂ ++ t) q (by rw [← ht]; simp)).1
  exact this.imp_right fun h => List.mem_append_left _ h

/-- Vertices with a processed parent exist in one of the two trees if they do in the other. -/
lemma Facts.alive_congr (H : Facts h n F U w L x) {ξ ξ' : Slot b → XMark d}
    {A : List (Fin b × ℕ)} (hA : A <+: kept h n F U w L x ξ)
    (hA' : A <+: kept h n F U w L x ξ') (hag : ∀ q ∈ A, ξ (.inl q) = ξ' (.inl q))
    (i : Fin b) (v : ℕ) (hv : v = 0 ∨ (i, parent v) ∈ A)
    (hal : AliveT h (treeOf ξ) i v) : AliveT h (treeOf ξ') i v := by
  by_cases h0 : v = 0
  · subst h0; exact alive_zero _ _ _
  have hp : (i, parent v) ∈ A := hv.resolve_left h0
  have hcl := H.closed hA
  -- the old bit of the parent is the same
  have hold : (data false h (treeOf ξ i) (parent v)).2
      = (data false h (treeOf ξ' i) (parent v)).2 := by
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hp
    have hmem : ∀ q ∈ l₁, q ∈ A := fun q hq => by rw [hl]; exact List.mem_append_left _ hq
    have key : ∀ ζ : Slot b → XMark d, A <+: kept h n F U w L x ζ →
        (data false h (treeOf ζ i) (parent v)).2 =
          ((l₁.filter fun q => decide (tpos x (treeOf ζ) q.1 q.2
              = tpos x (treeOf ζ) i (parent v))).getLast?.map
            fun q => (treeOf ζ q.1 q.2).2.1).getD (treeOf ζ i (parent v)).2.2.1 := by
      intro ζ hζ
      obtain ⟨t, ht⟩ := hζ
      exact (H.split ζ l₁ (l₂ ++ t) (i, parent v) (by rw [← ht, hl]; simp)).2
    have htp : ∀ q ∈ A, tpos x (treeOf ξ) q.1 q.2 = tpos x (treeOf ξ') q.1 q.2 :=
      fun q hq => tpos_congr x hcl hag q.1 q.2 (hcl q hq)
    have hfil : (l₁.filter fun q => decide (tpos x (treeOf ξ) q.1 q.2
          = tpos x (treeOf ξ) i (parent v)))
        = l₁.filter fun q => decide (tpos x (treeOf ξ') q.1 q.2
          = tpos x (treeOf ξ') i (parent v)) :=
      List.filter_congr fun q hq => by rw [htp q (hmem q hq), htp _ hp]
    rw [key ξ hA, key ξ' hA', hfil]
    have hfr : ((l₁.filter fun q => decide (tpos x (treeOf ξ') q.1 q.2
          = tpos x (treeOf ξ') i (parent v))).getLast?.map fun q => (treeOf ξ q.1 q.2).2.1)
        = (l₁.filter fun q => decide (tpos x (treeOf ξ') q.1 q.2
          = tpos x (treeOf ξ') i (parent v))).getLast?.map fun q => (treeOf ξ' q.1 q.2).2.1 := by
      refine Option.map_congr fun q hq => ?_
      have hq' : q ∈ A := hmem q (List.mem_of_mem_filter (List.mem_of_getLast? hq))
      show (ξ (.inl q)).2.2.1 = (ξ' (.inl q)).2.2.1
      rw [hag q hq']
    rw [hfr]
    have : (treeOf ξ i (parent v)).2.2.1 = (treeOf ξ' i (parent v)).2.2.1 := by
      show (ξ (.inl (i, parent v))).2.2.2 = (ξ' (.inl (i, parent v))).2.2.2
      rw [hag _ hp]
    rw [this]
  have hfresh : (treeOf ξ i (parent v)).2.1 = (treeOf ξ' i (parent v)).2.1 := by
    show (ξ (.inl (i, parent v))).2.2.1 = (ξ' (.inl (i, parent v))).2.2.1
    rw [hag _ hp]
  rw [alive_iff h _ i h0] at hal ⊢
  refine ⟨(H.mem ξ' _ (hA'.subset hp)).1, rfl, ?_⟩
  rw [← hfresh, ← hold]
  exact hal.2.2

lemma Facts.take_mono (H : Facts h n F U w L x) {ξ ξ' : Slot b → XMark d}
    {A : List (Fin b × ℕ)} (hA : A <+: kept h n F U w L x ξ)
    (hA' : A <+: kept h n F U w L x ξ') (hag : ∀ q ∈ A, ξ (.inl q) = ξ' (.inl q))
    (p : Fin b × ℕ) (ht : Take h F U w L x (treeOf ξ) A p) :
    Take h F U w L x (treeOf ξ') A p := by
  have hag' : ∀ q ∈ A, ξ' (.inl q) = ξ (.inl q) := fun q hq => (hag q hq).symm
  have hcl := H.closed hA
  obtain ⟨hal, hpar, hgr⟩ := ht
  refine ⟨H.alive_congr hA hA' hag p.1 p.2 hpar hal, hpar, fun a hg htop hal' hpa => ?_⟩
  have hala := H.alive_congr hA' hA hag' p.1 a hpa hal'
  have htp : tpos x (treeOf ξ) p.1 a = tpos x (treeOf ξ') p.1 a :=
    tpos_congr x hcl hag p.1 a hpa
  obtain ⟨hf, hc⟩ := hgr a hg htop hala hpa
  refine ⟨htp ▸ hf, fun q hq he => hc q hq ?_⟩
  rw [htp, tpos_congr x hcl hag q.1 q.2 (hcl q hq)]
  exact he

/-- The first `k + 1` kept vertices depend only on the marks of the first `k`. -/
lemma Facts.local (H : Facts h n F U w L x) (ξ ξ' : Slot b → XMark d) (k : ℕ)
    (hag : ∀ q ∈ (kept h n F U w L x ξ).take k, ξ (.inl q) = ξ' (.inl q)) :
    (kept h n F U w L x ξ').take (k + 1) = (kept h n F U w L x ξ).take (k + 1) := by
  classical
  have key : ∀ P : List (Fin b × ℕ), P <+: procOrder b n →
      (P.foldl (keptStep h F U w L x (treeOf ξ')) []).take (k + 1)
        = (P.foldl (keptStep h F U w L x (treeOf ξ)) []).take (k + 1) := by
    intro P
    induction P using List.reverseRecOn with
    | nil => intro _; rfl
    | append_singleton P p ih =>
      intro hP
      have hP0 : P <+: procOrder b n := (List.prefix_append _ _).trans hP
      have ih' := ih hP0
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set A := P.foldl (keptStep h F U w L x (treeOf ξ)) [] with hAdef
      set B := P.foldl (keptStep h F U w L x (treeOf ξ')) [] with hBdef
      have hstep : ∀ (ω : Fin b → Marks d) (C : List (Fin b × ℕ)), k + 1 ≤ C.length →
          (keptStep h F U w L x ω C p).take (k + 1) = C.take (k + 1) := by
        intro ω C hC
        unfold keptStep
        split_ifs
        · rw [List.take_append_of_le_length hC]
        · rfl
      have hlen := congrArg List.length ih'
      simp only [List.length_take] at hlen
      by_cases hbig : k + 1 ≤ A.length
      · have hbig' : k + 1 ≤ B.length := by omega
        rw [hstep _ _ hbig, hstep _ _ hbig', ih']
      · have hBA : B = A := by
          rw [List.take_of_length_le (show B.length ≤ k + 1 by omega),
            List.take_of_length_le (show A.length ≤ k + 1 by omega)] at ih'
          exact ih'
        have hpre : ∀ ζ : Slot b → XMark d,
            P.foldl (keptStep h F U w L x (treeOf ζ)) [] <+: kept h n F U w L x ζ := by
          intro ζ
          obtain ⟨t, ht⟩ := hP0
          unfold kept keptList
          rw [← ht, List.foldl_append]
          exact prefix_foldl ..
        have hA : A <+: kept h n F U w L x ξ := hpre ξ
        have hA' : A <+: kept h n F U w L x ξ' := by
          rw [← hBA]; exact hpre ξ'
        have hagA : ∀ q ∈ A, ξ (.inl q) = ξ' (.inl q) := by
          intro q hq
          refine hag q (List.IsPrefix.subset ?_ hq)
          exact List.prefix_take_iff.2 ⟨hA, by omega⟩
        have hiff : Take h F U w L x (treeOf ξ) A p ↔ Take h F U w L x (treeOf ξ') A p :=
          ⟨H.take_mono hA hA' hagA p,
            H.take_mono hA' hA (fun q hq => (hagA q hq).symm) p⟩
        rw [hBA]
        unfold keptStep
        by_cases ht : Take h F U w L x (treeOf ξ) A p
        · rw [ite_eq_left ht, ite_eq_left (hiff.1 ht)]
        · rw [ite_eq_right ht, ite_eq_right (mt hiff.2 ht)]
  exact key _ (List.prefix_refl _)

end Local

/-! ## The strategy -/

section Strat

variable (h n C : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d)

/-- The table of the marks read in the first `j` steps, `v` being the sequence of marks. -/
noncomputable def tbl (v : ℕ → XMark d) : ℕ → Slot b → XMark d
  | 0 => fun _ => default
  | j + 1 =>
    (if j < C then (kept h n F U w L x (tbl v j))[j]? else none).elim (tbl v j)
      fun p => Function.update (tbl v j) (.inl p) (v j)

/-- The vertex processed at the step `j`. -/
noncomputable def cand (v : ℕ → XMark d) (j : ℕ) : Option (Fin b × ℕ) :=
  if j < C then (kept h n F U w L x (tbl h n C F U w L x v j))[j]? else none

lemma tbl_succ (v : ℕ → XMark d) (j : ℕ) :
    tbl h n C F U w L x v (j + 1) = (cand h n C F U w L x v j).elim (tbl h n C F U w L x v j)
      fun p => Function.update (tbl h n C F U w L x v j) (.inl p) (v j) := by
  rw [tbl]; rfl

/-- The state after `j` steps. -/
noncomputable def st (s : XState d) (v : ℕ → XMark d) : ℕ → XState d
  | 0 => s
  | j + 1 =>
    xstep (st s v j)
      ((cand h n C F U w L x v j).map fun p =>
        (st s v j).pending.idxOf (tpos x (treeOf (tbl h n C F U w L x v j)) p.1 p.2))
      (v j)

lemma congr_of_eq (s : XState d) {v v' : ℕ → XMark d} (j : ℕ) (he : ∀ i < j, v i = v' i) :
    tbl h n C F U w L x v j = tbl h n C F U w L x v' j ∧
      st h n C F U w L x s v j = st h n C F U w L x s v' j := by
  induction j with
  | zero => exact ⟨by simp [tbl], rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => he i (by omega)
    have hc : cand h n C F U w L x v j = cand h n C F U w L x v' j := by
      unfold cand; rw [h1]
    refine ⟨?_, ?_⟩
    · rw [tbl_succ, tbl_succ, h1, hc, he j (by omega)]
    · simp only [st]
      rw [h1, h2, hc, he j (by omega)]

lemma cand_congr (s : XState d) {v v' : ℕ → XMark d} (j : ℕ) (he : ∀ i < j, v i = v' i) :
    cand h n C F U w L x v j = cand h n C F U w L x v' j := by
  unfold cand; rw [(congr_of_eq h n C F U w L x s j he).1]

/-- The slot read at the step `j`. -/
noncomputable def slot (v : ℕ → XMark d) (j : ℕ) : Slot b :=
  (cand h n C F U w L x v j).elim (.inr (.inr j)) .inl

variable {h n C F U w L x}

/-- The entries of the kept list of the table are stable. -/
lemma stable (H : Facts h n F U w L x) (v : ℕ → XMark d) (j i : ℕ) (hi : i < j) :
    (kept h n F U w L x (tbl h n C F U w L x v j))[i]?
      = (kept h n F U w L x (tbl h n C F U w L x v i))[i]? := by
  induction j with
  | zero => omega
  | succ j ih =>
    have key : (kept h n F U w L x (tbl h n C F U w L x v (j + 1))).take (j + 1)
        = (kept h n F U w L x (tbl h n C F U w L x v j)).take (j + 1) := by
      rw [tbl_succ]
      cases hc : cand h n C F U w L x v j with
      | none => rfl
      | some p =>
        refine H.local _ _ j fun q hq => ?_
        have hp : (kept h n F U w L x (tbl h n C F U w L x v j))[j]? = some p := by
          unfold cand at hc
          split_ifs at hc
          exact hc
        have hne : q ≠ p := by
          rintro rfl
          obtain ⟨m, hm, hmq⟩ := List.mem_take_iff_getElem.1 hq
          obtain ⟨hj, hjq⟩ := List.getElem?_eq_some_iff.1 hp
          have := ((H.nodup _).getElem_inj_iff (hi := by omega) (hj := hj)).1 (hmq.trans hjq.symm)
          omega
        simp only [Option.elim_some]
        rw [Function.update_of_ne (fun h => hne (Sum.inl_injective h))]
    have h1 := congrArg (fun l : List (Fin b × ℕ) => l[i]?) key
    simp only [List.getElem?_take, ite_eq_left hi] at h1
    rw [h1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h2 | rfl
    · exact ih h2
    · rfl

lemma slot_injective (H : Facts h n F U w L x) (v : ℕ → XMark d) :
    Function.Injective (slot h n C F U w L x v) := by
  have key : ∀ i j, i < j → slot h n C F U w L x v i ≠ slot h n C F U w L x v j := by
    intro i j hij he
    unfold slot at he
    cases hi : cand h n C F U w L x v i with
    | none =>
      cases hj : cand h n C F U w L x v j with
      | none =>
        rw [hi, hj] at he
        simp at he
        omega
      | some q => rw [hi, hj] at he; simp at he
    | some p =>
      cases hj : cand h n C F U w L x v j with
      | none => rw [hi, hj] at he; simp at he
      | some q =>
        rw [hi, hj] at he
        simp only [Option.elim_some, Sum.inl.injEq] at he
        subst he
        unfold cand at hi hj
        split_ifs at hi hj
        rw [← stable H v j i hij] at hi
        obtain ⟨hil, hiq⟩ := List.getElem?_eq_some_iff.1 hi
        obtain ⟨hjl, hjq⟩ := List.getElem?_eq_some_iff.1 hj
        have := ((H.nodup _).getElem_inj_iff (hi := hil) (hj := hjl)).1 (hiq.trans hjq.symm)
        omega
  intro i j he
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd he (key i j h1)
  · exact h1
  · exact absurd he.symm (key j i h1)

lemma next_eq (H : Facts h n F U w L x) (ξ : Slot b → XMark d) (v : ℕ → XMark d) (j : ℕ)
    (hj : ∀ q ∈ (kept h n F U w L x ξ).take j, tbl h n C F U w L x v j (.inl q) = ξ (.inl q)) :
    (kept h n F U w L x (tbl h n C F U w L x v j))[j]? = (kept h n F U w L x ξ)[j]? := by
  have := H.local ξ (tbl h n C F U w L x v j) j fun q hq => (hj q hq).symm
  have h1 := congrArg (fun l : List (Fin b × ℕ) => l[j]?) this
  simpa only [List.getElem?_take, ite_eq_left (Nat.lt_succ_self j)] using h1

/-- On marks which are read from the slots `ξ`, the table agrees with `ξ` on the kept vertices
already processed. -/
lemma agree (H : Facts h n F U w L x) (ξ : Slot b → XMark d) (v : ℕ → XMark d)
    (hv : ∀ j, v j = ξ (slot h n C F U w L x v j)) (j : ℕ) (hj : j ≤ C) :
    ∀ q ∈ (kept h n F U w L x ξ).take j, tbl h n C F U w L x v j (.inl q) = ξ (.inl q) := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro q hq
    set K := kept h n F U w L x ξ with hK
    have ih' := ih (by omega)
    have hc : cand h n C F U w L x v j = K[j]? := by
      unfold cand
      rw [ite_eq_left (show j < C by omega), next_eq H ξ v j ih']
    rw [tbl_succ, hc]
    rw [List.take_add_one] at hq
    cases hp : K[j]? with
    | none =>
      rw [hp] at hq
      simp only [Option.toList_none, List.append_nil] at hq
      exact ih' q hq
    | some p =>
      rw [hp] at hq
      simp only [Option.elim_some]
      by_cases hqp : q = p
      · subst hqp
        rw [Function.update_self, hv j]
        unfold slot
        rw [hc, hp]
        rfl
      · rw [Function.update_of_ne (fun h => hqp (Sum.inl_injective h))]
        refine ih' q ?_
        simpa [hqp] using hq

/-- The vertices processed are the first `C` kept vertices of `ξ`. -/
lemma cand_eq (H : Facts h n F U w L x) (ξ : Slot b → XMark d) (v : ℕ → XMark d)
    (hv : ∀ j, v j = ξ (slot h n C F U w L x v j)) (j : ℕ) :
    cand h n C F U w L x v j = ((kept h n F U w L x ξ).take C)[j]? := by
  unfold cand
  rw [List.getElem?_take]
  split_ifs with hj
  · exact next_eq H ξ v j (agree H ξ v hv j hj.le)
  · rfl

end Strat

/-! ## The frontier -/

section Front

variable (h : ℕ) (ω : Fin b → Marks d)

open scoped Classical in
/-- The existing vertices which are not in `l` and whose parent is, roots included. -/
noncomputable def front (l : List (Fin b × ℕ)) : Finset (Fin b × ℕ) :=
  ((Finset.univ.image fun i : Fin b => (i, 0)) ∪
    l.toFinset.biUnion fun q => {(q.1, 2 * q.2 + 1), (q.1, 2 * q.2 + 2)}).filter
      fun z => AliveT h ω z.1 z.2 ∧ z ∉ l

lemma mem_front (l : List (Fin b × ℕ)) (i : Fin b) (z : ℕ) :
    (i, z) ∈ front h ω l ↔
      (z = 0 ∨ (i, parent z) ∈ l) ∧ AliveT h ω i z ∧ (i, z) ∉ l := by
  classical
  unfold front
  rw [Finset.mem_filter]
  refine and_congr_left' ⟨fun hm => ?_, fun hm => ?_⟩
  · rcases Finset.mem_union.1 hm with hm | hm
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hm
      exact Or.inl (Prod.mk.inj ha).2.symm
    · obtain ⟨q, hq, hz⟩ := Finset.mem_biUnion.1 hm
      rw [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at hz
      refine Or.inr ?_
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, parent_odd]; exact List.mem_toFinset.1 hq
      · rw [h1, h2, parent_even]; exact List.mem_toFinset.1 hq
  · by_cases h0 : z = 0
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by rw [h0]⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨(i, parent z), List.mem_toFinset.2 (hm.resolve_left h0), ?_⟩)
      rw [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      exact (child_cases h0).imp (fun h => ⟨rfl, h⟩) fun h => ⟨rfl, h⟩

open scoped Classical in
/-- The existing children of `p`. -/
noncomputable def kids (p : Fin b × ℕ) : Finset (Fin b × ℕ) :=
  ({(p.1, 2 * p.2 + 1), (p.1, 2 * p.2 + 2)} : Finset (Fin b × ℕ)).filter
    fun z => AliveT h ω z.1 z.2

open scoped Classical in
lemma front_snoc (l : List (Fin b × ℕ)) (hl : Closed l) (p : Fin b × ℕ) (hp : p ∈ front h ω l) :
    front h ω (l ++ [p]) = (front h ω l).erase p ∪ kids h ω p ∧
      Disjoint ((front h ω l).erase p) (kids h ω p) := by
  obtain ⟨hpar, halp, hpl⟩ := (mem_front h ω l p.1 p.2).1 hp
  -- a child of `p` is new
  have hnew : ∀ c, c ≠ 0 → parent c = p.2 → (p.1, c) ∉ l ∧ (p.1, c) ≠ p := by
    intro c hc0 hc
    refine ⟨fun hcl => ?_, fun he => ?_⟩
    · have := (hl _ hcl).resolve_left hc0
      simp only [hc] at this
      exact hpl this
    · have h2 : c = p.2 := congrArg Prod.snd he
      have h3 : parent c < c := by unfold parent; omega
      omega
  have hkid : ∀ i z, (i, z) ∈ kids h ω p ↔
      i = p.1 ∧ z ≠ 0 ∧ parent z = p.2 ∧ AliveT h ω i z := by
    intro i z
    unfold kids
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, ha⟩
      · exact ⟨h1, by omega, by rw [h2, parent_odd], ha⟩
      · exact ⟨h1, by omega, by rw [h2, parent_even], ha⟩
    · rintro ⟨h1, h2, h3, ha⟩
      exact ⟨(child_cases h2).imp (fun h => ⟨h1, h3 ▸ h⟩) fun h => ⟨h1, h3 ▸ h⟩, ha⟩
  refine ⟨?_, ?_⟩
  · ext ⟨i, z⟩
    rw [Finset.mem_union, Finset.mem_erase, mem_front, mem_front, hkid]
    simp only [List.mem_append, List.mem_singleton, not_or]
    constructor
    · rintro ⟨h1, ha, hn1, hn2⟩
      by_cases h2 : z = 0 ∨ (i, parent z) ∈ l
      · exact Or.inl ⟨hn2, h2, ha, hn1⟩
      · rw [not_or] at h2
        have h3 : (i, parent z) = p := (h1.resolve_left h2.1).resolve_left h2.2
        exact Or.inr ⟨congrArg Prod.fst h3, h2.1, congrArg Prod.snd h3, ha⟩
    · rintro (⟨hne, h1, ha, hn⟩ | ⟨h1, h2, h3, ha⟩)
      · exact ⟨h1.imp_right Or.inl, ha, hn, hne⟩
      · subst h1
        obtain ⟨hn, hne⟩ := hnew z h2 h3
        exact ⟨Or.inr (Or.inr (by rw [h3])), ha, hn, hne⟩
  · rw [Finset.disjoint_left]
    rintro ⟨i, z⟩ h1 h2
    obtain ⟨rfl, hz0, hzp, -⟩ := (hkid i z).1 h2
    have h3 := (mem_front h ω l p.1 z).1 (Finset.mem_of_mem_erase h1)
    have h4 := h3.1.resolve_left hz0
    rw [hzp] at h4
    exact hpl h4

open scoped Classical in
/-- The positions of the existing children, in the order in which `xstep` appends them. -/
lemma kids_map (hret : ∀ i v, (ω i v).2.2.2 = true) (p : Fin b × ℕ) (halp : AliveT h ω p.1 p.2)
    (f : Fin b × ℕ → Site d) (y m1 m2 : Site d) (a c : Bool)
    (ha : (data false h (ω p.1) p.2).2 = a) (hc : (ω p.1 p.2).2.1 = c)
    (h1 : f (p.1, 2 * p.2 + 1) = y + m1) (h2 : f (p.1, 2 * p.2 + 2) = y + m2) :
    (kids h ω p).val.map f
      = (((if c && !a then [] else [y + m1]) ++ (if a && !c then [y + m2] else []) :
          List (Site d)) : Multiset (Site d)) := by
  have e1 : AliveT h ω p.1 (2 * p.2 + 1) ↔ (c && !a) = false := by
    rw [alive_iff h ω p.1 (by omega), parent_odd, childNo_odd, ha, hc]
    simp only [halp, hret, true_and]
    cases a <;> cases c <;> simp
  have e2 : AliveT h ω p.1 (2 * p.2 + 2) ↔ (a && !c) = true := by
    rw [alive_iff h ω p.1 (by omega), parent_even, childNo_even, ha, hc]
    simp only [halp, hret, true_and]
    cases a <;> cases c <;> simp
  have hne : (p.1, 2 * p.2 + 1) ∉ ({(p.1, 2 * p.2 + 2)} : Finset (Fin b × ℕ)) := by
    simp
  unfold kids
  rw [Finset.filter_insert, Finset.filter_singleton]
  simp only [e1, e2]
  cases a <;> cases c <;> (simp [h1, h2]; try rfl)

end Front

/-! ## The run -/

lemma getD_foldl {α : Type*} (ps : α → Site d) (val : α → Bool) (l : List α)
    (β : Site d → Option Bool) (y : Site d) (z : Bool) :
    ((l.foldl (fun β q => Function.update β (ps q) (some (val q))) β) y).getD z
      = ((l.filter fun q => decide (ps q = y)).getLast?.map val).getD ((β y).getD z) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l q ih =>
    rw [List.foldl_append, List.filter_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hq : ps q = y
    · subst hq
      simp
    · rw [Function.update_of_ne (Ne.symm hq), ih]
      simp [hq]

lemma foldl_ne_none {α : Type*} (ps : α → Site d) (val : α → Bool) (l : List α)
    (β : Site d → Option Bool) (y : Site d)
    (hy : (l.foldl (fun β q => Function.update β (ps q) (some (val q))) β) y ≠ none) :
    β y ≠ none ∨ ∃ q ∈ l, ps q = y := by
  induction l generalizing β with
  | nil => exact Or.inl hy
  | cons q l ih =>
    rcases ih _ hy with h1 | ⟨q', hq', he⟩
    · dsimp only at h1
      by_cases hq : ps q = y
      · exact Or.inr ⟨q, List.mem_cons_self, hq⟩
      · rw [Function.update_of_ne (Ne.symm hq)] at h1
        exact Or.inl h1
    · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', he⟩

section Run

variable {h n C : ℕ} {U : Set (Site d)} {w : ℝ × ℝ} {L : ℝ} {x : Fin b → Site d} {s : XState d}

lemma run (H : Facts h n {y | s.bits y ≠ none} U w L x) (hx : Function.Injective x)
    (hpend : ∀ i, x i ∈ s.pending) (ξ : Slot b → XMark d) (v : ℕ → XMark d)
    (hv : ∀ j, v j = ξ (slot h n C {y | s.bits y ≠ none} U w L x v j)) (j : ℕ) :
    let M := (kept h n {y | s.bits y ≠ none} U w L x ξ).take C
    let tp : Fin b × ℕ → Site d := fun q => tpos x (treeOf ξ) q.1 q.2
    (st h n C {y | s.bits y ≠ none} U w L x s v j).bits
        = (M.take j).foldl
          (fun β q => Function.update β (tp q) (some (treeOf ξ q.1 q.2).2.1)) s.bits ∧
      (front h (treeOf ξ) (M.take j)).val.map tp
        ≤ ((st h n C {y | s.bits y ≠ none} U w L x s v j).pending : Multiset (Site d)) := by
  classical
  intro M tp
  set F : Set (Site d) := {y | s.bits y ≠ none} with hF
  set K := kept h n F U w L x ξ with hK
  induction j with
  | zero =>
    refine ⟨rfl, ?_⟩
    have hroot : ∀ z ∈ front h (treeOf ξ) (M.take 0), z.2 = 0 := by
      intro z hz
      exact ((mem_front _ _ _ z.1 z.2).1 hz).1.resolve_right (by simp)
    have htp : ∀ z ∈ front h (treeOf ξ) (M.take 0), tp z = x z.1 := by
      intro z hz
      simp [tp, tpos, hroot z hz, pos]
    have hnd : ((front h (treeOf ξ) (M.take 0)).val.map tp).Nodup := by
      refine Multiset.Nodup.map_on (fun a ha c hc he => ?_) (front h (treeOf ξ) (M.take 0)).nodup
      rw [htp a ha, htp c hc] at he
      exact Prod.ext (hx he) (by rw [hroot a ha, hroot c hc])
    rw [Multiset.le_iff_subset hnd]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    rw [htp z hz]
    exact hpend z.1
  | succ j ih =>
    obtain ⟨hbits, hfr⟩ := ih
    have hc := cand_eq (C := C) H ξ v hv j
    rw [← hK] at hc
    cases hp : M[j]? with
    | none =>
      have hstep : st h n C F U w L x s v (j + 1) = st h n C F U w L x s v j := by
        simp only [st]
        rw [hc, show (K.take C)[j]? = none from hp]
        rfl
      have htake : M.take (j + 1) = M.take j := by
        rw [List.take_add_one, hp]; simp
      rw [hstep, htake]
      exact ⟨hbits, hfr⟩
    | some p =>
      have htake : M.take (j + 1) = M.take j ++ [p] := by
        rw [List.take_add_one, hp]; rfl
      have hp' := hp
      simp only [M, List.getElem?_take] at hp'
      split_ifs at hp' with hjC
      obtain ⟨hjK, hjp⟩ := List.getElem?_eq_some_iff.1 hp'
      have hMK : M.take j = K.take j := by
        simp only [M, List.take_take, Nat.min_eq_left hjC.le]
        rfl
      have hsplit : K = K.take j ++ p :: K.drop (j + 1) := by
        rw [← hjp, ← List.drop_eq_getElem_cons hjK, List.take_append_drop]
      obtain ⟨hpar, hold⟩ := H.split ξ _ _ p hsplit
      have hpK : p ∈ K := hjp ▸ List.getElem_mem hjK
      obtain ⟨halp, hpF⟩ := H.mem ξ p hpK
      have hpl : p ∉ K.take j := by
        have hnd : K.Nodup := H.nodup ξ
        rw [hsplit] at hnd
        intro hmem
        exact (List.nodup_append.1 hnd).2.2 p hmem p List.mem_cons_self rfl
      have hcl : Closed (K.take j) := H.closed (List.take_prefix _ _)
      have hpf : p ∈ front h (treeOf ξ) (M.take j) := by
        rw [hMK]; exact (mem_front _ _ _ p.1 p.2).2 ⟨hpar, halp, hpl⟩
      have hmem : tp p ∈ (st h n C F U w L x s v j).pending :=
        Multiset.mem_coe.1 (Multiset.mem_of_le hfr (Multiset.mem_map_of_mem tp hpf))
      have hpos : tpos x (treeOf (tbl h n C F U w L x v j)) p.1 p.2 = tp p :=
        (tpos_congr x hcl (fun q hq => (agree H ξ v hv j hjC.le q hq).symm) p.1 p.2 hpar).symm
      have hm : v j = ξ (.inl p) := by
        rw [hv j]
        unfold slot
        rw [hc, show (K.take C)[j]? = some p from hp]
        rfl
      set S := st h n C F U w L x s v j with hS
      have hlt : S.pending.idxOf (tp p) < S.pending.length := List.idxOf_lt_length_of_mem hmem
      have hfresh : (v j).2.2.1 = (treeOf ξ p.1 p.2).2.1 := by rw [hm]; rfl
      have hbit : (S.bits (tp p)).getD (v j).2.2.2 = (data false h (treeOf ξ p.1) p.2).2 := by
        rw [hbits, getD_foldl, hMK, hold]
        have hnone : s.bits (tp p) = none := not_not.1 hpF
        rw [hnone, hm]
        rfl
      have hstep : st h n C F U w L x s v (j + 1)
          = ⟨Function.update S.bits (tp p) (some (v j).2.2.1),
              S.pending.erase (tp p)
                ++ (if (v j).2.2.1 && !(data false h (treeOf ξ p.1) p.2).2 then []
                    else [tp p + (v j).1])
                ++ (if (data false h (treeOf ξ p.1) p.2).2 && !(v j).2.2.1
                    then [tp p + (v j).2.1] else [])⟩ := by
        rw [st, hc, show (K.take C)[j]? = some p from hp, ← hS]
        simp only [Option.map_some, hpos, xstep, dite_eq_left hlt, List.getElem_idxOf, hbit,
          List.eraseIdx_idxOf_eq_erase]
      rw [hstep, htake]
      refine ⟨?_, ?_⟩
      · rw [List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [← hbits, hfresh]
      · obtain ⟨hfs, hdis⟩ := front_snoc h (treeOf ξ) (M.take j) (hMK ▸ hcl) p hpf
        have hk := kids_map h (treeOf ξ) (fun _ _ => rfl) p halp tp (tp p) (v j).1 (v j).2.1
          (data false h (treeOf ξ p.1) p.2).2 (v j).2.2.1 rfl hfresh.symm
          (by simp only [tp, tpos]
              rw [pos_succ _ (by omega), parent_odd, step_odd, hm, add_assoc])
          (by simp only [tp, tpos]
              rw [pos_succ _ (by omega), parent_even, step_even, hm, add_assoc])
        dsimp only
        rw [hfs, ← Finset.disjUnion_eq_union _ _ hdis, Finset.disjUnion_val, Multiset.map_add,
          Finset.erase_val, Multiset.map_erase_of_mem tp _ hpf, hk, List.append_assoc]
        simp only [← Multiset.coe_add, ← Multiset.coe_erase]
        exact add_le_add_left (Multiset.erase_le_erase _ hfr) _

end Run

end MachineProof

open MachineProof in
theorem MachineStmt_holds : MachineStmt := by
  classical
  intro hkept d b h n C U w L x s hL hx hpend hnone hw hU
  set F : Set (Site d) := {y | s.bits y ≠ none} with hF
  have hxF : ∀ i, x i ∉ F := fun i hi => hi (hnone i)
  have hK := fun ξ : Slot b → XMark d =>
    hkept d b h n F U w L x (treeOf ξ) hL hx hxF hw hU
  have H : Facts h n F U w L x := by
    refine ⟨fun ξ => (hK ξ).1, fun ξ p hp => ?_, fun ξ l₁ l₂ p hs => (hK ξ).2.2.1 l₁ l₂ p hs⟩
    obtain ⟨-, hal, hnf⟩ := (hK ξ).2.1 p hp
    exact ⟨hal, fun hmem => hnf (Or.inr (Or.inl hmem))⟩
  -- a list of marks, continued by default marks
  let ext : List (XMark d) → ℕ → XMark d := fun ms i => ms.getD i default
  let σ : Strategy d := fun ms =>
    (cand h n C F U w L x (ext ms) ms.length).map fun p =>
      (st h n C F U w L x s (ext ms) ms.length).pending.idxOf
        (tpos x (treeOf (tbl h n C F U w L x (ext ms) ms.length)) p.1 p.2)
  let f : (m : ℕ) → (Fin m → XMark d) → Slot b := fun m vals =>
    slot h n C F U w L x (fun i => if hi : i < m then vals ⟨i, hi⟩ else default) m
  have hf : ∀ (v : ℕ → XMark d) (m : ℕ),
      (f m fun i => v i.val) = slot h n C F U w L x v m := by
    intro v m
    simp only [f, slot]
    rw [cand_congr h n C F U w L x s (v := fun i => if hi : i < m then v i else default)
      (v' := v) m fun i hi => dite_eq_left hi]
  set N := (procOrder b n).length with hN
  refine ⟨σ, f, N, fun v => ?_, fun ξ => ?_⟩
  · rw [show (fun m => f m fun i => v i.val) = slot h n C F U w L x v from funext (hf v)]
    exact slot_injective H v
  intro K s'
  set v := adaptRead f ξ with hvdef
  have hv : ∀ j, v j = ξ (slot h n C F U w L x v j) := by
    intro j
    rw [← hf v j, hvdef, adaptRead]
  have hrun : ∀ k, xrun s σ v k = st h n C F U w L x s v k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have he : ∀ i < k, ext ((List.range k).map v) i = v i := by
        intro i hi
        simp [ext, hi]
      have hlen : ((List.range k).map v).length = k := by simp
      have hσ : σ ((List.range k).map v)
          = (cand h n C F U w L x v k).map fun p =>
            (st h n C F U w L x s v k).pending.idxOf
              (tpos x (treeOf (tbl h n C F U w L x v k)) p.1 p.2) := by
        simp only [σ, hlen]
        rw [cand_congr h n C F U w L x s k he, (congr_of_eq h n C F U w L x s k he).1,
          (congr_of_eq h n C F U w L x s k he).2]
      simp only [xrun, st, ih, hσ]
  have hKN : K.length ≤ N := by
    refine le_trans (List.length_take_le' _ _) ?_
    exact le_trans (length_foldl _ _ _ _ _ _ _ _ _) (by simp [hN])
  have hfin := run (C := C) H hx hpend ξ v hv N
  simp only [← hF] at hfin
  have hMN : ((kept h n F U w L x ξ).take C).take N = K := List.take_of_length_le hKN
  rw [hMN, ← hrun N] at hfin
  obtain ⟨hbits, hfr⟩ := hfin
  refine ⟨fun y hy => ?_, fun i z hz hal hnot => ?_⟩
  · rw [show s'.bits = _ from hbits] at hy
    exact foldl_ne_none _ _ _ _ _ hy
  · have h1 : (i, z) ∈ front h (treeOf ξ) K := (mem_front _ _ _ _ _).2 ⟨hz, hal, hnot⟩
    exact Multiset.mem_coe.1 (Multiset.mem_of_le hfr
      (Multiset.mem_map_of_mem (fun q => tpos x (treeOf ξ) q.1 q.2) h1))

end ArwHighDim.Seeded
