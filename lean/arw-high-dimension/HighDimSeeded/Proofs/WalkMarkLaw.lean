/-
The marks read by the walk have the law of the marks: the walk reads every variable at most once.
-/
import HighDimSeeded.Proofs.AdaptiveRead
import HighDimSeeded.Proofs.GapLaw

set_option autoImplicit false

open MeasureTheory
open ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace WalkLaw

variable {d : ℕ}

/-! ### The walk on tables, with indices in the lists of children -/

/-- Initial bits, triples read jump by jump, and spare marks. -/
abbrev Tab (d : ℕ) := ((Site d → Bool) × (Site d → ℕ → Bool × Site d × Bool)) × Marks d

/-- The walk state, with the indices of the jumps in place of their values. -/
structure ASt (d : ℕ) where
  used : Site d → ℕ
  bit : Site d → Option Bool
  node : ℕ → Option (Site d × List ℕ)

def init : ASt d := ⟨fun _ => 0, fun _ => none, fun _ => none⟩

/-- The site of the parent and the index of the jump which makes vertex `k`. -/
def src (s : ASt d) (k : ℕ) : Option (Site d × ℕ) :=
  if k = 0 then none
  else (s.node (parent k)).bind fun nd => nd.2[childNo k]?.map fun m => (nd.1, m)

/-- Whether vertex `k` is processed. -/
def act (s : ASt d) (k : ℕ) (m : Mark d) : Bool :=
  decide (k = 0) || ((src s k).isSome && m.2.2.2)

def pos (s : ASt d) (k : ℕ) (e : Site d) : Site d :=
  match src s k with
  | some q => q.1 + e
  | none => 0

def fst (seed : Bool) (s : ASt d) (k : ℕ) (y : Site d) : Bool :=
  (s.bit y).isNone && !(seed && decide (k = 0))

def abit (seed : Bool) (s : ASt d) (k : ℕ) (y : Site d) (pr : Bool) : Bool :=
  (s.bit y).getD (if seed && decide (k = 0) then false else pr)

/-- The state after vertex `k`, which has mark `m`. -/
def next (seed : Bool) (s : ASt d) (k : ℕ) (m : Mark d) : ASt d :=
  if act s k m then
    let y := pos s k m.1
    let a := abit seed s k y m.2.2.1
    let n' := s.used y + a.toNat
    { used := Function.update s.used y (n' + (!m.2.1).toNat)
      bit := Function.update s.bit y (some m.2.1)
      node := Function.update s.node k
        (some (y, (if a then [s.used y] else []) ++ (if m.2.1 then [] else [n']))) }
  else s

/-- The step and the retention of vertex `k`. -/
def ek (T : Tab d) (s : ASt d) (k : ℕ) : Site d × Bool :=
  match src s k with
  | some q => ((T.1.2 q.1 q.2).2.1, (T.1.2 q.1 q.2).2.2)
  | none => ((T.2 k).1, (T.2 k).2.2.2)

/-- The mark of vertex `k`, given its step and retention. -/
def markOf (seed : Bool) (T : Tab d) (s : ASt d) (k : ℕ) (c : Site d × Bool) : Mark d :=
  let y := pos s k c.1
  let ac := decide (k = 0) || ((src s k).isSome && c.2)
  let prop := if ac && fst seed s k y then T.1.1 y else (T.2 k).2.2.1
  let a := abit seed s k y prop
  let fresh := if ac then (T.1.2 y (s.used y + a.toNat)).1 else (T.2 k).2.1
  (c.1, fresh, prop, c.2)

def outMark (seed : Bool) (T : Tab d) (s : ASt d) (k : ℕ) : Mark d :=
  markOf seed T s k (ek T s k)

/-- The state before vertex `k`, from the marks of the earlier vertices. -/
def stM (seed : Bool) (m : ℕ → Mark d) : ℕ → ASt d
  | 0 => init
  | k + 1 => next seed (stM seed m k) k (m k)

/-- The state before vertex `k`, from the tables. -/
def st (seed : Bool) (T : Tab d) : ℕ → ASt d
  | 0 => init
  | k + 1 => next seed (st seed T k) k (outMark seed T (st seed T k) k)

def run (seed : Bool) (T : Tab d) : Marks d := fun k => outMark seed T (st seed T k) k

lemma st_eq_stM (seed : Bool) (T : Tab d) (k : ℕ) : st seed T k = stM seed (run seed T) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show next seed (st seed T k) k (run seed T k)
      = next seed (stM seed (run seed T) k) k (run seed T k)
    rw [← ih]

lemma stM_congr (seed : Bool) (m m' : ℕ → Mark d) (k : ℕ) (h : ∀ j < k, m j = m' j) :
    stM seed m k = stM seed m' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [stM]
    rw [ih fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)]

/-- A sequence which solves the recursion of the walk is the run. -/
lemma eq_run (seed : Bool) (T : Tab d) (m : ℕ → Mark d)
    (h : ∀ k, m k = outMark seed T (stM seed m k) k) : m = run seed T := by
  have hs : ∀ k, stM seed m k = st seed T k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show next seed (stM seed m k) k (m k)
        = next seed (st seed T k) k (outMark seed T (st seed T k) k)
      rw [h k, ih]
  funext k
  rw [h k, hs k]
  rfl

/-! ### The walk is the run on the tables of the environment -/

noncomputable def tab (κ : KEnv d) (ω' : Marks d) : Tab d :=
  ((κ.1.1, fun y n => (gapBit (κ.1.2 y) n, jumpDir (κ.1.2 y) n, κ.2 y (jumpAt (κ.1.2 y) n))), ω')

/-- The walk state which belongs to a state with indices. -/
noncomputable def view (κ : KEnv d) (s : ASt d) (mk : Marks d) : WalkSt d where
  used := s.used
  bit := s.bit
  node j := (s.node j).map fun nd =>
    (nd.1, nd.2.map fun n => (jumpDir (κ.1.2 nd.1) n, κ.2 nd.1 (jumpAt (κ.1.2 nd.1) n)))
  mark := mk

lemma view_update (κ : KEnv d) (s : ASt d) (k : ℕ) (y : Site d) (L : List ℕ) :
    (fun j => (Function.update s.node k (some (y, L)) j).map fun nd =>
        (nd.1, nd.2.map fun n => (jumpDir (κ.1.2 nd.1) n, κ.2 nd.1 (jumpAt (κ.1.2 nd.1) n))))
      = Function.update (fun j => (s.node j).map fun nd =>
          (nd.1, nd.2.map fun n => (jumpDir (κ.1.2 nd.1) n, κ.2 nd.1 (jumpAt (κ.1.2 nd.1) n)))) k
        (some (y, L.map fun n => (jumpDir (κ.1.2 y) n, κ.2 y (jumpAt (κ.1.2 y) n)))) := by
  funext j
  by_cases hj : j = k
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

lemma abit_eq (seed : Bool) (s : ASt d) (k : ℕ) (y : Site d) (B x : Bool) :
    (s.bit y).getD (if seed && decide (k = 0) then false else B)
      = abit seed s k y (if fst seed s k y then B else x) := by
  unfold abit fst
  cases s.bit y <;> cases h : seed && decide (k = 0) <;> simp

/-- The mark and the state of a processed vertex, as the walk writes them. -/
lemma processed (seed : Bool) (κ : KEnv d) (ω' : Marks d) (s : ASt d) (k : ℕ) (y : Site d)
    (c : Site d × Bool) (a b prop : Bool) (hc : ek (tab κ ω') s k = c) (hy : pos s k c.1 = y)
    (hac : (decide (k = 0) || ((src s k).isSome && c.2)) = true)
    (ha : a = (s.bit y).getD (if seed && decide (k = 0) then false else κ.1.1 y))
    (hb : b = gapBit (κ.1.2 y) (s.used y + a.toNat))
    (hp : prop = if (s.bit y).isNone && !(seed && decide (k = 0)) then κ.1.1 y
      else (ω' k).2.2.1) :
    outMark seed (tab κ ω') s k = (c.1, b, prop, c.2) ∧
      next seed s k (c.1, b, prop, c.2)
        = { used := Function.update s.used y (s.used y + a.toNat + (!b).toNat)
            bit := Function.update s.bit y (some b)
            node := Function.update s.node k
              (some (y, (if a then [s.used y] else [])
                ++ (if b then [] else [s.used y + a.toNat]))) } := by
  have hp' : prop = if fst seed s k y then κ.1.1 y else (ω' k).2.2.1 := hp
  have ha' : abit seed s k y prop = a := by
    rw [ha, hp']
    exact (abit_eq seed s k y (κ.1.1 y) ((ω' k).2.2.1)).symm
  constructor
  · show markOf seed (tab κ ω') s k (ek (tab κ ω') s k) = _
    rw [hc]
    unfold markOf
    dsimp only
    rw [hy, hac]
    simp only [Bool.true_and, ite_true]
    have h1 : (if fst seed s k y then (tab κ ω').1.1 y else ((tab κ ω').2 k).2.2.1) = prop :=
      hp'.symm
    rw [h1, ha', hb]
    rfl
  · have hact : act s k (c.1, b, prop, c.2) = true := hac
    unfold next
    rw [ite_eq_left hact]
    dsimp only
    rw [hy, ha']

lemma view_node (κ : KEnv d) (s : ASt d) (mk : Marks d) (k : ℕ) (y : Site d) (a b : Bool)
    (n n' : ℕ) :
    Function.update (view κ s mk).node k
        (some (y, (if a then [(jumpDir (κ.1.2 y) n, κ.2 y (jumpAt (κ.1.2 y) n))] else [])
          ++ (if b then [] else [(jumpDir (κ.1.2 y) n', κ.2 y (jumpAt (κ.1.2 y) n'))])))
      = fun j => (Function.update s.node k
          (some (y, (if a then [n] else []) ++ (if b then [] else [n']))) j).map fun nd =>
          (nd.1, nd.2.map fun n => (jumpDir (κ.1.2 nd.1) n, κ.2 nd.1 (jumpAt (κ.1.2 nd.1) n))) := by
  rw [view_update]
  cases a <;> cases b <;> rfl

/-- A vertex which is not processed leaves the state as it is. -/
lemma skipped (seed : Bool) (s : ASt d) (k : ℕ) (m : Mark d)
    (h : act s k m = false) : next seed s k m = s := by
  unfold next
  rw [h]
  rfl

lemma walk_step (seed : Bool) (κ : KEnv d) (ω' : Marks d) (s : ASt d) (mk : Marks d) (k : ℕ) :
    walkStep seed κ ω' (view κ s mk) k
      = view κ (next seed s k (outMark seed (tab κ ω') s k))
          (Function.update mk k (outMark seed (tab κ ω') s k)) := by
  by_cases hk : k = 0
  · subst hk
    have hsrc : src s 0 = none := ite_eq_left rfl
    obtain ⟨h1, h2⟩ := processed seed κ ω' s 0 0 ((ω' 0).1, (ω' 0).2.2.2) _ _ _
      (by unfold ek; rw [hsrc]; rfl) (by unfold pos; rw [hsrc]) (by simp) rfl rfl rfl
    rw [h1, h2]
    unfold walkStep
    simp only [ite_true, true_or]
    unfold view
    dsimp only
    congr 1
    exact view_node κ s mk 0 0 _ _ _ _
  · -- the vertices without an edge
    have hnone : src s k = none →
        outMark seed (tab κ ω') s k = ω' k ∧ next seed s k (ω' k) = s := by
      intro hsrc
      constructor
      · show markOf seed (tab κ ω') s k (ek (tab κ ω') s k) = _
        unfold ek markOf
        rw [hsrc]
        simp [hk, tab]
      · refine skipped seed s k _ ?_
        unfold act
        rw [hsrc]
        simp [hk]
    cases hn : s.node (parent k) with
    | none =>
      have hsrc : src s k = none := by simp [src, hk, hn]
      obtain ⟨h1, h2⟩ := hnone hsrc
      rw [h1, h2]
      unfold walkStep
      simp [view, hk, hn]
    | some nd =>
      cases hm : nd.2[childNo k]? with
      | none =>
        have hsrc : src s k = none := by simp [src, hk, hn, hm]
        obtain ⟨h1, h2⟩ := hnone hsrc
        rw [h1, h2]
        unfold walkStep
        simp [view, hk, hn, hm]
      | some j =>
        have hsrc : src s k = some (nd.1, j) := by simp [src, hk, hn, hm]
        set e : Site d := jumpDir (κ.1.2 nd.1) j with he
        set keep : Bool := κ.2 nd.1 (jumpAt (κ.1.2 nd.1) j) with hkeep
        have hek : ek (tab κ ω') s k = (e, keep) := by
          unfold ek
          rw [hsrc]
          rfl
        have hinto : ((view κ s mk).node (parent k)).bind
              (fun nd => (nd.2[childNo k]?).map fun x => (nd.1 + x.1, x.1, x.2))
            = some (nd.1 + e, e, keep) := by
          simp [view, hn, hm, he, hkeep]
        cases hc : keep with
        | true =>
          rw [hc] at hek hinto
          obtain ⟨h1, h2⟩ := processed seed κ ω' s k (nd.1 + e) (e, true) _ _ _ hek
            (by unfold pos; rw [hsrc]) (by simp [hsrc]) rfl rfl rfl
          rw [h1, h2]
          unfold walkStep
          simp only [ite_eq_right hk, hinto, or_true, ite_true]
          unfold view
          dsimp only
          congr 1
          exact view_node κ s mk k _ _ _ _ _
        | false =>
          rw [hc] at hek hinto
          have h1 : outMark seed (tab κ ω') s k = (e, (ω' k).2.1, (ω' k).2.2.1, false) := by
            show markOf seed (tab κ ω') s k (ek (tab κ ω') s k) = _
            rw [hek]
            unfold markOf
            simp [hk, tab]
          have h2 : next seed s k (e, (ω' k).2.1, (ω' k).2.2.1, false) = s :=
            skipped seed s k _ (by simp [act, hk])
          rw [h1, h2]
          unfold walkStep
          simp only [ite_eq_right hk, hinto]
          simp [view, hk]

lemma foldl_walk (seed : Bool) (κ : KEnv d) (ω' : Marks d) (n : ℕ) :
    (List.range n).foldl (walkStep seed κ ω')
        ⟨fun _ => 0, fun _ => none, fun _ => none, ω'⟩
      = view κ (st seed (tab κ ω') n)
          (fun j => if j < n then run seed (tab κ ω') j else ω' j) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, ite_false]
    rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, walk_step]
    congr 1
    funext j
    by_cases hj : j = n
    · subst hj
      simp only [Function.update_self, Nat.lt_succ_self, ite_true]
      rfl
    · have : (j < n + 1) = (j < n) := propext (by omega)
      simp only [Function.update_of_ne hj, this]

lemma walkMarks_eq (seed : Bool) (κ : KEnv d) (ω' : Marks d) :
    walkMarks seed κ ω' = run seed (tab κ ω') := by
  funext k
  unfold walkMarks
  rw [foldl_walk]
  simp [view]

/-! ### The indices read by the walk -/

/-- Initial bits, three entries for each jump of each site, four spares for each vertex. -/
abbrev Ix (d : ℕ) := Site d ⊕ (((Site d × ℕ) × Fin 3) ⊕ (ℕ × Fin 4))

def iB (y : Site d) : Ix d := Sum.inl y
def iS (y : Site d) (n : ℕ) (c : Fin 3) : Ix d := Sum.inr (Sum.inl ((y, n), c))
def iP (k : ℕ) (c : Fin 4) : Ix d := Sum.inr (Sum.inr (k, c))

def idx0 (s : ASt d) (k : ℕ) : Ix d :=
  match src s k with
  | some q => iS q.1 q.2 1
  | none => iP k 0

def idx1 (s : ASt d) (k : ℕ) : Ix d :=
  match src s k with
  | some q => iS q.1 q.2 2
  | none => iP k 1

def idx2 (seed : Bool) (s : ASt d) (k : ℕ) (m : Mark d) : Ix d :=
  if act s k m && fst seed s k (pos s k m.1) then iB (pos s k m.1) else iP k 2

def idx3 (seed : Bool) (s : ASt d) (k : ℕ) (m : Mark d) : Ix d :=
  if act s k m then
    iS (pos s k m.1)
      (s.used (pos s k m.1) + (abit seed s k (pos s k m.1) m.2.2.1).toNat) 0
  else iP k 3

def idx (seed : Bool) (s : ASt d) (k : ℕ) (m : Mark d) (c : Fin 4) : Ix d :=
  ![idx0 s k, idx1 s k, idx2 seed s k m, idx3 seed s k m] c

/-- The invariant of the states. -/
structure Inv (s : ASt d) (k : ℕ) : Prop where
  node_lt : ∀ j y L, s.node j = some (y, L) → j < k ∧ L.Nodup ∧ ∀ m ∈ L, m < s.used y
  disj : ∀ j j' y L L', s.node j = some (y, L) → s.node j' = some (y, L') → j ≠ j' →
    ∀ m ∈ L, m ∉ L'

/-- The index has been read before vertex `k`. -/
def Seen (s : ASt d) (k : ℕ) : Ix d → Prop
  | Sum.inl y => s.bit y ≠ none
  | Sum.inr (Sum.inl ((y, g), c)) =>
      if c = 0 then s.bit y ≠ none ∧ g < s.used y + ((s.bit y).getD false).toNat
      else ∃ i < k, i ≠ 0 ∧ src s i = some (y, g)
  | Sum.inr (Sum.inr (i, _)) => i < k

lemma inv_init : Inv (init : ASt d) 0 :=
  ⟨fun j y L h => by simp [init] at h, fun j j' y L L' h => by simp [init] at h⟩

lemma newList (a b : Bool) (n : ℕ) :
    ((if a then [n] else []) ++ (if b then [] else [n + a.toNat])).Nodup ∧
      ∀ x ∈ (if a then [n] else []) ++ (if b then [] else [n + a.toNat]),
        n ≤ x ∧ x < n + a.toNat + (!b).toNat := by
  cases a <;> cases b <;> simp

lemma inv_next (seed : Bool) (s : ASt d) (k : ℕ) (m : Mark d) (hs : Inv s k) :
    Inv (next seed s k m) (k + 1) := by
  unfold next
  split
  case isFalse =>
    exact ⟨fun j y L h => ⟨Nat.lt_succ_of_lt (hs.node_lt j y L h).1, (hs.node_lt j y L h).2⟩,
      hs.disj⟩
  case isTrue =>
    set y := pos s k m.1 with hy
    set a := abit seed s k y m.2.2.1 with ha
    have hL := newList a m.2.1 (s.used y)
    set L₀ := (if a then [s.used y] else []) ++ (if m.2.1 then [] else [s.used y + a.toNat])
      with hL₀
    have hmono : ∀ z, s.used z
        ≤ Function.update s.used y (s.used y + a.toNat + (!m.2.1).toNat) z := by
      intro z
      by_cases hz : z = y
      · subst hz
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hz]
    have hold : ∀ j z L, j ≠ k → Function.update s.node k (some (y, L₀)) j = some (z, L) →
        s.node j = some (z, L) := fun j z L hj h => by
      rwa [Function.update_of_ne hj] at h
    have hnew : ∀ z L, Function.update s.node k (some (y, L₀)) k = some (z, L) →
        z = y ∧ L = L₀ := fun z L h => by
      rw [Function.update_self] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    constructor
    · intro j z L h
      by_cases hj : j = k
      · subst hj
        obtain ⟨hz, hLe⟩ := hnew z L h
        subst hz hLe
        refine ⟨Nat.lt_succ_self _, hL.1, fun x hx => ?_⟩
        show x < Function.update s.used y _ y
        rw [Function.update_self]
        exact (hL.2 x hx).2
      · obtain ⟨h1, h2, h3⟩ := hs.node_lt j z L (hold j z L hj h)
        exact ⟨Nat.lt_succ_of_lt h1, h2, fun x hx => lt_of_lt_of_le (h3 x hx) (hmono z)⟩
    · intro j j' z L L' h h' hjj x hx hx'
      by_cases hj : j = k
      · subst hj
        obtain ⟨hz, hLe⟩ := hnew z L h
        subst hz hLe
        have h'' := hold j' _ _ (Ne.symm hjj) h'
        exact absurd ((hs.node_lt j' _ _ h'').2.2 x hx') (not_lt.2 (hL.2 x hx).1)
      · have h1 := hold j z L hj h
        by_cases hj' : j' = k
        · subst hj'
          obtain ⟨hz, hLe⟩ := hnew z L' h'
          subst hz hLe
          exact absurd ((hs.node_lt j _ _ h1).2.2 x hx) (not_lt.2 (hL.2 x hx').1)
        · exact hs.disj j j' z L L' h1 (hold j' z L' hj' h') hjj x hx hx'

lemma parent_ne {i k : ℕ} (hi : i < k) (_h0 : i ≠ 0) : parent i ≠ k := by
  unfold parent
  omega

lemma src_next (seed : Bool) (s : ASt d) (k : ℕ) (m : Mark d) (i : ℕ) (h : parent i ≠ k) :
    src (next seed s k m) i = src s i := by
  unfold next
  split
  · unfold src
    simp only [Function.update_of_ne h]
  · rfl

lemma seen_next (seed : Bool) (s : ASt d) (k : ℕ) (m : Mark d) (t : Ix d) (ht : Seen s k t) :
    Seen (next seed s k m) (k + 1) t := by
  rcases t with z | ⟨⟨z, g⟩, c⟩ | ⟨i, c⟩
  · change s.bit z ≠ none at ht
    show (next seed s k m).bit z ≠ none
    unfold next
    split
    · show Function.update s.bit (pos s k m.1) (some m.2.1) z ≠ none
      by_cases hz : z = pos s k m.1
      · rw [hz, Function.update_self]; simp
      · rwa [Function.update_of_ne hz]
    · exact ht
  · by_cases hc : c = 0
    · simp only [Seen, ite_eq_left hc] at ht ⊢
      unfold next
      split
      · set y := pos s k m.1 with hy
        dsimp only
        by_cases hz : z = y
        · subst hz
          rw [Function.update_self, Function.update_self]
          refine ⟨by simp, ?_⟩
          obtain ⟨hb, hg⟩ := ht
          obtain ⟨b0, hb0⟩ := Option.ne_none_iff_exists'.1 hb
          have ha : abit seed s k y m.2.2.1 = b0 := by simp [abit, hb0]
          rw [hb0] at hg
          rw [ha]
          simp only [Option.getD_some] at hg ⊢
          have : (!m.2.1).toNat + m.2.1.toNat = 1 := by cases m.2.1 <;> rfl
          omega
        · rw [Function.update_of_ne hz, Function.update_of_ne hz]
          exact ht
      · exact ht
    · simp only [Seen, ite_eq_right hc] at ht ⊢
      obtain ⟨i, hi, h0, h⟩ := ht
      exact ⟨i, Nat.lt_succ_of_lt hi, h0, by rw [src_next _ _ _ _ _ (parent_ne hi h0)]; exact h⟩
  · exact Nat.lt_succ_of_lt ht

lemma seen_new (seed : Bool) (s : ASt d) (k : ℕ) (m : Mark d) (c : Fin 4) :
    Seen (next seed s k m) (k + 1) (idx seed s k m c) := by
  have hsp : ∀ c' : Fin 4, Seen (next seed s k m) (k + 1) (iP k c') := fun c' =>
    Nat.lt_succ_self k
  have hD : ∀ (q : Site d × ℕ) (c' : Fin 3), c' ≠ 0 → src s k = some q →
      Seen (next seed s k m) (k + 1) (iS q.1 q.2 c') := by
    intro q c' hc' hq
    simp only [iS, Seen, ite_eq_right hc']
    have h0 : k ≠ 0 := by
      intro h
      simp [src, h] at hq
    refine ⟨k, Nat.lt_succ_self k, h0, ?_⟩
    rw [src_next _ _ _ _ _ (by unfold parent; omega)]
    exact hq
  have h2 : Seen (next seed s k m) (k + 1) (idx2 seed s k m) := by
    unfold idx2
    split
    · rename_i h
      rw [Bool.and_eq_true] at h
      show (next seed s k m).bit (pos s k m.1) ≠ none
      unfold next
      rw [ite_eq_left h.1]
      dsimp only
      rw [Function.update_self]
      simp
    · exact hsp 2
  have h3 : Seen (next seed s k m) (k + 1) (idx3 seed s k m) := by
    unfold idx3
    split
    · rename_i h
      simp only [iS, Seen, ite_true]
      unfold next
      rw [ite_eq_left h]
      dsimp only
      rw [Function.update_self, Function.update_self]
      refine ⟨by simp, ?_⟩
      simp only [Option.getD_some]
      have : (!m.2.1).toNat + m.2.1.toNat = 1 := by cases m.2.1 <;> rfl
      omega
    · exact hsp 3
  fin_cases c
  · show Seen _ _ (idx0 s k)
    unfold idx0
    split
    · rename_i q hq
      exact hD q 1 (by decide) hq
    · exact hsp 0
  · show Seen _ _ (idx1 s k)
    unfold idx1
    split
    · rename_i q hq
      exact hD q 2 (by decide) hq
    · exact hsp 1
  · exact h2
  · exact h3

lemma not_seen (seed : Bool) (s : ASt d) (k : ℕ) (m : Mark d) (hs : Inv s k) (c : Fin 4) :
    ¬ Seen s k (idx seed s k m c) := by
  have hsp : ∀ c' : Fin 4, ¬ Seen s k (iP k c') := fun c' => lt_irrefl k
  have hD : ∀ (q : Site d × ℕ) (c' : Fin 3), c' ≠ 0 → src s k = some q →
      ¬ Seen s k (iS q.1 q.2 c') := by
    intro q c' hc' hq h
    simp only [iS, Seen, ite_eq_right hc'] at h
    obtain ⟨i, hi, hi0, hsi⟩ := h
    have hk0 : k ≠ 0 := by
      intro h
      simp [src, h] at hq
    have key : ∀ j, j ≠ 0 → src s j = some (q.1, q.2) →
        ∃ L, s.node (parent j) = some (q.1, L) ∧ L[childNo j]? = some q.2 := by
      intro j hj h
      unfold src at h
      rw [ite_eq_right hj, Option.bind_eq_some_iff] at h
      obtain ⟨⟨y, L⟩, h1, h2⟩ := h
      rw [Option.map_eq_some_iff] at h2
      obtain ⟨n, hn, he⟩ := h2
      simp only [Prod.mk.injEq] at he
      obtain ⟨he1, he2⟩ := he
      subst he1 he2
      exact ⟨L, h1, hn⟩
    obtain ⟨L, hL, hLc⟩ := key k hk0 hq
    obtain ⟨L', hL', hLc'⟩ := key i hi0 hsi
    by_cases hp : parent i = parent k
    · rw [hp, hL] at hL'
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hL'
      subst hL'
      have hnd := (hs.node_lt _ _ _ hL).2.1
      have hlt : childNo k < L.length := (List.getElem?_eq_some_iff.1 hLc).1
      have hcn : childNo k = childNo i := (List.Nodup.getElem?_inj hlt hnd).1 (hLc.trans hLc'.symm)
      unfold parent childNo at *
      omega
    · exact hs.disj _ _ _ _ _ hL hL' (Ne.symm hp) q.2 (List.mem_of_getElem? hLc)
        (List.mem_of_getElem? hLc')
  have h2 : ¬ Seen s k (idx2 seed s k m) := by
    unfold idx2
    split
    · rename_i h
      rw [Bool.and_eq_true] at h
      have h' := h.2
      unfold fst at h'
      rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at h'
      exact fun hh => hh h'.1
    · exact hsp 2
  have h3 : ¬ Seen s k (idx3 seed s k m) := by
    unfold idx3
    split
    · simp only [iS, Seen, ite_true]
      rintro ⟨hb, hg⟩
      obtain ⟨b0, hb0⟩ := Option.ne_none_iff_exists'.1 hb
      have ha : abit seed s k (pos s k m.1) m.2.2.1 = b0 := by simp [abit, hb0]
      rw [ha, hb0, Option.getD_some] at hg
      exact lt_irrefl _ hg
    · exact hsp 3
  fin_cases c
  · show ¬ Seen _ _ (idx0 s k)
    unfold idx0
    split
    · rename_i q hq
      exact hD q 1 (by decide) hq
    · exact hsp 0
  · show ¬ Seen _ _ (idx1 s k)
    unfold idx1
    split
    · rename_i q hq
      exact hD q 2 (by decide) hq
    · exact hsp 1
  · exact h2
  · exact h3

lemma idx_inj (seed : Bool) (s : ASt d) (k : ℕ) (m : Mark d) :
    Function.Injective (idx seed s k m) := by
  intro c c' h
  have h0 : idx0 s k = iP k 0 ∨ ∃ y n, idx0 s k = iS y n 1 := by
    unfold idx0
    split
    · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inl rfl
  have h1 : idx1 s k = iP k 1 ∨ ∃ y n, idx1 s k = iS y n 2 := by
    unfold idx1
    split
    · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inl rfl
  have h2 : idx2 seed s k m = iP k 2 ∨ ∃ y, idx2 seed s k m = iB y := by
    unfold idx2
    split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  have h3 : idx3 seed s k m = iP k 3 ∨ ∃ y n, idx3 seed s k m = iS y n 0 := by
    unfold idx3
    split
    · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inl rfl
  fin_cases c <;> fin_cases c' <;> simp only [idx] at h <;>
    first
    | rfl
    | (exfalso
       revert h
       rcases h0 with h0 | ⟨_, _, h0⟩ <;> rcases h1 with h1 | ⟨_, _, h1⟩ <;>
         rcases h2 with h2 | ⟨_, h2⟩ <;> rcases h3 with h3 | ⟨_, _, h3⟩ <;>
         simp [h0, h1, h2, h3, iP, iS, iB])

/-- The walk never reads an index twice. -/
lemma reads_inj (seed : Bool) (m : ℕ → Mark d) (k k' : ℕ) (c c' : Fin 4)
    (h : idx seed (stM seed m k) k (m k) c = idx seed (stM seed m k') k' (m k') c') :
    k = k' ∧ c = c' := by
  have hinv : ∀ n, Inv (stM seed m n) n := by
    intro n
    induction n with
    | zero => exact inv_init
    | succ n ih => exact inv_next seed _ n _ ih
  have key : ∀ (k k' : ℕ) (c c' : Fin 4), k < k' →
      idx seed (stM seed m k) k (m k) c ≠ idx seed (stM seed m k') k' (m k') c' := by
    intro k k' c c' hk h
    have hseen : ∀ n, k + 1 ≤ n → Seen (stM seed m n) n (idx seed (stM seed m k) k (m k) c) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact seen_new seed _ k _ c
      | succ n _ ih => exact seen_next seed _ n _ _ ih
    exact not_seen seed _ k' _ (hinv k') c' (h ▸ hseen k' hk)
  rcases lt_trichotomy k k' with hk | hk | hk
  · exact absurd h (key k k' c c' hk)
  · subst hk
    exact ⟨rfl, idx_inj seed _ _ _ h⟩
  · exact absurd h.symm (key k' k c' c hk)

/-! ### The adaptive reading -/

/-- One mark from four independent ones. -/
def gMark (w : Fin 4 → Mark d) : Mark d := ((w 0).1, (w 3).2.1, (w 2).2.2.1, (w 1).2.2.2)

/-- One triple from three independent marks. -/
def hTriple (w : Fin 3 → Mark d) : Bool × Site d × Bool := ((w 0).2.1, (w 1).1, (w 2).2.2.2)

def assemble (x : ℕ → Mark d) : Marks d := fun k => gMark fun c => x (4 * k + c.val)

def extract (X : Ix d → Mark d) : Tab d :=
  ((fun y => (X (iB y)).2.2.1, fun y n => hTriple fun c => X (iS y n c)),
    fun k => gMark fun c => X (iP k c))

def ext {n : ℕ} (prev : Fin n → Mark d) : ℕ → Mark d :=
  fun j => if h : j < n then prev ⟨j, h⟩ else default

def pick (seed : Bool) (n : ℕ) (prev : Fin n → Mark d) : Ix d :=
  idx seed (stM seed (assemble (ext prev)) (n / 4)) (n / 4) (assemble (ext prev) (n / 4))
    ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The index read at step `4 k + c` depends only on the values read before. -/
lemma pick_eq (seed : Bool) (v : ℕ → Mark d) (k : ℕ) (c : Fin 4) :
    pick seed (4 * k + c.val) (fun i => v i.val)
      = idx seed (stM seed (assemble v) k) k (assemble v k) c := by
  have hq : (4 * k + c.val) / 4 = k := by omega
  have hr : (4 * k + c.val) % 4 = c.val := by omega
  set w := ext (fun i : Fin (4 * k + c.val) => v i.val) with hw
  have hag : ∀ j < 4 * k + c.val, w j = v j := fun j hj => by simp [hw, ext, hj]
  have hs : stM seed (assemble w) k = stM seed (assemble v) k := by
    refine stM_congr seed _ _ k fun j hj => ?_
    unfold assemble
    congr 1
    funext c'
    exact hag _ (by omega)
  have h0 : 0 < c.val → (assemble w k).1 = (assemble v k).1 := fun h => by
    show (w (4 * k + 0)).1 = (v (4 * k + 0)).1
    rw [hag _ (by omega)]
  have h1 : 1 < c.val → (assemble w k).2.2.2 = (assemble v k).2.2.2 := fun h => by
    show (w (4 * k + 1)).2.2.2 = (v (4 * k + 1)).2.2.2
    rw [hag _ (by omega)]
  have h2 : 2 < c.val → (assemble w k).2.2.1 = (assemble v k).2.2.1 := fun h => by
    show (w (4 * k + 2)).2.2.1 = (v (4 * k + 2)).2.2.1
    rw [hag _ (by omega)]
  have : pick seed (4 * k + c.val) (fun i => v i.val)
      = idx seed (stM seed (assemble w) k) k (assemble w k) c := by
    have hc4 : (⟨(4 * k + c.val) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = c := Fin.ext hr
    show idx seed (stM seed (assemble w) ((4 * k + c.val) / 4)) ((4 * k + c.val) / 4)
      (assemble w ((4 * k + c.val) / 4)) ⟨(4 * k + c.val) % 4, Nat.mod_lt _ (by norm_num)⟩ = _
    rw [hc4, hq]
  rw [this, hs]
  obtain ⟨c, hc⟩ := c
  match c, hc with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ =>
    show idx2 seed _ k (assemble w k) = idx2 seed _ k (assemble v k)
    unfold idx2 act
    rw [h0 (by norm_num), h1 (by norm_num)]
  | 3, _ =>
    show idx3 seed _ k (assemble w k) = idx3 seed _ k (assemble v k)
    unfold idx3 act
    rw [h0 (by norm_num), h1 (by norm_num), h2 (by norm_num)]

lemma pick_injective (seed : Bool) (v : ℕ → Mark d) :
    Function.Injective fun n => pick seed n fun i => v i.val := by
  have h : ∀ n, pick seed n (fun i => v i.val)
      = idx seed (stM seed (assemble v) (n / 4)) (n / 4) (assemble v (n / 4))
          ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩ := by
    intro n
    have := pick_eq seed v (n / 4) ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩
    have e : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    rwa [e] at this
  intro a b hab
  simp only [h] at hab
  obtain ⟨h1, h2⟩ := reads_inj seed _ _ _ _ _ hab
  have h3 : a % 4 = b % 4 := congrArg Fin.val h2
  omega

/-- The run on the extracted tables is the assembled adaptive reading. -/
lemma run_extract (seed : Bool) (X : Ix d → Mark d) :
    run seed (extract X) = assemble (adaptRead (pick seed) X) := by
  symm
  refine eq_run seed _ _ fun k => ?_
  set r := adaptRead (pick seed) X with hr
  set s := stM seed (assemble r) k with hs
  set m := assemble r k with hm
  have hread : ∀ c : Fin 4, r (4 * k + c.val) = X (idx seed s k m c) := by
    intro c
    rw [hr, adaptRead_eq, ← hr, pick_eq]
  have e0 : m.1 = (X (idx0 s k)).1 := by
    have h := congrArg (fun w : Mark d => w.1) (hread 0)
    exact h
  have e3 : m.2.2.2 = (X (idx1 s k)).2.2.2 := by
    have h := congrArg (fun w : Mark d => w.2.2.2) (hread 1)
    exact h
  have e2 : m.2.2.1 = (X (idx2 seed s k m)).2.2.1 := by
    have h := congrArg (fun w : Mark d => w.2.2.1) (hread 2)
    exact h
  have e1 : m.2.1 = (X (idx3 seed s k m)).2.1 := by
    have h := congrArg (fun w : Mark d => w.2.1) (hread 3)
    exact h
  have hek : ek (extract X) s k = (m.1, m.2.2.2) := by
    rw [e0, e3]
    unfold ek idx0 idx1
    cases src s k with
    | none => rfl
    | some q => rfl
  have hprop : m.2.2.1 = if act s k m && fst seed s k (pos s k m.1)
      then (extract X).1.1 (pos s k m.1) else ((extract X).2 k).2.2.1 := by
    rw [e2]
    unfold idx2
    split <;> rfl
  have hfresh : m.2.1 = if act s k m
      then ((extract X).1.2 (pos s k m.1)
        (s.used (pos s k m.1) + (abit seed s k (pos s k m.1) m.2.2.1).toNat)).1
      else ((extract X).2 k).2.1 := by
    rw [e1]
    unfold idx3
    split <;> rfl
  unfold outMark
  rw [hek]
  unfold markOf
  dsimp only
  have hac : (decide (k = 0) || ((src s k).isSome && m.2.2.2)) = act s k m := rfl
  rw [hac, ← hprop, ← hfresh]

/-! ### Measurability -/

lemma measurable_comp_countable {α W β : Type*} [MeasurableSpace α] [MeasurableSpace W]
    [MeasurableSpace β] [Countable W] [MeasurableSingletonClass W] {g : α → W}
    (hg : Measurable g) {F : W → α → β} (hF : ∀ w, Measurable (F w)) :
    Measurable fun z => F (g z) z := by
  have h : Measurable fun p : α × W => F p.2 p.1 := measurable_from_prod_countable_left hF
  exact h.comp (measurable_id.prodMk hg)

lemma measurable_outMark (seed : Bool) (s : ASt d) (k : ℕ) :
    Measurable fun T : Tab d => outMark seed T s k := by
  have hsp : Measurable fun T : Tab d => T.2 k := (measurable_pi_apply k).comp measurable_snd
  have htri : ∀ (y : Site d) (n : ℕ), Measurable fun T : Tab d => T.1.2 y n := fun y n =>
    (measurable_pi_apply n).comp ((measurable_pi_apply y).comp
      (measurable_snd.comp measurable_fst))
  have hek : Measurable fun T : Tab d => ek T s k := by
    unfold ek
    cases src s k with
    | none =>
      have h1 : Measurable fun T : Tab d => (T.2 k).1 := measurable_fst.comp hsp
      have h2 : Measurable fun T : Tab d => (T.2 k).2.2.2 :=
        measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hsp))
      exact h1.prodMk h2
    | some q =>
      have h1 : Measurable fun T : Tab d => (T.1.2 q.1 q.2).2.1 :=
        measurable_fst.comp (measurable_snd.comp (htri _ _))
      have h2 : Measurable fun T : Tab d => (T.1.2 q.1 q.2).2.2 :=
        measurable_snd.comp (measurable_snd.comp (htri _ _))
      exact h1.prodMk h2
  unfold outMark
  refine measurable_comp_countable hek (F := fun c T => markOf seed T s k c) fun c => ?_
  unfold markOf
  set y := pos s k c.1 with hy
  set ac := decide (k = 0) || ((src s k).isSome && c.2) with hac
  have hprop : Measurable fun T : Tab d =>
      if ac && fst seed s k y then T.1.1 y else (T.2 k).2.2.1 := by
    split
    · exact (measurable_pi_apply y).comp (measurable_fst.comp measurable_fst)
    · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hsp))
  have hfresh : ∀ pr : Bool, Measurable fun T : Tab d =>
      if ac then (T.1.2 y (s.used y + (abit seed s k y pr).toNat)).1 else (T.2 k).2.1 := by
    intro pr
    split
    · exact measurable_fst.comp (htri _ _)
    · exact measurable_fst.comp (measurable_snd.comp hsp)
  refine measurable_const.prodMk (Measurable.prodMk ?_ (hprop.prodMk measurable_const))
  exact measurable_comp_countable hprop (F := fun pr T =>
    if ac then (T.1.2 y (s.used y + (abit seed s k y pr).toNat)).1 else (T.2 k).2.1) hfresh

lemma measurable_run (seed : Bool) : Measurable (run seed : Tab d → Marks d) := by
  refine measurable_pi_iff.2 fun k => ?_
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hprev : Measurable fun (T : Tab d) (i : Fin k) => run seed T i.val :=
      measurable_pi_iff.2 fun i => ih i.val i.isLt
    have h : (fun T : Tab d => run seed T k)
        = fun T => outMark seed T (stM seed (ext fun i : Fin k => run seed T i.val) k) k := by
      funext T
      show outMark seed T (st seed T k) k = _
      rw [st_eq_stM]
      congr 1
      exact stM_congr seed _ _ k fun j hj => by simp [ext, hj]
    rw [h]
    exact measurable_comp_countable hprev
      (F := fun w T => outMark seed T (stM seed (ext w) k) k)
      fun w => measurable_outMark seed _ k

lemma measurable_tab : Measurable fun z : KEnv d × Marks d => tab z.1 z.2 := by
  have hI : ∀ y : Site d, Measurable fun z : KEnv d × Marks d =>
      fun n => (z.1.1.2 y n, z.1.2 y n) := by
    intro y
    refine measurable_pi_iff.2 fun n => Measurable.prodMk ?_ ?_
    · exact (measurable_pi_apply n).comp ((measurable_pi_apply y).comp
        (measurable_snd.comp (measurable_fst.comp measurable_fst)))
    · exact (measurable_pi_apply n).comp ((measurable_pi_apply y).comp
        (measurable_snd.comp measurable_fst))
  refine Measurable.prodMk (Measurable.prodMk ?_ ?_) measurable_snd
  · exact measurable_fst.comp (measurable_fst.comp measurable_fst)
  · exact measurable_pi_iff.2 fun y => Gap.measurable_out.comp (hI y)

/-! ### The law of the tables -/

/-- Two independent i.i.d. families with one law are one i.i.d. family. -/
lemma sum_elim_law {β J1 J2 : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] :
    ((Measure.infinitePi fun _ : J1 => μ).prod (Measure.infinitePi fun _ : J2 => μ)).map
        (fun z => Sum.elim z.1 z.2)
      = Measure.infinitePi fun _ : J1 ⊕ J2 => μ := by
  classical
  have hm : Measurable fun (z : (J1 → β) × (J2 → β)) => Sum.elim z.1 z.2 := by
    refine measurable_pi_iff.2 fun j => ?_
    cases j with
    | inl j => exact (measurable_pi_apply j).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hset : (fun (z : (J1 → β) × (J2 → β)) => Sum.elim z.1 z.2) ⁻¹' Set.pi (s : Set (J1 ⊕ J2)) t
      = Set.pi (s.toLeft : Set J1) (fun j => t (Sum.inl j))
          ×ˢ Set.pi (s.toRight : Set J2) (fun j => t (Sum.inr j)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, SetLike.mem_coe, Set.mem_prod, Finset.mem_toLeft,
      Finset.mem_toRight]
    constructor
    · intro h
      exact ⟨fun j hj => h _ hj, fun j hj => h _ hj⟩
    · rintro ⟨h1, h2⟩ (j | j) hj
      · exact h1 j hj
      · exact h2 j hj
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hset,
    Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht _),
    Measure.infinitePi_pi _ (fun i _ => ht _)]
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := s), Finset.prod_disjSum]

/-- Blocks of `n` independent copies give independent images. -/
lemma block_law {β γ A : Type*} [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure β)
    [IsProbabilityMeasure μ] {n : ℕ} (g : (Fin n → β) → γ) (hg : Measurable g) (ν : Measure γ)
    (h : (Measure.infinitePi fun _ : Fin n => μ).map g = ν) :
    (Measure.infinitePi fun _ : A × Fin n => μ).map (fun x a => g fun c => x (a, c))
      = Measure.infinitePi fun _ : A => ν := by
  have hc : (Measure.infinitePi fun _ : A × Fin n => μ).map (MeasurableEquiv.curry A (Fin n) β)
      = Measure.infinitePi fun _ : A => Measure.infinitePi fun _ : Fin n => μ :=
    Measure.infinitePi_map_curry (fun _ _ => μ)
  have hG : Measurable fun (x : A → Fin n → β) a => g (x a) :=
    measurable_pi_iff.2 fun a => hg.comp (measurable_pi_apply a)
  have : (fun (x : A × Fin n → β) a => g fun c => x (a, c))
      = (fun (x : A → Fin n → β) a => g (x a)) ∘ MeasurableEquiv.curry A (Fin n) β := rfl
  rw [this, ← Measure.map_map hG (MeasurableEquiv.curry A (Fin n) β).measurable, hc,
    Measure.infinitePi_map_pi _ (fun _ => hg), h]

section Marginals

variable (lam r p : ℝ)

lemma m1 (S : Set (Site d)) : markLaw d lam r p {m | m.1 ∈ S} = stepLaw d S := by
  have : {m : Mark d | m.1 ∈ S} = S ×ˢ Set.univ := by ext; simp
  rw [this, markLaw, Measure.prod_prod, measure_univ, mul_one]

lemma m2 (S : Set Bool) : markLaw d lam r p {m | m.2.1 ∈ S} = coin01 (sOf lam) S := by
  have : {m : Mark d | m.2.1 ∈ S} = Set.univ ×ˢ (S ×ˢ Set.univ) := by ext; simp
  rw [this, markLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one,
    one_mul]

lemma m3 (S : Set Bool) : markLaw d lam r p {m | m.2.2.1 ∈ S} = coin01 r S := by
  have : {m : Mark d | m.2.2.1 ∈ S} = Set.univ ×ˢ (Set.univ ×ˢ (S ×ˢ Set.univ)) := by
    ext; simp
  rw [this, markLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, measure_univ, mul_one, one_mul, one_mul]

lemma m4 (S : Set Bool) : markLaw d lam r p {m | m.2.2.2 ∈ S} = coin01 p S := by
  have : {m : Mark d | m.2.2.2 ∈ S} = Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ S)) := by
    ext; simp
  rw [this, markLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, measure_univ, one_mul, one_mul, one_mul]

lemma h_law : (Measure.infinitePi fun _ : Fin 3 => markLaw d lam r p).map hTriple
    = Gap.tau d lam p := by
  have hm : Measurable (hTriple : (Fin 3 → Mark d) → Bool × Site d × Bool) :=
    measurable_of_countable _
  refine Measure.ext_of_singleton fun q => ?_
  obtain ⟨b, e, k⟩ := q
  set t : Fin 3 → Set (Mark d) :=
    ![{m | m.2.1 ∈ ({b} : Set Bool)}, {m | m.1 ∈ ({e} : Set (Site d))},
      {m | m.2.2.2 ∈ ({k} : Set Bool)}] with ht
  have hset : (hTriple : (Fin 3 → Mark d) → _) ⁻¹' {(b, e, k)}
      = Set.pi ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) t := by
    ext w
    simp [hTriple, ht, Fin.forall_fin_succ, Set.mem_pi]
  have h1 : ({(b, e, k)} : Set (Bool × Site d × Bool)) = {b} ×ˢ ({e} ×ˢ {k}) := by
    simp
  rw [Measure.map_apply hm (measurableSet_singleton _), hset,
    Measure.infinitePi_pi _ (fun i _ => (Set.to_countable _).measurableSet),
    Fin.prod_univ_three, h1, Gap.tau, Measure.prod_prod, Measure.prod_prod]
  simp only [ht, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, m1, m2, m4]
  rw [mul_assoc]

lemma g_law : (Measure.infinitePi fun _ : Fin 4 => markLaw d lam r p).map gMark
    = markLaw d lam r p := by
  have hm : Measurable (gMark : (Fin 4 → Mark d) → Mark d) := measurable_of_countable _
  refine Measure.ext_of_singleton fun q => ?_
  obtain ⟨e, f, pr, k⟩ := q
  set t : Fin 4 → Set (Mark d) :=
    ![{m | m.1 ∈ ({e} : Set (Site d))}, {m | m.2.2.2 ∈ ({k} : Set Bool)},
      {m | m.2.2.1 ∈ ({pr} : Set Bool)}, {m | m.2.1 ∈ ({f} : Set Bool)}] with ht
  have hset : (gMark : (Fin 4 → Mark d) → Mark d) ⁻¹' {(e, f, pr, k)}
      = Set.pi ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) t := by
    ext w
    simp [gMark, ht, Fin.forall_fin_succ, Set.mem_pi]
    tauto
  have h1 : ({(e, f, pr, k)} : Set (Mark d)) = {e} ×ˢ ({f} ×ˢ ({pr} ×ˢ {k})) := by
    simp
  rw [Measure.map_apply hm (measurableSet_singleton _), hset,
    Measure.infinitePi_pi _ (fun i _ => (Set.to_countable _).measurableSet),
    Fin.prod_univ_four, h1]
  conv_rhs => rw [markLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  have e3 : t 3 = {m | m.2.1 ∈ ({f} : Set Bool)} := rfl
  have e2 : t 2 = {m | m.2.2.1 ∈ ({pr} : Set Bool)} := rfl
  have e1 : t 1 = {m | m.2.2.2 ∈ ({k} : Set Bool)} := rfl
  have e0 : t 0 = {m | m.1 ∈ ({e} : Set (Site d))} := rfl
  rw [e0, e1, e2, e3, m1, m2, m3, m4]
  ring

lemma assemble_law : (Measure.infinitePi fun _ : ℕ => markLaw d lam r p).map assemble
    = marksLaw d lam r p := by
  have hf : Function.Injective fun q : ℕ × Fin 4 => 4 * q.1 + q.2.val := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have hb := b.isLt
    have hb' := b'.isLt
    simp only at h
    refine Prod.ext (show a = a' by omega) (Fin.ext (show b.val = b'.val by omega))
  have hR : Measurable fun (x : ℕ → Mark d) (q : ℕ × Fin 4) => x (4 * q.1 + q.2.val) :=
    measurable_pi_iff.2 fun q => measurable_pi_apply _
  have hg : Measurable (gMark : (Fin 4 → Mark d) → Mark d) := measurable_of_countable _
  have hB : Measurable fun (x : ℕ × Fin 4 → Mark d) (a : ℕ) => gMark fun c => x (a, c) :=
    measurable_pi_iff.2 fun a => hg.comp (measurable_pi_iff.2 fun c => measurable_pi_apply _)
  have : (assemble : (ℕ → Mark d) → Marks d)
      = (fun (x : ℕ × Fin 4 → Mark d) a => gMark fun c => x (a, c))
        ∘ fun x q => x (4 * q.1 + q.2.val) := rfl
  rw [this, ← Measure.map_map hB hR,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => markLaw d lam r p) hf,
    block_law (markLaw d lam r p) gMark hg _ (g_law lam r p)]
  rfl

lemma measurable_extract : Measurable (extract : (Ix d → Mark d) → Tab d) := by
  have hg : Measurable (gMark : (Fin 4 → Mark d) → Mark d) := measurable_of_countable _
  have hh : Measurable (hTriple : (Fin 3 → Mark d) → Bool × Site d × Bool) :=
    measurable_of_countable _
  refine Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_
  · exact measurable_pi_iff.2 fun y => (measurable_of_countable
      (fun m : Mark d => m.2.2.1)).comp (measurable_pi_apply _)
  · exact measurable_pi_iff.2 fun y => measurable_pi_iff.2 fun n =>
      hh.comp (measurable_pi_iff.2 fun c => measurable_pi_apply _)
  · exact measurable_pi_iff.2 fun k => hg.comp (measurable_pi_iff.2 fun c => measurable_pi_apply _)

/-- The law of the tables, from the independent marks. -/
lemma extract_law :
    (Measure.infinitePi fun _ : Ix d => markLaw d lam r p).map extract
      = ((Measure.infinitePi fun _ : Site d => coin01 r).prod
          (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => Gap.tau d lam
              p)).prod
        (marksLaw d lam r p) := by
  set μ := markLaw d lam r p with hμ
  have hτ : IsProbabilityMeasure (Gap.tau d lam p) := by
    unfold Gap.tau; infer_instance
  set A := Measure.infinitePi fun _ : Site d => μ with hA
  set B := Measure.infinitePi fun _ : (Site d × ℕ) × Fin 3 => μ with hB
  set C := Measure.infinitePi fun _ : ℕ × Fin 4 => μ with hC
  set Φ : (((Site d → Mark d) × ((Site d × ℕ) × Fin 3 → Mark d)) × (ℕ × Fin 4 → Mark d))
      → Ix d → Mark d := fun z => Sum.elim z.1.1 (Sum.elim z.1.2 z.2) with hΦ
  have hΦm : Measurable Φ := by
    refine measurable_pi_iff.2 fun j => ?_
    rcases j with j | j | j
    · exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
    · exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    · exact (measurable_pi_apply j).comp measurable_snd
  have hsum : (Measure.infinitePi fun _ : Ix d => μ) = ((A.prod B).prod C).map Φ := by
    have h1 := sum_elim_law (J1 := (Site d × ℕ) × Fin 3) (J2 := ℕ × Fin 4) μ
    have h2 := sum_elim_law (J1 := Site d) (J2 := ((Site d × ℕ) × Fin 3) ⊕ (ℕ × Fin 4)) μ
    have hm1 : Measurable fun z : ((Site d × ℕ) × Fin 3 → Mark d) × (ℕ × Fin 4 → Mark d) =>
        Sum.elim z.1 z.2 := by
      refine measurable_pi_iff.2 fun j => ?_
      cases j with
      | inl j => exact (measurable_pi_apply j).comp measurable_fst
      | inr j => exact (measurable_pi_apply j).comp measurable_snd
    have hm2 : Measurable fun z : (Site d → Mark d)
        × ((((Site d × ℕ) × Fin 3) ⊕ (ℕ × Fin 4)) → Mark d) => Sum.elim z.1 z.2 := by
      refine measurable_pi_iff.2 fun j => ?_
      cases j with
      | inl j => exact (measurable_pi_apply j).comp measurable_fst
      | inr j => exact (measurable_pi_apply j).comp measurable_snd
    have h3 : A.prod (Measure.infinitePi fun _ : ((Site d × ℕ) × Fin 3) ⊕ (ℕ × Fin 4) => μ)
        = (A.prod (B.prod C)).map (Prod.map id fun z => Sum.elim z.1 z.2) := by
      rw [← h1, ← Measure.map_prod_map _ _ measurable_id hm1, Measure.map_id]
    rw [← h2, h3, Measure.map_map hm2 (measurable_id.prodMap hm1), ← Measure.prodAssoc_prod,
      Measure.map_map (hm2.comp (measurable_id.prodMap hm1)) MeasurableEquiv.prodAssoc.measurable]
    rfl
  have hE1 : Measurable fun (w : Site d → Mark d) (y : Site d) => (w y).2.2.1 :=
    measurable_pi_iff.2 fun y => (measurable_of_countable
      (fun m : Mark d => m.2.2.1)).comp (measurable_pi_apply y)
  have hh : Measurable (hTriple : (Fin 3 → Mark d) → Bool × Site d × Bool) :=
    measurable_of_countable _
  have hg : Measurable (gMark : (Fin 4 → Mark d) → Mark d) := measurable_of_countable _
  set F2 : ((Site d × ℕ) × Fin 3 → Mark d) → (Site d × ℕ → Bool × Site d × Bool) :=
    fun u a => hTriple fun c => u (a, c) with hF2
  have hF2m : Measurable F2 :=
    measurable_pi_iff.2 fun a => hh.comp (measurable_pi_iff.2 fun c => measurable_pi_apply _)
  set cur := MeasurableEquiv.curry (Site d) ℕ (Bool × Site d × Bool) with hcur
  set E3 : (ℕ × Fin 4 → Mark d) → Marks d := fun v k => gMark fun c => v (k, c) with hE3
  have hE3m : Measurable E3 :=
    measurable_pi_iff.2 fun a => hg.comp (measurable_pi_iff.2 fun c => measurable_pi_apply _)
  have l1 : A.map (fun w y => (w y).2.2.1) = Measure.infinitePi fun _ : Site d => coin01 r := by
    have h : μ.map (fun m : Mark d => m.2.2.1) = coin01 r := by
      refine Measure.ext fun S hS => ?_
      rw [Measure.map_apply (measurable_of_countable _) hS]
      exact m3 lam r p S
    rw [hA, Measure.infinitePi_map_pi _ (fun _ => measurable_of_countable
      (fun m : Mark d => m.2.2.1)), h]
  have l2 : B.map (cur ∘ F2)
      = Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => Gap.tau d lam p := by
    rw [← Measure.map_map cur.measurable hF2m, hB,
      block_law (A := Site d × ℕ) μ hTriple hh _ (h_law lam r p)]
    exact Measure.infinitePi_map_curry (fun _ _ => Gap.tau d lam p)
  have l3 : C.map E3 = marksLaw d lam r p :=
    block_law (A := ℕ) μ gMark hg _ (g_law lam r p)
  have hcomp : extract ∘ Φ = Prod.map (Prod.map (fun w y => (w y).2.2.1) (cur ∘ F2)) E3 := rfl
  rw [hsum, Measure.map_map measurable_extract hΦm, hcomp,
    ← Measure.map_prod_map _ _ (hE1.prodMap (cur.measurable.comp hF2m)) hE3m,
    ← Measure.map_prod_map _ _ hE1 (cur.measurable.comp hF2m), l1, l2, l3]

end Marginals

end WalkLaw

open WalkLaw in
theorem WalkMarkLawStmt_holds : WalkMarkLawStmt := by
  intro hA hG d lam r p seed hd hlam hr hp
  have hmw : Measurable (fun z : KEnv d × Marks d => walkMarks seed z.1 z.2) := by
    have : (fun z : KEnv d × Marks d => walkMarks seed z.1 z.2)
        = run seed ∘ fun z => tab z.1 z.2 := by
      funext z
      exact walkMarks_eq seed z.1 z.2
    rw [this]
    exact (measurable_run seed).comp measurable_tab
  refine ⟨hmw, ?_⟩
  have := Gap.prob_instr (d := d) hd hlam
  have hcr : coin r = coin01 r := by
    unfold coin01
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have hτ : IsProbabilityMeasure (Gap.tau d lam p) := by
    unfold Gap.tau; infer_instance
  set μ := markLaw d lam r p with hμ
  have hmk : IsProbabilityMeasure (marksLaw d lam r p) := by
    unfold marksLaw; infer_instance
  set G : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool) → Site d → ℕ → Bool × Site d × Bool :=
    fun z x n => (gapBit (z.1 x) n, jumpDir (z.1 x) n, z.2 x (jumpAt (z.1 x) n)) with hGdef
  have hGm : Measurable G := by
    have hI : ∀ y : Site d, Measurable fun z : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool) =>
        fun n => (z.1 y n, z.2 y n) := by
      intro y
      refine measurable_pi_iff.2 fun n => Measurable.prodMk ?_ ?_
      · exact (measurable_pi_apply n).comp ((measurable_pi_apply y).comp measurable_fst)
      · exact (measurable_pi_apply n).comp ((measurable_pi_apply y).comp measurable_snd)
    exact measurable_pi_iff.2 fun y => Gap.measurable_out.comp (hI y)
  set A := Measure.infinitePi fun _ : Site d => coin01 r with hAdef
  set P1 := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam
    with hP1
  set P2 := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p with hP2
  set Qτ := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => Gap.tau d lam p
    with hQ
  have hlawG : (P1.prod P2).map G = Qτ := hG d lam p hd hlam hp
  have hK : lawK d lam r p = (A.prod P1).prod P2 := by
    show ((Measure.infinitePi fun _ : Site d => coin r).prod P1).prod P2 = _
    rw [hcr]
  set T0 : KEnv d → (Site d → Bool) × (Site d → ℕ → Bool × Site d × Bool) :=
    fun κ => (κ.1.1, G (κ.1.2, κ.2)) with hT0
  have hT0m : Measurable T0 :=
    (measurable_fst.comp measurable_fst).prodMk
      (hGm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hQ0 : (lawK d lam r p).map T0 = A.prod Qτ := by
    have h1 : (A.prod Qτ) = (A.prod (P1.prod P2)).map (Prod.map id G) := by
      rw [← Measure.map_prod_map _ _ measurable_id hGm, Measure.map_id, hlawG]
    rw [hK, h1, ← Measure.prodAssoc_prod,
      Measure.map_map (measurable_id.prodMap hGm) MeasurableEquiv.prodAssoc.measurable]
    rfl
  have htab : ((lawK d lam r p).prod (marksLaw d lam r p)).map (fun z => tab z.1 z.2)
      = (A.prod Qτ).prod (marksLaw d lam r p) := by
    have : IsProbabilityMeasure (lawK d lam r p) := by rw [hK]; infer_instance
    have h : (fun z : KEnv d × Marks d => tab z.1 z.2) = Prod.map T0 id := rfl
    rw [h, ← Measure.map_prod_map _ _ hT0m measurable_id, hQ0, Measure.map_id]
  have hext : (Measure.infinitePi fun _ : Ix d => μ).map extract
      = (A.prod Qτ).prod (marksLaw d lam r p) := extract_law lam r p
  have hread : (Measure.infinitePi fun _ : Ix d => μ).map (adaptRead (pick seed))
      = Measure.infinitePi fun _ : ℕ => μ :=
    hA (Ix d) (Mark d) μ (pick seed) (pick_injective seed)
  have hcomp : (fun z : KEnv d × Marks d => walkMarks seed z.1 z.2)
      = run seed ∘ fun z => tab z.1 z.2 := by
    funext z
    exact walkMarks_eq seed z.1 z.2
  have hre : run seed ∘ extract = assemble ∘ (adaptRead (pick seed) : (Ix d → Mark d) → ℕ → Mark
      d) := by
    funext X
    exact run_extract seed X
  have hasm : Measurable (assemble : (ℕ → Mark d) → Marks d) :=
    measurable_pi_iff.2 fun k => (measurable_of_countable
      (gMark : (Fin 4 → Mark d) → Mark d)).comp
      (measurable_pi_iff.2 fun c => measurable_pi_apply _)
  rw [hcomp, ← Measure.map_map (measurable_run seed) measurable_tab, htab, ← hext,
    Measure.map_map (measurable_run seed) measurable_extract, hre,
    ← Measure.map_map hasm (measurable_adaptRead_fin (pick seed)), hread]
  exact assemble_law lam r p

end ArwHighDim.Seeded
