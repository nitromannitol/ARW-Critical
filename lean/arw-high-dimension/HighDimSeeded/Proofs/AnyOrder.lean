/-
The exploration in any order against the particle system (AnyOrderStmt).

The stacks are read as gap bits and jump directions (GapLawStmt). Along a strategy every mark of the
exploration is read either at a place of these families, never twice the same place, or from a spare
independent sequence; so the marks have the law `xLaw`. The sites which the exploration has seen are
visited by a legal toppling sequence in which no sleep instruction is ever successful.
-/
import HighDimSeeded.Proofs.GapLaw
import HighDimSeeded.UpperPieces

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded.AnyOrderProof

variable {d : ℕ}

/-! ### The stacks -/

/-- The first instruction index after `t` jumps. -/
noncomputable def st (I : ℕ → Instr d) (t : ℕ) : ℕ := if t = 0 then 0 else jumpAt I (t - 1) + 1

abbrev Jumps (I : ℕ → Instr d) : Prop := {i | I i ≠ none}.Infinite

lemma jumpAt_mem {I : ℕ → Instr d} (h : Jumps I) (t : ℕ) : I (jumpAt I t) ≠ none :=
  Nat.nth_mem_of_infinite (p := fun i => I i ≠ none) h t

lemma st_succ (I : ℕ → Instr d) (t : ℕ) : st I (t + 1) = jumpAt I t + 1 := by simp [st]

lemma st_le {I : ℕ → Instr d} (h : Jumps I) (t : ℕ) : st I t ≤ jumpAt I t := by
  unfold st
  split
  · exact Nat.zero_le _
  · exact Nat.nth_strictMono (p := fun i => I i ≠ none) h (by omega : t - 1 < t)

lemma none_between {I : ℕ → Instr d} (h : Jumps I) {t i : ℕ} (h1 : st I t ≤ i)
    (h2 : i < jumpAt I t) : I i = none := by
  classical
  by_contra hi
  set p : ℕ → Prop := fun i => I i ≠ none with hp
  have hm : StrictMono (Nat.nth p) := Nat.nth_strictMono h
  have e : Nat.nth p (Nat.count p i) = i := Nat.nth_count hi
  have hlt : Nat.count p i < t := hm.lt_iff_lt.1 (by rw [e]; exact h2)
  have ht : t ≠ 0 := by omega
  have hle : Nat.nth p (Nat.count p i) ≤ Nat.nth p (t - 1) := hm.monotone (by omega)
  rw [e] at hle
  unfold st jumpAt at h1
  rw [ite_eq_right ht] at h1
  rw [← hp] at h1
  omega

lemma st_eq_of_gapBit {I : ℕ → Instr d} (h : Jumps I) {t : ℕ} (hg : gapBit I t = false) :
    st I t = jumpAt I t := by
  have hle := st_le h t
  unfold gapBit at hg
  rw [decide_eq_false_iff_not] at hg
  unfold st at hle ⊢
  omega

/-! ### The particle system -/

/-- A state which a legal toppling sequence reaches. -/
def Reach (ω : Env d) (s : Conf (Site d) × (Site d → ℕ)) : Prop := ∃ l, Legal ω l ∧ ArwThreshold.runList ω l = s

lemma reach_init (ω : Env d) : Reach ω (initState ω.1, fun _ => 0) :=
  ⟨[], fun k hk => by simp at hk, rfl⟩

lemma reach_step {ω : Env d} {s : Conf (Site d) × (Site d → ℕ)} (h : Reach ω s) {y : Site d}
    (hy : 0 < actives (s.1 y)) : Reach ω (toppleAt d (stk ω) s y) := by
  obtain ⟨l, hl, rfl⟩ := h
  refine ⟨l ++ [y], fun k hk => ?_, by simp [ArwThreshold.runList, List.foldl_append]⟩
  rcases Nat.lt_or_ge k l.length with h' | h'
  · rw [List.take_append_of_le_length h'.le, List.getElem_append_left h']
    exact hl k h'
  · have hk' : k = l.length := by
      rw [List.length_append, List.length_singleton] at hk
      omega
    subst hk'
    simpa using hy

lemma visited_of_reach {ω : Env d} {s : Conf (Site d) × (Site d → ℕ)} (h : Reach ω s) {z : Site d}
    (hz : 0 < actives (s.1 z)) : z ∈ Visited ω := by
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨l, hl, hz⟩

/-- One particle moves from `y` to `z`. -/
def move (η : Conf (Site d)) (y z : Site d) : Conf (Site d) :=
  let η' := Function.update η y (some (actives (η y) - 1))
  Function.update η' z (arrive (η' z))

lemma dir_of_some (e : Fin d × Bool) (y : Site d) : y + nbr (0 : Site d) e = nbr y e := by
  funext i
  simp only [nbr, Pi.add_apply, Function.update_apply, Pi.zero_apply]
  split
  · rename_i h; subst h; ring
  · simp

lemma ne_add_dir (e : Fin d × Bool) (y : Site d) : y + nbr (0 : Site d) e ≠ y := by
  intro h
  have := congrFun h e.1
  simp only [nbr, Pi.add_apply, Function.update_self, Pi.zero_apply] at this
  split at this <;> omega

lemma jumpDir_ne {I : ℕ → Instr d} (h : Jumps I) (t : ℕ) (y : Site d) : y + jumpDir I t ≠ y := by
  unfold jumpDir
  cases hi : I (jumpAt I t) with
  | none => exact absurd hi (jumpAt_mem h t)
  | some e => exact ne_add_dir e y

/-- Toppling `y` until its jump number `t` is done; no sleep is successful on the way. -/
lemma emit {ω : Env d} (y : Site d) (hI : Jumps (ω.2 y)) (t m : ℕ) (hm1 : 1 ≤ m)
    (s : Conf (Site d) × (Site d → ℕ)) (hs : Reach ω s) (hc : s.2 y = st (ω.2 y) t)
    (hm : s.1 y = some m) (h2 : 2 ≤ m ∨ gapBit (ω.2 y) t = false) :
    ∃ s', Reach ω s' ∧ s'.2 = Function.update s.2 y (st (ω.2 y) (t + 1)) ∧
      s'.1 = move s.1 y (y + jumpDir (ω.2 y) t) := by
  have key : ∀ n c, c + n = jumpAt (ω.2 y) t → st (ω.2 y) t ≤ c →
      (2 ≤ m ∨ c = jumpAt (ω.2 y) t) → ∀ s : Conf (Site d) × (Site d → ℕ), Reach ω s → s.2 y = c →
      s.1 y = some m →
      ∃ s', Reach ω s' ∧ s'.2 = Function.update s.2 y (st (ω.2 y) (t + 1)) ∧
        s'.1 = move s.1 y (y + jumpDir (ω.2 y) t) := by
    intro n
    induction n with
    | zero =>
      intro c hcn _ _ s hs hc hm
      have hcj : c = jumpAt (ω.2 y) t := by omega
      have hact : 0 < actives (s.1 y) := by rw [hm]; exact hm1
      refine ⟨_, reach_step hs hact, ?_, ?_⟩
      · simp [toppleAt, hc, hcj, st_succ]
      · have hj := jumpAt_mem hI t
        cases hi : ω.2 y (jumpAt (ω.2 y) t) with
        | none => exact absurd hi hj
        | some e =>
          have hd : jumpDir (ω.2 y) t = nbr (0 : Site d) e := by simp [jumpDir, hi]
          rw [hd, dir_of_some]
          simp [toppleAt, stk, hc, hcj, hi, useInstr, move]
    | succ n ih =>
      intro c hcn hst h2 s hs hc hm
      have hlt : c < jumpAt (ω.2 y) t := by omega
      have h2m : 2 ≤ m := h2.resolve_right (by omega)
      have hnone := none_between hI hst hlt
      have hact : 0 < actives (s.1 y) := by rw [hm]; exact hm1
      have hsl : sleepTry (some m) = some m := by
        unfold sleepTry
        split
        · rename_i h
          simp only [Option.some.injEq] at h
          omega
        · rfl
      have h1 : (toppleAt d (stk ω) s y).1 = s.1 := by
        simp [toppleAt, stk, hc, hnone, useInstr, hm, hsl]
      have h3 : (toppleAt d (stk ω) s y).2 = Function.update s.2 y (c + 1) := by
        simp [toppleAt, hc]
      obtain ⟨s', hr, hc', hη⟩ := ih (c + 1) (by omega) (by omega) (Or.inl h2m) _
        (reach_step hs hact) (by rw [h3]; simp) (by rw [h1]; exact hm)
      refine ⟨s', hr, ?_, ?_⟩
      · rw [hc', h3, Function.update_idem]
      · rw [hη, h1]
  have hle := st_le hI t
  refine key (jumpAt (ω.2 y) t - st (ω.2 y) t) (st (ω.2 y) t) (by omega) le_rfl ?_ s hs hc hm
  exact h2.imp_right (st_eq_of_gapBit hI)

/-! ### The bookkeeping of the exploration -/

/-- The state of the exploration, the number of arrivals treated at every site and the old bit which
was taken when the site was new. -/
structure Book (d : ℕ) where
  s : XState d
  cnt : Site d → ℕ
  old : Site d → Bool

/-- The site which the choice treats. -/
def site (s : XState d) (i : Option ℕ) : Option (Site d) := i.bind fun i => s.pending[i]?

def binit (d : ℕ) : Book d := ⟨xinit d, fun _ => 0, fun _ => false⟩

def bstep (b : Book d) (i : Option ℕ) (m : XMark d) : Book d :=
  ⟨xstep b.s i m,
    (site b.s i).elim b.cnt fun y => Function.update b.cnt y (b.cnt y + 1),
    (site b.s i).elim b.old fun y =>
      if b.s.bits y = none then Function.update b.old y m.2.2.2 else b.old⟩

def aOf (b : Book d) (y : Site d) (m : XMark d) : Bool := (b.s.bits y).getD m.2.2.2
def oldOf (b : Book d) (y : Site d) (m : XMark d) : Bool :=
  if b.s.bits y = none then m.2.2.2 else b.old y
def gapIx (b : Book d) (y : Site d) (m : XMark d) : ℕ := b.cnt y + (oldOf b y m).toNat
def dirIx (b : Book d) (y : Site d) (m : XMark d) : ℕ := gapIx b y m - (aOf b y m).toNat
/-- The number of jumps used at a site. -/
def used (b : Book d) (y : Site d) : ℕ := b.cnt y + (b.old y).toNat - ((b.s.bits y).getD false).toNat

lemma xstep_none {s : XState d} {i : Option ℕ} (h : site s i = none) (m : XMark d) :
    xstep s i m = s := by
  cases i with
  | none => rfl
  | some i =>
    have : ¬ i < s.pending.length := by simpa [site] using h
    simp [xstep, this]

lemma xstep_some {s : XState d} {i : Option ℕ} {y : Site d} (h : site s i = some y) (m : XMark d) :
    ∃ j : ℕ, ∃ hj : j < s.pending.length, i = some j ∧ s.pending[j] = y ∧
      xstep s i m = ⟨Function.update s.bits y (some m.2.2.1),
        s.pending.eraseIdx j ++
          (if m.2.2.1 && !((s.bits y).getD m.2.2.2) then [] else [y + m.1]) ++
          (if (s.bits y).getD m.2.2.2 && !m.2.2.1 then [y + m.2.1] else [])⟩ := by
  cases i with
  | none => simp [site] at h
  | some j =>
    simp only [site, Option.bind_some, List.getElem?_eq_some_iff] at h
    obtain ⟨hj, rfl⟩ := h
    exact ⟨j, hj, rfl, rfl, by simp [xstep, hj]⟩

/-- What the bookkeeping always satisfies. -/
def Good (b : Book d) : Prop :=
  (∀ y, b.s.bits y = none → b.cnt y = 0 ∧ b.old y = false) ∧
    (∀ y, b.s.bits y = some true → 1 ≤ b.cnt y + (b.old y).toNat)

lemma good_init : Good (binit d) := by
  constructor
  · intro y _; exact ⟨rfl, rfl⟩
  · intro y h
    simp only [binit, xinit, Function.update_apply] at h
    split at h <;> simp at h

/-- One step: the site `y` which is treated. -/
lemma bstep_at {b : Book d} {i : Option ℕ} {y : Site d} (h : site b.s i = some y) (m : XMark d) :
    (bstep b i m).s.bits y = some m.2.2.1 ∧ (bstep b i m).cnt y = b.cnt y + 1 ∧
      (bstep b i m).old y = oldOf b y m := by
  obtain ⟨j, hj, _, _, hx⟩ := xstep_some h m
  refine ⟨by simp [bstep, hx], by simp [bstep, h], ?_⟩
  simp only [bstep, h, Option.elim_some, oldOf]
  split <;> simp

/-- One step: the other sites. -/
lemma bstep_off {b : Book d} {i : Option ℕ} {m : XMark d} {z : Site d} (h : site b.s i ≠ some z) :
    (bstep b i m).s.bits z = b.s.bits z ∧ (bstep b i m).cnt z = b.cnt z ∧
      (bstep b i m).old z = b.old z := by
  cases hs : site b.s i with
  | none => simp [bstep, hs, xstep_none hs]
  | some y =>
    have hzy : z ≠ y := fun e => h (by rw [hs, e])
    obtain ⟨j, hj, _, _, hx⟩ := xstep_some hs m
    refine ⟨by simp [bstep, hx, hzy], by simp [bstep, hs, hzy], ?_⟩
    simp only [bstep, hs, Option.elim_some]
    split <;> simp [hzy]

lemma good_step {b : Book d} (hb : Good b) (i : Option ℕ) (m : XMark d) : Good (bstep b i m) := by
  constructor <;> intro z hz <;> by_cases h : site b.s i = some z
  · rw [(bstep_at h m).1] at hz; simp at hz
  · obtain ⟨e1, e2, e3⟩ := bstep_off (m := m) h
    rw [e1] at hz
    rw [e2, e3]
    exact hb.1 z hz
  · obtain ⟨_, e2, _⟩ := bstep_at h m
    omega
  · obtain ⟨e1, e2, e3⟩ := bstep_off (m := m) h
    rw [e1] at hz
    rw [e2, e3]
    exact hb.2 z hz

lemma aOf_le {b : Book d} (hb : Good b) (y : Site d) (m : XMark d) :
    (aOf b y m).toNat ≤ gapIx b y m := by
  unfold aOf gapIx oldOf
  cases h : b.s.bits y with
  | none => simp
  | some a =>
    simp only [Option.getD_some, reduceCtorEq, ite_false]
    cases a
    · simp
    · exact hb.2 y h

lemma dirIx_eq_used {b : Book d} (hb : Good b) (y : Site d) (m : XMark d) :
    dirIx b y m = used b y := by
  unfold dirIx used aOf gapIx oldOf
  cases h : b.s.bits y with
  | none => simp [(hb.1 y h).1, (hb.1 y h).2]
  | some a => simp

lemma used_step {b : Book d} (hb : Good b) {i : Option ℕ} {y : Site d} (h : site b.s i = some y)
    (m : XMark d) :
    used (bstep b i m) y = dirIx b y m + 1 + (aOf b y m).toNat - m.2.2.1.toNat := by
  obtain ⟨e1, e2, e3⟩ := bstep_at h m
  have hle := aOf_le hb y m
  unfold used
  rw [e1, e2, e3, Option.getD_some]
  unfold dirIx gapIx at *
  omega

lemma used_off {b : Book d} {i : Option ℕ} {m : XMark d} {z : Site d} (h : site b.s i ≠ some z) :
    used (bstep b i m) z = used b z := by
  obtain ⟨e1, e2, e3⟩ := bstep_off (m := m) h
  unfold used
  rw [e1, e2, e3]

lemma used_le_step {b : Book d} (hb : Good b) (i : Option ℕ) (m : XMark d) (z : Site d) :
    used b z ≤ used (bstep b i m) z := by
  by_cases h : site b.s i = some z
  · rw [used_step hb h, dirIx_eq_used hb]
    have : m.2.2.1.toNat ≤ 1 := Bool.toNat_le _
    omega
  · rw [used_off h]

/-! ### The marks along a given word -/

variable (σ : Strategy d)

def bk (w : ℕ → XMark d) : ℕ → Book d
  | 0 => binit d
  | k + 1 => bstep (bk w k) (σ ((List.range k).map w)) (w k)

def sk (w : ℕ → XMark d) (k : ℕ) : Option (Site d) := site (bk σ w k).s (σ ((List.range k).map w))

lemma bk_s (w : ℕ → XMark d) (k : ℕ) : (bk σ w k).s = xrun (xinit d) σ w k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [bk, bstep, xrun, ih]

lemma bk_good (w : ℕ → XMark d) (k : ℕ) : Good (bk σ w k) := by
  induction k with
  | zero => exact good_init
  | succ k ih => exact good_step ih _ _

lemma map_range_congr {w w' : ℕ → XMark d} {k : ℕ} (h : ∀ j < k, w j = w' j) :
    (List.range k).map w = (List.range k).map w' :=
  List.map_congr_left fun j hj => h j (List.mem_range.1 hj)

lemma bk_congr {w w' : ℕ → XMark d} {k : ℕ} (h : ∀ j < k, w j = w' j) : bk σ w k = bk σ w' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h' : ∀ j < k, w j = w' j := fun j hj => h j (by omega)
    simp only [bk]
    rw [ih h', map_range_congr h', h k (by omega)]

/-- What stays true of a site after it has been treated. -/
lemma after (w : ℕ → XMark d) {k k' : ℕ} {y : Site d} (hy : sk σ w k = some y) (h : k < k') :
    (bk σ w k').s.bits y ≠ none ∧ (bk σ w k).cnt y + 1 ≤ (bk σ w k').cnt y ∧
      (bk σ w k').old y = oldOf (bk σ w k) y (w k) ∧
      used (bk σ w (k + 1)) y ≤ used (bk σ w k') y := by
  induction k', h using Nat.le_induction with
  | base =>
    obtain ⟨e1, e2, e3⟩ := bstep_at (b := bk σ w k) hy (w k)
    refine ⟨by simp only [bk, e1]; simp, by simp only [bk, e2]; exact le_rfl,
      by simp only [bk, e3], le_rfl⟩
  | succ n hn ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hu := used_le_step (bk_good σ w n) (σ ((List.range n).map w)) (w n) y
    by_cases hs : site (bk σ w n).s (σ ((List.range n).map w)) = some y
    · obtain ⟨e1, e2, e3⟩ := bstep_at hs (w n)
      refine ⟨by simp only [bk, e1]; simp, by simp only [bk, e2]; omega, ?_, h4.trans hu⟩
      simp only [bk, e3, oldOf, ite_eq_right h1]
      exact h3
    · obtain ⟨e1, e2, e3⟩ := bstep_off (m := w n) hs
      exact ⟨by simp only [bk, e1]; exact h1, by simp only [bk, e2]; exact h2,
        by simp only [bk, e3]; exact h3, h4.trans hu⟩

/-! ### The places which are read -/

def slAt (w : ℕ → XMark d) (k : ℕ) : Option (Site d) :=
  (sk σ w k).bind fun y => if (bk σ w k).s.bits y = none then some y else none
def gapAt (w : ℕ → XMark d) (k : ℕ) : Option (Site d × ℕ) :=
  (sk σ w k).map fun y => (y, gapIx (bk σ w k) y (w k))
def d1At (w : ℕ → XMark d) (k : ℕ) : Option (Site d × ℕ) :=
  (sk σ w k).bind fun y =>
    if aOf (bk σ w k) y (w k) || !(w k).2.2.1 then some (y, dirIx (bk σ w k) y (w k)) else none
def d2At (w : ℕ → XMark d) (k : ℕ) : Option (Site d × ℕ) :=
  (sk σ w k).bind fun y =>
    if aOf (bk σ w k) y (w k) && !(w k).2.2.1 then some (y, dirIx (bk σ w k) y (w k) + 1) else none

lemma slAt_some {w : ℕ → XMark d} {k : ℕ} {y : Site d} (h : slAt σ w k = some y) :
    sk σ w k = some y ∧ (bk σ w k).s.bits y = none := by
  obtain ⟨z, hz, h'⟩ := Option.bind_eq_some_iff.1 h
  split at h'
  · rename_i hb
    cases h'
    exact ⟨hz, hb⟩
  · cases h'

lemma slAt_inj (w : ℕ → XMark d) {k k' : ℕ} {y : Site d} (h : slAt σ w k = some y)
    (h' : slAt σ w k' = some y) : k = k' := by
  obtain ⟨h1, h2⟩ := slAt_some σ h
  obtain ⟨h1', h2'⟩ := slAt_some σ h'
  rcases lt_trichotomy k k' with hk | hk | hk
  · exact absurd h2' (after σ w h1 hk).1
  · exact hk
  · exact absurd h2 (after σ w h1' hk).1

lemma gapAt_lt (w : ℕ → XMark d) {k k' : ℕ} {p p' : Site d × ℕ} (h : gapAt σ w k = some p)
    (h' : gapAt σ w k' = some p') (hk : k < k') (hpp : p.1 = p'.1) : p.2 < p'.2 := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h'
  cases (hpp : y = y')
  obtain ⟨h1, h2, h3, _⟩ := after σ w hy hk
  have : oldOf (bk σ w k') y (w k') = oldOf (bk σ w k) y (w k) := by
    rw [oldOf, ite_eq_right h1, h3]
  simp only [gapIx, this]
  omega

lemma gapAt_inj (w : ℕ → XMark d) {k k' : ℕ} {p : Site d × ℕ} (h : gapAt σ w k = some p)
    (h' : gapAt σ w k' = some p) : k = k' := by
  rcases lt_trichotomy k k' with hk | hk | hk
  · exact absurd (gapAt_lt σ w h h' hk rfl) (lt_irrefl _)
  · exact hk
  · exact absurd (gapAt_lt σ w h' h hk rfl) (lt_irrefl _)

/-- The places of the directions, both kinds together. -/
def dirAt (w : ℕ → XMark d) : ℕ ⊕ ℕ → Option (Site d × ℕ) := Sum.elim (d1At σ w) (d2At σ w)

lemma dirAt_spec (w : ℕ → XMark d) {a : ℕ ⊕ ℕ} {p : Site d × ℕ} (h : dirAt σ w a = some p) :
    sk σ w (a.elim id id) = some p.1 ∧ used (bk σ w (a.elim id id)) p.1 ≤ p.2 ∧
      p.2 < used (bk σ w (a.elim id id + 1)) p.1 ∧
      p.2 = used (bk σ w (a.elim id id)) p.1 + a.elim (fun _ => 0) (fun _ => 1) := by
  rcases a with k | k
  all_goals
    simp only [dirAt, Sum.elim_inl, Sum.elim_inr, d1At, d2At] at h
    obtain ⟨y, hy, h'⟩ := Option.bind_eq_some_iff.1 h
    split at h'
    · rename_i hc
      cases h'
      have hg := bk_good σ w k
      have hu := used_step (b := bk σ w k) hg hy (w k)
      rw [dirIx_eq_used hg] at hu
      have hd := dirIx_eq_used hg y (w k)
      simp only [Sum.elim_inl, Sum.elim_inr, id, bk, hu, hd]
      refine ⟨hy, by omega, ?_, by simp⟩
      revert hc
      cases aOf (bk σ w k) y (w k) <;> cases (w k).2.2.1 <;> simp
    · cases h'

lemma dirAt_lt (w : ℕ → XMark d) {a a' : ℕ ⊕ ℕ} {p p' : Site d × ℕ} (h : dirAt σ w a = some p)
    (h' : dirAt σ w a' = some p') (hk : a.elim id id < a'.elim id id) (hpp : p.1 = p'.1) :
    p.2 < p'.2 := by
  obtain ⟨h1, _, h3, _⟩ := dirAt_spec σ w h
  obtain ⟨_, h2', _, _⟩ := dirAt_spec σ w h'
  have := (after σ w h1 hk).2.2.2
  rw [hpp] at this h3
  omega

lemma dirAt_inj (w : ℕ → XMark d) {a a' : ℕ ⊕ ℕ} {p : Site d × ℕ} (h : dirAt σ w a = some p)
    (h' : dirAt σ w a' = some p) : a = a' := by
  rcases lt_trichotomy (a.elim id id) (a'.elim id id) with hk | hk | hk
  · exact absurd (dirAt_lt σ w h h' hk rfl) (lt_irrefl _)
  · have e := (dirAt_spec σ w h).2.2.2
    have e' := (dirAt_spec σ w h').2.2.2
    rcases a with k | k <;> rcases a' with k' | k' <;> simp only [Sum.elim_inl, Sum.elim_inr, id]
      at hk e e' <;> subst hk <;> first | rfl | omega
  · exact absurd (dirAt_lt σ w h' h hk rfl) (lt_irrefl _)

/-! ### The marks read from the data -/

abbrev Gd (d : ℕ) := Site d → ℕ → Bool × Site d
abbrev Data (d : ℕ) := (Site d → Bool) × Gd d × (ℕ → XMark d)

/-- The mark which is read, given the bookkeeping and the site which is treated. -/
def rd (x : Data d) (k : ℕ) (b : Book d) : Option (Site d) → XMark d
  | none => x.2.2 k
  | some y =>
    let a := (b.s.bits y).getD (x.1 y)
    let j := b.cnt y + (if b.s.bits y = none then x.1 y else b.old y).toNat
    let c := (x.2.1 y j).1
    (if a || !c then (x.2.1 y (j - a.toNat)).2 else (x.2.2 k).1,
      if a && !c then (x.2.1 y (j - a.toNat + 1)).2 else (x.2.2 k).2.1,
      c,
      if b.s.bits y = none then x.1 y else (x.2.2 k).2.2.2)

noncomputable def run (x : Data d) : ℕ → Book d × List (XMark d)
  | 0 => (binit d, [])
  | k + 1 =>
    let m := rd x k (run x k).1 (site (run x k).1.s (σ (run x k).2))
    (bstep (run x k).1 (σ (run x k).2) m, (run x k).2 ++ [m])

noncomputable def marks (x : Data d) (k : ℕ) : XMark d :=
  rd x k (run σ x k).1 (site (run σ x k).1.s (σ (run σ x k).2))

lemma run_eq (x : Data d) (k : ℕ) :
    run σ x k = (bk σ (marks σ x) k, (List.range k).map (marks σ x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : marks σ x k = rd x k (run σ x k).1 (site (run σ x k).1.s (σ (run σ x k).2)) := rfl
    have r : run σ x (k + 1) = (bstep (run σ x k).1 (σ (run σ x k).2) (marks σ x k),
        (run σ x k).2 ++ [marks σ x k]) := rfl
    rw [r, ih]
    simp [bk, List.range_succ]

lemma marks_eq (x : Data d) (k : ℕ) :
    marks σ x k = rd x k (bk σ (marks σ x) k) (sk σ (marks σ x) k) := by
  unfold marks
  rw [run_eq]
  rfl

lemma word_iff (x : Data d) (w : ℕ → XMark d) (K : ℕ) :
    (∀ k < K, marks σ x k = w k) ↔ ∀ k < K, rd x k (bk σ w k) (sk σ w k) = w k := by
  induction K with
  | zero => simp
  | succ K ih =>
    have key : (∀ k < K, marks σ x k = w k) →
        marks σ x K = rd x K (bk σ w K) (sk σ w K) := by
      intro h
      rw [marks_eq]
      unfold sk
      rw [bk_congr σ h, map_range_congr h]
    constructor
    · intro h k hk
      have h' : ∀ k < K, marks σ x k = w k := fun k hk => h k (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact ih.1 h' k hk
      · rw [← key h']; exact h k (by omega)
    · intro h k hk
      have h' : ∀ k < K, marks σ x k = w k := ih.2 fun k hk => h k (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h' k hk
      · rw [key h']; exact h k (by omega)

/-- The mark of the spare sequence which is used in step `k`. -/
def box (w : ℕ → XMark d) (k : ℕ) : Set (XMark d) :=
  (if d1At σ w k = none then {(w k).1} else Set.univ) ×ˢ
    ((if d2At σ w k = none then {(w k).2.1} else Set.univ) ×ˢ
      ((if gapAt σ w k = none then {(w k).2.2.1} else Set.univ) ×ˢ
        (if slAt σ w k = none then {(w k).2.2.2} else Set.univ)))

lemma rd_bool (ob : Option Bool) (xsl o : Bool) (n : ℕ) (g : ℕ → Bool × Site d) (q m : XMark d) :
    ((if ob.getD xsl || !(g (n + (if ob = none then xsl else o).toNat)).1
          then (g (n + (if ob = none then xsl else o).toNat - (ob.getD xsl).toNat)).2 else q.1,
        if ob.getD xsl && !(g (n + (if ob = none then xsl else o).toNat)).1
          then (g (n + (if ob = none then xsl else o).toNat - (ob.getD xsl).toNat + 1)).2
          else q.2.1,
        (g (n + (if ob = none then xsl else o).toNat)).1,
        if ob = none then xsl else q.2.2.2) : XMark d) = m ↔
      (ob = none → xsl = m.2.2.2) ∧
      (g (n + (if ob = none then xsl else o).toNat)).1 = m.2.2.1 ∧
      ((ob.getD xsl || !m.2.2.1) = true →
        (g (n + (if ob = none then xsl else o).toNat - (ob.getD xsl).toNat)).2 = m.1) ∧
      ((ob.getD xsl && !m.2.2.1) = true →
        (g (n + (if ob = none then xsl else o).toNat - (ob.getD xsl).toNat + 1)).2 = m.2.1) ∧
      (¬(ob.getD xsl || !m.2.2.1) = true → q.1 = m.1) ∧
      (¬(ob.getD xsl && !m.2.2.1) = true → q.2.1 = m.2.1) ∧
      (¬ob = none → q.2.2.2 = m.2.2.2) := by
  obtain ⟨m1, m2, m3, m4⟩ := m
  obtain ⟨q1, q2, q3, q4⟩ := q
  simp only [Prod.ext_iff]
  cases ob with
  | none =>
    simp only [Option.getD_none, ite_true]
    by_cases h4 : xsl = m4
    · subst h4
      by_cases h3 : (g (n + xsl.toNat)).1 = m3
      · rw [h3]
        cases xsl <;> cases m3 <;> simp
      · simp [h3]
    · simp [h4]
  | some a =>
    simp only [Option.getD_some, reduceCtorEq, ite_false]
    by_cases h3 : (g (n + o.toNat)).1 = m3
    · rw [h3]
      cases a <;> cases m3 <;> simp
    · simp [h3]

lemma all_ite {α : Type*} (c : Prop) [Decidable c] (P : α) (F : α → Prop) :
    (∀ p, (if c then some P else none) = some p → F p) ↔ (c → F P) := by
  split <;> simp [*]

lemma mem_ite {α β : Type*} (c : Prop) [Decidable c] (P : α) (z q : β) :
    q ∈ (if (if c then some P else none) = none then ({z} : Set β) else Set.univ) ↔
      (¬c → q = z) := by
  split <;> simp [*]

lemma rd_iff (x : Data d) (w : ℕ → XMark d) (k : ℕ) :
    rd x k (bk σ w k) (sk σ w k) = w k ↔
      (∀ y, slAt σ w k = some y → x.1 y = (w k).2.2.2) ∧
      (∀ p, gapAt σ w k = some p → (x.2.1 p.1 p.2).1 = (w k).2.2.1) ∧
      (∀ p, d1At σ w k = some p → (x.2.1 p.1 p.2).2 = (w k).1) ∧
      (∀ p, d2At σ w k = some p → (x.2.1 p.1 p.2).2 = (w k).2.1) ∧
      x.2.2 k ∈ box σ w k := by
  unfold box slAt gapAt d1At d2At
  cases hs : sk σ w k with
  | none =>
    simp [rd, Prod.ext_iff]
  | some y =>
    simp only [Option.bind_some, Option.map_some, all_ite, Set.mem_prod, mem_ite]
    refine (rd_bool ((bk σ w k).s.bits y) (x.1 y) ((bk σ w k).old y) ((bk σ w k).cnt y)
      (x.2.1 y) (x.2.2 k) (w k)).trans ?_
    simp only [Option.some.injEq, forall_eq']
    refine and_congr_right fun h1 => ?_
    have ea : ((bk σ w k).s.bits y).getD (x.1 y) = aOf (bk σ w k) y (w k) := by
      unfold aOf
      cases hb : (bk σ w k).s.bits y with
      | none => exact h1 hb
      | some c => rfl
    have eo : (if (bk σ w k).s.bits y = none then x.1 y else (bk σ w k).old y)
        = oldOf (bk σ w k) y (w k) := by
      unfold oldOf
      split
      · rename_i hb; exact h1 hb
      · rfl
    rw [ea, eo]
    simp only [gapIx, dirIx, reduceCtorEq, ite_false, Set.mem_univ, true_and]

/-! ### Probabilities of finitely many readings -/

section Product

variable {α ι β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]

/-- The set of values which the readings allow at a place. -/
def allow (S : Finset α) (c : α → Option ι) (v : α → β) (i : ι) : Set β :=
  {z | ∀ a ∈ S, c a = some i → z = v a}

lemma measurableSet_allow (S : Finset α) (c : α → Option ι) (v : α → β) (i : ι) :
    MeasurableSet (allow S c v i) := by
  have : allow S c v i = ⋂ a ∈ S, ⋂ (_ : c a = some i), {v a} := by
    ext z; simp [allow]
  rw [this]
  exact S.measurableSet_biInter fun a _ => MeasurableSet.iInter fun _ => measurableSet_singleton _

omit [MeasurableSingletonClass β] in
lemma prod_allow (μ : Measure β) [IsProbabilityMeasure μ] [DecidableEq ι] (S : Finset α)
    (c : α → Option ι) (v : α → β)
    (hc : ∀ a ∈ S, ∀ a' ∈ S, ∀ i, c a = some i → c a' = some i → a = a')
    (U : Finset ι) (hU : ∀ a ∈ S, ∀ i, c a = some i → i ∈ U) :
    ∏ i ∈ U, μ (allow S c v i) = ∏ a ∈ S, if c a = none then 1 else μ {v a} := by
  classical
  set V := S.biUnion fun a => (c a).toFinset with hV
  have hVU : V ⊆ U := by
    intro i hi
    simp only [hV, Finset.mem_biUnion, Option.mem_toFinset] at hi
    obtain ⟨a, ha, h⟩ := hi
    exact hU a ha i h
  rw [← Finset.prod_subset hVU, hV, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun a ha => ?_
    cases h : c a with
    | none => simp
    | some i =>
      have : allow S c v i = {v a} := by
        ext z
        refine ⟨fun hz => hz a ha h, fun hz a' ha' h' => ?_⟩
        rw [hc a' ha' a ha i h' h]
        exact hz
      simp [this]
  · intro a ha a' ha' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi hi'
    exact hne (hc a ha a' ha' i (by simpa using hi) (by simpa using hi'))
  · intro i _ hi
    have : allow S c v i = Set.univ := by
      refine Set.eq_univ_of_forall fun z a ha h => absurd ?_ hi
      exact Finset.mem_biUnion.2 ⟨a, ha, by simp [h]⟩
    rw [this, measure_univ]

lemma pi_reads (μ : Measure β) [IsProbabilityMeasure μ] (S : Finset α) (c : α → Option ι)
    (v : α → β) (hc : ∀ a ∈ S, ∀ a' ∈ S, ∀ i, c a = some i → c a' = some i → a = a') :
    Measure.infinitePi (fun _ : ι => μ) {z | ∀ a ∈ S, ∀ i, c a = some i → z i = v a}
      = ∏ a ∈ S, if c a = none then 1 else μ {v a} := by
  classical
  set U := S.biUnion fun a => (c a).toFinset with hU
  have hmem : ∀ a ∈ S, ∀ i, c a = some i → i ∈ U := fun a ha i h =>
    Finset.mem_biUnion.2 ⟨a, ha, by simp [h]⟩
  have : {z : ι → β | ∀ a ∈ S, ∀ i, c a = some i → z i = v a}
      = Set.pi (U : Set ι) (allow S c v) := by
    ext z
    constructor
    · intro hz i _ a ha h
      exact hz a ha i h
    · intro hz a ha i h
      exact hz i (hmem a ha i h) a ha h
  rw [this, Measure.infinitePi_pi _ fun i _ => measurableSet_allow S c v i]
  exact prod_allow μ S c v hc U hmem

end Product

/-- Gap readings and direction readings of a doubly indexed family of pairs. -/
lemma pipi_reads {α α' β γ : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (μ : Measure β) [IsProbabilityMeasure μ]
    (ν : Measure γ) [IsProbabilityMeasure ν]
    (S : Finset α) (c : α → Option (Site d × ℕ)) (v : α → β)
    (hc : ∀ a ∈ S, ∀ a' ∈ S, ∀ i, c a = some i → c a' = some i → a = a')
    (S' : Finset α') (c' : α' → Option (Site d × ℕ)) (v' : α' → γ)
    (hc' : ∀ a ∈ S', ∀ a' ∈ S', ∀ i, c' a = some i → c' a' = some i → a = a') :
    Measure.infinitePi (fun _ : Site d => Measure.infinitePi fun _ : ℕ => μ.prod ν)
      {g | (∀ a ∈ S, ∀ p, c a = some p → (g p.1 p.2).1 = v a) ∧
        (∀ a ∈ S', ∀ p, c' a = some p → (g p.1 p.2).2 = v' a)}
      = (∏ a ∈ S, if c a = none then 1 else μ {v a}) *
        ∏ a ∈ S', if c' a = none then 1 else ν {v' a} := by
  classical
  set U := (S.biUnion fun a => (c a).toFinset) ∪ (S'.biUnion fun a => (c' a).toFinset) with hU
  have hmem : ∀ a ∈ S, ∀ i, c a = some i → i ∈ U := fun a ha i h =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, ha, by simp [h]⟩)
  have hmem' : ∀ a ∈ S', ∀ i, c' a = some i → i ∈ U := fun a ha i h =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha, by simp [h]⟩)
  set T : Site d × ℕ → Set (β × γ) := fun i => allow S c v i ×ˢ allow S' c' v' i with hT
  have hTm : ∀ i, MeasurableSet (T i) := fun i =>
    (measurableSet_allow S c v i).prod (measurableSet_allow S' c' v' i)
  have hset : (MeasurableEquiv.curry (Site d) ℕ (β × γ)) ⁻¹'
      {g | (∀ a ∈ S, ∀ p, c a = some p → (g p.1 p.2).1 = v a) ∧
        (∀ a ∈ S', ∀ p, c' a = some p → (g p.1 p.2).2 = v' a)} = Set.pi (U : Set (Site d × ℕ)) T := by
    ext z
    constructor
    · intro hz i _
      exact ⟨fun a ha h => hz.1 a ha i h, fun a ha h => hz.2 a ha i h⟩
    · intro hz
      exact ⟨fun a ha i h => (hz i (hmem a ha i h)).1 a ha h,
        fun a ha i h => (hz i (hmem' a ha i h)).2 a ha h⟩
  rw [← Measure.infinitePi_map_curry (fun (_ : Site d) (_ : ℕ) => μ.prod ν),
    MeasurableEquiv.map_apply, hset, Measure.infinitePi_pi _ fun i _ => hTm i]
  simp only [hT, Measure.prod_prod]
  rw [Finset.prod_mul_distrib, prod_allow μ S c v hc U hmem, prod_allow ν S' c' v' hc' U hmem']

/-! ### The law of the marks -/

noncomputable abbrev mu (d : ℕ) (lam r : ℝ) : Measure (XMark d) :=
  (stepLaw d).prod ((stepLaw d).prod ((coin01 (sOf lam)).prod (coin01 r)))

noncomputable def slLaw (d : ℕ) (r : ℝ) : Measure (Site d → Bool) :=
  Measure.infinitePi fun _ : Site d => coin01 r

noncomputable def gdLaw (d : ℕ) (lam : ℝ) : Measure (Gd d) :=
  Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ =>
    (coin01 (sOf lam)).prod (stepLaw d)

noncomputable def dataLaw (d : ℕ) (lam r : ℝ) : Measure (Data d) :=
  (slLaw d r).prod ((gdLaw d lam).prod (xLaw d lam r))

instance (r : ℝ) : IsProbabilityMeasure (slLaw d r) := by unfold slLaw; infer_instance
instance (lam : ℝ) : IsProbabilityMeasure (gdLaw d lam) := by unfold gdLaw; infer_instance
instance (lam r : ℝ) : IsProbabilityMeasure (xLaw d lam r) := by unfold xLaw; infer_instance
instance (lam r : ℝ) : IsProbabilityMeasure (dataLaw d lam r) := by unfold dataLaw; infer_instance

/-- The data on which the first `K` marks are those of `w`, as a product set. -/
lemma word_set (w : ℕ → XMark d) (K : ℕ) :
    {x : Data d | ∀ k < K, marks σ x k = w k} =
      {sl | ∀ k ∈ Finset.range K, ∀ y, slAt σ w k = some y → sl y = (w k).2.2.2} ×ˢ
        ({g : Gd d | (∀ k ∈ Finset.range K, ∀ p, gapAt σ w k = some p → (g p.1 p.2).1 = (w k).2.2.1) ∧
          (∀ a ∈ (Finset.range K).disjSum (Finset.range K), ∀ p, dirAt σ w a = some p →
            (g p.1 p.2).2 = a.elim (fun k => (w k).1) (fun k => (w k).2.1))} ×ˢ
          Set.pi (Finset.range K : Set ℕ) (box σ w)) := by
  ext x
  simp only [Set.mem_ofPred_eq, word_iff, rd_iff, Set.mem_prod, Set.mem_pi, SetLike.mem_coe,
    Finset.mem_range]
  constructor
  · intro h
    refine ⟨fun k hk => (h k hk).1, ⟨fun k hk => (h k hk).2.1, ?_⟩, fun k hk => (h k hk).2.2.2.2⟩
    rintro (k | k) ha p hp
    · exact (h k (by simpa using ha)).2.2.1 p hp
    · exact (h k (by simpa using ha)).2.2.2.1 p hp
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩ k hk
    exact ⟨h1 k hk, h2 k hk, fun p hp => h3 (.inl k) (by simpa using hk) p hp,
      fun p hp => h3 (.inr k) (by simpa using hk) p hp, h4 k hk⟩

lemma measurableSet_reads {ι β : Type*} [Countable ι] [MeasurableSpace β]
    [MeasurableSingletonClass β] (c : ℕ → Option ι) (v : ℕ → β) (K : ℕ) :
    MeasurableSet {z : ι → β | ∀ k ∈ Finset.range K, ∀ i, c k = some i → z i = v k} := by
  simp only [Set.ofPred_forall]
  exact (Finset.range K).measurableSet_biInter fun k _ => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => measurable_pi_apply i (measurableSet_singleton _)

lemma measurableSet_word (w : ℕ → XMark d) (K : ℕ) :
    MeasurableSet {x : Data d | ∀ k < K, marks σ x k = w k} := by
  rw [word_set]
  refine (measurableSet_reads _ _ _).prod (MeasurableSet.prod ?_ ?_)
  · have h2 : ∀ p : Site d × ℕ, Measurable fun g : Gd d => g p.1 p.2 := fun p =>
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    refine MeasurableSet.inter ?_ ?_
    · show MeasurableSet {g : Gd d | ∀ k ∈ Finset.range K, ∀ p, gapAt σ w k = some p →
        (g p.1 p.2).1 = (w k).2.2.1}
      simp only [Set.ofPred_forall]
      exact (Finset.range K).measurableSet_biInter fun k _ => MeasurableSet.iInter fun p =>
        MeasurableSet.iInter fun _ => (measurable_fst.comp (h2 p)) (measurableSet_singleton _)
    · show MeasurableSet {g : Gd d | ∀ a ∈ (Finset.range K).disjSum (Finset.range K), ∀ p,
        dirAt σ w a = some p → (g p.1 p.2).2 = a.elim (fun k => (w k).1) (fun k => (w k).2.1)}
      simp only [Set.ofPred_forall]
      exact Finset.measurableSet_biInter _ fun a _ => MeasurableSet.iInter fun p =>
        MeasurableSet.iInter fun _ => (measurable_snd.comp (h2 p)) (measurableSet_singleton _)
  · refine MeasurableSet.pi (Finset.range K).countable_toSet fun k _ => ?_
    unfold box
    refine MeasurableSet.prod ?_ (MeasurableSet.prod ?_ (MeasurableSet.prod ?_ ?_)) <;>
      split <;> first | exact MeasurableSet.univ | exact measurableSet_singleton _

lemma word_prob (lam r : ℝ) (w : ℕ → XMark d) (K : ℕ) :
    dataLaw d lam r {x | ∀ k < K, marks σ x k = w k}
      = ∏ k ∈ Finset.range K, mu d lam r {w k} := by
  have hsl : slLaw d r {sl | ∀ k ∈ Finset.range K, ∀ y, slAt σ w k = some y → sl y = (w k).2.2.2}
      = ∏ k ∈ Finset.range K, if slAt σ w k = none then 1 else coin01 r {(w k).2.2.2} :=
    pi_reads (coin01 r) _ _ _ fun a _ a' _ i h h' => slAt_inj σ w h h'
  have hgd := pipi_reads (d := d) (coin01 (sOf lam)) (stepLaw d)
    (Finset.range K) (gapAt σ w) (fun k => (w k).2.2.1)
    (fun a _ a' _ i h h' => gapAt_inj σ w h h')
    ((Finset.range K).disjSum (Finset.range K)) (dirAt σ w)
    (fun a => a.elim (fun k => (w k).1) (fun k => (w k).2.1))
    (fun a _ a' _ i h h' => dirAt_inj σ w h h')
  have hsp : xLaw d lam r (Set.pi (Finset.range K : Set ℕ) (box σ w))
      = ∏ k ∈ Finset.range K, mu d lam r (box σ w k) := by
    refine Measure.infinitePi_pi _ fun k _ => ?_
    unfold box
    refine MeasurableSet.prod ?_ (MeasurableSet.prod ?_ (MeasurableSet.prod ?_ ?_)) <;>
      split <;> first | exact MeasurableSet.univ | exact measurableSet_singleton _
  unfold dataLaw
  rw [word_set, Measure.prod_prod, Measure.prod_prod, hsl, gdLaw, hgd, hsp,
    Finset.prod_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, dirAt, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hw : ({w k} : Set (XMark d))
      = {(w k).1} ×ˢ ({(w k).2.1} ×ˢ ({(w k).2.2.1} ×ˢ {(w k).2.2.2})) := by
    simp only [Set.singleton_prod_singleton, Prod.mk.eta]
  rw [hw]
  unfold box
  simp only [mu, Measure.prod_prod]
  by_cases h1 : d1At σ w k = none <;> by_cases h2 : d2At σ w k = none <;>
    by_cases h3 : gapAt σ w k = none <;> by_cases h4 : slAt σ w k = none <;>
    simp only [h1, h2, h3, h4, ite_true, ite_false, measure_univ, one_mul, mul_one] <;> ring

lemma measurable_marks : Measurable fun x : Data d => marks σ x := by
  classical
  refine Measurable.of_eval fun k => measurable_to_countable' fun m => ?_
  have : (fun x : Data d => marks σ x k) ⁻¹' {m}
      = ⋃ (v : Fin (k + 1) → XMark d) (_ : v (Fin.last k) = m),
        {x | ∀ j < k + 1, marks σ x j = (if h : j < k + 1 then v ⟨j, h⟩ else m)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
    constructor
    · intro h
      refine ⟨fun i => marks σ x i, h, fun j hj => ?_⟩
      rw [dite_eq_left hj]
    · rintro ⟨v, hv, h⟩
      have := h k (by omega)
      rw [dite_eq_left (by omega)] at this
      rw [this]
      exact hv
  rw [this]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ =>
    measurableSet_word σ (fun j => if h : j < k + 1 then v ⟨j, h⟩ else m) (k + 1)

lemma marks_law (lam r : ℝ) : (dataLaw d lam r).map (marks σ) = xLaw d lam r := by
  have hm : Measurable (marks σ) := measurable_marks σ
  have hR : ∀ N : ℕ, Measurable fun (w : ℕ → XMark d) (i : Fin N) => w i := fun N =>
    Measurable.of_eval fun i => measurable_pi_apply _
  have key : ∀ N : ℕ, ((dataLaw d lam r).map (marks σ)).map (fun w (i : Fin N) => w i)
      = (xLaw d lam r).map (fun w (i : Fin N) => w i) := by
    intro N
    refine Measure.ext_of_singleton fun v => ?_
    set w : ℕ → XMark d := fun j => if h : j < N then v ⟨j, h⟩ else (0, 0, false, false) with hw
    have hpre : (fun (z : ℕ → XMark d) (i : Fin N) => z i) ⁻¹' {v} = {z | ∀ k < N, z k = w k} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff, hw]
      constructor
      · intro h k hk
        rw [dite_eq_left hk]
        exact h ⟨k, hk⟩
      · intro h i
        have := h i i.2
        rwa [dite_eq_left i.2] at this
    have hpi : {z : ℕ → XMark d | ∀ k < N, z k = w k}
        = Set.pi (Finset.range N : Set ℕ) fun k => {w k} := by
      ext z
      simp
    have hms : MeasurableSet {z : ℕ → XMark d | ∀ k < N, z k = w k} := by
      rw [hpi]
      exact MeasurableSet.pi (Finset.range N).countable_toSet fun k _ => measurableSet_singleton _
    rw [Measure.map_apply (hR N) (measurableSet_singleton _),
      Measure.map_apply (hR N) (measurableSet_singleton _), hpre, Measure.map_apply hm hms]
    have h1 : marks σ ⁻¹' {z : ℕ → XMark d | ∀ k < N, z k = w k}
        = {x : Data d | ∀ k < N, marks σ x k = w k} := rfl
    rw [h1, word_prob, hpi]
    unfold xLaw
    exact (Measure.infinitePi_pi _ fun k _ => measurableSet_singleton _).symm
  unfold xLaw at key ⊢
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.range N :=
    ⟨s.sup id + 1, fun i hi =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  set T : Set (Fin N → XMark d) := {v | ∀ i : Fin N, (i : ℕ) ∈ s → v i ∈ t i} with hT
  have hTm : MeasurableSet T := by
    simp only [hT, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurable_pi_apply i (ht _)
  have hpre : Set.pi (s : Set ℕ) t = (fun (w : ℕ → XMark d) (i : Fin N) => w i) ⁻¹' T := by
    ext z
    simp only [Set.mem_pi, SetLike.mem_coe, Set.mem_preimage, hT, Set.mem_ofPred_eq]
    exact ⟨fun h i hi => h i hi, fun h i hi => h ⟨i, Finset.mem_range.1 (hN hi)⟩ hi⟩
  rw [hpre, ← Measure.map_apply (hR N) hTm, key N, Measure.map_apply (hR N) hTm, ← hpre]
  exact Measure.infinitePi_pi _ fun i _ => ht i

/-! ### The exploration is followed by a legal sequence -/

/-- The number of particles which the exploration gives to a site. -/
def conf (ob : Option Bool) (sl : Bool) (p : ℕ) : Option ℕ :=
  match ob with
  | some a => some (p + a.toNat)
  | none => if p = 0 then (if sl then none else some 0) else some (p + sl.toNat)

lemma arrive_conf (ob : Option Bool) (sl : Bool) (p : ℕ) :
    arrive (conf ob sl p) = conf ob sl (p + 1) := by
  cases ob with
  | some a => simp [conf, arrive]; omega
  | none =>
    cases p with
    | zero => cases sl <;> simp [conf, arrive]
    | succ p => simp [conf, arrive]; omega

/-- The real state which belongs to a bookkeeping state. -/
def Sim (ω : Env d) (b : Book d) (s : Conf (Site d) × (Site d → ℕ)) : Prop :=
  ∀ z, s.2 z = st (ω.2 z) (used b z) ∧
    s.1 z = conf (b.s.bits z) (ω.1 z) (b.s.pending.count z)

/-- What a sequence of emissions from `y` does. -/
def sends (η : Conf (Site d)) (y : Site d) (es : List (Site d)) : Conf (Site d) := es.foldl (fun η z => move η y z) η

lemma sends_at {η : Conf (Site d)} {y : Site d} {es : List (Site d)} (h : ∀ z ∈ es, z ≠ y) {m : ℕ}
    (hm : η y = some m) : sends η y es y = some (m - es.length) := by
  induction es generalizing η m with
  | nil => simpa [sends] using hm
  | cons z es ih =>
    have hz : z ≠ y := h z (by simp)
    have h1 : move η y z y = some (m - 1) := by
      simp [move, Function.update_of_ne hz.symm, hm, actives]
    have := ih (fun z hz => h z (by simp [hz])) h1
    simp only [sends, List.foldl_cons] at this ⊢
    rw [this, List.length_cons, Nat.sub_sub, Nat.add_comm]

lemma sends_off {y z : Site d} (hzy : z ≠ y) {es : List (Site d)} (h : ∀ u ∈ es, u ≠ y)
    {ob : Option Bool} {sl : Bool} :
    ∀ {η : Conf (Site d)} {p : ℕ}, η z = conf ob sl p → sends η y es z = conf ob sl (p + es.count z) := by
  induction es with
  | nil => intro η p hp; simpa [sends] using hp
  | cons u es ih =>
    intro η p hp
    have hu : u ≠ y := h u (by simp)
    have h1 : move η y u z = conf ob sl (p + if u = z then 1 else 0) := by
      by_cases huz : u = z
      · subst huz
        simp [move, Function.update_of_ne hzy, hp, arrive_conf]
      · simp [move, Function.update_of_ne (Ne.symm huz), Function.update_of_ne hzy, huz, hp]
    have := ih (fun u hu => h u (by simp [hu])) h1
    simp only [sends, List.foldl_cons] at this ⊢
    rw [this, List.count_cons]
    simp only [beq_iff_eq]
    rw [Nat.add_assoc, Nat.add_comm (es.count z)]

/-- One step of the exploration is followed by the particle system. -/
lemma sim_step {ω : Env d} (hI : ∀ z, Jumps (ω.2 z)) {b : Book d} (hb : Good b)
    {i : Option ℕ} {y : Site d} (hy : site b.s i = some y) (m : XMark d)
    (hsl : b.s.bits y = none → m.2.2.2 = ω.1 y)
    (hgap : m.2.2.1 = gapBit (ω.2 y) (gapIx b y m))
    (h1 : aOf b y m = true ∨ m.2.2.1 = false → m.1 = jumpDir (ω.2 y) (dirIx b y m))
    (h2 : aOf b y m = true ∧ m.2.2.1 = false → m.2.1 = jumpDir (ω.2 y) (dirIx b y m + 1))
    {s : Conf (Site d) × (Site d → ℕ)} (hs : Reach ω s) (hsim : Sim ω b s) :
    ∃ s', Reach ω s' ∧ Sim ω (bstep b i m) s' := by
  obtain ⟨j, hj, _, hjy, hx⟩ := xstep_some hy m
  set a := aOf b y m with ha
  set t := dirIx b y m with ht
  set es : List (Site d) := (if m.2.2.1 && !a then [] else [y + m.1]) ++
    (if a && !m.2.2.1 then [y + m.2.1] else []) with hes
  have hle := aOf_le hb y m
  rw [← ha] at hle
  have htg : t + a.toNat = gapIx b y m := by
    rw [ht]; unfold dirIx; rw [← ha]; omega
  have hcnt : ∀ z, b.s.pending.count z = (b.s.pending.eraseIdx j).count z
      + if y = z then 1 else 0 := by
    intro z
    have := (List.getElem_cons_eraseIdx_perm hj).count_eq z
    rw [List.count_cons, hjy] at this
    simpa [beq_iff_eq] using this.symm
  set p := b.s.pending.count y with hp
  have hp1 : 1 ≤ p := by
    have := hcnt y
    simp at this
    omega
  have hηy : s.1 y = some (p + a.toNat) := by
    rw [(hsim y).2, ha]
    unfold aOf
    cases hb' : b.s.bits y with
    | some c => simp [conf, ← hp]
    | none =>
      simp only [conf, ← hp, Option.getD_none, hsl hb']
      rw [ite_eq_right (by omega)]
  have htu : used b y = t := (dirIx_eq_used hb y m).symm
  have hcy : s.2 y = st (ω.2 y) t := by rw [(hsim y).1, htu]
  have hdirs : (es = [] ∧ a = false ∧ m.2.2.1 = true) ∨
      (es = [y + jumpDir (ω.2 y) t] ∧ (a = false ∧ m.2.2.1 = false ∨ a = true ∧ m.2.2.1 = true)) ∨
      (es = [y + jumpDir (ω.2 y) t, y + jumpDir (ω.2 y) (t + 1)] ∧ a = true ∧ m.2.2.1 = false) := by
    cases ha' : a <;> cases hc : m.2.2.1
    · have e1 := h1 (Or.inr hc)
      exact Or.inr (Or.inl ⟨by simp [hes, ha', hc, e1], Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨by simp [hes, ha', hc], rfl, rfl⟩
    · have e1 := h1 (Or.inl ha')
      have e2 := h2 ⟨ha', hc⟩
      exact Or.inr (Or.inr ⟨by simp [hes, ha', hc, e1, e2], rfl, rfl⟩)
    · have e1 := h1 (Or.inl ha')
      exact Or.inr (Or.inl ⟨by simp [hes, ha', hc, e1], Or.inr ⟨rfl, rfl⟩⟩)
  have hlen : es.length + m.2.2.1.toNat = 1 + a.toNat := by
    rcases hdirs with ⟨e, h, h'⟩ | ⟨e, ⟨h, h'⟩ | ⟨h, h'⟩⟩ | ⟨e, h, h'⟩ <;> simp [e, h, h']
  have hne : ∀ u ∈ es, u ≠ y := by
    intro u hu
    rcases hdirs with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hu <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    · subst hu; exact jumpDir_ne (hI y) _ _
    · rcases hu with rfl | rfl <;> exact jumpDir_ne (hI y) _ _
  have hrun : ∃ s', Reach ω s' ∧ s'.2 = Function.update s.2 y (st (ω.2 y) (t + es.length)) ∧
      s'.1 = sends s.1 y es := by
    rcases hdirs with ⟨e, _⟩ | ⟨e, hcase⟩ | ⟨e, ha', hc⟩
    · refine ⟨s, hs, ?_, by simp [e, sends]⟩
      rw [e, List.length_nil, Nat.add_zero, ← hcy, Function.update_eq_self]
    · have hcond : 2 ≤ p + a.toNat ∨ gapBit (ω.2 y) t = false := by
        rcases hcase with ⟨h, h'⟩ | ⟨h, _⟩
        · refine Or.inr ?_
          rw [h] at htg
          simp at htg
          rw [htg, ← hgap, h']
        · exact Or.inl (by rw [h]; simp; omega)
      obtain ⟨s', hr, hc', hη⟩ := emit y (hI y) t _ (by omega) s hs hcy hηy hcond
      exact ⟨s', hr, by rw [e]; exact hc', by rw [e]; exact hη⟩
    · have hcond : 2 ≤ p + a.toNat := by rw [ha']; simp; omega
      obtain ⟨s1, hr1, hc1, hη1⟩ := emit y (hI y) t _ (by omega) s hs hcy hηy (Or.inl hcond)
      have hne0 : y + jumpDir (ω.2 y) t ≠ y := jumpDir_ne (hI y) _ _
      have hy1 : s1.1 y = some (p + a.toNat - 1) := by
        rw [hη1]
        have := sends_at (η := s.1) (y := y) (es := [y + jumpDir (ω.2 y) t])
          (fun u hu => by simp at hu; subst hu; exact hne0) hηy
        simpa [sends] using this
      have hgj : gapBit (ω.2 y) (t + 1) = false := by
        rw [ha'] at htg
        simp at htg
        rw [htg, ← hgap, hc]
      obtain ⟨s2, hr2, hc2, hη2⟩ := emit y (hI y) (t + 1) _ (by omega) s1 hr1
        (by rw [hc1]; simp) hy1 (Or.inr hgj)
      refine ⟨s2, hr2, ?_, ?_⟩
      · rw [hc2, hc1, Function.update_idem, e]
        rfl
      · rw [hη2, hη1, e]
        rfl
  obtain ⟨s', hr, hc', hη⟩ := hrun
  have hpend : (bstep b i m).s.pending = b.s.pending.eraseIdx j ++ es := by
    simp only [bstep, hx, hes, ha, aOf, List.append_assoc]
  refine ⟨s', hr, fun z => ?_⟩
  by_cases hzy : z = y
  · subst hzy
    have hat := bstep_at hy m
    have hu' := used_step hb hy m
    rw [← ha, ← ht] at hu'
    have hc1 : m.2.2.1.toNat ≤ 1 := Bool.toNat_le _
    constructor
    · rw [hc', Function.update_self, hu']
      congr 1
      omega
    · rw [hη, sends_at hne hηy, hat.1, hpend, List.count_append,
        List.count_eq_zero_of_not_mem (fun h => hne _ h rfl)]
      have := hcnt z
      rw [ite_eq_left rfl, ← hp] at this
      simp only [conf, Option.some.injEq]
      omega
  · have hoff : site b.s i ≠ some z := by
      rw [hy]; simpa using Ne.symm hzy
    constructor
    · rw [hc', Function.update_of_ne hzy, (hsim z).1, used_off hoff]
    · rw [hη, sends_off hzy hne (hsim z).2, (bstep_off hoff).1, hpend, List.count_append]
      have := hcnt z
      rw [ite_eq_right (Ne.symm hzy), Nat.add_zero] at this
      rw [this]
      simp only [hes, List.count_append]

/-- The data of an environment. -/
noncomputable def gstacks (I : Site d → ℕ → Instr d) : Gd d :=
  fun x n => (gapBit (I x) n, jumpDir (I x) n)

lemma follow {ω : Env d} (hI : ∀ z, Jumps (ω.2 z)) (sp : ℕ → XMark d) (k : ℕ) :
    let w := marks σ (ω.1, gstacks ω.2, sp)
    (∃ s, Reach ω s ∧ Sim ω (bk σ w k) s) ∧ xvisited (bk σ w k).s ⊆ Visited ω := by
  intro w
  induction k with
  | zero =>
    have hsim : Sim ω (bk σ w 0) (initState ω.1, fun _ => 0) := by
      intro z
      constructor
      · have : used (binit d) z = 0 := by
          simp only [used, binit, xinit, Function.update_apply]
          split <;> simp
        simp [bk, this, st]
      · by_cases hz : z = 0
        · subst hz
          simp [bk, binit, xinit, initState, conf]
        · simp [bk, binit, xinit, initState, conf, hz, Ne.symm hz]
    refine ⟨⟨_, reach_init ω, hsim⟩, fun z hz => ?_⟩
    have hz0 : z = 0 := by
      simp only [xvisited, bk, binit, xinit, Set.mem_ofPred_eq, Function.update_apply,
        List.mem_singleton] at hz
      rcases hz with hz | hz
      · by_contra h
        simp [h] at hz
      · exact hz
    refine visited_of_reach (reach_init ω) ?_
    simp [hz0, initState, actives]
  | succ k ih =>
    obtain ⟨⟨s, hs, hsim⟩, hvis⟩ := ih
    cases hy : sk σ w k with
    | none =>
      have hy' : site (bk σ w k).s (σ ((List.range k).map w)) = none := hy
      have e : bk σ w (k + 1) = bk σ w k := by
        simp only [bk, bstep, hy', Option.elim_none, xstep_none hy']
      rw [e]
      exact ⟨⟨s, hs, hsim⟩, hvis⟩
    | some y =>
      have hm : w k = rd (ω.1, gstacks ω.2, sp) k (bk σ w k) (some y) := by
        rw [← hy]
        exact marks_eq σ _ k
      have hword : ∀ j < k + 1, marks σ (ω.1, gstacks ω.2, sp) j = w j := fun _ _ => rfl
      have hread := (rd_iff σ (ω.1, gstacks ω.2, sp) w k).1
        ((word_iff σ _ w (k + 1)).1 hword k (by omega))
      obtain ⟨r1, r2, r3, r4, _⟩ := hread
      have hstep := sim_step (i := σ ((List.range k).map w)) hI (bk_good σ w k) hy (w k)
        (fun hn => (r1 y (by simp [slAt, hy, hn])).symm)
        ((r2 (y, gapIx (bk σ w k) y (w k)) (by simp [gapAt, hy])).symm)
        (fun h => by
          have hc : (aOf (bk σ w k) y (w k) || !(w k).2.2.1) = true := by
            rcases h with h | h <;> rw [h] <;> simp
          exact (r3 (y, dirIx (bk σ w k) y (w k)) (by unfold d1At; rw [hy]; exact ite_eq_left hc)).symm)
        (fun h => by
          have hc : (aOf (bk σ w k) y (w k) && !(w k).2.2.1) = true := by rw [h.1, h.2]; rfl
          exact (r4 (y, dirIx (bk σ w k) y (w k) + 1) (by unfold d2At; rw [hy]; exact ite_eq_left hc)).symm)
        hs hsim
      obtain ⟨s', hr', hsim'⟩ := hstep
      have hsim'' : Sim ω (bk σ w (k + 1)) s' := hsim'
      refine ⟨⟨s', hr', hsim''⟩, fun z hz => ?_⟩
      have hyv : y ∈ xvisited (bk σ w k).s := by
        obtain ⟨j, hj, _, hjy, _⟩ := xstep_some (s := (bk σ w k).s) hy (w k)
        exact Or.inr (hjy ▸ List.getElem_mem hj)
      by_cases hzy : z = y
      · exact hzy ▸ hvis hyv
      have hoff : site (bk σ w k).s (σ ((List.range k).map w)) ≠ some z := by
        rw [show site (bk σ w k).s (σ ((List.range k).map w)) = some y from hy]
        simpa using Ne.symm hzy
      rcases hz with hz | hz
      · refine hvis (Or.inl ?_)
        rwa [show (bk σ w (k + 1)).s.bits z = (bk σ w k).s.bits z from (bstep_off hoff).1] at hz
      · refine visited_of_reach hr' ?_
        rw [(hsim'' z).2]
        have hp : 0 < (bk σ w (k + 1)).s.pending.count z := List.count_pos_iff.2 hz
        cases (bk σ w (k + 1)).s.bits z with
        | some c => simp only [conf, actives, Option.getD_some]; omega
        | none =>
          simp only [conf]
          rw [ite_eq_right (by omega)]
          simp only [actives, Option.getD_some]
          omega

/-! ### The laws -/

lemma sOf_mem {lam : ℝ} (h : 0 < lam) : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sOf
  exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩

lemma coin01_eq {p : ℝ} (h : p ∈ Set.Icc (0 : ℝ) 1) : coin01 p = coin p := by
  unfold coin01
  rw [min_eq_left h.2, max_eq_right h.1]

lemma instr_prob (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (instrLaw d lam) := by
  constructor
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold instrLaw
  simp only [Measure.coe_add, Pi.add_apply, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  field_simp
  ring

lemma msI (S : Set (Instr d)) : MeasurableSet S := trivial

lemma instr_none (lam : ℝ) : instrLaw d lam {none} = ENNReal.ofReal (lam / (1 + lam)) := by
  unfold instrLaw
  simp [Measure.dirac_apply' _ (msI {(none : Instr d)})]

lemma ae_jumps (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ I ∂(Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam),
      ∀ x, Jumps (I x) := by
  have := instr_prob hd hlam
  have h1 : ∀ᵐ J ∂(Measure.infinitePi fun _ : ℕ => instrLaw d lam), Jumps J := by
    have h0 : ∀ N : ℕ, ∀ᵐ J ∂(Measure.infinitePi fun _ : ℕ => instrLaw d lam),
        ∃ i, N ≤ i ∧ J i ≠ none := by
      intro N
      rw [ae_iff]
      have hle : ∀ n : ℕ, (Measure.infinitePi fun _ : ℕ => instrLaw d lam)
          {J | ¬∃ i, N ≤ i ∧ J i ≠ none} ≤ ENNReal.ofReal (lam / (1 + lam)) ^ n := by
        intro n
        have hsub : {J : ℕ → Instr d | ¬∃ i, N ≤ i ∧ J i ≠ none}
            ⊆ Set.pi (Finset.Ico N (N + n) : Set ℕ) fun _ => {none} := by
          intro J hJ i hi
          simp only [Finset.coe_Ico, Set.mem_Ico] at hi
          by_contra h
          exact hJ ⟨i, hi.1, h⟩
        refine (measure_mono hsub).trans ?_
        rw [Measure.infinitePi_pi _ fun _ _ => msI _]
        simp [instr_none]
      have hlt : ENNReal.ofReal (lam / (1 + lam)) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ((div_lt_one (by linarith)).2 (by linarith))
      exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle)
        zero_le
    filter_upwards [ae_all_iff.2 h0] with J hJ
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨i, hi, h⟩ := hJ (N + 1)
    exact ⟨i, h, by omega⟩
  refine ae_all_iff.2 fun x => ?_
  have hmp := measurePreserving_eval_infinitePi
    (fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam) x
  exact hmp.quasiMeasurePreserving.ae h1

/-- A measurable form of `jumpAt`. -/
lemma ae_jumpAt (n : ℕ) : ∃ J : (ℕ → Instr d) → ℕ, Measurable J ∧
    ∀ I, Jumps I → J I = jumpAt I n := by
  classical
  have hc : ∀ k, Measurable fun I : ℕ → Instr d => Nat.count (fun i => I i ≠ none) k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Nat.count_succ]
      refine ih.add (Measurable.ite ?_ measurable_const measurable_const)
      exact (measurable_pi_apply (X := fun _ : ℕ => Instr d) k) (msI {a : Instr d | a ≠ none})
  set P : (ℕ → Instr d) → ℕ → Prop := fun I k =>
    I k ≠ none ∧ Nat.count (fun i => I i ≠ none) k = n with hP
  have hPm : ∀ k, MeasurableSet {I | P I k} := fun k =>
    ((measurable_pi_apply (X := fun _ : ℕ => Instr d) k) (msI {a : Instr d | a ≠ none})).inter
      (hc k (measurableSet_singleton n))
  set Q : (ℕ → Instr d) → ℕ → Prop := fun I k => P I k ∨ ¬∃ j, P I j with hQ
  have hex : ∀ I, ∃ k, Q I k := by
    intro I
    by_cases h : ∃ j, P I j
    · obtain ⟨j, hj⟩ := h; exact ⟨j, Or.inl hj⟩
    · exact ⟨0, Or.inr h⟩
  have hQm : ∀ k, MeasurableSet {I | Q I k} := by
    intro k
    have : {I | Q I k} = {I | P I k} ∪ (⋃ j, {I | P I j})ᶜ := by
      ext I; simp [hQ]
    rw [this]
    exact (hPm k).union (MeasurableSet.iUnion hPm).compl
  refine ⟨fun I => Nat.find (hex I), measurable_find hex hQm, fun I hI => ?_⟩
  have hj : P I (jumpAt I n) :=
    ⟨jumpAt_mem hI n, Nat.count_nth_of_infinite (p := fun i => I i ≠ none) hI n⟩
  have hf : P I (Nat.find (hex I)) :=
    (Nat.find_spec (hex I)).resolve_right fun h => h ⟨_, hj⟩
  have := Nat.nth_count (p := fun i => I i ≠ none) hf.1
  rw [hf.2] at this
  exact this.symm

lemma stacks_law (h : GapLawStmt) (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) :
    AEMeasurable gstacks (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ =>
        instrLaw d lam) ∧
      (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam).map
        gstacks = gdLaw d lam := by
  have := instr_prob hd hlam
  set P := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam
    with hP
  set Rt := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 0 with hRt
  choose J hJm hJ using fun n => ae_jumpAt (d := d) n
  have hae := ae_jumps (d := d) hd hlam
  rw [← hP] at hae
  have hIx : ∀ x : Site d, Measurable fun I : Site d → ℕ → Instr d => I x :=
    fun x => measurable_pi_apply x
  have hat : ∀ x n, Measurable fun I : Site d → ℕ → Instr d => I x (J n (I x)) := by
    intro x n
    have h2 : Measurable fun q : (ℕ → Instr d) × ℕ => q.1 q.2 :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply k
    exact h2.comp ((hIx x).prodMk ((hJm n).comp (hIx x)))
  -- a measurable form of `stacks`
  set g : (Site d → ℕ → Instr d) → Gd d := fun I x n =>
    (decide ((if n = 0 then 0 else J (n - 1) (I x) + 1) < J n (I x)),
      (fun e : Instr d => e.elim 0 fun e => nbr (0 : Site d) e) (I x (J n (I x)))) with hg
  have hgm : Measurable g := by
    refine Measurable.of_eval fun x => Measurable.of_eval fun n => ?_
    refine Measurable.prodMk ?_ ((show Measurable fun e : Instr d =>
      e.elim (0 : Site d) fun e => nbr (0 : Site d) e from fun _ _ => msI _).comp (hat x n))
    have h2 : Measurable fun q : ℕ × ℕ => decide (q.1 < q.2) := measurable_of_countable _
    have h3 : Measurable fun I : Site d → ℕ → Instr d =>
        (if n = 0 then 0 else J (n - 1) (I x) + 1) := by
      split
      · exact measurable_const
      · exact ((hJm _).comp (hIx x)).add_const 1
    exact h2.comp (h3.prodMk ((hJm n).comp (hIx x)))
  have hsg : gstacks =ᵐ[P] g := by
    filter_upwards [hae] with I hI
    funext x n
    have e1 : J n (I x) = jumpAt (I x) n := hJ n _ (hI x)
    have e2 : J (n - 1) (I x) = jumpAt (I x) (n - 1) := hJ (n - 1) _ (hI x)
    simp only [gstacks, hg, e1, e2, gapBit, jumpDir]
    cases I x (jumpAt (I x) n) <;> rfl
  have hsm : AEMeasurable gstacks P := ⟨g, hgm, hsg⟩
  refine ⟨hsm, ?_⟩
  -- the law, from the law of the gap bits, directions and retention bits
  set F : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool) → Site d → ℕ → Bool × Site d × Bool :=
    fun z x n => (gapBit (z.1 x) n, jumpDir (z.1 x) n, z.2 x (jumpAt (z.1 x) n)) with hF
  have hlaw : (P.prod Rt).map F = Measure.infinitePi fun _ : Site d =>
      Measure.infinitePi fun _ : ℕ => (coin01 (sOf lam)).prod ((stepLaw d).prod (coin01 0)) :=
    h d lam 0 hd hlam ⟨le_rfl, zero_le_one⟩
  have hFm : AEMeasurable F (P.prod Rt) := by
    have hfst : ∀ᵐ z ∂(P.prod Rt), ∀ x, Jumps (z.1 x) :=
      Measure.quasiMeasurePreserving_fst.ae hae
    refine ⟨fun z x n => ((g z.1 x n).1, (g z.1 x n).2, z.2 x (J n (z.1 x))), ?_, ?_⟩
    · refine Measurable.of_eval fun x => Measurable.of_eval fun n => ?_
      have hgx : Measurable fun z : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool) => g z.1 x n :=
        (measurable_pi_apply n).comp ((measurable_pi_apply x).comp (hgm.comp measurable_fst))
      have h2 : Measurable fun q : (ℕ → Bool) × ℕ => q.1 q.2 :=
        measurable_from_prod_countable_left fun k => measurable_pi_apply k
      have hq : Measurable fun z : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool) =>
          ((z.2 x, J n (z.1 x)) : (ℕ → Bool) × ℕ) :=
        ((measurable_pi_apply x).comp measurable_snd).prodMk
          ((hJm n).comp ((hIx x).comp measurable_fst))
      have h3 : Measurable fun z : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool) =>
          z.2 x (J n (z.1 x)) := h2.comp hq
      exact hgx.fst.prodMk (hgx.snd.prodMk h3)
    · have hsg' : ∀ᵐ z ∂(P.prod Rt), gstacks z.1 = g z.1 :=
        Measure.quasiMeasurePreserving_fst.ae hsg
      filter_upwards [hfst, hsg'] with z hz hz'
      funext x n
      have e : J n (z.1 x) = jumpAt (z.1 x) n := hJ n _ (hz x)
      simp only [hF, ← hz', gstacks, e]
  set proj : (Site d → ℕ → Bool × Site d × Bool) → Gd d :=
    fun v x n => ((v x n).1, (v x n).2.1) with hproj
  have hprojm : Measurable proj :=
    Measurable.of_eval fun x => Measurable.of_eval fun n => by
      have : Measurable fun v : Site d → ℕ → Bool × Site d × Bool => v x n :=
        (measurable_pi_apply n).comp (measurable_pi_apply x)
      exact this.fst.prodMk this.snd.fst
  have h1 : (P.prod Rt).map (proj ∘ F) = gdLaw d lam := by
    rw [← AEMeasurable.map_map_of_aemeasurable hprojm.aemeasurable hFm, hlaw]
    have hq : Measurable fun q : Bool × Site d × Bool => (q.1, q.2.1) :=
      measurable_fst.prodMk measurable_snd.fst
    have hinner : (Measure.infinitePi fun _ : ℕ =>
          (coin01 (sOf lam)).prod ((stepLaw d).prod (coin01 0))).map
          (fun u n => ((u n).1, (u n).2.1))
        = Measure.infinitePi fun _ : ℕ => (coin01 (sOf lam)).prod (stepLaw d) := by
      rw [Measure.infinitePi_map_pi (fun _ : ℕ =>
        (coin01 (sOf lam)).prod ((stepLaw d).prod (coin01 0)))
        (f := fun _ q => (q.1, q.2.1)) fun _ => hq]
      have e : ((coin01 (sOf lam)).prod ((stepLaw d).prod (coin01 0))).map
          (fun q => (q.1, q.2.1)) = (coin01 (sOf lam)).prod (stepLaw d) := by
        have := Measure.map_prod_map (coin01 (sOf lam)) ((stepLaw d).prod (coin01 0))
          (f := id) (g := Prod.fst) measurable_id measurable_fst
        rw [Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul] at this
        exact this.symm
      rw [e]
    have hum : Measurable fun (u : ℕ → Bool × Site d × Bool) (n : ℕ) => ((u n).1, (u n).2.1) :=
      Measurable.of_eval fun n => hq.comp (measurable_pi_apply n)
    rw [hproj, Measure.infinitePi_map_pi (fun _ : Site d => Measure.infinitePi fun _ : ℕ =>
        (coin01 (sOf lam)).prod ((stepLaw d).prod (coin01 0)))
      (f := fun _ u n => ((u n).1, (u n).2.1)) fun _ => hum, hinner]
    rfl
  have h2 : proj ∘ F = gstacks ∘ Prod.fst := rfl
  have h3 : (P.prod Rt).map Prod.fst = P := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [h2, ← AEMeasurable.map_map_of_aemeasurable (by rw [h3]; exact hsm)
    measurable_fst.aemeasurable, h3] at h1
  exact h1

/-! ### The theorem -/

lemma measurableSet_first (k : ℕ) (Q : XState d → Prop) :
    MeasurableSet {w : ℕ → XMark d | Q (xrun (xinit d) σ w k)} := by
  have hR : Measurable fun (w : ℕ → XMark d) (i : Fin k) => w i :=
    Measurable.of_eval fun i => measurable_pi_apply _
  set f : (Fin k → XMark d) → ℕ → XMark d :=
    fun v j => if h : j < k then v ⟨j, h⟩ else (0, 0, false, false) with hf
  have : {w : ℕ → XMark d | Q (xrun (xinit d) σ w k)}
      = (fun (w : ℕ → XMark d) (i : Fin k) => w i) ⁻¹' {v | Q (xrun (xinit d) σ (f v) k)} := by
    ext w
    have e : xrun (xinit d) σ w k = xrun (xinit d) σ (f fun i => w i) k := by
      rw [← bk_s, ← bk_s, bk_congr σ (w' := f fun i => w i) (k := k)]
      intro j hj
      simp [hf, hj]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, e]
  rw [this]
  exact hR (Set.to_countable _).measurableSet

/-- The exploration in any order, from the law of the gap bits and the directions. -/
theorem anyOrder_of_gapLaw (h : GapLawStmt) : AnyOrderStmt := by
  intro d lam r σ hd hlam hr
  have := instr_prob hd hlam
  have hcoin : IsProbabilityMeasure (coin r) := coin01_eq hr ▸ inferInstance
  set P := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam
    with hP
  have hlaw : ArwThreshold.law d lam r = (slLaw d r).prod P := by
    unfold ArwThreshold.law slLaw
    rw [coin01_eq hr]
  have hlawp : IsProbabilityMeasure (ArwThreshold.law d lam r) := by rw [hlaw]; infer_instance
  obtain ⟨hsm, hsl⟩ := stacks_law h hd hlam
  rw [← hP] at hsm hsl
  set X := xLaw d lam r with hX
  set Θ : Env d × (ℕ → XMark d) → Data d := fun q => (q.1.1, gstacks q.1.2, q.2) with hΘ
  have hΘ' : AEMeasurable Θ ((ArwThreshold.law d lam r).prod X) ∧
      ((ArwThreshold.law d lam r).prod X).map Θ = dataLaw d lam r := by
    set g := hsm.mk gstacks with hg
    have hgm : Measurable g := hsm.measurable_mk
    have hge : gstacks =ᵐ[P] g := hsm.ae_eq_mk
    set Θ' : Env d × (ℕ → XMark d) → Data d := fun q => (q.1.1, g q.1.2, q.2) with hΘ'
    have hm : Measurable Θ' := (measurable_fst.comp measurable_fst).prodMk
      ((hgm.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have hae : Θ =ᵐ[(ArwThreshold.law d lam r).prod X] Θ' := by
      have h1 : ∀ᵐ ω ∂(ArwThreshold.law d lam r), gstacks ω.2 = g ω.2 := by
        rw [hlaw]
        exact Measure.quasiMeasurePreserving_snd.ae hge
      have h2 : ∀ᵐ q ∂((ArwThreshold.law d lam r).prod X), gstacks q.1.2 = g q.1.2 :=
        Measure.quasiMeasurePreserving_fst.ae h1
      filter_upwards [h2] with q hq
      simp only [hΘ, hΘ', hq]
    refine ⟨⟨Θ', hm, hae⟩, ?_⟩
    rw [Measure.map_congr hae]
    have h1 : MeasurePreserving g P (gdLaw d lam) :=
      ⟨hgm, by rw [← Measure.map_congr hge]; exact hsl⟩
    have h2 : MeasurePreserving (Prod.map g (id : (ℕ → XMark d) → _)) (P.prod X)
        ((gdLaw d lam).prod X) := h1.prod (MeasurePreserving.id X)
    have h3 := (MeasurePreserving.id (slLaw d r)).prod h2
    have h4 := h3.comp (measurePreserving_prodAssoc (slLaw d r) P X)
    rw [hlaw]
    exact h4.map_eq
  have hΨm : AEMeasurable (fun q => marks σ (Θ q)) ((ArwThreshold.law d lam r).prod X) :=
    (measurable_marks σ).comp_aemeasurable hΘ'.1
  have hΨ : ((ArwThreshold.law d lam r).prod X).map (fun q => marks σ (Θ q)) = X := by
    have e : (fun q => marks σ (Θ q)) = marks σ ∘ Θ := rfl
    rw [e, ← AEMeasurable.map_map_of_aemeasurable (measurable_marks σ).aemeasurable hΘ'.1,
      hΘ'.2, marks_law]
  have hjumps : ∀ᵐ q ∂((ArwThreshold.law d lam r).prod X), ∀ x, Jumps (q.1.2 x) := by
    have h1 : ∀ᵐ ω ∂(ArwThreshold.law d lam r), ∀ x, Jumps (ω.2 x) := by
      rw [hlaw]
      have := ae_jumps (d := d) hd hlam
      rw [← hP] at this
      exact Measure.quasiMeasurePreserving_snd.ae this
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have main : ∀ (A : Set (ℕ → XMark d)) (B : Set (Env d)), MeasurableSet A →
      (∀ ω : Env d, (∀ x, Jumps (ω.2 x)) → ∀ sp, marks σ (ω.1, gstacks ω.2, sp) ∈ A → ω ∈ B) →
      X.real A ≤ (ArwThreshold.law d lam r).real B := by
    intro A B hA hAB
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have h1 : X A = ((ArwThreshold.law d lam r).prod X) ((fun q => marks σ (Θ q)) ⁻¹' A) := by
      conv_lhs => rw [← hΨ]
      rw [Measure.map_apply_of_aemeasurable hΨm hA]
    rw [h1]
    refine (measure_mono_ae (t := B ×ˢ Set.univ) ?_).trans ?_
    · filter_upwards [hjumps] with q hq hA'
      exact ⟨hAB q.1 hq q.2 hA', Set.mem_univ _⟩
    · rw [Measure.prod_prod, measure_univ, mul_one]
  have hsub : ∀ ω : Env d, (∀ x, Jumps (ω.2 x)) → ∀ sp k,
      (xvisited (xrun (xinit d) σ (marks σ (ω.1, gstacks ω.2, sp)) k)).encard ≤ R ω := by
    intro ω hω sp k
    rw [← bk_s]
    exact Set.encard_le_encard (follow σ hω sp k).2
  have hmeas : ∀ n : ℕ, MeasurableSet
      {w : ℕ → XMark d | ∃ k, (n : ℕ∞) ≤ (xvisited (xrun (xinit d) σ w k)).encard} := by
    intro n
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_first σ k fun s => (n : ℕ∞) ≤ (xvisited s).encard
  constructor
  · intro n
    refine main _ _ (hmeas n) fun ω hω sp hA => ?_
    obtain ⟨k, hk⟩ := hA
    exact le_trans hk (hsub ω hω sp k)
  · unfold theta
    refine main {w | XSurvives (xinit d) σ w} {ω | R ω = ⊤} ?_ fun ω hω sp hA => ?_
    · have : {w : ℕ → XMark d | XSurvives (xinit d) σ w}
          = ⋂ n : ℕ, {w | ∃ k, (n : ℕ∞) ≤ (xvisited (xrun (xinit d) σ w k)).encard} := by
        ext w; simp [XSurvives]
      rw [this]
      exact MeasurableSet.iInter hmeas
    · refine ENat.eq_top_iff_forall_ge.2 fun n => ?_
      obtain ⟨k, hk⟩ := hA n
      exact le_trans hk (hsub ω hω sp k)

end ArwHighDim.Seeded.AnyOrderProof

namespace ArwHighDim.Seeded

theorem AnyOrderStmt_holds : AnyOrderStmt :=
  AnyOrderProof.anyOrder_of_gapLaw GapLawStmt_holds

end ArwHighDim.Seeded
