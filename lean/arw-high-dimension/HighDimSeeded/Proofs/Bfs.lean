/-
The breadth-first exploration up to the stopping time is a strategy.

The marks of the any-order exploration are read from the marks of the tree: when the vertex `v` is
processed, the two steps are those of the two possible children of `v` and the two bits are those
of `v`. The vertices are processed in the order of their indices, so the indices read increase and
the marks read are i.i.d. The strategy takes the oldest pending arrival and stops as soon as a
whole generation, of generation at least `h` and of the size of the upper exit, is pending.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.AdaptiveRead
import HighDimSeeded.Proofs.Shared.Index

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace Bfs

variable {d : ℕ}

/-! ## The tree with full history -/

/-- The vertex exists, in the tree with full history from the single seed. -/
abbrev A (ω : Marks d) (u : ℕ) : Prop := Alive true ⊤ ω u

/-- The old bit found at the vertex. -/
noncomputable abbrev old (ω : Marks d) (u : ℕ) : Bool := (data true ⊤ ω u).2

open scoped Classical in
/-- The vertices below `b` which exist and are at `y`. -/
noncomputable def P (ω : Marks d) (b : ℕ) (y : Site d) : Finset ℕ :=
  (Finset.range b).filter fun j => A ω j ∧ pos ω j = y

lemma mem_P {ω : Marks d} {b : ℕ} {y : Site d} {j : ℕ} :
    j ∈ P ω b y ↔ j < b ∧ A ω j ∧ pos ω j = y := by
  classical
  simp [P]

lemma old_eq (ω : Marks d) (k : ℕ) :
    old ω k = if hp : (P ω k (pos ω k)).Nonempty then (ω ((P ω k (pos ω k)).max' hp)).2.1
      else if k = 0 then false else (ω k).2.2.1 := by
  have hprior : (((Finset.range k).attach.filter fun j =>
        (data true ⊤ ω j.1).1 = true ∧ Below (top ⊤ k) j.1 ∧ pos ω j.1 = pos ω k).map
        ⟨Subtype.val, Subtype.val_injective⟩) = P ω k (pos ω k) := by
    ext j
    rw [mem_P]
    simp [Index.below_top, A, Alive]
    tauto
  unfold old
  rw [data]
  simp only [hprior, Bool.true_and, beq_iff_eq]

lemma alive_iff (ω : Marks d) {k : ℕ} (hk : k ≠ 0) (hret : (ω k).2.2.2 = true) :
    A ω k ↔ A ω (parent k) ∧
      childNo k + (ω (parent k)).2.1.toNat < 1 + (old ω (parent k)).toNat :=
  (Index.alive_iff true ⊤ ω hk).trans (by simp [hret, old, A])

lemma pos_zero (ω : Marks d) : pos ω 0 = 0 := by rw [pos]

lemma pos_child (ω : Marks d) {u v : ℕ} (hu : u ≠ 0) (hv : parent u = v) :
    pos ω u = pos ω v + (ω u).1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu
  rw [pos, hv]

/-! ## The exploration in the order of the indices -/

/-- The state of the exploration, the pending vertices and the index read next. -/
structure St (d : ℕ) where
  s : XState d
  q : List ℕ
  k : ℕ

/-- The old bit of the oldest pending arrival. -/
def aBit (s : XState d) (m : XMark d) : Bool :=
  match s.pending with
  | [] => false
  | y :: _ => (s.bits y).getD m.2.2.2

def nextq (t : St d) (m : XMark d) : List ℕ :=
  match t.q with
  | [] => []
  | _ :: rest =>
    rest ++ (if m.2.2.1 && !aBit t.s m then [] else [2 * t.k + 1])
      ++ (if aBit t.s m && !m.2.2.1 then [2 * t.k + 2] else [])

def step (t : St d) (m : XMark d) : St d :=
  ⟨xstep t.s (some 0) m, nextq t m, max (t.k + 1) ((nextq t m).head?.getD 0)⟩

def st (l : List (XMark d)) : St d := l.foldl step ⟨xinit d, [0], 0⟩

/-- The state after `n` marks. -/
def Rs (ξ : ℕ → XMark d) (n : ℕ) : St d := st ((List.range n).map ξ)

lemma R_zero (ξ : ℕ → XMark d) : Rs ξ 0 = ⟨xinit d, [0], 0⟩ := rfl

lemma R_succ (ξ : ℕ → XMark d) (n : ℕ) : Rs ξ (n + 1) = step (Rs ξ n) (ξ n) := by
  simp [Rs, st, List.range_succ, List.foldl_append]

lemma k_lt_succ (ξ : ℕ → XMark d) (n : ℕ) : (Rs ξ n).k < (Rs ξ (n + 1)).k := by
  rw [R_succ]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

lemma le_k (ξ : ℕ → XMark d) (n : ℕ) : n ≤ (Rs ξ n).k := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (k_lt_succ ξ n))

/-- The marks of the exploration which the vertex `v` of the tree supplies. -/
def Z (ω : Marks d) (v : ℕ) : XMark d :=
  ((ω (2 * v + 1)).1, (ω (2 * v + 2)).1, (ω v).2.1, (ω v).2.2.1)

/-! ## The invariant -/

structure Inv (ω : Marks d) (b : ℕ) (t : St d) : Prop where
  sorted : t.q.Pairwise (· < ·)
  mem : ∀ u, u ∈ t.q ↔ A ω u ∧ b ≤ u ∧ (u = 0 ∨ parent u < b)
  pend : t.s.pending = t.q.map (pos ω)
  bits : ∀ y, t.s.bits y = if hp : (P ω b y).Nonempty then some (ω ((P ω b y).max' hp)).2.1
    else if y = 0 then some false else none
  le : b ≤ t.k
  head : ∀ v ∈ t.q.head?, t.k = v

lemma inv_init (ω : Marks d) : Inv ω 0 ⟨xinit d, [0], 0⟩ := by
  refine ⟨List.pairwise_singleton _ _, fun u => ?_, ?_, fun y => ?_, le_rfl, ?_⟩
  · rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Index.alive_zero true ⊤ ω, le_rfl, Or.inl rfl⟩
    · rintro ⟨-, -, h | h⟩
      · exact h
      · exact absurd h (Nat.not_lt_zero _)
  · simp [xinit, pos_zero]
  · have h0 : ¬ (P ω 0 y).Nonempty := by
      rintro ⟨j, hj⟩
      exact Nat.not_lt_zero _ (mem_P.1 hj).1
    rw [dite_eq_right h0]
    simp [xinit, Function.update_apply]
  · simp

/-- No vertex exists between the bound and the oldest pending vertex. -/
lemma Inv.gap {ω : Marks d} {b : ℕ} {t : St d} (I : Inv ω b t) (hret : ∀ k, (ω k).2.2.2 = true)
    {M : ℕ} (hM : ∀ u ∈ t.q, M ≤ u) : ∀ u, A ω u → b ≤ u → M ≤ u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu hbu
    by_cases hc : u = 0 ∨ parent u < b
    · exact hM u ((I.mem u).2 ⟨hu, hbu, hc⟩)
    · rw [not_or, not_lt] at hc
      have hlt : parent u < u := by unfold parent; omega
      have hp := ((alive_iff ω hc.1 (hret u)).1 hu).1
      exact (ih _ hlt hp hc.2).trans hlt.le

lemma inv_step_cons {ω : Marks d} {b v : ℕ} {rest : List ℕ} {t : St d} (I : Inv ω b t)
    (hret : ∀ k, (ω k).2.2.2 = true) (hq : t.q = v :: rest) :
    Inv ω (v + 1) (step t (Z ω v)) := by
  have hk : t.k = v := I.head v (by rw [hq]; rfl)
  have hbv : b ≤ v := hk ▸ I.le
  have hv : v ∈ t.q := by rw [hq]; exact List.mem_cons_self
  have hav : A ω v := ((I.mem v).1 hv).1
  have hsort : (v :: rest).Pairwise (· < ·) := hq ▸ I.sorted
  rw [List.pairwise_cons] at hsort
  have hgap : ∀ u, A ω u → b ≤ u → v ≤ u := I.gap hret fun u hu => by
    rw [hq, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact le_rfl
    · exact (hsort.1 u hu).le
  have hP : ∀ y, P ω v y = P ω b y := by
    intro y
    ext j
    rw [mem_P, mem_P]
    constructor
    · rintro ⟨hj, ha, hp⟩
      refine ⟨?_, ha, hp⟩
      by_contra h
      exact absurd (hgap j ha (not_lt.1 h)) (not_le.2 hj)
    · rintro ⟨hj, ha, hp⟩
      exact ⟨lt_of_lt_of_le hj hbv, ha, hp⟩
  have hpend : t.s.pending = pos ω v :: rest.map (pos ω) := by rw [I.pend, hq]; rfl
  have ha : aBit t.s (Z ω v) = old ω v := by
    have h1 : aBit t.s (Z ω v) = (t.s.bits (pos ω v)).getD (ω v).2.2.1 := by
      unfold aBit
      rw [hpend]
      rfl
    rw [h1, I.bits, old_eq, hP]
    by_cases hp : (P ω b (pos ω v)).Nonempty
    · rw [dite_eq_left hp, dite_eq_left hp]
      rfl
    · rw [dite_eq_right hp, dite_eq_right hp]
      by_cases h0 : pos ω v = 0
      · have hv0 : v = 0 := by
          by_contra hv0
          refine hp ⟨0, ?_⟩
          rw [← hP, mem_P]
          exact ⟨Nat.pos_of_ne_zero hv0, Index.alive_zero true ⊤ ω, by rw [pos_zero, h0]⟩
        rw [ite_eq_left h0, ite_eq_left hv0]
        rfl
      · have hv0 : v ≠ 0 := by
          rintro rfl
          exact h0 (pos_zero ω)
        rw [ite_eq_right h0, ite_eq_right hv0]
        rfl
  have hq' : nextq t (Z ω v) = rest
      ++ (if (ω v).2.1 && !old ω v then [] else [2 * v + 1])
      ++ (if old ω v && !(ω v).2.1 then [2 * v + 2] else []) := by
    unfold nextq
    rw [hq, ha, hk]
    rfl
  have hp1 : parent (2 * v + 1) = v := by unfold parent; omega
  have hp2 : parent (2 * v + 2) = v := by unfold parent; omega
  have hc1 : childNo (2 * v + 1) = 0 := by unfold childNo; omega
  have hc2 : childNo (2 * v + 2) = 1 := by unfold childNo; omega
  have hA1 : A ω (2 * v + 1) ↔ ((ω v).2.1 && !old ω v) = false := by
    rw [alive_iff ω (by omega) (hret _), hp1, hc1]
    cases (ω v).2.1 <;> cases old ω v <;> simp [hav]
  have hA2 : A ω (2 * v + 2) ↔ (old ω v && !(ω v).2.1) = true := by
    rw [alive_iff ω (by omega) (hret _), hp2, hc2]
    cases (ω v).2.1 <;> cases old ω v <;> simp [hav]
  have hrest : ∀ u ∈ rest, v < u ∧ u < 2 * v + 1 ∧ A ω u ∧ parent u < b := by
    intro u hu
    have hvu := hsort.1 u hu
    have hm := (I.mem u).1 (by rw [hq]; exact List.mem_cons_of_mem _ hu)
    have hpu : parent u < b := hm.2.2.resolve_left (by omega)
    refine ⟨hvu, ?_, hm.1, hpu⟩
    unfold parent at hpu
    omega
  have hmem : ∀ u, u ∈ nextq t (Z ω v) ↔ u ∈ rest ∨ (u = 2 * v + 1 ∧ A ω (2 * v + 1))
      ∨ (u = 2 * v + 2 ∧ A ω (2 * v + 2)) := by
    intro u
    rw [hq', hA1, hA2, List.mem_append, List.mem_append, or_assoc]
    refine or_congr_right (or_congr ?_ ?_)
    · cases ((ω v).2.1 && !old ω v) <;> simp
    · cases (old ω v && !(ω v).2.1) <;> simp
  have hgt : ∀ u ∈ nextq t (Z ω v), v < u := by
    intro u hu
    rcases (hmem u).1 hu with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact (hrest u h).1
    · omega
    · omega
  refine ⟨?_, fun u => ?_, ?_, fun y => ?_, ?_, fun w hw => ?_⟩
  · show (nextq t (Z ω v)).Pairwise (· < ·)
    rw [hq', List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hsort.2, ?_, ?_⟩, ?_, ?_⟩
    · split <;> simp
    · intro x hx y hy
      split at hy
      · simp at hy
      · rw [List.mem_singleton] at hy
        exact hy ▸ (hrest x hx).2.1
    · split <;> simp
    · intro x hx y hy
      split at hy
      · rw [List.mem_singleton] at hy
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · have := (hrest x hx).2.1
          omega
        · split at hx
          · simp at hx
          · rw [List.mem_singleton] at hx
            omega
      · simp at hy
  · show u ∈ nextq t (Z ω v) ↔ _
    rw [hmem]
    constructor
    · rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
      · obtain ⟨h1, -, h3, h4⟩ := hrest u h
        exact ⟨h3, h1, Or.inr (by omega)⟩
      · exact ⟨h, by omega, Or.inr (by omega)⟩
      · exact ⟨h, by omega, Or.inr (by omega)⟩
    · rintro ⟨hu, hvu, hpu⟩
      have hu0 : u ≠ 0 := by omega
      have hpu' : parent u < v + 1 := hpu.resolve_left hu0
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hpu') with h | h
      · refine Or.inl ?_
        have hpb : parent u < b := by
          by_contra hc
          have hp := ((alive_iff ω hu0 (hret u)).1 hu).1
          exact absurd (hgap _ hp (not_lt.1 hc)) (not_le.2 h)
        have hm : u ∈ t.q := (I.mem u).2 ⟨hu, by omega, Or.inr hpb⟩
        rw [hq, List.mem_cons] at hm
        exact hm.resolve_left (by omega)
      · have : u = 2 * v + 1 ∨ u = 2 * v + 2 := by unfold parent at h; omega
        rcases this with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, hu⟩)
        · exact Or.inr (Or.inr ⟨rfl, hu⟩)
  · show (xstep t.s (some 0) (Z ω v)).pending = (nextq t (Z ω v)).map (pos ω)
    have h1 : pos ω (2 * v + 1) = pos ω v + (Z ω v).1 := pos_child ω (by omega) hp1
    have h2 : pos ω (2 * v + 2) = pos ω v + (Z ω v).2.1 := pos_child ω (by omega) hp2
    have hlen : 0 < t.s.pending.length := by rw [hpend]; simp
    have hy : t.s.pending[0] = pos ω v := by simp [hpend]
    have ha' : (t.s.bits (pos ω v)).getD (Z ω v).2.2.2 = old ω v := by
      rw [← ha]
      unfold aBit
      rw [hpend]
    rw [hq']
    simp only [xstep, dite_eq_left hlen, hy, ha']
    rw [hpend, List.map_append, List.map_append]
    congr 1
    · congr 1
      show _ = List.map (pos ω) (if (ω v).2.1 && !old ω v then [] else [2 * v + 1])
      rw [show (Z ω v).2.2.1 = (ω v).2.1 from rfl]
      split <;> simp [h1]
    · rw [show (Z ω v).2.2.1 = (ω v).2.1 from rfl]
      split <;> simp [h2]
  · have hbits : (step t (Z ω v)).s.bits
        = Function.update t.s.bits (pos ω v) (some (ω v).2.1) := by
      have hlen : 0 < t.s.pending.length := by rw [hpend]; simp
      have hy : t.s.pending[0] = pos ω v := by simp [hpend]
      show (xstep t.s (some 0) (Z ω v)).bits = _
      simp only [xstep, dite_eq_left hlen, hy]
      rfl
    have hmemP : ∀ j, j ∈ P ω (v + 1) y ↔ j ∈ P ω b y ∨ (j = v ∧ pos ω v = y) := by
      intro j
      rw [← hP, mem_P, mem_P, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro ⟨h | h, haj, hpj⟩
        · exact Or.inl ⟨h, haj, hpj⟩
        · exact Or.inr ⟨h, h ▸ hpj⟩
      · rintro (⟨h, haj, hpj⟩ | ⟨rfl, hpj⟩)
        · exact ⟨Or.inl h, haj, hpj⟩
        · exact ⟨Or.inr rfl, hav, hpj⟩
    rw [hbits, Function.update_apply]
    by_cases hy : y = pos ω v
    · have hvm : v ∈ P ω (v + 1) y := (hmemP v).2 (Or.inr ⟨rfl, hy.symm⟩)
      have hne : (P ω (v + 1) y).Nonempty := ⟨v, hvm⟩
      have hmax : (P ω (v + 1) y).max' hne = v :=
        le_antisymm (Finset.max'_le _ _ _ fun j hj => Nat.lt_succ_iff.1 (mem_P.1 hj).1)
          (Finset.le_max' _ _ hvm)
      rw [ite_eq_left hy, dite_eq_left hne, hmax]
    · have heq : P ω (v + 1) y = P ω b y := by
        ext j
        rw [hmemP]
        exact or_iff_left fun h => hy h.2.symm
      rw [ite_eq_right hy, I.bits, heq]
  · exact le_trans (by omega : v + 1 ≤ t.k + 1) (le_max_left _ _)
  · change w ∈ (nextq t (Z ω v)).head? at hw
    show max (t.k + 1) ((nextq t (Z ω v)).head?.getD 0) = w
    have hvw : v < w := hgt w (List.mem_of_mem_head? hw)
    rw [Option.mem_def] at hw
    rw [hw, Option.getD_some, hk]
    exact max_eq_right (by omega)

lemma inv_step_nil {ω : Marks d} {b : ℕ} {t : St d} (I : Inv ω b t) (hq : t.q = [])
    (m : XMark d) : Inv ω b (step t m) := by
  have hp : t.s.pending = [] := by rw [I.pend, hq]; rfl
  have hs : (step t m).s = t.s := by
    show xstep t.s (some 0) m = t.s
    simp [xstep, hp]
  have hq' : (step t m).q = [] := by
    show nextq t m = []
    unfold nextq
    rw [hq]
  refine ⟨by rw [hq']; exact List.Pairwise.nil, fun u => ?_, by rw [hs, hq', hp]; rfl,
    fun y => by rw [hs]; exact I.bits y, ?_, fun v hv => ?_⟩
  · rw [hq', ← hq]
    exact I.mem u
  · exact I.le.trans (le_trans (Nat.le_succ _) (le_max_left _ _))
  · rw [hq'] at hv
    simp at hv

lemma inv_run {ω : Marks d} {ξ : ℕ → XMark d} (hret : ∀ k, (ω k).2.2.2 = true)
    (hξ : ∀ n, ξ n = Z ω (Rs ξ n).k) (n : ℕ) :
    ∃ b, Inv ω b (Rs ξ n) ∧ (b = 0 ∨ ∃ i < n, b ≤ (Rs ξ i).k + 1) := by
  induction n with
  | zero => exact ⟨0, inv_init ω, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨b, I, hb⟩ := ih
    rcases hq : (Rs ξ n).q with _ | ⟨v, rest⟩
    · refine ⟨b, by rw [R_succ]; exact inv_step_nil I hq _, ?_⟩
      rcases hb with hb | ⟨i, hi, hb⟩
      · exact Or.inl hb
      · exact Or.inr ⟨i, by omega, hb⟩
    · have hk : (Rs ξ n).k = v := I.head v (by rw [hq]; rfl)
      refine ⟨v + 1, ?_, Or.inr ⟨n, Nat.lt_succ_self _, by rw [hk]⟩⟩
      rw [R_succ, hξ n, hk]
      exact inv_step_cons I hret hq

/-- The first time at which the index `2 ^ g - 1` is reached: the pending vertices are those of
the generation `g`, and the used sites are those of the earlier generations. -/
lemma first_time {ω : Marks d} {ξ : ℕ → XMark d} (hret : ∀ k, (ω k).2.2.2 = true)
    (hξ : ∀ n, ξ n = Z ω (Rs ξ n).k) {g j : ℕ} (hj : 2 ^ g - 1 ≤ (Rs ξ j).k)
    (hfirst : ∀ i < j, (Rs ξ i).k < 2 ^ g - 1) :
    (∀ u, u ∈ (Rs ξ j).q ↔ u ∈ genSet g ∧ A ω u) ∧ (Rs ξ j).q.length = Ng ω g ∧
    (Rs ξ j).s.pending = (Rs ξ j).q.map (pos ω) ∧
    (∀ y, (Rs ξ j).s.bits y
      = if hp : (P ω (2 ^ g - 1) y).Nonempty then some (ω ((P ω (2 ^ g - 1) y).max' hp)).2.1
        else if y = 0 then some false else none) := by
  classical
  obtain ⟨b, I, hb⟩ := inv_run hret hξ j
  set M := 2 ^ g - 1 with hM
  have hbM : b ≤ M := by
    rcases hb with rfl | ⟨i, hi, hb⟩
    · exact Nat.zero_le _
    · exact hb.trans (Nat.succ_le_of_lt (hfirst i hi))
  have hqM : ∀ u ∈ (Rs ξ j).q, M ≤ u := by
    intro u hu
    rcases hq : (Rs ξ j).q with _ | ⟨v, rest⟩
    · rw [hq] at hu
      simp at hu
    · have hk : (Rs ξ j).k = v := I.head v (by rw [hq]; rfl)
      have hsort := I.sorted
      rw [hq, List.pairwise_cons] at hsort
      rw [hq, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hk ▸ hj
      · exact (hk ▸ hj : M ≤ v).trans (hsort.1 u hu).le
  have hgap := I.gap hret hqM
  have h2 : 2 * M + 1 = 2 ^ (g + 1) - 1 := by
    have := Nat.one_le_two_pow (n := g)
    rw [hM, pow_succ]
    omega
  have hmem : ∀ u, u ∈ (Rs ξ j).q ↔ u ∈ genSet g ∧ A ω u := by
    intro u
    have hg : u ∈ genSet g ↔ M ≤ u ∧ (u = 0 ∨ parent u < M) := by
      unfold genSet
      rw [Finset.mem_Ico, ← hM, ← h2]
      unfold parent
      omega
    rw [I.mem, hg]
    constructor
    · rintro ⟨hu, hbu, hc⟩
      refine ⟨⟨hgap u hu hbu, ?_⟩, hu⟩
      rcases hc with h | h
      · exact Or.inl h
      · exact Or.inr (lt_of_lt_of_le h hbM)
    · rintro ⟨⟨hMu, hc⟩, hu⟩
      refine ⟨hu, hbM.trans hMu, ?_⟩
      by_cases hu0 : u = 0
      · exact Or.inl hu0
      · refine Or.inr ?_
        by_contra hpb
        have hp := ((alive_iff ω hu0 (hret u)).1 hu).1
        exact absurd (hgap _ hp (not_lt.1 hpb)) (not_le.2 (hc.resolve_left hu0))
  refine ⟨hmem, ?_, I.pend, fun y => ?_⟩
  · have hnd : (Rs ξ j).q.Nodup := I.sorted.imp fun h => h.ne
    rw [← List.toFinset_card_of_nodup hnd]
    unfold Ng
    congr 1
    ext u
    rw [List.mem_toFinset, Finset.mem_filter]
    exact hmem u
  · have hP : P ω b y = P ω M y := by
      ext u
      rw [mem_P, mem_P]
      constructor
      · rintro ⟨h, ha, hp⟩
        exact ⟨lt_of_lt_of_le h hbM, ha, hp⟩
      · rintro ⟨h, ha, hp⟩
        refine ⟨?_, ha, hp⟩
        by_contra hc
        exact absurd (hgap u ha (not_lt.1 hc)) (not_le.2 h)
    rw [I.bits, hP]

/-! ## The strategy -/

/-- A whole generation of the size of the upper exit has just become pending. -/
def Halt (k h : ℕ) (l : List (XMark d)) : Prop :=
  ∃ g, h ≤ g ∧ 2 ^ g - 1 ≤ (st l).k ∧ (∀ i < l.length, (st (l.take i)).k < 2 ^ g - 1) ∧
    (2 * d) ^ m₀ k ≤ (st l).q.length

open scoped Classical in
noncomputable def σ (d k h : ℕ) : Strategy d :=
  fun l => if ∃ j ≤ l.length, Halt k h (l.take j) then none else some 0

lemma take_run (ξ : ℕ → XMark d) {i j : ℕ} (hij : i ≤ j) :
    ((List.range j).map ξ).take i = (List.range i).map ξ := by
  rw [← List.map_take, List.take_range, min_eq_left hij]

lemma halt_iff (k h : ℕ) (ξ : ℕ → XMark d) (j : ℕ) :
    Halt k h ((List.range j).map ξ) ↔ ∃ g, h ≤ g ∧ 2 ^ g - 1 ≤ (Rs ξ j).k ∧
      (∀ i < j, (Rs ξ i).k < 2 ^ g - 1) ∧ (2 * d) ^ m₀ k ≤ (Rs ξ j).q.length := by
  unfold Halt
  rw [List.length_map, List.length_range]
  refine exists_congr fun g => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => forall₂_congr fun i hi => ?_
  rw [take_run ξ hi.le]
  rfl

/-- The deterministic part. -/
lemma admissible_of_good {ω : Marks d} {ξ : ℕ → XMark d} (hd : 0 < d) (k h : ℕ) (c : ℝ)
    (hret : ∀ k, (ω k).2.2.2 = true) (hξ : ∀ n, ξ n = Z ω (Rs ξ n).k)
    (hup : Up k h ω) (hgood : GoodFrontier k h c ω) :
    Admissible d k h c (xrun (xinit d) (σ d k h) ξ (2 ^ (h + (2 * d) ^ a₀ k + 1))) := by
  classical
  unfold Up at hup
  unfold GoodFrontier at hgood
  set g := stopT k h ω + h with hg
  have hT : stopT k h ω ≤ (2 * d) ^ a₀ k := by
    unfold stopT
    exact Nat.find_le (Or.inr (Or.inr rfl))
  have hsmall : ∀ g', h ≤ g' → g' < g → Ng ω g' < (2 * d) ^ m₀ k := by
    intro g' h1 h2
    have hlt : g' - h < stopT k h ω := by omega
    unfold stopT at hlt
    have := Nat.find_min _ hlt
    rw [not_or, not_or, not_le, Nat.sub_add_cancel h1] at this
    exact this.2.1
  have hex : ∃ j, 2 ^ g - 1 ≤ (Rs ξ j).k := ⟨2 ^ g - 1, le_k ξ _⟩
  set J := Nat.find hex with hJ
  have hJk : 2 ^ g - 1 ≤ (Rs ξ J).k := Nat.find_spec hex
  have hJmin : ∀ i < J, (Rs ξ i).k < 2 ^ g - 1 := fun i hi => not_le.1 (Nat.find_min hex hi)
  have hJle : J ≤ 2 ^ g - 1 := Nat.find_le (le_k ξ _)
  have F := first_time hret hξ hJk hJmin
  have hnot : ∀ j < J, ¬ Halt k h ((List.range j).map ξ) := by
    intro j hj hH
    obtain ⟨g', h1, h2, h3, h4⟩ := (halt_iff k h ξ j).1 hH
    have hlt : g' < g := by
      by_contra hc
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.1 hc)
      have := hJmin j hj
      omega
    rw [(first_time hret hξ h2 h3).2.1] at h4
    exact absurd h4 (not_le.2 (hsmall g' h1 hlt))
  have hhalt : Halt k h ((List.range J).map ξ) :=
    (halt_iff k h ξ J).2 ⟨g, by omega, hJk, hJmin, by rw [F.2.1]; exact hup⟩
  have hbefore : ∀ t ≤ J, xrun (xinit d) (σ d k h) ξ t = (Rs ξ t).s := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hσ : σ d k h ((List.range t).map ξ) = some 0 := by
        refine ite_eq_right ?_
        rintro ⟨j, hj, hH⟩
        rw [List.length_map, List.length_range] at hj
        rw [take_run ξ hj] at hH
        exact hnot j (by omega) hH
      rw [xrun, hσ, ih (by omega), R_succ]
      rfl
  have hafter : ∀ t, J ≤ t → xrun (xinit d) (σ d k h) ξ t = (Rs ξ J).s := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hbefore J le_rfl
    | succ t ht ih =>
      have hσ : σ d k h ((List.range t).map ξ) = none := by
        refine ite_eq_left ⟨J, by simpa using ht, ?_⟩
        rw [take_run ξ ht]
        exact hhalt
      rw [xrun, hσ, ih]
      rfl
  have hJN : J ≤ 2 ^ (h + (2 * d) ^ a₀ k + 1) := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (by omega : g ≤ h + (2 * d) ^ a₀ k + 1)
    exact hJle.trans ((Nat.sub_le _ _).trans this)
  rw [hafter _ hJN]
  have hg1 : 1 ≤ g := by
    by_contra hc
    have h0 : g = 0 := by omega
    rw [h0] at hup
    have h1 : Ng ω 0 ≤ 1 := by
      unfold Ng
      exact (Finset.card_filter_le _ _).trans (by simp [genSet])
    have h2 : 1 < (2 * d) ^ m₀ k := Nat.one_lt_pow (by unfold m₀; omega) (by omega)
    exact absurd (hup.trans h1) (not_le.2 h2)
  have hM0 : 0 < 2 ^ g - 1 := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hg1
    omega
  obtain ⟨E, w, hE, hsep, hQ, hcard, hncard⟩ := hgood
  set used : Set (Site d) := {x | ∃ j < 2 ^ g - 1, Alive true ⊤ ω j ∧ pos ω j = x} with hused
  have hbits : {y | (Rs ξ J).s.bits y ≠ none} = used := by
    ext y
    have hPu : (P ω (2 ^ g - 1) y).Nonempty ↔ y ∈ used :=
      exists_congr fun j => mem_P
    show (Rs ξ J).s.bits y ≠ none ↔ y ∈ used
    rw [F.2.2.2, ← hPu]
    by_cases hp : (P ω (2 ^ g - 1) y).Nonempty
    · simp [hp]
    · rw [dite_eq_right hp]
      refine iff_of_false ?_ hp
      have hy : y ≠ 0 := by
        rintro rfl
        exact hp ⟨0, mem_P.2 ⟨hM0, Index.alive_zero true ⊤ ω, pos_zero ω⟩⟩
      simp [hy]
  have hinj : Set.InjOn (pos ω) E := by
    intro i hi j hj hij
    by_contra hne
    have := hsep i hi j hj hne
    rw [hij] at this
    simp [dist1] at this
  have hfin : used.Finite := by
    refine ((Set.finite_Iio (2 ^ g - 1)).image (pos ω)).subset ?_
    rintro x ⟨j, hj, -, rfl⟩
    exact ⟨j, hj, rfl⟩
  refine ⟨E.image (pos ω), w, ⟨?_, ?_, fun x _ y hy => absurd hy (Set.notMem_empty y), ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2, h3, -⟩ := hE j hj
    refine ⟨?_, ?_⟩
    · rw [F.2.2.1]
      exact List.mem_map_of_mem ((F.1 j).2 ⟨h1, h2⟩)
    · by_contra hc
      exact h3 (by rw [← hbits]; exact hc)
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    exact hsep i hi j hj fun h => hxy (h ▸ rfl)
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have : {y | (Rs ξ J).s.bits y ≠ none ∧ dist1 (pos ω j) y ≤ Hh h}
        = {y | y ∈ used ∧ dist1 (pos ω j) y ≤ Hh h} := by
      ext y
      exact and_congr_left' (Set.ext_iff.1 hbits y)
    rw [this]
    exact hQ j hj
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact (hE j hj).2.2.2
  · rw [Finset.card_image_of_injOn hinj]
    exact hcard
  · rw [hbits]
    exact hfin
  · rw [hbits]
    exact hncard

/-! ## The law of the marks read -/

/-- The law of one mark of the exploration. -/
noncomputable def xm (d : ℕ) (lam r : ℝ) : Measure (XMark d) :=
  (stepLaw d).prod ((stepLaw d).prod ((coin01 (sOf lam)).prod (coin01 r)))

instance (d : ℕ) (lam r : ℝ) : IsProbabilityMeasure (xm d lam r) := by
  unfold xm; infer_instance

/-- The marks supplied by distinct vertices are independent. -/
lemma cylinder (lam r : ℝ) (N : ℕ) (J : ℕ → ℕ) (hJ : Set.InjOn J (Finset.range N))
    (w : ℕ → XMark d) :
    marksLaw d lam r 1 {ω | ∀ n < N, Z ω (J n) = w n}
      = ∏ n ∈ Finset.range N, xm d lam r {w n} := by
  classical
  set S : ℕ → Set (Site d) := fun m =>
    {x | ∀ n < N, (2 * J n + 1 = m → x = (w n).1) ∧ (2 * J n + 2 = m → x = (w n).2.1)} with hS
  set F : ℕ → Set Bool := fun m => {x | ∀ n < N, J n = m → x = (w n).2.2.1} with hF
  set G : ℕ → Set Bool := fun m => {x | ∀ n < N, J n = m → x = (w n).2.2.2} with hG
  set C : ℕ → Set (Mark d) := fun m => S m ×ˢ (F m ×ˢ (G m ×ˢ Set.univ)) with hC
  set I₀ := (Finset.range N).image J with hI₀
  set I₁ := (Finset.range N).image fun n => 2 * J n + 1 with hI₁
  set I₂ := (Finset.range N).image fun n => 2 * J n + 2 with hI₂
  set I := I₀ ∪ (I₁ ∪ I₂) with hI
  have hmem : ∀ n < N, J n ∈ I ∧ 2 * J n + 1 ∈ I ∧ 2 * J n + 2 ∈ I := by
    intro n hn
    have hn' := Finset.mem_range.2 hn
    refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem J hn'),
      Finset.mem_union_right _ (Finset.mem_union_left _ ?_),
      Finset.mem_union_right _ (Finset.mem_union_right _ ?_)⟩
    · exact Finset.mem_image_of_mem (fun n => 2 * J n + 1) hn'
    · exact Finset.mem_image_of_mem (fun n => 2 * J n + 2) hn'
  have hset : {ω : Marks d | ∀ n < N, Z ω (J n) = w n} = Set.pi (I : Set ℕ) C := by
    ext ω
    constructor
    · intro h m _
      refine ⟨fun n hn => ⟨?_, ?_⟩, fun n hn hm => ?_, fun n hn hm => ?_, Set.mem_univ _⟩
      · rintro rfl
        exact congrArg (fun z : XMark d => z.1) (h n hn)
      · rintro rfl
        exact congrArg (fun z : XMark d => z.2.1) (h n hn)
      · subst hm
        exact congrArg (fun z : XMark d => z.2.2.1) (h n hn)
      · subst hm
        exact congrArg (fun z : XMark d => z.2.2.2) (h n hn)
    · intro h n hn
      obtain ⟨h0, h1, h2⟩ := hmem n hn
      refine Prod.ext ((h _ h1).1 n hn |>.1 rfl) (Prod.ext ((h _ h2).1 n hn |>.2 rfl)
        (Prod.ext ((h _ h0).2.1 n hn rfl) ((h _ h0).2.2.1 n hn rfl)))
  have hmark : ∀ m, markLaw d lam r 1 (C m)
      = stepLaw d (S m) * (coin01 (sOf lam) (F m) * coin01 r (G m)) := by
    intro m
    simp only [markLaw, hC, Measure.prod_prod, measure_univ, mul_one]
  have hF1 : ∏ m ∈ I, coin01 (sOf lam) (F m)
      = ∏ n ∈ Finset.range N, coin01 (sOf lam) {(w n).2.2.1} := by
    rw [← Finset.prod_subset (show I₀ ⊆ I from Finset.subset_union_left), hI₀,
      Finset.prod_image hJ]
    · refine Finset.prod_congr rfl fun n hn => congrArg _ ?_
      ext x
      constructor
      · intro h
        exact h n (Finset.mem_range.1 hn) rfl
      · intro h n' hn' he
        rw [hJ (Finset.mem_range.2 hn') hn he]
        exact h
    · intro m _ hm
      have : F m = Set.univ := Set.eq_univ_of_forall fun x n hn he =>
        absurd (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn, he⟩) hm
      rw [this, measure_univ]
  have hG1 : ∏ m ∈ I, coin01 r (G m) = ∏ n ∈ Finset.range N, coin01 r {(w n).2.2.2} := by
    rw [← Finset.prod_subset (show I₀ ⊆ I from Finset.subset_union_left), hI₀,
      Finset.prod_image hJ]
    · refine Finset.prod_congr rfl fun n hn => congrArg _ ?_
      ext x
      constructor
      · intro h
        exact h n (Finset.mem_range.1 hn) rfl
      · intro h n' hn' he
        rw [hJ (Finset.mem_range.2 hn') hn he]
        exact h
    · intro m _ hm
      have : G m = Set.univ := Set.eq_univ_of_forall fun x n hn he =>
        absurd (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn, he⟩) hm
      rw [this, measure_univ]
  have hS1 : ∏ m ∈ I, stepLaw d (S m)
      = (∏ n ∈ Finset.range N, stepLaw d {(w n).1})
        * ∏ n ∈ Finset.range N, stepLaw d {(w n).2.1} := by
    have hdisj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h1
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h2
      omega
    have h1 : Set.InjOn (fun n => 2 * J n + 1) (Finset.range N) := fun a ha b hb he =>
      hJ ha hb (by simp only at he; omega)
    have h2 : Set.InjOn (fun n => 2 * J n + 2) (Finset.range N) := fun a ha b hb he =>
      hJ ha hb (by simp only at he; omega)
    rw [← Finset.prod_subset (show I₁ ∪ I₂ ⊆ I from Finset.subset_union_right),
      Finset.prod_union hdisj, hI₁, hI₂, Finset.prod_image h1, Finset.prod_image h2]
    · congr 1
      · refine Finset.prod_congr rfl fun n hn => congrArg _ ?_
        ext x
        constructor
        · intro h
          exact (h n (Finset.mem_range.1 hn)).1 rfl
        · intro h n' hn'
          refine ⟨fun he => ?_, fun he => by omega⟩
          rw [hJ (Finset.mem_range.2 hn') hn (by omega)]
          exact h
      · refine Finset.prod_congr rfl fun n hn => congrArg _ ?_
        ext x
        constructor
        · intro h
          exact (h n (Finset.mem_range.1 hn)).2 rfl
        · intro h n' hn'
          refine ⟨fun he => by omega, fun he => ?_⟩
          rw [hJ (Finset.mem_range.2 hn') hn (by omega)]
          exact h
    · intro m _ hm
      rw [Finset.mem_union, not_or] at hm
      have : S m = Set.univ := Set.eq_univ_of_forall fun x n hn =>
        ⟨fun he => absurd (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn, he⟩) hm.1,
          fun he => absurd (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn, he⟩) hm.2⟩
      rw [this, measure_univ]
  have hx : ∀ z : XMark d, xm d lam r {z}
      = stepLaw d {z.1} * (stepLaw d {z.2.1}
        * (coin01 (sOf lam) {z.2.2.1} * coin01 r {z.2.2.2})) := by
    intro z
    have : ({z} : Set (XMark d)) = {z.1} ×ˢ ({z.2.1} ×ˢ ({z.2.2.1} ×ˢ {z.2.2.2})) := by
      simp only [Set.singleton_prod_singleton, Prod.mk.eta]
    rw [this, xm, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  rw [hset, marksLaw, Measure.infinitePi_pi _ fun m _ => (Set.to_countable (C m)).measurableSet]
  simp only [hmark, hx, Finset.prod_mul_distrib]
  rw [hS1, hF1, hG1, mul_assoc]

lemma measurable_Z : Measurable (Z : Marks d → ℕ → XMark d) := by
  unfold Z
  fun_prop

lemma law_read (lam r : ℝ) (f : (n : ℕ) → (Fin n → XMark d) → ℕ)
    (hf : ∀ v : ℕ → XMark d, Function.Injective fun n => f n fun i => v i.val) :
    (marksLaw d lam r 1).map (fun ω => adaptRead f (Z ω)) = xLaw d lam r := by
  have hA : Measurable fun ω : Marks d => adaptRead f (Z ω) :=
    (measurable_adaptRead_fin f).comp measurable_Z
  show _ = Measure.infinitePi fun _ : ℕ => xm d lam r
  refine eq_infinitePi_of_prefix (xm d lam r) _ fun N => ?_
  have hr : Measurable fun (x : ℕ → XMark d) (i : Fin N) => x i.val := by fun_prop
  rw [Measure.map_map hr hA]
  refine Measure.ext_of_singleton fun w => ?_
  set v : ℕ → XMark d := fun n => if h : n < N then w ⟨n, h⟩ else (0, 0, false, false) with hv
  have hvw : ∀ i : Fin N, v i.val = w i := fun i => by simp [hv, i.isLt]
  have hset : ((fun (x : ℕ → XMark d) (i : Fin N) => x i.val) ∘
        fun ω : Marks d => adaptRead f (Z ω)) ⁻¹' {w}
      = {ω | ∀ n < N, Z ω (f n fun i => v i.val) = v n} := by
    ext ω
    have h1 : ((fun (x : ℕ → XMark d) (i : Fin N) => x i.val) ∘
          fun ω : Marks d => adaptRead f (Z ω)) ω = w
        ↔ ∀ n < N, adaptRead f (Z ω) n = v n := by
      constructor
      · intro h n hn
        have := congrFun h ⟨n, hn⟩
        simpa [hv, hn] using this
      · intro h
        funext i
        exact (h i.val i.isLt).trans (hvw i)
    rw [Set.mem_preimage, Set.mem_singleton_iff, h1, adaptRead_prefix_iff]
    rfl
  rw [Measure.map_apply (hr.comp hA) (measurableSet_singleton w), hset,
    cylinder lam r N _ (hf v).injOn v, Measure.pi_singleton,
    ← Fin.prod_univ_eq_prod_range (fun n => xm d lam r {v n}) N]
  exact Finset.prod_congr rfl fun i _ => by rw [hvw]

lemma ae_retained (lam r : ℝ) : ∀ᵐ ω ∂marksLaw d lam r 1, ∀ k, (ω k).2.2.2 = true := by
  refine ae_all_iff.2 fun k => ?_
  have h0 : markLaw d lam r 1 {m | ¬ m.2.2.2 = true} = 0 := by
    have : {m : Mark d | ¬ m.2.2.2 = true}
        = Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ {false})) := by
      ext m
      simp
    rw [this, markLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp [coin01, ArwThreshold.coin]
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw d lam r 1) k
  exact h.quasiMeasurePreserving.ae (ae_iff.2 h0)

/-! ## Names that other files use -/

lemma alive_zero (ω : Marks d) : A ω 0 := Index.alive_zero true ⊤ ω

lemma below_top (j k : ℕ) : Below (top ⊤ k) j := Index.below_top k j

lemma iterate_parent_gen (j : ℕ) : parent^[gen j] j = 0 := Index.iterate_parent_gen j

end Bfs

open Bfs in
theorem BfsStmt_holds : BfsStmt := by
  intro d lam r c k h hd _ _
  refine ⟨σ d k h, 2 ^ (h + (2 * d) ^ a₀ k + 1), ?_⟩
  set f : (n : ℕ) → (Fin n → XMark d) → ℕ := fun _ w => (st (List.ofFn w)).k with hf
  have hfR : ∀ (ξ : ℕ → XMark d) (n : ℕ), (f n fun i => ξ i.val) = (Rs ξ n).k := by
    intro ξ n
    have : (List.ofFn fun i : Fin n => ξ i.val) = (List.range n).map ξ := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp
    simp only [hf, this, Rs]
  have hinj : ∀ v : ℕ → XMark d, Function.Injective fun n => f n fun i => v i.val := by
    intro v
    have : (fun n => f n fun i => v i.val) = fun n => (Rs v n).k := funext (hfR v)
    rw [this]
    exact (strictMono_nat_of_lt_succ (k_lt_succ v)).injective
  have hA : Measurable fun ω : Marks d => adaptRead f (Z ω) :=
    (measurable_adaptRead_fin f).comp measurable_Z
  have : IsProbabilityMeasure (marksLaw d lam r 1) := by unfold marksLaw; infer_instance
  unfold Measure.real
  refine ENNReal.toReal_mono ?_ ?_
  · rw [← law_read lam r f hinj]
    exact measure_ne_top _ _
  · rw [← law_read lam r f hinj]
    refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply hA.aemeasurable _)
    filter_upwards [ae_retained lam r] with ω hret hgood
    refine admissible_of_good hd k h c hret (fun n => ?_) hgood.1 hgood.2
    rw [← hfR]
    exact adaptRead_eq f (Z ω) n

end ArwHighDim.Seeded
