/-
From the stacks to the finite chain (l.353), the part without probability.

With source one at every site and no cycle at index zero the least solution reads directions and
bits of positive index only. A run on those, one instruction at one unstable site at a time, stays
below the least solution. That it ends, in the terminal pattern, is in `ChainStop`.
-/
import ArwStacks.Statements
import ArwStacks.LeastSolves
import ArwStacks.ZeroBitTest

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

namespace Chain

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-! ### The run on the letters and bits of positive index -/

/-- Unread letters and bits. The first bit of a site is that of its present number of arrivals. -/
abbrev Fwd (A : V → Type v) := (∀ i, ℕ → A i) × (V → ℕ → Bool)

def fwd (ω : Env A) : Fwd A := (fun i k => ω.1 i (k + 1), fun i k => ω.2 i (k + 1))

/-- Drop the first entry at the site `i`. -/
def shiftAt {β : V → Type*} (i : V) (x : ∀ i, ℕ → β i) : ∀ i, ℕ → β i :=
  Function.update x i fun k => x i (k + 1)

/-- Put `b` in front at the site `i`. -/
def consAt {β : V → Type*} (i : V) (b : β i) (x : ∀ i, ℕ → β i) : ∀ i, ℕ → β i :=
  Function.update x i fun k => Nat.casesOn k b (x i)

/-- The state after a jump from `i` to `o`; `none` is the sink. -/
def moveTo (η : Conf V) (i : V) : Option V → Conf V
  | none => leave η i
  | some j => jump η i j

/-- A jump from `i` through the first unread letter `a`. -/
def adv (i : V) (a : A i) (ω : Fwd A) : Fwd A :=
  (shiftAt i ω.1, (net.head i a).elim ω.2 fun j => shiftAt (β := fun _ => Bool) j ω.2)

/-- One instruction at `i`: a lone particle reads its bit and sleeps if it is `true`; otherwise a
particle jumps through the next letter. -/
def act (i : V) (c : Conf V × Fwd A) : Conf V × Fwd A :=
  if actives (c.1 i) = 1 ∧ c.2.2 i 0 = true then (attempt c.1 i, c.2)
  else (moveTo c.1 i (net.head i (c.2.1 i 0)), adv net i (c.2.1 i 0) c.2)

/-- One instruction at some unstable site, if there is one. -/
noncomputable def next (c : Conf V × Fwd A) : Conf V × Fwd A :=
  if h : ∃ i, 0 < actives (c.1 i) then act net h.choose c else c

/-! ### The invariant -/

/-- Without a cycle at index zero the least solution for source one has `y ≥ 0` and `z ≥ 1`. -/
lemma least_nonneg (ω : Env A) (hF : ω ∈ net.Fev) (Z : V → ℤ)
    (hZ : IsLeast {z | net.Super ω 1 z} Z) : 0 ≤ dep ω.2 Z ∧ 1 ≤ Z := by
  have hS : ∀ j, 1 + net.arr ω.1 (dep ω.2 Z) j ≤ Z j := fun j => hZ.1 j
  have hdep : ∀ j, Z j - 1 ≤ dep ω.2 Z j := by
    intro j
    simp only [dep, bit, Pi.sub_apply]
    split_ifs <;> omega
  have hq : net.Super0 ω.1 0 (dep ω.2 Z) := by
    intro j
    have h1 := hS j
    have h2 := hdep j
    simp only [Pi.zero_apply, zero_add]
    omega
  have harr0 : net.arr ω.1 0 = 0 := by
    funext j
    simp [Net.arr, Compare.count_zero]
  have hleast : IsLeast {q | net.Super0 ω.1 0 q} 0 :=
    (ZeroBitTest_holds net ω.1 0 0 (fun j => by simp [harr0])).2 hF
  have h0 : 0 ≤ dep ω.2 Z := hleast.2 hq
  refine ⟨h0, fun j => ?_⟩
  have h1 : net.arr ω.1 0 j ≤ net.arr ω.1 (dep ω.2 Z) j := Least.arr_mono net ω.1 h0 j
  rw [harr0, Pi.zero_apply] at h1
  have h2 := hS j
  simp only [Pi.one_apply]
  omega

/-- The state `c` is reached from the environment `ω` by `y` jumps out of the sites, none beyond
those of the supersolution `Z`. The number of arrivals is `z = 1 + arr y`. -/
def Inv (ω : Env A) (Z : V → ℤ) (c : Conf V × Fwd A) (y : V → ℤ) : Prop :=
  0 ≤ y ∧ y ≤ dep ω.2 Z ∧
  (∀ i (k : ℕ), c.2.1 i k = ω.1 i (y i + k + 1)) ∧
  (∀ i (k : ℕ), c.2.2 i k = ω.2 i (1 + net.arr ω.1 y i + k)) ∧
  ∀ i, (c.1 i = none → 1 + net.arr ω.1 y i - y i = 1 ∧ ω.2 i (1 + net.arr ω.1 y i) = true) ∧
    ∀ k : ℕ, c.1 i = some k →
      (k : ℤ) = 1 + net.arr ω.1 y i - y i ∧ (k = 0 → ω.2 i (1 + net.arr ω.1 y i) = false)

omit [DecidableEq V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma inv_start (ω : Env A) (Z : V → ℤ) (hZ : 0 ≤ dep ω.2 Z) :
    Inv net ω Z (fun _ => some 1, fwd ω) 0 := by
  have harr0 : ∀ j, net.arr ω.1 0 j = 0 := fun j => by simp [Net.arr, Compare.count_zero]
  refine ⟨le_rfl, hZ, fun i k => by simp [fwd], fun i k => ?_, fun i => ⟨by simp, ?_⟩⟩
  · simp [fwd, harr0, add_comm]
  · intro k hk
    obtain rfl : 1 = k := by simpa using hk
    simp [harr0]

/-- Twice the jumps still allowed, plus the number of sites which are not asleep. -/
noncomputable def potential (ω : Env A) (Z : V → ℤ) (η : Conf V) (y : V → ℤ) : ℤ :=
  2 * ∑ i, (dep ω.2 Z i - y i) + ∑ i, (if η i = none then 0 else 1)

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma arr_step (e : Dirs A) (y : V → ℤ) (i j : V) :
    net.arr e (y + Pi.single i 1) j
      = net.arr e y j + if net.head i (e i (y i + 1)) = some j then 1 else 0 := by
  have h : ∀ k, count (e k) {a | net.head k a = some j} ((y + Pi.single i 1 : V → ℤ) k)
      = count (e k) {a | net.head k a = some j} (y k)
        + if k = i then (if net.head i (e i (y i + 1)) = some j then 1 else 0) else 0 := by
    intro k
    rcases eq_or_ne k i with rfl | hk
    · simp [Compare.count_succ]
    · simp [hk]
  unfold Net.arr
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

omit [Fintype V] in
lemma moveTo_apply (η : Conf V) (i : V) (o : Option V) (j : V) :
    moveTo η i o j = if o = some j then arrive (leave η i j) else leave η i j := by
  cases o with
  | none => simp [moveTo]
  | some l =>
    rcases eq_or_ne l j with rfl | h
    · simp [moveTo, jump]
    · simp [moveTo, jump, h, Function.update_of_ne h.symm]

/-- One instruction at an unstable state keeps the invariant and lowers the potential. -/
lemma inv_next (ω : Env A) (Z : V → ℤ) (hZ : net.Super ω 1 Z) (c : Conf V × Fwd A) (y : V → ℤ)
    (h : Inv net ω Z c y) (hs : ¬Stable c.1) :
    ∃ y', Inv net ω Z (next net c) y' ∧
      potential ω Z (next net c).1 y' < potential ω Z c.1 y := by
  have hex : ∃ i, 0 < actives (c.1 i) := by
    simpa [Stable, Nat.pos_iff_ne_zero] using hs
  have hnext : next net c = act net hex.choose c := dite_eq_left hex
  rw [hnext]
  have hi := hex.choose_spec
  generalize hex.choose = i at hi ⊢
  obtain ⟨hy0, hyZ, hlet, hbit, hconf⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, c.1 i = some k := by
    cases hc : c.1 i with
    | none => simp [hc, actives] at hi
    | some k => exact ⟨k, rfl⟩
  have hk0 : 0 < k := by simpa [hk, actives] using hi
  have hkz := ((hconf i).2 k hk).1
  have hbit0 : c.2.2 i 0 = ω.2 i (1 + net.arr ω.1 y i) := by simpa using hbit i 0
  unfold act
  split_ifs with hc
  · -- the particle falls asleep
    obtain ⟨hc1, hc2⟩ := hc
    have hk1 : k = 1 := by simpa [hk, actives] using hc1
    have hsl : attempt c.1 i = Function.update c.1 i none := by
      simp [attempt, hk, hk1, sleepTry]
    refine ⟨y, ⟨hy0, hyZ, hlet, hbit, fun j => ?_⟩, ?_⟩
    · simp only [hsl]
      rcases eq_or_ne j i with rfl | hj
      · refine ⟨fun _ => ⟨by omega, hbit0 ▸ hc2⟩, fun m hm => ?_⟩
        simp at hm
      · simpa [Function.update_of_ne hj] using hconf j
    · unfold potential
      simp only [hsl]
      refine Int.add_lt_add_left (Finset.sum_lt_sum (fun j _ => ?_)
        ⟨i, Finset.mem_univ i, by simp [hk]⟩) _
      rcases eq_or_ne j i with rfl | hj
      · simp [hk]
      · simp [Function.update_of_ne hj]
  · -- the particle jumps
    have ha : c.2.1 i 0 = ω.1 i (y i + 1) := by simpa using hlet i 0
    have hlt : y i + 1 ≤ dep ω.2 Z i := by
      by_contra hcon
      have hyi : y i = dep ω.2 Z i := le_antisymm (hyZ i) (by omega)
      have h1 : net.arr ω.1 y i ≤ net.arr ω.1 (dep ω.2 Z) i := Least.arr_mono net ω.1 hyZ i
      have h2 : 1 + net.arr ω.1 (dep ω.2 Z) i ≤ Z i := hZ i
      have h3 : dep ω.2 Z i = Z i - if ω.2 i (Z i) then 1 else 0 := rfl
      have hb : ω.2 i (Z i) = true := by
        by_contra hb
        rw [ite_eq_right hb] at h3
        omega
      rw [ite_eq_left hb] at h3
      have hz : 1 + net.arr ω.1 y i = Z i := by omega
      have hk1 : k = 1 := by omega
      exact hc ⟨by simp [hk, hk1, actives], by rw [hbit0, hz]; exact hb⟩
    set o := net.head i (c.2.1 i 0) with ho
    set y' : V → ℤ := y + Pi.single i 1 with hy'
    have harr : ∀ j, net.arr ω.1 y' j = net.arr ω.1 y j + if o = some j then 1 else 0 := by
      intro j
      rw [hy', arr_step, ho, ha]
    have hy'i : ∀ j, y' j = y j + if j = i then 1 else 0 := fun j => by
      simp [hy', Pi.single_apply]
    have hle : ∀ j, leave c.1 i j = if j = i then some (k - 1) else c.1 j := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [leave, hk, actives]
      · simp [leave, hj]
    -- after the particle has left and before it arrives
    have hm : ∀ j, (leave c.1 i j = none →
          1 + net.arr ω.1 y j - y' j = 1 ∧ ω.2 j (1 + net.arr ω.1 y j) = true) ∧
        ∀ m : ℕ, leave c.1 i j = some m → (m : ℤ) = 1 + net.arr ω.1 y j - y' j ∧
          (m = 0 → ω.2 j (1 + net.arr ω.1 y j) = false) := by
      intro j
      rw [hle, hy'i]
      rcases eq_or_ne j i with rfl | hj
      · simp only [ite_true]
        refine ⟨by simp, fun m hm => ?_⟩
        obtain rfl : k - 1 = m := by simpa using hm
        refine ⟨by omega, fun h0 => ?_⟩
        have hk1 : k = 1 := by omega
        rw [← hbit0]
        exact Bool.eq_false_iff.2 fun hb => hc ⟨by simp [hk, hk1, actives], hb⟩
      · simpa [hj] using hconf j
    refine ⟨y', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro j
      have := hy0 j
      rw [hy'i]
      simp only [Pi.zero_apply] at this ⊢
      split_ifs <;> omega
    · intro j
      rw [hy'i]
      split_ifs with hj
      · rw [hj]; exact hlt
      · simpa using hyZ j
    · intro j m
      show shiftAt i c.2.1 j m = ω.1 j (y' j + m + 1)
      rcases eq_or_ne j i with rfl | hj
      · simp only [shiftAt, Function.update_self, hy'i, ite_true]
        rw [hlet]
        push_cast
        ring_nf
      · simp only [shiftAt, Function.update_of_ne hj, hy'i, ite_eq_right hj, add_zero]
        exact hlet j m
    · intro j m
      show (o.elim c.2.2 fun l => shiftAt (β := fun _ => Bool) l c.2.2) j m
        = ω.2 j (1 + net.arr ω.1 y' j + m)
      have key : (o.elim c.2.2 fun l => shiftAt (β := fun _ => Bool) l c.2.2) j m
          = c.2.2 j (m + if o = some j then 1 else 0) := by
        cases o with
        | none => simp
        | some l =>
          rcases eq_or_ne j l with rfl | hj
          · simp [shiftAt]
          · simp [shiftAt, Function.update_of_ne hj, hj.symm]
      rw [key, hbit, harr]
      split_ifs <;> push_cast <;> ring_nf
    · intro j
      show (moveTo c.1 i o j = none → _) ∧ ∀ m : ℕ, moveTo c.1 i o j = some m → _
      rw [moveTo_apply, harr]
      by_cases hoj : o = some j
      · simp only [ite_eq_left hoj]
        cases hmj : leave c.1 i j with
        | none =>
          have := ((hm j).1 hmj).1
          refine ⟨by simp [arrive], fun m h => ?_⟩
          obtain rfl : 2 = m := by simpa [arrive] using h
          exact ⟨by push_cast; omega, by simp⟩
        | some l =>
          have := ((hm j).2 l hmj).1
          refine ⟨by simp [arrive], fun m h => ?_⟩
          obtain rfl : l + 1 = m := by simpa [arrive] using h
          exact ⟨by push_cast; omega, by simp⟩
      · simpa only [ite_eq_right hoj, add_zero] using hm j
    · unfold potential
      have h1 : ∑ j, (dep ω.2 Z j - y' j) = ∑ j, (dep ω.2 Z j - y j) - 1 := by
        simp only [hy'i, ← sub_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
      have h2 : ∑ j, (if moveTo c.1 i o j = none then (0 : ℤ) else 1)
          ≤ ∑ j, ((if c.1 j = none then 0 else 1) + if o = some j then 1 else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hoj : o = some j
        · rw [ite_eq_left hoj]
          split_ifs <;> omega
        · rw [moveTo_apply, ite_eq_right hoj, ite_eq_right hoj, add_zero, hle]
          rcases eq_or_ne j i with rfl | hj
          · simp [hk]
          · simp [hj]
      have h3 : ∑ j, (if o = some j then (1 : ℤ) else 0) ≤ 1 := by
        cases o with
        | none => simp
        | some l => simp
      rw [Finset.sum_add_distrib] at h2
      dsimp only
      rw [h1]
      omega

end Chain

end ArwStacks
