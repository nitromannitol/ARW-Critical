/-
The finite chain on the stacks, run from the state `x + t` (l.374, l.439-447): the start satisfies
the invariant, and one instruction at an unstable state keeps it and lowers the potential.
-/
import ArwStacks.RestCut

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

namespace Rest

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)]
  [∀ i, MeasurableSpace (A i)] in
private lemma start_inv (net : Net V A) (ω : Env A) (t : V → ℕ) (Z : V → ℤ) (hZ : 0 ≤ dL ω.2 Z) :
    InvAt net ω t Z (initConf (fun i => ω.2 i 0) t, fwdAt t ω) 0 := by
  have harr : ∀ j, net.arr ω.1 0 j = 0 := fun j => by simp [Net.arr, Compare.count_zero]
  refine ⟨le_rfl, hZ, fun i k => by simp [fwdAt], fun i k => by simp [fwdAt, harr], fun i => ?_⟩
  have hb : bit ω.2 0 i = if ω.2 i 0 then 1 else 0 := rfl
  simp only [initConf, harr, Pi.zero_apply, add_zero, sub_zero, hb]
  by_cases ht : t i = 0
  · by_cases h0 : ω.2 i 0 = true <;> simp [ht, h0]
  · refine ⟨by simp [ht], fun k hk => ?_⟩
    rw [ite_eq_right ht, Option.some.injEq] at hk
    refine ⟨?_, fun h => by omega⟩
    subst hk
    push_cast
    split_ifs <;> simp

/-- A particle which does not fall asleep still has a jump below `dL Z`. -/
private lemma jump_bound (net : Net V A) (ω : Env A) (t : V → ℕ) (Z : V → ℤ)
    (hZ : ∀ j, (t j : ℤ) ≤ net.H ω Z j) (y : V → ℤ) (hyZ : y ≤ dL ω.2 Z) (i : V) (k : ℕ)
    (hk0 : 0 < k) (hk : (k : ℤ) = t i + bit ω.2 0 i + net.arr ω.1 y i - y i)
    (hc : ¬(k = 1 ∧ ω.2 i (t i + net.arr ω.1 y i) = true)) : y i + 1 ≤ dL ω.2 Z i := by
  by_contra hcon
  have hyi : y i = dL ω.2 Z i := le_antisymm (hyZ i) (by omega)
  have h1 : net.arr ω.1 y i ≤ net.arr ω.1 (dL ω.2 Z) i := Least.arr_mono net ω.1 hyZ i
  have h2 : (t i : ℤ) ≤ Z i - net.arr ω.1 (dL ω.2 Z) i := hZ i
  have h3 : dL ω.2 Z i = (Z i - if ω.2 i (Z i) then 1 else 0) - (0 - bit ω.2 0 i) := rfl
  have hb : ω.2 i (Z i) = true := by
    by_contra hb
    rw [ite_eq_right hb] at h3
    omega
  rw [ite_eq_left hb] at h3
  have hz : (t i : ℤ) + net.arr ω.1 y i = Z i := by omega
  exact hc ⟨by omega, by rw [hz]; exact hb⟩

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)]
  [∀ i, MeasurableSpace (A i)] in
private lemma sleep_step (net : Net V A) (ω : Env A) (t : V → ℕ) (Z : V → ℤ)
    (c : Conf V × Chain.Fwd A) (y : V → ℤ) (h : InvAt net ω t Z c y) (i : V)
    (hk : c.1 i = some 1) (hb : ω.2 i (t i + net.arr ω.1 y i) = true) :
    InvAt net ω t Z (attempt c.1 i, c.2) y ∧ potAt ω Z (attempt c.1 i) y < potAt ω Z c.1 y := by
  obtain ⟨hy0, hyZ, hlet, hbit, hconf⟩ := h
  have hsl : attempt c.1 i = Function.update c.1 i none := by simp [attempt, hk, sleepTry]
  have hkz := ((hconf i).2 1 hk).1
  push_cast at hkz
  refine ⟨⟨hy0, hyZ, hlet, hbit, fun j => ?_⟩, ?_⟩
  · simp only [hsl]
    rcases eq_or_ne j i with rfl | hj
    · refine ⟨fun _ => ⟨by omega, hb⟩, fun m hm => ?_⟩
      simp at hm
    · simpa [Function.update_of_ne hj] using hconf j
  · unfold potAt
    simp only [hsl]
    refine Int.add_lt_add_left (Finset.sum_lt_sum (fun j _ => ?_)
      ⟨i, Finset.mem_univ i, by simp [hk]⟩) _
    rcases eq_or_ne j i with rfl | hj
    · simp [hk]
    · simp [Function.update_of_ne hj]

/-- The unread letters and bits after a jump from `i`. -/
private lemma fwd_step (net : Net V A) (ω : Env A) (t : V → ℕ) (y : V → ℤ) (w : Chain.Fwd A)
    (hlet : ∀ i (k : ℕ), w.1 i k = ω.1 i (y i + k + 1))
    (hbit : ∀ i (k : ℕ), w.2 i k = ω.2 i (t i + net.arr ω.1 y i + k)) (i : V) :
    (∀ j (m : ℕ), (Chain.adv net i (w.1 i 0) w).1 j m
        = ω.1 j ((y + Pi.single i 1 : V → ℤ) j + m + 1)) ∧
      ∀ j (m : ℕ), (Chain.adv net i (w.1 i 0) w).2 j m
        = ω.2 j (t j + net.arr ω.1 (y + Pi.single i 1) j + m) := by
  have ha : w.1 i 0 = ω.1 i (y i + 1) := by simpa using hlet i 0
  refine ⟨fun j m => ?_, fun j m => ?_⟩
  · show Chain.shiftAt i w.1 j m = _
    rcases eq_or_ne j i with rfl | hj
    · simp only [Chain.shiftAt, Function.update_self, Pi.add_apply, Pi.single_eq_same]
      rw [hlet]
      push_cast
      ring_nf
    · simp only [Chain.shiftAt, Function.update_of_ne hj, Pi.add_apply, Pi.single_eq_of_ne hj,
        add_zero]
      exact hlet j m
  · have key : (Chain.adv net i (w.1 i 0) w).2 j m
        = w.2 j (m + if net.head i (w.1 i 0) = some j then 1 else 0) := by
      unfold Chain.adv
      cases net.head i (w.1 i 0) with
      | none => simp
      | some l =>
        rcases eq_or_ne j l with rfl | hj
        · simp [Chain.shiftAt]
        · simp [Chain.shiftAt, Function.update_of_ne hj, hj.symm]
    rw [key, hbit, Chain.arr_step, ha]
    split_ifs <;> push_cast <;> ring_nf

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)]
  [∀ i, MeasurableSpace (A i)] in
/-- The configuration after a jump from `i`, with `a` arrivals before and after. -/
private lemma conf_jump (ω : Env A) (t : V → ℕ) (y a : V → ℤ) (η : Conf V) (i : V) (o : Option V)
    (k : ℕ) (hk : η i = some k) (hk0 : 0 < k)
    (hb : k = 1 → ω.2 i (t i + a i) = false)
    (hconf : ∀ j, (η j = none → t j + bit ω.2 0 j + a j - y j = 1 ∧ ω.2 j (t j + a j) = true) ∧
      ∀ m : ℕ, η j = some m →
        (m : ℤ) = t j + bit ω.2 0 j + a j - y j ∧ (m = 0 → ω.2 j (t j + a j) = false))
    (a' : V → ℤ) (ha' : ∀ j, a' j = a j + if o = some j then 1 else 0) (j : V) :
    (Chain.moveTo η i o j = none →
        t j + bit ω.2 0 j + a' j - (y + Pi.single i 1 : V → ℤ) j = 1 ∧ ω.2 j (t j + a' j) = true) ∧
      ∀ m : ℕ, Chain.moveTo η i o j = some m →
        (m : ℤ) = t j + bit ω.2 0 j + a' j - (y + Pi.single i 1 : V → ℤ) j ∧
          (m = 0 → ω.2 j (t j + a' j) = false) := by
  have hle : leave η i j = if j = i then some (k - 1) else η j := by
    rcases eq_or_ne j i with rfl | hj
    · simp [leave, hk, actives]
    · simp [leave, hj]
  have hy' : (y + Pi.single i 1 : V → ℤ) j = y j + if j = i then 1 else 0 := by
    simp [Pi.single_apply]
  -- after the particle has left and before it arrives
  have hm : (leave η i j = none →
        t j + bit ω.2 0 j + a j - (y + Pi.single i 1 : V → ℤ) j = 1 ∧ ω.2 j (t j + a j) = true) ∧
      ∀ m : ℕ, leave η i j = some m →
        (m : ℤ) = t j + bit ω.2 0 j + a j - (y + Pi.single i 1 : V → ℤ) j ∧
          (m = 0 → ω.2 j (t j + a j) = false) := by
    rw [hle, hy']
    rcases eq_or_ne j i with rfl | hj
    · simp only [ite_true]
      refine ⟨by simp, fun m hm => ?_⟩
      obtain rfl : k - 1 = m := by simpa using hm
      have h1 := ((hconf j).2 k hk).1
      exact ⟨by omega, fun h0 => hb (by omega)⟩
    · simpa [hj] using hconf j
  rw [Chain.moveTo_apply, ha']
  by_cases hoj : o = some j
  · simp only [ite_eq_left hoj]
    cases hmj : leave η i j with
    | none =>
      have := (hm.1 hmj).1
      refine ⟨by simp [arrive], fun m h => ?_⟩
      obtain rfl : 2 = m := by simpa [arrive] using h
      exact ⟨by push_cast; omega, by simp⟩
    | some l =>
      have := (hm.2 l hmj).1
      refine ⟨by simp [arrive], fun m h => ?_⟩
      obtain rfl : l + 1 = m := by simpa [arrive] using h
      exact ⟨by push_cast; omega, by simp⟩
  · simpa only [ite_eq_right hoj, add_zero] using hm

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)]
  [∀ i, MeasurableSpace (A i)] in
/-- A jump lowers the potential. -/
private lemma pot_jump (ω : Env A) (Z y : V → ℤ) (η : Conf V) (i : V) (o : Option V) (k : ℕ)
    (hk : η i = some k) :
    potAt ω Z (Chain.moveTo η i o) (y + Pi.single i 1) < potAt ω Z η y := by
  have h1 : ∑ j, (dL ω.2 Z j - (y + Pi.single i 1 : V → ℤ) j)
      = ∑ j, (dL ω.2 Z j - y j) - 1 := by
    simp only [Pi.add_apply, ← sub_sub, Finset.sum_sub_distrib, Finset.sum_pi_single',
      Finset.mem_univ, ite_true]
  have h2 : ∑ j, (if Chain.moveTo η i o j = none then (0 : ℤ) else 1)
      ≤ ∑ j, ((if η j = none then 0 else 1) + if o = some j then 1 else 0) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hoj : o = some j
    · rw [ite_eq_left hoj]
      split_ifs <;> omega
    · rw [Chain.moveTo_apply, ite_eq_right hoj, ite_eq_right hoj, add_zero]
      rcases eq_or_ne j i with rfl | hj
      · simp [leave, hk]
      · simp [leave, hj]
  have h3 : ∑ j, (if o = some j then (1 : ℤ) else 0) ≤ 1 := by
    cases o with
    | none => simp
    | some l => simp
  rw [Finset.sum_add_distrib] at h2
  unfold potAt
  rw [h1]
  omega

theorem PieceRunStep_holds : PieceRunStep.{u, v} := by
  intro V _ _ A _ _ _ net ω t Z hZ hdL
  refine ⟨start_inv net ω t Z hdL, fun c y h hs => ?_⟩
  have hex : ∃ i, 0 < actives (c.1 i) := by
    simpa [Stable, Nat.pos_iff_ne_zero] using hs
  have hnext : Chain.next net c = Chain.act net hex.choose c := dite_eq_left hex
  rw [hnext]
  have hi := hex.choose_spec
  generalize hex.choose = i at hi ⊢
  obtain ⟨k, hk⟩ : ∃ k, c.1 i = some k := by
    cases hc : c.1 i with
    | none => simp [hc, actives] at hi
    | some k => exact ⟨k, rfl⟩
  have hk0 : 0 < k := by simpa [hk, actives] using hi
  have hbit0 : c.2.2 i 0 = ω.2 i (t i + net.arr ω.1 y i) := by simpa using h.2.2.2.1 i 0
  unfold Chain.act
  split_ifs with hc
  · have hk1 : k = 1 := by simpa [hk, actives] using hc.1
    subst hk1
    exact ⟨y, sleep_step net ω t Z c y h i hk (hbit0 ▸ hc.2)⟩
  · obtain ⟨hy0, hyZ, hlet, hbit, hconf⟩ := h
    have hc' : ¬(k = 1 ∧ ω.2 i (t i + net.arr ω.1 y i) = true) := fun h' =>
      hc ⟨by simp [hk, h'.1, actives], by rw [hbit0]; exact h'.2⟩
    have hlt := jump_bound net ω t Z hZ y hyZ i k hk0 ((hconf i).2 k hk).1 hc'
    have ha : c.2.1 i 0 = ω.1 i (y i + 1) := by simpa using hlet i 0
    have harr : ∀ j, net.arr ω.1 (y + Pi.single i 1) j
        = net.arr ω.1 y j + if net.head i (c.2.1 i 0) = some j then 1 else 0 := fun j => by
      rw [Chain.arr_step, ha]
    have hfwd := fwd_step net ω t y c.2 hlet hbit i
    refine ⟨y + Pi.single i 1, ⟨fun j => ?_, fun j => ?_, hfwd.1, hfwd.2, fun j => ?_⟩,
      pot_jump ω Z y c.1 i _ k hk⟩
    · have h0 := hy0 j
      simp only [Pi.zero_apply, Pi.add_apply, Pi.single_apply] at h0 ⊢
      split_ifs <;> omega
    · rcases eq_or_ne j i with rfl | hj
      · simpa using hlt
      · simpa [hj] using hyZ j
    · exact conf_jump ω t y (net.arr ω.1 y) c.1 i _ k hk hk0
        (fun h1 => Bool.eq_false_iff.2 fun hb => hc' ⟨h1, hb⟩) hconf _ harr j

end Rest

end ArwStacks
