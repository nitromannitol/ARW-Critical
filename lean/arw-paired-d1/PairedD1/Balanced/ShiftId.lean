/-
The shift identity of the two stacks (lines 423-427, proof 439-440, and line 822).
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import ArwStacks.CountCocycle

open Filter MeasureTheory ProbabilityTheory ArwStacks
open scoped Topology ENNReal NNReal

namespace ArwHyper

lemma ShiftId_cocycle (s : ℤ → Bool) (S : Set Bool) (a b : ℤ) :
    count (fun k => s (a + k)) S b = count s S (a + b) - count s S a := by
  rw [CountCocycle_holds.{0} s S a b]
  ring

/-- Every step is a left jump or a right jump. -/
lemma ShiftId_both (e : ℤ → Bool) (q : ℤ) : count e {false} q + count e {true} q = q := by
  classical
  have h : ∀ s : Finset ℤ, ((∑ k ∈ s, if e k = false then (1 : ℤ) else 0)
      + ∑ k ∈ s, if e k = true then (1 : ℤ) else 0) = s.card := by
    intro s
    rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases e k <;> simp
  have h1 := h (Finset.Ioc 0 q)
  have h2 := h (Finset.Ioc q 0)
  rw [Int.card_Ioc] at h1 h2
  simp only [count, Set.mem_singleton_iff]
  omega

lemma ShiftId_leftIdx {ω : LineEnv} (hω : GoodEnv ω) (s δ : ℤ) :
    ω.1 s (leftIdx (ω.1 s) δ) = false ∧ count (ω.1 s) {false} (leftIdx (ω.1 s) δ) = δ := by
  have hex := hω.2.1 s δ
  unfold leftIdx
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-! ### The shifted system of one interval -/

lemma ShiftId_arr_shift {m : ℕ} (E : Env (fun _ : Fin m => Bool)) (q y : Fin m → ℤ) (j : Fin m) :
    (lineZ m).arr (shift q q E).1 y j = (lineZ m).arr E.1 (q + y) j - (lineZ m).arr E.1 q j := by
  unfold Net.arr
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ShiftId_cocycle (E.1 i) _ (q i) (y i)

lemma ShiftId_dep_shift {m : ℕ} (E : Env (fun _ : Fin m => Bool)) (q z : Fin m → ℤ) :
    q + dep (shift q q E).2 z = dep E.2 (z + q) := by
  funext i
  simp only [dep, bit, shift, shiftBits, Pi.add_apply, Pi.sub_apply, add_comm (q i) (z i)]
  ring

lemma ShiftId_super {m : ℕ} (E : Env (fun _ : Fin m => Bool)) (q t z : Fin m → ℤ) :
    (lineZ m).Super (shift q q E) t z
      ↔ (lineZ m).Super E (t + q - (lineZ m).arr E.1 q) (z + q) := by
  refine forall_congr' fun j => ?_
  rw [ShiftId_arr_shift, ShiftId_dep_shift]
  simp only [Pi.add_apply, Pi.sub_apply]
  omega

lemma ShiftId_isLeast {m : ℕ} (E : Env (fun _ : Fin m => Bool)) (q t z1 : Fin m → ℤ)
    (h : IsLeast {z | (lineZ m).Super E (t + q - (lineZ m).arr E.1 q) z} z1) :
    IsLeast {z | (lineZ m).Super (shift q q E) t z} (z1 - q) := by
  constructor
  · show (lineZ m).Super (shift q q E) t (z1 - q)
    rw [ShiftId_super, sub_add_cancel]
    exact h.1
  · intro z hz
    have hz' : z1 ≤ z + q := h.2 ((ShiftId_super E q t z).1 hz)
    exact sub_le_iff_le_add.2 hz'

lemma ShiftId_least {V : Type} [Fintype V] {S : Set (V → ℤ)} {z : V → ℤ} (h : IsLeast S z) :
    least S = z := by
  unfold least
  have hex : ∃ z, IsLeast S z := ⟨z, h⟩
  rw [dite_eq_left hex]
  exact hex.choose_spec.unique h

lemma ShiftId_ysol {m : ℕ} (E : Env (fun _ : Fin m => Bool)) (q t : Fin m → ℤ)
    (h : ∃ z, IsLeast {z | (lineZ m).Super E (t + q - (lineZ m).arr E.1 q) z} z) :
    (lineZ m).ysol (shift q q E) t = (lineZ m).ysol E (t + q - (lineZ m).arr E.1 q) - q := by
  obtain ⟨z1, hz1⟩ := h
  have h1 : (lineZ m).zsol E (t + q - (lineZ m).arr E.1 q) = z1 := ShiftId_least hz1
  have h2 : (lineZ m).zsol (shift q q E) t = z1 - q := ShiftId_least (ShiftId_isLeast E q t z1 hz1)
  unfold Net.ysol
  rw [h1, h2]
  have h3 := ShiftId_dep_shift E q (z1 - q)
  rw [sub_add_cancel] at h3
  rw [← h3, add_sub_cancel_left]

/-- On a good environment every source on an interval has a least solution. -/
lemma ShiftId_exists {ω : LineEnv} (hω : GoodEnv ω) (u : ℤ) (m : ℕ) (t : Fin m → ℤ) :
    ∃ z, IsLeast {z | (lineZ m).Super (restr u m ω) t z} z := by
  set h : ℤ → ℤ := fun s => if hs : (s - u - 1).toNat < m then t ⟨_, hs⟩ else 0 with hh
  have e : srcAt h u m 0 0 = t := by
    funext i
    have hi : (u + 1 + (i.1 : ℤ) - u - 1).toNat = i.1 := by omega
    simp only [srcAt, ite_self, add_zero, hh]
    rw [dite_eq_left (show (u + 1 + (i.1 : ℤ) - u - 1).toNat < m by rw [hi]; exact i.2)]
    exact congrArg t (Fin.ext hi)
  have := hω.2.2 h u m 0 0
  rwa [e] at this

/-! ### The arrivals on the line -/

lemma ShiftId_arr {n : ℕ} (e : Dirs (fun _ : Fin n => Bool)) (y : Fin n → ℤ) (j : Fin n) :
    (lineZ n).arr e y j
      = (if h : 0 < j.1 then
          count (e ⟨j.1 - 1, by omega⟩) {true} (y ⟨j.1 - 1, by omega⟩) else 0)
        + (if h : j.1 + 1 < n then count (e ⟨j.1 + 1, h⟩) {false} (y ⟨j.1 + 1, h⟩) else 0) := by
  have key : ∀ i : Fin n, count (e i) {a | (lineZ n).head i a = some j} (y i)
      = (if i.1 + 1 = j.1 then count (e i) {true} (y i) else 0)
        + (if i.1 = j.1 + 1 then count (e i) {false} (y i) else 0) := by
    intro i
    have hj := j.2
    have ht : (lineZ n).head i true = some j ↔ i.1 + 1 = j.1 := by
      show (if h : i.1 + 1 < n then some (⟨i.1 + 1, h⟩ : Fin n) else none) = some j ↔ _
      split_ifs with h
      · simp [Fin.ext_iff]
      · simp only [false_iff]; omega
    have hf : (lineZ n).head i false = some j ↔ i.1 = j.1 + 1 := by
      show (if i.1 = 0 then none else
        some (⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin n)) = some j ↔ _
      split_ifs with h
      · simp only [false_iff]; omega
      · simp only [Option.some.injEq, Fin.ext_iff]; omega
    have h0 : count (e i) ∅ (y i) = 0 := by simp [count]
    by_cases h1 : i.1 + 1 = j.1
    · have h2 : ¬ i.1 = j.1 + 1 := by omega
      have hs : {a | (lineZ n).head i a = some j} = {true} := by
        ext a; cases a
        · simp [hf, h2]
        · simp [ht, h1]
      rw [hs, ite_eq_left h1, ite_eq_right h2, add_zero]
    by_cases h2 : i.1 = j.1 + 1
    · have hs : {a | (lineZ n).head i a = some j} = {false} := by
        ext a; cases a
        · simp only [Set.mem_ofPred_eq, hf, Set.mem_singleton_iff, iff_true]; exact h2
        · simp only [Set.mem_ofPred_eq, ht, Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
          exact h1
      rw [hs, ite_eq_right h1, ite_eq_left h2, zero_add]
    · have hs : {a | (lineZ n).head i a = some j} = ∅ := by
        ext a; cases a
        · simp [hf, h2]
        · simp [ht, h1]
      rw [hs, h0, ite_eq_right h1, ite_eq_right h2, add_zero]
  unfold Net.arr
  simp only [key, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single (⟨j.1 - 1, by omega⟩ : Fin n)]
      · exact ite_eq_left (show j.1 - 1 + 1 = j.1 by omega)
      · intro i _ hi
        exact ite_eq_right fun hc => hi (Fin.ext (show i.1 = j.1 - 1 by omega))
      · simp
    · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
  · split_ifs with h
    · rw [Finset.sum_eq_single (⟨j.1 + 1, h⟩ : Fin n)]
      · exact ite_eq_left rfl
      · intro i _ hi
        exact ite_eq_right fun hc => hi (Fin.ext hc)
      · simp
    · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

lemma ShiftId_flux (h h' : ℤ → ℤ) (u j : ℤ) (i : ℕ) :
    fluxAt h h' u j (i + 1) = fluxAt h h' u j i - (h' (u + i + 1) - h (u + i + 1)) := by
  unfold fluxAt
  have e : Finset.Ioc u (u + ((i + 1 : ℕ) : ℤ))
      = insert (u + (i : ℤ) + 1) (Finset.Ioc u (u + (i : ℤ))) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Ioc]
    push_cast
    omega
  rw [e, Finset.sum_insert (by simp)]
  ring

/-! ### The identity -/

theorem ShiftId_holds : ShiftId := by
  intro ω hω h h' u n d j
  set W := shiftEnv h h' u n d j ω with hW
  set Q : ℕ → ℤ := fun i => leftIdx (ω.1 (u + i + 1)) (dlt h h' u d j ω i) with hQ
  have hleft : ∀ s, ω.1 s (shiftAt h h' u n d j ω s) = false := by
    intro s
    unfold shiftAt
    split_ifs
    · exact (ShiftId_leftIdx hω _ _).1
    · exact hω.1 s
  have hsh : ∀ (u0 : ℤ) (m : ℕ), restr u0 m W
      = shift (fun i : Fin m => shiftAt h h' u n d j ω (u0 + 1 + i.1))
          (fun i : Fin m => shiftAt h h' u n d j ω (u0 + 1 + i.1)) (restr u0 m ω) :=
    fun u0 m => rfl
  refine ⟨⟨fun s => ?_, fun s δ => ?_, fun h0 u0 m a c => ?_⟩, fun a c => ?_⟩
  · show ω.1 s (shiftAt h h' u n d j ω s + 0) = false
    rw [add_zero]
    exact hleft s
  · set q := shiftAt h h' u n d j ω s with hq
    obtain ⟨q0, h1, h2⟩ := hω.2.1 s (δ + count (ω.1 s) {false} q)
    refine ⟨q0 - q, ?_, ?_⟩
    · show ω.1 s (q + (q0 - q)) = false
      rwa [add_sub_cancel]
    · show count (fun k => ω.1 s (q + k)) {false} (q0 - q) = δ
      rw [ShiftId_cocycle, add_sub_cancel, h2, add_sub_cancel_right]
  · rw [hsh]
    exact ⟨_, ShiftId_isLeast _ _ _ _ (ShiftId_exists hω u0 m _).choose_spec⟩
  have hqQ : ∀ i : ℕ, i < n → shiftAt h h' u n d j ω (u + 1 + (i : ℤ)) = Q i := by
    intro i hi
    have e1 : (u + 1 + (i : ℤ) - u - 1).toNat = i := by omega
    have e2 : u + 1 + (i : ℤ) = u + i + 1 := by ring
    unfold shiftAt
    rw [ite_eq_left (by omega), e1, e2]
  have hd : ∀ i, dlt h h' u d j ω (i + 1)
      = Q i - dlt h h' u d j ω i + fluxAt h h' u j (i + 1) := fun i => rfl
  have hd0 : dlt h h' u d j ω 0 = d := rfl
  have hf0 : fluxAt h h' u j 0 = j := by simp [fluxAt]
  have hL : ∀ i : ℕ, count (ω.1 (u + 1 + (i : ℤ))) {false} (Q i) = dlt h h' u d j ω i := by
    intro i
    rw [show u + 1 + (i : ℤ) = u + i + 1 by ring]
    exact (ShiftId_leftIdx hω _ _).2
  have hR : ∀ i : ℕ, count (ω.1 (u + 1 + (i : ℤ))) {true} (Q i) = Q i - dlt h h' u d j ω i := by
    intro i
    have := ShiftId_both (ω.1 (u + 1 + (i : ℤ))) (Q i)
    rw [hL i] at this
    omega
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [respS, outS, lt_irrefl, dite_false, hd0, hf0, Prod.mk_add_mk, Prod.mk.injEq]
    push_cast
    constructor <;> ring
  set E := restr u n ω with hE
  set q : Fin n → ℤ := fun i => shiftAt h h' u n d j ω (u + 1 + i.1) with hq
  have hqi : ∀ i : Fin n, q i = Q i.1 := fun i => hqQ i.1 i.2
  have ht : srcAt h u n a c + q - (lineZ n).arr E.1 q
      = srcAt h' u n (a + d - j) (c + dlt h h' u d j ω n) := by
    funext k
    obtain ⟨k, hk⟩ := k
    have hE1 : ∀ (i : ℕ) (hi : i < n), E.1 ⟨i, hi⟩ = ω.1 (u + 1 + (i : ℤ)) := fun i hi => rfl
    have hflux := ShiftId_flux h h' u j k
    rw [show u + (k : ℤ) + 1 = u + 1 + k by ring] at hflux
    have hk1 := hd k
    simp only [Pi.sub_apply, Pi.add_apply, ShiftId_arr, srcAt, hqi, hE1, hR, hL]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      by_cases h1 : 0 + 1 < n
      · have h2 : ¬ 0 + 1 = n := by omega
        simp only [lt_irrefl, dite_false, dite_eq_left h1, ite_true, ite_eq_right h2]
        omega
      · have h2 : 0 + 1 = n := by omega
        have h3 : dlt h h' u d j ω n = dlt h h' u d j ω (0 + 1) := by rw [h2]
        simp only [lt_irrefl, dite_false, dite_eq_right h1, ite_true, ite_eq_left h2]
        omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk0 := hd k'
      have h4 : ¬ k' + 1 = 0 := by omega
      simp only [dite_eq_left h0, ite_eq_right h4, Nat.add_sub_cancel]
      by_cases h1 : k' + 1 + 1 < n
      · have h2 : ¬ k' + 1 + 1 = n := by omega
        simp only [dite_eq_left h1, ite_eq_right h2]
        omega
      · have h2 : k' + 1 + 1 = n := by omega
        have h3 : dlt h h' u d j ω n = dlt h h' u d j ω (k' + 1 + 1) := by rw [h2]
        simp only [dite_eq_right h1, ite_eq_left h2]
        omega
  have hex := ShiftId_exists hω u n (srcAt h u n a c + q - (lineZ n).arr E.1 q)
  have hy : ysolS h W u n a c
      = ysolS h' ω u n (a + d - j) (c + dlt h h' u d j ω n) - q := by
    unfold ysolS
    rw [hsh u n, ShiftId_ysol _ _ _ hex, ht]
  set y' := ysolS h' ω u n (a + d - j) (c + dlt h h' u d j ω n) with hy'
  have hW1 : ∀ (i : ℕ) (_ : i < n), W.1 (u + 1 + (i : ℤ))
      = fun k => ω.1 (u + 1 + (i : ℤ)) (Q i + k) := by
    intro i hi
    funext k
    show ω.1 _ (shiftAt h h' u n d j ω (u + 1 + (i : ℤ)) + k) = _
    rw [hqQ i hi]
  have hlast : u + (n : ℤ) = u + 1 + ((n - 1 : ℕ) : ℤ) := by omega
  have hfirst : u + 1 = u + 1 + ((0 : ℕ) : ℤ) := by simp
  have hn1 : n - 1 < n := by omega
  have hout1 : count (W.1 (u + 1)) {false} (ysolS h W u n a c ⟨0, hn⟩)
      = count (ω.1 (u + 1)) {false} (y' ⟨0, hn⟩) - d := by
    rw [hy, hfirst, hW1 0 hn, ShiftId_cocycle, hL 0, hd0, Pi.sub_apply, hqi]
    simp only [add_sub_cancel]
  have hout2 : count (W.1 (u + n)) {true} (ysolS h W u n a c ⟨n - 1, hn1⟩)
      = count (ω.1 (u + n)) {true} (y' ⟨n - 1, hn1⟩)
        - (Q (n - 1) - dlt h h' u d j ω (n - 1)) := by
    rw [hy, hlast, hW1 (n - 1) hn1, ShiftId_cocycle, hR (n - 1), Pi.sub_apply, hqi]
    simp only [add_sub_cancel]
  have hdn : dlt h h' u d j ω n
      = Q (n - 1) - dlt h h' u d j ω (n - 1) + fluxAt h h' u j n := by
    have := hd (n - 1)
    rwa [show n - 1 + 1 = n by omega] at this
  unfold respS outS
  rw [dite_eq_left hn, dite_eq_left hn, ← hy', hout1, hout2]
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · push_cast
    ring
  · rw [hdn]
    push_cast
    ring

end ArwHyper
