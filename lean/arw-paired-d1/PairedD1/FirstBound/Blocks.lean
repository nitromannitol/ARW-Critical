/-
Lines 405 to 408 of the text: the least solution on an interval, described by the fluxes across
its cuts. A configuration of arrivals is a supersolution exactly when at every site the source and
the two fluxes into the site do not exceed the arrivals there. Monotonicity, the restriction to a
subinterval and the comparison of two blocks all follow from this form.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.LimitFamily.OneCut

open MeasureTheory ArwStacks ArwDensity

namespace ArwHyper

namespace Lib_Blocks

/-- The flux to the right across the cut behind the site `u + k`, with left input `a`. -/
noncomputable def fr (ω : LineEnv) (u a : ℤ) (y : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k = 0 then a else count (ω.1 (u + k)) {true} (y (k - 1))

/-- The flux to the left across the same cut, on `m` sites with right input `c`. -/
noncomputable def fl (ω : LineEnv) (u : ℤ) (m : ℕ) (c : ℤ) (y : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k < m then count (ω.1 (u + k + 1)) {false} (y k) else c

/-- Departures at the arrivals `z`. -/
def dp (ω : LineEnv) (u : ℤ) (z : ℕ → ℤ) : ℕ → ℤ :=
  fun j => z j - if ω.2 (u + 1 + j) (z j) then 1 else 0

/-- `z` is a supersolution on the sites `u+1, ..., u+m`. -/
def IsSup (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) (z : ℕ → ℤ) : Prop :=
  ∀ j < m, h (u + 1 + j) + fr ω u a (dp ω u z) j + fl ω u m c (dp ω u z) (j + 1) ≤ z j

/-- The arrivals of the least solution, extended by zero. -/
noncomputable def zN (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) : ℕ → ℤ :=
  fun j => if hj : j < m then zsolS h ω u m a c ⟨j, hj⟩ else 0

lemma dp_le (ω : LineEnv) (u : ℤ) {z w : ℕ → ℤ} {j : ℕ} (h : z j ≤ w j) :
    dp ω u z j ≤ dp ω u w j := by
  unfold dp
  rcases Int.lt_or_eq_of_le h with e | e
  · split_ifs <;> omega
  · rw [e]

lemma fr_le (ω : LineEnv) (u : ℤ) {a a' : ℤ} {y y' : ℕ → ℤ} {k : ℕ} (ha : a ≤ a')
    (hy : k ≠ 0 → y (k - 1) ≤ y' (k - 1)) : fr ω u a y k ≤ fr ω u a' y' k := by
  unfold fr
  split_ifs with h0
  · exact ha
  · exact L2aAux.count_mono_le _ _ (hy h0)

lemma fl_le (ω : LineEnv) (u : ℤ) (m : ℕ) {c c' : ℤ} {y y' : ℕ → ℤ} {k : ℕ} (hc : c ≤ c')
    (hy : k < m → y k ≤ y' k) : fl ω u m c y k ≤ fl ω u m c' y' k := by
  unfold fl
  split_ifs with h0
  · exact L2aAux.count_mono_le _ _ (hy h0)
  · exact hc

lemma arr_line (m : ℕ) (e : Dirs (fun _ : Fin m => Bool)) (y : Fin m → ℤ) (j : Fin m) :
    (lineZ m).arr e y j
      = (if h : 0 < j.1 then count (e ⟨j.1 - 1, by omega⟩) {true} (y ⟨j.1 - 1, by omega⟩)
          else 0)
        + (if h : j.1 + 1 < m then count (e ⟨j.1 + 1, h⟩) {false} (y ⟨j.1 + 1, h⟩) else 0) := by
  have key : ∀ i : Fin m, count (e i) {a | (lineZ m).head i a = some j} (y i)
      = (if j.1 = i.1 + 1 then count (e i) {true} (y i) else 0)
        + (if j.1 + 1 = i.1 then count (e i) {false} (y i) else 0) := by
    intro i
    by_cases h1 : j.1 = i.1 + 1
    · have hs : {a : Bool | (lineZ m).head i a = some j} = {true} := by
        ext a
        rw [Set.mem_ofPred_eq, L2aAux.head_iff]
        cases a
        · simp only [Bool.cond_false, Set.mem_singleton_iff, Bool.false_eq_true, iff_false]; omega
        · simp only [Bool.cond_true, Set.mem_singleton_iff, iff_true]; exact h1
      rw [hs, ite_eq_left h1, ite_eq_right (by omega), add_zero]
    by_cases h2 : j.1 + 1 = i.1
    · have hs : {a : Bool | (lineZ m).head i a = some j} = {false} := by
        ext a
        rw [Set.mem_ofPred_eq, L2aAux.head_iff]
        cases a
        · simp only [Bool.cond_false, Set.mem_singleton_iff, iff_true]; exact h2
        · simp only [Bool.cond_true, Set.mem_singleton_iff, Bool.true_eq_false, iff_false]; exact h1
      rw [hs, ite_eq_right h1, ite_eq_left h2, zero_add]
    · have hs : {a : Bool | (lineZ m).head i a = some j} = ∅ := by
        ext a
        rw [Set.mem_ofPred_eq, L2aAux.head_iff]
        cases a
        · simp only [Bool.cond_false, Set.mem_empty_iff_false, iff_false]; exact h2
        · simp only [Bool.cond_true, Set.mem_empty_iff_false, iff_false]; exact h1
      rw [hs, ite_eq_right h1, ite_eq_right h2, add_zero, L2aAux.count_empty]
  unfold Net.arr
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [Fintype.sum_eq_single (⟨j.1 - 1, by omega⟩ : Fin m)]
      · rw [ite_eq_left (by simp only []; omega)]
      · intro i hi
        rw [ite_eq_right]
        intro e1
        apply hi
        apply Fin.ext
        simp only []
        omega
    · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
  · split_ifs with h
    · rw [Fintype.sum_eq_single (⟨j.1 + 1, h⟩ : Fin m)]
      · rw [ite_eq_left rfl]
      · intro i hi
        rw [ite_eq_right]
        intro e1
        apply hi
        apply Fin.ext
        exact e1.symm
    · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by have := i.2; omega)

lemma super_iff (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) (w : Fin m → ℤ)
    (z : ℕ → ℤ) (hw : ∀ i : Fin m, w i = z i.1) :
    (lineZ m).Super (restr u m ω) (srcAt h u m a c) w ↔ IsSup h ω u m a c z := by
  have hd : ∀ i : Fin m, dep (restr u m ω).2 w i = dp ω u z i.1 := by
    intro i
    simp only [dep, bit, Pi.sub_apply, restr, dp, hw]
  have key : ∀ j : Fin m,
      srcAt h u m a c j + (lineZ m).arr (restr u m ω).1 (dep (restr u m ω).2 w) j
        = h (u + 1 + j.1) + fr ω u a (dp ω u z) j.1 + fl ω u m c (dp ω u z) (j.1 + 1) := by
    intro j
    have hj := j.2
    have hL : (if j.1 = 0 then a else 0)
          + (if h : 0 < j.1 then count ((restr u m ω).1 ⟨j.1 - 1, by omega⟩) {true}
              (dep (restr u m ω).2 w ⟨j.1 - 1, by omega⟩) else 0)
        = fr ω u a (dp ω u z) j.1 := by
      unfold fr
      by_cases h0 : j.1 = 0
      · rw [ite_eq_left h0, ite_eq_left h0, dite_eq_right (by omega), add_zero]
      · rw [ite_eq_right h0, ite_eq_right h0, dite_eq_left (Nat.pos_of_ne_zero h0), zero_add, hd]
        have e : u + 1 + ((j.1 - 1 : ℕ) : ℤ) = u + (j.1 : ℤ) := by omega
        simp only [restr, e]
    have hR : (if j.1 + 1 = m then c else 0)
          + (if h : j.1 + 1 < m then count ((restr u m ω).1 ⟨j.1 + 1, h⟩) {false}
              (dep (restr u m ω).2 w ⟨j.1 + 1, h⟩) else 0)
        = fl ω u m c (dp ω u z) (j.1 + 1) := by
      unfold fl
      by_cases h1 : j.1 + 1 < m
      · rw [ite_eq_right (by omega), dite_eq_left h1, ite_eq_left h1, zero_add, hd]
        have e : u + 1 + ((j.1 + 1 : ℕ) : ℤ) = u + ((j.1 + 1 : ℕ) : ℤ) + 1 := by ring
        simp only [restr, e]
      · rw [ite_eq_left (by omega), dite_eq_right h1, ite_eq_right h1, add_zero]
    rw [arr_line, ← hL, ← hR]
    simp only [srcAt]
    ring
  constructor
  · intro H j hj
    have := H ⟨j, hj⟩
    rw [key, hw] at this
    exact this
  · intro H j
    rw [key, hw]
    exact H j.1 j.2

lemma least_spec {V : Type*} {S : Set (V → ℤ)} (hS : ∃ z, IsLeast S z) :
    IsLeast S (ArwStacks.least S) := by
  unfold ArwStacks.least
  rw [dite_eq_left hS]
  exact hS.choose_spec

/-- The least solution is a supersolution. -/
lemma zN_isSup {ω : LineEnv} (hω : SolEnv ω) (h : ℤ → ℤ) (u : ℤ) (m : ℕ) (a c : ℤ) :
    IsSup h ω u m a c (zN h ω u m a c) := by
  have hl := least_spec (hω u m (srcAt h u m a c))
  refine (super_iff h ω u m a c (zsolS h ω u m a c) _ fun i => ?_).1 hl.1
  simp only [zN, dite_eq_left i.2, Fin.eta]

/-- And it is below every supersolution. -/
lemma zN_le {ω : LineEnv} (hω : SolEnv ω) {h : ℤ → ℤ} {u : ℤ} {m : ℕ} {a c : ℤ} {w : ℕ → ℤ}
    (hw : IsSup h ω u m a c w) : ∀ j < m, zN h ω u m a c j ≤ w j := by
  intro j hj
  have hl := least_spec (hω u m (srcAt h u m a c))
  have := hl.2 ((super_iff h ω u m a c (fun i => w i.1) w fun _ => rfl).2 hw) ⟨j, hj⟩
  simpa only [zN, dite_eq_left hj, zsolS, Net.zsol] using this

lemma ysolS_eq (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) (j : ℕ) (hj : j < m) :
    ysolS h ω u m a c ⟨j, hj⟩ = dp ω u (zN h ω u m a c) j := by
  have e : ysolS h ω u m a c = dep (restr u m ω).2 (zsolS h ω u m a c) := rfl
  rw [e]
  simp only [dep, bit, Pi.sub_apply, restr, dp, zN, dite_eq_left hj]

lemma cutR_eq (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) (k : ℕ) (hk : k ≤ m) :
    cutR h ω u m a c k = fr ω u a (dp ω u (zN h ω u m a c)) k := by
  unfold cutR fr
  split_ifs with h0 h1
  · rfl
  · rw [ysolS_eq]
  · omega

lemma cutL_eq (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) (k : ℕ) :
    cutL h ω u m a c k = fl ω u m c (dp ω u (zN h ω u m a c)) k := by
  unfold cutL fl
  split_ifs with h0
  · rw [ysolS_eq]
  · rfl

/-- The outputs, also for the empty interval. -/
lemma outS_eq (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    outS h ω u m a c = (fl ω u m c (dp ω u (zN h ω u m a c)) 0,
      fr ω u a (dp ω u (zN h ω u m a c)) m) := by
  unfold outS fl fr
  split_ifs with h0 h1 h1
  · omega
  · rw [ysolS_eq, ysolS_eq]
    simp only [Nat.cast_zero, add_zero]
  · subst h1; rfl
  · omega

end Lib_Blocks

end ArwHyper
