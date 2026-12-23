/-
The determinant of `I - P` as a sum over the choices of one letter per site: a choice with a directed
cycle contributes `0`, a choice without one contributes its probability.
-/
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Block
import ArwStacks.Sampler

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

namespace ArwStacks

universe u v

namespace Tail

/-! ### The determinant as a sum over the choices of one letter per site -/

section Det

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- One letter per site, and no directed cycle. -/
def Acy (c : V → Option V) : Prop :=
  ∀ C : Finset V, C.Nonempty → ∃ i ∈ C, ∀ j ∈ C, c i ≠ some j

/-- The row of `I - P` which belongs to one letter. -/
def row (i : V) (a : Option V) : V → ℝ :=
  fun j => (if i = j then 1 else 0) - (if a = some j then 1 else 0)

lemma det_row_of_acy (c : V → Option V) (hc : Acy c) :
    (Matrix.of fun i => row i (c i)).det = 1 := by
  set f : Option V → Option V := fun o => o.bind c with hf
  have hdie : ∀ i : V, ∃ n, f^[n] (some i) = none := by
    intro i
    by_contra h
    push Not at h
    set C : Finset V := Finset.univ.filter fun j => ∃ n, f^[n] (some i) = some j with hC
    have hne : C.Nonempty := ⟨i, by simp [hC]; exact ⟨0, rfl⟩⟩
    obtain ⟨j, hj, hout⟩ := hc C hne
    obtain ⟨n, hn⟩ := (Finset.mem_filter.1 hj).2
    have hstep : f^[n + 1] (some i) = c j := by
      rw [Function.iterate_succ_apply', hn]
      rfl
    cases hcj : c j with
    | none => exact h (n + 1) (hstep.trans hcj)
    | some l =>
      refine hout l (Finset.mem_filter.2 ⟨Finset.mem_univ _, n + 1, hstep.trans hcj⟩) hcj
  set rk : V → ℕ := fun i => Nat.find (hdie i) with hrk
  have hdec : ∀ i j, c i = some j → rk j < rk i := by
    intro i j hij
    have h1 : f^[rk i] (some i) = none := Nat.find_spec (hdie i)
    cases hr : rk i with
    | zero => rw [hr] at h1; simp at h1
    | succ n =>
      rw [hr, Function.iterate_succ_apply] at h1
      have h2 : f (some i) = some j := hij
      rw [h2] at h1
      exact Nat.lt_succ_of_le (Nat.find_min' (hdie j) h1)
  set M : Matrix V V ℝ := Matrix.of fun i => row i (c i) with hM
  have htri : M.BlockTriangular fun i => OrderDual.toDual (rk i) := by
    intro i j h
    have h' : rk i < rk j := h
    have h1 : i ≠ j := fun e => by rw [e] at h'; exact lt_irrefl _ h'
    have h2 : c i ≠ some j := fun e => lt_asymm h' (hdec i j e)
    simp [hM, row, h1, h2]
  rw [htri.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have h1 : M.toSquareBlock (fun i => OrderDual.toDual (rk i)) a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hr : rk i = rk j := OrderDual.toDual.injective (hi.trans hj.symm)
    have h2 : c i ≠ some j := fun e => (hdec i j e).ne hr.symm
    simp [Matrix.toSquareBlock_def, hM, row, h2, Matrix.one_apply]
  rw [h1, Matrix.det_one]

lemma det_row_of_not_acy (c : V → Option V) (hc : ¬ Acy c) :
    (Matrix.of fun i => row i (c i)).det = 0 := by
  set f : Option V → Option V := fun o => o.bind c with hf
  set v : V → ℝ := fun j => if ∀ n, f^[n] (some j) ≠ none then 1 else 0 with hv
  have hv0 : v ≠ 0 := by
    unfold Acy at hc
    push Not at hc
    obtain ⟨C, ⟨i, hi⟩, hcl⟩ := hc
    have h : ∀ n, ∃ j ∈ C, f^[n] (some i) = some j := by
      intro n
      induction n with
      | zero => exact ⟨i, hi, rfl⟩
      | succ n ih =>
        obtain ⟨j, hj, hn⟩ := ih
        obtain ⟨l, hl, hjl⟩ := hcl j hj
        refine ⟨l, hl, ?_⟩
        rw [Function.iterate_succ_apply', hn]
        exact hjl
    intro h0
    have h1 : v i = 0 := congrFun h0 i
    have h2 : ∀ n, f^[n] (some i) ≠ none := by
      intro n
      obtain ⟨j, -, hj⟩ := h n
      rw [hj]
      simp
    simp only [hv, ite_eq_left h2] at h1
    exact one_ne_zero h1
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, ?_⟩
  funext i
  have hmul : (Matrix.of fun i => row i (c i)).mulVec v i
      = v i - ∑ j, (if c i = some j then v j else 0) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, row, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hmul, Pi.zero_apply]
  cases hci : c i with
  | none =>
    have h1 : v i = 0 := by
      refine ite_eq_right fun h => h 1 ?_
      exact hci
    simp [h1]
  | some j =>
    have h1 : v i = v j := by
      have hiff : (∀ n, f^[n] (some i) ≠ none) ↔ (∀ n, f^[n] (some j) ≠ none) := by
        have hstep : ∀ n, f^[n + 1] (some i) = f^[n] (some j) := by
          intro n
          rw [Function.iterate_succ_apply]
          exact congrArg _ hci
        constructor
        · intro h n
          rw [← hstep]
          exact h (n + 1)
        · intro h n
          cases n with
          | zero => simp
          | succ n =>
            rw [hstep]
            exact h n
      simp only [hv, hiff]
    simp [h1]

/-- The probability that the chosen letters have no cycle is `det (I - P)`. -/
lemma sum_acy (p : V → Option V → ℝ) (hp : ∀ i, ∑ a, p i a = 1) :
    ∑ c : V → Option V, (if Acy c then ∏ i, p i (c i) else 0)
      = (1 - Matrix.of fun i j => p i (some j)).det := by
  have hrow : (1 - Matrix.of fun i j => p i (some j))
      = Matrix.of fun i => ∑ a, p i a • row i a := by
    ext i j
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.of_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, row, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    split
    · rw [hp]
    · rw [Finset.sum_const_zero]
  rw [hrow]
  have h := (Matrix.detRowAlternating (R := ℝ) (n := V)).toMultilinearMap.map_sum
    (fun i a => p i a • row i a)
  change _ = Matrix.detRowAlternating (fun i => ∑ a, p i a • row i a)
  rw [show Matrix.detRowAlternating (fun i => ∑ a, p i a • row i a)
      = ∑ c : V → Option V, Matrix.detRowAlternating (fun i => p i (c i) • row i (c i)) from h]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h2 := (Matrix.detRowAlternating (R := ℝ) (n := V)).toMultilinearMap.map_smul_univ
    (fun i => p i (c i)) (fun i => row i (c i))
  rw [show Matrix.detRowAlternating (fun i => p i (c i) • row i (c i))
      = (∏ i, p i (c i)) • (Matrix.of fun i => row i (c i)).det from h2]
  split
  · rename_i hc
    rw [det_row_of_acy c hc, smul_eq_mul, mul_one]
  · rename_i hc
    rw [det_row_of_not_acy c hc, smul_zero]

end Det

end Tail

end ArwStacks
