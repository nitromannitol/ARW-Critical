import LongRange.StageBReleasePoly
import Mathlib.LinearAlgebra.Lagrange

/-!
**The coefficients of the release, assembled** (lines 184-186): polynomials of bounded degree,
translation invariant, with bounded norm per site.

The coefficient of a set is a polynomial in `p` and in `r` of degree at most `deg`, so it is
recovered from its values at `deg + 1` fixed points of `[0, 1]` in each variable. At these points the
sum over the sets through one site is bounded, and so is the sum of the absolute values of the
monomial coefficients.
-/

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release
namespace AsmRows

noncomputable section

/-- The interpolation points in `[0, 1]`. -/
def node (n : ℕ) (k : Fin (n + 1)) : ℝ := (k : ℝ) / (n + 1)

/-- The monomial coefficients of the Lagrange basis on these points. -/
def lw (n : ℕ) (k : Fin (n + 1)) (i : ℕ) : ℝ := (Lagrange.basis Finset.univ (node n) k).coeff i

lemma node_mem (n : ℕ) (k : Fin (n + 1)) : node n k ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨by unfold node; positivity, ?_⟩
  unfold node
  rw [div_le_one hn]
  exact_mod_cast k.2.le

lemma node_injOn (n : ℕ) : Set.InjOn (node n) (Finset.univ : Finset (Fin (n + 1))) := by
  intro a _ b _ h
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold node at h
  rw [div_left_inj' hn] at h
  exact Fin.ext (by exact_mod_cast h)

lemma interp_one (n : ℕ) (f : ℝ → ℝ) (hf : IsPoly n f) (t : ℝ) :
    f t = ∑ k, f (node n k) * ∑ i ∈ Finset.range (n + 1), lw n k i * t ^ i := by
  obtain ⟨Q, hQn, hQ⟩ := hf
  have hd : Q.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    refine (Polynomial.degree_le_of_natDegree_le hQn).trans_lt ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self n
  have h := Lagrange.eq_interpolate (node_injOn n) hd
  rw [hQ t]
  conv_lhs => rw [h]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (Lagrange.basis Finset.univ (node n) k).natDegree < n + 1 := by
    rw [Lagrange.natDegree_basis (node_injOn n) (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]
    omega
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← hQ, Polynomial.eval_eq_sum_range' hk]
  rfl

lemma sum_swap_pairs {α β : Type*} (I : Finset α) (K : Finset β) (g : α → α → β → β → ℝ) :
    ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ K, ∑ l ∈ K, g i j k l =
      ∑ k ∈ K, ∑ l ∈ K, ∑ i ∈ I, ∑ j ∈ I, g i j k l := by
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]

/-- The monomial coefficients of a function of two variables, from its values at the points. -/
def coeffs (n : ℕ) (F : ℝ → ℝ → ℝ) (i j : ℕ) : ℝ :=
  ∑ k, ∑ l, lw n k i * lw n l j * F (node n k) (node n l)

/-- Interpolation in two variables. -/
lemma interp_two (n : ℕ) (F : ℝ → ℝ → ℝ) (h1 : ∀ r, IsPoly n fun p => F p r)
    (h2 : ∀ p, IsPoly n (F p)) (p r : ℝ) : F p r = polyTwo (coeffs n F) n p r := by
  have e : F p r = ∑ k, ∑ l, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      lw n k i * lw n l j * F (node n k) (node n l) * p ^ i * r ^ j := by
    rw [interp_one n (fun p => F p r) (h1 r) p]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [interp_one n (F (node n k)) (h2 _) r, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  unfold polyTwo coeffs
  simp only [Finset.sum_mul]
  exact (sum_swap_pairs _ _ fun i j k l =>
    lw n k i * lw n l j * F (node n k) (node n l) * p ^ i * r ^ j).symm

/-- The total size of the basis coefficients. -/
def lwSum (n : ℕ) (k : Fin (n + 1)) : ℝ := ∑ i ∈ Finset.range (n + 1), |lw n k i|

lemma lwSum_nonneg (n : ℕ) (k : Fin (n + 1)) : 0 ≤ lwSum n k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The norm of the monomial coefficients, from the values at the points. -/
lemma coeffs_le (n : ℕ) (F : ℝ → ℝ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), |coeffs n F i j| ≤
      ∑ k, ∑ l, lwSum n k * lwSum n l * |F (node n k) (node n l)| := by
  have h : ∀ i j, |coeffs n F i j| ≤
      ∑ k, ∑ l, |lw n k i| * |lw n l j| * |F (node n k) (node n l)| := by
    intro i j
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_mul]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
  rw [sum_swap_pairs]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  unfold lwSum
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm

end

end AsmRows

open AsmRows in
theorem PolyAsmPiece_holds : PolyAsmPiece := by
  intro hShift hBound hDeg hQ hF hC hS hSB _ lam hlam q hq c _
  obtain ⟨deg, hdeg⟩ := hDeg hQ hF hC hS q (2 * q)
  obtain ⟨B₀, hB₀, hbound⟩ := hBound hS hSB lam hlam q hq
  have hs : sOf lam ≠ 0 := by
    unfold sOf
    exact (div_pos hlam (by linarith)).ne'
  refine ⟨deg, B₀ * (∑ k, lwSum deg k) ^ 2, 1, one_pos, ?_⟩
  intro V _ _ _ P ε hK _
  refine ⟨fun A => coeffs deg fun p r => coef q P (sOf lam) p r (2 * q) A, ?_, ?_, ?_⟩
  · intro A p r
    have h := hdeg V P (sOf lam) hs hK.shift hK.sum A
    exact interp_two deg (fun p r => coef q P (sOf lam) p r (2 * q) A) h.1 h.2 p r
  · intro A z i j
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [hShift.2 V P (sOf lam) _ _ q (2 * q) z hK.shift A]
  · intro v
    refine (Finset.sum_le_sum fun A _ =>
      coeffs_le deg fun p r => coef q P (sOf lam) p r (2 * q) A).trans ?_
    rw [Finset.sum_comm, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← Finset.mul_sum, mul_comm B₀]
    exact mul_le_mul_of_nonneg_left
      (hbound V P _ _ hK.nonneg hK.sum hK.shift (node_mem deg k) (node_mem deg l) v)
      (mul_nonneg (lwSum_nonneg _ _) (lwSum_nonneg _ _))

end Release
end StageB
end ArwLongrange
