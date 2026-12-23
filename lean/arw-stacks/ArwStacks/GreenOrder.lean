/-
The entries of the Green matrix are nonnegative and largest on the diagonal of each column.
-/
import ArwStacks.Green
import ArwStacks.Restriction

open ArwMonotonicity ArwDensity
open scoped Matrix

namespace ArwStacks

namespace GreenBound

variable {d : ℕ}

lemma walk_row_sum_le (hd : 1 ≤ d) (V : Finset (Site d)) (i : V) : ∑ j, walk d V i j ≤ 1 := by
  have hd0 : (0 : ℝ) < 2 * (d : ℝ) := by
    have : 0 < d := hd
    positivity
  let f : Site d → ℝ := fun x => if x ∈ V then 1 else 0
  have h1 : ∑ j, walk d V i j = (walk d V *ᵥ fun j => f j) i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show f j = 1 from ite_eq_left j.2, mul_one]
  rw [h1, Restrict.walk_mulVec V f (fun x hx => ite_eq_right hx) i]
  unfold nbrAvg
  rw [div_le_one hd0]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun p _ => ?_).trans_eq ?_
  · change (if nbr (i : Site d) p ∈ V then (1 : ℝ) else 0) ≤ 1
    split <;> norm_num
  · simp [mul_comm]

lemma greenMat_eq_pot (V : Finset (Site d)) (i j : V) :
    greenMat d V i j = pot d V (Pi.single j 1) i := by
  unfold pot
  rw [Matrix.mulVec_single_one]
  rfl

end GreenBound

open GreenBound in
/-- The second and third inequalities of `l:green_basic`. -/
theorem GreenOrder_holds (d : ℕ) (hd : 1 ≤ d) (V : Finset (Site d)) (i j : V) :
    0 ≤ greenMat d V i j ∧ greenMat d V i j ≤ greenMat d V j j := by
  have : NeZero d := ⟨by omega⟩
  let u : V → ℝ := pot d V (Pi.single j 1)
  have heq : ∀ l, u l - (walk d V *ᵥ u) l = (Pi.single j (1 : ℝ) : V → ℝ) l :=
    fun l => Restrict.pot_eq V _ l
  have hu : ∀ l, 0 ≤ u l := by
    refine Restrict.nonneg_of_super V u fun l => ?_
    have h := heq l
    have h0 : (0 : ℝ) ≤ (Pi.single j (1 : ℝ) : V → ℝ) l := by
      rw [Pi.single_apply]
      split <;> norm_num
    linarith
  -- `min (u j - u) 0` is at least its average: at `j` it vanishes and elsewhere `u` is harmonic.
  let v : V → ℝ := fun l => min (u j - u l) 0
  have hv : ∀ l, 0 ≤ v l := by
    refine Restrict.nonneg_of_super V v fun l => ?_
    have h0 : (walk d V *ᵥ v) l ≤ 0 :=
      Finset.sum_nonpos fun k _ =>
        mul_nonpos_of_nonneg_of_nonpos (Restrict.walk_nonneg V l k) (min_le_right _ _)
    refine le_min ?_ h0
    by_cases hl : l = j
    · subst hl
      rwa [sub_self]
    · have h1 : (walk d V *ᵥ v) l ≤ ∑ k, walk d V l k * (u j - u k) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (min_le_left _ _) (Restrict.walk_nonneg V l k)
      have h2 : ∑ k, walk d V l k * (u j - u k)
          = (∑ k, walk d V l k) * u j - (walk d V *ᵥ u) l := by
        simp only [mul_sub, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct, Finset.sum_mul]
      have h3 : (∑ k, walk d V l k) * u j ≤ u j := by
        have := mul_le_mul_of_nonneg_right (walk_row_sum_le hd V l) (hu j)
        rwa [one_mul] at this
      have h4 := heq l
      rw [Pi.single_eq_of_ne hl] at h4
      linarith
  rw [greenMat_eq_pot, greenMat_eq_pot]
  have h := le_trans (hv i) (min_le_left _ _)
  exact ⟨hu i, sub_nonneg.1 h⟩

end ArwStacks
