/-
The product sines are eigenvectors of the walk killed on leaving the cube, with a spectral gap.
-/
import Incompressibility.Pieces
import ArwDensity.Invisible

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

variable {d : ℕ}

private lemma adj_iff_nbr (x y : Site d) : Adj x y ↔ ∃ p, y = nbr x p := by
  refine ⟨exists_nbr_of_adj, ?_⟩
  rintro ⟨p, rfl⟩
  exact adj_nbr x p

/-- The product sine on all sites. -/
private noncomputable def sineZ (r : ℕ) (k : Fin d → ℕ) (x : Site d) : ℝ :=
  ∏ i, Real.sin (Real.pi * (k i : ℝ) * ((x i : ℝ) + 1) / ((r : ℝ) + 1))

private lemma sineZ_out (r : ℕ) (k : Fin d → ℕ) (z : Site d) (hz : z ∈ cube d r)
    (p : Fin d × Bool) (hp : nbr z p ∉ cube d r) : sineZ r k (nbr z p) = 0 := by
  obtain ⟨i, s⟩ := p
  have hz' := Fintype.mem_piFinset.1 hz
  have hi : nbr z (i, s) i = -1 ∨ nbr z (i, s) i = r := by
    by_contra h
    push Not at h
    refine hp (Fintype.mem_piFinset.2 fun j => ?_)
    rcases eq_or_ne j i with rfl | hj
    · have h1 := Finset.mem_Ico.1 (hz' j)
      rw [Finset.mem_Ico]
      cases s <;> simp [nbr] at h ⊢ <;> omega
    · simpa [nbr, Function.update_of_ne hj] using hz' j
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rcases hi with h | h
  · rw [h]
    simp
  · rw [h]
    have h1 : Real.pi * (k i : ℝ) * (((r : ℤ) : ℝ) + 1) / ((r : ℝ) + 1)
        = (k i : ℝ) * Real.pi := by
      have : (r : ℝ) + 1 ≠ 0 := by positivity
      rw [Int.cast_natCast]
      field_simp
    rw [h1, Real.sin_nat_mul_pi]

private lemma sineZ_pair (r : ℕ) (k : Fin d → ℕ) (z : Site d) (i : Fin d) :
    sineZ r k (nbr z (i, true)) + sineZ r k (nbr z (i, false))
      = 2 * Real.cos (Real.pi * (k i : ℝ) / ((r : ℝ) + 1)) * sineZ r k z := by
  set θ := Real.pi * (k i : ℝ) / ((r : ℝ) + 1) with hθ
  set R := ∏ j ∈ Finset.univ.erase i,
    Real.sin (Real.pi * (k j : ℝ) * ((z j : ℝ) + 1) / ((r : ℝ) + 1)) with hR
  have hsplit : ∀ x : Site d, (∀ j, j ≠ i → x j = z j) →
      sineZ r k x = Real.sin (θ * ((x i : ℝ) + 1)) * R := by
    intro x hx
    have h : Real.pi * (k i : ℝ) * ((x i : ℝ) + 1) / ((r : ℝ) + 1) = θ * ((x i : ℝ) + 1) := by
      rw [hθ]
      ring
    rw [sineZ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h, hR]
    refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
    rw [hx j (Finset.ne_of_mem_erase hj)]
  have hne : ∀ s, ∀ j, j ≠ i → nbr z (i, s) j = z j := fun s j hj => by
    simp [nbr, Function.update_of_ne hj]
  have hup : ((nbr z (i, true) i : ℤ) : ℝ) + 1 = (z i : ℝ) + 1 + 1 := by
    simp only [nbr, Function.update_self, ↓reduceIte]
    push_cast
    ring
  have hdown : ((nbr z (i, false) i : ℤ) : ℝ) + 1 = (z i : ℝ) + 1 - 1 := by
    simp only [nbr, Function.update_self, Bool.false_eq_true, ↓reduceIte]
    push_cast
    ring
  rw [hsplit _ (hne true), hsplit _ (hne false), hsplit z fun _ _ => rfl, hup, hdown,
    mul_add θ _ 1, mul_sub θ _ 1, mul_one, Real.sin_add, Real.sin_sub]
  ring

private lemma walk_sine (r : ℕ) (hd : 1 ≤ d) (k : Fin d → ℕ) :
    (walk d (cube d r)).mulVec (sine r k) = lev r k • sine r k := by
  funext z
  set N := Finset.univ.image (nbr (z : Site d)) with hN
  have h1 : (walk d (cube d r)).mulVec (sine r k) z
      = ∑ w ∈ cube d r, if Adj (z : Site d) w then 1 / (2 * (d : ℝ)) * sineZ r k w else 0 := by
    rw [← Finset.sum_coe_sort (cube d r)]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [walk, Matrix.of_apply, ite_mul, zero_mul]
    rfl
  have h2 : (cube d r).filter (fun w => Adj (z : Site d) w) = N.filter (· ∈ cube d r) := by
    ext w
    simp only [hN, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      adj_iff_nbr, eq_comm (a := w)]
    exact and_comm
  have h3 : ∑ w ∈ N.filter (· ∈ cube d r), sineZ r k w = ∑ w ∈ N, sineZ r k w := by
    refine Finset.sum_filter_of_ne fun w hw hne => ?_
    by_contra h
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hw
    exact hne (sineZ_out r k z z.2 p h)
  have h4 : ∑ w ∈ N, sineZ r k w
      = ∑ i, 2 * Real.cos (Real.pi * (k i : ℝ) / ((r : ℝ) + 1)) * sineZ r k z := by
    rw [hN, Finset.sum_image fun a _ b _ h => nbr_injective _ h, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    exact sineZ_pair r k z i
  rw [h1, ← Finset.sum_filter, h2, ← Finset.mul_sum, h3, h4, ← Finset.sum_mul, ← Finset.mul_sum,
    Pi.smul_apply, smul_eq_mul, lev]
  change _ = _ * sineZ r k z
  have hd0 : (d : ℝ) ≠ 0 := by
    have : 0 < d := hd
    positivity
  field_simp

private lemma gap (r : ℕ) (hd : 1 ≤ d) (k : Fin d → ℕ) (hk : k ∈ freqs d r) :
    2 * (∑ i, (k i : ℝ) ^ 2) / ((d : ℝ) * ((r : ℝ) + 1) ^ 2) ≤ 1 - lev r k := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have h1 : ∀ i, 2 * (k i : ℝ) ^ 2 / ((r : ℝ) + 1) ^ 2
      ≤ 1 - Real.cos (Real.pi * (k i : ℝ) / ((r : ℝ) + 1)) := by
    intro i
    have hki := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk i)
    have hkr : (k i : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : k i ≤ r + 1)
    have h2 : |Real.pi * (k i : ℝ) / ((r : ℝ) + 1)| ≤ Real.pi := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hr]
      exact mul_le_mul_of_nonneg_left hkr Real.pi_pos.le
    have h3 := Real.cos_le_one_sub_mul_cos_sq h2
    have h4 : 2 / Real.pi ^ 2 * (Real.pi * (k i : ℝ) / ((r : ℝ) + 1)) ^ 2
        = 2 * (k i : ℝ) ^ 2 / ((r : ℝ) + 1) ^ 2 := by
      have := Real.pi_pos.ne'
      field_simp
    linarith
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.sum_div, ← Finset.mul_sum] at h5
  have h6 : 1 - lev r k = ((d : ℝ) - ∑ i, Real.cos (Real.pi * (k i : ℝ) / ((r : ℝ) + 1))) / d := by
    rw [lev, sub_div, div_self hd0.ne']
  rw [h6, mul_comm (d : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right h5 hd0.le

theorem SineEigen_holds : SineEigen :=
  fun _ r hd k hk => ⟨walk_sine r hd k, gap r hd k hk⟩

end ArwIncompressibility
