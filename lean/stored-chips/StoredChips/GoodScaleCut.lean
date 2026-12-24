import StoredChips.Network
import ArwStacks.GoodScaleCut
import StoredChips.Claims.PotentialApproximation

/-
Taken from `lean/arw-stacks/ArwStacks/GoodScaleCut.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/


/-!
# Quadratic approximation of the potential on many cubes of one scale

The statement `GoodScale` is reduced to seven statements.  The potential of a configuration on the
cube of side `N = 2^n` is extended to a periodic function by odd reflections; its discrete
Laplacian stays bounded by one.  A Fourier splitting into low and high frequencies, combined with
a Poincaré inequality for third differences, bounds a sum over the dyadic scales of the mean
square distance of the potential to quadratic polynomials on the cubes of each scale.  Hence on
one of the first `J` scales most cubes carry a small mean square error, and on those cubes a
local quadratic approximation at a much smaller scale upgrades the mean square bound to a bound
at every point of the inner half of the cube.
-/

open ArwMonotonicity ArwDensity
open scoped Classical

open ArwStacks

namespace HeightStacks

variable {Ht : Type} [Alphabet Ht]

open GoodScaleCut

/-! ## The steps -/

/-- `GoodScale` follows from the seven steps. -/
theorem GoodScale_of_pieces : OddExtPotential → ThirdDiffPoincare → TorusFourier →
    LowHighSplit → MultiscaleSquare → QuadSupL2 →
    L2ToSup → 1 ≤ topHgt Ht → GoodScale Ht := by
  intro hOdd _ _ _ hSq _ hUp htop d hd τ hτ
  have hB : (0 : ℝ) < topHgt Ht := by exact_mod_cast htop
  obtain ⟨C1, hC1, hO⟩ := hOdd d hd
  obtain ⟨C5, hC5, hS⟩ := hSq d hd
  obtain ⟨κ, hκ, M0, -, hU⟩ := hUp d hd (τ / topHgt Ht) (div_pos hτ hB) C1 hC1.le
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * C5 / κ)
  have hJpos : 1 ≤ J := by
    have h0 : (0 : ℝ) < J := lt_of_le_of_lt (div_nonneg (by linarith) hκ.le) hJ
    have h1 : 0 < J := by exact_mod_cast h0
    omega
  refine ⟨J, 2 ^ J * (M0 + 8), hJpos, ?_⟩
  intro n hn η
  have hJn : J + 3 ≤ n := by
    by_contra h
    rw [not_le] at h
    have h1 : 2 ^ n < 2 ^ (J + 3) := pow_lt_pow_right₀ (by norm_num) h
    have h2 : 2 ^ (J + 3) ≤ 2 ^ J * (M0 + 8) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (by norm_num)
    exact absurd (h2.trans hn) (not_le.mpr h1)
  have hscale : ∀ j < J, j ≤ n ∧ M0 + 8 ≤ 2 ^ (n - j) := by
    intro j hj
    have hjn : j ≤ n := by omega
    have hsplit : 2 ^ j * 2 ^ (n - j) = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjn]
    refine ⟨hjn, ?_⟩
    have h1 : 2 ^ j * (M0 + 8) ≤ 2 ^ j * 2 ^ (n - j) := by
      rw [hsplit]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hj.le)) hn
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hv : ∀ y : cube d (2 ^ n), |bitReal (η y) / topHgt Ht| ≤ 1 := by
    intro y
    have h0 : (0 : ℝ) ≤ bitReal (η y) := Nat.cast_nonneg _
    have h1 : bitReal (η y) ≤ topHgt Ht := Nat.cast_le.2 (hgt_le (η y))
    rw [abs_of_nonneg (div_nonneg h0 hB.le), div_le_one hB]
    exact h1
  obtain ⟨hagree, hper, hlap, hbd⟩ :=
    hO (2 ^ n) Nat.one_le_two_pow (fun y => bitReal (η y) / topHgt Ht) hv
  obtain ⟨p, hpdeg, hpsum⟩ := hS n _ hper hlap
  obtain ⟨j, hj, K, hKsub, hKcard, hKE⟩ := GoodScaleCut.exists_good_scale hκ hJ (by omega)
    (fun j k => ∑ x ∈ subcube n j k,
      (oddPot (2 ^ n) (fun y => bitReal (η y) / topHgt Ht) x - peval (p j k) x) ^ 2)
    (fun j k => Finset.sum_nonneg fun x _ => sq_nonneg _) hpsum
  obtain ⟨hjn, hM0⟩ := hscale j hj
  refine ⟨j, hj, hjn, K, hKsub, hKcard, fun k hk => ⟨(topHgt Ht : ℝ) • p j k,
    (MvPolynomial.totalDegree_smul_le _ _).trans (hpdeg j k), fun x hx => ?_⟩⟩
  have hxc : x ∈ cube d (2 ^ n) := GoodScaleCut.mem_cube_of_mem_subcube hjn (hKsub hk) hx.1
  have h := hU (2 ^ n) (2 ^ (n - j)) (by omega)
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n j))
    _ hlap hbd _ (p j k) (hpdeg j k) (hKE k hk) x hx
  rw [hagree x hxc] at h
  have hpot : ArwStacks.ext0 (cube d (2 ^ n))
        (ArwStacks.pot d (cube d (2 ^ n)) fun y => bitReal (η y)) x
      = topHgt Ht * ArwStacks.ext0 (cube d (2 ^ n))
        (ArwStacks.pot d (cube d (2 ^ n)) fun y => bitReal (η y) / topHgt Ht) x := by
    have e : (fun y : cube d (2 ^ n) => bitReal (η y))
        = (topHgt Ht : ℝ) • fun y => bitReal (η y) / topHgt Ht := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have e' : ArwStacks.pot d (cube d (2 ^ n)) (fun y => bitReal (η y))
        = (topHgt Ht : ℝ) •
          ArwStacks.pot d (cube d (2 ^ n)) fun y => bitReal (η y) / topHgt Ht := by
      unfold ArwStacks.pot
      rw [← Matrix.mulVec_smul, ← e]
    rw [e']
    unfold ArwStacks.ext0
    split_ifs
    simp
  rw [hpot, MvPolynomial.smul_eval, ← mul_sub, abs_mul, abs_of_pos hB]
  refine (mul_le_mul_of_nonneg_left h hB.le).trans_eq ?_
  field_simp

end HeightStacks
