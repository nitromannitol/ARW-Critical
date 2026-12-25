import StoredChipsThreshold.Defs

/-!
A function `g ≥ 0` on `ℤ^d` that vanishes off a finite set `Q` and changes little under unit steps,
summed against a bounded function `f` whose means over the cubes of side `m` in `Q` are at most
`ε`. The sum is compared with its mean over the shifts by the points of a cube of side `m`. This
takes the place of the compactness argument of the paper. Nothing here depends on the dimension.
-/

open ArwMonotonicity ArwDensity
open scoped ENNReal

namespace HeightStacks.Threshold

variable {d : ℕ}

/-- The variation of `g` under the shift by `v`, summed over the lattice. -/
noncomputable def shiftVar (g : Site d → ℝ) (v : Site d) : ℝ≥0∞ := ∑' j, ‖g j - g (j - v)‖ₑ

lemma shiftVar_zero (g : Site d → ℝ) : shiftVar g 0 = 0 := by simp [shiftVar]

lemma shiftVar_add_le (g : Site d → ℝ) (v w : Site d) :
    shiftVar g (v + w) ≤ shiftVar g v + shiftVar g w := by
  have h : shiftVar g w = ∑' j, ‖g (j - v) - g (j - v - w)‖ₑ :=
    ((Equiv.subRight v).tsum_eq fun j => ‖g j - g (j - w)‖ₑ).symm
  rw [h, shiftVar, shiftVar, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← sub_sub, show g j - g (j - v - w) = (g j - g (j - v)) + (g (j - v) - g (j - v - w)) by ring]
  exact enorm_add_le _ _

/-- The variation under a shift with entries between `0` and `m` is at most `m` times the variation
under the unit steps. -/
lemma shiftVar_le (g : Site d → ℝ) (m : ℕ) (v : Site d) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ m) :
    shiftVar g v ≤ m * ∑ k, shiftVar g (Pi.single k 1) := by
  have hsum : v = ∑ k, ∑ _i ∈ Finset.range (v k).toNat, Pi.single k (1 : ℤ) := by
    funext l
    simp only [Finset.sum_const, Finset.card_range, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single l (fun k _ hk => by rw [Pi.single_eq_of_ne hk.symm, smul_zero])
      fun h => absurd (Finset.mem_univ l) h, Pi.single_eq_same, nsmul_eq_mul, mul_one]
    exact (Int.toNat_of_nonneg (hv l).1).symm
  have hsub := fun (s : Finset ℕ) (F : ℕ → Site d) =>
    Finset.le_sum_of_subadditive (shiftVar g) (shiftVar_zero g).le (shiftVar_add_le g) s F
  calc shiftVar g v
      ≤ ∑ k, shiftVar g (∑ _i ∈ Finset.range (v k).toNat, Pi.single k (1 : ℤ)) := by
        conv_lhs => rw [hsum]
        exact Finset.le_sum_of_subadditive (shiftVar g) (shiftVar_zero g).le (shiftVar_add_le g) _ _
    _ ≤ ∑ k, (m : ℝ≥0∞) * shiftVar g (Pi.single k 1) := by
        refine Finset.sum_le_sum fun k _ => (hsub _ _).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : (v k).toNat ≤ m := by have := hv k; omega
        gcongr
    _ = m * ∑ k, shiftVar g (Pi.single k 1) := by rw [Finset.mul_sum]

/-- In real numbers, on a finite set. -/
lemma sum_abs_shift_le {g : Site d → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hvar : ∑ k, shiftVar g (Pi.single k 1) ≤ ENNReal.ofReal D) (m : ℕ) (v : Site d)
    (hv : ∀ k, 0 ≤ v k ∧ v k ≤ m) (Q : Finset (Site d)) :
    ∑ j ∈ Q, |g j - g (j - v)| ≤ m * D := by
  have h : ENNReal.ofReal (∑ j ∈ Q, |g j - g (j - v)|) ≤ ENNReal.ofReal (m * D) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,
      ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
    refine le_trans ?_ ((shiftVar_le g m v hv).trans (mul_le_mul_right hvar _))
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      (ENNReal.sum_le_tsum (f := fun j => ‖g j - g (j - v)‖ₑ) Q)
    exact (Real.enorm_eq_ofReal_abs _).symm
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- **The estimate.** `hconv` holds for cubes `Q`: if a point `v + i` of the small cube at `i`
leaves `Q`, then its last corner does. -/
theorem sum_mul_le_of_means {Q : Finset (Site d)} {m : ℕ} (hm : 1 ≤ m) {g f : Site d → ℝ}
    {C ε D : ℝ} (hC0 : 0 ≤ C) (hε : 0 ≤ ε) (hD : 0 ≤ D) (hg0 : ∀ j, 0 ≤ g j)
    (hgQ : ∀ j ∉ Q, g j = 0)
    (hvar : ∑ k, shiftVar g (Pi.single k 1) ≤ ENNReal.ofReal D)
    (hconv : ∀ i ∈ Q, ∀ v ∈ cube d m, v + i ∉ Q → i + (fun _ => (m : ℤ) - 1) ∉ Q)
    (hC : ∀ y ∈ Q, |f y| ≤ C)
    (hf : ∀ z, ArwDensity.shift d z (cube d m) ⊆ Q →
      ∑ y ∈ ArwDensity.shift d z (cube d m), f y ≤ ε * (m : ℝ) ^ d) :
    ∑ j ∈ Q, g j * f j ≤ ε * ∑ j ∈ Q, g j + 2 * C * (m * D) := by
  classical
  set F : Site d → ℝ := fun y => if y ∈ Q then f y else 0 with hF
  set c : Site d := fun _ => (m : ℤ) - 1 with hc
  have hFin : ∀ y ∈ Q, F y = f y := fun y hy => ite_eq_left hy
  have hFout : ∀ y ∉ Q, F y = 0 := fun y hy => ite_eq_right hy
  have hFC : ∀ y, |F y| ≤ C := fun y => by
    by_cases hy : y ∈ Q
    · rw [hFin y hy]
      exact hC y hy
    · rw [hFout y hy, abs_zero]
      exact hC0
  have hcard : ((cube d m).card : ℝ) = (m : ℝ) ^ d := by
    simp [cube, Fintype.card_piFinset]
  have hM : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (by exact_mod_cast hm) d
  -- one shift
  have h1 : ∀ v ∈ cube d m, ∑ j ∈ Q, g j * f j ≤ ∑ i ∈ Q, g i * F (v + i) + C * (m * D) := by
    intro v hv
    have hv' : ∀ k, 0 ≤ v k ∧ v k ≤ m := fun k => by
      have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hv k)
      omega
    have hre : ∑ j ∈ Q, g (j - v) * F j = ∑ i ∈ Q, g i * F (v + i) := by
      have e1 : ∑' j, g (j - v) * F j = ∑ j ∈ Q, g (j - v) * F j :=
        tsum_eq_sum fun j hj => by rw [hFout j hj, mul_zero]
      have e2 : ∑' i, g i * F (v + i) = ∑ i ∈ Q, g i * F (v + i) :=
        tsum_eq_sum fun i hi => by rw [hgQ i hi, zero_mul]
      rw [← e1, ← e2, ← (Equiv.addLeft v).tsum_eq fun j => g (j - v) * F j]
      refine tsum_congr fun i => ?_
      rw [Equiv.coe_addLeft, add_sub_cancel_left]
    rw [← hre, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
    calc ∑ j ∈ Q, (g j * f j - g (j - v) * F j)
        ≤ ∑ j ∈ Q, C * |g j - g (j - v)| := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← hFin j hj, ← sub_mul, mul_comm C]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hFC j) (abs_nonneg _)
      _ ≤ C * (m * D) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_abs_shift_le hD hvar m v hv' Q) hC0
  -- the sum over the shifts at one site
  have h2 : ∀ i ∈ Q, g i * ∑ v ∈ cube d m, F (v + i)
      ≤ (m : ℝ) ^ d * (ε * g i + C * |g (i + c) - g i|) := by
    intro i hi
    by_cases hin : ∀ v ∈ cube d m, v + i ∈ Q
    · have hsub : ArwDensity.shift d i (cube d m) ⊆ Q := fun y hy => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
        exact hin v hv
      have h := hf i hsub
      rw [ArwDensity.shift, Finset.sum_map] at h
      have h' : ∑ v ∈ cube d m, F (v + i) ≤ ε * (m : ℝ) ^ d :=
        (Finset.sum_congr rfl fun v hv => hFin _ (hin v hv)).trans_le h
      have h0 : 0 ≤ (m : ℝ) ^ d * (C * |g (i + c) - g i|) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h' (hg0 i)]
    · push Not at hin
      obtain ⟨v, hv, hvQ⟩ := hin
      rw [hgQ _ (hconv i hi v hv hvQ), zero_sub, abs_neg, abs_of_nonneg (hg0 i)]
      have h : ∑ v ∈ cube d m, F (v + i) ≤ (m : ℝ) ^ d * C := by
        rw [← hcard, ← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun v _ => (le_abs_self _).trans (hFC _)
      have h0 : 0 ≤ (m : ℝ) ^ d * (ε * g i) := mul_nonneg hM.le (mul_nonneg hε (hg0 i))
      nlinarith [mul_le_mul_of_nonneg_left h (hg0 i)]
  have h3 : ∑ i ∈ Q, |g (i + c) - g i| ≤ m * D := by
    have h := sum_abs_shift_le hD hvar m c (fun k => by simp only [hc]; omega)
      (ArwDensity.shift d c Q)
    rw [ArwDensity.shift, Finset.sum_map] at h
    simpa using h
  -- the mean over the shifts
  have h4 : (m : ℝ) ^ d * ∑ j ∈ Q, g j * f j
      ≤ (m : ℝ) ^ d * (ε * ∑ j ∈ Q, g j + 2 * C * (m * D)) :=
    calc (m : ℝ) ^ d * ∑ j ∈ Q, g j * f j
        = ∑ _v ∈ cube d m, ∑ j ∈ Q, g j * f j := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ v ∈ cube d m, (∑ i ∈ Q, g i * F (v + i) + C * (m * D)) := Finset.sum_le_sum h1
      _ = ∑ i ∈ Q, g i * ∑ v ∈ cube d m, F (v + i) + (m : ℝ) ^ d * (C * (m * D)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ ∑ i ∈ Q, (m : ℝ) ^ d * (ε * g i + C * |g (i + c) - g i|)
          + (m : ℝ) ^ d * (C * (m * D)) :=
          add_le_add (Finset.sum_le_sum h2) le_rfl
      _ = (m : ℝ) ^ d * (ε * ∑ j ∈ Q, g j + C * ∑ i ∈ Q, |g (i + c) - g i| + C * (m * D)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ (m : ℝ) ^ d * (ε * ∑ j ∈ Q, g j + 2 * C * (m * D)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM.le
          linarith [mul_le_mul_of_nonneg_left h3 hC0]
  exact le_of_mul_le_mul_left h4 hM

end HeightStacks.Threshold
