/-
Third differences at one scale: on every cube of side `6 s` a function with `|F| ≤ L ^ 2` and
discrete Laplacian at most one is within a constant times `s ^ 2` of a function whose third
differences there are at most a constant divided by `s`.  The function is the harmonic extension on a
cube of side comparable to `s`, and its third differences are bounded by telescoping over the
harmonic extensions on the dyadic cubes.
-/
import ArwStacks.PotentialNetCut
import ArwStacks.HarmDiff

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwStacks

open PotentialNetCut

private lemma fdiff_sub' {d : ℕ} (ks : List (Fin d)) (f g : Site d → ℝ) (y : Site d) :
    fdiff ks (fun x => f x - g x) y = fdiff ks f y - fdiff ks g y := by
  induction ks generalizing f g with
  | nil => rfl
  | cons k ks ih =>
    simp only [fdiff]
    rw [← ih]
    congr 1
    funext x
    ring

private lemma nbrAvg_sub' {d : ℕ} (f g : Site d → ℝ) (x : Site d) :
    nbrAvg (fun y => f y - g y) x = nbrAvg f x - nbrAvg g x := by
  unfold nbrAvg
  rw [Finset.sum_sub_distrib, sub_div]

private lemma mem_box {d m : ℕ} {a y : Site d} (h : ∀ k, a k ≤ y k ∧ y k < a k + m) :
    y ∈ shift d a (cube d m) := by
  unfold ArwDensity.shift
  rw [Finset.mem_map_equiv]
  refine Fintype.mem_piFinset.2 fun k => ?_
  have := h k
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply,
    Finset.mem_Ico]
  omega

private lemma of_mem_box {d m : ℕ} {a y : Site d} (h : y ∈ shift d a (cube d m)) (k : Fin d) :
    a k ≤ y k ∧ y k < a k + m := by
  unfold ArwDensity.shift at h
  rw [Finset.mem_map_equiv] at h
  have h := Fintype.mem_piFinset.1 h k
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply,
    Finset.mem_Ico] at h
  omega

theorem NetThird_of : NetCompare → NetThird := by
  intro hCompare d hd
  obtain ⟨Cc, hCc, hcmp⟩ := hCompare d hd
  obtain ⟨Ch, hCh, hdiff⟩ := HarmDiff_holds d (by omega) 3 (by omega)
  set C : ℝ := Cc * 129 ^ 2 + (Ch * (1 + Cc) + 10 * Ch * Cc) with hC
  have hCc129 : 0 ≤ Cc * 129 ^ 2 := by positivity
  have hrest : 0 ≤ Ch * (1 + Cc) + 10 * Ch * Cc := by positivity
  refine ⟨C, by positivity, fun F L hF hlap s hs x => ?_⟩
  -- the dyadic cubes around the cube of side `6 s`
  set r : ℕ → ℕ := fun j => 64 * 2 ^ j * s with hr
  set m : ℕ → ℕ := fun j => 2 * r j + 1 with hm
  set a : ℕ → Site d := fun j k => x k + 3 * (s : ℤ) - (r j : ℤ) with ha
  have hr1 : ∀ j, 64 * s ≤ r j := fun j => by
    have : 64 * 1 * s ≤ 64 * 2 ^ j * s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_two_pow))
    simpa [hr] using this
  have hrsucc : ∀ j, r (j + 1) = 2 * r j := fun j => by simp only [hr, pow_succ]; ring
  have hex : ∀ j, ∃ H : Site d → ℝ, IsHarmExt (shift d (a j) (cube d (m j))) F H ∧
      ∀ y, |F y - H y| ≤ Cc * (m j : ℝ) ^ 2 := by
    intro j
    obtain ⟨H, hH, hb⟩ := hcmp F hlap (a j) (m j) (by simp only [hm]; omega)
    refine ⟨H, hH, fun y => ?_⟩
    by_cases hy : y ∈ shift d (a j) (cube d (m j))
    · exact hb y hy
    · rw [hH.1 y hy, sub_self, abs_zero]
      positivity
  choose H hH hHF using hex
  have hnest : ∀ j, shift d (a j) (cube d (m j)) ⊆ shift d (a (j + 1)) (cube d (m (j + 1))) := by
    intro j y hy
    refine mem_box fun k => ?_
    have h := of_mem_box hy k
    have := hrsucc j
    simp only [ha, hm] at h ⊢
    omega
  -- the cube of side `6 s` lies in the inner cube of every one
  have hinner : ∀ j, ∀ y ∈ closedCube x (6 * s), y ∈ innerCube (a j) (m j) 3 := by
    intro j y hy
    have h64 := hr1 j
    refine ⟨mem_box fun k => ?_, fun k => ?_⟩
    · have h := hy k
      push_cast at h
      simp only [ha, hm]
      omega
    · have h := hy k
      push_cast at h
      have h1 : |2 * (y k - a j k) - ((m j : ℤ) - 1)| ≤ 6 * (s : ℤ) := by
        rw [abs_le]
        simp only [ha, hm]
        push_cast
        omega
      have h2 : ((2 : ℤ) ^ 3) = 8 := by norm_num
      rw [h2]
      simp only [hm]
      push_cast
      simp only [hm] at h1
      push_cast at h1
      omega
  refine ⟨H 0, fun y _ => ?_, fun ks hks y hy hy' => ?_⟩
  · refine (hHF 0 y).trans ?_
    have h1 : m 0 ≤ 129 * s := by
      simp only [hm, hr, pow_zero]
      omega
    have h2 : (m 0 : ℝ) ≤ 129 * (s : ℝ) := by exact_mod_cast h1
    have h3 : (m 0 : ℝ) ^ 2 ≤ (129 * (s : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    refine (mul_le_mul_of_nonneg_left h3 hCc.le).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hrest) (by positivity)
  · have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    have h16 : ∀ j, 4 * 2 ^ (3 - 1) ≤ m j := fun j => by
      have := hr1 j
      simp only [hm]
      omega
    have hm0 : ∀ j, (0 : ℝ) < m j := fun j => by
      have : 0 < m j := by simp only [hm]; omega
      exact_mod_cast this
    have hms : ∀ j, (s : ℝ) * 2 ^ j ≤ m j := fun j => by
      have : s * 2 ^ j ≤ m j := by
        have h : s * 2 ^ j ≤ 64 * 2 ^ j * s := by
          rw [mul_comm s]
          exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
        simp only [hm, hr]
        omega
      exact_mod_cast this
    have hcube : ∀ (j : ℕ) (M : ℝ), 0 ≤ M → Ch * (M * (m j : ℝ) ^ 2) / (m j : ℝ) ^ 3
        ≤ Ch * M / s * (1 / 2) ^ j := by
      intro j M hM
      have h1 : Ch * (M * (m j : ℝ) ^ 2) / (m j : ℝ) ^ 3 = Ch * M / (m j : ℝ) := by
        have := (hm0 j).ne'
        field_simp
      have h2 : Ch * M / s * (1 / 2) ^ j = Ch * M / (s * 2 ^ j) := by
        rw [div_pow, one_pow, div_mul_div_comm, mul_one]
      rw [h1, h2]
      exact div_le_div_of_nonneg_left (mul_nonneg hCh.le hM) (by positivity) (hms j)
    -- the successive differences
    have hstep : ∀ j, |fdiff ks (H (j + 1)) y - fdiff ks (H j) y|
        ≤ Ch * (5 * Cc) / s * (1 / 2) ^ j := by
      intro j
      rw [← fdiff_sub']
      have hbound : ∀ z, |H (j + 1) z - H j z| ≤ 5 * Cc * (m j : ℝ) ^ 2 := by
        intro z
        have h1 := hHF (j + 1) z
        have h2 := hHF j z
        have h3 : (m (j + 1) : ℝ) ≤ 2 * (m j : ℝ) := by
          have : m (j + 1) ≤ 2 * m j := by
            have := hrsucc j
            simp only [hm]
            omega
          exact_mod_cast this
        have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hm0 (j + 1)).le h3 2) hCc.le
        rw [mul_pow] at h4
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have hharm : ∀ z ∈ shift d (a j) (cube d (m j)),
          H (j + 1) z - H j z = nbrAvg (fun w => H (j + 1) w - H j w) z := by
        intro z hz
        rw [nbrAvg_sub', ← (hH (j + 1)).2 z (hnest j hz), ← (hH j).2 z hz]
      refine (hdiff (m j) (h16 j) (a j) _ (by positivity) _ hharm
        (fun z _ => ⟨hbound z, fun p => hbound _⟩) ks hks y (hinner j y hy)
        (hinner j _ hy')).trans ?_
      exact hcube j (5 * Cc) (by positivity)
    -- the largest cube
    have htop : |fdiff ks (H L) y| ≤ Ch * (1 + Cc) / s := by
      have hLm : (L : ℝ) ≤ m L := by
        have : L ≤ m L := by
          have h1 : L ≤ 2 ^ L := (Nat.lt_two_pow_self).le
          have h2 : 2 ^ L ≤ 64 * 2 ^ L * s :=
            (Nat.le_mul_of_pos_left _ (by norm_num)).trans (Nat.le_mul_of_pos_right _ hs)
          simp only [hm, hr]
          omega
        exact_mod_cast this
      have hbound : ∀ z, |H L z| ≤ (1 + Cc) * (m L : ℝ) ^ 2 := by
        intro z
        have h1 := hHF L z
        have h2 := (hF z).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hLm 2)
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      refine (hdiff (m L) (h16 L) (a L) _ (by positivity) _ (hH L).2
        (fun z _ => ⟨hbound z, fun p => hbound _⟩) ks hks y (hinner L y hy)
        (hinner L _ hy')).trans ((hcube L (1 + Cc) (by positivity)).trans ?_)
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have hsum : |∑ j ∈ Finset.range L, (fdiff ks (H (j + 1)) y - fdiff ks (H j) y)|
        ≤ Ch * (5 * Cc) / s * 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hstep j).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_geometric_two_le L) (by positivity)
    rw [Finset.sum_range_sub (fun j => fdiff ks (H j) y)] at hsum
    have h1 : |fdiff ks (H 0) y| ≤ Ch * (1 + Cc) / s + Ch * (5 * Cc) / s * 2 := by
      rw [abs_le] at htop hsum ⊢
      constructor <;> linarith [htop.1, htop.2, hsum.1, hsum.2]
    refine h1.trans ?_
    have h2 : Ch * (1 + Cc) / s + Ch * (5 * Cc) / s * 2
        = (Ch * (1 + Cc) + 10 * Ch * Cc) / s := by ring
    rw [h2]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hCc129) hs0.le

end ArwStacks
