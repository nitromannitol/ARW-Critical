/-
Dimension one: the ratio of the determinants for copies of an interval placed in a larger one.  The
sites of the excess strip are deleted from the outside in, each next to the complement; then the
separating sites are deleted from left to right, each at distance `R + 1` from the complement.
-/
import ArwStacks.ThermoDetRatio

open MeasureTheory Matrix
open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwStacks

namespace Th

private lemma mem_line {w : ℕ} {x : Site 1} : x ∈ cube 1 w ↔ 0 ≤ x 0 ∧ x 0 < w := by
  simp [cube, Fintype.mem_piFinset, Fin.forall_fin_one]

private lemma mem_line_copy {R : ℕ} {k x : Site 1} :
    x ∈ copy 1 R k ↔ ((R : ℤ) + 1) * k 0 + 1 ≤ x 0 ∧ x 0 ≤ ((R : ℤ) + 1) * k 0 + R := by
  unfold copy ArwDensity.shift
  rw [Finset.mem_map_equiv, mem_line]
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply]
  omega

/-- Deleting a site whose distance to the complement is at most `c` costs at most `2 c`. -/
private lemma ratio_erase (U : Finset (Site 1)) (x y : Site 1) (hx : x ∈ U) (hy : y ∉ U) (c : ℝ)
    (h : |(x 0 : ℝ) - (y 0 : ℝ)| ≤ c) :
    0 ≤ (1 - walk 1 (U.erase x)).det / (1 - walk 1 U).det ∧
      (1 - walk 1 (U.erase x)).det / (1 - walk 1 U).det ≤ 2 * c := by
  rw [det_erase 1 U x hx]
  refine ⟨?_, ?_⟩
  · have := Least.green_nonneg (gridNet 1 U) (GridTransient_holds 1 U) ⟨x, hx⟩ ⟨x, hx⟩
    rwa [GridNetWalk_holds 1 U] at this
  · have h1 := DiagDist_holds 1 le_rfl U ⟨x, hx⟩ y hy
    rw [Fin.sum_univ_one, Nat.cast_one, mul_one] at h1
    linarith

private lemma ratio_trans (A B C : Finset (Site 1)) {p q : ℝ}
    (h1 : 0 ≤ (1 - walk 1 A).det / (1 - walk 1 B).det ∧
      (1 - walk 1 A).det / (1 - walk 1 B).det ≤ p)
    (h2 : 0 ≤ (1 - walk 1 B).det / (1 - walk 1 C).det ∧
      (1 - walk 1 B).det / (1 - walk 1 C).det ≤ q) :
    0 ≤ (1 - walk 1 A).det / (1 - walk 1 C).det ∧
      (1 - walk 1 A).det / (1 - walk 1 C).det ≤ p * q := by
  rw [← div_mul_div_cancel₀ (Restrict.det_ne_zero B)]
  exact ⟨mul_nonneg h1.1 h2.1, mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)⟩

private lemma ratio_self (A : Finset (Site 1)) :
    0 ≤ (1 - walk 1 A).det / (1 - walk 1 A).det ∧
      (1 - walk 1 A).det / (1 - walk 1 A).det ≤ 1 := by
  rw [div_self (Restrict.det_ne_zero A)]
  exact ⟨zero_le_one, le_rfl⟩

/-- The excess strip: every site of it costs `2`. -/
private lemma ratio_strip (a k : ℕ) :
    0 ≤ (1 - walk 1 (cube 1 a)).det / (1 - walk 1 (cube 1 (a + k))).det ∧
      (1 - walk 1 (cube 1 a)).det / (1 - walk 1 (cube 1 (a + k))).det ≤ 2 ^ k := by
  induction k with
  | zero =>
    rw [add_zero, pow_zero]
    exact ratio_self _
  | succ k ih =>
    set x : Site 1 := fun _ => ((a + k : ℕ) : ℤ) with hxdef
    set y : Site 1 := fun _ => ((a + k + 1 : ℕ) : ℤ) with hydef
    have hx : x ∈ cube 1 (a + (k + 1)) := mem_line.2 (by simp only [hxdef]; omega)
    have hy : y ∉ cube 1 (a + (k + 1)) := fun h => by
      have := mem_line.1 h
      simp only [hydef] at this
      omega
    have he : (cube 1 (a + (k + 1))).erase x = cube 1 (a + k) := by
      ext z
      rw [Finset.mem_erase, mem_line, mem_line, Ne, funext_iff, Fin.forall_fin_one]
      simp only [hxdef]
      omega
    have h := ratio_erase _ x y hx hy 1 (by simp [hxdef, hydef])
    rw [he, mul_one] at h
    rw [pow_succ]
    exact ratio_trans _ _ _ ih h

/-- The first `j` separating sites `0, R + 1, 2 (R + 1), ...`. -/
private noncomputable def seps (R j : ℕ) : Finset (Site 1) :=
  (Finset.range j).image fun (i : ℕ) (_ : Fin 1) => ((R : ℤ) + 1) * (i : ℤ)

private lemma mem_seps {R j : ℕ} {x : Site 1} :
    x ∈ seps R j ↔ ∃ i : ℕ, i < j ∧ x 0 = ((R : ℤ) + 1) * i := by
  simp only [seps, Finset.mem_image, Finset.mem_range, funext_iff, Fin.forall_fin_one]
  exact exists_congr fun i => and_congr_right fun _ => eq_comm

/-- The separating sites: every one of them costs `2 (R + 1)`. -/
private lemma ratio_seps (R m j : ℕ) (hj : j ≤ m) :
    0 ≤ (1 - walk 1 (cube 1 (m * (R + 1)) \ seps R j)).det
          / (1 - walk 1 (cube 1 (m * (R + 1)))).det ∧
      (1 - walk 1 (cube 1 (m * (R + 1)) \ seps R j)).det
          / (1 - walk 1 (cube 1 (m * (R + 1)))).det ≤ (2 * ((R : ℝ) + 1)) ^ j := by
  induction j with
  | zero =>
    have h0 : seps R 0 = ∅ := by rw [seps, Finset.range_zero, Finset.image_empty]
    rw [h0, Finset.sdiff_empty, pow_zero]
    exact ratio_self _
  | succ j ih =>
    set x : Site 1 := fun _ => ((R : ℤ) + 1) * j with hxdef
    set y : Site 1 := fun _ => ((R : ℤ) + 1) * j - ((R : ℤ) + 1) with hydef
    have hR : (0 : ℤ) < (R : ℤ) + 1 := by positivity
    have hx : x ∈ cube 1 (m * (R + 1)) \ seps R j := by
      refine Finset.mem_sdiff.2 ⟨mem_line.2 ⟨mul_nonneg hR.le (Int.natCast_nonneg j), ?_⟩, ?_⟩
      · push_cast
        rw [mul_comm (m : ℤ)]
        exact mul_lt_mul_of_pos_left (by exact_mod_cast hj) hR
      · rw [mem_seps]
        rintro ⟨i, hi, h⟩
        have : (j : ℤ) = i := mul_left_cancel₀ hR.ne' h
        omega
    have hy : y ∉ cube 1 (m * (R + 1)) \ seps R j := by
      intro h
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · have := (mem_line.1 h1).1
        simp only [hydef, h0, Nat.cast_zero, mul_zero] at this
        omega
      · refine h2 (mem_seps.2 ⟨j - 1, by omega, ?_⟩)
        simp only [hydef]
        rw [Nat.cast_sub h0, Nat.cast_one, mul_sub, mul_one]
    have he : (cube 1 (m * (R + 1)) \ seps R j).erase x
        = cube 1 (m * (R + 1)) \ seps R (j + 1) := by
      rw [seps, seps, Finset.range_add_one, Finset.image_insert, Finset.sdiff_insert]
    have h := ratio_erase _ x y hx hy ((R : ℝ) + 1) (by
      simp only [hxdef, hydef]
      push_cast
      rw [sub_sub_cancel, abs_of_nonneg (by positivity)])
    rw [he] at h
    rw [pow_succ']
    exact ratio_trans _ _ _ h (ih (by omega))

private lemma copies_line (R m : ℕ) : copies 1 R m = cube 1 (m * (R + 1)) \ seps R m := by
  have hR : (0 : ℤ) < (R : ℤ) + 1 := by positivity
  ext x
  unfold copies
  rw [Finset.mem_biUnion, Finset.mem_sdiff, mem_line, mem_seps]
  push_cast
  constructor
  · rintro ⟨k, hk, hx⟩
    have h1 := mem_line.1 hk
    have h2 := mem_line_copy.1 hx
    have h3 : ((R : ℤ) + 1) * (k 0 + 1) ≤ ((R : ℤ) + 1) * m :=
      mul_le_mul_of_nonneg_left (by omega) hR.le
    have h4 : 0 ≤ ((R : ℤ) + 1) * k 0 := mul_nonneg hR.le h1.1
    rw [mul_add, mul_one] at h3
    rw [mul_comm (m : ℤ)]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rintro ⟨i, -, hi⟩
    have h5 : k 0 < i := lt_of_mul_lt_mul_left (by omega) hR.le
    have h6 : (i : ℤ) < k 0 + 1 :=
      lt_of_mul_lt_mul_left (by rw [mul_add, mul_one]; omega) hR.le
    omega
  · rintro ⟨⟨h0, h1⟩, h2⟩
    have h3 := Int.mul_ediv_add_emod (x 0) ((R : ℤ) + 1)
    have h4 := Int.emod_nonneg (x 0) hR.ne'
    have h5 := Int.emod_lt_of_pos (x 0) hR
    have h6 : 0 ≤ x 0 / ((R : ℤ) + 1) := Int.ediv_nonneg h0 hR.le
    have h7 : x 0 / ((R : ℤ) + 1) < m := Int.ediv_lt_of_lt_mul hR h1
    have h8 : x 0 % ((R : ℤ) + 1) ≠ 0 := by
      intro h
      refine h2 ⟨(x 0 / ((R : ℤ) + 1)).toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg h6]
      omega
    refine ⟨fun _ => x 0 / ((R : ℤ) + 1), mem_line.2 ⟨h6, h7⟩, mem_line_copy.2 ?_⟩
    constructor <;> omega

/-- `DetRatioLine`. -/
theorem DetRatioLine_holds : DetRatioLine := by
  intro R n _
  have hmn : n / (R + 1) * (R + 1) ≤ n := Nat.div_mul_le_self n (R + 1)
  have h1 := ratio_strip (n / (R + 1) * (R + 1)) (n - n / (R + 1) * (R + 1))
  rw [Nat.add_sub_cancel' hmn] at h1
  rw [copies_line]
  exact (ratio_trans _ _ _ (ratio_seps R _ _ le_rfl) h1).2

end Th

end ArwStacks
