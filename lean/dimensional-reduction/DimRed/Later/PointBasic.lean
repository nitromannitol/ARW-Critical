/-
Common facts about the point source in the plane: the sites written as `![a, b]`, the
Laplacian there, the odometer as a function of two integers, and the contact inequality on a
strip where `j ↦ u(s, j) + T_j` is nondecreasing.
-/
module

public import DimRed.Later.Pieces

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem point_tri_succ (j : ℤ) : tri (j + 1) = tri j + (j + 1) := by
  unfold tri
  rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring,
    Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]

theorem point_two_tri (j : ℤ) : 2 * tri j = j * (j + 1) := by
  unfold tri
  exact Int.mul_ediv_cancel' (Int.even_mul_succ_self j).two_dvd

theorem point_tri_pred (j : ℤ) : tri (j - 1) = tri j - j := by
  have h := point_tri_succ (j - 1)
  rw [sub_add_cancel] at h
  omega

theorem point_tri_zero : tri 0 = 0 := by decide

theorem point_tri_one : tri 1 = 1 := by decide

theorem point_eta (x : Site 2) : x = ![x 0, x 1] := by
  funext i
  fin_cases i <;> rfl

theorem point_add_unit_zero (a b : ℤ) : (![a, b] : Site 2) + unit 0 = ![a + 1, b] := by
  funext i
  fin_cases i <;> simp [unit]

theorem point_add_unit_one (a b : ℤ) : (![a, b] : Site 2) + unit 1 = ![a, b + 1] := by
  funext i
  fin_cases i <;> simp [unit]

theorem point_sub_unit_zero (a b : ℤ) : (![a, b] : Site 2) - unit 0 = ![a - 1, b] := by
  funext i
  fin_cases i <;> simp [unit]

theorem point_sub_unit_one (a b : ℤ) : (![a, b] : Site 2) - unit 1 = ![a, b - 1] := by
  funext i
  fin_cases i <;> simp [unit]

/-- The five-point Laplacian in coordinates. -/
theorem point_lap (f : Site 2 → ℤ) (a b : ℤ) :
    Sandpile.lap f ![a, b]
      = f ![a + 1, b] + f ![a - 1, b] + f ![a, b + 1] + f ![a, b - 1] - 4 * f ![a, b] := by
  simp only [Sandpile.lap, Sandpile.nbrSumZ, Fin.sum_univ_two, point_add_unit_zero,
    point_add_unit_one, point_sub_unit_zero, point_sub_unit_one]
  push_cast
  ring

theorem point_source (n : ℕ) (x : Site 2) :
    source 2 n x = 2 + (n : ℤ) * Sandpile.dirac 0 x := by
  simp only [source]
  norm_num

theorem point_source_ge (n : ℕ) (x : Site 2) : 2 ≤ source 2 n x := by
  rw [point_source]
  have h : (0 : ℤ) ≤ Sandpile.dirac 0 x := by
    unfold Sandpile.dirac
    split <;> norm_num
  have := mul_nonneg (Int.natCast_nonneg n) h
  omega

theorem point_source_of_ne (n : ℕ) {x : Site 2} (hx : x ≠ 0) : source 2 n x = 2 := by
  rw [point_source, Sandpile.dirac_of_ne hx]
  ring

/-- The final heights are the source plus the Laplacian of the odometer, by definition. -/
theorem point_sig (n : ℕ) (x : Site 2) :
    sig 2 n x = source 2 n x + Sandpile.lap (pv n) x := rfl

theorem point_podo_nonneg (s0 : Site 2 → ℤ) (t : ℕ) (x : Site 2) :
    0 ≤ Sandpile.podo s0 t x := by
  induction t with
  | zero => simp
  | succ t ih => exact ih.trans (Sandpile.podo_mono_step s0 t x)

theorem point_pv_nonneg (n : ℕ) (x : Site 2) : 0 ≤ pv n x :=
  point_podo_nonneg _ _ _

theorem point_pu_nonneg (n : ℕ) (s z : ℤ) : 0 ≤ pu n s z :=
  point_pv_nonneg _ _

theorem point_pu_zero (hR : RadFacts) (n : ℕ) (z : ℤ) : pu n 0 z = 0 := by
  have h0 := point_pu_nonneg n 0 z
  by_contra h
  have hpos : 0 < pv n ![(rad 2 n : ℤ) - 0, z] := by
    have : 0 < pu n 0 z := by omega
    exact this
  have h1 := (hR n).2.1 _ hpos 0
  simp at h1

/-- `Δu ≤ 1` at every site. -/
theorem point_pu_lap (hR : RadFacts) (n : ℕ) (s z : ℤ) :
    pu n (s + 1) z + pu n (s - 1) z + pu n s (z + 1) + pu n s (z - 1) - 4 * pu n s z ≤ 1 := by
  have h := (hR n).1 ![(rad 2 n : ℤ) - s, z]
  rw [point_sig, point_lap] at h
  have h2 := point_source_ge n ![(rad 2 n : ℤ) - s, z]
  have e1 : (rad 2 n : ℤ) - (s + 1) = (rad 2 n : ℤ) - s - 1 := by ring
  have e2 : (rad 2 n : ℤ) - (s - 1) = (rad 2 n : ℤ) - s + 1 := by ring
  unfold pu
  rw [e1, e2]
  omega

theorem point_pv_neg (hS : SourceMonotone) (n : ℕ) (a b : ℤ) : pv n ![a, -b] = pv n ![a, b] := by
  refine le_antisymm (hS n _ _ _ 1 fun i => ?_) (hS n _ _ _ 1 fun i => ?_) <;>
    fin_cases i <;> simp

theorem point_pu_neg (hS : SourceMonotone) (n : ℕ) (s z : ℤ) : pu n s (-z) = pu n s z :=
  point_pv_neg hS n _ _

theorem point_pu_one_le (hS : SourceMonotone) (n : ℕ) (s : ℤ) : pu n s 1 ≤ pu n s 0 := by
  refine hS n _ _ _ 1 fun i => ?_
  fin_cases i <;> simp

/-- `V_s(0) ≤ V_s(j)` on the strip. -/
theorem point_asc {n S : ℕ} (hA : Ascending n S) {s : ℕ} (hs : s ≤ S) {i j : ℕ} (hij : i ≤ j) :
    pu n s i + tri i ≤ pu n s j + tri j := by
  refine monotone_nat_of_le_succ (f := fun j : ℕ => pu n s j + tri j) (fun k => ?_) hij
  have h := hA s hs k
  push_cast
  exact h

/-- At the largest `j` with `V_s(j) = A_s` the second difference in `s` is at most `1`. -/
theorem point_contact (hR : RadFacts) (hS : SourceMonotone) {n S s : ℕ} (hA : Ascending n S)
    (_hs0 : 0 < s) (hsS : s < S) :
    ∃ b : ℕ, (pu n ((s : ℤ) - 1) b + tri b) + (pu n ((s : ℤ) + 1) b + tri b) - 2 * pu n s 0 ≤ 1
      ∧ (pu n s 0 = pu n s 1 + 1 → 1 ≤ b) := by
  classical
  set P : ℕ → Prop := fun j => pu n s j + tri j = pu n s 0 with hP
  have P0 : P 0 := by simp [hP, point_tri_zero]
  set N := (pu n s 0).toNat with hN
  set b := Nat.findGreatest P N with hb
  have Pb : P b := Nat.findGreatest_spec (Nat.zero_le N) P0
  have hbound : ∀ j : ℕ, P j → j ≤ N := by
    intro j hj
    have h1 := point_pu_nonneg n s j
    have h2 := point_two_tri (j : ℤ)
    have h3 : (j : ℤ) ≤ tri j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [point_tri_zero]
      · have : (1 : ℤ) ≤ j := by exact_mod_cast hj0
        nlinarith
    have h4 : pu n s j + tri j = pu n s 0 := hj
    omega
  have hmax : ¬ P (b + 1) := by
    intro h
    have h1 := hbound _ h
    have h2 : b + 1 ≤ b := Nat.le_findGreatest h1 h
    omega
  have hasc : ∀ i j : ℕ, i ≤ j → pu n s i + tri i ≤ pu n s j + tri j :=
    fun i j h => point_asc hA hsS.le h
  have hup : pu n s 0 + 1 ≤ pu n s ((b : ℤ) + 1) + tri ((b : ℤ) + 1) := by
    have h1 := hasc b (b + 1) (Nat.le_succ _)
    push_cast at h1
    have h2 : pu n s b + tri b = pu n s 0 := Pb
    have h3 : pu n s ((b : ℤ) + 1) + tri ((b : ℤ) + 1) ≠ pu n s 0 := by
      intro h
      apply hmax
      simp only [hP]
      push_cast
      exact h
    omega
  have hz : 0 ≤ pu n s ((b : ℤ) + 1) + pu n s ((b : ℤ) - 1) - 2 * pu n s b := by
    have h2 : pu n s b + tri b = pu n s 0 := Pb
    have ht1 := point_tri_succ (b : ℤ)
    have ht2 := point_tri_pred (b : ℤ)
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0] at hup h2 ⊢
      simp only [Nat.cast_zero, zero_add, zero_sub, point_tri_zero, point_tri_one] at hup h2 ⊢
      rw [point_pu_neg hS]
      omega
    · have h1 := hasc 0 (b - 1) (Nat.zero_le _)
      have h3 := hasc (b - 1) b (Nat.sub_le _ _)
      have hc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
      rw [hc] at h1 h3
      simp only [Nat.cast_zero, point_tri_zero] at h1
      omega
  refine ⟨b, ?_, ?_⟩
  · have h := point_pu_lap hR n s b
    have h2 : pu n s b + tri b = pu n s 0 := Pb
    omega
  · intro hgap
    have h1 : P 1 := by
      simp only [hP, Nat.cast_one, point_tri_one]
      omega
    exact Nat.le_findGreatest (hbound 1 h1) h1

end DimRed.Later
