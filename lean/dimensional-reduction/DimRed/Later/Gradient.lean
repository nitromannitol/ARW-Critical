/-
The gradient bound in the transverse direction: the difference of the values at two mirror
points is compared with an explicit barrier on a box.
-/
module

public import DimRed.Later.PointBasic
public import DimRed.Later.Pieces2

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

/-- `Δu ≥ -2` away from the source. -/
private theorem gradient_lap_lower (hN : SigNonneg) (n : ℕ) (s z : ℤ) (hs : s < (rad 2 n : ℤ)) :
    -2 ≤ pu n (s + 1) z + pu n (s - 1) z + pu n s (z + 1) + pu n s (z - 1) - 4 * pu n s z := by
  have h := hN n ![(rad 2 n : ℤ) - s, z]
  have hx : (![(rad 2 n : ℤ) - s, z] : Site 2) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
    omega
  rw [point_sig, point_lap, point_source_of_ne n hx] at h
  have e1 : (rad 2 n : ℤ) - (s + 1) = (rad 2 n : ℤ) - s - 1 := by ring
  have e2 : (rad 2 n : ℤ) - (s - 1) = (rad 2 n : ℤ) - s + 1 := by ring
  unfold pu
  rw [e1, e2]
  omega

theorem gradient_holds : DoubleBound → MinPrinciple → SourceMonotone → RadFacts → SigNonneg →
    Gradient := by
  intro hD hM hS hR hN
  obtain ⟨C, hD⟩ := hD
  set K : ℝ := max C 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  refine ⟨2 * K + 4, by linarith, fun n s p q hs1 hsR hpq => ?_⟩
  set m : ℕ := (q - p + 1) / 2 with hm
  have hm1 : 1 ≤ m := by omega
  have hq1 : q ≤ p + 2 * m := by omega
  have hq2 : 2 * m ≤ 2 * (q - p) := by omega
  -- monotonicity
  have hsRz : 12 * (s : ℤ) ≤ (rad 2 n : ℤ) := by exact_mod_cast hsR
  have hs1z : (1 : ℤ) ≤ s := by exact_mod_cast hs1
  have htop : ∀ a z : ℤ, 0 ≤ a → a ≤ 2 * (s : ℤ) → pu n a z ≤ pu n (2 * (s : ℤ)) 0 := by
    intro a z ha0 ha
    refine hS n _ _ _ 1 fun i => ?_
    fin_cases i
    · simp
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      omega
    · simp
  have hA : (pu n (2 * (s : ℤ)) 0 : ℝ) ≤ K * (s : ℝ) ^ 2 := by
    have h := hD n s hs1 hsR
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hsmall : pu n s ((p : ℤ) + 2 * m) ≤ pu n s q := by
    refine hS n _ _ _ 1 fun i => ?_
    fin_cases i
    · simp
    · simp
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hq1
  have key : ((pu n s p - pu n s ((p : ℤ) + 2 * m) : ℤ) : ℝ) ≤ (K + 2) * s * (2 * m) := by
    have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    rcases le_or_gt m s with hms | hms
    swap
    · have h1 : pu n s p ≤ pu n (2 * (s : ℤ)) 0 := htop _ _ (by omega) (by omega)
      have h2 := point_pu_nonneg n s ((p : ℤ) + 2 * m)
      have h3 : ((pu n s p - pu n s ((p : ℤ) + 2 * m) : ℤ) : ℝ) ≤ (pu n (2 * (s : ℤ)) 0 : ℝ) := by
        exact_mod_cast (by omega : pu n s p - pu n s ((p : ℤ) + 2 * m) ≤ pu n (2 * (s : ℤ)) 0)
      have h4 : (s : ℝ) ≤ m := by exact_mod_cast hms.le
      have h5 : K * (s : ℝ) ^ 2 ≤ K * s * m := by
        rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left h4 (mul_nonneg hK0 (by positivity))
      have h6 : K * s * m ≤ (K + 2) * s * (2 * m) := by
        have h7 : (0 : ℝ) ≤ (s : ℝ) * m := by positivity
        nlinarith [mul_nonneg hK0 h7]
      linarith
    set j : ℤ := (p : ℤ) + m with hj
    set F : ℤ → ℤ → ℤ := fun a b => pu n ((s : ℤ) + a) (j - b) - pu n ((s : ℤ) + a) (j + b)
      with hF
    set G : ℤ → ℤ → ℝ := fun a b =>
      K * (a : ℝ) ^ 2 + (K + 2) * ((b : ℝ) * (2 * s - b)) - (F a b : ℝ) with hG
    have hbd : ∀ a b : ℤ, -(s : ℤ) ≤ a → a ≤ s → 0 ≤ b → b ≤ s →
        (a = -(s : ℤ) ∨ a = s ∨ b = 0 ∨ b = s) → 0 ≤ G a b := by
      intro a b ha1 ha2 hb1 hb2 h
      have hFle : (F a b : ℝ) ≤ K * (s : ℝ) ^ 2 := by
        have h1 := htop ((s : ℤ) + a) (j - b) (by omega) (by omega)
        have h2 := point_pu_nonneg n ((s : ℤ) + a) (j + b)
        have h3 : (F a b : ℝ) ≤ (pu n (2 * (s : ℤ)) 0 : ℝ) := by
          exact_mod_cast (show F a b ≤ pu n (2 * (s : ℤ)) 0 by simp only [hF]; omega)
        exact h3.trans hA
      have hb1r : (0 : ℝ) ≤ b := by exact_mod_cast hb1
      have hb2r : (b : ℝ) ≤ s := by exact_mod_cast hb2
      have hbb : (0 : ℝ) ≤ (b : ℝ) * (2 * s - b) := mul_nonneg hb1r (by linarith)
      have hsq : 0 ≤ K * (a : ℝ) ^ 2 := mul_nonneg hK0 (sq_nonneg _)
      have hprod : 0 ≤ (K + 2) * ((b : ℝ) * (2 * s - b)) := mul_nonneg (by linarith) hbb
      simp only [hG]
      rcases h with h | h | h | h
      · have : (a : ℝ) ^ 2 = (s : ℝ) ^ 2 := by
          rw [h]
          push_cast
          ring
        rw [this]
        linarith
      · have : (a : ℝ) ^ 2 = (s : ℝ) ^ 2 := by
          rw [h]
          push_cast
          ring
        rw [this]
        linarith
      · have h0 : F a b = 0 := by simp only [hF, h, sub_zero, add_zero, sub_self]
        rw [h0, h]
        push_cast
        nlinarith
      · have hbs : (b : ℝ) = s := by
          rw [h]
          push_cast
          ring
        have e : (K + 2) * ((b : ℝ) * (2 * s - b)) = K * (s : ℝ) ^ 2 + 2 * (s : ℝ) ^ 2 := by
          rw [hbs]
          ring
        nlinarith [sq_nonneg (s : ℝ)]
    set g : Site 2 → ℝ := fun x => G (x 0) (x 1) with hg
    set V : Finset (Site 2) := Finset.Icc ![-((s : ℤ) - 1), 1] ![(s : ℤ) - 1, (s : ℤ) - 1]
      with hV
    have hmem : ∀ x : Site 2, x ∈ V ↔
        (-((s : ℤ) - 1) ≤ x 0 ∧ 1 ≤ x 1) ∧ (x 0 ≤ (s : ℤ) - 1 ∧ x 1 ≤ (s : ℤ) - 1) := by
      intro x
      simp only [hV, Finset.mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    have hout : ∀ y : Site 2, -(s : ℤ) ≤ y 0 → y 0 ≤ s → 0 ≤ y 1 → y 1 ≤ s → y ∉ V → 0 ≤ g y := by
      intro y h1 h2 h3 h4 h5
      rw [hmem] at h5
      exact hbd _ _ h1 h2 h3 h4 (by omega)
    have hsum : ∀ x : Site 2, nbrSumR g x
        = G (x 0 + 1) (x 1) + G (x 0 - 1) (x 1) + (G (x 0) (x 1 + 1) + G (x 0) (x 1 - 1)) := by
      intro x
      simp [nbrSumR, Fin.sum_univ_two, hg, unit]
    have hpos : ∀ x ∈ V, 0 ≤ g x := by
      refine hM 2 (by norm_num) V g (fun x hx => ?_) (fun x hx i => ?_)
      · rw [hmem] at hx
        rw [hsum]
        set a := x 0 with ha
        set b := x 1 with hb
        have hgx : g x = G a b := rfl
        rw [hgx]
        have hlow := gradient_lap_lower hN n ((s : ℤ) + a) (j - b) (by omega)
        have hup := point_pu_lap hR n ((s : ℤ) + a) (j + b)
        have hΔ : -3 ≤ F (a + 1) b + F (a - 1) b + F a (b + 1) + F a (b - 1) - 4 * F a b := by
          simp only [hF]
          rw [show (s : ℤ) + (a + 1) = (s : ℤ) + a + 1 by ring,
            show (s : ℤ) + (a - 1) = (s : ℤ) + a - 1 by ring,
            show j - (b + 1) = j - b - 1 by ring, show j - (b - 1) = j - b + 1 by ring,
            show j + (b + 1) = j + b + 1 by ring, show j + (b - 1) = j + b - 1 by ring]
          omega
        have hΔr : (-3 : ℝ) ≤ (F (a + 1) b : ℝ) + F (a - 1) b + F a (b + 1) + F a (b - 1)
            - 4 * F a b := by exact_mod_cast hΔ
        have e : G (a + 1) b + G (a - 1) b + (G a (b + 1) + G a (b - 1)) - 4 * G a b
            = -4 - ((F (a + 1) b : ℝ) + F (a - 1) b + F a (b + 1) + F a (b - 1) - 4 * F a b) := by
          simp only [hG]
          push_cast
          ring
        push_cast
        linarith
      · rw [hmem] at hx
        constructor
        · intro h
          refine hout _ ?_ ?_ ?_ ?_ h <;> fin_cases i <;> simp [unit] <;> omega
        · intro h
          refine hout _ ?_ ?_ ?_ ?_ h <;> fin_cases i <;> simp [unit] <;> omega
    have hG0 : 0 ≤ G 0 m := by
      rcases hms.lt_or_eq with h | h
      · have hx : (![0, (m : ℤ)] : Site 2) ∈ V := by
          rw [hmem]
          simp
          omega
        have := hpos _ hx
        simpa [hg] using this
      · exact hbd 0 m (by omega) (by omega) (by omega) (by omega) (by omega)
    have hF0 : F 0 m = pu n s p - pu n s ((p : ℤ) + 2 * m) := by
      simp only [hF, hj]
      rw [add_zero, show (p : ℤ) + m - m = p by ring, show (p : ℤ) + m + m = p + 2 * m by ring]
    simp only [hG] at hG0
    rw [hF0] at hG0
    have h1 : (K + 2) * ((m : ℝ) * (2 * s - m)) ≤ (K + 2) * s * (2 * m) := by
      have h2 : (m : ℝ) * (2 * s - m) ≤ s * (2 * m) := by nlinarith [sq_nonneg (m : ℝ)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
    push_cast at hG0 ⊢
    nlinarith
  have hfin : ((pu n s p - pu n s q : ℤ) : ℝ)
      ≤ ((pu n s p - pu n s ((p : ℤ) + 2 * m) : ℤ) : ℝ) := by
    exact_mod_cast (by omega : pu n s p - pu n s q ≤ pu n s p - pu n s ((p : ℤ) + 2 * m))
  have h2 : (2 * m : ℝ) ≤ 2 * ((q : ℝ) - p) := by
    have h : ((2 * m : ℕ) : ℝ) ≤ ((2 * (q - p) : ℕ) : ℝ) := by exact_mod_cast hq2
    push_cast [hpq.le] at h
    exact h
  have h3 : (K + 2) * s * (2 * m) ≤ (K + 2) * s * (2 * ((q : ℝ) - p)) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) (by positivity))
  calc ((pu n s p - pu n s q : ℤ) : ℝ) ≤ (K + 2) * s * (2 * m) := hfin.trans key
    _ ≤ (K + 2) * s * (2 * ((q : ℝ) - p)) := h3
    _ = (2 * K + 4) * s * ((q : ℝ) - p) := by ring

end DimRed.Later
