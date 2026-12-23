module

public import DimRed.Later.Pieces

@[expose] public section

/-!
# The two extremes of the sandwich

The line of side `2r` and the line of side `N` have the same count at distance `s ≤ r` until
round `r² + r - s + 2`, where the longer line moves ahead by one.
-/

namespace DimRed.Later

open LatticeProb DimRed

/-- The difference of two successive values of `P_j`. -/
theorem linP_sub_pred (j i : ℤ) : linP j i - linP j (i - 1) = j - i + 1 := by
  unfold linP
  have h1 : 2 * (i * (i - 1) / 2) = i * (i - 1) := by
    refine Int.mul_ediv_cancel' ?_
    have h := Int.even_mul_succ_self (i - 1)
    rw [show (i - 1) * (i - 1 + 1) = i * (i - 1) by ring] at h
    exact h.two_dvd
  have h2 : 2 * ((i - 1) * (i - 1 - 1) / 2) = (i - 1) * (i - 1 - 1) := by
    refine Int.mul_ediv_cancel' ?_
    have h := Int.even_mul_succ_self (i - 2)
    rw [show (i - 2) * (i - 2 + 1) = (i - 1) * (i - 1 - 1) by ring] at h
    exact h.two_dvd
  have h3 : i * (i - 1) / 2 - (i - 1) * (i - 1 - 1) / 2 = i - 1 := by
    have h4 : i * (i - 1) - (i - 1) * (i - 1 - 1) = 2 * (i - 1) := by ring
    omega
  have h5 : j * i - j * (i - 1) = j := by ring
  omega

/-- The line formula at a time `r² + k` before `(r + 1)²`, at a site `i ≤ r` of a longer
line. -/
theorem lineFormula_window (M r k : ℕ) (i : ℤ) (hM : r < M) (hk : k < 2 * r + 1)
    (hi : i ≤ (r : ℤ)) :
    lineFormula M (r ^ 2 + k) i = linP r i + min i (max 0 (((k : ℤ) + i - r) / 2)) := by
  have hlt : r ^ 2 + k < (r + 1) ^ 2 := by
    have e : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    omega
  have hM2 : r ^ 2 + k < M ^ 2 := lt_of_lt_of_le hlt (Nat.pow_le_pow_left hM 2)
  have hsq : Nat.sqrt (r ^ 2 + k) = r := by
    have h1 : r ≤ Nat.sqrt (r ^ 2 + k) := by
      rw [Nat.le_sqrt']
      exact Nat.le_add_right _ _
    have h2 : Nat.sqrt (r ^ 2 + k) < r + 1 := by
      rw [Nat.sqrt_lt']
      exact hlt
    omega
  have hn : ((r ^ 2 + k : ℕ) : ℤ) - (r : ℤ) ^ 2 = (k : ℤ) := by
    push_cast
    ring
  unfold lineFormula
  rw [ite_eq_right (not_le.2 hM2)]
  simp only [hsq, hn]
  rw [ite_eq_left hi]

theorem lineCompare_holds (hD : LineDynamic) : LineCompare := by
  intro N r hr s hs1 hsr
  dsimp only
  set tstar : ℕ := ((r : ℤ) ^ 2 + r - s + 2).toNat with htstar
  have hr1 : 1 ≤ r := by omega
  have hsh : sideHalf (2 * r) = r := by unfold sideHalf; omega
  have htc : (tstar : ℤ) = (r : ℤ) ^ 2 + r - s + 2 := by
    rw [htstar, Int.toNat_of_nonneg]
    have : (0 : ℤ) ≤ (r : ℤ) ^ 2 := sq_nonneg _
    omega
  have hA : ∀ t : ℕ, lineOdo (2 * r) t s = lineFormula r t s := by
    intro t
    have h := hD (2 * r) t s hs1 (by rw [hsh]; exact hsr)
    rwa [hsh] at h
  have hB : ∀ t : ℕ, lineOdo N t s = lineFormula (sideHalf N) t s := fun t =>
    hD N t s hs1 (by omega)
  have hlarge : ∀ t : ℕ, r ^ 2 ≤ t → lineFormula r t s = linP r s := by
    intro t ht
    unfold lineFormula
    rw [ite_eq_left ht]
  have hts : r ^ 2 ≤ tstar := by
    have h : ((r ^ 2 : ℕ) : ℤ) ≤ (tstar : ℤ) := by
      push_cast
      omega
    exact_mod_cast h
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [hA, hB]
    by_cases htr : t < r ^ 2
    · have htM : t < sideHalf N ^ 2 := lt_of_lt_of_le htr (Nat.pow_le_pow_left hr.le 2)
      unfold lineFormula
      rw [ite_eq_right (not_le.2 htr), ite_eq_right (not_le.2 htM)]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_lt.1 htr)
      have htZ : (t : ℤ) = (r : ℤ) ^ 2 + k := by
        rw [hk]
        push_cast
        ring
      have hkb : (k : ℤ) ≤ (r : ℤ) - s + 1 := by
        have : (t : ℤ) < (tstar : ℤ) := by exact_mod_cast ht
        omega
      rw [hlarge t (not_lt.1 htr), hk,
        lineFormula_window (sideHalf N) r k s hr (by omega) hsr]
      omega
  · rw [hA]
    exact hlarge _ hts
  · rw [hB]
    have hk : tstar = r ^ 2 + (r - s.toNat + 2) := by
      have h : (tstar : ℤ) = ((r ^ 2 + (r - s.toNat + 2) : ℕ) : ℤ) := by
        rw [htc]
        have hsn : s.toNat ≤ r := by omega
        push_cast [Nat.cast_sub hsn]
        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ s)]
        ring
      exact_mod_cast h
    by_cases h2 : r - s.toNat + 2 < 2 * r + 1
    · rw [hk, lineFormula_window (sideHalf N) r _ s hr h2 hsr]
      omega
    · exfalso
      omega

end DimRed.Later
