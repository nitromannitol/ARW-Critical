/-
The outer part of the axis has height three except at one pair of sites.
-/
module

public import DimRed.Later.PointBasic

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem outerAxis_holds : Transverse → AxisFormula → GapVanishes → AxisHeight → SigInvariant →
    OuterAxis := by
  intro hT hF hG hH hI
  obtain ⟨c0, hc0, hT⟩ := hT
  obtain ⟨J0, hG⟩ := hG
  set c : ℝ := min c0 (1 / 2) with hc
  have hcpos : 0 < c := lt_min hc0 (by norm_num)
  have hchalf : c ≤ 1 / 2 := min_le_right _ _
  have hcc0 : c ≤ c0 := min_le_left _ _
  refine ⟨c / 100, by positivity, by linarith, ⌈(2 * (J0 : ℝ) + 2) / c⌉₊, fun n hn => ?_⟩
  set R := rad 2 n with hR
  have hcR : 2 * (J0 : ℝ) + 2 ≤ c * R := by
    have h := Nat.le_of_ceil_le hn
    rw [div_le_iff₀ hcpos] at h
    linarith
  set S := ⌊c * R⌋₊ with hS
  have hSle : (S : ℝ) ≤ c * R := Nat.floor_le (by positivity)
  have hSJ : 2 * J0 + 2 ≤ S := Nat.le_floor (by push_cast; linarith)
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h | h
    swap
    · exact h
    rw [h] at hcR
    simp only [Nat.cast_zero, mul_zero] at hcR
    have : (0 : ℝ) ≤ J0 := Nat.cast_nonneg _
    linarith
  have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hSR : S < R := by
    have h1 : (S : ℝ) < R := by
      have h2 : c * R ≤ 1 / 2 * R := mul_le_mul_of_nonneg_right hchalf (by positivity)
      linarith
    exact_mod_cast h1
  have hA : Ascending n S := by
    intro s hs j
    have hs' : (s : ℝ) ≤ c0 * (rad 2 n : ℝ) := by
      have h1 : (s : ℝ) ≤ S := by exact_mod_cast hs
      have h2 : c * R ≤ c0 * R := mul_le_mul_of_nonneg_right hcc0 (by positivity)
      rw [← hR]
      linarith
    have h := hT n s j (j + 1) hs' (Nat.le_succ j)
    push_cast at h
    exact h
  obtain ⟨a, ha1, haS, hform⟩ := hF n S (by omega) hSR hA
  have hgap := hG n S a hSR (by omega) hA ha1 haS hform
  refine ⟨(R : ℤ) - a, fun x hx hxR hxp hxm => ?_⟩
  set s := (R : ℤ) - |x| with hs
  have hs0 : 0 ≤ s := by omega
  obtain ⟨s', hs'⟩ := Int.eq_ofNat_of_zero_le hs0
  have hs40 : 40 * s' ≤ S := by
    refine Nat.le_floor ?_
    have h1 : ((s' : ℤ) : ℝ) = (R : ℝ) - |(x : ℝ)| := by
      rw [← hs', hs]
      push_cast
      ring
    push_cast at h1 ⊢
    have h2 : (s' : ℝ) < c / 100 * R := by nlinarith
    have h3 : (0 : ℝ) ≤ c * R := by positivity
    linarith
  have hsJ : s' ≤ S / 2 / 20 := by omega
  have h := hH n (S / 2) a s' hR1 (by omega) (by omega) hform (fun _ => hgap s' hsJ)
  have hax : (R : ℤ) - s' = |x| := by omega
  rw [hax] at h
  have hinv : sig 2 n ![x, 0] = sig 2 n ![|x|, 0] := by
    refine hI n _ _ 1 fun i => ?_
    fin_cases i <;> simp
  rw [hinv, h, ite_eq_right]
  rintro ⟨h1, _⟩
  have h2 : |x| = (R : ℤ) - a := by omega
  rcases abs_choice x with h3 | h3
  · exact hxp (by omega)
  · exact hxm (by omega)

end DimRed.Later
