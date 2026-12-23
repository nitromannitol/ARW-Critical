/-
On `[0, S / 2]` the axis values are `T_s - (s - a)_+`.
-/
module

public import DimRed.Later.PointBasic

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem axisFormula_holds : RadFacts → LowBound → SourceMonotone → AxisFormula := by
  intro hR hL hS n S hS2 hSR hA
  set J := S / 2 with hJ
  set E : ℕ → ℤ := fun s => tri s - pu n s 0 with hE
  set D : ℕ → ℤ := fun s => E (s + 1) - E s with hD
  have hE0 : E 0 = 0 := by
    simp only [hE, Nat.cast_zero, point_tri_zero, point_pu_zero hR, sub_zero]
  have hE1 : E 1 = 0 := by
    simp only [hE, Nat.cast_one, point_tri_one, (hR n).2.2 (by omega), sub_self]
  have hES : E S ≤ (S : ℤ) - 1 := by
    have h1 := hL n S (by omega) hSR.le
    have h2 := point_tri_pred (S : ℤ)
    simp only [hE]
    omega
  have hstep : ∀ s : ℕ, s + 1 < S → D s ≤ D (s + 1) := by
    intro s hs
    obtain ⟨b, hb, _⟩ := point_contact hR hS hA (Nat.succ_pos s) hs
    have c1 : ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) := by push_cast; ring
    have c2 : ((s + 1 : ℕ) : ℤ) + 1 = ((s + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [c1, c2] at hb
    have hl := point_asc hA (s := s) (by omega) (Nat.zero_le b)
    have hr := point_asc hA (s := s + 2) (by omega) (Nat.zero_le b)
    simp only [Nat.cast_zero, point_tri_zero, add_zero] at hl hr
    have t1 := point_tri_succ (s : ℤ)
    have t2 := point_tri_succ ((s : ℤ) + 1)
    have d1 : ((s + 1 : ℕ) : ℤ) = (s : ℤ) + 1 := by push_cast; ring
    have d2 : ((s + 1 + 1 : ℕ) : ℤ) = (s : ℤ) + 1 + 1 := by push_cast; ring
    have d3 : ((s + 2 : ℕ) : ℤ) = (s : ℤ) + 1 + 1 := by push_cast; ring
    simp only [hD, hE]
    rw [d1] at hb ⊢
    rw [d2]
    rw [d3] at hb hr
    omega
  have hmono : ∀ i j : ℕ, i ≤ j → j < S → D i ≤ D j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (hstep j hj)
  have hD0 : D 0 = 0 := by simp only [hD, zero_add, hE0, hE1, sub_self]
  have hDnn : ∀ s : ℕ, s < S → 0 ≤ D s := fun s hs => hD0 ▸ hmono 0 s (Nat.zero_le _) hs
  have hEsucc : ∀ s : ℕ, E (s + 1) = E s + D s := fun s => by simp only [hD]; ring
  have hEnn : ∀ s : ℕ, s ≤ S → 0 ≤ E s := by
    intro s
    induction s with
    | zero => intro _; omega
    | succ s ih =>
      intro hs
      have := hDnn s (by omega)
      have := ih (by omega)
      have := hEsucc s
      omega
  have hD1 : ∀ s : ℕ, s < J → D s ≤ 1 := by
    intro s hs
    by_contra h
    have h2 : ∀ t : ℕ, s ≤ t → t ≤ S → E s + 2 * ((t : ℤ) - s) ≤ E t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _; omega
      | succ t ht ih =>
        intro htS
        have h3 := ih (by omega)
        have h4 := hmono s t ht (by omega)
        have h5 := hEsucc t
        push_cast
        omega
    have h3 := h2 S (by omega) le_rfl
    have h4 := hEnn s (by omega)
    omega
  have hex : ∃ s : ℕ, D s ≠ 0 ∨ J ≤ s := ⟨J, Or.inr le_rfl⟩
  classical
  set a := Nat.find hex with ha
  have haJ : a ≤ J := Nat.find_le (Or.inr le_rfl)
  have ha1 : 1 ≤ a := by
    rw [Nat.one_le_iff_ne_zero]
    intro h
    have h1 := Nat.find_spec hex
    rw [← ha, h] at h1
    rcases h1 with h1 | h1
    · exact h1 hD0
    · omega
  have hlow : ∀ s : ℕ, s < a → D s = 0 := by
    intro s hs
    have h := Nat.find_min hex hs
    push Not at h
    exact h.1
  have hhigh : ∀ s : ℕ, a ≤ s → s < J → D s = 1 := by
    intro s has hsJ
    have haJ' : a < J := by omega
    have h1 : D a ≠ 0 := by
      rcases Nat.find_spec hex with h | h
      · exact h
      · omega
    have h2 := hDnn a (by omega)
    have h3 := hmono a s has (by omega)
    have h4 := hD1 s hsJ
    omega
  have hform : ∀ s : ℕ, s ≤ J → E s = max ((s : ℤ) - a) 0 := by
    intro s
    induction s with
    | zero => intro _; rw [hE0]; omega
    | succ s ih =>
      intro hs
      have h1 := ih (by omega)
      have h2 := hEsucc s
      rcases lt_or_ge s a with h | h
      · have := hlow s h
        push_cast
        omega
      · have := hhigh s h (by omega)
        push_cast
        omega
  refine ⟨a, ha1, haJ, fun s hs => ?_⟩
  have := hform s hs
  simp only [hE] at this
  omega

end DimRed.Later
