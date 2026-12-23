/-
The lower bound on the axis, `u(s, 0) ≥ T_{s-1} + 1`.
-/
module

public import DimRed.Later.PointBasic
public import DimRed.Later.RadFacts

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

/-- `T_{(j-1)_+}` with `j = R - a` has second differences at most `1`. -/
private theorem lowBound_second (m : ℤ) :
    tri (max (m - 1) 0) + tri (max (m + 1) 0) - 2 * tri (max m 0) ≤ 1 := by
  rcases lt_trichotomy m 0 with h | h | h
  · rw [max_eq_right (by omega : m - 1 ≤ 0), max_eq_right (by omega : m + 1 ≤ 0),
      max_eq_right (by omega : m ≤ 0), point_tri_zero]
    norm_num
  · subst h
    decide
  · rw [max_eq_left (by omega : 0 ≤ m - 1), max_eq_left (by omega : 0 ≤ m + 1),
      max_eq_left (by omega : 0 ≤ m), point_tri_succ, point_tri_pred]
    omega

private theorem lowBound_tri_nonneg (m : ℤ) : 0 ≤ tri (max m 0) := by
  have h := point_two_tri (max m 0)
  have h0 : (0 : ℤ) ≤ max m 0 := le_max_right _ _
  have := mul_nonneg h0 (by omega : (0 : ℤ) ≤ max m 0 + 1)
  omega

theorem lowBound_holds : RadFacts → SourceMonotone → LowBound := by
  intro hR hS n s hs1 hsR
  set R : ℤ := (rad 2 n : ℤ) with hRdef
  have hone : pu n 1 0 = 1 := (hR n).2.2 (by omega)
  rcases eq_or_lt_of_le hs1 with rfl | hs2
  · simp only [Nat.cast_one, sub_self, point_tri_zero, zero_add]
    omega
  by_contra hcon
  have hcon : pu n s 0 ≤ tri ((s : ℤ) - 1) := by omega
  set W : ℤ → ℤ := fun a => tri (max (R - a - 1) 0) with hW
  obtain ⟨⟨T, hT⟩, _, _⟩ := radFacts_stab n
  have hmono : ∀ (t : ℕ) (x : Site 2), Sandpile.podo (source 2 n) t x ≤ pv n x := by
    intro t x
    have h : Monotone fun k => Sandpile.podo (source 2 n) k x :=
      monotone_nat_of_le_succ fun k => Sandpile.podo_mono_step _ k x
    have h1 := h (le_max_left t T)
    simp only at h1
    rwa [hT _ (le_max_right _ _)] at h1
  have hdom : ∀ (t : ℕ) (a b : ℤ), R - s < a →
      Sandpile.podo (source 2 n) t ![a, b] ≤ W a := by
    intro t
    induction t with
    | zero => intro a b _; exact lowBound_tri_nonneg _
    | succ t ih =>
      intro a b ha
      rcases (ih a b ha).lt_or_eq with hlt | heq
      · rw [Sandpile.podo_succ]
        split_ifs <;> omega
      have hsR' : (s : ℤ) ≤ R := by omega
      have hx0 : (![a, b] : Site 2) ≠ 0 := by
        intro h
        have := congrFun h 0
        simp at this
        omega
      have h1 : Sandpile.podo (source 2 n) t ![a + 1, b] ≤ W (a + 1) := ih _ _ (by omega)
      have h2 : Sandpile.podo (source 2 n) t ![a - 1, b] ≤ W (a - 1) := by
        by_cases h : R - s < a - 1
        · exact ih _ _ h
        have ha' : a - 1 = R - s := by omega
        rw [ha']
        have h3 : pv n ![R - s, b] ≤ pv n ![R - s, 0] := by
          refine hS n _ _ _ 1 fun i => ?_
          fin_cases i <;> simp
        have h4 : W (R - s) = tri ((s : ℤ) - 1) := by
          simp only [hW]
          rw [show R - (R - s) - 1 = (s : ℤ) - 1 by ring, max_eq_left (by omega)]
        have h5 : pv n ![R - s, 0] = pu n s 0 := rfl
        have h6 := hmono t ![R - s, b]
        omega
      have h3 : Sandpile.podo (source 2 n) t ![a, b + 1] ≤ W a := ih _ _ ha
      have h4 : Sandpile.podo (source 2 n) t ![a, b - 1] ≤ W a := ih _ _ ha
      have hW2 : W (a + 1) + W (a - 1) - 2 * W a ≤ 1 := by
        simp only [hW]
        rw [show R - (a + 1) - 1 = (R - a - 1) - 1 by ring,
          show R - (a - 1) - 1 = (R - a - 1) + 1 by ring]
        exact lowBound_second _
      rw [Sandpile.podo_succ]
      unfold Sandpile.pconf
      rw [point_source_of_ne n hx0, point_lap, heq, ite_eq_right (by push_cast; omega), add_zero]
  have hzero : pv n ![R - 1, 0] = 0 := by
    have h := hdom T (R - 1) 0 (by omega)
    rw [hT T le_rfl] at h
    have h1 : W (R - 1) = 0 := by
      simp only [hW]
      rw [show R - (R - 1) - 1 = 0 by ring, max_self, point_tri_zero]
    have h2 := point_pv_nonneg n ![R - 1, 0]
    omega
  have : pu n 1 0 = 0 := hzero
  omega

end DimRed.Later
