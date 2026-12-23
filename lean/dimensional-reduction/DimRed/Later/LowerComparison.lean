/-
On the block near the far corner the counts of the large cube are at least those of the
small cube, at every time.
-/
module

public import DimRed.Later.SelfSimBasic

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem lowerComparison_holds (hA : AxisAntitone) (hF : FoldNeighbor) : LowerComparison := by
  intro d k N j hj hjM t
  set h : ℤ := (sideHalf N : ℤ) - (j : ℤ) with hh
  have hjM' : (j : ℤ) + 1 ≤ (sideHalf N : ℤ) := by exact_mod_cast hjM
  induction t with
  | zero =>
    intro x _ _
    exact le_of_eq rfl
  | succ t ih =>
    intro x hx hblock
    set y : Site d := fun i => x i - h with hy
    have hbox : ∀ i, 1 ≤ y i ∧ y i ≤ (j : ℤ) := by
      intro i
      have h1 := (hx i).2
      have h2 := hblock i
      simp only [hy]
      omega
    have hcur : odo d (2 * j) (chips d k) t y ≤ odo d N (chips d k) t x := ih x hx hblock
    have hP1 := (odo_succ_sub_bounds d (2 * j) (chips d k) t y).2
    have hV1 := odo_mono d N (chips d k) (show t ≤ t + 1 by omega) x
    rcases lt_or_eq_of_le hcur with hlt | heq
    · omega
    have hnb : nbrSum (odo d (2 * j) (chips d k) t) y ≤ nbrSum (odo d N (chips d k) t) x := by
      refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
      · by_cases hle : x i + 1 ≤ (sideHalf N : ℤ)
        · have hf : Folded N (x + unit i) := by
            intro l
            by_cases hl : l = i
            · subst hl
              have := (hx l).1
              simp [unit]; omega
            · simpa [unit, hl] using hx l
          have hb : ∀ l, h < (x + unit i) l := by
            intro l
            have := hblock l
            by_cases hl : l = i
            · subst hl; simp [unit]; omega
            · simpa [unit, hl] using this
          have e : (fun l => (x + unit i) l - h) = y + unit i := by
            funext l; simp only [hy, Pi.add_apply]; ring
          have := ih _ hf hb
          rwa [e] at this
        · have hz : odo d (2 * j) (chips d k) t (y + unit i) = 0 := by
            refine odo_eq_zero_of_lt _ _ _ _ i ?_
            rw [sideHalf_two_mul]
            simp [hy, unit]
            omega
          rw [hz]
          exact odo_nonneg _ _ _ _ _
      · by_cases hle : h + 2 ≤ x i
        · have hf : Folded N (x - unit i) := by
            intro l
            by_cases hl : l = i
            · subst hl
              have := (hx l).2
              simp [unit]; omega
            · simpa [unit, hl] using hx l
          have hb : ∀ l, h < (x - unit i) l := by
            intro l
            have := hblock l
            by_cases hl : l = i
            · subst hl; simp [unit]; omega
            · simpa [unit, hl] using this
          have e : (fun l => (x - unit i) l - h) = y - unit i := by
            funext l; simp only [hy, Pi.sub_apply]; ring
          have := ih _ hf hb
          rwa [e] at this
        · have hy1 : y i = 1 := by
            have := hblock i
            simp only [hy]; omega
          rw [odo_fold_even hF k j t y i hy1, heq]
          have hxi : 1 ≤ (x - unit i) i := by
            have := hblock i
            simp [unit]; omega
          have key : odo d N (chips d k) t (x - unit i + unit i)
              ≤ odo d N (chips d k) t (x - unit i) :=
            hA d N (2 * (d : ℤ) + (k : ℤ)) t (x - unit i) i hxi
          have e : x - unit i + unit i = x := by abel
          rwa [e] at key
    rcases Int.lt_or_le (odo d (2 * j) (chips d k) t y)
        (odo d (2 * j) (chips d k) (t + 1) y) with hfire | hwait
    swap
    · omega
    have hfire' : odo d (2 * j) (chips d k) (t + 1) y = odo d (2 * j) (chips d k) t y + 1 := by
      omega
    have hS := le_sandp_of_fire (2 * j) (chips d k) t y (inCube_of_box hbox) hfire'
    have hsand : sandp d (2 * j) (chips d k) t y ≤ sandp d N (chips d k) t x := by
      have hchips : chips d k y = chips d k x := rfl
      simp only [sandp, lap]
      rw [hchips, heq]
      linarith
    have hV : odo d N (chips d k) (t + 1) x = odo d N (chips d k) t x + 1 := by
      rw [odo_succ_eq d N (chips d k) t x (inCube_of_folded hx), ite_eq_left (le_trans hS hsand)]
    omega

end DimRed.Later
