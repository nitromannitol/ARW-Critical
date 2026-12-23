/-
The inequality between a site at one time and its outward neighbour one step later,
up to the hitting time.
-/
module

public import DimRed.Later.SelfSimBasic

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

variable {d : ℕ}

/-- Before the hitting time the counts on the far faces of `[1, j]^d` stay below `j`. -/
theorem odo_lt_of_lt_tau {j k s n : ℕ} (hs : (s : ℕ∞) < tau d j k) (hn : 1 ≤ n) (hns : n ≤ s)
    (a : Site d) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ (j : ℤ)) (hf : ∃ i, a i = (j : ℤ)) :
    odo d (2 * j) (chips d k) n a < (j : ℤ) := by
  by_contra h
  have h1 : tau d j k ≤ (n : ℕ∞) :=
    sInf_le ⟨n, ⟨hn, a, ha, hf, not_lt.mp h⟩, rfl⟩
  have h2 : (s : ℕ∞) < (n : ℕ∞) := lt_of_lt_of_le hs h1
  have h3 : s < n := by exact_mod_cast h2
  omega

theorem lagInequality_holds (_hA : AxisAntitone) (hF : FoldNeighbor) : LagInequality := by
  intro d k j hj s
  induction s with
  | zero =>
    intro _ a ha i
    have h1 : odo d (2 * j) (chips d k) 0 a = 0 := rfl
    have h2 := odo_nonneg d (2 * j) (chips d k) (0 + 1) (a + unit i)
    have h3 := (ha i).1
    omega
  | succ s ih =>
    intro hs a ha i
    have hs' : (s : ℕ∞) < tau d j k :=
      lt_of_le_of_lt (by exact_mod_cast Nat.le_succ s) hs
    have IH := ih hs'
    by_cases hface : a i = (j : ℤ)
    · have h1 := odo_lt_of_lt_tau hs (Nat.le_add_left 1 s) le_rfl a ha ⟨i, hface⟩
      have h2 := odo_nonneg d (2 * j) (chips d k) (s + 1 + 1) (a + unit i)
      omega
    have hlt : a i + 1 ≤ (j : ℤ) := by
      have := (ha i).2
      omega
    have hb : ∀ l, 1 ≤ (a + unit i) l ∧ (a + unit i) l ≤ (j : ℤ) := by
      intro l
      by_cases hl : l = i
      · subst hl
        have := (ha l).1
        simp [unit]
        omega
      · simpa [unit, hl] using ha l
    by_contra hcon
    have hprev := IH a ha i
    have h1 := (odo_succ_sub_bounds d (2 * j) (chips d k) s a).2
    have h2 := (odo_succ_sub_bounds d (2 * j) (chips d k) (s + 1) (a + unit i)).1
    have heq : odo d (2 * j) (chips d k) s a - odo d (2 * j) (chips d k) (s + 1) (a + unit i)
        = a i - 1 := by omega
    have hfire : odo d (2 * j) (chips d k) (s + 1) a = odo d (2 * j) (chips d k) s a + 1 := by
      omega
    have hwait : odo d (2 * j) (chips d k) (s + 1 + 1) (a + unit i)
        = odo d (2 * j) (chips d k) (s + 1) (a + unit i) := by omega
    have hc := (ha i).1
    -- the neighbour sums of the two inputs, axis by axis
    have hnb : nbrSum (odo d (2 * j) (chips d k) s) a
        ≤ nbrSum (odo d (2 * j) (chips d k) (s + 1)) (a + unit i) + 2 * (d : ℤ) * (a i - 1) := by
      have hsum : ∑ l : Fin d, (odo d (2 * j) (chips d k) s (a + unit l)
            + odo d (2 * j) (chips d k) s (a - unit l))
          ≤ ∑ l : Fin d, ((odo d (2 * j) (chips d k) (s + 1) (a + unit i + unit l)
            + odo d (2 * j) (chips d k) (s + 1) (a + unit i - unit l)) + 2 * (a i - 1)) := by
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hl : l = i
        · subst hl
          have e : a + unit l - unit l = a := by abel
          rw [e]
          have hout := IH (a + unit l) hb l
          have hbl : (a + unit l) l = a l + 1 := by simp [unit]
          rw [hbl] at hout
          by_cases h2 : 2 ≤ a l
          · have ha' : ∀ m, 1 ≤ (a - unit l) m ∧ (a - unit l) m ≤ (j : ℤ) := by
              intro m
              by_cases hm : m = l
              · subst hm
                have := (ha m).2
                simp [unit]
                omega
              · simpa [unit, hm] using ha m
            have hin := IH (a - unit l) ha' l
            have e2 : a - unit l + unit l = a := by abel
            have hal : (a - unit l) l = a l - 1 := by simp [unit]
            rw [e2, hal] at hin
            omega
          · have h1' : a l = 1 := by omega
            rw [odo_fold_even hF k j s a l h1']
            omega
        · have hil : i ≠ l := fun h => hl h.symm
          have hplus : odo d (2 * j) (chips d k) s (a + unit l)
              ≤ odo d (2 * j) (chips d k) (s + 1) (a + unit i + unit l) + (a i - 1) := by
            have e : a + unit i + unit l = a + unit l + unit i := by abel
            rw [e]
            by_cases hfl : a l = (j : ℤ)
            · have hz : odo d (2 * j) (chips d k) s (a + unit l) = 0 :=
                odo_eq_zero_of_lt _ _ _ _ l (by rw [sideHalf_two_mul]; simp [unit, hfl])
              have := odo_nonneg d (2 * j) (chips d k) (s + 1) (a + unit l + unit i)
              omega
            · have ha' : ∀ m, 1 ≤ (a + unit l) m ∧ (a + unit l) m ≤ (j : ℤ) := by
                intro m
                by_cases hm : m = l
                · subst hm
                  have h3 := ha m
                  simp [unit]
                  omega
                · simpa [unit, hm] using ha m
              have h := IH (a + unit l) ha' i
              have hai : (a + unit l) i = a i := by simp [unit, hil]
              rw [hai] at h
              omega
          have hminus : odo d (2 * j) (chips d k) s (a - unit l)
              ≤ odo d (2 * j) (chips d k) (s + 1) (a + unit i - unit l) + (a i - 1) := by
            by_cases h2 : 2 ≤ a l
            · have e : a + unit i - unit l = a - unit l + unit i := by abel
              rw [e]
              have ha' : ∀ m, 1 ≤ (a - unit l) m ∧ (a - unit l) m ≤ (j : ℤ) := by
                intro m
                by_cases hm : m = l
                · subst hm
                  have := (ha m).2
                  simp [unit]
                  omega
                · simpa [unit, hm] using ha m
              have h := IH (a - unit l) ha' i
              have hai : (a - unit l) i = a i := by simp [unit, hil]
              rw [hai] at h
              omega
            · have h1' : a l = 1 := by
                have := (ha l).1
                omega
              have h1'' : (a + unit i) l = 1 := by simp [unit, hl, h1']
              rw [odo_fold_even hF k j s a l h1', odo_fold_even hF k j (s + 1) _ l h1'']
              omega
          omega
      rw [Finset.sum_add_distrib (g := fun _ => 2 * (a i - 1)), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin,
        nsmul_eq_mul] at hsum
      unfold nbrSum
      linarith
    have hS1 := le_sandp_of_fire (2 * j) (chips d k) s a (inCube_of_box ha) hfire
    have hS2 := sandp_lt_of_wait (2 * j) (chips d k) (s + 1) (a + unit i) (inCube_of_box hb) hwait
    have hle : sandp d (2 * j) (chips d k) s a
        ≤ sandp d (2 * j) (chips d k) (s + 1) (a + unit i) := by
      have hP : odo d (2 * j) (chips d k) s a
          = odo d (2 * j) (chips d k) (s + 1) (a + unit i) + (a i - 1) := by omega
      have hchips : chips d k a = chips d k (a + unit i) := rfl
      simp only [sandp, lap]
      rw [hchips, hP]
      linarith
    omega

end DimRed.Later
