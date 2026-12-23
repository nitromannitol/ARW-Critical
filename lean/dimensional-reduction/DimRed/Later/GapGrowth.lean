/-
The growth of `G(k) = max_{s ≤ k} (e(s, k - s) - s / 2)`, `e = T_s - u`.
Below `F = 2 (e - s / 2)` is used, so that everything is an integer.
-/
module

public import DimRed.Later.PointBasic

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

/-- `2 (e(s, z) - s / 2)`. -/
private noncomputable def gapGrowthF (n s : ℕ) (z : ℤ) : ℤ :=
  2 * (tri s - pu n s z) - s

private noncomputable def gapGrowthG (n k : ℕ) : ℤ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun s => gapGrowthF n s ((k : ℤ) - s)

private theorem gapGrowth_le (n k s : ℕ) (z : ℤ) (hs : s ≤ k) (hz : z = (k : ℤ) - s) :
    gapGrowthF n s z ≤ gapGrowthG n k := by
  subst hz
  exact Finset.le_sup' (fun s => gapGrowthF n s ((k : ℤ) - s))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hs))

private theorem gapGrowth_attained (n k : ℕ) :
    ∃ s : ℕ, s ≤ k ∧ gapGrowthG n k = gapGrowthF n s ((k : ℤ) - s) := by
  obtain ⟨s, hs, h⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := k))
    (fun s => gapGrowthF n s ((k : ℤ) - s))
  exact ⟨s, Nat.le_of_lt_succ (Finset.mem_range.1 hs), h⟩

private theorem gapGrowth_left (hR : RadFacts) (n : ℕ) (z : ℤ) : gapGrowthF n 0 z = 0 := by
  simp [gapGrowthF, point_tri_zero, point_pu_zero hR]

private theorem gapGrowth_nonneg (hR : RadFacts) (n k : ℕ) : 0 ≤ gapGrowthG n k := by
  have h := gapGrowth_le n k 0 ((k : ℤ) - (0 : ℕ)) (Nat.zero_le _) rfl
  rwa [gapGrowth_left hR] at h

/-- The second difference at an interior maximum. -/
private theorem gapGrowth_second (hR : RadFacts) (n k s : ℕ) (hs0 : 0 < s) (hsk : s < k)
    (hmax : gapGrowthG n k = gapGrowthF n s ((k : ℤ) - s)) :
    2 * gapGrowthG n k + 1 ≤ gapGrowthG n (k + 1) + gapGrowthG n (k - 1) := by
  have h1 := gapGrowth_le n (k + 1) (s + 1) ((k : ℤ) - s) (by omega) (by push_cast; ring)
  have h2 := gapGrowth_le n (k + 1) s ((k : ℤ) - s + 1) (by omega) (by push_cast; ring)
  have h3 := gapGrowth_le n (k - 1) (s - 1) ((k : ℤ) - s) (by omega) (by omega)
  have h4 := gapGrowth_le n (k - 1) s ((k : ℤ) - s - 1) (by omega) (by omega)
  have hl := point_pu_lap hR n s ((k : ℤ) - s)
  have t1 := point_tri_succ (s : ℤ)
  have t2 := point_tri_pred (s : ℤ)
  have c1 : ((s + 1 : ℕ) : ℤ) = (s : ℤ) + 1 := by push_cast; ring
  have c2 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
  unfold gapGrowthF at h1 h2 h3 h4 hmax
  rw [c1] at h1
  rw [c2] at h3
  omega

theorem gapGrowth_holds : RadFacts → SourceMonotone → GapGrowth := by
  intro hR _ n J a _ ha haJ hF hgap
  have hsec : ∀ k : ℕ, 1 ≤ k → k < J → 0 < gapGrowthG n k →
      (∀ _ : gapGrowthG n k = gapGrowthF n k ((k : ℤ) - k), False) →
      2 * gapGrowthG n k + 1 ≤ gapGrowthG n (k + 1) + gapGrowthG n (k - 1) := by
    intro k _ _ hpos hright
    obtain ⟨s, hs, h⟩ := gapGrowth_attained n k
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with rfl | h0
      · rw [gapGrowth_left hR] at h; omega
      · exact h0
    have hsk : s < k := by
      rcases lt_or_eq_of_le hs with h' | rfl
      · exact h'
      · exact (hright h).elim
    exact gapGrowth_second hR n k s hs0 hsk h
  have hbottom : ∀ k : ℕ, k ≤ J → gapGrowthF n k ((k : ℤ) - k)
      = 2 * max ((k : ℤ) - a) 0 - k := by
    intro k hk
    unfold gapGrowthF
    rw [sub_self, hF k hk]
    ring
  have hmono : ∀ k : ℕ, k ≤ 2 * a → gapGrowthG n k ≤ gapGrowthG n (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨s, hs, h⟩ := gapGrowth_attained n 0
      obtain rfl : s = 0 := by omega
      rw [h, gapGrowth_left hR]
      exact gapGrowth_nonneg hR n 1
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      rcases (gapGrowth_nonneg hR n (k + 1)).lt_or_eq with hpos | h0
      · have h := hsec (k + 1) (by omega) (by omega) hpos (fun h => by
          rw [hbottom (k + 1) (by omega)] at h
          omega)
        rw [show k + 1 - 1 = k by omega] at h
        omega
      · rw [← h0]
        exact gapGrowth_nonneg hR n _
  have hdiff : ∀ m : ℕ, 2 * a + m < J →
      (m : ℤ) ≤ gapGrowthG n (2 * a + m + 1) - gapGrowthG n (2 * a + m) := by
    intro m
    induction m with
    | zero =>
      intro _
      have := hmono (2 * a) le_rfl
      simp only [Nat.add_zero, Nat.cast_zero]
      omega
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      set k := 2 * a + m + 1 with hk
      have hcand : (k : ℤ) - 2 * a + 1 ≤ gapGrowthG n k := by
        have h := gapGrowth_le n k (k - 1) 1 (Nat.sub_le _ _) (by omega)
        have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have h1 := hF (k - 1) (by omega)
        have h2 := hgap (k - 1) (by omega) (by omega)
        unfold gapGrowthF at h
        rw [hc] at h h1 h2
        omega
      have h := hsec k (by omega) (by omega) (by omega) (fun h => by
        rw [hbottom k (by omega)] at h
        omega)
      rw [show k - 1 = 2 * a + m by omega] at h
      rw [show 2 * a + (m + 1) = k by omega]
      push_cast
      omega
  have hsum : ∀ m : ℕ, 2 * a + 1 + m ≤ J →
      (m : ℤ) * (m + 1) ≤ 2 * gapGrowthG n (2 * a + 1 + m) := by
    intro m
    induction m with
    | zero =>
      intro _
      have := gapGrowth_nonneg hR n (2 * a + 1 + 0)
      simp only [Nat.cast_zero, zero_mul]
      omega
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      have h := hdiff (m + 1) (by omega)
      rw [show 2 * a + (m + 1) + 1 = 2 * a + 1 + (m + 1) by omega,
        show 2 * a + (m + 1) = 2 * a + 1 + m by omega] at h
      push_cast at h ⊢
      nlinarith
  obtain ⟨s, hs, h⟩ := gapGrowth_attained n J
  refine ⟨s, hs, ?_⟩
  have hfin := hsum (J - (2 * a + 1)) (by omega)
  rw [show 2 * a + 1 + (J - (2 * a + 1)) = J by omega, h] at hfin
  have hc : ((J - (2 * a + 1) : ℕ) : ℤ) = (J : ℤ) - 2 * a - 1 := by omega
  rw [hc] at hfin
  unfold gapGrowthF at hfin
  have hr : ((J : ℝ) - 2 * a - 1) * ((J : ℝ) - 2 * a - 1 + 1)
      ≤ 2 * (2 * ((tri s - pu n s ((J : ℤ) - s) : ℤ) : ℝ) - s) := by
    exact_mod_cast hfin
  linarith

end DimRed.Later
