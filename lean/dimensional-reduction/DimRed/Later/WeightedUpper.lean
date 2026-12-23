/-
The upper comparison: the counts on the large cube are bounded by the continued counts of
the small cube at a delayed time.
-/
module

public import DimRed.Later.SelfSimBasic

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

variable {d : ℕ}

theorem contP_of_le {j k t : ℕ} (h : (t : ℕ∞) ≤ tau d j k) (a : Site d) :
    contP d j k t a = odo d (2 * j) (chips d k) t a := by
  unfold contP; rw [ite_eq_left h]

theorem contP_nonneg (j k t : ℕ) (a : Site d) : 0 ≤ contP d j k t a := by
  unfold contP
  split_ifs
  · exact odo_nonneg _ _ _ _ _
  · exact add_nonneg (odo_nonneg _ _ _ _ _) (Int.natCast_nonneg _)

/-- Once the continued count stops increasing, the time is before the hitting time and the
count of the small cube waits too. -/
theorem contP_step (j k s : ℕ) (a : Site d) :
    contP d j k s a + 1 ≤ contP d j k (s + 1) a ∨
      (((s + 1 : ℕ) : ℕ∞) ≤ tau d j k ∧ contP d j k (s + 1) a = contP d j k s a ∧
        odo d (2 * j) (chips d k) (s + 1) a = odo d (2 * j) (chips d k) s a) := by
  by_cases h1 : ((s + 1 : ℕ) : ℕ∞) ≤ tau d j k
  · have h0 : (s : ℕ∞) ≤ tau d j k := le_trans (by exact_mod_cast Nat.le_succ s) h1
    rw [contP_of_le h1, contP_of_le h0]
    have hm := odo_mono d (2 * j) (chips d k) (show s ≤ s + 1 by omega) a
    rcases lt_or_eq_of_le hm with h | h
    · left; omega
    · right; exact ⟨h1, h.symm, h.symm⟩
  · left
    have htop : tau d j k ≠ ⊤ := fun h => h1 (by rw [h]; exact le_top)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    have hns : n < s + 1 := by
      rw [← hn] at h1
      have : ¬ s + 1 ≤ n := fun h => h1 (by exact_mod_cast h)
      omega
    have hv : (tau d j k).toNat = n := by rw [← hn]; rfl
    have h2 : contP d j k (s + 1) a
        = odo d (2 * j) (chips d k) n a + ((s + 1 - n : ℕ) : ℤ) := by
      unfold contP; rw [ite_eq_right h1, hv]
    have h3 : contP d j k s a = odo d (2 * j) (chips d k) n a + ((s - n : ℕ) : ℤ) := by
      by_cases h4 : (s : ℕ∞) ≤ tau d j k
      · have hsn : s ≤ n := by rw [← hn] at h4; exact_mod_cast h4
        have : s = n := by omega
        rw [contP_of_le h4, this]; simp
      · unfold contP; rw [ite_eq_right h4, hv]
    rw [h2, h3]
    omega

theorem contP_le_succ (j k s : ℕ) (a : Site d) : contP d j k s a ≤ contP d j k (s + 1) a := by
  rcases contP_step j k s a with h | h
  · omega
  · exact le_of_eq h.2.1.symm

/-- The delay changes only through the coordinate which changes. -/
theorem projDelay_change (h : ℤ) (x y : Site d) (i : Fin d) (hxy : ∀ l, l ≠ i → y l = x l) :
    projDelay h y + (h + 1 - x i).toNat = projDelay h x + (h + 1 - y i).toNat := by
  unfold projDelay
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add (f := fun l => (h + 1 - x l).toNat) _ (Finset.mem_univ i)]
  have : ∑ l ∈ Finset.univ.erase i, (h + 1 - y l).toNat
      = ∑ l ∈ Finset.univ.erase i, (h + 1 - x l).toNat :=
    Finset.sum_congr rfl fun l hl => by rw [hxy l (Finset.ne_of_mem_erase hl)]
  omega

theorem projSite_add_of_le (h : ℤ) (x : Site d) (i : Fin d) (hx : h + 1 ≤ x i) :
    projSite h (x + unit i) = projSite h x + unit i := by
  funext l
  by_cases hl : l = i
  · subst hl; simp [projSite, unit]; omega
  · simp [projSite, unit, hl]

theorem projSite_add_of_lt (h : ℤ) (x : Site d) (i : Fin d) (hx : x i ≤ h) :
    projSite h (x + unit i) = projSite h x := by
  funext l
  by_cases hl : l = i
  · subst hl; simp [projSite, unit]; omega
  · simp [projSite, unit, hl]

theorem projSite_sub_of_lt (h : ℤ) (x : Site d) (i : Fin d) (hx : h + 2 ≤ x i) :
    projSite h (x - unit i) = projSite h x - unit i := by
  funext l
  by_cases hl : l = i
  · subst hl; simp [projSite, unit]; omega
  · simp [projSite, unit, hl]

theorem projSite_sub_of_le (h : ℤ) (x : Site d) (i : Fin d) (hx : x i ≤ h + 1) :
    projSite h (x - unit i) = projSite h x := by
  funext l
  by_cases hl : l = i
  · subst hl; simp [projSite, unit]; omega
  · simp [projSite, unit, hl]

theorem weightedUpper_holds (hL : LagInequality) (hF : FoldNeighbor) : WeightedUpper := by
  intro d k N j hj hjM t
  induction t with
  | zero =>
    intro x _
    have h0 : odo d N (chips d k) 0 x = 0 := rfl
    rw [h0]
    exact contP_nonneg _ _ _ _
  | succ t ih =>
    intro x hx
    set M : ℤ := (sideHalf N : ℤ) with hM
    have hjM' : (j : ℤ) + 1 ≤ M := by rw [hM]; exact_mod_cast hjM
    set h : ℤ := M - (j : ℤ) with hh
    set D : ℕ := projDelay h x with hD
    set a : Site d := projSite h x with ha
    have hbox : ∀ l, 1 ≤ a l ∧ a l ≤ (j : ℤ) := by
      intro l
      have := (hx l).2
      simp only [ha, projSite]
      omega
    have hcur : odo d N (chips d k) t x ≤ contP d j k (t + D) a := ih x hx
    show odo d N (chips d k) (t + 1) x ≤ contP d j k (t + 1 + D) a
    have hV1 := (odo_succ_sub_bounds d N (chips d k) t x).2
    have hW1 := contP_le_succ j k (t + D) a
    have e1 : t + 1 + D = t + D + 1 := by omega
    rw [e1]
    rcases lt_or_eq_of_le hcur with hlt | heq
    · omega
    rcases contP_step j k (t + D) a with hinc | ⟨hτ, hsame, hPw⟩
    · omega
    rw [hsame, ← heq]
    refine le_of_eq ?_
    -- the site of the large cube waits
    rw [odo_succ_eq d N (chips d k) t x (inCube_of_folded hx), ite_eq_right, add_zero]
    have hτ0 : ((t + D : ℕ) : ℕ∞) ≤ tau d j k := le_trans (by exact_mod_cast Nat.le_succ _) hτ
    have hVP : odo d N (chips d k) t x = odo d (2 * j) (chips d k) (t + D) a := by
      rw [heq, contP_of_le hτ0]
    have hbound : ∀ y : Site d, Folded N y → ∀ u : ℕ, t + projDelay h y = u →
        (u : ℕ∞) ≤ tau d j k →
        odo d N (chips d k) t y ≤ odo d (2 * j) (chips d k) u (projSite h y) := by
      intro y hy u hu huτ
      have := ih y hy
      rwa [hu, contP_of_le huτ] at this
    have hzero : ∀ (y : Site d) (l : Fin d), M < y l → ∀ (u : ℕ) (b : Site d),
        odo d N (chips d k) t y ≤ odo d (2 * j) (chips d k) u b := by
      intro y l hy u b
      rw [odo_eq_zero_of_lt N _ t y l hy]
      exact odo_nonneg _ _ _ _ _
    have hnb : nbrSum (odo d N (chips d k) t) x
        ≤ nbrSum (odo d (2 * j) (chips d k) (t + D)) a := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hxi := hx i
      have hsame_add : ∀ l, l ≠ i → (x + unit i) l = x l := fun l hl => by simp [unit, hl]
      have hsame_sub : ∀ l, l ≠ i → (x - unit i) l = x l := fun l hl => by simp [unit, hl]
      have hai : (x + unit i) i = x i + 1 := by simp [unit]
      have hsi : (x - unit i) i = x i - 1 := by simp [unit]
      have hDadd := projDelay_change h x (x + unit i) i hsame_add
      have hDsub := projDelay_change h x (x - unit i) i hsame_sub
      rw [hai, ← hD] at hDadd
      rw [hsi, ← hD] at hDsub
      have hfold_add : x i + 1 ≤ M → Folded N (x + unit i) := by
        intro hle l
        by_cases hl : l = i
        · subst hl; rw [hai]; omega
        · rw [hsame_add l hl]; exact hx l
      have hfold_sub : 2 ≤ x i → Folded N (x - unit i) := by
        intro hle l
        by_cases hl : l = i
        · subst hl; rw [hsi]; omega
        · rw [hsame_sub l hl]; exact hx l
      by_cases hc1 : h + 1 ≤ x i
      · -- the outward step projects directly
        have hout : odo d N (chips d k) t (x + unit i)
            ≤ odo d (2 * j) (chips d k) (t + D) (a + unit i) := by
          by_cases hle : x i + 1 ≤ M
          · have := hbound _ (hfold_add hle) (t + D) (by omega) hτ0
            rwa [projSite_add_of_le h x i hc1, ← ha] at this
          · exact hzero _ i (by rw [hai]; omega) _ _
        refine add_le_add hout ?_
        by_cases hc2 : h + 2 ≤ x i
        · have := hbound _ (hfold_sub (by omega)) (t + D) (by omega) hτ0
          rwa [projSite_sub_of_lt h x i hc2, ← ha] at this
        · have hxi1 : x i = h + 1 := by omega
          have h1 := hbound _ (hfold_sub (by omega)) (t + D + 1) (by omega) hτ
          rw [projSite_sub_of_le h x i (by omega), ← ha] at h1
          have hai1 : a i = 1 := by simp only [ha, projSite]; omega
          rw [odo_fold_even hF k j (t + D) a i hai1, ← hPw]
          exact h1
      · have hai1 : a i = 1 := by simp only [ha, projSite]; omega
        have hD1 : 1 ≤ D := by omega
        have hle : x i + 1 ≤ M := by omega
        have hτm : ((t + D - 1 : ℕ) : ℕ∞) ≤ tau d j k :=
          le_trans (by exact_mod_cast Nat.sub_le _ _) hτ0
        have hbefore : odo d N (chips d k) t (x + unit i)
            ≤ odo d (2 * j) (chips d k) (t + D - 1) a := by
          have := hbound _ (hfold_add hle) (t + D - 1) (by omega) hτm
          rwa [projSite_add_of_lt h x i (by omega), ← ha] at this
        have hout : odo d N (chips d k) t (x + unit i)
            ≤ odo d (2 * j) (chips d k) (t + D) (a + unit i) := by
          have hlt : ((t + D - 1 : ℕ) : ℕ∞) < tau d j k := by
            refine lt_of_lt_of_le ?_ hτ0
            exact_mod_cast Nat.sub_lt (by omega) Nat.one_pos
          have hlag := hL d k j hj (t + D - 1) hlt a hbox i
          have es : t + D - 1 + 1 = t + D := by omega
          rw [es, hai1] at hlag
          omega
        have hin : odo d N (chips d k) t (x - unit i)
            ≤ odo d (2 * j) (chips d k) (t + D) a := by
          by_cases hc2 : 2 ≤ x i
          · have h1 := hbound _ (hfold_sub hc2) (t + D + 1) (by omega) hτ
            rw [projSite_sub_of_le h x i (by omega), ← ha] at h1
            rwa [hPw] at h1
          · have hx1 : x i = 1 := by omega
            have hfo : odo d N (chips d k) t (x - unit i)
                = odo d N (chips d k) t (if Even N then x else x + unit i) :=
              hF d N (2 * (d : ℤ) + (k : ℤ)) t x i hx1
            rw [hfo]
            split_ifs
            · exact le_of_eq hVP
            · exact le_trans hbefore (odo_mono _ _ _ (by omega) _)
        rw [odo_fold_even hF k j (t + D) a i hai1]
        exact add_le_add hout hin
    have hsand : sandp d N (chips d k) t x ≤ sandp d (2 * j) (chips d k) (t + D) a := by
      have hchips : chips d k x = chips d k a := rfl
      simp only [sandp, lap]
      rw [hchips, hVP]
      linarith
    have hw := sandp_lt_of_wait (2 * j) (chips d k) (t + D) a (inCube_of_box hbox) hPw
    omega

end DimRed.Later
