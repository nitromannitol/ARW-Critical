import ArwHockey.Box
import ArwHockey.Counts

/-!
The uniform convergence in mean, from the deficit at the time `⌊n rhoC⌋`.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology NNReal

namespace ArwHockey

theorem meanPiece : MeanPiece := by
  intro hW hM hO hD d lam hd hlam ε hε
  set z : ℝ := (rhoC d lam : ℝ) with hz
  have hz0 : 0 ≤ z := NNReal.coe_nonneg _
  have hdef := (hD d lam hd hlam).eventually_const_lt (show z - ε / 2 < z by linarith)
  filter_upwards [eventually_ge_atTop 1, hdef] with L hL hlow k
  have hV := vbox_nonempty d hL
  have hn : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  set n : ℝ := (L : ℝ) ^ d with hndef
  set m : ℕ := ⌊n * z⌋₊ with hm
  set b : ℕ → ℝ := fun k => meanCount (chain d lam (vbox d L) k) with hb
  have hmz : (m : ℝ) ≤ n * z := Nat.floor_le (by positivity)
  have hbm : n * z - n * (ε / 2) ≤ b m := by
    have h := (lt_div_iff₀ hn).mp hlow
    linarith [show (z - ε / 2) * n = n * z - n * (ε / 2) by ring]
  have hbz : ∀ j, b j ≤ n * z := fun j => by
    refine (meanCount_chain_le hW hO hd hlam hV j).trans_eq ?_
    rw [vbox_card, Nat.cast_pow]
  have hlaw : ∀ j, (∀ y, 0 ≤ chain d lam (vbox d L) j y) ∧
      ∑ y, chain d lam (vbox d L) j y = 1 := fun j => (hM d lam hd hlam _ hV j).1
  have hsupp : ∀ j y, chain d lam (vbox d L) j y ≠ 0 → occ y ≤ j :=
    fun j => (hM d lam hd hlam _ hV j).2.2.2
  -- the mean of a function of the number of particles, with the factor `1 / n` taken out
  have hscale : ∀ (j : ℕ) (c : ℝ) (y : vbox d L → Bool),
      chain d lam (vbox d L) j y * |frac y - c / n| =
        chain d lam (vbox d L) j y * |(occ y : ℝ) - c| / n := by
    intro j c y
    unfold frac
    rw [← hndef, div_sub_div_same, abs_div, abs_of_pos hn, mul_div_assoc]
  rcases le_or_gt k m with hk | hk
  · have hkz : (k : ℝ) / n ≤ z := by
      rw [div_le_iff₀ hn, mul_comm]
      exact (Nat.cast_le.mpr hk).trans hmz
    have hcurve : curve d lam ((k : ℝ) / n) = (k : ℝ) / n := min_eq_left hkz
    have habs : ∑ y, chain d lam (vbox d L) k y * |(occ y : ℝ) - k| = k - b k := by
      have h : ∀ y : vbox d L → Bool, chain d lam (vbox d L) k y * |(occ y : ℝ) - k| =
          chain d lam (vbox d L) k y * k - chain d lam (vbox d L) k y * (occ y : ℝ) := by
        intro y
        by_cases h0 : chain d lam (vbox d L) k y = 0
        · simp [h0]
        · have hy : (occ y : ℝ) ≤ k := Nat.cast_le.mpr (hsupp k y h0)
          rw [abs_of_nonpos (sub_nonpos.mpr hy)]
          ring
      rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_sub_distrib, ← Finset.sum_mul,
        (hlaw k).2, one_mul]
      rfl
    -- the number of additions minus the mean number of particles does not decrease
    have hgrow : ∀ j, k ≤ j → (k : ℝ) - b k ≤ j - b j := by
      intro j hj
      induction hj with
      | refl => exact le_rfl
      | step _ ih =>
        have h := (hM d lam hd hlam _ hV ‹ℕ›).2.2.1
        refine ih.trans ?_
        simp only [hb, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
        linarith
    rw [hcurve, Finset.sum_congr rfl fun y _ => hscale k k y, ← Finset.sum_div, habs,
      div_le_iff₀ hn]
    have := hgrow m hk
    have := mul_pos hn hε
    linarith [show ε * n = n * ε by ring, show n * (ε / 2) = n * ε / 2 by ring]
  · have hkz : n * z < (k : ℝ) := (Nat.floor_lt (by positivity)).mp hk
    have hcurve : curve d lam ((k : ℝ) / n) = n * z / n := by
      rw [mul_div_cancel_left₀ _ hn.ne']
      refine min_eq_right ?_
      rw [le_div_iff₀ hn, mul_comm]
      exact hkz.le
    set g : (vbox d L → Bool) → ℝ := fun y => max (n * z - (occ y : ℝ)) 0 with hg
    have hanti : Monotone (fun y => -g y) := by
      intro a c hac
      have h : (occ a : ℝ) ≤ occ c := Nat.cast_le.mpr (occ_mono hac)
      exact neg_le_neg (max_le_max (by linarith) le_rfl)
    have hgk : ∑ y, g y * chain d lam (vbox d L) k y ≤ n * z - b m := by
      have h := chain_stochLE hM hd hlam hV hk.le _ hanti
      simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at h
      refine h.trans (le_of_eq ?_)
      have h' : ∀ y : vbox d L → Bool, g y * chain d lam (vbox d L) m y =
          chain d lam (vbox d L) m y * (n * z) -
            chain d lam (vbox d L) m y * (occ y : ℝ) := by
        intro y
        by_cases h0 : chain d lam (vbox d L) m y = 0
        · simp [h0]
        · have hy : (occ y : ℝ) ≤ n * z := (Nat.cast_le.mpr (hsupp m y h0)).trans hmz
          rw [hg]
          dsimp only
          rw [max_eq_left (sub_nonneg.mpr hy)]
          ring
      rw [Finset.sum_congr rfl fun y _ => h' y, Finset.sum_sub_distrib, ← Finset.sum_mul,
        (hlaw m).2, one_mul]
      rfl
    have habs : ∑ y, chain d lam (vbox d L) k y * |(occ y : ℝ) - n * z| =
        2 * ∑ y, g y * chain d lam (vbox d L) k y + (b k - n * z) := by
      have h : ∀ y : vbox d L → Bool, chain d lam (vbox d L) k y * |(occ y : ℝ) - n * z| =
          2 * (g y * chain d lam (vbox d L) k y) +
            (chain d lam (vbox d L) k y * (occ y : ℝ) -
              chain d lam (vbox d L) k y * (n * z)) := by
        intro y
        have e : |(occ y : ℝ) - n * z| = 2 * g y + ((occ y : ℝ) - n * z) := by
          rcases le_total ((occ y : ℝ)) (n * z) with hy | hy
          · rw [hg]
            dsimp only
            rw [max_eq_left (sub_nonneg.mpr hy), abs_of_nonpos (sub_nonpos.mpr hy)]
            ring
          · rw [hg]
            dsimp only
            rw [max_eq_right (sub_nonpos.mpr hy), abs_of_nonneg (sub_nonneg.mpr hy)]
            ring
        rw [e]
        ring
      rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, (hlaw k).2, one_mul]
      rfl
    rw [hcurve, Finset.sum_congr rfl fun y _ => hscale k (n * z) y, ← Finset.sum_div, habs,
      div_le_iff₀ hn]
    have := hbz k
    linarith [show ε * n = n * ε by ring, show n * (ε / 2) = n * ε / 2 by ring]

#print axioms meanPiece

end ArwHockey
