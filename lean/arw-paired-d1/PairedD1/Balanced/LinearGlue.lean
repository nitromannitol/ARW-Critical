/-
Line 869: the residual of an interval is at most twice the sum of the
residuals of its blocks at their actual inputs. The cuts of the block inputs are the two fluxes of
the whole interval (`cutR`, `cutL`), so the restriction property gives the outputs of each block,
and the linear identity has weights in `[0, 1]`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

open MeasureTheory ArwStacks ArwDensity

namespace ArwHyper

private lemma LinearGlueStmt_two {w₁ w₂ u v : ℝ} (h₁ : 0 ≤ w₁) (h₁' : w₁ ≤ 1) (h₂ : 0 ≤ w₂)
    (h₂' : w₂ ≤ 1) : |w₁ * u + w₂ * v| ≤ 2 * max |u| |v| := by
  have e1 : |w₁ * u| ≤ |u| := by
    rw [abs_mul, abs_of_nonneg h₁]
    exact mul_le_of_le_one_left (abs_nonneg _) h₁'
  have e2 : |w₂ * v| ≤ |v| := by
    rw [abs_mul, abs_of_nonneg h₂]
    exact mul_le_of_le_one_left (abs_nonneg _) h₂'
  have := abs_add_le (w₁ * u) (w₂ * v)
  have := le_max_left |u| |v|
  have := le_max_right |u| |v|
  linarith

theorem LinearGlueStmt_holds (𝓜 : Set Model) : LinearGlueStmt 𝓜 := by
  intro good restriction _ linear lam hlam
  filter_upwards [good lam hlam] with ω hω
  intro θ m K s hs0 hsK hs a c
  obtain ⟨h, hh⟩ : ∃ h : ℤ → ℤ, h = balanced (lam.rho) θ := ⟨_, rfl⟩
  have hresp : ∀ (u : ℤ) (n : ℕ) (a c : ℤ), resp lam θ ω u n a c = respS h ω u n a c := by
    intro u n a c
    subst hh
    unfold resp respS outS
    split_ifs <;> rfl
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℤ, R = cutR h ω 0 m a c := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℤ, L = cutL h ω 0 m a c := ⟨_, rfl⟩
  have hR0 : R 0 = a := by
    rw [hR]
    simp [cutR]
  have hLm : L m = c := by
    rw [hL]
    simp [cutL]
  have hout : outS h ω 0 m a c = (L 0, R m) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [hR0, hLm]
      simp [outS]
    · have h1 : m - 1 < m := Nat.sub_lt hm Nat.one_pos
      rw [hR, hL]
      unfold outS cutL cutR
      rw [dite_eq_left hm, dite_eq_left hm, ite_eq_right hm.ne', dite_eq_left h1]
      simp
  have hle : ∀ i j, i ≤ j → j ≤ K → s i ≤ s j := by
    intro i j hij
    induction hij with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun hj => (ih (Nat.le_of_succ_le hj)).trans (hs _ hj).le
  have hsm : ∀ i ≤ K, s i ≤ m := fun i hi => hsK ▸ hle i K hi le_rfl
  have hblock : ∀ i < K,
      resAt lam θ ω (s i) (s (i + 1) - s i) (cutA lam θ ω m a c (s i))
          (cutC lam θ ω m a c (s (i + 1)))
        = max |(R (s i) : ℝ) - L (s i)
              - ((R (s i) : ℝ) - L (s (i + 1))) / (((s (i + 1) - s i : ℕ) : ℝ) + 1)|
            |(L (s (i + 1)) : ℝ) - R (s (i + 1))
              - ((L (s (i + 1)) : ℝ) - R (s i)) / (((s (i + 1) - s i : ℕ) : ℝ) + 1)| := by
    intro i hi
    have hlt := hs i hi
    have hm1 : s (i + 1) ≤ m := hsm (i + 1) hi
    have hA : cutA lam θ ω m a c (s i) = R (s i) := by
      unfold cutA
      split_ifs with h0
      · rw [h0, hR0]
      · have hpos : 0 < s i := Nat.pos_of_ne_zero h0
        have hsim : s i < m := lt_of_lt_of_le hlt hm1
        have hk : s i - 1 < m := lt_of_le_of_lt (Nat.sub_le _ _) hsim
        rw [hR]
        unfold cutInt cutR
        rw [dite_eq_left ⟨hpos, hsim⟩, ite_eq_right h0, dite_eq_left hk]
        dsimp only
        rw [sub_sub_cancel, hh]
        rfl
    have hC : cutC lam θ ω m a c (s (i + 1)) = L (s (i + 1)) := by
      unfold cutC
      split_ifs with h0
      · rw [h0, hLm]
      · have hpos : 0 < s (i + 1) := lt_of_le_of_lt (Nat.zero_le _) hlt
        have hsim : s (i + 1) < m := lt_of_le_of_ne hm1 h0
        rw [hL]
        unfold cutInt cutL
        rw [dite_eq_left ⟨hpos, hsim⟩, dite_eq_left hsim, hh]
        rfl
    have hres := restriction ω hω h 0 m a c (s i) (s (i + 1)) hlt.le hm1
    rw [zero_add, ← hR, ← hL] at hres
    rw [hA, hC]
    unfold resAt bigger
    rw [hresp]
    unfold respS
    rw [hres]
    push_cast
    rfl
  have glue := linear K s hs0 (fun i hi => (hs i hi).le) (fun i => (R (s i) : ℝ))
    (fun i => (L (s i) : ℝ))
  dsimp only at glue
  simp only [hs0, hsK] at glue
  rw [hR0, hLm] at glue
  obtain ⟨g1, g2⟩ := glue
  have hw : ∀ x : ℕ, x ≤ m + 1 →
      0 ≤ 1 - (x : ℝ) / ((m : ℝ) + 1) ∧ 1 - (x : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
    intro x hx
    have h1 : (x : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hx
    have h2 : (x : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 h1
    have h3 : (0 : ℝ) ≤ (x : ℝ) / ((m : ℝ) + 1) := by positivity
    constructor <;> linarith
  rw [Finset.sum_congr rfl fun i hi => hblock i (Finset.mem_range.1 hi)]
  unfold resAt bigger
  rw [hresp]
  unfold respS
  rw [hout]
  dsimp only
  rw [Int.cast_sub, Int.cast_sub]
  refine max_le ?_ ?_
  · rw [g1, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hiK := Finset.mem_range.1 hi
    have w1 := hw (s i) ((hsm i hiK.le).trans (Nat.le_succ _))
    have w2 := hw (s (i + 1) + 1) (Nat.succ_le_succ (hsm (i + 1) hiK))
    exact LinearGlueStmt_two w1.1 w1.2 w2.1 w2.2
  · rw [g2, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hiK := Finset.mem_range.1 hi
    have w1 := hw (s i) ((hsm i hiK.le).trans (Nat.le_succ _))
    have w2 := hw (s (i + 1) + 1) (Nat.succ_le_succ (hsm (i + 1) hiK))
    exact LinearGlueStmt_two (by linarith [w1.2]) (by linarith [w1.1]) (by linarith [w2.2])
      (by linarith [w2.1])

end ArwHyper

#print axioms ArwHyper.LinearGlueStmt_holds
