/-
Lines 405 to 408: the restriction of the least solution to a
subinterval is the least solution there, at the inputs that actually cross its two ends.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Blocks

open ArwStacks

namespace ArwHyper

open Lib_Blocks

theorem P1_Restriction_holds (𝓜 : Set Model) : P1_Restriction 𝓜 := by
  intro _ ω hω h u m a c k k' hkk hk'
  set zb : ℕ → ℤ := zN h ω u m a c with hzb
  set y : ℕ → ℤ := dp ω u zb with hy
  set a' : ℤ := cutR h ω u m a c k with ha'
  set c' : ℤ := cutL h ω u m a c k' with hc'
  set n : ℕ := k' - k with hn
  set v : ℤ := u + k with hv
  have hsupb : IsSup h ω u m a c zb := zN_isSup hω h u m a c
  have ea : a' = fr ω u a y k := by rw [ha', cutR_eq h ω u m a c k (by omega)]
  have ec : c' = fl ω u m c y k' := by rw [hc', cutL_eq]
  -- the fluxes of a configuration on the block, read on the whole interval
  have hsite : ∀ i : ℕ, v + 1 + (i : ℤ) = u + 1 + ((k + i : ℕ) : ℤ) := by
    intro i; rw [hv]; push_cast; ring
  have hfr : ∀ (p : ℕ → ℤ) (i : ℕ), i ≤ n → (∀ j < i, p j = y (k + j)) →
      fr ω v a' p i = fr ω u a y (k + i) := by
    intro p i _ hp
    by_cases h0 : i = 0
    · subst h0
      rw [add_zero, ← ea]; rfl
    · have e1 : k + i ≠ 0 := by omega
      have e2 : v + (i : ℤ) = u + ((k + i : ℕ) : ℤ) := by rw [hv]; push_cast; ring
      have e3 : k + (i - 1) = k + i - 1 := by omega
      unfold fr
      rw [ite_eq_right h0, ite_eq_right e1, hp (i - 1) (by omega), e2, e3]
  have hfl : ∀ (p : ℕ → ℤ) (i : ℕ), i ≤ n → (∀ j, i ≤ j → j < n → p j = y (k + j)) →
      fl ω v n c' p i = fl ω u m c y (k + i) := by
    intro p i hi hp
    by_cases h1 : i < n
    · have e1 : k + i < m := by omega
      have e2 : v + (i : ℤ) + 1 = u + ((k + i : ℕ) : ℤ) + 1 := by rw [hv]; push_cast; ring
      unfold fl
      rw [ite_eq_left h1, ite_eq_left e1, hp i le_rfl h1, e2]
    · have e1 : k + i = k' := by omega
      rw [e1, ← ec]
      unfold fl
      rw [ite_eq_right h1]
  set zs : ℕ → ℤ := zN h ω v n a' c' with hzs
  -- the whole solution, shifted, is a supersolution on the block
  have h1 : ∀ i < n, zs i ≤ zb (k + i) := by
    have hsup : IsSup h ω v n a' c' (fun i => zb (k + i)) := by
      intro i hi
      have hdp : ∀ j, dp ω v (fun i => zb (k + i)) j = y (k + j) := by
        intro j
        simp only [dp, hy, hsite]
      rw [hfr _ i hi.le (fun j _ => hdp j), hfl _ (i + 1) hi (fun j _ _ => hdp j), hsite]
      exact hsupb (k + i) (by omega)
    exact zN_le hω hsup
  -- and the block solution, glued back, is a supersolution on the whole interval
  set W : ℕ → ℤ := fun j => if k ≤ j ∧ j < k' then zs (j - k) else zb j with hW
  have hWin : ∀ i < n, W (k + i) = zs i := by
    intro i hi
    have e : k + i - k = i := by omega
    simp only [hW]
    rw [ite_eq_left (by omega), e]
  have hWle : ∀ j < m, dp ω u W j ≤ y j := by
    intro j _
    refine dp_le ω u ?_
    simp only [hW]
    split_ifs with hj
    · have e : k + (j - k) = j := by omega
      have := h1 (j - k) (by omega)
      rwa [e] at this
    · exact le_rfl
  have hWdp : ∀ i < n, dp ω u W (k + i) = dp ω v zs i := by
    intro i hi
    simp only [dp, hWin i hi, hsite]
  have hsupW : IsSup h ω u m a c W := by
    intro j hj
    by_cases hin : k ≤ j ∧ j < k'
    · obtain ⟨i, rfl⟩ : ∃ i, j = k + i := ⟨j - k, by omega⟩
      have hi : i < n := by omega
      have hL : fr ω u a (dp ω u W) (k + i) ≤ fr ω v a' (dp ω v zs) i := by
        by_cases h0 : i = 0
        · subst h0
          have : fr ω v a' (dp ω v zs) 0 = a' := rfl
          rw [this, ea, add_zero]
          exact fr_le ω u le_rfl fun _ => hWle _ (by omega)
        · have e1 : k + i ≠ 0 := by omega
          have e2 : u + ((k + i : ℕ) : ℤ) = v + (i : ℤ) := by rw [hv]; push_cast; ring
          have e3 : k + i - 1 = k + (i - 1) := by omega
          unfold fr
          rw [ite_eq_right h0, ite_eq_right e1, e3, hWdp (i - 1) (by omega), e2]
      have hR : fl ω u m c (dp ω u W) (k + i + 1) ≤ fl ω v n c' (dp ω v zs) (i + 1) := by
        by_cases h2 : i + 1 < n
        · have e1 : k + i + 1 < m := by omega
          have e2 : u + ((k + i + 1 : ℕ) : ℤ) + 1 = v + ((i + 1 : ℕ) : ℤ) + 1 := by
            rw [hv]; push_cast; ring
          have e3 : k + i + 1 = k + (i + 1) := by omega
          unfold fl
          rw [ite_eq_left h2, ite_eq_left e1, e2, e3, hWdp (i + 1) h2]
        · have e1 : k + i + 1 = k' := by omega
          have : fl ω v n c' (dp ω v zs) (i + 1) = c' := by
            unfold fl
            rw [ite_eq_right h2]
          rw [this, ec, e1]
          exact fl_le ω u m le_rfl fun h3 => hWle _ h3
      have hb := zN_isSup hω h v n a' c' i hi
      rw [← hzs, hsite] at hb
      rw [hWin i hi]
      exact le_trans (add_le_add (add_le_add le_rfl hL) hR) hb
    · have e : W j = zb j := by
        simp only [hW]
        rw [ite_eq_right hin]
      rw [e]
      refine le_trans ?_ (hsupb j hj)
      exact add_le_add (add_le_add le_rfl (fr_le ω u le_rfl fun _ => hWle _ (by omega)))
        (fl_le ω u m le_rfl fun h3 => hWle _ h3)
  have h2 : ∀ i < n, zb (k + i) ≤ zs i := by
    intro i hi
    have := zN_le hω hsupW (k + i) (by omega)
    rwa [hWin i hi] at this
  have hdp : ∀ i < n, dp ω v zs i = y (k + i) := by
    intro i hi
    have e : zs i = zb (k + i) := le_antisymm (h1 i hi) (h2 i hi)
    simp only [dp, hy, e, hsite]
  rw [outS_eq, ← hzs, hfl _ 0 (Nat.zero_le _) (fun j _ hj => hdp j hj),
    hfr _ n le_rfl hdp, add_zero]
  have e : k + n = k' := by omega
  rw [e, cutL_eq h ω u m a c k, cutR_eq h ω u m a c k' hk']

end ArwHyper

#print axioms ArwHyper.P1_Restriction_holds
