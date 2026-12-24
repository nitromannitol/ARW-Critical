/-
Line 405: two adjacent blocks, each solved at inputs not below what the
other sends, glue to a supersolution of the whole interval; the least solution is below it.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Blocks

open ArwStacks

namespace ArwHyper

open Lib_Blocks

theorem P1_Glue_holds (𝓜 : Set Model) : P1_Glue 𝓜 := by
  intro _ ω hω h u k l a c x z hx hz
  rw [outS_eq] at hx hz
  simp only at hx hz
  set z1 : ℕ → ℤ := zN h ω u k a z with hz1
  set z2 : ℕ → ℤ := zN h ω (u + k) l x c with hz2
  set W : ℕ → ℤ := fun j => if j < k then z1 j else z2 (j - k) with hW
  have hsite : ∀ i : ℕ, u + (k : ℤ) + 1 + (i : ℤ) = u + 1 + ((k + i : ℕ) : ℤ) := by
    intro i; push_cast; ring
  have hW1 : ∀ j < k, dp ω u W j = dp ω u z1 j := by
    intro j hj
    simp only [dp, hW, ite_eq_left hj]
  have hW2 : ∀ i : ℕ, dp ω u W (k + i) = dp ω (u + k) z2 i := by
    intro i
    have e : k + i - k = i := by omega
    simp only [dp, hW, ite_eq_right (show ¬ k + i < k by omega), e, hsite]
  -- the fluxes of the glued configuration against those of the two blocks
  have hL : ∀ j ≤ k, fl ω u (k + l) c (dp ω u W) j ≤ fl ω u k z (dp ω u z1) j := by
    intro j hj
    rcases hj.lt_or_eq with h1 | h1
    · unfold fl
      rw [ite_eq_left h1, ite_eq_left (by omega : j < k + l), hW1 j h1]
    · rw [h1]
      have e1 : fl ω u k z (dp ω u z1) k = z := by
        unfold fl
        rw [ite_eq_right (lt_irrefl k)]
      have e2 : fl ω u (k + l) c (dp ω u W) k = fl ω (u + k) l c (dp ω (u + k) z2) 0 := by
        unfold fl
        by_cases h0 : 0 < l
        · have e3 : dp ω u W k = dp ω (u + k) z2 0 := by simpa using hW2 0
          rw [ite_eq_left (by omega : k < k + l), ite_eq_left h0, e3]
          simp only [Nat.cast_zero, add_zero]
        · rw [ite_eq_right (by omega : ¬ k < k + l), ite_eq_right h0]
      rw [e1, e2]
      exact hz
  have hR : ∀ i ≤ l, fr ω u a (dp ω u W) (k + i) ≤ fr ω (u + k) x (dp ω (u + k) z2) i := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      have e1 : fr ω (u + k) x (dp ω (u + k) z2) 0 = x := rfl
      have e2 : fr ω u a (dp ω u W) k = fr ω u a (dp ω u z1) k := by
        unfold fr
        split_ifs with h1
        · rfl
        · rw [hW1 (k - 1) (by omega)]
      rw [e1, add_zero, e2]
      exact hx
    · have e1 : k + i ≠ 0 := by omega
      have e2 : u + ((k + i : ℕ) : ℤ) = u + (k : ℤ) + (i : ℤ) := by push_cast; ring
      have e3 : k + i - 1 = k + (i - 1) := by omega
      unfold fr
      rw [ite_eq_right h0, ite_eq_right e1, e3, hW2, e2]
  have hsupW : IsSup h ω u (k + l) a c W := by
    intro j hj
    by_cases h1 : j < k
    · have e : W j = z1 j := by simp only [hW, ite_eq_left h1]
      rw [e]
      have hfr : fr ω u a (dp ω u W) j = fr ω u a (dp ω u z1) j := by
        unfold fr
        split_ifs with h0
        · rfl
        · rw [hW1 (j - 1) (by omega)]
      rw [hfr]
      exact le_trans (add_le_add le_rfl (hL (j + 1) h1)) (zN_isSup hω h u k a z j h1)
    · obtain ⟨i, rfl⟩ : ∃ i, j = k + i := ⟨j - k, by omega⟩
      have hi : i < l := by omega
      have e : W (k + i) = z2 i := by
        have e' : k + i - k = i := by omega
        simp only [hW, ite_eq_right h1, e']
      have hfl : fl ω u (k + l) c (dp ω u W) (k + i + 1)
          = fl ω (u + k) l c (dp ω (u + k) z2) (i + 1) := by
        unfold fl
        by_cases h2 : i + 1 < l
        · have e1 : dp ω u W (k + i + 1) = dp ω (u + k) z2 (i + 1) := hW2 (i + 1)
          have e2 : u + ((k + i + 1 : ℕ) : ℤ) + 1 = u + (k : ℤ) + ((i + 1 : ℕ) : ℤ) + 1 := by
            push_cast; ring
          rw [ite_eq_left (by omega : k + i + 1 < k + l), ite_eq_left h2, e1, e2]
        · rw [ite_eq_right (by omega : ¬ k + i + 1 < k + l), ite_eq_right h2]
      have hb := zN_isSup hω h (u + k) l x c i hi
      rw [← hz2, hsite] at hb
      rw [e, hfl]
      exact le_trans (add_le_add (add_le_add le_rfl (hR i hi.le)) le_rfl) hb
  have hle : ∀ j < k + l, dp ω u (zN h ω u (k + l) a c) j ≤ dp ω u W j :=
    fun j hj => dp_le ω u (zN_le hω hsupW j hj)
  rw [outS_eq, outS_eq, outS_eq, ← hz1, ← hz2]
  exact ⟨le_trans (fl_le ω u (k + l) le_rfl fun h1 => hle _ h1) (hL 0 (Nat.zero_le _)),
    le_trans (fr_le ω u le_rfl fun _ => hle _ (by omega)) (hR l le_rfl)⟩

end ArwHyper

#print axioms ArwHyper.P1_Glue_holds
