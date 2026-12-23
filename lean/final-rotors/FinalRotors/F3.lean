import FinalRotors.Ready

/-!
# The local inequality at one vertex
-/

namespace FinalRotors

open AlignedRotor

theorem lemVertex_holds : lemVertex := by
  refine ⟨2, zero_le_two, fun t t' E E' A hEA hA => ?_⟩
  intro rf rf' Ds
  set c : Fin 4 → ℤ := fun d => if 4 ≤ (d - t').val + (t' - t).val then 1 else 0 with hc
  set s : ℕ := (t' - t).val with hs
  have hcarry : ∀ d : Fin 4, ((d - t).val : ℤ) + 4 * c d = ((d - t').val : ℤ) + s := by
    have key : ∀ d t t' : Fin 4, (d - t).val + (if 4 ≤ (d - t').val + (t' - t).val then 4 else 0)
        = (d - t').val + (t' - t).val := by decide
    intro d
    have h := key d t t'
    simp only [hc, hs]
    split_ifs at h ⊢ <;> omega
  have hc01 : ∀ d, c d = 0 ∨ c d = 1 := fun d => by
    simp only [hc]
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  have hdiff : ∀ d, rf d - rf' d = (c d : ℝ) - (s : ℝ) / 4 - (A d : ℝ) / 2 := by
    intro d
    have h : ((d - t).val : ℝ) + 4 * (c d : ℝ) = ((d - t').val : ℝ) + (s : ℝ) := by
      exact_mod_cast hcarry d
    show (pdir d t - E d / 2) - (pdir d t' - E' d / 2) = _
    unfold pdir
    have hE := hEA d
    linarith
  set e : Fin 4 → ℤ := fun d => (2 * c d - 1) * A d with he
  have hsq : ∀ d, e d * e d = A d * A d := fun d => by
    rcases hc01 d with h | h <;> simp only [he, h] <;> ring
  have hnn : ∀ d, 0 ≤ e d * (e d - 1) := fun d => by
    rcases le_or_gt (e d) 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  have htwo : ∀ d, ∃ k : ℕ, e d * (e d - 1) = 2 * (k : ℤ) := fun d => by
    have hev : Even (e d * (e d - 1)) := by
      have := Int.even_mul_succ_self (e d - 1)
      rwa [sub_add_cancel, mul_comm] at this
    obtain ⟨k, hk⟩ := hev
    have h0 := hnn d
    exact ⟨k.toNat, by omega⟩
  choose k hk using htwo
  have hDs : Ds = ((∑ d, k d : ℕ) : ℝ) := by
    have hAr : ∑ d, (A d : ℝ) = 0 := by exact_mod_cast hA
    have hterm : ∀ d, (E d - E' d) * (rf d - rf' d)
        = -(k d : ℝ) - ((s : ℝ) / 4 - 1 / 2) * (A d : ℝ) := by
      intro d
      have h1 : (e d : ℝ) * ((e d : ℝ) - 1) = 2 * (k d : ℝ) := by exact_mod_cast hk d
      have h2 : (e d : ℝ) * (e d : ℝ) = (A d : ℝ) * (A d : ℝ) := by exact_mod_cast hsq d
      have h3 : (e d : ℝ) = (2 * (c d : ℝ) - 1) * (A d : ℝ) := by
        simp only [he]
        push_cast
        ring
      rw [hEA d, hdiff d]
      linear_combination (-(1 / 2) : ℝ) * h1 + (1 / 2 : ℝ) * h2 - (1 / 2 : ℝ) * h3
    show -∑ d : Fin 4, (E d - E' d) * (rf d - rf' d) = _
    rw [Finset.sum_congr rfl fun d _ => hterm d, Finset.sum_sub_distrib, ← Finset.mul_sum, hAr,
      Finset.sum_neg_distrib]
    push_cast
    ring
  refine ⟨⟨_, hDs⟩, fun h0 => ?_, fun d => ?_⟩
  · have hsum : ∑ d, k d = 0 := by
      rw [hDs] at h0
      exact_mod_cast h0
    have he01 : ∀ d, e d = 0 ∨ e d = 1 := by
      intro d
      have hkd : k d = 0 := Finset.sum_eq_zero_iff.1 hsum d (Finset.mem_univ d)
      have h := hk d
      rw [hkd, Nat.cast_zero, mul_zero, mul_eq_zero] at h
      omega
    have hA1 : ∀ d, A d = e d * (2 * c d - 1) := fun d => by
      rcases hc01 d with h | h <;> simp only [he, h] <;> ring
    have hval : ∀ d, A d ≠ 0 → rf d - rf' d = 1 / 2 - (s : ℝ) / 4 := by
      intro d hd
      have h1 : e d = 1 := by
        refine (he01 d).resolve_left fun h => hd ?_
        rw [hA1 d, h, zero_mul]
      have h2 : A d = 2 * c d - 1 := by rw [hA1 d, h1, one_mul]
      have h3 : (A d : ℝ) = 2 * (c d : ℝ) - 1 := by exact_mod_cast h2
      rw [hdiff d, h3]
      ring
    refine ⟨fun d => ?_, fun d d' hd hd' => by rw [hval d hd, hval d' hd']⟩
    rcases he01 d with h | h <;> rcases hc01 d with h' | h' <;> rw [hA1 d, h, h'] <;> omega
  · have hkd : (k d : ℝ) ≤ Ds := by
      rw [hDs]
      exact_mod_cast Finset.single_le_sum (fun i _ => Nat.zero_le (k i)) (Finset.mem_univ d)
    have hD0 : 0 ≤ Ds := (Nat.cast_nonneg _).trans hkd
    have habs : |(A d : ℝ)| = |(e d : ℝ)| := by
      have h : (e d : ℝ) * (e d : ℝ) = (A d : ℝ) * (A d : ℝ) := by exact_mod_cast hsq d
      exact (abs_eq_abs.2 (mul_self_eq_mul_self_iff.1 h)).symm
    have h1 : (e d : ℝ) * ((e d : ℝ) - 1) = 2 * (k d : ℝ) := by exact_mod_cast hk d
    have hr := Real.sq_sqrt hD0
    have hr0 := Real.sqrt_nonneg Ds
    have hb : |(e d : ℝ)| ≤ 2 + 2 * Real.sqrt Ds := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [habs]
    linarith

end FinalRotors

#print axioms FinalRotors.lemVertex_holds
