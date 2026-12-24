/-
The right response when the future lies to the right (lines 657-665).

In the past the old solution is retained, the new interval is solved at its old left input and a
lowered right input, and the future uses the translated old solution. The three fit together to a
supersolution, so the outputs of the least solution are not larger.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Local

open ArwStacks ArwMonotonicity ArwDensity

namespace ArwHyper

theorem P1_StepRight_holds : P1_StepRight := by
  intro _ hRes hGlue h σ σ' W hσ hσ' _ s m l _ E hE e a c Δ
    n d j hshift ai ci hpast hfut herr herr'
  have hn : n = s + m + l := rfl
  have hd : d = -(4 * ((m : ℤ) + 1) * E) := rfl
  have hj : j = -(10 * E) := rfl
  -- the old solution, cut into past, block and future
  set x0 : ℤ := cutR h σ 0 n a c (s + m) with hx0
  set Lo : ℤ := cutL h σ 0 n a c 0 with hLo
  set Lb : ℤ := cutL h σ 0 n a c s with hLb
  set Ro : ℤ := cutR h σ 0 n a c n with hRo
  have hR0 : cutR h σ 0 n a c 0 = a := by simp [cutR]
  have hLn : cutL h σ 0 n a c n = c := by simp [cutL]
  have hcast : (0 : ℤ) + (s : ℤ) = (s : ℤ) := zero_add _
  have hpastS : outS h σ 0 s a Lb = (Lo, ai) := by
    have h1 := hRes σ hσ h 0 n a c 0 s (Nat.zero_le _) (by omega)
    rw [hR0, Nat.cast_zero, add_zero, Nat.sub_zero] at h1
    exact h1
  have hblk : outS h σ (s : ℤ) m ai ci = (Lb, x0) := by
    have h1 := hRes σ hσ h 0 n a c s (s + m) (by omega) (by omega)
    rw [hcast, show s + m - s = m by omega] at h1
    exact h1
  have hfutS : outS h σ (s + m : ℕ) l x0 c = (ci, Ro) := by
    have h1 := hRes σ hσ h 0 n a c (s + m) n (by omega) le_rfl
    rw [hLn, zero_add, show n - (s + m) = l by omega] at h1
    exact h1
  have htot : outS h σ 0 n a c = (Lo, Ro) := by
    have h1 := hRes σ hσ h 0 n a c 0 n (Nat.zero_le _) le_rfl
    rw [hR0, hLn, Nat.cast_zero, add_zero, Nat.sub_zero] at h1
    exact h1
  -- the future under the new sample
  have hW : outS h W (s + m : ℕ) l x0 c = (ci, Ro) := by
    rw [← hfutS]
    refine (Lib_Local_outS_congr h σ W _ _ _ _ fun x h1 h2 => hfut x h1 ?_).symm
    rw [hn]; push_cast at h2 ⊢; omega
  have hfut' : outS h σ' (s + m : ℕ) l (x0 + d - j) (c + Δ) = (ci + d, Ro + Δ - j) := by
    have h1 := hshift x0 c
    unfold respS at h1
    rw [hW] at h1
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    simp only [Prod.fst_add, Prod.snd_add] at h2 h3
    have h4 : (x0 + d - j) - (outS h σ' (s + m : ℕ) l (x0 + d - j) (c + Δ)).1
        = x0 - ci + -j := by exact_mod_cast h2
    have h5 : (c + Δ) - (outS h σ' (s + m : ℕ) l (x0 + d - j) (c + Δ)).2 = c - Ro + j := by
      exact_mod_cast h3
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  have hpast' : outS h σ' 0 s a Lb = (Lo, ai) := by
    rw [← hpastS]
    refine (Lib_Local_outS_congr h σ σ' _ _ _ _ fun x h1 h2 => hpast x h1 ?_).symm
    omega
  -- the new interval
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hdq : (d : ℝ) / ((m : ℝ) + 1) = -(4 * E) := by
    rw [div_eq_iff hm1.ne', hd]; push_cast; ring
  have hblk' : (outS h σ' (s : ℤ) m ai (ci + d)).1 ≤ Lb ∧
      (outS h σ' (s : ℤ) m ai (ci + d)).2 ≤ x0 + d - j := by
    obtain ⟨h1, h2⟩ := max_le_iff.1 herr
    obtain ⟨h3, h4⟩ := max_le_iff.1 herr'
    unfold residS respS at h1 h2 h3 h4
    rw [hblk] at h1 h2
    set L' : ℤ := (outS h σ' (s : ℤ) m ai (ci + d)).1 with hL'
    set R' : ℤ := (outS h σ' (s : ℤ) m ai (ci + d)).2 with hR'
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4
    rw [abs_le] at h1 h2 h3 h4
    push_cast at h1 h2 h3 h4
    have e1 : ((ai : ℝ) - ((ci : ℝ) + d)) / ((m : ℝ) + 1)
        = ((ai : ℝ) - ci) / ((m : ℝ) + 1) - (d : ℝ) / ((m : ℝ) + 1) := by ring
    have e2 : ((ci : ℝ) + d - ai) / ((m : ℝ) + 1)
        = ((ci : ℝ) - ai) / ((m : ℝ) + 1) + (d : ℝ) / ((m : ℝ) + 1) := by ring
    rw [e1, hdq] at h3
    rw [e2, hdq] at h4
    have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
    constructor
    · have : (L' : ℝ) ≤ Lb := by linarith [h1.1, h1.2, h3.1, h3.2]
      exact_mod_cast this
    · have : (R' : ℝ) ≤ x0 + d - j := by
        have hj' : (j : ℝ) = -(10 * E) := by rw [hj]; push_cast; ring
        rw [hj']
        linarith [h2.1, h2.2, h4.1, h4.2]
      exact_mod_cast this
  -- glue the new interval with the future, then the past with both
  have hg1 := hGlue σ' hσ' h (s : ℤ) m l ai (c + Δ) (x0 + d - j) (ci + d) hblk'.2
    (by rw [show (s : ℤ) + (m : ℤ) = ((s + m : ℕ) : ℤ) by push_cast; ring, hfut'])
  rw [show (s : ℤ) + (m : ℤ) = ((s + m : ℕ) : ℤ) by push_cast; ring, hfut'] at hg1
  have hg2 := hGlue σ' hσ' h 0 s (m + l) a (c + Δ) ai Lb (by rw [hpast'])
    (by rw [hcast]; exact hg1.1.trans hblk'.1)
  rw [hcast, hpast', show s + (m + l) = n by omega] at hg2
  have hfin : (outS h σ' 0 n a (c + Δ)).2 ≤ Ro + Δ - j := hg2.2.trans hg1.2
  unfold respS
  rw [htot]
  dsimp only
  have : (c - Ro) - 10 * E ≤ (c + Δ) - (outS h σ' 0 n a (c + Δ)).2 := by omega
  exact_mod_cast this

end ArwHyper
