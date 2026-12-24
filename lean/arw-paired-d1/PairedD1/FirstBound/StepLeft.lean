/-
The left response when the future lies to the left (lines 668-676).

The future uses the translated old solution, the new interval is solved at a changed left input,
and the past retains the old solution. The three fit together to a supersolution.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Local

open ArwStacks ArwMonotonicity ArwDensity

namespace ArwHyper

theorem P1_StepLeft_holds : P1_StepLeft := by
  intro _ hRes hGlue h σ σ' W hσ hσ' _ s m l _ E hE e a c Δ
    n j d hshift ai ci hΔ hfut hpast herr herr'
  have hn : n = s + m + l := rfl
  have hj : j = 10 * E := rfl
  have hd : d = -(4 * ((m : ℤ) + 1) * E) - ((s : ℤ) - 1) * j := rfl
  set Lo : ℤ := cutL h σ 0 n a c 0 with hLo
  set Lb : ℤ := cutL h σ 0 n a c s with hLb
  set Rb : ℤ := cutR h σ 0 n a c (s + m) with hRb
  set Ro : ℤ := cutR h σ 0 n a c n with hRo
  have hR0 : cutR h σ 0 n a c 0 = a := by simp [cutR]
  have hLn : cutL h σ 0 n a c n = c := by simp [cutL]
  have hcast : (0 : ℤ) + (s : ℤ) = (s : ℤ) := zero_add _
  have hfutS : outS h σ 0 s a Lb = (Lo, ai) := by
    have h1 := hRes σ hσ h 0 n a c 0 s (Nat.zero_le _) (by omega)
    rw [hR0, Nat.cast_zero, add_zero, Nat.sub_zero] at h1
    exact h1
  have hblk : outS h σ (s : ℤ) m ai ci = (Lb, Rb) := by
    have h1 := hRes σ hσ h 0 n a c s (s + m) (by omega) (by omega)
    rw [hcast, show s + m - s = m by omega] at h1
    exact h1
  have hpastS : outS h σ (s + m : ℕ) l Rb c = (ci, Ro) := by
    have h1 := hRes σ hσ h 0 n a c (s + m) n (by omega) le_rfl
    rw [hLn, zero_add, show n - (s + m) = l by omega] at h1
    exact h1
  have htot : outS h σ 0 n a c = (Lo, Ro) := by
    have h1 := hRes σ hσ h 0 n a c 0 n (Nat.zero_le _) le_rfl
    rw [hR0, hLn, Nat.cast_zero, add_zero, Nat.sub_zero] at h1
    exact h1
  -- the future under the new sample
  have hW : outS h W 0 s a Lb = (Lo, ai) := by
    rw [← hfutS]
    refine (Lib_Local_outS_congr h σ W _ _ _ _ fun x h1 h2 => hfut x h1 ?_).symm
    omega
  have hfut' : outS h σ' 0 s (a + d - j) (Lb + Δ) = (Lo + d, ai + Δ - j) := by
    have h1 := hshift a Lb
    unfold respS at h1
    rw [hW] at h1
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    simp only [Prod.fst_add, Prod.snd_add] at h2 h3
    have h4 : (a + d - j) - (outS h σ' 0 s (a + d - j) (Lb + Δ)).1 = a - Lo + -j := by
      exact_mod_cast h2
    have h5 : (Lb + Δ) - (outS h σ' 0 s (a + d - j) (Lb + Δ)).2 = Lb - ai + j := by
      exact_mod_cast h3
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  have hpast' : outS h σ' (s + m : ℕ) l Rb c = (ci, Ro) := by
    rw [← hpastS]
    refine (Lib_Local_outS_congr h σ σ' _ _ _ _ fun x h1 h2 => hpast x h1 ?_).symm
    rw [hn]; push_cast at h2 ⊢; omega
  -- the new interval
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hblk' : (outS h σ' (s : ℤ) m (ai + (Δ - j)) ci).1 ≤ Lb + Δ ∧
      (outS h σ' (s : ℤ) m (ai + (Δ - j)) ci).2 ≤ Rb := by
    obtain ⟨h1, h2⟩ := max_le_iff.1 herr
    obtain ⟨h3, h4⟩ := max_le_iff.1 herr'
    unfold residS respS at h1 h2 h3 h4
    rw [hblk] at h1 h2
    set L' : ℤ := (outS h σ' (s : ℤ) m (ai + (Δ - j)) ci).1 with hL'
    set R' : ℤ := (outS h σ' (s : ℤ) m (ai + (Δ - j)) ci).2 with hR'
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4
    rw [abs_le] at h1 h2 h3 h4
    push_cast at h1 h2 h3 h4
    set w : ℝ := (Δ : ℝ) - j with hw
    have e1 : ((ai : ℝ) + w - ci) / ((m : ℝ) + 1)
        = ((ai : ℝ) - ci) / ((m : ℝ) + 1) + w / ((m : ℝ) + 1) := by ring
    have e2 : ((ci : ℝ) - (ai + w)) / ((m : ℝ) + 1)
        = ((ci : ℝ) - ai) / ((m : ℝ) + 1) - w / ((m : ℝ) + 1) := by ring
    rw [e1] at h3
    rw [e2] at h4
    have hwb : -(5 * ((m : ℤ) + 1) * E) ≤ Δ - j ∧ Δ - j ≤ -(3 * ((m : ℤ) + 1) * E) := by
      have h5 := abs_le.1 hΔ
      have h6 : Δ - d - (s : ℤ) * j = (Δ - j) + 4 * ((m : ℤ) + 1) * E := by rw [hd]; ring
      rw [h6] at h5
      obtain ⟨h7, h8⟩ := h5
      constructor <;> linarith
    have hwq : -(5 * E) ≤ w / ((m : ℝ) + 1) ∧ w / ((m : ℝ) + 1) ≤ -(3 * E) := by
      have h5 : -(5 * ((m : ℝ) + 1) * E) ≤ w := by rw [hw]; exact_mod_cast hwb.1
      have h6 : w ≤ -(3 * ((m : ℝ) + 1) * E) := by rw [hw]; exact_mod_cast hwb.2
      constructor
      · rw [le_div_iff₀ hm1]; linarith
      · rw [div_le_iff₀ hm1]; linarith
    have hE' : (1 : ℝ) ≤ E := by exact_mod_cast hE
    have hj' : (j : ℝ) = 10 * E := by rw [hj]; push_cast; ring
    constructor
    · have : (L' : ℝ) ≤ Lb + Δ := by
        have hΔw : (Δ : ℝ) = w + 10 * E := by rw [hw, hj']; ring
        rw [hΔw]
        linarith [h1.1, h1.2, h3.1, h3.2, hwq.1]
      exact_mod_cast this
    · have : (R' : ℝ) ≤ Rb := by linarith [h2.1, h2.2, h4.1, h4.2, hwq.2]
      exact_mod_cast this
  -- glue the future with the new interval, then both with the past
  have e0 : ai + (Δ - j) = ai + Δ - j := by ring
  rw [e0] at hblk'
  have hg1 := hGlue σ' hσ' h 0 s m (a + d - j) ci (ai + Δ - j) (Lb + Δ) (by rw [hfut'])
    (by rw [hcast]; exact hblk'.1)
  rw [hcast, hfut'] at hg1
  have hg2 := hGlue σ' hσ' h 0 (s + m) l (a + d - j) c Rb ci (hg1.2.trans hblk'.2)
    (by rw [zero_add, hpast'])
  rw [show s + m + l = n by omega] at hg2
  have hfin : (outS h σ' 0 n (a + d - j) c).1 ≤ Lo + d := hg2.1.trans hg1.1
  have e3 : a + (d - j) = a + d - j := by ring
  rw [e3]
  unfold respS
  rw [htot]
  dsimp only
  have : (a - Lo) - 10 * E ≤ (a + d - j) - (outS h σ' 0 n (a + d - j) c).1 := by omega
  exact_mod_cast this

end ArwHyper
