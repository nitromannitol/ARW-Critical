/-
The interior oscillation bound: on the middle half of a cube of side `a` inside the domain the
odometer varies by little compared with `R ^ 2`. The odometer is split into the potential of the
noise on the cube, a harmonic function and the potential of a bounded function.
-/
import ArwPoint.PiecesB
import ArwStacks.GreenBasic
import ArwStacks.HarmDiff
import ArwPoint.GreenBox
import ArwPoint.OscInteriorSteps

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

theorem OscInterior_holds : OscInterior := by
  intro hDir _ hHarm hRestr d _ hd m A M p hA hM hp s hs
  obtain ⟨hRtop, hR1, hstab, ⟨C1, hT1⟩, hT2⟩ := hs
  obtain ⟨CD0, hCD⟩ := hDir d hd M C1 hM
  obtain ⟨CG, hCG0, hCG⟩ := ArwStacks.GreenBasicAll_holds d hd
  obtain ⟨CH, hCH0, hCH⟩ := hHarm d (by omega) 1 le_rfl
  set CD := max CD0 0 with hCDdef
  have hCD0 : 0 ≤ CD := le_max_right _ _
  set K := M + CD + 2 + (p + 3) * CG with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ (p + 3) * CG := mul_nonneg (by linarith) hCG0.le
    linarith
  set C := max (2 * CD) (max (2 * (p + 3) * CG) (3 * d * CH * K)) with hC
  refine ⟨C, fun δ hδ a0 ha0 ha1 => ?_⟩
  set δ' := min 1 (δ / 4) with hδ'def
  have hδ' : 0 < δ' := lt_min one_pos (by linarith)
  have hbig : ∀ᶠ k in atTop, 12 ≤ a0 * (s.R k : ℝ) :=
    ((tendsto_natCast_atTop_atTop.comp hRtop).const_mul_atTop ha0).eventually_ge_atTop 12
  filter_upwards [hbig, hT1, hT2 δ' hδ'] with k hk h1 h2
  intro z a hQbox hQV x y hx hy
  set R := s.R k with hR
  set N := ⌈A * (R : ℝ)⌉₊ with hNdef
  set t := s.t k with ht
  set Q := ArwDensity.shift d z (cube d a) with hQ
  have ha : 12 ≤ a := Nat.le_floor (by exact_mod_cast hk)
  have haR : (a : ℝ) ≤ a0 * R := Nat.floor_le (mul_nonneg ha0.le (Nat.cast_nonneg _))
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1 k
  have haR' : (a : ℝ) ≤ R := haR.trans (mul_le_of_le_one_left hR0.le ha1)
  have ha00 : (0 : ℝ) < a := by
    have : 0 < a := by omega
    exact_mod_cast this
  have hN : 1 ≤ N := Nat.one_le_ceil_iff.2 (mul_pos hA hR0)
  have hQn : Q ⊆ nbox (0 : Site d) N := by
    intro w hw
    have h3 := (mem_nbox_zero _ _).1 (hQbox w hw)
    refine (mem_nbox_zero _ _).2 fun i => ?_
    have := h3 i
    omega
  have hQn1 : ∀ w ∈ Q,
      w ∈ nbox (0 : Site d) (N + 1) ∧ ∀ e, nbr w e ∈ nbox (0 : Site d) (N + 1) := by
    intro w hw
    have h3 := (mem_nbox_zero _ _).1 (hQbox w hw)
    refine ⟨(mem_nbox_zero _ _).2 fun i => ?_, fun e => (mem_nbox_zero _ _).2 fun i => ?_⟩
    · have := h3 i
      omega
    · have := h3 i
      obtain ⟨j, b⟩ := e
      rw [NetExt.nbr_apply]
      split_ifs with hij
      · subst hij
        cases b
        · rw [NetExt.stp_false]
          omega
        · rw [NetExt.stp_true]
          omega
      · omega
  -- the noise potential
  set v : Site d → ℝ := fun w => ((s.ν0 k w : ℝ) - p) + divE (m.arrow (s.ω k)) t.u w with hv
  set W : Site d → ℝ := ext0 Q (pot d Q fun i => v i) with hWdef
  set Wb : ℝ := (CD * Real.sqrt a0 + 2 * δ') * (R : ℝ) ^ 2 with hWb
  have hWb0 : 0 ≤ Wb :=
    mul_nonneg (add_nonneg (mul_nonneg hCD0 (Real.sqrt_nonneg _)) (by linarith)) (sq_nonneg _)
  have hW : ∀ w, |W w| ≤ Wb :=
    noise_le hRestr (m.arrow (s.ω k)) t.u (s.ν0 k) N R a p δ' a0 CD hδ'.le ha0.le (hR1 k)
      (by omega) haR hCD0 z hQn
      (fun w => (hCD (m.arrow (s.ω k)) N R (hR1 k) t.u (fun u hu => (hstab k).cap u hu) h1 a
        (by omega) z hQn w).trans (by
          gcongr
          exact le_max_left _ _)) h2
  -- the difference and its Laplacian
  set ut : Site d → ℝ := fun w => (t.u w : ℝ) - W w with hut
  set F : Site d → ℝ := fun w => ut w - nbrAvg ut w with hFdef
  have hF : ∀ w ∈ Q, |F w| ≤ p + 3 := by
    intro w hw
    have hWlap : W w - nbrAvg W w = v w := NetExt.ext0_lap Q (fun i => v i) w hw
    have hbal : (t.u w : ℝ) - nbrAvg (fun y => (t.u y : ℝ)) w
        = (input (s.ν0 k) t.S w : ℝ) - (if t.η w then 1 else 0)
          + divE (m.arrow (s.ω k)) t.u w :=
      (hstab k).balance w (hQbox w hw) (hQV (Finset.mem_coe.2 hw))
    have havg : nbrAvg ut w = nbrAvg (fun y => (t.u y : ℝ)) w - nbrAvg W w := by
      unfold nbrAvg
      rw [← sub_div, ← Finset.sum_sub_distrib]
    have hFw : F w = (if w ∈ t.S then (2 : ℝ) else 0) - (if t.η w then 1 else 0) + p := by
      have h3 : (input (s.ν0 k) t.S w : ℝ)
          = (s.ν0 k w : ℝ) + if w ∈ t.S then (2 : ℝ) else 0 := by
        unfold input
        push_cast
        rfl
      simp only [hFdef, hut]
      simp only [hv] at hWlap
      linarith
    rw [hFw, abs_le]
    constructor <;> split_ifs <;> linarith
  set G : Site d → ℝ := ext0 Q (pot d Q fun i => F i) with hGdef
  set Gb : ℝ := (p + 3) * (CG * (a : ℝ) ^ 2) with hGb
  have hGb0 : 0 ≤ Gb := mul_nonneg (by linarith) (mul_nonneg hCG0.le (sq_nonneg _))
  have hG : ∀ w, |G w| ≤ Gb := by
    intro w
    by_cases hw : w ∈ Q
    swap
    · rw [hGdef, ext0, dite_eq_right hw, abs_zero]
      exact hGb0
    have h3 := hCG a (by omega) z Q Finset.Subset.rfl
    rw [hGdef, ext0, dite_eq_left hw]
    refine (abs_pot_le Q _ (p + 3) (fun i => hF i i.2) (fun i j => (h3.2 i j).1) _).trans ?_
    exact mul_le_mul_of_nonneg_left (h3.1 _) (by linarith)
  set H : Site d → ℝ := fun w => ut w - G w with hHdef
  have hHharm : ∀ w ∈ Q, H w = nbrAvg H w := by
    intro w hw
    have h3 : G w - nbrAvg G w = F w := NetExt.ext0_lap Q (fun i => F i) w hw
    have havg : nbrAvg H w = nbrAvg ut w - nbrAvg G w := by
      unfold nbrAvg
      rw [← sub_div, ← Finset.sum_sub_distrib]
    simp only [hFdef] at h3
    rw [havg]
    simp only [hHdef]
    linarith
  set Hb : ℝ := K * (R : ℝ) ^ 2 with hHb
  have hHb0 : 0 ≤ Hb := mul_nonneg hK0 (sq_nonneg _)
  have hHle : ∀ w ∈ nbox (0 : Site d) (N + 1), |H w| ≤ Hb := by
    intro w hw
    have hu := (hstab k).cap w hw
    have hu0 : (0 : ℝ) ≤ t.u w := Nat.cast_nonneg _
    have hWle : Wb ≤ (CD + 2) * (R : ℝ) ^ 2 := by
      refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (sq_nonneg _)
      · exact mul_le_of_le_one_right hCD0 (Real.sqrt_le_one.2 ha1)
      · have : δ' ≤ 1 := min_le_left _ _
        linarith
    have hGle : Gb ≤ (p + 3) * CG * (R : ℝ) ^ 2 := by
      rw [hGb, mul_assoc]
      gcongr
    have h3 := abs_le.1 (hW w)
    have h4 := abs_le.1 (hG w)
    have h6 : Hb = M * (R : ℝ) ^ 2 + (CD + 2) * (R : ℝ) ^ 2 + (p + 3) * CG * (R : ℝ) ^ 2 := by
      rw [hHb, hK]
      ring
    simp only [hHdef, hut]
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  -- the harmonic part on the middle half
  have hint : ∀ u : Site d, (∀ i, (z i : ℝ) + a / 4 ≤ u i ∧ (u i : ℝ) ≤ z i + 3 * a / 4) →
      ∀ i, (a : ℤ) ≤ 4 * (u i - z i) ∧ 4 * (u i - z i) ≤ 3 * a := by
    intro u hu i
    obtain ⟨h3, h4⟩ := hu i
    have h5 : (a : ℝ) ≤ 4 * ((u i : ℝ) - z i) := by linarith
    have h6 : 4 * ((u i : ℝ) - z i) ≤ 3 * a := by linarith
    exact ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩
  have hHxy : |H x - H y| ≤ 3 * CH * Hb / a * (d * (supNorm (x - y) : ℝ)) := by
    have hL : 0 ≤ 3 * CH * Hb / a :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCH0.le) hHb0) (Nat.cast_nonneg _)
    have h3 := box_path H (fun i => z i + ((a + 3) / 4 : ℕ)) (fun i => z i + (3 * a / 4 : ℕ))
      (3 * CH * Hb / a) (fun w j hw _ => harm_step CH hCH0.le hCH a ha z Hb hHb0 H hHharm
        (fun u hu => ⟨hHle u (hQn1 u hu).1, fun e => hHle _ ((hQn1 u hu).2 e)⟩) w j (fun i => by
          have := hw i
          omega)) x y
      (fun i => by
        have := hint x hx i
        omega)
      (fun i => by
        have := hint y hy i
        omega)
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hL)
    have h4 : ∀ i, ((x i - y i).natAbs : ℝ) ≤ (supNorm (x - y) : ℝ) := fun i =>
      Nat.cast_le.2 (Finset.le_sup (f := fun j => ((x - y) j).natAbs) (Finset.mem_univ i))
    refine (Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the sum of the three differences
  have hsum : (t.u x : ℝ) - t.u y = (G x - G y) + (H x - H y) + (W x - W y) := by
    simp only [hHdef, hut]
    ring
  set S : ℝ := (supNorm (x - y) : ℝ) with hS
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have h1C : 2 * CD ≤ C := le_max_left _ _
  have h2C : 2 * (p + 3) * CG ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h3C : 3 * d * CH * K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hR2 : (0 : ℝ) ≤ (R : ℝ) ^ 2 := sq_nonneg _
  have t1 : 2 * Gb ≤ (R : ℝ) ^ 2 * (C * a0 ^ 2) := by
    have h3 : (a : ℝ) ^ 2 ≤ (a0 * R) ^ 2 := pow_le_pow_left₀ ha00.le haR 2
    have h4 : 0 ≤ 2 * (p + 3) * CG := mul_nonneg (by linarith) hCG0.le
    calc 2 * Gb = 2 * (p + 3) * CG * (a : ℝ) ^ 2 := by rw [hGb]; ring
      _ ≤ C * (a0 * R) ^ 2 := mul_le_mul h2C h3 (sq_nonneg _) (h4.trans h2C)
      _ = (R : ℝ) ^ 2 * (C * a0 ^ 2) := by ring
  have t2 : 3 * CH * Hb / a * (d * S) ≤ (R : ℝ) ^ 2 * (C * S / a) := by
    calc 3 * CH * Hb / a * (d * S) = 3 * d * CH * K * ((R : ℝ) ^ 2 * S / a) := by
          rw [hHb]
          ring
      _ ≤ C * ((R : ℝ) ^ 2 * S / a) :=
          mul_le_mul_of_nonneg_right h3C (div_nonneg (mul_nonneg hR2 hS0) ha00.le)
      _ = (R : ℝ) ^ 2 * (C * S / a) := by ring
  have t3 : 2 * Wb ≤ (R : ℝ) ^ 2 * (C * Real.sqrt a0 + δ) := by
    have h3 : δ' ≤ δ / 4 := min_le_right _ _
    have h4 : 2 * CD * Real.sqrt a0 ≤ C * Real.sqrt a0 :=
      mul_le_mul_of_nonneg_right h1C (Real.sqrt_nonneg _)
    calc 2 * Wb = (R : ℝ) ^ 2 * (2 * CD * Real.sqrt a0 + 4 * δ') := by rw [hWb]; ring
      _ ≤ (R : ℝ) ^ 2 * (C * Real.sqrt a0 + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) hR2
  have hGxy : |G x - G y| ≤ 2 * Gb := by
    refine (abs_sub _ _).trans ?_
    linarith [hG x, hG y]
  have hWxy : |W x - W y| ≤ 2 * Wb := by
    refine (abs_sub _ _).trans ?_
    linarith [hW x, hW y]
  rw [hsum]
  refine (abs_add_three _ _ _).trans ?_
  linarith

end ArwPoint
