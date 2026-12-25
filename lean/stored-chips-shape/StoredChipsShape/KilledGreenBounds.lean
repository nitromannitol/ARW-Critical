import StoredChipsShape.KilledGreenSums
import StoredChipsThreshold.Claims

/-!
The size of the rescaled Green function of the killing box for `d ≥ 2` (S l.369-373).
-/

open MeasureTheory Filter
open scoped ENNReal Topology
open ArwMonotonicity ArwDensity ArwStacks ArwPoint
open StoredChips (centred)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

open GreenSums

variable {d : ℕ}

/-- Proof of `KilledGreenBounds`. -/
theorem killedGreenBounds_holds : KilledWalkGreenBounds → CellsAndLaplacian →
    KilledGreenBounds := by
  intro h0 b0a d hd J hJ
  have hd0 : d ≠ 0 := by omega
  have : NeZero d := ⟨hd0⟩
  obtain ⟨c1, C1, _, hC1, hGP⟩ := GreenPointwise_holds d hd
  obtain ⟨C0, hC0, hS⟩ := (h0 d).1
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hlJ : 0 ≤ Real.log J := Real.log_nonneg hJ1
  have hg3 : 0 ≤ gBound d 3 := gBound_nonneg d (by omega)
  set A1 := C1 * (1 + Real.log J) with hA1
  set A2 := (2 : ℝ) ^ d * (C0 * gBound d 3) * 2 ^ (d - 2) with hA2
  set K := 2 * (d : ℝ) * 3 ^ (d - 1) * C1 with hK
  set A3 := K * (2 + Real.log J) with hA3
  have hA10 : 0 < A1 := mul_pos hC1 (by linarith)
  have hA20 : 0 ≤ A2 := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hA30 : 0 ≤ A3 := mul_nonneg hK0 (by linarith)
  have hC1A : C1 ≤ A1 := le_mul_of_one_le_right hC1.le (by linarith)
  refine ⟨A1 + A2 + A3, by linarith, ?_, ?_⟩
  · intro n hn x
    have hR1 : 1 ≤ scale d n := one_le_scale hn
    have hR : 0 < scale d n := zero_lt_one.trans_le hR1
    have hJR : (1 : ℝ) ≤ J * scale d n := one_le_mul_of_one_le_of_one_le hJ1 hR1
    have hs : (0 : ℝ) < 1 + (supNorm x : ℝ) := by positivity
    set Q := max (Real.log (scale d n / (1 + (supNorm x : ℝ)))) 0 with hQ
    have hQ0 : 0 ≤ Q := le_max_right _ _
    have hceil : 1 ≤ ⌈(J : ℝ) * scale d n⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
    obtain ⟨L, hL⟩ : ∃ L, ⌈(J : ℝ) * scale d n⌉₊ = L + 1 := ⟨_, (Nat.sub_add_cancel hceil).symm⟩
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ J * scale d n by linarith)
    rw [hL] at hc
    push_cast at hc
    have hLJ : (L : ℝ) ≤ J * scale d n := by linarith
    have hV : killBox d J n = box d L := by rw [killBox, hL, centred_zero_eq]
    unfold greenS
    rw [hV]
    by_cases hL2 : 2 ≤ L
    · have h := large_bound hC1 hd hJ hn hLJ (hGP L hL2).1 x
      refine ⟨fun h2 => (h.1 h2).trans ?_, fun h2 => (h.2 h2).trans ?_⟩
      · rw [← hQ, ← hA1]
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      · exact mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg (div_nonneg hs.le hR.le) _)
    · have hLr : (L : ℝ) ≤ 1 := by exact_mod_cast (show L ≤ 1 by omega)
      have hcl := Nat.le_ceil ((J : ℝ) * scale d n)
      rw [hL] at hcl
      push_cast at hcl
      have hR2 : scale d n ≤ 2 := by
        have : scale d n ≤ J * scale d n := le_mul_of_one_le_left hR.le hJ1
        linarith
      have hsub : box d L ⊆ shift d (fun _ => -(1 : ℤ)) (cube d 3) := by
        intro y hy
        rw [mem_box_iff_supNorm] at hy
        rw [shift, Finset.mem_map_equiv, cube, Fintype.mem_piFinset]
        intro i
        have : (y i).natAbs ≤ supNorm y :=
          Finset.le_sup (f := fun k => (y k).natAbs) (Finset.mem_univ i)
        simp only [Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply,
          Finset.mem_Ico]
        push_cast
        omega
      have hG := (hS 3 (by omega) (fun _ => -(1 : ℤ)) (box d L) hsub).2 0 x
      have hratio : (n : ℝ) / scale d n ^ 2 ≤ 2 ^ d := by
        refine (div_le_self n.cast_nonneg (one_le_pow₀ hR1)).trans ?_
        rw [← scale_pow hd0 n]
        exact pow_le_pow_left₀ hR.le hR2 _
      have hval : (n : ℝ) / scale d n ^ 2 * greenAt d (box d L) 0 x
          ≤ 2 ^ d * (C0 * gBound d 3) :=
        mul_le_mul hratio hG.2 hG.1 (by positivity)
      have hB0 : 0 ≤ (2 : ℝ) ^ d * (C0 * gBound d 3) := by positivity
      have hBA : (2 : ℝ) ^ d * (C0 * gBound d 3) ≤ A2 :=
        le_mul_of_one_le_right hB0 (one_le_pow₀ (by norm_num))
      refine ⟨fun _ => hval.trans ?_, fun h2 => ?_⟩
      · exact (show (2 : ℝ) ^ d * (C0 * gBound d 3) ≤ A1 + A2 + A3 by linarith).trans
          (le_mul_of_one_le_right (by linarith) (by linarith))
      · by_cases hx : x ∈ box d L
        · have hsx : (supNorm x : ℝ) ≤ 1 := by
            have := (mem_box_iff_supNorm _ _).1 hx
            exact_mod_cast (show supNorm x ≤ 1 by omega)
          have hq : (1 + (supNorm x : ℝ)) / scale d n ≤ 2 := by
            rw [div_le_iff₀ hR]
            linarith
          have hq0 : 0 < (1 + (supNorm x : ℝ)) / scale d n := div_pos hs hR
          have hz : ((2 : ℝ) ^ (d - 2))⁻¹
              ≤ ((1 + (supNorm x : ℝ)) / scale d n) ^ ((2 : ℤ) - d) := by
            rw [show (2 : ℤ) - d = -((d - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
            exact inv_anti₀ (pow_pos hq0 _) (pow_le_pow_left₀ hq0.le hq _)
          refine hval.trans (le_trans ?_ (mul_le_mul
            (show A2 ≤ A1 + A2 + A3 by linarith) hz (by positivity) (by linarith)))
          rw [hA2, mul_inv_cancel_right₀ (by positivity)]
        · have : greenAt d (box d L) 0 x = 0 := dite_eq_right fun h => hx h.2
          rw [this, mul_zero]
          exact mul_nonneg (by linarith) (zpow_nonneg (div_nonneg hs.le hR.le) _)
  · intro b hb0 hb1
    have hlb : 0 ≤ |Real.log b| := abs_nonneg _
    set P := 2 + Real.log J + |Real.log b| with hP
    have hscale : Tendsto (fun n : ℕ => scale d n) atTop atTop :=
      (tendsto_rpow_atTop (show (0 : ℝ) < (d : ℝ)⁻¹ by
        have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        positivity)).comp tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ n : ℕ in atTop,
        ∫⁻ x in Metric.closedBall (0 : Pt d) b, ENNReal.ofReal (scaledGreen d J n x)
          ≤ ENNReal.ofReal (K * (b + 2 / scale d n) ^ 2 * P) := by
      filter_upwards [eventually_ge_atTop 1, hscale.eventually_ge_atTop 3] with n hn hR3
      have hR : 0 < scale d n := by linarith
      have hJR : (3 : ℝ) ≤ J * scale d n := hR3.trans (le_mul_of_one_le_left hR.le hJ1)
      have hceil : 1 ≤ ⌈(J : ℝ) * scale d n⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
      obtain ⟨L, hL⟩ : ∃ L, ⌈(J : ℝ) * scale d n⌉₊ = L + 1 :=
        ⟨_, (Nat.sub_add_cancel hceil).symm⟩
      have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ J * scale d n by linarith)
      have hcl := Nat.le_ceil ((J : ℝ) * scale d n)
      rw [hL] at hc hcl
      push_cast at hc hcl
      have hLJ : (L : ℝ) ≤ J * scale d n := by linarith
      have hL2 : 2 ≤ L := by
        have : (2 : ℝ) ≤ L := by linarith
        exact_mod_cast this
      have hV : killBox d J n = box d L := by rw [killBox, hL, centred_zero_eq]
      set M := ⌊scale d n * b⌋₊ + 1 with hM
      set r := (n : ℝ) / scale d n ^ 2 with hr
      have hr0 : 0 ≤ r := by positivity
      set w : Site d → ℝ := fun y => greenAt d (box d L) 0 y with hw
      -- a nonnegative bound for the Green function, a function of the maximum norm
      obtain ⟨v, hv0, hwv, hsum⟩ : ∃ v : Site d → ℝ, (∀ y, 0 ≤ v y) ∧ (∀ y, w y ≤ v y) ∧
          ∑ y ∈ box d M, v y ≤ K * ((M : ℝ) + 1) ^ 2 * P := by
        have hzero : ∀ y ∉ box d L, w y = 0 := fun y hy => dite_eq_right fun h => hy h.2
        rcases hd.eq_or_lt with h2 | h2
        · subst h2
          have hv0 : ∀ y : Site 2, 0 ≤
              C1 * (1 + max (Real.log ((L : ℝ) / (1 + (supNorm y : ℝ)))) 0) := fun y =>
            mul_nonneg hC1.le (add_nonneg zero_le_one (le_max_right _ _))
          refine ⟨_, hv0, fun y => ?_, ?_⟩
          · by_cases hy : y ∈ box 2 L
            · exact ((hGP L hL2).1 y hy).1 rfl
            · rw [hzero y hy]
              exact hv0 y
          · refine (sum_planar hC1.le L.cast_nonneg M).trans ?_
            have hPP : 2 + max (Real.log ((L : ℝ) / ((M : ℝ) + 1))) 0 ≤ P := by
              have hMb : scale 2 n * b ≤ (M : ℝ) := by
                rw [hM]
                push_cast
                exact (Nat.lt_floor_add_one _).le
              have hrat : (L : ℝ) / ((M : ℝ) + 1) ≤ J / b := by
                rw [div_le_div_iff₀ (by positivity) hb0]
                have h1 := mul_le_mul_of_nonneg_right hLJ hb0.le
                have h2 := mul_le_mul_of_nonneg_left
                  (show scale 2 n * b ≤ (M : ℝ) + 1 by linarith) (show (0 : ℝ) ≤ J by positivity)
                linarith
              have hlog : max (Real.log ((L : ℝ) / ((M : ℝ) + 1))) 0
                  ≤ Real.log J + |Real.log b| := by
                refine max_le ?_ (add_nonneg hlJ hlb)
                have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
                have h1 := Real.log_le_log (div_pos hL0 (by positivity)) hrat
                rw [Real.log_div (show (J : ℝ) ≠ 0 by positivity) hb0.ne'] at h1
                linarith [neg_le_abs (Real.log b)]
              rw [hP]
              linarith
            have e : K * ((M : ℝ) + 1) ^ 2 * P
                = 2 * ((2 : ℕ) : ℝ) * 3 ^ (2 - 1) * (C1 * ((M : ℝ) + 1) ^ 2 * P) := by
              rw [hK]
              ring
            rw [e]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hPP (by positivity)) (by positivity)
        · have hv0 : ∀ y : Site d, 0 ≤ C1 * (1 + (supNorm y : ℝ)) ^ ((2 : ℤ) - d) := fun y =>
            mul_nonneg hC1.le (zpow_nonneg (by positivity) _)
          refine ⟨_, hv0, fun y => ?_, ?_⟩
          · by_cases hy : y ∈ box d L
            · exact ((hGP L hL2).1 y hy).2 h2
            · rw [hzero y hy]
              exact hv0 y
          · refine (sum_high h2 hC1.le M).trans ?_
            have e : 2 * (d : ℝ) * 3 ^ (d - 1) * (C1 * ((M : ℝ) + 1) ^ 2)
                = K * ((M : ℝ) + 1) ^ 2 * 1 := by
              rw [hK]
              ring
            rw [e]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h := ball_le b0a (d := d) hR hb0.le (fun y => r * w y) (fun y => r * v y)
        (fun y => mul_le_mul_of_nonneg_left (hwv y) hr0) (fun y => mul_nonneg hr0 (hv0 y))
      have e : (fun x : Pt d => ENNReal.ofReal (scaledGreen d J n x))
          = fun x => ENNReal.ofReal (r * w (cellOf (scale d n) x)) := by
        funext x
        simp only [scaledGreen, greenS, hV, hr, hw]
      rw [e]
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Finset.mul_sum, ← mul_assoc, scale_pow hd0, ← hM]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have e2 : (n : ℝ)⁻¹ * r = (scale d n ^ 2)⁻¹ := by
        rw [hr, div_eq_mul_inv, inv_mul_cancel_left₀ hn0]
      rw [e2]
      refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (sq_nonneg _))).trans ?_
      have hM2 : (M : ℝ) + 1 ≤ scale d n * b + 2 := by
        have := Nat.floor_le (mul_nonneg hR.le hb0.le)
        rw [hM]
        push_cast
        linarith
      have h3 : ((M : ℝ) + 1) / scale d n ≤ b + 2 / scale d n := by
        rw [div_le_iff₀ hR, add_mul, div_mul_cancel₀ _ hR.ne']
        linarith
      have h4 : (((M : ℝ) + 1) / scale d n) ^ 2 ≤ (b + 2 / scale d n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h3 2
      have e3 : (scale d n ^ 2)⁻¹ * (K * ((M : ℝ) + 1) ^ 2 * P)
          = K * (((M : ℝ) + 1) / scale d n) ^ 2 * P := by
        rw [div_pow]
        ring
      rw [e3]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hK0)
        (by rw [hP]; linarith)
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (K * (b + 2 / scale d n) ^ 2 * P)) atTop
        (𝓝 (ENNReal.ofReal (K * (b + 0) ^ 2 * P))) :=
      ENNReal.tendsto_ofReal ((((hscale.const_div_atTop 2).const_add b).pow 2
        |>.const_mul K).mul_const P)
    refine (limsup_le_limsup hev).trans (hlim.limsup_eq.trans_le (ENNReal.ofReal_le_ofReal ?_))
    rw [add_zero]
    have hPb : P ≤ (2 + Real.log J) * (1 + |Real.log b|) := by
      have := mul_nonneg (show (0 : ℝ) ≤ 1 + Real.log J by linarith) hlb
      rw [hP]
      linarith
    have h1 := mul_le_mul_of_nonneg_left hPb (mul_nonneg hK0 (sq_nonneg b))
    refine h1.trans ?_
    have e : K * b ^ 2 * ((2 + Real.log J) * (1 + |Real.log b|))
        = A3 * b ^ 2 * (1 + |Real.log b|) := by
      rw [hA3]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (by linarith)

end HeightStacks.Shape
