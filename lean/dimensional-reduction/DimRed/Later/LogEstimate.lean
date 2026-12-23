module

public import DimRed.Later.AxisMass

@[expose] public section

/-! The logarithmic estimate at the face. -/

namespace DimRed.Later

open LatticeProb DimRed Finset

lemma sum_Icc_int_cast (B : ℕ) (f : ℤ → ℝ) :
    ∑ s ∈ Icc (1 : ℤ) B, f s = ∑ s ∈ Icc 1 B, f s := by
  induction B with
  | zero => simp
  | succ B ih =>
    have h : Icc (1 : ℤ) ((B : ℤ) + 1) = insert ((B : ℤ) + 1) (Icc (1 : ℤ) B) := by
      ext x
      simp only [mem_insert, mem_Icc]
      omega
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    rw [h, sum_insert (by simp), ih, add_comm]

lemma two_mul_tri (j : ℤ) : 2 * tri j = j * (j + 1) := by
  unfold tri
  exact Int.mul_ediv_cancel' (Int.even_mul_succ_self j).two_dvd

lemma tri_nonneg_of (j : ℤ) (hj : 0 ≤ j) : 0 ≤ tri j := by
  have := two_mul_tri j
  have : 0 ≤ j * (j + 1) := mul_nonneg hj (by omega)
  omega

lemma pu_nonneg (n : ℕ) (s z : ℤ) : 0 ≤ pu n s z := pv_nonneg _ _

lemma pu_zero_left (hR : RadFacts) (n : ℕ) (z : ℤ) : pu n 0 z = 0 := by
  by_contra h
  have hpos : 0 < pu n 0 z := lt_of_le_of_ne (pu_nonneg _ _ _) (Ne.symm h)
  have := (hR n).2.1 _ hpos 0
  simp at this

/-- `Δu ≤ 1` for `u(s, z) = v(R - s, z)`, written with the five points. -/
lemma pu_five_point (hR : RadFacts) (n : ℕ) (s z : ℤ) :
    pu n (s + 1) z + pu n (s - 1) z + pu n s (z + 1) + pu n s (z - 1) - 4 * pu n s z ≤ 1 := by
  have h := lap_pv_le hR n ![(rad 2 n : ℤ) - s, z]
  have h' : DimRed.lap (cornerOdo n) ![s, z] ≤ 1 := by
    rw [lap_cornerOdo]
    simpa using h
  have hval : ∀ a b : ℤ, cornerOdo n ![a, b] = pu n a b := fun a b => by
    simp [cornerOdo, pu]
  have e1 : ![s, z] + unit 0 = ![s + 1, z] := by
    ext i
    fin_cases i <;> simp [unit]
  have e2 : ![s, z] - unit 0 = ![s - 1, z] := by
    ext i
    fin_cases i <;> simp [unit]
  have e3 : ![s, z] + unit 1 = ![s, z + 1] := by
    ext i
    fin_cases i <;> simp [unit]
  have e4 : ![s, z] - unit 1 = ![s, z - 1] := by
    ext i
    fin_cases i <;> simp [unit]
  simp only [DimRed.lap, DimRed.nbrSum, Fin.sum_univ_two, e1, e2, e3, e4, hval] at h'
  push_cast at h'
  omega

lemma sum_inv_sq_le (N : ℕ) : ∑ s ∈ Icc 1 N, 1 / (s : ℝ) ^ 2 ≤ 2 := by
  have key : ∀ N : ℕ, ∑ s ∈ Icc 1 N, 1 / (s : ℝ) ^ 2 ≤ 2 - 2 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [sum_Icc_succ_top (by omega)]
      refine (add_le_add ih le_rfl).trans ?_
      push_cast
      have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (N : ℝ) + 1 + 1 := by positivity
      have : 1 / ((N : ℝ) + 1) ^ 2 ≤ 2 / ((N : ℝ) + 1) - 2 / ((N : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        have hN : (0 : ℝ) ≤ N := by positivity
        nlinarith [mul_nonneg hN h1.le, mul_nonneg (mul_nonneg hN hN) h1.le]
      linarith
  have : (0 : ℝ) ≤ 2 / ((N : ℝ) + 1) := by positivity
  linarith [key N]

/-- The sum of `(A_s - T_s) K(s, 1)` is bounded above. -/
lemma face_sum_le (hK : CutKernel) (hA : AxisMass) (hS : RingSum) (hP : PartsIdentity)
    (hR : RadFacts) :
    ∃ C : ℝ, ∀ n L : ℕ, 4 ≤ L → ∃ k : ℕ → ℝ,
      (∀ s, 0 ≤ k s) ∧ (∀ s, 2 * L ≤ s → k s = 0) ∧
      (∀ s : ℕ, 1 ≤ s → k s ≤ 1 / (s : ℝ) ^ 3) ∧
      (∀ s : ℕ, 1 ≤ s → s + 1 ≤ L → 1 / (4 * (s : ℝ) ^ 3) ≤ k s) ∧
      ∑ s ∈ Icc 1 (2 * L + 1), ((pu n s 0 - tri s : ℤ) : ℝ) * k s ≤ C := by
  obtain ⟨Ck, hK⟩ := hK
  obtain ⟨A, hA⟩ := hA
  obtain ⟨Cr, hS⟩ := hS Ck
  refine ⟨Cr * A, fun n L hL => ?_⟩
  obtain ⟨K0, hK0nn, hKs, hKz, hKp⟩ := hK L hL
  set K : ℤ → ℤ → ℝ := fun s z => if 0 ≤ s ∧ 0 ≤ z then K0 s z else 0 with hKdef
  set B := 2 * L + 1 with hB
  have hKK : ∀ s z : ℤ, 0 ≤ s → 0 ≤ z → K s z = K0 s z := by
    intro s z hs hz
    simp [hKdef, hs, hz]
  have hlapK : ∀ s z : ℤ, 1 ≤ s → 1 ≤ z → lap2 K s z = lap2 K0 s z := by
    intro s z hs hz
    simp only [lap2]
    rw [hKK (s + 1) z (by omega) (by omega), hKK (s - 1) z (by omega) (by omega),
      hKK s (z + 1) (by omega) (by omega), hKK s (z - 1) (by omega) (by omega),
      hKK s z (by omega) (by omega)]
  have hzero : ∀ s z : ℤ, 0 ≤ s → 0 ≤ z → 2 * (L : ℤ) ≤ s ∨ 2 * (L : ℤ) ≤ z → K0 s z = 0 := by
    intro s z hs hz h
    rcases eq_or_lt_of_le hs with rfl | hs1
    · exact hKz z
    rcases eq_or_lt_of_le hz with rfl | hz1
    · exact hKs s
    refine (hKp s z (by omega) (by omega)).2.2.1 ?_
    have hL0 : (0 : ℝ) ≤ 2 * (L : ℝ) := by positivity
    rcases h with h | h
    · have h' : 2 * (L : ℝ) ≤ (s : ℝ) := by exact_mod_cast h
      nlinarith [pow_le_pow_left₀ hL0 h' 2, sq_nonneg (z : ℝ)]
    · have h' : 2 * (L : ℝ) ≤ (z : ℝ) := by exact_mod_cast h
      nlinarith [pow_le_pow_left₀ hL0 h' 2, sq_nonneg (s : ℝ)]
  refine ⟨fun s => K s 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    change 0 ≤ K s 1
    rw [hKK s 1 (by positivity) (by norm_num)]
    exact hK0nn _ _ (by positivity) (by norm_num)
  · intro s hs
    change K s 1 = 0
    rw [hKK s 1 (by positivity) (by norm_num)]
    exact hzero _ _ (by positivity) (by norm_num) (Or.inl (by exact_mod_cast hs))
  · intro s hs
    change K s 1 ≤ _
    have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
    rw [hKK s 1 (by positivity) (by norm_num)]
    refine (hKp s 1 hs1 le_rfl).1.trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := pow_le_pow_left₀ (sq_nonneg (s : ℝ))
      (show (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 + 1 ^ 2 by linarith) 2
    nlinarith
  · intro s hs hsL
    change _ ≤ K s 1
    have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hsLR : (s : ℝ) + 1 ≤ L := by exact_mod_cast hsL
    rw [hKK s 1 (by positivity) (by norm_num)]
    have hin : (s : ℝ) ^ 2 + 1 ^ 2 ≤ (L : ℝ) ^ 2 := by
      nlinarith [pow_le_pow_left₀ (by positivity) hsLR 2]
    rw [(hKp s 1 hs1 le_rfl).2.1 (by exact_mod_cast hin)]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (s : ℝ) ^ 2 + 1 ^ 2 ≤ 2 * (s : ℝ) ^ 2 := by nlinarith
    have h := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  · set e : ℤ → ℤ → ℝ := fun s z => ((tri s - pu n s z : ℤ) : ℝ) with he
    have hBK : ∀ s z : ℤ, (B : ℤ) ≤ s ∨ (B : ℤ) ≤ z → K s z = 0 := by
      intro s z h
      by_cases hsz : 0 ≤ s ∧ 0 ≤ z
      · rw [hKK s z hsz.1 hsz.2]
        refine hzero s z hsz.1 hsz.2 ?_
        rcases h with h | h
        · left
          omega
        · right
          omega
      · simp [hKdef, hsz]
    have hid := hP B K e
      (fun s => by
        change (if 0 ≤ s ∧ (0 : ℤ) ≤ 0 then K0 s 0 else 0) = 0
        split_ifs
        · exact hKs s
        · rfl)
      (fun z => by
        change (if (0 : ℤ) ≤ 0 ∧ 0 ≤ z then K0 0 z else 0) = 0
        split_ifs
        · exact hKz z
        · rfl)
      hBK
      (fun z => by
        have h0 : tri 0 = 0 := by decide
        simp [he, h0, pu_zero_left hR])
    have hpos : 0 ≤ ∑ s ∈ Icc (1 : ℤ) B, ∑ z ∈ Icc (1 : ℤ) B, K s z * lap2 e s z := by
      refine sum_nonneg fun s hs => sum_nonneg fun z hz => ?_
      rw [mem_Icc] at hs hz
      refine mul_nonneg ?_ ?_
      · rw [hKK s z (by omega) (by omega)]
        exact hK0nn _ _ (by omega) (by omega)
      · have h := pu_five_point hR n s z
        have ht : tri (s + 1) + tri (s - 1) = 2 * tri s + 1 := by
          have h1 := two_mul_tri (s + 1)
          have h2 := two_mul_tri (s - 1)
          have h3 := two_mul_tri s
          linarith
        have hint : 0 ≤ (tri (s + 1) - pu n (s + 1) z) + (tri (s - 1) - pu n (s - 1) z)
            + (tri s - pu n s (z + 1)) + (tri s - pu n s (z - 1)) - 4 * (tri s - pu n s z) := by
          omega
        have := Int.cast_nonneg (R := ℝ) hint
        simp only [lap2, he]
        push_cast at this ⊢
        linarith
    have hring : ∑ s ∈ Icc (1 : ℤ) B, ∑ z ∈ Icc (1 : ℤ) B, e s z * lap2 K s z ≤ Cr * A := by
      have h := hS L hL A (fun s z => e s z) K0 (fun b hb => hA n b hb)
        (fun s z hs hz hd => (hKp s z hs hz).2.2.2.1 hd)
        (fun s z hs hz hd => (hKp s z hs hz).2.2.2.2 hd)
      rw [sum_Icc_int_cast]
      refine le_trans ?_ h
      refine sum_le_sum fun s hs => ?_
      rw [sum_Icc_int_cast]
      refine sum_le_sum fun z hz => ?_
      rw [mem_Icc] at hs hz
      rw [hlapK s z (by exact_mod_cast hs.1) (by exact_mod_cast hz.1)]
      exact le_abs_self _
    have hface : ∑ s ∈ Icc (1 : ℤ) B, e s 0 * K s 1
        = -∑ s ∈ Icc 1 B, ((pu n s 0 - tri s : ℤ) : ℝ) * K s 1 := by
      rw [sum_Icc_int_cast, ← sum_neg_distrib]
      refine sum_congr rfl fun s _ => ?_
      simp only [he]
      push_cast
      ring
    rw [hid, hface] at hpos
    linarith

theorem logEstimate_holds : CutKernel → AxisMass → RingSum → PartsIdentity → LowBound →
    RadFacts → MassBound → LogEstimate := by
  intro hK hA hS hP hLow hR hM
  obtain ⟨C1, hface⟩ := face_sum_le hK hA hS hP hR
  obtain ⟨CM, hM⟩ := hM
  refine ⟨|32 * CM| + |4 * (C1 + 2)|, fun n => ?_⟩
  set R := rad 2 n with hRdef
  have hterm : ∀ s : ℕ, 1 ≤ s → max ((pu n s 0 - tri s : ℤ) : ℝ) 0 / (s : ℝ) ^ 3
      ≤ (pu n s 0 : ℝ) := by
    intro s hs
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hu : (0 : ℝ) ≤ (pu n s 0 : ℝ) := by exact_mod_cast pu_nonneg _ _ _
    have ht : (0 : ℝ) ≤ (tri s : ℝ) := by exact_mod_cast tri_nonneg_of s (by positivity)
    refine (div_le_self (le_max_right _ _) (one_le_pow₀ hsR)).trans (max_le ?_ hu)
    push_cast
    linarith
  by_cases h8 : R < 8
  · have h00 : cornerOdo n 0 = 0 := by
      have h := pu_zero_left hR n 0
      simp [cornerOdo, pu] at h ⊢
      exact h
    have hmass := hM (cornerOdo n) (fun x => pv_nonneg _ _) h00
      (fun x => by rw [lap_cornerOdo]; exact lap_pv_le hR n _) 2 (by norm_num)
    have hone : ∀ s ∈ Icc 1 (R / 3), (pu n s 0 : ℝ) ≤ CM * 16 := by
      intro s hs
      rw [mem_Icc] at hs
      have h1 : cornerOdo n ![(s : ℤ), 0]
          ≤ ∑ x ∈ Icc (fun _ : Fin 2 => -((2 : ℕ) : ℤ)) (fun _ => ((2 : ℕ) : ℤ)),
              cornerOdo n x := by
        refine single_le_sum (fun x _ => pv_nonneg _ _) ?_
        rw [mem_Icc]
        constructor <;> intro i <;> fin_cases i <;> (simp; try omega)
      have h2 : cornerOdo n ![(s : ℤ), 0] = pu n s 0 := by simp [cornerOdo, pu]
      rw [h2] at h1
      refine le_trans (by exact_mod_cast h1) (hmass.trans_eq ?_)
      norm_num
    have hcard : ((Icc 1 (R / 3)).card : ℝ) ≤ 2 := by
      have : (Icc 1 (R / 3)).card ≤ 2 := by
        rw [Nat.card_Icc]
        omega
      exact_mod_cast this
    have hsum : ∑ s ∈ Icc 1 (R / 3), max ((pu n s 0 - tri s : ℤ) : ℝ) 0 / (s : ℝ) ^ 3
        ≤ (Icc 1 (R / 3)).card • (|CM| * 16) := by
      refine sum_le_card_nsmul _ _ _ fun s hs => ?_
      refine (hterm s (mem_Icc.mp hs).1).trans ((hone s hs).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by norm_num)
    rw [nsmul_eq_mul] at hsum
    have h2 := mul_le_mul_of_nonneg_right hcard (show 0 ≤ |CM| * 16 by positivity)
    have h3 : |32 * CM| = 32 * |CM| := by
      rw [abs_mul]
      norm_num
    have h4 : 0 ≤ |4 * (C1 + 2)| := abs_nonneg _
    linarith
  · set L := R / 2 with hL
    have hL4 : 4 ≤ L := by omega
    obtain ⟨k, hk0, hkfar, hkup, hklow, hksum⟩ := hface n L hL4
    have hpos : ∑ s ∈ Icc 1 (2 * L + 1), max ((pu n s 0 - tri s : ℤ) : ℝ) 0 * k s ≤ C1 + 2 := by
      have hsplit : ∀ s ∈ Icc 1 (2 * L + 1), max ((pu n s 0 - tri s : ℤ) : ℝ) 0 * k s
          ≤ ((pu n s 0 - tri s : ℤ) : ℝ) * k s + 1 / (s : ℝ) ^ 2 := by
        intro s hs
        rw [mem_Icc] at hs
        have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs.1
        have h2 : (0 : ℝ) ≤ 1 / (s : ℝ) ^ 2 := by positivity
        by_cases hfar : 2 * L ≤ s
        · rw [hkfar s hfar]
          simp
        have hsR' : s ≤ R := by omega
        have hlow := hLow n s hs.1 hsR'
        have htri : tri (s : ℤ) = tri ((s : ℤ) - 1) + s := by
          have h1 := two_mul_tri (s : ℤ)
          have h2 := two_mul_tri ((s : ℤ) - 1)
          linarith
        have hneg : -(s : ℤ) ≤ pu n s 0 - tri s := by omega
        have hnegR : -(s : ℝ) ≤ ((pu n s 0 - tri s : ℤ) : ℝ) := by exact_mod_cast hneg
        set d := ((pu n s 0 - tri s : ℤ) : ℝ) with hd
        rcases le_total 0 d with h | h
        · rw [max_eq_left h]
          linarith
        · rw [max_eq_right h, zero_mul]
          have h3 : -d * k s ≤ (s : ℝ) * (1 / (s : ℝ) ^ 3) :=
            mul_le_mul (by linarith) (hkup s hs.1) (hk0 s) (by positivity)
          have h4 : (s : ℝ) * (1 / (s : ℝ) ^ 3) = 1 / (s : ℝ) ^ 2 := by
            field_simp
          linarith
      refine (sum_le_sum hsplit).trans ?_
      rw [sum_add_distrib]
      exact add_le_add hksum (sum_inv_sq_le _)
    have hsub : Icc 1 (R / 3) ⊆ Icc 1 (2 * L + 1) := by
      intro s hs
      rw [mem_Icc] at hs ⊢
      omega
    have hmain : ∑ s ∈ Icc 1 (R / 3), max ((pu n s 0 - tri s : ℤ) : ℝ) 0 / (s : ℝ) ^ 3
        ≤ 4 * (C1 + 2) := by
      calc ∑ s ∈ Icc 1 (R / 3), max ((pu n s 0 - tri s : ℤ) : ℝ) 0 / (s : ℝ) ^ 3
          ≤ ∑ s ∈ Icc 1 (R / 3), 4 * (max ((pu n s 0 - tri s : ℤ) : ℝ) 0 * k s) := by
            refine sum_le_sum fun s hs => ?_
            rw [mem_Icc] at hs
            have hk := hklow s hs.1 (by omega)
            have h := mul_le_mul_of_nonneg_left hk
              (le_max_right ((pu n s 0 - tri s : ℤ) : ℝ) 0)
            have e1 : max ((pu n s 0 - tri s : ℤ) : ℝ) 0 / (s : ℝ) ^ 3
                = 4 * (max ((pu n s 0 - tri s : ℤ) : ℝ) 0 * (1 / (4 * (s : ℝ) ^ 3))) := by
              ring
            rw [e1]
            exact mul_le_mul_of_nonneg_left h (by norm_num)
        _ ≤ ∑ s ∈ Icc 1 (2 * L + 1), 4 * (max ((pu n s 0 - tri s : ℤ) : ℝ) 0 * k s) :=
            sum_le_sum_of_subset_of_nonneg hsub fun s _ _ =>
              mul_nonneg (by norm_num) (mul_nonneg (le_max_right _ _) (hk0 s))
        _ ≤ 4 * (C1 + 2) := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left hpos (by norm_num)
    have h1 := le_abs_self (4 * (C1 + 2))
    have h2 : 0 ≤ |32 * CM| := abs_nonneg _
    linarith

end DimRed.Later
