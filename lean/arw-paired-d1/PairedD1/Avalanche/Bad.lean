/-
`BadPiece` (l.1934-1945): a block of length `m` is bad with probability at most `C m^(-6)`.

Too few particles in the middle range is an event which is closed under removing particles, so fair
bits bound it (l.173), and for fair bits it is exponentially rare. A full run of `g` sites is bounded
by the product bound (l.174) with three blocks, the middle one of which is the run.
-/
import PairedD1.Common.CoinHalf
import PairedD1.Avalanche.Statements
import PairedD1.Chain.ModelsExist

open MeasureTheory ArwStacks ArwPoint ArwHyper
open scoped Topology ENNReal Classical

namespace ArwPaired

open Av

lemma BadPiece_finite (m : ℕ) : IsFiniteMeasure (pile m) := by
  unfold pile Net.stat Net.lawF Net.law Net.dirLaw parityBits
  infer_instance

/-- For fair bits, fewer than `m / 20` particles in the middle range is exponentially rare. -/
lemma BadPiece_fair (m : ℕ) (hm : 1 ≤ m) :
    (Measure.infinitePi fun _ : Fin m => (coin (1 / 2)).toMeasure).real
        {x | 20 * (Finset.univ.filter fun j : Fin m =>
          (m ≤ 2 * j.1 ∧ 4 * j.1 ≤ 3 * m) ∧ x j = true).card < m}
      ≤ 2 * Real.exp (-((m : ℝ) / 40)) := by
  set μ := Measure.infinitePi fun _ : Fin m => (coin (1 / 2)).toMeasure with hμ
  set A : Set (Fin m → Bool) := {x | 20 * (Finset.univ.filter fun j : Fin m =>
    (m ≤ 2 * j.1 ∧ 4 * j.1 ≤ 3 * m) ∧ x j = true).card < m} with hA
  set mid : Finset (Fin m) := Finset.univ.filter fun j => m ≤ 2 * j.1 ∧ 4 * j.1 ≤ 3 * m with hmid
  have hmidcard : m ≤ 4 * mid.card + 1 := by
    have h : Finset.Icc ((m + 1) / 2) (3 * m / 4) ⊆ mid.image Fin.val := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      refine Finset.mem_image.2 ⟨⟨j, by omega⟩, ?_, rfl⟩
      rw [hmid, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, show m ≤ 2 * j by omega, show 4 * j ≤ 3 * m by omega⟩
    have := (Finset.card_le_card h).trans Finset.card_image_le
    rw [Nat.card_Icc] at this
    omega
  have hpt : ∀ x : Fin m → Bool, μ.real {x} = (2⁻¹ : ℝ) ^ m := by
    intro x
    rw [measureReal_def, hμ, Measure.infinitePi_eq_pi, Measure.pi_singleton]
    simp only [coin_apply_half, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hsum : μ.real A = (A.toFinset.card : ℝ) * (2⁻¹ : ℝ) ^ m := by
    conv_lhs => rw [← Set.coe_toFinset A]
    rw [← sum_measureReal_singleton, Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_const,
      nsmul_eq_mul]
  set f : Fin m → Bool → ℝ := fun j b => if j ∈ mid ∧ b = true then Real.exp (-1) else 1 with hf
  have hf0 : ∀ j b, 0 ≤ f j b := fun j b => by
    simp only [hf]
    split
    · exact (Real.exp_pos _).le
    · exact zero_le_one
  set r : ℝ := (1 + Real.exp (-1)) / 2 with hr
  have htot : ∑ x : Fin m → Bool, ∏ j, f j (x j) = (2 : ℝ) ^ m * r ^ mid.card := by
    rw [← Fintype.prod_sum f]
    have e : ∀ j : Fin m, ∑ b, f j b = 2 * (if j ∈ mid then r else 1) := by
      intro j
      rw [Fintype.sum_bool]
      by_cases hj : j ∈ mid
      · simp only [hf, hj, true_and, ↓reduceIte, Bool.false_eq_true, hr]
        ring
      · simp only [hf, hj, false_and, ↓reduceIte]
        norm_num
    rw [Finset.prod_congr rfl fun j _ => e j, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hcount : (A.toFinset.card : ℝ)
      ≤ Real.exp ((m : ℝ) / 20) * ((2 : ℝ) ^ m * r ^ mid.card) := by
    have h1 : ∀ x ∈ A.toFinset, (1 : ℝ) ≤ Real.exp ((m : ℝ) / 20) * ∏ j, f j (x j) := by
      intro x hx
      rw [Set.mem_toFinset, hA] at hx
      change 20 * _ < m at hx
      set S := Finset.univ.filter fun j : Fin m =>
        (m ≤ 2 * j.1 ∧ 4 * j.1 ≤ 3 * m) ∧ x j = true with hS
      have eS : (Finset.univ.filter fun j : Fin m => j ∈ mid ∧ x j = true) = S := by
        refine Finset.filter_congr fun j _ => ?_
        rw [hmid, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
      have e : ∏ j, f j (x j) = Real.exp (-(S.card : ℝ)) := by
        simp only [hf]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, eS,
          ← Real.exp_nat_mul, mul_neg_one]
      rw [e, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have : (20 : ℝ) * S.card ≤ m := by exact_mod_cast hx.le
      linarith
    calc (A.toFinset.card : ℝ) = ∑ x ∈ A.toFinset, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ A.toFinset, Real.exp ((m : ℝ) / 20) * ∏ j, f j (x j) := Finset.sum_le_sum h1
      _ ≤ ∑ x : Fin m → Bool, Real.exp ((m : ℝ) / 20) * ∏ j, f j (x j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
            mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => hf0 j (x j))
      _ = _ := by rw [← Finset.mul_sum, htot]
  have hr0 : 0 ≤ r := by
    have := Real.exp_pos (-1)
    rw [hr]
    linarith
  have hr1 : r ≤ Real.exp (-(3 / 10)) := by
    have h1 := Real.exp_neg_one_lt_d9
    have h2 := Real.add_one_le_exp (-(3 / 10 : ℝ))
    rw [hr]
    norm_num at h1 h2 ⊢
    linarith
  have h2 : (2 : ℝ) ^ m * (2⁻¹ : ℝ) ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have h3 : r ^ mid.card ≤ Real.exp (mid.card * (-(3 / 10))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hr0 hr1 _
  have h4 : Real.exp (3 / 40) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h5 : (m : ℝ) ≤ 4 * mid.card + 1 := by exact_mod_cast hmidcard
  calc μ.real A = (A.toFinset.card : ℝ) * (2⁻¹ : ℝ) ^ m := hsum
    _ ≤ Real.exp ((m : ℝ) / 20) * ((2 : ℝ) ^ m * r ^ mid.card) * (2⁻¹ : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = Real.exp ((m : ℝ) / 20) * r ^ mid.card := by
        linear_combination (Real.exp ((m : ℝ) / 20) * r ^ mid.card) * h2
    _ ≤ Real.exp ((m : ℝ) / 20) * Real.exp (mid.card * (-(3 / 10))) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ ≤ Real.exp (3 / 40) * Real.exp (-((m : ℝ) / 40)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
    _ ≤ 2 * Real.exp (-((m : ℝ) / 40)) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le

/-- A run of `g` full sites after the first `t`, by the product bound with three blocks. -/
lemma BadPiece_run (prod : BlockProduct) (M : Model)
    (hall : ∀ n : ℕ, M.all (Fin n) = parityBits) (c C : ℝ) (_hC : 0 < C)
    (full : ∀ g : ℕ, ((lineZ g).stat parityBits).real {x | ∀ i, x i = true}
      ≤ C * Real.exp (-(c * g)))
    (m t g : ℕ) (h : t + g ≤ m) :
    (pile m).real {x | ∀ k : Fin g, block t g x k = true}
      ≤ ((m : ℝ) + 1) ^ 2 * (C * Real.exp (-(c * g))) := by
  set s : ℕ → ℕ := fun i => match i with
    | 0 => 0
    | 1 => t
    | 2 => t + g
    | _ => m with hs
  have hmono : ∀ i < 3, s i ≤ s (i + 1) := by
    intro i hi
    interval_cases i
    · exact Nat.zero_le _
    · exact Nat.le_add_right _ _
    · exact h
  have key := prod M 3 s rfl hmono fun i => {x | i = 1 → ∀ k, x k = true}
  simp only [hall] at key
  have e1 : s 2 - s 1 = g := Nat.add_sub_cancel_left t g
  have hsub : {x : Fin m → Bool | ∀ k : Fin g, block t g x k = true}
      ⊆ {x : Fin (s 3) → Bool | ∀ i < 3, block (s i) (s (i + 1) - s i) x
        ∈ {y : Fin (s (i + 1) - s i) → Bool | i = 1 → ∀ k, y k = true}} := by
    intro x hx i _ hi1 k
    subst hi1
    have hk : k.1 < g := lt_of_lt_of_eq k.2 e1
    exact hx ⟨k.1, hk⟩
  have := BadPiece_finite (s 3)
  refine le_trans (measureReal_mono (μ := pile (s 3)) hsub) (le_trans key ?_)
  have hfac : (∏ i ∈ Finset.range 3, (((s (i + 1) - s i : ℕ) : ℝ) + 1)) / ((s 3 : ℝ) + 1)
      ≤ ((m : ℝ) + 1) ^ 2 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    change ((((t - 0 : ℕ) : ℝ) + 1) * (((t + g - t : ℕ) : ℝ) + 1)
      * (((m - (t + g) : ℕ) : ℝ) + 1)) / ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ 2
    rw [Nat.sub_zero, Nat.add_sub_cancel_left, div_le_iff₀ (by positivity)]
    have a : (t : ℝ) ≤ m := by exact_mod_cast (show t ≤ m by omega)
    have b : (g : ℝ) ≤ m := by exact_mod_cast (show g ≤ m by omega)
    have d : ((m - (t + g) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
    calc ((t : ℝ) + 1) * ((g : ℝ) + 1) * (((m - (t + g) : ℕ) : ℝ) + 1)
        ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) * ((m : ℝ) + 1) := by gcongr
      _ = ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) := by ring
  have hE : ∏ i ∈ Finset.range 3, ((lineZ (s (i + 1) - s i)).stat parityBits).real
        {y : Fin (s (i + 1) - s i) → Bool | i = 1 → ∀ k, y k = true}
      ≤ C * Real.exp (-(c * g)) := by
    have one : ∀ i : ℕ, ((lineZ (s (i + 1) - s i)).stat parityBits).real
        {y : Fin (s (i + 1) - s i) → Bool | i = 1 → ∀ k, y k = true} ≤ 1 := by
      intro i
      have hz : IsZeroOrProbabilityMeasure ((lineZ (s (i + 1) - s i)).stat parityBits) := by
        unfold Net.stat Net.lawF Net.law Net.dirLaw parityBits
        infer_instance
      exact measureReal_le_one
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    refine le_trans (mul_le_of_le_one_right (mul_nonneg measureReal_nonneg measureReal_nonneg)
      (one 2)) (le_trans (mul_le_of_le_one_left measureReal_nonneg (one 0)) ?_)
    have := full (s 2 - s 1)
    rw [show ((s 2 - s 1 : ℕ) : ℝ) = g by rw [e1]] at this
    simpa only [Nat.reduceAdd, eq_self_iff_true, true_implies] using this
  exact mul_le_mul hfac hE (Finset.prod_nonneg fun _ _ => measureReal_nonneg) (by positivity)

theorem BadPiece_holds : BadPiece := by
  intro fairb prod full
  obtain ⟨c, C, hc, hC, hfull⟩ := full
  obtain ⟨M, hbits, -⟩ := ModelsExist_holds.2.1 0 ⟨le_rfl, zero_le_one⟩
  have hall : ∀ n : ℕ, M.all (Fin n) = parityBits := fun n =>
    (ModelsExist_holds.2.2 (Fin n) M).2 hbits
  refine ⟨9 / c, 2 * 720 * 40 ^ 6 + C, by positivity, by positivity, fun m hm => ?_⟩
  have := BadPiece_finite m
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set g := gap (9 / c) m with hg
  have e6 : (m : ℝ) ^ (-6 : ℝ) = ((m : ℝ) ^ 6)⁻¹ := by
    rw [Real.rpow_neg hm0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  set A : Set (Fin m → Bool) := {x | 20 * (Finset.univ.filter fun j : Fin m =>
    (m ≤ 2 * j.1 ∧ 4 * j.1 ≤ 3 * m) ∧ x j = true).card < m} with hA
  set T := (Finset.range (m + 1)).filter fun t => t + g ≤ m with hT
  set W : ℕ → Set (Fin m → Bool) := fun t => {x | ∀ k : Fin g, block t g x k = true} with hW
  have hsub : {x : Fin m → Bool | ¬ Good m 1 g x} ⊆ A ∪ ⋃ t ∈ T, W t := by
    intro x hx
    by_cases hlen : m ≤ 20 * (middle m 1 x).length
    swap
    · left
      change 20 * _ < m
      refine lt_of_le_of_lt (Nat.mul_le_mul_left 20 ?_) (not_le.1 hlen)
      unfold middle
      rw [List.length_reverse, Finset.length_sort]
      refine Finset.card_le_card_of_injOn (fun j : Fin m => (j.1 : ℤ) + 1) (fun j hj => ?_)
        (fun i _ j _ h => Fin.ext (by simpa using h))
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      obtain ⟨-, ⟨h1, h2⟩, h3⟩ := hj
      have := j.2
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      dsimp only
      refine ⟨by omega, by omega, by omega, ?_⟩
      unfold occ
      rw [dite_eq_left (show 1 ≤ (j.1 : ℤ) + 1 ∧ (j.1 : ℤ) + 1 ≤ (m : ℤ) by omega)]
      have e : (⟨((j.1 : ℤ) + 1 - 1).toNat, by omega⟩ : Fin m) = j := Fin.ext (by simp)
      rw [e, h3]
      rfl
    · right
      have hv : ¬ ∀ y : ℤ, 1 ≤ y → y + g ≤ 1 + m → ∃ z : ℤ, y ≤ z ∧ z < y + g ∧ occ x z = 0 :=
        fun h => hx ⟨hlen, h⟩
      simp only [not_forall, not_exists, not_and] at hv
      obtain ⟨y, hy1, hy2, hz⟩ := hv
      refine Set.mem_iUnion₂.2 ⟨(y - 1).toNat, ?_, fun k => ?_⟩
      · rw [hT, Finset.mem_filter, Finset.mem_range]
        omega
      have hk := k.2
      have hlt : (y - 1).toNat + k.1 < m := by omega
      unfold block
      rw [dite_eq_left hlt]
      have h := hz (y + k.1) (by omega) (by omega)
      unfold occ at h
      rw [dite_eq_left (show 1 ≤ y + (k.1 : ℤ) ∧ y + (k.1 : ℤ) ≤ (m : ℤ) by omega)] at h
      have e : (⟨(y + (k.1 : ℤ) - 1).toNat, by omega⟩ : Fin m) = ⟨(y - 1).toNat + k.1, hlt⟩ :=
        Fin.ext (show (y + (k.1 : ℤ) - 1).toNat = (y - 1).toNat + k.1 by omega)
      rw [e] at h
      cases hb : x ⟨(y - 1).toNat + k.1, hlt⟩
      · rw [hb] at h
        exact absurd rfl h
      · rfl
  have hfew : (pile m).real A ≤ 2 * 720 * 40 ^ 6 * ((m : ℝ) ^ 6)⁻¹ := by
    have hlow : IsLowerSet A := by
      intro x y hyx hx
      change 20 * _ < m at hx ⊢
      refine lt_of_le_of_lt (Nat.mul_le_mul_left 20 (Finset.card_le_card fun j hj => ?_)) hx
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, hj.2.1, ?_⟩
      have := hyx j
      rw [hj.2.2] at this
      exact Bool.eq_true_of_true_le this
    refine le_trans (fairb m A hlow) (le_trans (BadPiece_fair m hm) ?_)
    have h := Real.pow_div_factorial_le_exp ((m : ℝ) / 40) (by positivity) 6
    have hfac : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hfac, div_pow, div_div, div_le_iff₀ (by positivity)] at h
    rw [Real.exp_neg, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    rw [← mul_assoc, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    linarith
  have hrun : (pile m).real (⋃ t ∈ T, W t) ≤ C * ((m : ℝ) ^ 6)⁻¹ := by
    have hw : ∀ t ∈ T, (pile m).real (W t) ≤ ((m : ℝ) + 1) ^ 2 * (C * Real.exp (-(c * g))) := by
      intro t ht
      rw [hT, Finset.mem_filter] at ht
      exact BadPiece_run prod M hall c C hC hfull m t g ht.2
    have hexp : Real.exp (-(c * g)) ≤ (((2 : ℝ) * m) ^ 9)⁻¹ := by
      have h2m : (0 : ℝ) < 2 * m := by positivity
      have h : 9 / c * Real.log (2 * m) ≤ g := by
        rw [hg]
        exact Nat.le_ceil _
      have h' : ((9 : ℕ) : ℝ) * Real.log (2 * m) ≤ c * g := by
        have := mul_le_mul_of_nonneg_left h hc.le
        rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at this
        exact_mod_cast this
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) (le_trans (le_of_eq ?_) (Real.exp_le_exp.2 h'))
      rw [Real.exp_nat_mul, Real.exp_log h2m]
    have hcard : (T.card : ℝ) ≤ (m : ℝ) + 1 := by
      have := Finset.card_filter_le (Finset.range (m + 1)) fun t => t + g ≤ m
      rw [Finset.card_range] at this
      exact_mod_cast this
    refine le_trans (measureReal_biUnion_finset_le T W) (le_trans (Finset.sum_le_sum hw) ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (T.card : ℝ) * (((m : ℝ) + 1) ^ 2 * (C * Real.exp (-(c * g))))
        ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 * (C * (((2 : ℝ) * m) ^ 9)⁻¹)) := by gcongr
      _ ≤ (2 * m) * ((2 * m) ^ 2 * (C * (((2 : ℝ) * m) ^ 9)⁻¹)) := by
          have : (m : ℝ) + 1 ≤ 2 * m := by linarith
          gcongr
      _ = C * (((2 : ℝ) * m) ^ 6)⁻¹ := by
          have : (m : ℝ) ≠ 0 := hm0.ne'
          field_simp
      _ ≤ C * ((m : ℝ) ^ 6)⁻¹ := by
          have : (m : ℝ) ≤ 2 * m := by linarith
          gcongr
  rw [e6, add_mul]
  exact le_trans (measureReal_mono hsub) (le_trans (measureReal_union_le _ _)
    (add_le_add hfew hrun))

end ArwPaired

#print axioms ArwPaired.BadPiece_holds
