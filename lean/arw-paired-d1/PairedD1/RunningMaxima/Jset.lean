import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements

open MeasureTheory ProbabilityTheory Set

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

theorem JsetPiece_holds : JsetPiece := by
  intro Ω _ P _ F G q κ hU
  obtain ⟨Lc, p₀, η, hLc, hp₀, hη, J₀, hK⟩ := hU.pulses
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt Lc (one_lt_two : (1 : ℝ) < 2)
  have hLc0 : (0 : ℝ) < Lc := by linarith
  refine ⟨1 / (40 * (2 * (A : ℝ) + 1)), min p₀ 1, η, Lc, by positivity,
    lt_min hp₀ one_pos, min_le_right _ _, hη, hLc0, ?_⟩
  intro θ hθ hθ4
  have hθR : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hk1 : 1 ≤ kOf θ := Nat.one_le_iff_ne_zero.2 (by
    have : 0 < kOf θ := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hθR _)
    omega)
  have hk0 : (0 : ℚ) < kOf θ := by exact_mod_cast hk1
  -- `k / θ` lies between `1` and a power of two
  have hkθ : (1 : ℚ) ≤ kOf θ / θ := by
    rw [le_div_iff₀ hθ]
    have h1 : (1 : ℚ) ≤ kOf θ := by exact_mod_cast hk1
    linarith
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt (kOf θ / θ : ℚ) (one_lt_two : (1 : ℚ) < 2)
  refine ⟨max (800 * (5 + 2 * A + B)) (16 * (J₀ + 1)), fun L hL => ?_⟩
  have hL1 : 800 * (5 + 2 * A + B) ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : 16 * (J₀ + 1) ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨K, hKsub, hKcard, hKp⟩ := hK (L / 16) (by omega)
  set c : ℕ := ⌈(L : ℝ) / 200⌉₊ with hc
  set K' := K.filter (fun i => c + A + B ≤ i ∧ i + A ≤ L / 16) with hK'
  -- the pulse at the index `i` and the dyadic scale above `k s / θ`
  have hex : ∀ i, ∃ d : ℕ × ℚ × ℝ × ℝ, i ∈ K' →
      (0 < d.2.1 ∧ θ / 2 ≤ kOf θ * d.2.1 / dyad d.1 ∧ (kOf θ : ℚ) * d.2.1 / dyad d.1 ≤ θ ∧
        η ≤ d.2.2.1 + d.2.2.2 ∧ |d.2.2.1| + |d.2.2.2| ≤ Lc ∧
        Pulse P F G d.2.1 (d.2.2.1 * q d.2.1) (d.2.2.2 * q d.2.1) (min p₀ 1)) ∧
      d.1 ∈ scales L ∧
      (2 : ℝ) ^ (-(i : ℤ)) / Lc ≤ d.2.1 ∧ (d.2.1 : ℝ) ≤ Lc * (2 : ℝ) ^ (-(i : ℤ)) ∧
      (1 / 2 : ℚ) ^ (d.1 + 1) < kOf θ * d.2.1 / θ ∧
      (kOf θ : ℚ) * d.2.1 / θ ≤ (1 / 2 : ℚ) ^ d.1 := by
    intro i
    by_cases hi : i ∈ K'
    swap
    · exact ⟨(0, 0, 0, 0), fun h => absurd h hi⟩
    obtain ⟨hiK, hilo, hihi⟩ := Finset.mem_filter.1 hi
    obtain ⟨s, u, v, hs, hslo, hshi, huv, habs, hpulse⟩ := hKp i hiK
    set x : ℚ := kOf θ * s / θ with hx
    have hx0 : 0 < x := div_pos (mul_pos hk0 hs) hθ
    have hxs : x = kOf θ / θ * s := by rw [hx]; ring
    have h2i : (2 : ℝ) ^ (-(i : ℤ)) = ((2 : ℝ) ^ i)⁻¹ := by rw [zpow_neg, zpow_natCast]
    rw [h2i] at hslo hshi
    have hpowi : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    have hsA : (s : ℝ) * 2 ^ i ≤ 2 ^ A := by
      have h1 := mul_le_mul_of_nonneg_right hshi hpowi.le
      rw [mul_assoc, inv_mul_cancel₀ hpowi.ne', mul_one] at h1
      linarith
    have hx1 : x ≤ 1 := by
      have h1 : (x : ℝ) * 2 ^ i ≤ 2 ^ B * 2 ^ A := by
        have hB' : ((kOf θ / θ : ℚ) : ℝ) ≤ 2 ^ B := by exact_mod_cast hB.le
        rw [hxs, Rat.cast_mul, mul_assoc]
        exact mul_le_mul hB' hsA (mul_nonneg (by exact_mod_cast hs.le) hpowi.le) (by positivity)
      have h2 : (2 : ℝ) ^ B * 2 ^ A ≤ 1 * 2 ^ i := by
        rw [one_mul, ← pow_add]
        exact pow_le_pow_right₀ one_le_two (by omega)
      have h3 := le_of_mul_le_mul_right (h1.trans h2) hpowi
      exact_mod_cast h3
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one hx0 hx1
      (by norm_num : (0 : ℚ) < 1 / 2) (by norm_num : (1 / 2 : ℚ) < 1)
    have hdy : (0 : ℚ) < dyad j := by unfold dyad; positivity
    have e : (kOf θ : ℚ) * s / dyad j = x * θ / dyad j := by
      rw [hx, div_mul_cancel₀ _ hθ.ne']
    have hj1R : ((1 : ℝ) / 2) ^ (j + 1) < x := by
      have := (Rat.cast_lt (K := ℝ)).2 hj1
      push_cast at this
      exact this
    have hj2R : (x : ℝ) ≤ ((1 : ℝ) / 2) ^ j := by
      have := (Rat.cast_le (K := ℝ)).2 hj2
      push_cast at this
      exact this
    rw [one_div, inv_pow] at hj1R hj2R
    have hpowj : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    -- `j ≤ i + A`
    have hjup : j ≤ i + A := by
      have h1 : (s : ℝ) ≤ x := by
        have : s ≤ x := by
          rw [hxs]
          exact le_mul_of_one_le_left hs.le hkθ
        exact_mod_cast this
      have h2 : ((2 : ℝ) ^ i)⁻¹ / Lc ≤ ((2 : ℝ) ^ j)⁻¹ := hslo.trans (h1.trans hj2R)
      rw [div_le_iff₀ hLc0] at h2
      have h3 : (2 : ℝ) ^ j ≤ Lc * 2 ^ i := by
        have h4 := mul_le_mul_of_nonneg_right h2 (mul_pos hpowi hpowj).le
        have e1 : ((2 : ℝ) ^ i)⁻¹ * (2 ^ i * 2 ^ j) = 2 ^ j := by
          rw [← mul_assoc, inv_mul_cancel₀ hpowi.ne', one_mul]
        have e2 : ((2 : ℝ) ^ j)⁻¹ * Lc * (2 ^ i * 2 ^ j) = Lc * 2 ^ i := by
          field_simp
        rwa [e1, e2] at h4
      have h5 : (2 : ℝ) ^ j ≤ 2 ^ (i + A) := by
        rw [pow_add, mul_comm ((2 : ℝ) ^ i)]
        exact h3.trans (mul_le_mul_of_nonneg_right hA.le hpowi.le)
      exact (pow_le_pow_iff_right₀ one_lt_two).1 h5
    -- `i ≤ j + A + B`
    have hjlo : i < j + 1 + A + B := by
      have h1 : (x : ℝ) * 2 ^ i ≤ 2 ^ B * 2 ^ A := by
        have hB' : ((kOf θ / θ : ℚ) : ℝ) ≤ 2 ^ B := by exact_mod_cast hB.le
        rw [hxs, Rat.cast_mul, mul_assoc]
        exact mul_le_mul hB' hsA (mul_nonneg (by exact_mod_cast hs.le) hpowi.le) (by positivity)
      have h2 : ((2 : ℝ) ^ (j + 1))⁻¹ * 2 ^ i < 2 ^ B * 2 ^ A :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hj1R hpowi) h1
      have h3 : (2 : ℝ) ^ i < 2 ^ (j + 1 + A + B) := by
        rw [inv_mul_lt_iff₀ (by positivity)] at h2
        refine h2.trans_eq ?_
        rw [pow_add _ (j + 1 + A), pow_add _ (j + 1)]
        ring
      exact (pow_lt_pow_iff_right₀ one_lt_two).1 h3
    refine ⟨(j, s, u, v), fun _ => ⟨⟨hs, ?_, ?_, huv, habs, ?_⟩, ?_, ?_, ?_, hj1, hj2⟩⟩
    · show θ / 2 ≤ kOf θ * s / dyad j
      rw [e, le_div_iff₀ hdy]
      have h1 : dyad j / 2 ≤ x := by
        have : dyad j / 2 = (1 / 2 : ℚ) ^ (j + 1) := by unfold dyad; rw [pow_succ]; ring
        rw [this]; exact hj1.le
      have := mul_le_mul_of_nonneg_right h1 hθ.le
      linarith
    · show (kOf θ : ℚ) * s / dyad j ≤ θ
      rw [e, div_le_iff₀ hdy, mul_comm θ]
      exact mul_le_mul_of_nonneg_right hj2 hθ.le
    · intro y a b
      exact le_trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)) (hpulse y a b)
    · show j ∈ scales L
      unfold scales
      rw [Finset.mem_Icc, ← hc]
      omega
    · show (2 : ℝ) ^ (-(i : ℤ)) / Lc ≤ s
      rw [h2i]; exact hslo
    · show (s : ℝ) ≤ Lc * (2 : ℝ) ^ (-(i : ℤ))
      rw [h2i]; exact hshi
  choose d hd using hex
  refine ⟨K'.image (fun i => (d i).1), ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact (hd i hi).2.1
  swap
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨(d i).2.1, (d i).2.2.1, (d i).2.2.2, (hd i hi).1⟩
  -- the multiplicity does not depend on `θ`
  have hfib : ∀ i ∈ K', ∀ i' ∈ K', (d i).1 = (d i').1 → i ≤ i' + 2 * A := by
    intro i hi i' hi' hjj
    obtain ⟨-, -, hslo, -, hj1, -⟩ := hd i hi
    obtain ⟨-, -, -, hshi', -, hj2'⟩ := hd i' hi'
    rw [← hjj] at hj2'
    have h1 : (d i').2.1 < 2 * (d i).2.1 := by
      have h2 : (kOf θ : ℚ) * (d i').2.1 / θ < 2 * (kOf θ * (d i).2.1 / θ) := by
        have : (1 / 2 : ℚ) ^ (d i).1 = 2 * (1 / 2) ^ ((d i).1 + 1) := by rw [pow_succ]; ring
        linarith
      have h3 : kOf θ / θ * (d i').2.1 < kOf θ / θ * (2 * (d i).2.1) := by
        calc kOf θ / θ * (d i').2.1 = kOf θ * (d i').2.1 / θ := by ring
          _ < 2 * (kOf θ * (d i).2.1 / θ) := h2
          _ = kOf θ / θ * (2 * (d i).2.1) := by ring
      exact lt_of_mul_lt_mul_left h3 (le_trans zero_le_one hkθ)
    have h1R : ((d i').2.1 : ℝ) < 2 * (d i).2.1 := by exact_mod_cast h1
    have h2i : ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ) ^ n)⁻¹ := fun n => by
      rw [zpow_neg, zpow_natCast]
    rw [h2i] at hslo hshi'
    have hslo' : ((2 : ℝ) ^ i')⁻¹ / Lc ≤ (d i').2.1 := by
      obtain ⟨-, -, h, -⟩ := hd i' hi'
      rwa [h2i] at h
    have hshi : ((d i).2.1 : ℝ) ≤ Lc * ((2 : ℝ) ^ i)⁻¹ := by
      obtain ⟨-, -, -, h, -⟩ := hd i hi
      rwa [h2i] at h
    -- compare `s i'` from below with `s i` from above
    have h4 : ((2 : ℝ) ^ i')⁻¹ / Lc < 2 * (Lc * ((2 : ℝ) ^ i)⁻¹) :=
      lt_of_le_of_lt hslo' (lt_of_lt_of_le h1R (by linarith))
    have hpi : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    have hpi' : (0 : ℝ) < (2 : ℝ) ^ i' := by positivity
    have h5 : (2 : ℝ) ^ i < 2 * Lc ^ 2 * 2 ^ i' := by
      have h6 := mul_lt_mul_of_pos_right h4 (mul_pos hLc0 (mul_pos hpi hpi'))
      have e1 : ((2 : ℝ) ^ i')⁻¹ / Lc * (Lc * (2 ^ i * 2 ^ i')) = 2 ^ i := by
        field_simp
      have e2 : 2 * (Lc * ((2 : ℝ) ^ i)⁻¹) * (Lc * (2 ^ i * 2 ^ i'))
          = 2 * Lc ^ 2 * 2 ^ i' := by
        field_simp
      rwa [e1, e2] at h6
    have h7 : (2 : ℝ) ^ i < 2 ^ (i' + 2 * A + 1) := by
      refine lt_of_lt_of_le h5 ?_
      have h8 : Lc ^ 2 ≤ (2 ^ A) ^ 2 := pow_le_pow_left₀ hLc0.le hA.le 2
      calc 2 * Lc ^ 2 * 2 ^ i' ≤ 2 * (2 ^ A) ^ 2 * 2 ^ i' := by gcongr
        _ = 2 ^ (i' + 2 * A + 1) := by
          rw [← pow_mul, pow_succ, pow_add, mul_comm A 2]
          ring
    have := (pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 h7
    omega
  have hcard : K'.card ≤ (2 * A + 1) * (K'.image fun i => (d i).1).card := by
    refine Finset.card_le_mul_card_image K' (2 * A + 1) fun j hj => ?_
    set S := K'.filter (fun i => (d i).1 = j) with hS
    have hSne : S.Nonempty := by
      obtain ⟨i, hi, hij⟩ := Finset.mem_image.1 hj
      exact ⟨i, Finset.mem_filter.2 ⟨hi, hij⟩⟩
    obtain ⟨hmK, hmj⟩ := Finset.mem_filter.1 (S.min'_mem hSne)
    have hsub : S ⊆ Finset.Icc (S.min' hSne) (S.min' hSne + 2 * A) := by
      intro i hi
      obtain ⟨hiK, hij⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_Icc.2 ⟨S.min'_le i hi, hfib i hiK _ hmK (hij.trans hmj.symm)⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Nat.card_Icc]
    omega
  -- what the two ends lose
  have hlose : K.card ≤ K'.card + (c + A + B) + (A + 1) := by
    have hsub : K ⊆ K' ∪ Finset.Icc 1 (c + A + B) ∪ Finset.Icc (L / 16 - A) (L / 16) := by
      intro i hi
      have h1 := Finset.mem_Icc.1 (hKsub hi)
      simp only [Finset.mem_union, Finset.mem_Icc, hK', Finset.mem_filter]
      by_cases h2 : c + A + B ≤ i ∧ i + A ≤ L / 16
      · exact Or.inl (Or.inl ⟨hi, h2⟩)
      · rcases not_and_or.1 h2 with h3 | h3
        · exact Or.inl (Or.inr ⟨h1.1, by omega⟩)
        · exact Or.inr ⟨by omega, h1.2⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans ?_) ?_)
    · rw [Nat.card_Icc]; omega
    · rw [Nat.card_Icc]; omega
  have hfloor : (L : ℝ) / 16 - 1 ≤ ((L / 16 : ℕ) : ℝ) := by
    have h1 : L ≤ 16 * (L / 16) + 16 := by omega
    have h2 : (L : ℝ) ≤ 16 * ((L / 16 : ℕ) : ℝ) + 16 := by exact_mod_cast h1
    linarith
  have hceil : (c : ℝ) ≤ (L : ℝ) / 200 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hLR : 800 * (5 + 2 * (A : ℝ) + B) ≤ L := by exact_mod_cast hL1
  have hloseR : (K.card : ℝ) ≤ K'.card + (c + A + B) + (A + 1) := by exact_mod_cast hlose
  have hK'R : (L : ℝ) / 40 ≤ K'.card := by linarith
  have hcardR : (K'.card : ℝ) ≤ (2 * A + 1) * (K'.image fun i => (d i).1).card := by
    exact_mod_cast hcard
  have hpos : (0 : ℝ) < 40 * (2 * (A : ℝ) + 1) := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hpos]
  nlinarith

end ArwHyper.RunningMaxima
