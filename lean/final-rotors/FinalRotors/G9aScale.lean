import FinalRotors.G9aApprox

/-!
# A bad scale gives a short vector
-/

namespace FinalRotors

open AlignedRotor Complex G9aShift

/-- The distance to the lattice is at most the distance to any lattice point. -/
private theorem distZi_le (z : ℂ) (u : GaussianInt) : distZi z ≤ ‖z - GaussianInt.toComplex u‖ := by
  unfold distZi
  have h : ∀ w : ℂ, ‖w‖ = Real.sqrt (w.re * w.re + w.im * w.im) := fun w => by
    rw [Complex.norm_def, Complex.normSq_apply]
  have hr : ∀ (x : ℝ) (n : ℤ), (x - round x) * (x - round x) ≤ (x - n) * (x - n) := by
    intro x n
    have h := sq_le_sq.2 (round_le x n)
    rwa [sq, sq] at h
  rw [h, h]
  refine Real.sqrt_le_sqrt ?_
  rw [GaussianInt.toComplex_def]
  simpa using add_le_add (hr z.re u.re) (hr z.im u.im)

/-- The dyadic size of a real number which is at least one. -/
private theorem exists_dyadic (x : ℝ) (hx : 1 ≤ x) :
    ∃ i : ℕ, (2 : ℝ) ^ ((i : ℤ) - 1) < x ∧ x ≤ 2 ^ i ∧ ∀ n : ℕ, x ≤ 2 ^ n → i ≤ n := by
  have hex : ∃ n : ℕ, x ≤ 2 ^ n :=
    let ⟨n, hn⟩ := pow_unbounded_of_one_lt x (one_lt_two (α := ℝ))
    ⟨n, hn.le⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun n hn => Nat.find_min' hex hn⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]
    norm_num
    linarith
  · have := Nat.find_min hex (Nat.sub_lt h one_pos)
    rw [show ((Nat.find hex : ℤ) - 1) = ((Nat.find hex - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    exact not_le.1 this

theorem badScaleWitness_holds : badScaleWitness := by
  intro D j hD hj lam q m hq0 hqj happ hcop hbad
  have hQ1 : 1 ≤ ‖toC q‖ := by
    rw [toC_eq] at hq0 ⊢
    refine one_le_norm fun h => ?_
    rw [h, map_zero, norm_zero] at hq0
    exact lt_irrefl _ hq0
  by_cases hsmall : ‖toC q‖ < 2 ^ j / 2 ^ D
  · obtain ⟨i, hi1, hi2, himin⟩ := exists_dyadic _ hQ1
    have hiD : i ≤ j - D := by
      refine himin _ (hsmall.le.trans ?_)
      rw [pow_sub₀ (2 : ℝ) two_ne_zero (by omega : D ≤ j), div_eq_mul_inv]
    refine ⟨i, j - 1, by omega, by omega, by omega, by omega, q, hi1, hi2, ?_⟩
    have h := distZi_le (lam * (starRingEnd ℂ) (toC q)) (gi m)
    rw [← toC_eq] at h
    refine h.trans (happ.trans (le_of_eq ?_))
    rw [zpow_neg, zpow_natCast]
    have e : (2 : ℝ) ^ j = 2 ^ (j - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [e]
    field_simp
  have hbig : (2 : ℝ) ^ j / 2 ^ D ≤ ‖toC q‖ := not_lt.1 hsmall
  have hnd : ¬ Dioph ((2 : ℝ) ^ (-(4 * (D : ℤ)))) q m := hbad.resolve_left hsmall
  have hQ2 : 2 ≤ ‖toC q‖ := by
    refine le_trans ?_ hbig
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact pow_le_pow_right₀ one_le_two (by omega)
  obtain ⟨a, b, hbez⟩ := hcop
  set v : Fin 2 → ℤ := ofG (star a) with hv
  have hva : star (gi v) = a := by rw [hv, gi_ofG, star_star]
  have hinv : gi m * star (gi v) - 1 = -b * star (gi q) := by
    rw [hva]
    linear_combination hbez
  have hw : ∃ w : Fin 2 → ℤ, 0 < ‖toC w‖ ∧ ‖toC w‖ ≤ ‖toC q‖ ^ ((1 : ℝ) / 6) ∧
      distZi (toC v / toC q * toC w) < (2 : ℝ) ^ (-(4 * (D : ℤ))) * ‖toC w‖ ^ (-(2 : ℝ)) := by
    by_contra h
    refine hnd ⟨v, ⟨-b, hinv⟩, fun w h1 h2 => ?_⟩
    by_contra h3
    exact h ⟨w, h1, h2, not_le.1 h3⟩
  obtain ⟨w, hw0, hwq, hdist⟩ := hw
  have hW1 : 1 ≤ ‖toC w‖ := by
    rw [toC_eq] at hw0 ⊢
    refine one_le_norm fun h => ?_
    rw [h, map_zero, norm_zero] at hw0
    exact lt_irrefl _ hw0
  have hqC : toC q ≠ 0 := norm_pos_iff.1 hq0
  set z := toC v / toC q * toC w with hz
  set p : GaussianInt := ⟨round z.re, round z.im⟩ with hp
  have hpz : distZi z = ‖z - GaussianInt.toComplex p‖ := by
    unfold distZi
    rw [GaussianInt.toComplex_def]
  set s : GaussianInt := gi v * gi w - p * gi q with hs
  have hqG : GaussianInt.toComplex (gi q) ≠ 0 := by rwa [← toC_eq]
  have hsC : GaussianInt.toComplex s = toC q * (z - GaussianInt.toComplex p) := by
    rw [hz, hs, map_sub, map_mul, map_mul, toC_eq q, toC_eq v, toC_eq w]
    field_simp
  have hsnorm : ‖GaussianInt.toComplex s‖ = ‖toC q‖ * distZi z := by
    rw [hsC, norm_mul, hpz]
  have hs0 : s ≠ 0 := by
    intro h0
    have hvw : gi v * gi w = p * gi q := sub_eq_zero.1 (hs ▸ h0)
    have hstar : star (gi m) * gi v - 1 = star (-b) * gi q := by
      have h := congrArg star hinv
      simpa [star_sub, star_mul', mul_comm] using h
    have hdvd : gi w = gi q * (star (gi m) * p - star (-b) * gi w) := by
      linear_combination (-(gi w)) * hstar + (star (gi m)) * hvw
    have hn := congrArg (fun x => ‖GaussianInt.toComplex x‖) hdvd
    simp only [map_mul, norm_mul] at hn
    rw [← toC_eq, ← toC_eq] at hn
    have hne : star (gi m) * p - star (-b) * gi w ≠ 0 := by
      intro h
      rw [h, map_zero, norm_zero, mul_zero] at hn
      linarith
    have hle : ‖toC q‖ ≤ ‖toC w‖ := by
      rw [hn]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_norm hne)
    have hlt : ‖toC q‖ ^ ((1 : ℝ) / 6) < ‖toC q‖ := by
      have h := Real.rpow_lt_rpow_of_exponent_lt (x := ‖toC q‖) (by linarith)
        (by norm_num : (1 : ℝ) / 6 < 1)
      rwa [Real.rpow_one] at h
    linarith
  obtain ⟨i, hi1, hi2, himin⟩ := exists_dyadic _ (one_le_norm hs0)
  obtain ⟨k, hk1, hk2, -⟩ := exists_dyadic _ hW1
  have hc0 : (2 : ℝ) ^ (-(4 * (D : ℤ))) = ((2 : ℝ) ^ (4 * D))⁻¹ := by
    rw [zpow_neg, ← zpow_natCast]
    push_cast
    rfl
  have hW2 : ‖toC w‖ ^ (-(2 : ℝ)) = (‖toC w‖ ^ 2)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  rw [hc0, hW2] at hdist
  have hkW : (2 : ℝ) ^ (2 * k) ≤ 4 * ‖toC w‖ ^ 2 := by
    have h : (2 : ℝ) ^ k ≤ 2 * ‖toC w‖ := by
      rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one] at hk1
      linarith
    calc (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ (2 * ‖toC w‖) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      _ = 4 * ‖toC w‖ ^ 2 := by ring
  have hslt : ‖GaussianInt.toComplex s‖ * 2 ^ (4 * D + 2 * k) < 2 ^ (j + 3) := by
    have h1 : ‖GaussianInt.toComplex s‖ * (2 ^ (4 * D) * ‖toC w‖ ^ 2) < ‖toC q‖ := by
      have hpos : (0 : ℝ) < 2 ^ (4 * D) * ‖toC w‖ ^ 2 := by positivity
      rw [hsnorm]
      have h := mul_lt_mul_of_pos_left hdist hq0
      rw [← mul_inv] at h
      have h' := mul_lt_mul_of_pos_right h hpos
      rwa [mul_assoc ‖toC q‖ (_)⁻¹, inv_mul_cancel₀ hpos.ne', mul_one] at h'
    calc ‖GaussianInt.toComplex s‖ * 2 ^ (4 * D + 2 * k)
        = ‖GaussianInt.toComplex s‖ * 2 ^ (4 * D) * 2 ^ (2 * k) := by rw [pow_add]; ring
      _ ≤ ‖GaussianInt.toComplex s‖ * 2 ^ (4 * D) * (4 * ‖toC w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hkW (by positivity)
      _ = 4 * (‖GaussianInt.toComplex s‖ * (2 ^ (4 * D) * ‖toC w‖ ^ 2)) := by ring
      _ < 4 * ‖toC q‖ := by linarith
      _ ≤ 4 * 2 ^ (j + 1) := by linarith
      _ = 2 ^ (j + 3) := by rw [pow_add, pow_add]; ring
  have hexp : 4 * D + 2 * k < j + 3 := by
    have h : (2 : ℝ) ^ (4 * D + 2 * k) < 2 ^ (j + 3) :=
      lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) (one_le_norm hs0)) hslt
    exact (pow_lt_pow_iff_right₀ one_lt_two).1 h
  have hiexp : i ≤ j + 3 - (4 * D + 2 * k) := by
    refine himin _ ?_
    rw [pow_sub₀ (2 : ℝ) two_ne_zero hexp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hslt.le
  have hsG : gi (ofG s) = s := gi_ofG _
  have hsnC : ‖toC (ofG s)‖ = ‖GaussianInt.toComplex s‖ := by rw [toC_eq, hsG]
  refine ⟨i, j - D - k - 2, by omega, by omega, by omega, by omega, ofG s, ?_, ?_, ?_⟩
  · rwa [hsnC]
  · rwa [hsnC]
  set u : GaussianInt := -b * star (gi w) - gi m * star p with hu
  have hms : gi m * star s = star (gi w) + star (gi q) * u := by
    have e : star s = star (gi v) * star (gi w) - star p * star (gi q) := by
      rw [hs, star_sub, star_mul', star_mul']
    rw [e, hu]
    linear_combination (star (gi w)) * hinv
  have hsbar : (starRingEnd ℂ) (toC (ofG s)) = GaussianInt.toComplex (star s) := by
    rw [toC_eq, hsG, GaussianInt.toComplex_star]
  have hqbar : GaussianInt.toComplex (star (gi q)) = (starRingEnd ℂ) (toC q) := by
    rw [toC_eq, GaussianInt.toComplex_star]
  have hqbar0 : (starRingEnd ℂ) (toC q) ≠ 0 := (map_ne_zero _).2 hqC
  have hid : lam * (starRingEnd ℂ) (toC (ofG s)) - GaussianInt.toComplex u
      = (GaussianInt.toComplex (star s) * (lam * (starRingEnd ℂ) (toC q) - toC m)
          + GaussianInt.toComplex (star (gi w))) / (starRingEnd ℂ) (toC q) := by
    have h := congrArg GaussianInt.toComplex hms
    rw [map_mul, map_add, map_mul, hqbar, ← toC_eq] at h
    rw [hsbar, eq_div_iff hqbar0]
    linear_combination h
  have hnum : ‖GaussianInt.toComplex (star s) * (lam * (starRingEnd ℂ) (toC q) - toC m)
      + GaussianInt.toComplex (star (gi w))‖ ≤ 2 * ‖toC w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, GaussianInt.toComplex_star, GaussianInt.toComplex_star, Complex.norm_conj,
      Complex.norm_conj, ← toC_eq]
    have h1 : ‖GaussianInt.toComplex s‖ * ‖lam * (starRingEnd ℂ) (toC q) - toC m‖ ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left happ (norm_nonneg _)).trans ?_
      rw [mul_div_assoc', div_le_one (by positivity)]
      have h16 : (16 : ℝ) ≤ 2 ^ (4 * D + 2 * k) :=
        le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ 4) (pow_le_pow_right₀ one_le_two (by omega))
      have h2 := mul_le_mul_of_nonneg_left h16 (norm_nonneg (GaussianInt.toComplex s))
      have h3 : (2 : ℝ) ^ (j + 3) = 8 * 2 ^ j := by rw [pow_add]; ring
      have h4 : (0 : ℝ) < 2 ^ j := by positivity
      nlinarith
    linarith
  refine (distZi_le _ u).trans ?_
  rw [hid, norm_div, Complex.norm_conj, div_le_iff₀ hq0, zpow_neg, zpow_natCast]
  refine hnum.trans ?_
  rw [le_inv_mul_iff₀ (by positivity)]
  have h1 : (2 : ℝ) ^ (j - D - k - 2) * (2 * 2 ^ k) * 2 ^ D * 2 = 2 ^ j := by
    have e : j = (j - D - k - 2) + 1 + k + D + 1 := by omega
    conv_rhs => rw [e]
    simp only [pow_add, pow_one]
    ring
  have h2 : (2 : ℝ) ^ j ≤ ‖toC q‖ * 2 ^ D := (div_le_iff₀ (by positivity)).1 hbig
  have h3 : (2 : ℝ) ^ (j - D - k - 2) * (2 * ‖toC w‖) ≤ 2 ^ (j - D - k - 2) * (2 * 2 ^ k) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine h3.trans ?_
  have h4 : (0 : ℝ) < 2 ^ D := by positivity
  have h5 : (2 : ℝ) ^ (j - D - k - 2) * (2 * 2 ^ k) * 2 ^ D ≤ ‖toC q‖ * 2 ^ D := by
    have h6 : (0 : ℝ) ≤ 2 ^ (j - D - k - 2) * (2 * 2 ^ k) * 2 ^ D := by positivity
    linarith
  exact le_of_mul_le_mul_right h5 h4

end FinalRotors

#print axioms FinalRotors.badScaleWitness_holds
