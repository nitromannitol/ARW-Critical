import StoredChipsGroups.Claims

/-!
The mean (`MeanOfProduct`). Heights are bounded, so concentration of the average height gives the
limit of its mean. Under the product law the mean number of chips for each site is `q` times the
mean height of the cyclic rule plus the mean `(q - 1) / 2` of a uniform remainder.
-/

namespace StoredChips.Groups

variable {d : ℕ}

/-! ### The limit of the mean -/

/-- The average height lies between `0` and the largest height. -/
private lemma average_mem {R : Rule} {V : Finset (Site d)} (y : Heights R V) :
    0 ≤ StoredChips.average y ∧ StoredChips.average y ≤ (R.B : ℝ) := by
  unfold StoredChips.average
  refine ⟨by positivity, div_le_of_le_mul₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_⟩
  calc ∑ i, ((y i : ℕ) : ℝ) ≤ ∑ _i : V, (R.B : ℝ) :=
        Finset.sum_le_sum fun i _ => by exact_mod_cast Nat.lt_succ_iff.1 (y i).isLt
    _ = (R.B : ℝ) * (V.card : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]

/-- The mean of the average height is near `ρ` if the average height is, up to a small
probability. -/
private lemma mean_near {R : Rule} {V : Finset (Site d)} (p : Heights R V → ℝ)
    (h0 : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1) (ρ ε : ℝ) (hε : 0 ≤ ε) :
    |mean p StoredChips.average - ρ|
      ≤ ε + ((R.B : ℝ) + |ρ|) * prob p {y | ε < |StoredChips.average y - ρ|} := by
  have e1 : mean p StoredChips.average - ρ = ∑ y, p y * (StoredChips.average y - ρ) := by
    simp only [mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  have e2 : ε + ((R.B : ℝ) + |ρ|) * prob p {y | ε < |StoredChips.average y - ρ|}
      = ∑ y, (p y * ε + ((R.B : ℝ) + |ρ|)
        * Set.indicator {y | ε < |StoredChips.average y - ρ|} p y) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul, ← Finset.mul_sum, prob]
  rw [e1, e2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (h0 y)]
  by_cases hy : ε < |StoredChips.average y - ρ|
  · rw [Set.indicator_of_mem (show y ∈ {y | ε < |StoredChips.average y - ρ|} from hy)]
    obtain ⟨h2, h3⟩ := average_mem y
    have hB : (0 : ℝ) ≤ R.B := Nat.cast_nonneg _
    have h4 : |StoredChips.average y - ρ| ≤ (R.B : ℝ) + |ρ| :=
      abs_le.2 ⟨by linarith [le_abs_self ρ], by linarith [neg_abs_le ρ]⟩
    have h5 := mul_le_mul_of_nonneg_left h4 (h0 y)
    have h6 := mul_nonneg (h0 y) hε
    rw [mul_comm ((R.B : ℝ) + |ρ|)]
    linarith
  · rw [Set.indicator_of_notMem (show y ∉ {y | ε < |StoredChips.average y - ρ|} from hy),
      mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (not_lt.1 hy) (h0 y)

/-- Concentration at `ρ` gives the limit `ρ` of the mean average height on cubes. -/
private lemma mean_limit [NeZero d] (R : Rule) (ρ : ℝ) (hconc : Concentration R d ρ) (δ : ℝ)
    (hδ : 0 < δ) : ∃ M : ℕ, ∀ (z : Site d) (m : ℕ), M ≤ m →
      ∀ p0 : Heights R (cube z m) → ℝ, StoredChips.IsStationary p0 →
        |mean p0 StoredChips.average - ρ| ≤ δ := by
  obtain ⟨C, c, hC, hc, h⟩ := hconc (δ / 2) (half_pos hδ)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (R.B : ℝ) + |ρ| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (K * C / (δ / 2 * c))
  refine ⟨max M 1, fun z m hm p0 hp0 => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmM : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 (le_trans (le_max_left _ _) hm)
  have hx : (m : ℝ) ≤ (m : ℝ) ^ d := le_self_pow₀ (by exact_mod_cast hm1) (NeZero.ne d)
  have h2 : K * C ≤ δ / 2 * (c * (m : ℝ) ^ d) := by
    have h3 : K * C / (δ / 2 * c) ≤ (m : ℝ) ^ d := hM.trans (hmM.trans hx)
    rw [div_le_iff₀ (mul_pos (half_pos hδ) hc)] at h3
    exact h3.trans_eq (by ring)
  have h4 : K * (C * Real.exp (-c * (m : ℝ) ^ d)) ≤ δ / 2 := by
    have h5 : c * (m : ℝ) ^ d ≤ Real.exp (c * (m : ℝ) ^ d) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have h6 : Real.exp (-c * (m : ℝ) ^ d) * Real.exp (c * (m : ℝ) ^ d) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    calc K * (C * Real.exp (-c * (m : ℝ) ^ d))
        = K * C * Real.exp (-c * (m : ℝ) ^ d) := by ring
      _ ≤ δ / 2 * (c * (m : ℝ) ^ d) * Real.exp (-c * (m : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ ≤ δ / 2 * Real.exp (c * (m : ℝ) ^ d) * Real.exp (-c * (m : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (half_pos hδ).le)
            (Real.exp_pos _).le
      _ = δ / 2 * (Real.exp (-c * (m : ℝ) ^ d) * Real.exp (c * (m : ℝ) ^ d)) := by ring
      _ = δ / 2 := by rw [h6, mul_one]
  have h7 := mean_near p0 hp0.1 hp0.2.1 ρ (δ / 2) (half_pos hδ).le
  rw [← hK] at h7
  have h8 := mul_le_mul_of_nonneg_left (h z m hm1 p0 hp0) hK0
  linarith

/-! ### The mean under the product law -/

/-- The sum of all remainders over all vectors of remainders: `x` and `q - 1 - x` are paired. -/
private lemma sum_remainders (q : ℕ) (V : Finset (Site d)) :
    ∑ ξ : V → Fin q, ∑ i, ((ξ i : ℕ) : ℝ)
      = (q : ℝ) ^ V.card * ((V.card : ℝ) * (((q : ℝ) - 1) / 2)) := by
  have hrev : ∑ ξ : V → Fin q, ∑ i, (((ξ i).rev : ℕ) : ℝ)
      = ∑ ξ : V → Fin q, ∑ i, ((ξ i : ℕ) : ℝ) :=
    Equiv.sum_comp (Equiv.piCongrRight fun _ : V => (Fin.revPerm : Equiv.Perm (Fin q)))
      fun ξ : V → Fin q => ∑ i, ((ξ i : ℕ) : ℝ)
  have hadd : ∀ x : Fin q, ((x.rev : ℕ) : ℝ) + ((x : ℕ) : ℝ) = (q : ℝ) - 1 := by
    intro x
    have h := x.isLt
    have h1 : (x.rev : ℕ) + (x : ℕ) + 1 = q := by
      rw [Fin.val_rev]
      omega
    have h2 : ((x.rev : ℕ) : ℝ) + ((x : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast h1
    linarith
  have h2 : ∑ ξ : V → Fin q, ∑ i, (((ξ i).rev : ℕ) : ℝ)
      + ∑ ξ : V → Fin q, ∑ i, ((ξ i : ℕ) : ℝ)
      = (q : ℝ) ^ V.card * ((V.card : ℝ) * ((q : ℝ) - 1)) := by
    simp only [← Finset.sum_add_distrib, hadd, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  rw [hrev] at h2
  have key : ∀ S T : ℝ, S + S = T → S = T / 2 := fun S T h => by linarith
  rw [key _ _ h2]
  ring

/-- The average number of chips of `q η + ξ`. -/
private lemma density_join {q a : ℕ} (ha : 2 ≤ a) {V : Finset (Site d)}
    (η : Heights (cyc a ha) V) (ξ : V → Fin q) :
    density (join ha η ξ)
      = (q : ℝ) * StoredChips.average η + (∑ i, ((ξ i : ℕ) : ℝ)) / (V.card : ℝ) := by
  have h : ∀ i, ((join ha η ξ i : ℕ) : ℝ) = (q : ℝ) * ((η i : ℕ) : ℝ) + ((ξ i : ℕ) : ℝ) := by
    intro i
    change ((q * (η i : ℕ) + (ξ i : ℕ) : ℕ) : ℝ) = _
    rw [Nat.cast_add, Nat.cast_mul]
  simp only [density, chips, StoredChips.average, h, Finset.sum_add_distrib, ← Finset.mul_sum,
    add_div, mul_div_assoc]

/-- The cancellation of the number of remainders and of the number of sites. -/
private lemma cancel (Q n P A r s : ℝ) (hQ : Q ≠ 0) (hn : n ≠ 0) :
    P / Q * (Q * (s * A) + Q * (n * r) / n) = s * (P * A) + P * r := by
  rw [mul_div_assoc Q, mul_div_cancel_left₀ r hn, ← mul_add, div_mul_eq_mul_div,
    mul_left_comm P Q, mul_div_cancel_left₀ _ hQ]
  ring

/-- **MeanOfProduct** from the pairs of heights and remainders. -/
theorem meanOfProduct : HeightsAndRemainders → MeanOfProduct := by
  intro h3b
  refine ⟨fun a ha d _ ρ hconc δ hδ => mean_limit (cyc a ha) ρ hconc δ hδ, ?_⟩
  intro q a ha d hq V hV p0 p h1 hprod
  have hprod' : ∀ (η : Heights (cyc a ha) V) (ξ : V → Fin q),
      p (join ha η ξ) = p0 η / (q : ℝ) ^ V.card := hprod
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hV).ne'
  have hre : mean p density = ∑ z : Heights (cyc a ha) V × (V → Fin q),
      p (join ha z.1 z.2) * density (join ha z.1 z.2) :=
    ((h3b q a ha d hq V).sum_comp fun x => p x * density x).symm
  have hin : ∀ η : Heights (cyc a ha) V,
      ∑ ξ : V → Fin q, p (join ha η ξ) * density (join ha η ξ)
        = (q : ℝ) * (p0 η * StoredChips.average η) + p0 η * (((q : ℝ) - 1) / 2) := by
    intro η
    simp only [hprod', density_join]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, sum_remainders,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      nsmul_eq_mul, Nat.cast_pow]
    exact cancel _ _ _ _ _ _ (pow_ne_zero _ hq0) hn
  rw [hre, Fintype.sum_prod_type]
  simp only [hin]
  change _ = (q : ℝ) * (∑ y, p0 y * StoredChips.average y) + ((q : ℝ) - 1) / 2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]

end StoredChips.Groups
