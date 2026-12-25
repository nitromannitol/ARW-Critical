import StoredChipsGroups.Claims

/-!
The variance under the product law. Every site has `q` times the height of the cyclic rule plus a
uniform remainder. The remainders are independent of each other and of the heights, so all mixed
terms vanish, and each remainder has the variance `(q ^ 2 - 1) / 12`.
-/

namespace StoredChips.Groups

private lemma sum_range_cast (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_cast_sq (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = ((n : ℝ) - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_center (q : ℕ) : ∑ k : Fin q, (((k : ℕ) : ℝ) - ((q : ℝ) - 1) / 2) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) - ((q : ℝ) - 1) / 2),
    Finset.sum_sub_distrib, sum_range_cast, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private lemma sum_center_sq (q : ℕ) :
    ∑ k : Fin q, (((k : ℕ) : ℝ) - ((q : ℝ) - 1) / 2) ^ 2
      = (q : ℝ) * (((q : ℝ) ^ 2 - 1) / 12) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) - ((q : ℝ) - 1) / 2) ^ 2)]
  simp only [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_range_cast_sq, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_range_cast, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- A function of one coordinate, summed over all vectors. -/
private lemma sum_pi_one {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) (i : ι)
    (f : Fin q → ℝ) :
    (∑ x : ι → Fin q, f (x i)) * q = (∑ k, f k) * (q : ℝ) ^ Fintype.card ι := by
  have h : ∑ x : ι → Fin q, f (x i)
      = ∏ v, ∑ k : Fin q, (if v = i then f k else 1) := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun x _ => (Fintype.prod_ite_eq' i (fun v => f (x v))).symm
  rw [h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h1 : ∏ v ∈ Finset.univ.erase i, ∑ k : Fin q, (if v = i then f k else 1)
      = (q : ℝ) ^ (Fintype.card ι - 1) := by
    rw [Finset.prod_congr rfl (g := fun _ => (q : ℝ)), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    intro v hv
    simp [Finset.ne_of_mem_erase hv]
  have h2 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rw [h1]
  simp only [ite_true]
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel h2]

/-- Two different coordinates of functions with sum zero are uncorrelated. -/
private lemma sum_pi_two {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) (i j : ι) (hij : i ≠ j)
    (f : Fin q → ℝ) (hf : ∑ k, f k = 0) : ∑ x : ι → Fin q, f (x i) * f (x j) = 0 := by
  have h : ∑ x : ι → Fin q, f (x i) * f (x j)
      = ∏ v, ∑ k : Fin q, (if v = i then f k else 1) * (if v = j then f k else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq' i (fun v => f (x v)),
      Fintype.prod_ite_eq' j (fun v => f (x v))]
  rw [h]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [hij, hf]

theorem varianceOfProduct : HeightsAndRemainders → VarianceOfProduct := by
  intro h3b q a ha d hq V p0 p hp0 hprod I
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set c : ℝ := ((q : ℝ) - 1) / 2 with hc
  set Z : Fin q → ℝ := fun k => ((k : ℕ) : ℝ) - c with hZ
  set S : (V → Fin q) → ℝ := fun ξ => ∑ i ∈ I, Z (ξ i) with hS
  set K : ℝ := (I.card : ℝ) * (((q : ℝ) ^ 2 - 1) / 12) with hK
  set N : ℝ := (q : ℝ) ^ V.card with hN
  have hN0 : 0 < N := pow_pos hq0 _
  have hcard : ((Finset.univ : Finset (V → Fin q)).card : ℝ) = N := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hN,
      Nat.cast_pow]
  have hZ0 : ∑ k, Z k = 0 := sum_center q
  have hS0 : ∑ ξ, S ξ = 0 := by
    simp only [hS]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := sum_pi_one q i Z
    rw [hZ0, zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_right hq0.ne'
  have hS2 : ∑ ξ, S ξ ^ 2 = K * N := by
    have h1 : ∀ i : V, ∑ ξ : V → Fin q, Z (ξ i) * Z (ξ i) = ((q : ℝ) ^ 2 - 1) / 12 * N := by
      intro i
      have h := sum_pi_one q i (fun k => Z k * Z k)
      have h2 : ∑ k, Z k * Z k = (q : ℝ) * (((q : ℝ) ^ 2 - 1) / 12) := by
        rw [← sum_center_sq q]
        exact Finset.sum_congr rfl fun k _ => (sq _).symm
      rw [h2, Fintype.card_coe, ← hN] at h
      refine mul_right_cancel₀ hq0.ne' (h.trans ?_)
      ring
    have h3 : ∀ i ∈ I, ∑ j ∈ I, ∑ ξ : V → Fin q, Z (ξ i) * Z (ξ j)
        = ((q : ℝ) ^ 2 - 1) / 12 * N := by
      intro i hi
      rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => sum_pi_two q i j hj.symm Z hZ0]
      exact h1 i
    calc ∑ ξ, S ξ ^ 2
        = ∑ ξ : V → Fin q, ∑ i ∈ I, ∑ j ∈ I, Z (ξ i) * Z (ξ j) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          simp only [hS]
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ ξ : V → Fin q, Z (ξ i) * Z (ξ j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = K * N := by
          rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul, hK]
          ring
  -- the sums over the stable configurations
  set e := Equiv.ofBijective _ (h3b q a ha d hq V) with he
  have hsum : ∀ F : Stable q a V → ℝ,
      ∑ y, p y * F y = ∑ η, ∑ ξ, p0 η / N * F (join ha η ξ) := by
    intro F
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun ξ _ => ?_
    simp only [he, Equiv.ofBijective_apply, hprod η ξ, ← hN]
  have hX : ∀ (η : Heights (cyc a ha) V) (ξ : V → Fin q),
      chips I (join ha η ξ) = (q : ℝ) * chips I η + (I.card : ℝ) * c + S ξ := by
    intro η ξ
    have h : ∀ i, (((join ha η ξ i : Fin (q * a)) : ℕ) : ℝ)
        = (q : ℝ) * ((η i : ℕ) : ℝ) + c + Z (ξ i) := by
      intro i
      simp only [join, hZ, Nat.cast_add, Nat.cast_mul]
      ring
    unfold chips
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hmean : mean p (chips I) = (q : ℝ) * mean p0 (chips I) + (I.card : ℝ) * c := by
    have hin : ∀ η : Heights (cyc a ha) V, ∑ ξ : V → Fin q, p0 η / N * chips I (join ha η ξ)
        = (q : ℝ) * (p0 η * chips I η) + (I.card : ℝ) * c * p0 η := by
      intro η
      rw [← Finset.mul_sum]
      simp only [hX]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hS0, add_zero,
        div_mul_eq_mul_div, div_eq_iff hN0.ne']
      ring
    unfold mean
    rw [hsum, Finset.sum_congr rfl fun η _ => hin η, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hp0, mul_one]
  have hin : ∀ η : Heights (cyc a ha) V,
      ∑ ξ : V → Fin q, p0 η / N * (chips I (join ha η ξ) - mean p (chips I)) ^ 2
        = (q : ℝ) ^ 2 * (p0 η * (chips I η - mean p0 (chips I)) ^ 2) + K * p0 η := by
    intro η
    set A : ℝ := (q : ℝ) * (chips I η - mean p0 (chips I)) with hA
    have h : ∀ ξ : V → Fin q, (chips I (join ha η ξ) - mean p (chips I)) ^ 2
        = A ^ 2 + 2 * A * S ξ + S ξ ^ 2 := by
      intro ξ
      rw [hX, hmean, hA]
      ring
    rw [← Finset.mul_sum]
    simp only [h]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
      ← Finset.mul_sum, hS0, hS2, mul_zero, add_zero, hA, div_mul_eq_mul_div,
      div_eq_iff hN0.ne']
    ring
  have hvar : var p (chips I) = (q : ℝ) ^ 2 * var p0 (chips I) + K := by
    unfold var
    rw [hsum, Finset.sum_congr rfl fun η _ => hin η, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hp0, mul_one]
  rw [hvar, hK]
  ring

end StoredChips.Groups
