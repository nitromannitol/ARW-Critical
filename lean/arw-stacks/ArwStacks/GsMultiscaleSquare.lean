/-
For a periodic function with Laplacian bounded by one, the mean square distances to quadratic
polynomials on the subcubes of one scale, divided by the fourth power of their side, sum over the
scales to at most a constant times the volume.
-/
import ArwStacks.GoodScaleCut

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwStacks

open GoodScaleCut

variable {d : ℕ}

private lemma mem_subcube (n j : ℕ) (k x : Site d) :
    x ∈ subcube n j k ↔ ∀ t, ((2 ^ (n - j) : ℕ) : ℤ) * k t ≤ x t ∧
      x t < ((2 ^ (n - j) : ℕ) : ℤ) * k t + ((2 ^ (n - j) : ℕ) : ℤ) := by
  unfold subcube ArwDensity.shift
  rw [Finset.mem_map_equiv]
  simp only [ArwDensity.cube, Fintype.mem_piFinset, Finset.mem_Ico, Equiv.addRight_symm,
    Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply]
  exact forall_congr' fun t => by constructor <;> intro h <;> constructor <;> omega

/-- The sum over all subcubes of one scale of a nonnegative function is at most its sum over any
cube which contains the big cube. -/
private lemma sum_subcubes_le {n j L : ℕ} (hj : j ≤ n) (hL : 2 ^ n ≤ L) (f : Site d → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ k ∈ cube d (2 ^ j), ∑ x ∈ subcube n j k, f x ≤ ∑ x ∈ cube d L, f x := by
  set M : ℤ := ((2 ^ (n - j) : ℕ) : ℤ) with hM
  have hM0 : 0 < M := by positivity
  have hdis : (↑(cube d (2 ^ j)) : Set (Site d)).PairwiseDisjoint (subcube n j) := by
    intro k _ k' _ hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne (funext fun t => ?_)
    have h := (mem_subcube n j k x).1 hx t
    have h' := (mem_subcube n j k' x).1 hx' t
    rw [← hM] at h h'
    have h1 : k t < k' t + 1 :=
      lt_of_mul_lt_mul_left (a := M) (by rw [mul_add, mul_one]; omega) hM0.le
    have h2 : k' t < k t + 1 :=
      lt_of_mul_lt_mul_left (a := M) (by rw [mul_add, mul_one]; omega) hM0.le
    omega
  rw [← Finset.sum_biUnion hdis]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 fun k hk x hx => ?_)
    fun x _ _ => hf x
  simp only [ArwDensity.cube, Fintype.mem_piFinset, Finset.mem_Ico] at hk ⊢
  intro t
  have h := (mem_subcube n j k x).1 hx t
  rw [← hM] at h
  have hprod : M * ((2 ^ j : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by
    rw [hM, ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hj]
  have h0 : 0 ≤ M * k t := mul_nonneg hM0.le (hk t).1
  have h1 : M * (k t + 1) ≤ M * ((2 ^ j : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt (hk t).2) hM0.le
  rw [mul_add, mul_one, hprod] at h1
  have h2 : ((2 ^ n : ℕ) : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  omega

/-- The scales `j < n - 2` have distinct exponents `n - j`. -/
private lemma sum_scales_le (n : ℕ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ j ∈ Finset.range (n - 2), a (n - j) ≤ ∑ i ∈ Finset.range (n + 1), a i := by
  rw [← Finset.sum_image (f := a) (g := fun j => n - j) (s := Finset.range (n - 2))
    fun x hx y hy h => by
      simp only [Finset.coe_range, Set.mem_Iio] at hx hy
      have h' : n - x = n - y := h
      omega]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.2 fun j _ => Finset.mem_range.2 (by omega)) fun i _ _ => ha i

theorem MultiscaleSquare_of : ThirdDiffPoincare → LowHighSplit → MultiscaleSquare := by
  intro hPoin hSplit d hd
  obtain ⟨C1, hC1, H1⟩ := hPoin d hd
  obtain ⟨C2, hC2, H2⟩ := hSplit d hd
  refine ⟨(2 + 2 * C1) * C2 * 4 ^ d, by positivity, fun n F hper hlap => ?_⟩
  set L : ℕ := 2 * (2 ^ n + 1) with hLdef
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hnL : 2 ^ n ≤ L := by omega
  obtain ⟨lo, hi, hsum, hbound⟩ := H2 L (by omega) F hper
  have hq := fun (j : ℕ) (k : Site d) => H1 (2 ^ (n - j)) Nat.one_le_two_pow
    (fun i => ((2 ^ (n - j) : ℕ) : ℤ) * k i) (lo (n - j))
  choose p hdeg hp using hq
  refine ⟨p, hdeg, ?_⟩
  set H : ℕ → ℝ := fun i => ∑ x ∈ cube d L, hi i x ^ 2 with hH
  set T : ℕ → ℝ := fun i => thirdEnergyT L (lo i) with hT
  have hH0 : ∀ i, 0 ≤ H i := fun i => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hT0 : ∀ i, 0 ≤ T i := fun i => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  set a : ℕ → ℝ := fun i => H i / ((2 : ℝ) ^ i) ^ 4 + ((2 : ℝ) ^ i) ^ 2 * T i with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i =>
    add_nonneg (div_nonneg (hH0 i) (by positivity)) (mul_nonneg (by positivity) (hT0 i))
  have hscale : ∀ j ∈ Finset.range (n - 2),
      (∑ k ∈ cube d (2 ^ j), ∑ x ∈ subcube n j k, (F x - peval (p j k) x) ^ 2) /
        ((2 ^ (n - j) : ℕ) : ℝ) ^ 4 ≤ (2 + 2 * C1) * a (n - j) := by
    intro j hj
    have hjn : j ≤ n := by
      have := Finset.mem_range.1 hj
      omega
    set M : ℝ := (2 : ℝ) ^ (n - j) with hM
    have hM0 : 0 < M := by positivity
    have hcast : ((2 ^ (n - j) : ℕ) : ℝ) = M := by rw [hM, Nat.cast_pow, Nat.cast_ofNat]
    have hcube : ∀ k : Site d, ∑ x ∈ subcube n j k, (F x - peval (p j k) x) ^ 2
        ≤ 2 * (∑ x ∈ subcube n j k, hi (n - j) x ^ 2)
          + 2 * (C1 * M ^ 6 * thirdEnergy (subcube n j k) (lo (n - j))) := by
      intro k
      have h1 := hp j k
      rw [hcast] at h1
      refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 zero_le_two))
      unfold subcube
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hF : F x = lo (n - j) x + hi (n - j) x := by rw [← Pi.add_apply, hsum]
      rw [hF]
      nlinarith [sq_nonneg (hi (n - j) x - (lo (n - j) x - peval (p j k) x))]
    have hhi : ∑ k ∈ cube d (2 ^ j), ∑ x ∈ subcube n j k, hi (n - j) x ^ 2 ≤ H (n - j) :=
      sum_subcubes_le hjn hnL _ fun x => sq_nonneg _
    have hlo : ∑ k ∈ cube d (2 ^ j), thirdEnergy (subcube n j k) (lo (n - j)) ≤ T (n - j) := by
      unfold thirdEnergy
      simp only [hT, thirdEnergyT]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun c _ => ?_
      refine le_trans (Finset.sum_le_sum fun k _ => ?_)
        (sum_subcubes_le hjn hnL _ fun x => sq_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun x _ _ => sq_nonneg _
    have htot : ∑ k ∈ cube d (2 ^ j), ∑ x ∈ subcube n j k, (F x - peval (p j k) x) ^ 2
        ≤ 2 * H (n - j) + 2 * C1 * M ^ 6 * T (n - j) := by
      refine (Finset.sum_le_sum fun k _ => hcube k).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 2 * C1 * M ^ 6 by positivity)
      linarith
    rw [hcast, div_le_iff₀ (by positivity)]
    refine htot.trans ?_
    have hexp : (2 + 2 * C1) * a (n - j) * M ^ 4
        = (2 + 2 * C1) * H (n - j) + (2 + 2 * C1) * M ^ 6 * T (n - j) := by
      simp only [ha, ← hM]
      field_simp
    rw [hexp]
    have h1 := mul_nonneg hC1.le (hH0 (n - j))
    have h2 := mul_nonneg (pow_nonneg hM0.le 6) (hT0 (n - j))
    nlinarith
  have hlapsum : ∑ x ∈ cube d L, lap F x ^ 2 ≤ (L : ℝ) ^ d := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => ?_).trans_eq ?_
    · exact (sq_le_one_iff_abs_le_one _).2 (hlap x)
    · simp [ArwDensity.cube, Fintype.card_piFinset]
  have hL4 : (L : ℝ) ^ d ≤ 4 ^ d * ((2 ^ n : ℕ) : ℝ) ^ d := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
    exact_mod_cast (show L ≤ 4 * 2 ^ n by omega)
  calc _ ≤ ∑ j ∈ Finset.range (n - 2), (2 + 2 * C1) * a (n - j) := Finset.sum_le_sum hscale
    _ = (2 + 2 * C1) * ∑ j ∈ Finset.range (n - 2), a (n - j) := by rw [Finset.mul_sum]
    _ ≤ (2 + 2 * C1) * (C2 * (4 ^ d * ((2 ^ n : ℕ) : ℝ) ^ d)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (sum_scales_le n a ha0).trans ((hbound (n + 1)).trans
        (mul_le_mul_of_nonneg_left (hlapsum.trans hL4) hC2.le))
    _ = _ := by ring

end ArwStacks
