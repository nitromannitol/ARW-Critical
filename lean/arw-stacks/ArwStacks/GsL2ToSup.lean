/-
From mean square to supremum: a function with Laplacian bounded by one which is close to a
quadratic polynomial in mean square on a cube is close to it uniformly on the inner half.
-/
import ArwStacks.GoodScaleCut
import ArwStacks.PotentialNetCut

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwStacks

open GoodScaleCut

private lemma exists_poly {d : ℕ} {p : Site d → ℝ} (hp : PotentialNetCut.IsQuad p) :
    ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ 2 ∧ ∀ y, peval P y = p y := by
  obtain ⟨a, b, q, h⟩ := hp
  refine ⟨MvPolynomial.C a + ∑ k, MvPolynomial.C (b k) * MvPolynomial.X k
    + ∑ k, ∑ l, MvPolynomial.C (q k l) * (MvPolynomial.X k * MvPolynomial.X l), ?_, fun y => ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)) ?_)
    · refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      omega
    · refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
      refine MvPolynomial.totalDegree_finsetSum_le fun l _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine le_trans (Nat.add_le_add_left (MvPolynomial.totalDegree_mul _ _) _) ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  · rw [h]
    simp [peval]

private lemma mem_box {d m : ℕ} {a y : Site d} (h : ∀ k, a k ≤ y k ∧ y k < a k + m) :
    y ∈ ArwDensity.shift d a (cube d m) := by
  unfold ArwDensity.shift
  rw [Finset.mem_map_equiv]
  refine Fintype.mem_piFinset.2 fun k => ?_
  have := h k
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply,
    Finset.mem_Ico]
  omega

private lemma of_mem_box {d m : ℕ} {a y : Site d} (h : y ∈ ArwDensity.shift d a (cube d m))
    (k : Fin d) : a k ≤ y k ∧ y k < a k + m := by
  unfold ArwDensity.shift at h
  rw [Finset.mem_map_equiv] at h
  have h := Fintype.mem_piFinset.1 h k
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply,
    Finset.mem_Ico] at h
  omega

private lemma card_box (d m : ℕ) (a : Site d) : (ArwDensity.shift d a (cube d m)).card = m ^ d := by
  unfold ArwDensity.shift
  rw [Finset.card_map]
  simp [cube, Fintype.card_piFinset]

theorem L2ToSup_of : NetThird → NetTaylor → QuadSupL2 → L2ToSup := by
  intro hThird hTaylor hQuad d hd τ hτ A _
  obtain ⟨C3, hC3, hthird⟩ := hThird d hd
  obtain ⟨C4, hC4, htaylor⟩ := hTaylor d
  obtain ⟨C5, hC5, hquad⟩ := hQuad d hd
  set K : ℝ := C3 + 216 * C4 * C3 with hK
  have hK0 : 0 < K := by positivity
  set η : ℝ := min (1 / 48) (τ / (8 * (C5 + 1) * (K + 1))) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη48 : η ≤ 1 / 48 := min_le_left _ _
  have hKη : K * η ^ 2 ≤ τ / (8 * (C5 + 1)) := by
    have h1 : η * (8 * (C5 + 1) * (K + 1)) ≤ τ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : η ^ 2 ≤ η := by
      rw [sq]
      exact mul_le_of_le_one_left hη0.le (hη48.trans (by norm_num))
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right zero_le_one : K ≤ K + 1) h2 (sq_nonneg _)
        (by positivity)) (by positivity)) (le_of_eq_of_le ?_ h1)
    ring
  set κ : ℝ := τ ^ 2 * η ^ d / (32 * C5 * 2 ^ d) with hκ
  refine ⟨κ, by positivity, ⌈2 / η⌉₊ + 1, by omega,
    fun R M hM _ F hlap hF x0 q hq hL2 x hx => ?_⟩
  -- the scale
  have hηM : 2 ≤ η * M := by
    have h1 : 2 / η ≤ (M : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (Nat.le_succ _).trans hM
    rw [div_le_iff₀ hη0] at h1
    linarith
  set s : ℕ := ⌊η * M⌋₊ with hs
  have hsle : (s : ℝ) ≤ η * M := Nat.floor_le (by positivity)
  have hsge : η * M / 2 ≤ s := by
    have := Nat.lt_floor_add_one (η * M)
    rw [← hs] at this
    linarith
  have hs1 : 1 ≤ s := Nat.le_floor (by push_cast; linarith)
  have hM0 : (0 : ℝ) < M := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    rcases this.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hηM
      linarith
  have hs48 : 48 * s ≤ M := by
    have h1 : η * M ≤ 1 / 48 * M := mul_le_mul_of_nonneg_right hη48 hM0.le
    have h2 : 48 * (s : ℝ) ≤ M := by linarith
    exact_mod_cast h2
  -- the small cube at `x`
  obtain ⟨hxbox, hxin⟩ := hx
  have hsub : ArwDensity.shift d x (cube d (6 * s)) ⊆ ArwDensity.shift d x0 (cube d M) := by
    intro y hy
    refine mem_box fun k => ?_
    have h1 := of_mem_box hy k
    have h2 := of_mem_box hxbox k
    have h3 := hxin k
    have h4 := le_abs_self (2 * (x k - x0 k) - ((M : ℤ) - 1))
    push_cast at h1
    omega
  -- the quadratic approximation of `F` there
  have hFL : ∀ y, |F y| ≤ (((⌈A⌉₊ + 1) * R : ℕ) : ℝ) ^ 2 := by
    intro y
    refine (hF y).trans ?_
    push_cast
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ((Nat.le_ceil A).trans ?_) (sq_nonneg _)
    have : (0 : ℝ) ≤ (⌈A⌉₊ : ℝ) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨G, hG, hG3⟩ := hthird F _ hFL hlap s hs1 x
  obtain ⟨p, hp, hGp⟩ := htaylor G x (6 * s) (C3 / s) (by omega) (by positivity) hG3
  obtain ⟨P, hP, hPp⟩ := exists_poly hp
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  have hFp : ∀ y ∈ PotentialNetCut.closedCube x (6 * s), |F y - p y| ≤ K * (s : ℝ) ^ 2 := by
    intro y hy
    have h1 := hG y hy
    have h2 := hGp y hy
    have h3 : C4 * (C3 / s) * ((6 * s : ℕ) : ℝ) ^ 3 = 216 * C4 * C3 * (s : ℝ) ^ 2 := by
      push_cast
      field_simp
      ring
    rw [h3] at h2
    refine (abs_sub_le (F y) (G y) (p y)).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [hK]
    ring
  have hclosed : ∀ y ∈ ArwDensity.shift d x (cube d (6 * s)),
      y ∈ PotentialNetCut.closedCube x (6 * s) := fun y hy k => by
    have := of_mem_box hy k
    omega
  have hxs : x ∈ ArwDensity.shift d x (cube d (6 * s)) := mem_box fun k => by
    push_cast
    omega
  -- the difference of the two polynomials
  set N : ℝ := ((6 * s : ℕ) : ℝ) ^ d with hN
  have hN0 : 0 < N := pow_pos (by exact_mod_cast (show 0 < 6 * s by omega)) d
  have hsum : ∑ y ∈ ArwDensity.shift d x (cube d (6 * s)), peval (P - q) y ^ 2
      ≤ N * (2 * (K * (s : ℝ) ^ 2) ^ 2) + 2 * (κ * (M : ℝ) ^ (d + 4)) := by
    have h1 : ∀ y ∈ ArwDensity.shift d x (cube d (6 * s)),
        peval (P - q) y ^ 2 ≤ 2 * (K * (s : ℝ) ^ 2) ^ 2 + 2 * (F y - peval q y) ^ 2 := by
      intro y hy
      have h2 : peval (P - q) y = (F y - peval q y) - (F y - p y) := by
        rw [← hPp]
        simp only [peval, map_sub]
        ring
      have h3 : (F y - p y) ^ 2 ≤ (K * (s : ℝ) ^ 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hFp y (hclosed y hy)) 2
      rw [h2]
      nlinarith [sq_nonneg ((F y - peval q y) + (F y - p y))]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, card_box, nsmul_eq_mul, ← Finset.mul_sum,
      Nat.cast_pow]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans hL2
  have hdeg : (P - q).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le hP hq)
  have hsup := hquad (6 * s) (by omega) x (P - q) hdeg x hxs
  rw [← hN] at hsup
  have hκN : κ * (M : ℝ) ^ d ≤ τ ^ 2 / (32 * C5) * N := by
    have h1 : η * M ≤ 2 * ((6 * s : ℕ) : ℝ) := by
      push_cast
      linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 d
    rw [mul_pow, mul_pow, ← hN] at h2
    have h3 : κ * (M : ℝ) ^ d = τ ^ 2 / (32 * C5) * ((η ^ d * (M : ℝ) ^ d) / 2 ^ d) := by
      rw [hκ]
      field_simp
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity), mul_comm N]
    exact h2
  have hdiff : peval (P - q) x ^ 2 ≤ (τ / 2 * (M : ℝ) ^ 2) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hN0
    refine hsup.trans ((mul_le_mul_of_nonneg_left hsum hC5.le).trans ?_)
    have h1 : K * (s : ℝ) ^ 2 ≤ τ / (8 * (C5 + 1)) * (M : ℝ) ^ 2 := by
      have h2 := pow_le_pow_left₀ hsR.le hsle 2
      rw [mul_pow] at h2
      refine (mul_le_mul_of_nonneg_left h2 hK0.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hKη (sq_nonneg _)
    have h3 : C5 * (2 * (K * (s : ℝ) ^ 2) ^ 2) ≤ τ ^ 2 / 16 * (M : ℝ) ^ 4 := by
      have h4 := pow_le_pow_left₀ (by positivity) h1 2
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 zero_le_two) hC5.le).trans ?_
      have h5 : C5 * (2 * (τ / (8 * (C5 + 1)) * (M : ℝ) ^ 2) ^ 2)
          = τ ^ 2 * (M : ℝ) ^ 4 / 32 * (C5 / (C5 + 1) ^ 2) := by
        field_simp
        ring
      have h6 : C5 / (C5 + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      rw [h5]
      refine (mul_le_of_le_one_right (by positivity) h6).trans ?_
      have : 0 ≤ τ ^ 2 * (M : ℝ) ^ 4 := by positivity
      linarith
    have h7 : C5 * (2 * (κ * (M : ℝ) ^ (d + 4))) ≤ N * (τ ^ 2 / 16 * (M : ℝ) ^ 4) := by
      have h8 := mul_le_mul_of_nonneg_left hκN
        (show (0 : ℝ) ≤ 2 * C5 * (M : ℝ) ^ 4 by positivity)
      have h9 : 2 * C5 * (M : ℝ) ^ 4 * (τ ^ 2 / (32 * C5) * N)
          = N * (τ ^ 2 / 16 * (M : ℝ) ^ 4) := by
        field_simp
        ring
      rw [h9] at h8
      refine le_of_eq_of_le ?_ h8
      rw [pow_add]
      ring
    have h10 := mul_le_mul_of_nonneg_left h3 hN0.le
    have h11 : N * (τ / 2 * (M : ℝ) ^ 2) ^ 2
        = N * (τ ^ 2 / 16 * (M : ℝ) ^ 4) + N * (τ ^ 2 / 16 * (M : ℝ) ^ 4)
          + N * (τ ^ 2 / 8 * (M : ℝ) ^ 4) := by ring
    have h12 : 0 ≤ N * (τ ^ 2 / 8 * (M : ℝ) ^ 4) := by positivity
    rw [mul_add, show C5 * (N * (2 * (K * (s : ℝ) ^ 2) ^ 2))
      = N * (C5 * (2 * (K * (s : ℝ) ^ 2) ^ 2)) by ring]
    linarith
  have hdiff' : |peval (P - q) x| ≤ τ / 2 * (M : ℝ) ^ 2 :=
    abs_le_of_sq_le_sq hdiff (by positivity)
  have hKs : K * (s : ℝ) ^ 2 ≤ τ / 2 * (M : ℝ) ^ 2 := by
    have h2 := pow_le_pow_left₀ hsR.le hsle 2
    rw [mul_pow] at h2
    refine (mul_le_mul_of_nonneg_left h2 hK0.le).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (hKη.trans ?_) (sq_nonneg _)
    exact div_le_div_of_nonneg_left hτ.le two_pos (by linarith)
  have hfin : F x - peval q x = (F x - p x) + peval (P - q) x := by
    rw [← hPp]
    simp only [peval, map_sub]
    ring
  rw [hfin]
  refine (abs_add_le _ _).trans ((add_le_add (hFp x (hclosed x hxs)) hdiff').trans ?_)
  linarith

end ArwStacks
