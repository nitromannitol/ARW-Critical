/-
The theorem from the pieces. Everything here is proved; the pieces are premises.
-/
import HighDim.Pieces
import ArwDensity.DensityConjectureFinal

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

theorem card_cube (d w : ℕ) : (cube d w).card = w ^ d := by
  simp [cube, Fintype.card_piFinset]

theorem cube_nonempty' {d w : ℕ} (hw : 1 ≤ w) : (cube d w).Nonempty := by
  rw [← Finset.card_pos, card_cube]; exact pow_pos hw d

theorem poly_eq_of_nat (p q : Polynomial ℝ)
    (h : ∀ d : ℕ, 1 ≤ d → p.eval (d : ℝ) = q.eval (d : ℝ)) : p = q := by
  refine Polynomial.eq_of_infinite_eval_eq p q
    (Set.Infinite.mono (s := Set.range fun n : ℕ => ((n + 1 : ℕ) : ℝ)) ?_ ?_)
  · rintro _ ⟨n, rfl⟩; exact h _ (by omega)
  · exact Set.infinite_range_of_injective fun a b hab => by simpa using hab

/-- A polynomial of degree at most `n/2` over `(2d)^n`, sorted by powers of `1/(2d)`. -/
theorem eval_sorted (P : Polynomial ℝ) (n N d : ℕ) (hP : 2 * P.natDegree ≤ n) (hn : n ≤ N)
    (hd : 1 ≤ d) :
    P.eval (d : ℝ) / (2 * (d : ℝ)) ^ n =
      ∑ m ∈ Finset.range (N + 1),
        (if m ≤ n ∧ n ≤ 2 * m then P.coeff (n - m) / 2 ^ (n - m) else 0) / (2 * (d : ℝ)) ^ m := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    exact this.ne'
  have h1 : P.eval (d : ℝ) / (2 * (d : ℝ)) ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1), P.coeff k / 2 ^ k / (2 * (d : ℝ)) ^ (n - k) := by
    rw [Polynomial.eval_eq_sum_range' (n := n / 2 + 1) (by omega), Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by
      have := Finset.mem_range.mp hk; omega
    have : (2 * (d : ℝ)) ^ n = (2 * (d : ℝ)) ^ (n - k) * (2 ^ k * (d : ℝ) ^ k) := by
      rw [← mul_pow, ← pow_add, Nat.sub_add_cancel hk']
    rw [this]
    field_simp
  have h2 : ∑ m ∈ Finset.range (N + 1),
        (if m ≤ n ∧ n ≤ 2 * m then P.coeff (n - m) / 2 ^ (n - m) else 0) / (2 * (d : ℝ)) ^ m
      = ∑ m ∈ (Finset.range (N + 1)).filter (fun m => m ≤ n ∧ n ≤ 2 * m),
          P.coeff (n - m) / 2 ^ (n - m) / (2 * (d : ℝ)) ^ m := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split <;> simp
  rw [h1, h2]
  refine Finset.sum_nbij' (fun k => n - k) (fun m => n - m) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_filter] at hk ⊢
    omega
  · intro m hm
    simp only [Finset.mem_range, Finset.mem_filter] at hm ⊢
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    omega
  · intro k hk
    have hk' : k < n / 2 + 1 := Finset.mem_range.mp hk
    have : n - (n - k) = k := by omega
    simp only [this]

/-- The expansion from the truncation and the polynomials. -/
theorem coeffs_of (hT : TruncMean) (hP : CoeffPoly) :
    ∀ lam : ℝ, 0 < lam → ∃ P : ℕ → Polynomial ℝ,
      (∀ n : ℕ, 2 * (P n).natDegree ≤ n ∧ ∀ d : ℕ, 1 ≤ d →
        Tendsto (fun w => mcoef d lam (cube d w) n / (w : ℝ) ^ d) atTop
          (𝓝 ((P n).eval (d : ℝ) / (2 * (d : ℝ)) ^ n))) ∧
      HasExpansion (fun d => (rhoC d lam : ℝ)) (coeffOf P) := by
  intro lam hlam
  choose P hdeg hlim using fun n => hP lam hlam n
  refine ⟨P, fun n => ⟨hdeg n, hlim n⟩, fun J => ?_⟩
  obtain ⟨C, d0, hC⟩ := hT lam hlam J
  let c : ℕ → ℕ → ℝ := fun n m =>
    if m ≤ n ∧ n ≤ 2 * m then (P n).coeff (n - m) / 2 ^ (n - m) else 0
  let S : ℕ → ℝ := fun m => ∑ n ∈ Finset.range (2 * J + 1), c n m
  have hS : ∀ m ∈ Finset.range (J + 1), S m = coeffOf P m := by
    intro m hm
    have hm' : m ≤ J := by
      have := Finset.mem_range.mp hm; omega
    have h1 : coeffOf P m = ∑ n ∈ Finset.range (2 * m + 1), c n m := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ 2 * m := by
        have := Finset.mem_range.mp hn; omega
      simp [c, hn']
    rw [h1]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_).symm
    have : ¬ n ≤ 2 * m := by
      intro h; exact hn (Finset.mem_range.mpr (by omega))
    simp [c, this]
  refine ⟨C + ∑ m ∈ Finset.Ico (J + 1) (2 * J + 1), |S m|, ?_⟩
  filter_upwards [eventually_ge_atTop (max d0 1)] with d hd
  have hd0 : d0 ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hd
  set x : ℝ := 2 * (d : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    rw [hx]; linarith
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hmain : |(rhoC d lam : ℝ)
      - ∑ n ∈ Finset.range (2 * J + 1), (P n).eval (d : ℝ) / x ^ n| ≤ C / x ^ (J + 1) := by
    have hrho := (density_conjecture_holds d lam hd1 hlam).2.2.1
    have hsum := tendsto_finsetSum (Finset.range (2 * J + 1)) fun n _ => hlim n d hd1
    refine le_of_tendsto (hrho.sub hsum).abs ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have := hC d hd0 (cube d w) (cube_nonempty' hw)
    simpa only [card_cube, Nat.cast_pow] using this
  have hsort : ∑ n ∈ Finset.range (2 * J + 1), (P n).eval (d : ℝ) / x ^ n
      = ∑ m ∈ Finset.range (2 * J + 1), S m / x ^ m := by
    have h1 : ∀ n ∈ Finset.range (2 * J + 1), (P n).eval (d : ℝ) / x ^ n
        = ∑ m ∈ Finset.range (2 * J + 1), c n m / x ^ m := by
      intro n hn
      have hn' : n ≤ 2 * J := by
        have := Finset.mem_range.mp hn; omega
      exact eval_sorted (P n) n (2 * J) d (hdeg n) hn' hd1
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    simp only [S, Finset.sum_div]
  have hsplit : ∑ m ∈ Finset.range (2 * J + 1), S m / x ^ m
      = (∑ m ∈ Finset.range (J + 1), coeffOf P m / x ^ m)
        + ∑ m ∈ Finset.Ico (J + 1) (2 * J + 1), S m / x ^ m := by
    rw [← Finset.sum_range_add_sum_Ico _ (show J + 1 ≤ 2 * J + 1 by omega)]
    congr 1
    exact Finset.sum_congr rfl fun m hm => by rw [hS m hm]
  have htail : |∑ m ∈ Finset.Ico (J + 1) (2 * J + 1), S m / x ^ m|
      ≤ (∑ m ∈ Finset.Ico (J + 1) (2 * J + 1), |S m|) / x ^ (J + 1) := by
    rw [Finset.sum_div]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m hm => ?_)
    have hm' := (Finset.mem_Ico.mp hm).1
    rw [abs_div, abs_of_pos (pow_pos hx0 m)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hx0 _) (pow_le_pow_right₀ hx1 hm')
  rw [hsort, hsplit] at hmain
  rw [add_div]
  calc |(rhoC d lam : ℝ) - ∑ k ∈ Finset.range (J + 1), coeffOf P k / x ^ k|
      = |((rhoC d lam : ℝ) - ((∑ m ∈ Finset.range (J + 1), coeffOf P m / x ^ m)
            + ∑ m ∈ Finset.Ico (J + 1) (2 * J + 1), S m / x ^ m))
          + ∑ m ∈ Finset.Ico (J + 1) (2 * J + 1), S m / x ^ m| := by
        congr 1; ring
    _ ≤ _ := le_trans (abs_add_le _ _) (add_le_add hmain htail)

/-- The coefficients of degrees zero, one and two. -/
theorem low_of (lam : ℝ) (hlam : 0 < lam) (P : ℕ → Polynomial ℝ)
    (hP : ∀ n : ℕ, ∀ d : ℕ, 1 ≤ d →
      Tendsto (fun w => mcoef d lam (cube d w) n / (w : ℝ) ^ d) atTop
        (𝓝 ((P n).eval (d : ℝ) / (2 * (d : ℝ)) ^ n)))
    (hL : LowCoeffs) : CoeffARW lam (coeffOf P) := by
  obtain ⟨e, he⟩ := hL lam hlam
  set s := lam / (1 + lam) with hs
  have hpoly : ∀ (n : ℕ) (Q : Polynomial ℝ), (∀ d : ℕ, 1 ≤ d →
      Tendsto (fun w => mcoef d lam (cube d w) n / (w : ℝ) ^ d) atTop
        (𝓝 (Q.eval (d : ℝ) / (2 * (d : ℝ)) ^ n))) → P n = Q := by
    intro n Q hQ
    refine poly_eq_of_nat _ _ fun d hd => ?_
    have h := tendsto_nhds_unique (hP n d hd) (hQ d hd)
    have : (2 * (d : ℝ)) ^ n ≠ 0 := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    exact (div_left_inj' this).mp h
  have h0 : P 0 = Polynomial.C s :=
    hpoly 0 _ fun d hd => by simpa using (he d hd).1
  have h1 : P 1 = 0 :=
    hpoly 1 _ fun d hd => by simpa using (he d hd).2.1
  have h2 : P 2 = Polynomial.C (2 * s * (1 - s)) * Polynomial.X :=
    hpoly 2 _ fun d hd => by simpa using (he d hd).2.2.1
  have h3 : P 3 = Polynomial.C (-2 * s ^ 2 * (1 - s) ^ 2) * Polynomial.X :=
    hpoly 3 _ fun d hd => by simpa using (he d hd).2.2.2.1
  have h4 : P 4 = Polynomial.C (4 * s * (1 - s) * (2 - s) + 4 * s * (1 - s)) * Polynomial.X ^ 2
      + Polynomial.C (e - 2 * s * (1 - s) * (2 - s) - 4 * s * (1 - s)) * Polynomial.X := by
    refine hpoly 4 _ fun d hd => ?_
    have h := (he d hd).2.2.2.2
    have heq : (Polynomial.C (4 * s * (1 - s) * (2 - s) + 4 * s * (1 - s)) * Polynomial.X ^ 2
        + Polynomial.C (e - 2 * s * (1 - s) * (2 - s) - 4 * s * (1 - s))
          * Polynomial.X).eval (d : ℝ)
        = 2 * s * (1 - s) * (2 - s) * (d * (2 * d - 1)) + 4 * s * (1 - s) * (d * (d - 1))
          + e * d := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [heq]
    exact h
  have c00 : (P 0).coeff 0 = s := by rw [h0, Polynomial.coeff_C_zero]
  have c10 : (P 1).coeff 0 = 0 := by rw [h1, Polynomial.coeff_zero]
  have c20 : (P 2).coeff 0 = 0 := by
    rw [h2, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero]
  have c21 : (P 2).coeff 1 = 2 * s * (1 - s) := by
    rw [h2, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
  have c31 : (P 3).coeff 1 = -2 * s ^ 2 * (1 - s) ^ 2 := by
    rw [h3, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
  have c42 : (P 4).coeff 2 = 4 * s * (1 - s) * (2 - s) + 4 * s * (1 - s) := by
    rw [h4, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X]
    simp
  refine ⟨?_, ?_, ?_⟩
  · simp [coeffOf, c00, ← hs]
  · norm_num [coeffOf, Finset.sum_range_succ, c10, c21, ← hs]
    ring
  · norm_num [coeffOf, Finset.sum_range_succ, c20, c31, c42, ← hs]
    ring

theorem mainCoeffs_of (hT : TruncMean) (hP : CoeffPoly) (hL : LowCoeffs) : MainARWCoeffs := by
  intro lam hlam
  obtain ⟨P, hPP, hexp⟩ := coeffs_of hT hP lam hlam
  exact ⟨P, hPP, low_of lam hlam P (fun n => (hPP n).2) hL, hexp⟩

theorem main_of_coeffs (h : MainARWCoeffs) : MainARWExpansion := by
  intro lam hlam
  obtain ⟨P, _, hc, he⟩ := h lam hlam
  exact ⟨coeffOf P, hc, he⟩

/-- **Part A**: `t:main` for activated random walk from the pieces. -/
theorem part_A
    (p1 : TiltIdentity) (p2 : LoopBound) (p3 : Violations) (p4 : Factorization)
    (p5 : SmoothARW) (p6 : Counting) (p7 : WalkSmall) (p8a : Bonferroni) (p8b : OneStep)
    (p8c : ExpAlgebra) (p8d : DepthStep)
    (p8e : CondExpansion) (p9 : LogExpansion) (p10 : LpolFrom)
    (p11 : Agreement) (p12 : Entropy) (p13 : TinySmall) (p14 : Support) (p15 : Invariance)
    (p16 : Decomposition) (p17 : Embeddings) (p18 : PolyFrom) (p19 : EdgeCoeffs)
    (p20 : PathCoeff) (p21 : CycleCoeff) (p22 : LowFrom) :
    MainARWExpansion ∧ MainARWCoeffs := by
  have hT : TruncMean := p12 p1 p2
    (fun s hs hs1 => p10 (arwSite s) (p5 s hs hs1) p3 p4 p6 p7 p8a p8b p8c p8d p8e p9) p11 p3
  have hP : CoeffPoly := p18 p14 p15 p16 p17 p1 p3 p4 p8a p8b p8c p8d p8e p9 p13
  have hL : LowCoeffs := p22 p19 p20 p21 p14 p15 p16 p1 p3 p4 p8a p8b p8c p8d p8e p9 p13
  have h := mainCoeffs_of hT hP hL
  exact ⟨main_of_coeffs h, h⟩


end ArwHighDim
