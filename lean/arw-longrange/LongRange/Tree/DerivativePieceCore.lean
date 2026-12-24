/-
The derivative `∂_r A_h = -p + O(δ)` (lines 126 to 129) at real parameters.

At complex `r` near `s` the solution of `eq:aug` is differentiable in `r`, since the operators are
polynomials in `r` and the system at one point has a bounded solution operator. The error
`A_h - (1 - b)` is at most `C δ` on a disc, so its derivative is at most `C' δ` on a smaller one. At
real `r` the complex solution is real, and it is the real solution.
-/
import LongRange.Tree.BranchReal

open MeasureTheory ArwMonotonicity Filter
open scoped Topology

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ}

/-! ## Polynomials in `r` with bounded coefficients -/

private lemma norm_pow_sub_pow_le' {z w : ℂ} (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 2) {i D : ℕ}
    (hi : i ≤ D) : ‖z ^ i - w ^ i‖ ≤ (D * 2 ^ D) * ‖z - w‖ := by
  rw [← geom_sum₂_mul z w i, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range i, ‖z ^ k * w ^ (i - 1 - k)‖
      ≤ ∑ _k ∈ Finset.range i, (2 : ℝ) ^ D := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖z‖ ^ k * ‖w‖ ^ (i - 1 - k) ≤ 2 ^ k * 2 ^ (i - 1 - k) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
                (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity) (by positivity)
          _ = 2 ^ (k + (i - 1 - k)) := (pow_add _ _ _).symm
          _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = i * 2 ^ D := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ D * 2 ^ D := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)

private lemma norm_pow_sub_linear_le {z w : ℂ} (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 2) {i D : ℕ}
    (hi : i ≤ D) : ‖z ^ i - w ^ i - (z - w) * (i * w ^ (i - 1))‖
      ≤ (D * (D * 2 ^ D * 2 ^ D)) * ‖z - w‖ ^ 2 := by
  have e : z ^ i - w ^ i - (z - w) * (i * w ^ (i - 1))
      = (∑ k ∈ Finset.range i, (z ^ k - w ^ k) * w ^ (i - 1 - k)) * (z - w) := by
    have h1 : ∑ k ∈ Finset.range i, (z ^ k - w ^ k) * w ^ (i - 1 - k)
        = (∑ k ∈ Finset.range i, z ^ k * w ^ (i - 1 - k)) - i * w ^ (i - 1) := by
      have h2 : ∑ k ∈ Finset.range i, w ^ k * w ^ (i - 1 - k) = i * w ^ (i - 1) := by
        rw [Finset.sum_congr rfl (g := fun _ => w ^ (i - 1)) fun k hk => by
          rw [← pow_add]; congr 1; have := Finset.mem_range.1 hk; omega]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    linear_combination (-1 : ℂ) * geom_sum₂_mul z w i
  rw [e, norm_mul, sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range i, ‖(z ^ k - w ^ k) * w ^ (i - 1 - k)‖
      ≤ ∑ _k ∈ Finset.range i, (D * 2 ^ D * 2 ^ D * ‖z - w‖ : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [norm_mul, norm_pow]
        calc ‖z ^ k - w ^ k‖ * ‖w‖ ^ (i - 1 - k)
            ≤ (D * 2 ^ D * ‖z - w‖) * 2 ^ D :=
              mul_le_mul (norm_pow_sub_pow_le' hz hw (by omega))
                ((pow_le_pow_left₀ (norm_nonneg _) hw _).trans
                  (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity) (by positivity)
          _ = D * 2 ^ D * 2 ^ D * ‖z - w‖ := by ring
    _ = i * (D * 2 ^ D * 2 ^ D * ‖z - w‖) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ D * (D * 2 ^ D * 2 ^ D * ‖z - w‖) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
    _ = D * (D * 2 ^ D * 2 ^ D) * ‖z - w‖ := by ring

/-- A family of functions of `r` which are polynomials of degree at most `D` in `r` and `p` with
coefficients at most `K` has a derivative in `r` at `w`, with uniform errors. -/
private lemma poly_family {α : Type*} {D : ℕ} {K : ℝ} (hK : 0 ≤ K) {p w : ℂ} (hp : ‖p‖ ≤ 2)
    (hw : ‖w‖ ≤ 2) (φ : α → ℂ → ℂ) (c : α → ℕ → ℕ → ℂ) (hc : ∀ t i j, ‖c t i j‖ ≤ K)
    (hφ : ∀ t (z : ℂ), φ t z
      = ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1), c t i j * z ^ i * p ^ j) :
    ∃ φ' : α → ℂ, ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ t,
      ‖φ t z - φ t w‖
        ≤ (D + 1) ^ 2 * (D * 2 ^ D * 2 ^ D) * K * ‖z - w‖ ∧
      ‖φ t z - φ t w - (z - w) * φ' t‖
        ≤ (D + 1) ^ 2 * (D * (D * 2 ^ D * 2 ^ D) * 2 ^ D) * K * ‖z - w‖ ^ 2 := by
  refine ⟨fun t => ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
    c t i j * (i * w ^ (i - 1)) * p ^ j, fun z hz t => ?_⟩
  have hsum : ∀ (F : ℕ → ℕ → ℂ) (B : ℝ),
      (∀ i ∈ Finset.range (D + 1), ∀ j ∈ Finset.range (D + 1), ‖F i j‖ ≤ B) →
      ‖∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1), F i j‖ ≤ (D + 1) ^ 2 * B := by
    intro F B hF
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (D + 1), ‖∑ j ∈ Finset.range (D + 1), F i j‖
        ≤ ∑ _i ∈ Finset.range (D + 1), ∑ _j ∈ Finset.range (D + 1), B :=
          Finset.sum_le_sum fun i hi => (norm_sum_le _ _).trans (Finset.sum_le_sum (hF i hi))
      _ = (D + 1) ^ 2 * B := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
  have hpj : ∀ j ∈ Finset.range (D + 1), ‖p ^ j‖ ≤ 2 ^ D := fun j hj => by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hp _).trans
      (pow_le_pow_right₀ (by norm_num) (by have := Finset.mem_range.1 hj; omega))
  constructor
  · have e : φ t z - φ t w = ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
        c t i j * (z ^ i - w ^ i) * p ^ j := by
      simp only [hφ, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    refine (hsum _ (K * (D * 2 ^ D * ‖z - w‖) * 2 ^ D) fun i hi j hj => ?_).trans_eq (by ring)
    rw [norm_mul, norm_mul]
    have hi' : i ≤ D := by have := Finset.mem_range.1 hi; omega
    exact mul_le_mul (mul_le_mul (hc t i j) (norm_pow_sub_pow_le' hz hw hi') (norm_nonneg _) hK)
      (hpj j hj) (norm_nonneg _) (by positivity)
  · have e : φ t z - φ t w - (z - w) * (∑ i ∈ Finset.range (D + 1),
          ∑ j ∈ Finset.range (D + 1), c t i j * (i * w ^ (i - 1)) * p ^ j)
        = ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1),
          c t i j * (z ^ i - w ^ i - (z - w) * (i * w ^ (i - 1))) * p ^ j := by
      simp only [hφ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    refine (hsum _ (K * (D * (D * 2 ^ D * 2 ^ D) * ‖z - w‖ ^ 2) * 2 ^ D)
      fun i hi j hj => ?_).trans_eq (by ring)
    rw [norm_mul, norm_mul]
    have hi' : i ≤ D := by have := Finset.mem_range.1 hi; omega
    exact mul_le_mul (mul_le_mul (hc t i j) (norm_pow_sub_linear_le hz hw hi') (norm_nonneg _) hK)
      (hpj j hj) (norm_nonneg _) (by positivity)

/-- **The derivative in `eq:A`**, from the operator bounds, the polynomial form, the linear
system and the expansion of `A_h`. -/
theorem derivativePiece_of (hOp : OperatorPiece) (hPoly : PolynomialPiece) (hSys : SystemPiece)
    (hExp : ExpansionPiece) : DerivativePiece := by
  intro h hh lam hlam
  obtain ⟨δ₃, ρ₃, hδ₃, hρ₃, HR⟩ := branchA_ofReal hOp hSys h hh lam hlam
  obtain ⟨CO, hCO, HO⟩ := hOp h hh
  obtain ⟨D, CP, hCP, HP⟩ := hPoly h hh
  obtain ⟨δ₁, ρ₁, CS, hδ₁, hρ₁, hCS, HS⟩ := hSys h hh lam hlam
  obtain ⟨δ₂, ρ₂, CE, hδ₂, hρ₂, hCE, HE⟩ := hExp h hh lam hlam
  set σ : ℝ := min (min (min ρ₁ ρ₂) ρ₃) (1 / 64) with hσdef
  have hσ : 0 < σ := lt_min (lt_min (lt_min hρ₁ hρ₂) hρ₃) (by norm_num)
  have hσ3 : σ ≤ ρ₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hσ1 : σ ≤ ρ₁ :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ2 : σ ≤ ρ₂ :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσ64 : σ ≤ 1 / 64 := min_le_right _ _
  refine ⟨min (min δ₁ δ₂) δ₃, σ / 4, CE * 4 / σ, lt_min (lt_min hδ₁ hδ₂) hδ₃, by positivity,
    by positivity, ?_⟩
  intro G _ _ P δ hP hδ r p hr hp
  have hδ1 : δ ≤ δ₁ := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ ≤ δ₂ := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : δ ≤ δ₃ := hδ.trans (min_le_right _ _)
  set s := sOf lam with hsdef
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hsdef]; unfold sOf
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hsn : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2
  have hpn : ‖(p : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) hp.1)]
    linarith [hp.2]
  have hz2 : ∀ z : ℂ, ‖z - s‖ ≤ σ → ‖z‖ ≤ 2 := fun z hz => by
    have := norm_le_norm_add_norm_sub (s : ℂ) z
    rw [norm_sub_rev] at this
    linarith
  have hnear : ∀ (ρ' : ℝ), σ ≤ ρ' → ∀ z : ℂ, ‖z - s‖ ≤ σ → NearPar lam ρ' z p :=
    fun ρ' hρ' z hz => ⟨hz.trans hρ', p, hp, by simpa using le_trans hσ.le hρ'⟩
  have hzero : Bdd (0 : ℝ) (fun _ : TState G h => (0 : ℂ)) := fun t => by simp
  -- the solutions at complex `r` near `s`
  have hsol : ∀ z : ℂ, ‖z - s‖ ≤ σ → ∃ (V : TState G h → ℂ) (a : ℂ),
      IsSol P s z p (fun _ => 0) 1 V a ∧ Bdd CS V ∧ branchA P s z p h = -a ∧
      ∀ V' a', IsSol P s z p (fun _ => 0) 1 V' a' → V' = V ∧ a' = a := by
    intro z hz
    obtain ⟨V, a, h1, h2, -, h4⟩ :=
      HS G P δ hP hδ1 z p (hnear ρ₁ hσ1 z hz) (fun _ => 0) 1 0 hzero
    rw [zero_add, norm_one, mul_one] at h2
    exact ⟨V, a, h1, h2, branchA_eq_of_unique h1 h4, h4⟩
  have hlin : ∀ z : ℂ, ‖z - s‖ ≤ σ → ∀ (f g : TState G h → ℂ) (B₁ B₂ : ℝ), Bdd B₁ f → Bdd B₂ g →
      ∀ c : ℂ, (∀ t, meanOp P s z p (fun x => c * f x + g x) t
        = c * meanOp P s z p f t + meanOp P s z p g t) ∧
        nu P s z p (fun x => c * f x + g x) = c * nu P s z p f + nu P s z p g := by
    intro z hz f g B₁ B₂ hf hg c
    obtain ⟨-, -, HL⟩ := HO G P δ hP s hs z p (hz2 z hz) hpn
    have H := (HL f g (max B₁ B₂) (fun t => (hf t).trans (le_max_left _ _))
      (fun t => (hg t).trans (le_max_right _ _))).2.2.2.2 c
    exact ⟨H.1, H.2.1⟩
  -- `A_h` is differentiable in `r`
  have hdiff : ∀ z₀ : ℂ, ‖z₀ - s‖ ≤ σ / 2 →
      DifferentiableAt ℂ (fun z => branchA P s z (p : ℂ) h) z₀ := by
    intro z₀ hz₀
    have hz₀σ : ‖z₀ - s‖ ≤ σ := by linarith
    have hw2 := hz2 z₀ hz₀σ
    obtain ⟨V₀, a₀, hS₀, hV₀, hA₀, -⟩ := hsol z₀ hz₀σ
    set N : ℝ := (D + 1) ^ 2 * (D * 2 ^ D * 2 ^ D) with hN
    set Q : ℝ := (D + 1) ^ 2 * (D * (D * 2 ^ D * 2 ^ D) * 2 ^ D) with hQ
    have hN0 : 0 ≤ N := by positivity
    have hQ0 : 0 ≤ Q := by positivity
    -- the operators are polynomials in `r`
    have hpolyM : ∀ (g : TState G h → ℂ) (B : ℝ), 0 ≤ B → Bdd B g →
        ∃ g' : TState G h → ℂ, ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ t,
          ‖meanOp P s z p g t - meanOp P s z₀ p g t‖ ≤ N * (CP * B) * ‖z - z₀‖ ∧
          ‖meanOp P s z p g t - meanOp P s z₀ p g t - (z - z₀) * g' t‖
            ≤ Q * (CP * B) * ‖z - z₀‖ ^ 2 := by
      intro g B hB hg
      choose c hc heq using fun t => (HP G P δ hP s hs g B hg).1 t
      exact poly_family (mul_nonneg hCP.le hB) hpn hw2
        (fun t z => meanOp P s z p g t) c hc (fun t z => heq t z p)
    have hpolyν : ∀ (g : TState G h → ℂ) (B : ℝ), 0 ≤ B → Bdd B g →
        ∃ g' : ℂ, ∀ z : ℂ, ‖z‖ ≤ 2 →
          ‖nu P s z p g - nu P s z₀ p g‖ ≤ N * (CP * B) * ‖z - z₀‖ ∧
          ‖nu P s z p g - nu P s z₀ p g - (z - z₀) * g'‖ ≤ Q * (CP * B) * ‖z - z₀‖ ^ 2 := by
      intro g B hB hg
      obtain ⟨c, hc, heq⟩ := (HP G P δ hP s hs g B hg).2.1
      obtain ⟨g', hg'⟩ := poly_family (α := Unit) (mul_nonneg hCP.le hB) hpn hw2
        (fun _ z => nu P s z p g) (fun _ => c) (fun _ => hc) (fun _ z => heq z p)
      exact ⟨g' (), fun z hz => hg' z hz ()⟩
    obtain ⟨m', hm'⟩ := hpolyM V₀ CS hCS.le hV₀
    obtain ⟨n', hn'⟩ := hpolyν V₀ CS hCS.le hV₀
    have hm'B : Bdd (CP * CS * (N + Q) + ‖(1 : ℂ)‖) m' := by
      intro t
      -- read off the two estimates at one point at distance `1 / 2`
      have hz1 : ‖z₀ - 1 / 2‖ ≤ 2 := by
        have h0 : ‖z₀‖ ≤ 1 + σ := by
          have := norm_le_norm_add_norm_sub (s : ℂ) z₀
          rw [norm_sub_rev] at this
          linarith
        have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        refine (norm_sub_le _ _).trans ?_
        rw [h12]; linarith
      have hd : ‖(z₀ - 1 / 2) - z₀‖ = 1 / 2 := by
        rw [sub_sub_cancel_left, norm_neg]; norm_num
      obtain ⟨h1, h2⟩ := hm' _ hz1 t
      rw [hd] at h1 h2
      have h3 := norm_le_norm_add_norm_sub
        (meanOp P s (z₀ - 1 / 2) p V₀ t - meanOp P s z₀ p V₀ t) ((z₀ - 1 / 2 - z₀) * m' t)
      rw [norm_mul, hd] at h3
      have h4 : 0 ≤ Q * (CP * CS) := mul_nonneg hQ0 (mul_nonneg hCP.le hCS.le)
      rw [norm_one]
      nlinarith [h1, h2, h3, h4]
    obtain ⟨W, e, hW, hWb, -, -⟩ := HS G P δ hP hδ1 z₀ p (hnear ρ₁ hσ1 z₀ hz₀σ) m' (-n') _ hm'B
    set L : ℝ := N * CP with hL
    set M : ℝ := Q * CP with hM
    have hL0 : 0 ≤ L := mul_nonneg hN0 hCP.le
    have hM0 : 0 ≤ M := mul_nonneg hQ0 hCP.le
    set K₁ : ℝ := CS * (L * CS + L * CS) with hK₁
    have hK10 : 0 ≤ K₁ := by positivity
    set K₂ : ℝ := CS * ((L * K₁ + M * CS) + (L * K₁ + M * CS)) with hK₂
    have hquad : ∀ z : ℂ, ‖z - z₀‖ ≤ σ / 2 →
        ‖branchA P s z p h - branchA P s z₀ p h - (z - z₀) * (-e)‖ ≤ K₂ * ‖z - z₀‖ ^ 2 := by
      intro z hz
      have hzσ : ‖z - s‖ ≤ σ := by
        have := norm_sub_le_norm_sub_add_norm_sub z z₀ (s : ℂ)
        linarith
      have hz2' := hz2 z hzσ
      obtain ⟨V, a, hS, hV, hA, -⟩ := hsol z hzσ
      -- the difference solves the system at `z₀`
      set U : TState G h → ℂ := fun x => (-1) * V₀ x + V x with hU
      have hUB : Bdd (CS + CS) U := fun t => by
        refine (norm_add_le _ _).trans (add_le_add ?_ (hV t))
        simpa using hV₀ t
      have hMU : ∀ t, meanOp P s z₀ p U t
          = -meanOp P s z₀ p V₀ t + meanOp P s z₀ p V t := fun t => by
        rw [hU, (hlin z₀ hz₀σ V₀ V CS CS hV₀ hV (-1)).1 t, neg_one_mul]
      have hνU : nu P s z₀ p U = -1 + nu P s z₀ p V := by
        rw [hU, (hlin z₀ hz₀σ V₀ V CS CS hV₀ hV (-1)).2, hS₀.2.2, mul_one]
      have hf : Bdd (L * CS * ‖z - z₀‖)
          (fun t => meanOp P s z p V t - meanOp P s z₀ p V t) := fun t => by
        obtain ⟨g', hg'⟩ := hpolyM V CS hCS.le hV
        exact (hg' z hz2' t).1.trans_eq (by rw [hL]; ring)
      have hc : ‖-(nu P s z p V - nu P s z₀ p V)‖ ≤ L * CS * ‖z - z₀‖ := by
        obtain ⟨g', hg'⟩ := hpolyν V CS hCS.le hV
        rw [norm_neg]
        exact (hg' z hz2').1.trans_eq (by rw [hL]; ring)
      have hUsol : IsSol P s z₀ p (fun t => meanOp P s z p V t - meanOp P s z₀ p V t)
          (-(nu P s z p V - nu P s z₀ p V)) U (a - a₀) := by
        refine ⟨⟨_, hUB⟩, fun t => ?_, ?_⟩
        · have h1 := hS.2.1 t
          have h2 := hS₀.2.1 t
          rw [hMU, show U t = (-1) * V₀ t + V t from rfl]
          linear_combination h1 - h2
        · rw [hνU, hS.2.2]; ring
      have hUK : Bdd (K₁ * ‖z - z₀‖) U := by
        obtain ⟨V', a', h1, h2, -, h4⟩ :=
          HS G P δ hP hδ1 z₀ p (hnear ρ₁ hσ1 z₀ hz₀σ) _ (-(nu P s z p V - nu P s z₀ p V)) _ hf
        rw [(h4 _ _ hUsol).1]
        intro t
        refine (h2 t).trans ?_
        calc CS * (L * CS * ‖z - z₀‖ + ‖-(nu P s z p V - nu P s z₀ p V)‖)
            ≤ CS * (L * CS * ‖z - z₀‖ + L * CS * ‖z - z₀‖) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) hCS.le
          _ = K₁ * ‖z - z₀‖ := by rw [hK₁]; ring
      -- the second order
      set R : TState G h → ℂ := fun x => (-(z - z₀)) * W x + U x with hR
      have hWB : Bdd (CS * (CP * CS * (N + Q) + ‖(1 : ℂ)‖ + ‖-n'‖)) W := hWb
      have hRB : ∃ B, Bdd B R := by
        refine ⟨‖z - z₀‖ * (CS * (CP * CS * (N + Q) + ‖(1 : ℂ)‖ + ‖-n'‖)) + (CS + CS),
          fun t => ?_⟩
        refine (norm_add_le _ _).trans (add_le_add ?_ (hUB t))
        rw [norm_mul, norm_neg]
        exact mul_le_mul_of_nonneg_left (hWB t) (norm_nonneg _)
      have hMR : ∀ t, meanOp P s z₀ p R t
          = -(z - z₀) * meanOp P s z₀ p W t + meanOp P s z₀ p U t := fun t => by
        rw [hR, (hlin z₀ hz₀σ W U _ _ hWB hUB _).1 t]
      have hνR : nu P s z₀ p R = -(z - z₀) * (-n') + nu P s z₀ p U := by
        rw [hR, (hlin z₀ hz₀σ W U _ _ hWB hUB _).2, hW.2.2]
      set f₂ : TState G h → ℂ :=
        fun t => (meanOp P s z p V t - meanOp P s z₀ p V t) - (z - z₀) * m' t with hf₂def
      set c₂ : ℂ := -(nu P s z p V - nu P s z₀ p V) + (z - z₀) * n' with hc₂def
      have hRsol : IsSol P s z₀ p f₂ c₂ R (a - a₀ - (z - z₀) * e) := by
        refine ⟨hRB, fun t => ?_, ?_⟩
        · have h1 := hUsol.2.1 t
          have h2 := hW.2.1 t
          rw [hMR, show R t = (-(z - z₀)) * W t + U t from rfl]
          simp only [hf₂def]
          linear_combination h1 - (z - z₀) * h2
        · rw [hνR, hUsol.2.2, hc₂def]; ring
      -- its data are of second order
      have hsplitM : ∀ t, meanOp P s z p V t - meanOp P s z₀ p V t
          = (meanOp P s z p U t - meanOp P s z₀ p U t)
            + (meanOp P s z p V₀ t - meanOp P s z₀ p V₀ t) := fun t => by
        rw [hMU, hU, (hlin z hzσ V₀ V CS CS hV₀ hV (-1)).1 t]
        ring
      have hsplitν : nu P s z p V - nu P s z₀ p V
          = (nu P s z p U - nu P s z₀ p U) + (nu P s z p V₀ - nu P s z₀ p V₀) := by
        rw [hνU, hU, (hlin z hzσ V₀ V CS CS hV₀ hV (-1)).2, hS₀.2.2]
        ring
      have hUnn : 0 ≤ K₁ * ‖z - z₀‖ := mul_nonneg hK10 (norm_nonneg _)
      have hf₂ : Bdd ((L * K₁ + M * CS) * ‖z - z₀‖ ^ 2) f₂ := fun t => by
        obtain ⟨g', hg'⟩ := hpolyM U _ hUnn hUK
        have e1 : f₂ t = (meanOp P s z p U t - meanOp P s z₀ p U t)
            + (meanOp P s z p V₀ t - meanOp P s z₀ p V₀ t - (z - z₀) * m' t) := by
          simp only [hf₂def]; rw [hsplitM]; ring
        rw [e1]
        refine (norm_add_le _ _).trans ((add_le_add (hg' z hz2' t).1 (hm' z hz2' t).2).trans_eq ?_)
        rw [hL, hM]; ring
      have hc₂ : ‖c₂‖ ≤ (L * K₁ + M * CS) * ‖z - z₀‖ ^ 2 := by
        obtain ⟨g', hg'⟩ := hpolyν U _ hUnn hUK
        have e1 : c₂ = -((nu P s z p U - nu P s z₀ p U)
            + (nu P s z p V₀ - nu P s z₀ p V₀ - (z - z₀) * n')) := by
          rw [hc₂def, hsplitν]; ring
        rw [e1, norm_neg]
        refine (norm_add_le _ _).trans ((add_le_add (hg' z hz2').1 (hn' z hz2').2).trans_eq ?_)
        rw [hL, hM]; ring
      obtain ⟨V', a', h1, -, h3, h4⟩ :=
        HS G P δ hP hδ1 z₀ p (hnear ρ₁ hσ1 z₀ hz₀σ) f₂ c₂ _ hf₂
      have hRa : ‖a - a₀ - (z - z₀) * e‖ ≤ K₂ * ‖z - z₀‖ ^ 2 := by
        rw [(h4 _ _ hRsol).2]
        refine h3.trans ?_
        calc CS * ((L * K₁ + M * CS) * ‖z - z₀‖ ^ 2 + ‖c₂‖)
            ≤ CS * ((L * K₁ + M * CS) * ‖z - z₀‖ ^ 2 + (L * K₁ + M * CS) * ‖z - z₀‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl hc₂) hCS.le
          _ = K₂ * ‖z - z₀‖ ^ 2 := by rw [hK₂]; ring
      rw [hA, hA₀, show -a - -a₀ - (z - z₀) * -e = -(a - a₀ - (z - z₀) * e) by ring, norm_neg]
      exact hRa
    have hd : HasDerivAt (fun z => branchA P s z (p : ℂ) h) (-e) z₀ := by
      rw [hasDerivAt_iff_isLittleO]
      refine (Asymptotics.IsBigO.of_bound K₂ ?_).trans_isLittleO
        (Asymptotics.isLittleO_pow_sub_sub z₀ one_lt_two)
      filter_upwards [Metric.closedBall_mem_nhds z₀ (half_pos hσ)] with z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [smul_eq_mul, norm_pow, norm_norm]
      exact hquad z hz
    exact hd.differentiableAt
  -- Cauchy's estimate for the error
  have hrs : ‖(r : ℂ) - s‖ ≤ σ / 4 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hr
  set g : ℂ → ℂ := fun z => branchA P s z (p : ℂ) h - (1 - bOf lam z (p : ℂ)) with hg
  have hball : ∀ z ∈ Metric.closedBall (r : ℂ) (σ / 4), ‖z - s‖ ≤ σ / 2 := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have := norm_sub_le_norm_sub_add_norm_sub z (r : ℂ) (s : ℂ)
    linarith
  have hbd : ∀ z : ℂ, HasDerivAt (fun z => 1 - bOf lam z (p : ℂ)) (-(p : ℂ)) z := fun z => by
    unfold bOf
    have := (((hasDerivAt_id z).const_add (uOf lam : ℂ)).const_mul (p : ℂ)).const_sub 1
    simpa using this
  have hgd : ∀ z ∈ Metric.closedBall (r : ℂ) (σ / 4), DifferentiableAt ℂ g z := fun z hz =>
    (hdiff z (hball z hz)).sub (hbd z).differentiableAt
  have hcauchy : ‖deriv g r‖ ≤ CE * δ / (σ / 4) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      ⟨fun z hz => (hgd z (Metric.ball_subset_closedBall hz)).differentiableWithinAt,
        fun z hz => (hgd z (Metric.closure_ball_subset_closedBall hz)).continuousAt
          |>.continuousWithinAt⟩ fun z hz => ?_
    have hzs := hball z (Metric.sphere_subset_closedBall hz)
    exact (HE G P δ hP hδ2 z p (hnear ρ₂ hσ2 z (by linarith))).1
  have hAd := (hdiff r (by linarith)).hasDerivAt
  set Dc : ℂ := deriv (fun z => branchA P s z (p : ℂ) h) r with hDc
  have hgr : deriv g r = Dc + p := by
    have H : HasDerivAt g (Dc - -(p : ℂ)) r := hAd.sub (hbd r)
    rw [H.deriv, sub_neg_eq_add]
  refine ⟨rfl, Dc.re, ?_, ?_⟩
  · refine hAd.real_of_complex.congr_of_eventuallyEq ?_
    have : ∀ᶠ x in 𝓝 r, |x - s| < σ := by
      refine (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually_lt
        continuousAt_const ?_
      exact lt_of_le_of_lt hr (by linarith)
    filter_upwards [this] with x hx
    rw [HR G P δ hP hδ3 x p (hx.le.trans hσ3) hp, Complex.ofReal_re]
  · have h1 : Dc.re + p = (deriv g r).re := by rw [hgr]; simp
    rw [h1]
    refine (Complex.abs_re_le_norm _).trans (hcauchy.trans_eq ?_)
    field_simp

end StageB
end ArwLongrange
