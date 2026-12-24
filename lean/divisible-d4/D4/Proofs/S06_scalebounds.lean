-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Proof of `S06_scalebounds` (eq:scalebounds, l.218-219, proof l.246-254).

The terms `j ≠ 0` of eq:kernel are `O(t⁻⁶)`.  On the cube `θ ≥ |η|/π` and
`|θ - |η|/2| ≤ π² |η|³`; with the decay of `χ'` this compares `χ(tθ)` with
`χ(t|η|/2)`.  The part of the integral for `κ` outside the cube is small, and
`1 - cos u ≤ u²/2` gives the second bound.  Fourier inversion is already the
definition of `Klat`, so no other statement is used.
-/
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

open Real

/-! ### Decay of a Schwartz function on the line -/

private lemma S06_scalebounds_decay (f : 𝓢(ℝ, ℝ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |f s| ≤ C / (1 + |s|) ^ k := by
  refine ⟨2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f,
    mul_nonneg (by positivity) (apply_nonneg _ _), fun s => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
    le_rfl le_rfl f s
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

/-! ### The angle `θ` on the cube -/

private lemma S06_scalebounds_normSq (η : E4) : ‖η‖ ^ 2 = ∑ i, (η i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma S06_scalebounds_torusNorm {η : E4} (hη : η ∈ torusBox) : ‖η‖ ≤ 2 * π := by
  have h : ‖η‖ ^ 2 ≤ (2 * π) ^ 2 := by
    have h1 : ∀ i, (η i) ^ 2 ≤ π ^ 2 := fun i => sq_le_sq' (hη i).1 (hη i).2
    rw [S06_scalebounds_normSq]
    calc ∑ i, (η i) ^ 2 ≤ ∑ _i : Fin 4, π ^ 2 := Finset.sum_le_sum fun i _ => h1 i
      _ = (2 * π) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h

private lemma S06_scalebounds_lamMem (η : E4) : -1 ≤ lam η ∧ lam η ≤ 1 := by
  have h1 : ∑ i : Fin 4, Real.cos (η i) ≤ ∑ _i : Fin 4, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => Real.cos_le_one _
  have h2 : ∑ _i : Fin 4, (-1 : ℝ) ≤ ∑ i : Fin 4, Real.cos (η i) :=
    Finset.sum_le_sum fun i _ => Real.neg_one_le_cos _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1 h2
  norm_num at h1 h2
  unfold lam
  constructor <;> linarith

private lemma S06_scalebounds_cosTheta (η : E4) : Real.cos (theta η) = lam η :=
  Real.cos_arccos (S06_scalebounds_lamMem η).1 (S06_scalebounds_lamMem η).2

private lemma S06_scalebounds_thetaLower {η : E4} (hη : η ∈ torusBox) :
    ‖η‖ / π ≤ theta η := by
  have h1 : lam η ≤ 1 - ‖η‖ ^ 2 / (2 * π ^ 2) := by
    have h0 : ∀ i, Real.cos (η i) ≤ 1 - 2 / π ^ 2 * (η i) ^ 2 := fun i =>
      Real.cos_le_one_sub_mul_cos_sq (abs_le.2 (hη i))
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h0 i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← S06_scalebounds_normSq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
    norm_num at hs
    have he : (4 - 2 / π ^ 2 * ‖η‖ ^ 2) / 4 = 1 - ‖η‖ ^ 2 / (2 * π ^ 2) := by
      field_simp
      ring
    rw [← he]
    unfold lam
    exact div_le_div_of_nonneg_right hs (by norm_num)
  have h2 := Real.one_sub_sq_div_two_le_cos (x := theta η)
  rw [S06_scalebounds_cosTheta] at h2
  have h3 : (‖η‖ / π) ^ 2 ≤ theta η ^ 2 := by
    have e : ‖η‖ ^ 2 / (2 * π ^ 2) = (‖η‖ / π) ^ 2 / 2 := by
      field_simp
    linarith
  exact (sq_le_sq₀ (by positivity) (Real.arccos_nonneg _)).1 h3

private lemma S06_scalebounds_thetaCubic {η : E4} (hη : η ∈ torusBox) :
    |theta η - ‖η‖ / 2| ≤ π ^ 2 * ‖η‖ ^ 3 := by
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_le_four
  have hθ0 : 0 ≤ theta η := Real.arccos_nonneg _
  have hθπ : theta η ≤ π := Real.arccos_le_pi _
  have hn := S06_scalebounds_torusNorm hη
  have hn0 := norm_nonneg η
  rcases le_total 1 ‖η‖ with h1 | h1
  · have h3 : (1 : ℝ) ≤ ‖η‖ ^ 3 := one_le_pow₀ h1
    have h4 : |theta η - ‖η‖ / 2| ≤ π := abs_le.2 ⟨by linarith, by linarith⟩
    calc |theta η - ‖η‖ / 2| ≤ π := h4
      _ ≤ π ^ 2 * 1 := by nlinarith
      _ ≤ π ^ 2 * ‖η‖ ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hi : ∀ i, |η i| ≤ ‖η‖ := fun i => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i
  have hcos : ∀ i, |Real.cos (η i) - (1 - (η i) ^ 2 / 2)| ≤ ‖η‖ ^ 2 * (η i) ^ 2 * (5 / 96) := by
    intro i
    refine (Real.cos_bound ((hi i).trans h1)).trans (mul_le_mul_of_nonneg_right ?_ (by norm_num))
    have h2 : (η i) ^ 2 ≤ ‖η‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hi i) 2
    have e : |η i| ^ 4 = (η i) ^ 2 * (η i) ^ 2 := by
      rw [← sq_abs (η i)]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hlam : |lam η - (1 - ‖η‖ ^ 2 / 8)| ≤ ‖η‖ ^ 4 * (5 / 384) := by
    have e : lam η - (1 - ‖η‖ ^ 2 / 8)
        = (∑ i, (Real.cos (η i) - (1 - (η i) ^ 2 / 2))) / 4 := by
      rw [S06_scalebounds_normSq]
      unfold lam
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
      ring
    have hs : |∑ i, (Real.cos (η i) - (1 - (η i) ^ 2 / 2))| ≤ ‖η‖ ^ 4 * (5 / 96) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hcos i).trans ?_)
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← S06_scalebounds_normSq]
      exact le_of_eq (by ring)
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  set b := ‖η‖ / 2 with hb
  have hb0 : 0 ≤ b := by positivity
  have hcb : |Real.cos b - (1 - ‖η‖ ^ 2 / 8)| ≤ ‖η‖ ^ 4 * (5 / 1536) := by
    have h := Real.cos_bound (x := b) (by rw [abs_of_nonneg hb0]; linarith)
    rw [abs_of_nonneg hb0] at h
    have e1 : 1 - b ^ 2 / 2 = 1 - ‖η‖ ^ 2 / 8 := by rw [hb]; ring
    have e2 : b ^ 4 * (5 / 96) = ‖η‖ ^ 4 * (5 / 1536) := by rw [hb]; ring
    rwa [e1, e2] at h
  have hdiff : |Real.cos (theta η) - Real.cos b| ≤ ‖η‖ ^ 4 := by
    rw [S06_scalebounds_cosTheta]
    have h := abs_sub_le (lam η) (1 - ‖η‖ ^ 2 / 8) (Real.cos b)
    rw [abs_sub_comm (1 - ‖η‖ ^ 2 / 8)] at h
    have h4 : 0 ≤ ‖η‖ ^ 4 := by positivity
    linarith
  have hθsmall : theta η ≤ π * ‖η‖ / 4 := by
    have h2 := Real.cos_le_one_sub_mul_cos_sq (x := theta η) (by rwa [abs_of_nonneg hθ0])
    rw [S06_scalebounds_cosTheta] at h2
    have h5 : 1 - ‖η‖ ^ 2 / 8 ≤ lam η := by
      have h0 : ∀ i, 1 - (η i) ^ 2 / 2 ≤ Real.cos (η i) := fun i =>
        Real.one_sub_sq_div_two_le_cos
      have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h0 i
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← S06_scalebounds_normSq,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs
      norm_num at hs
      unfold lam
      linarith
    have h6 : 2 / π ^ 2 * theta η ^ 2 ≤ ‖η‖ ^ 2 / 8 := by linarith
    have h7 : theta η ^ 2 ≤ (π * ‖η‖ / 4) ^ 2 := by
      have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ π ^ 2 / 2 by positivity)
      have e1 : π ^ 2 / 2 * (2 / π ^ 2 * theta η ^ 2) = theta η ^ 2 := by
        field_simp
      have e2 : π ^ 2 / 2 * (‖η‖ ^ 2 / 8) = (π * ‖η‖ / 4) ^ 2 := by ring
      rwa [e1, e2] at h8
    exact (sq_le_sq₀ hθ0 (by positivity)).1 h7
  have hθ1 : theta η ≤ 1 := by
    have : π * ‖η‖ ≤ 4 * 1 := mul_le_mul hπ4 h1 hn0 (by norm_num)
    linarith
  have hb1 : b ≤ 1 / 2 := by rw [hb]; linarith
  rcases hn0.eq_or_lt with h0 | h0
  · have hb00 : b = 0 := by rw [hb, ← h0]; simp
    have ht0 : theta η = 0 := le_antisymm (by rw [← h0] at hθsmall; simpa using hθsmall) hθ0
    rw [ht0, hb00, ← h0]
    simp
  have hs1 : b / π ≤ Real.sin ((theta η + b) / 2) := by
    have h := Real.mul_le_sin (x := (theta η + b) / 2) (by linarith) (by linarith)
    have e : 2 / π * ((theta η + b) / 2) = theta η / π + b / π := by ring
    have : 0 ≤ theta η / π := by positivity
    linarith
  have hs2 : |theta η - b| / π ≤ |Real.sin ((theta η - b) / 2)| := by
    have key : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u / π ≤ Real.sin (u / 2) := by
      intro u hu hu1
      have h := Real.mul_le_sin (x := u / 2) (by linarith) (by linarith)
      have e : 2 / π * (u / 2) = u / π := by ring
      linarith
    rcases le_total b (theta η) with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact (key _ (sub_nonneg.2 h) (by linarith)).trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
      refine (key _ (sub_nonneg.2 h) (by linarith)).trans ?_
      rw [show (theta η - b) / 2 = -((b - theta η) / 2) by ring, Real.sin_neg, abs_neg]
      exact le_abs_self _
  have hprod : 2 * (b / π) * (|theta η - b| / π) ≤ |Real.cos (theta η) - Real.cos b| := by
    rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hs1.trans (le_abs_self _)) (by norm_num))
      hs2 (by positivity) (by positivity)
  have e : 2 * (b / π) * (|theta η - b| / π) = ‖η‖ * |theta η - b| / π ^ 2 := by
    rw [hb]; ring
  have h9 : ‖η‖ * |theta η - b| / π ^ 2 ≤ ‖η‖ ^ 4 := e ▸ hprod.trans hdiff
  rw [div_le_iff₀ (by positivity)] at h9
  have h10 : ‖η‖ * |theta η - b| ≤ ‖η‖ * (π ^ 2 * ‖η‖ ^ 3) := by
    calc ‖η‖ * |theta η - b| ≤ ‖η‖ ^ 4 * π ^ 2 := h9
      _ = _ := by ring
  exact le_of_mul_le_mul_left h10 h0

/-! ### The terms `j ≠ 0` -/

private lemma S06_scalebounds_series (χ : 𝓢(ℝ, ℝ)) (hχ : ∀ s, 0 ≤ χ s) :
    ∃ (B : ℝ) (u : ℝ → ℤ → ℝ), 0 ≤ B ∧ (∀ t : ℝ, 1 ≤ t → Summable (u t) ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) π, ∀ j : ℤ, ‖χ (t * (θ + 2 * π * j))‖ ≤ u t j) ∧
      ∀ t : ℝ, 1 ≤ t → ∀ θ ∈ Set.Icc (0 : ℝ) π,
        χ (t * θ) ≤ ∑' j : ℤ, χ (t * (θ + 2 * π * j)) ∧
        ∑' j : ℤ, χ (t * (θ + 2 * π * j)) ≤ χ (t * θ) + B / t ^ 6 := by
  obtain ⟨D, hD0, hD⟩ := S06_scalebounds_decay χ 6
  have hsum : Summable fun j : ℤ => 1 / (j : ℝ) ^ 6 :=
    Real.summable_one_div_int_pow.2 (by norm_num)
  set Z := ∑' j : ℤ, 1 / (j : ℝ) ^ 6 with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun j => by
    have : (0 : ℝ) ≤ (j : ℝ) ^ 6 := Even.pow_nonneg ⟨3, rfl⟩ _
    positivity
  -- the terms with `j ≠ 0`
  have htail : ∀ t : ℝ, 1 ≤ t → ∀ θ ∈ Set.Icc (0 : ℝ) π, ∀ j : ℤ, j ≠ 0 →
      χ (t * (θ + 2 * π * j)) ≤ D / t ^ 6 * (1 / (j : ℝ) ^ 6) := by
    intro t ht θ hθ j hj
    have hπ := Real.pi_gt_three
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
    have h1 : π * |(j : ℝ)| ≤ |θ + 2 * π * j| := by
      have h2 := abs_sub_abs_le_abs_add (2 * π * j) θ
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_nonneg hθ.1,
        add_comm (2 * π * j)] at h2
      have h3 : π * 1 ≤ π * |(j : ℝ)| := mul_le_mul_of_nonneg_left hj1 Real.pi_pos.le
      have h4 := hθ.2
      linarith
    have h5 : t * |(j : ℝ)| ≤ 1 + |t * (θ + 2 * π * j)| := by
      rw [abs_mul, abs_of_pos ht0]
      have h6 : |(j : ℝ)| ≤ π * |(j : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
      have h7 := mul_le_mul_of_nonneg_left (h6.trans h1) ht0.le
      linarith
    have h8 : 0 < t * |(j : ℝ)| := mul_pos ht0 (lt_of_lt_of_le one_pos hj1)
    calc χ (t * (θ + 2 * π * j)) ≤ |χ (t * (θ + 2 * π * j))| := le_abs_self _
      _ ≤ D / (1 + |t * (θ + 2 * π * j)|) ^ 6 := hD _
      _ ≤ D / (t * |(j : ℝ)|) ^ 6 :=
        div_le_div_of_nonneg_left hD0 (pow_pos h8 6) (pow_le_pow_left₀ h8.le h5 6)
      _ = D / t ^ 6 * (1 / (j : ℝ) ^ 6) := by
        have e : |(j : ℝ)| ^ 6 = (j : ℝ) ^ 6 := Even.pow_abs ⟨3, rfl⟩ _
        rw [mul_pow, e]; ring
  have hD' : ∀ s, χ s ≤ D := fun s => by
    refine (le_abs_self _).trans ((hD s).trans (div_le_self hD0 ?_))
    exact one_le_pow₀ (by have := abs_nonneg s; linarith)
  set u : ℝ → ℤ → ℝ := fun t j => D / t ^ 6 * (1 / (j : ℝ) ^ 6) + if j = 0 then D else 0 with hu
  have husum : ∀ t : ℝ, Summable (u t) := fun t =>
    (hsum.mul_left _).add (hasSum_ite_eq (0 : ℤ) D).summable
  have hbound : ∀ t : ℝ, 1 ≤ t → ∀ θ ∈ Set.Icc (0 : ℝ) π, ∀ j : ℤ,
      ‖χ (t * (θ + 2 * π * j))‖ ≤ u t j := by
    intro t ht θ hθ j
    rw [Real.norm_of_nonneg (hχ _)]
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    by_cases hj : j = 0
    · subst hj
      simp only [hu, ite_true, Int.cast_zero]
      have : D / t ^ 6 * (1 / (0 : ℝ) ^ 6) = 0 := by simp
      rw [this, zero_add]
      exact hD' _
    · simp only [hu, ite_eq_right hj, add_zero]
      exact htail t ht θ hθ j hj
  refine ⟨D * Z, u, mul_nonneg hD0 hZ0, fun t ht => ⟨husum t, hbound t ht⟩, fun t ht θ hθ => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hf : Summable fun j : ℤ => χ (t * (θ + 2 * π * j)) :=
    Summable.of_norm_bounded (husum t) (hbound t ht θ hθ)
  have h0 : χ (t * (θ + 2 * π * ((0 : ℤ) : ℝ))) = χ (t * θ) := by simp
  refine ⟨h0 ▸ hf.le_tsum 0 (fun j _ => hχ _), ?_⟩
  rw [hf.tsum_eq_add_tsum_ite 0, h0]
  refine add_le_add le_rfl ?_
  have hle : ∀ j : ℤ, (if j = 0 then 0 else χ (t * (θ + 2 * π * j)))
      ≤ D / t ^ 6 * (1 / (j : ℝ) ^ 6) := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp
    · rw [ite_eq_right hj]; exact htail t ht θ hθ j hj
  have hnn : ∀ j : ℤ, 0 ≤ (if j = 0 then 0 else χ (t * (θ + 2 * π * j))) := by
    intro j
    split
    · exact le_rfl
    · exact hχ _
  have hg := Summable.of_nonneg_of_le hnn hle (hsum.mul_left _)
  refine (hg.tsum_le_tsum hle (hsum.mul_left _)).trans_eq ?_
  rw [tsum_mul_left, ← hZ]; ring

/-! ### Integrals over `ℝ⁴` of the weights `(1 + t|η|)^{-m}` -/

private noncomputable def S06_scalebounds_w (m : ℕ) (t : ℝ) (η : E4) : ℝ :=
  ((1 + t * ‖η‖) ^ m)⁻¹

private lemma S06_scalebounds_wInt (m : ℕ) (hm : 4 < m) :
    ∃ I : ℝ, 0 ≤ I ∧ ∀ t : ℝ, 1 ≤ t →
      Integrable (S06_scalebounds_w m t) ∧ ∫ η, S06_scalebounds_w m t η = I / t ^ 4 := by
  have h1 : Integrable (S06_scalebounds_w m 1) := by
    have h := integrable_one_add_norm (E := E4) (μ := volume) (r := (m : ℝ))
      (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hm)
    refine h.congr (Eventually.of_forall fun η => ?_)
    simp only [S06_scalebounds_w, one_mul]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  refine ⟨∫ η, S06_scalebounds_w m 1 η, integral_nonneg fun η => ?_, fun t ht => ?_⟩
  · unfold S06_scalebounds_w; positivity
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hsm : ∀ η : E4, S06_scalebounds_w m t η = S06_scalebounds_w m 1 (t • η) := by
    intro η
    unfold S06_scalebounds_w
    rw [norm_smul, Real.norm_of_nonneg ht0.le, one_mul]
  refine ⟨?_, ?_⟩
  · exact (h1.comp_smul ht0.ne').congr (Eventually.of_forall fun η => (hsm η).symm)
  · rw [integral_congr_ae (Eventually.of_forall hsm),
      Measure.integral_comp_smul volume (S06_scalebounds_w m 1) t, finrank_euclideanSpace_fin,
      abs_of_pos (by positivity), smul_eq_mul, inv_mul_eq_div]

/-! ### The theorem -/

private lemma S06_scalebounds_boxCompact : IsCompact torusBox := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have e : torusBox = ⋂ i : Fin 4, (fun ξ : E4 => ξ i) ⁻¹' Set.Icc (-π) π := by
      ext ξ; simp [torusBox]
    rw [e]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  · exact (Metric.isBounded_closedBall (x := (0 : E4)) (r := 2 * π)).subset fun η hη =>
      mem_closedBall_zero_iff.2 (S06_scalebounds_torusNorm hη)

theorem S06_scalebounds_holds : S06_scalebounds := by
  intro χ hχ
  have hnn := hχ.nonneg
  have hπ := Real.pi_gt_three
  obtain ⟨B, u, hB0, hu, hser⟩ := S06_scalebounds_series χ hnn
  obtain ⟨I5, hI50, hI5⟩ := S06_scalebounds_wInt 5 (by norm_num)
  obtain ⟨I7, hI70, hI7⟩ := S06_scalebounds_wInt 7 (by norm_num)
  obtain ⟨D7, hD70, hD7⟩ := S06_scalebounds_decay χ 7
  obtain ⟨D11, hD110, hD11⟩ := S06_scalebounds_decay χ 11
  obtain ⟨D8, hD80, hD8⟩ := S06_scalebounds_decay (SchwartzMap.derivCLM ℝ ℝ χ) 8
  have hD8' : ∀ s : ℝ, |deriv χ s| ≤ D8 / (1 + |s|) ^ 8 := fun s => by
    have h := hD8 s
    rwa [SchwartzMap.derivCLM_apply] at h
  set V := volume.real torusBox with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hcpt := S06_scalebounds_boxCompact
  have hfin : volume torusBox < ∞ := hcpt.measure_lt_top
  have hmeas : MeasurableSet torusBox := hcpt.isClosed.measurableSet
  -- the series
  set S : ℝ → E4 → ℝ := fun t η => ∑' j : ℤ, χ (t * (theta η + 2 * π * j)) with hS
  have hθ : ∀ η : E4, theta η ∈ Set.Icc (0 : ℝ) π := fun η =>
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hθc : Continuous theta := by
    unfold theta lam
    exact Real.continuous_arccos.comp (Continuous.div_const (continuous_finsetSum _ fun i _ =>
      Real.continuous_cos.comp (PiLp.continuous_apply 2 _ i)) _)
  have hSc : ∀ t : ℝ, 1 ≤ t → Continuous (S t) := fun t ht =>
    continuous_tsum (fun j => χ.continuous.comp ((hθc.add continuous_const).const_mul t))
      (hu t ht).1 fun j η => (hu t ht).2 _ (hθ η) j
  have hS0 : ∀ t η, 0 ≤ S t η := fun t η => tsum_nonneg fun j => hnn _
  -- `χ(tθ)` on the cube
  have hmain : ∀ (k : ℕ) (D : ℝ), 0 ≤ D → (∀ s : ℝ, |χ s| ≤ D / (1 + |s|) ^ k) →
      ∀ t : ℝ, 1 ≤ t → ∀ η ∈ torusBox,
        χ (t * theta η) ≤ D * 4 ^ k * S06_scalebounds_w k t η := by
    intro k D hD0 hD t ht η hη
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have h1 := S06_scalebounds_thetaLower hη
    have h2 : ‖η‖ / 4 ≤ theta η :=
      (div_le_div_of_nonneg_left (norm_nonneg _) Real.pi_pos Real.pi_le_four).trans h1
    have h3 := mul_le_mul_of_nonneg_left h2 ht0.le
    have h4 : (1 + t * ‖η‖) / 4 ≤ 1 + |t * theta η| := by
      rw [abs_of_nonneg (mul_nonneg ht0.le (hθ η).1)]
      linarith
    have h5 : 0 < (1 + t * ‖η‖) / 4 := by positivity
    refine (le_abs_self _).trans ((hD _).trans ?_)
    refine (div_le_div_of_nonneg_left hD0 (pow_pos h5 k)
      (pow_le_pow_left₀ h5.le h4 k)).trans_eq ?_
    unfold S06_scalebounds_w
    rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv]
  -- the comparison of `χ(tθ)` with `χ(t|η|/2)`
  set E := D8 * 4 ^ 8 * π ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hcmp : ∀ t : ℝ, 1 ≤ t → ∀ η ∈ torusBox,
      |χ (t * theta η) - χ (t * ‖η‖ / 2)| ≤ E / t ^ 2 * S06_scalebounds_w 5 t η := by
    intro t ht η hη
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    set r := t * ‖η‖ with hr
    have hr0 : 0 ≤ r := mul_nonneg ht0.le (norm_nonneg _)
    have hr1 : 0 < 1 + r := by linarith
    have hx : r / 4 ≤ r / 2 := by linarith
    have hy : r / 4 ≤ t * theta η := by
      have h2 : ‖η‖ / 4 ≤ theta η :=
        (div_le_div_of_nonneg_left (norm_nonneg _) Real.pi_pos Real.pi_le_four).trans
          (S06_scalebounds_thetaLower hη)
      have h3 := mul_le_mul_of_nonneg_left h2 ht0.le
      rw [hr]; linarith
    have hder : ∀ s ∈ Set.Ici (r / 4), ‖deriv χ s‖ ≤ D8 * 4 ^ 8 / (1 + r) ^ 8 := by
      intro s hs
      have hs' : r / 4 ≤ s := hs
      have hs0 : 0 ≤ s := le_trans (by positivity) hs'
      have h5 : (1 + r) / 4 ≤ 1 + |s| := by rw [abs_of_nonneg hs0]; linarith
      have h6 : 0 < (1 + r) / 4 := by positivity
      rw [Real.norm_eq_abs]
      refine (hD8' s).trans ((div_le_div_of_nonneg_left hD80 (pow_pos h6 8)
        (pow_le_pow_left₀ h6.le h5 8)).trans_eq ?_)
      rw [div_pow, div_div_eq_mul_div]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun s => χ s)
      (fun s _ => χ.differentiableAt) hder (convex_Ici _) (x := r / 2) (y := t * theta η) hx hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hc := mul_le_mul_of_nonneg_left (S06_scalebounds_thetaCubic hη) ht0.le
    have hc' : |t * theta η - r / 2| ≤ π ^ 2 * (1 + r) ^ 3 / t ^ 2 := by
      have e : t * theta η - r / 2 = t * (theta η - ‖η‖ / 2) := by rw [hr]; ring
      rw [e, abs_mul, abs_of_pos ht0]
      refine hc.trans ?_
      have e2 : t * (π ^ 2 * ‖η‖ ^ 3) = π ^ 2 * r ^ 3 / t ^ 2 := by
        rw [hr]; field_simp
      rw [e2]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 (by linarith) 3) (by positivity))
        (by positivity)
    refine hmvt.trans ((mul_le_mul_of_nonneg_left hc' (by positivity)).trans_eq ?_)
    unfold S06_scalebounds_w
    rw [hE, ← hr]
    field_simp
  -- integrals over the cube
  have hSint : ∀ t : ℝ, 1 ≤ t → IntegrableOn (S t) torusBox := fun t ht =>
    (hSc t ht).continuousOn.integrableOn_compact hcpt
  have hwle : ∀ (m : ℕ) (t : ℝ), 4 < m → 1 ≤ t → ∀ I : ℝ,
      (∫ η, S06_scalebounds_w m t η = I / t ^ 4) → Integrable (S06_scalebounds_w m t) →
      ∫ η in torusBox, S06_scalebounds_w m t η ≤ I / t ^ 4 := by
    intro m t _ ht I hI hint
    refine (setIntegral_le_integral hint (Eventually.of_forall fun η => ?_)).trans_eq hI
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    show 0 ≤ S06_scalebounds_w m t η
    unfold S06_scalebounds_w; positivity
  have ht64 : ∀ t : ℝ, 1 ≤ t → B / t ^ 6 ≤ B / t ^ 4 := fun t ht =>
    div_le_div_of_nonneg_left hB0 (pow_pos (lt_of_lt_of_le one_pos ht) 4)
      (pow_le_pow_right₀ ht (by norm_num))
  set C1 := D7 * 4 ^ 7 * I7 + B * V with hC1
  have hC10 : 0 ≤ C1 := by positivity
  have hIS : ∀ t : ℝ, 1 ≤ t → ∫ η in torusBox, S t η ≤ C1 / t ^ 4 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have hw := (hI7 t ht).1
    have hg : IntegrableOn
        (fun η => D7 * 4 ^ 7 * S06_scalebounds_w 7 t η + B / t ^ 6) torusBox :=
      (hw.integrableOn.const_mul _).add (integrableOn_const hfin.ne)
    refine (setIntegral_mono_on (hSint t ht) hg hmeas fun η hη => ?_).trans ?_
    · exact ((hser t ht _ (hθ η)).2).trans (add_le_add (hmain 7 D7 hD70 hD7 t ht η hη) le_rfl)
    rw [integral_add (hw.integrableOn.const_mul _) (integrableOn_const hfin.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul, ← hV]
    have h1 := mul_le_mul_of_nonneg_left (hwle 7 t (by norm_num) ht I7 (hI7 t ht).2 hw)
      (show 0 ≤ D7 * 4 ^ 7 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (ht64 t ht) hV0
    have e : C1 / t ^ 4 = D7 * 4 ^ 7 * (I7 / t ^ 4) + V * (B / t ^ 4) := by
      rw [hC1]; ring
    linarith
  set C2 := D7 * 4 ^ 7 * I5 + B * (2 * π) ^ 2 * V with hC2
  have hC20 : 0 ≤ C2 := by positivity
  have hIS2 : ∀ t : ℝ, 1 ≤ t → ∫ η in torusBox, ‖η‖ ^ 2 * S t η ≤ C2 / t ^ 6 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have hw := (hI5 t ht).1
    have hg : IntegrableOn (fun η => D7 * 4 ^ 7 / t ^ 2 * S06_scalebounds_w 5 t η
        + (2 * π) ^ 2 * (B / t ^ 6)) torusBox :=
      (hw.integrableOn.const_mul _).add (integrableOn_const hfin.ne)
    have hf : IntegrableOn (fun η => ‖η‖ ^ 2 * S t η) torusBox :=
      ((continuous_norm.pow 2).mul (hSc t ht)).continuousOn.integrableOn_compact hcpt
    refine (setIntegral_mono_on hf hg hmeas fun η hη => ?_).trans ?_
    · have h1 := ((hser t ht _ (hθ η)).2).trans
        (add_le_add (hmain 7 D7 hD70 hD7 t ht η hη) le_rfl)
      refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ?_
      rw [mul_add]
      refine add_le_add ?_ ?_
      · have hr0 : 0 ≤ t * ‖η‖ := mul_nonneg ht0.le (norm_nonneg _)
        have h2 : ‖η‖ ^ 2 ≤ (1 + t * ‖η‖) ^ 2 / t ^ 2 := by
          rw [le_div_iff₀ (pow_pos ht0 2), ← mul_pow, mul_comm ‖η‖]
          exact pow_le_pow_left₀ hr0 (by linarith) 2
        have h3 : 0 ≤ D7 * 4 ^ 7 * S06_scalebounds_w 7 t η := by
          unfold S06_scalebounds_w; positivity
        refine (mul_le_mul_of_nonneg_right h2 h3).trans_eq ?_
        have h4 : (1 + t * ‖η‖) ≠ 0 := by positivity
        unfold S06_scalebounds_w
        field_simp
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (S06_scalebounds_torusNorm hη) 2) (by positivity)
    rw [integral_add (hw.integrableOn.const_mul _) (integrableOn_const hfin.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul, ← hV]
    have h1 := mul_le_mul_of_nonneg_left (hwle 5 t (by norm_num) ht I5 (hI5 t ht).2 hw)
      (show 0 ≤ D7 * 4 ^ 7 / t ^ 2 by positivity)
    have e : C2 / t ^ 6 = D7 * 4 ^ 7 / t ^ 2 * (I5 / t ^ 4)
        + V * ((2 * π) ^ 2 * (B / t ^ 6)) := by
      rw [hC2]; field_simp
    linarith
  -- the constants of the kernel
  have hmom : ∀ j : ℕ, 0 ≤ moment χ j := fun j =>
    setIntegral_nonneg measurableSet_Ioi fun s hs =>
      mul_nonneg (pow_nonneg (le_of_lt hs) _) (hnn s)
  set a4 := 4 * nuStar ^ 2 / moment χ 4 with ha4
  set a2 := 4 * nuStar ^ 2 / (6 * moment χ 2) with ha2
  have ha40 : 0 ≤ a4 := div_nonneg (by positivity) (hmom 4)
  have ha20 : 0 ≤ a2 := div_nonneg (by positivity) (mul_nonneg (by norm_num) (hmom 2))
  set c : ℝ → ℝ := fun t => a4 * t ^ 4 + a2 * t ^ 2 with hc
  have hKhat : ∀ t η, Khat χ t η = c t * S t η := by
    intro t η
    simp only [hc, ha4, ha2, hS, Khat]
    ring
  have hc0 : ∀ t : ℝ, 0 ≤ c t := fun t =>
    add_nonneg (mul_nonneg ha40 (Even.pow_nonneg ⟨2, rfl⟩ _)) (mul_nonneg ha20 (sq_nonneg _))
  have hcle : ∀ t : ℝ, 1 ≤ t → c t ≤ (a4 + a2) * t ^ 4 := by
    intro t ht
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by norm_num : 2 ≤ 4)) ha20
    simp only [hc]
    linarith
  set P := ((2 * π) ^ 4)⁻¹ with hP
  have hP0 : 0 ≤ P := by positivity
  -- the two bounds
  set E1 := P * (a4 * (B * V + E * I5 + D11 * 2 ^ 11 * I5) + a2 * C1) with hE1
  set E2 := P * (a4 + a2) * (2 * C1 + C2 / 2) with hE2
  have hE10 : 0 ≤ E1 := by positivity
  refine ⟨max E1 E2, fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hcosS : ∀ x : Z4, IntegrableOn
      (fun η => Real.cos (inner ℝ (toE x) η) * S t η) torusBox := fun x =>
    ((Real.continuous_cos.comp (continuous_const.inner continuous_id)).mul
      (hSc t ht)).continuousOn.integrableOn_compact hcpt
  have hK : ∀ x : Z4, Klat χ t x
      = P * (c t * ∫ η in torusBox, Real.cos (inner ℝ (toE x) η) * S t η) := by
    intro x
    rw [Klat, ← hP, ← integral_const_mul (c t)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [hKhat]
    ring
  refine ⟨fun x => ?_, fun x => ?_⟩
  · -- the first bound
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left E1 E2) (sq_nonneg t))
    set G : E4 → ℝ := fun η => Real.cos (inner ℝ (toE x) η) * χ (t * ‖η‖ / 2) with hG
    have hGbound : ∀ (k : ℕ) (D : ℝ), 0 ≤ D → (∀ s : ℝ, |χ s| ≤ D / (1 + |s|) ^ k) →
        ∀ η, ‖G η‖ ≤ D * 2 ^ k * S06_scalebounds_w k t η := by
      intro k D hD0 hD η
      have hr0 : 0 ≤ t * ‖η‖ := mul_nonneg ht0.le (norm_nonneg _)
      have h4 : (1 + t * ‖η‖) / 2 ≤ 1 + |t * ‖η‖ / 2| := by
        rw [abs_of_nonneg (by positivity : 0 ≤ t * ‖η‖ / 2)]
        linarith
      have h5 : 0 < (1 + t * ‖η‖) / 2 := by positivity
      rw [hG, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
      refine (hD _).trans ((div_le_div_of_nonneg_left hD0 (pow_pos h5 k)
        (pow_le_pow_left₀ h5.le h4 k)).trans_eq ?_)
      unfold S06_scalebounds_w
      rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv]
    have hGc : Continuous G :=
      (Real.continuous_cos.comp (continuous_const.inner continuous_id)).mul
        (χ.continuous.comp ((continuous_norm.const_mul t).div_const 2))
    have hGint : Integrable G :=
      Integrable.mono' ((hI7 t ht).1.const_mul (D7 * 2 ^ 7)) hGc.aestronglyMeasurable
        (Eventually.of_forall (hGbound 7 D7 hD70 hD7))
    have hkappa : kappa χ (t⁻¹ • toE x) = P * (a4 * t ^ 4 * ∫ η, G η) := by
      set g : E4 → ℝ := fun ξ => Real.cos (inner ℝ (t⁻¹ • toE x) ξ) * χ (‖ξ‖ / 2) with hg
      have hgG : ∀ η, g (t • η) = G η := by
        intro η
        have h1 : inner ℝ (t⁻¹ • toE x) (t • η) = inner ℝ (toE x) η := by
          rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ ht0.ne']
        simp only [hg, hG, h1, norm_smul, Real.norm_of_nonneg ht0.le]
      have h2 : ∫ ξ, g ξ = t ^ 4 * ∫ η, G η := by
        have h := Measure.integral_comp_smul volume g t
        rw [integral_congr_ae (Eventually.of_forall hgG), finrank_euclideanSpace_fin,
          abs_of_pos (by positivity), smul_eq_mul] at h
        rw [h, mul_inv_cancel_left₀ (by positivity)]
      change 4 * nuStar ^ 2 / (moment χ 4 * (2 * π) ^ 4) * ∫ ξ, g ξ = _
      rw [h2, hP, ha4]
      ring
    have hsplit : ∫ η, G η = (∫ η in torusBox, G η) + ∫ η in torusBoxᶜ, G η :=
      (integral_add_compl hmeas hGint).symm
    have hin : |(∫ η in torusBox, Real.cos (inner ℝ (toE x) η) * S t η)
        - ∫ η in torusBox, G η| ≤ (B * V + E * I5) / t ^ 6 := by
      rw [← integral_sub (hcosS x) hGint.integrableOn, ← Real.norm_eq_abs]
      have hw := (hI5 t ht).1
      have hg : IntegrableOn (fun η => B / t ^ 6 + E / t ^ 2 * S06_scalebounds_w 5 t η)
          torusBox := (integrableOn_const hfin.ne).add (hw.integrableOn.const_mul _)
      refine (norm_integral_le_of_norm_le hg ((ae_restrict_iff' hmeas).2
        (Eventually.of_forall fun η hη => ?_))).trans ?_
      · have e : Real.cos (inner ℝ (toE x) η) * S t η - G η
            = Real.cos (inner ℝ (toE x) η) * (S t η - χ (t * ‖η‖ / 2)) := by
          rw [hG]; ring
        rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
        refine (abs_sub_le (S t η) (χ (t * theta η)) _).trans (add_le_add ?_ (hcmp t ht η hη))
        have h := hser t ht _ (hθ η)
        rw [abs_of_nonneg (sub_nonneg.2 h.1)]
        exact sub_le_iff_le_add'.2 h.2
      have hci : Integrable (fun _ : E4 => B / t ^ 6) (volume.restrict torusBox) :=
        integrableOn_const hfin.ne
      rw [integral_add hci (hw.integrableOn.const_mul _),
        integral_const_mul, setIntegral_const, smul_eq_mul, ← hV]
      have h1 := mul_le_mul_of_nonneg_left (hwle 5 t (by norm_num) ht I5 (hI5 t ht).2 hw)
        (show 0 ≤ E / t ^ 2 by positivity)
      have e : (B * V + E * I5) / t ^ 6 = V * (B / t ^ 6) + E / t ^ 2 * (I5 / t ^ 4) := by
        field_simp
      linarith
    have hout : |∫ η in torusBoxᶜ, G η| ≤ D11 * 2 ^ 11 * I5 / t ^ 6 := by
      rw [← Real.norm_eq_abs]
      have hw := (hI5 1 le_rfl).1
      have hg : IntegrableOn (fun η => D11 * 2 ^ 11 / t ^ 6 * S06_scalebounds_w 5 1 η)
          torusBoxᶜ := hw.integrableOn.const_mul _
      refine (norm_integral_le_of_norm_le hg ((ae_restrict_iff' hmeas.compl).2
        (Eventually.of_forall fun η hη => ?_))).trans ?_
      · have hbig : 1 ≤ ‖η‖ := by
          obtain ⟨i, hi⟩ := not_forall.1 (show ¬ ∀ i, η i ∈ Set.Icc (-π) π from hη)
          have h1 : π < |η i| := by
            by_contra h
            exact hi (abs_le.1 (not_lt.1 h))
          have h2 : |η i| ≤ ‖η‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i
          linarith
        refine (hGbound 11 D11 hD110 hD11 η).trans ?_
        have h3 : t ≤ 1 + t * ‖η‖ := by
          have := le_mul_of_one_le_right ht0.le hbig
          linarith
        have h4 : 1 + 1 * ‖η‖ ≤ 1 + t * ‖η‖ := by
          have := mul_le_mul_of_nonneg_right ht (norm_nonneg η)
          linarith
        have h5 : t ^ 6 * (1 + 1 * ‖η‖) ^ 5 ≤ (1 + t * ‖η‖) ^ 11 := by
          rw [show (11 : ℕ) = 6 + 5 from rfl, pow_add]
          exact mul_le_mul (pow_le_pow_left₀ ht0.le h3 6)
            (pow_le_pow_left₀ (by positivity) h4 5) (by positivity) (by positivity)
        have h6 := inv_anti₀ (by positivity) h5
        have e : D11 * 2 ^ 11 / t ^ 6 * S06_scalebounds_w 5 1 η
            = D11 * 2 ^ 11 * (t ^ 6 * (1 + 1 * ‖η‖) ^ 5)⁻¹ := by
          unfold S06_scalebounds_w
          rw [mul_inv]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left h6 (by positivity)
      rw [integral_const_mul]
      have h1 : ∫ η in torusBoxᶜ, S06_scalebounds_w 5 1 η ≤ I5 := by
        refine (setIntegral_le_integral hw (Eventually.of_forall fun η => ?_)).trans_eq ?_
        · show 0 ≤ S06_scalebounds_w 5 1 η
          unfold S06_scalebounds_w; positivity
        rw [(hI5 1 le_rfl).2, one_pow, div_one]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      ring
    have hIc : |∫ η in torusBox, Real.cos (inner ℝ (toE x) η) * S t η| ≤ C1 / t ^ 4 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hSint t ht)
        (Eventually.of_forall fun η => ?_)).trans (hIS t ht)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hS0 t η)]
      exact mul_le_of_le_one_left (hS0 t η) (Real.abs_cos_le_one _)
    set J := ∫ η in torusBox, Real.cos (inner ℝ (toE x) η) * S t η with hJ
    have hdec : Klat χ t x - kappa χ (t⁻¹ • toE x)
        = P * (a4 * t ^ 4 * ((J - ∫ η in torusBox, G η) - ∫ η in torusBoxᶜ, G η)
          + a2 * t ^ 2 * J) := by
      rw [hK x, hkappa, hsplit, ← hJ]
      simp only [hc]
      ring
    have h1 : |(J - ∫ η in torusBox, G η) - ∫ η in torusBoxᶜ, G η|
        ≤ (B * V + E * I5 + D11 * 2 ^ 11 * I5) / t ^ 6 := by
      refine (abs_sub _ _).trans ((add_le_add hin hout).trans_eq ?_)
      ring
    rw [hdec, abs_mul, abs_of_nonneg hP0]
    have h2 : |a4 * t ^ 4 * ((J - ∫ η in torusBox, G η) - ∫ η in torusBoxᶜ, G η)
        + a2 * t ^ 2 * J|
        ≤ a4 * t ^ 4 * ((B * V + E * I5 + D11 * 2 ^ 11 * I5) / t ^ 6)
          + a2 * t ^ 2 * (C1 / t ^ 4) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ a4 * t ^ 4 by positivity)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ a2 * t ^ 2 by positivity)]
        exact mul_le_mul_of_nonneg_left hIc (by positivity)
    refine (mul_le_mul_of_nonneg_left h2 hP0).trans_eq ?_
    rw [hE1]
    field_simp
  · -- the second bound
    have h00 : ∀ η : E4, Real.cos (inner ℝ (toE 0) η) = 1 := by
      intro η
      have e : toE 0 = 0 := by
        ext i; simp [toE]
      rw [e, inner_zero_left, Real.cos_zero]
    have hd : Klat χ t 0 - Klat χ t x
        = P * (c t * ∫ η in torusBox, (1 - Real.cos (inner ℝ (toE x) η)) * S t η) := by
      have h1 : ∫ η in torusBox, Real.cos (inner ℝ (toE 0) η) * S t η
          = ∫ η in torusBox, S t η :=
        integral_congr_ae (Eventually.of_forall fun η => by simp only [h00, one_mul])
      have h2 : ∫ η in torusBox, (1 - Real.cos (inner ℝ (toE x) η)) * S t η
          = (∫ η in torusBox, S t η)
            - ∫ η in torusBox, Real.cos (inner ℝ (toE x) η) * S t η := by
        rw [← integral_sub (hSint t ht) (hcosS x)]
        exact integral_congr_ae (Eventually.of_forall fun η => by simp only; ring)
      rw [hK 0, hK x, h1, h2]
      ring
    set J := ∫ η in torusBox, (1 - Real.cos (inner ℝ (toE x) η)) * S t η with hJ
    have hJ0 : 0 ≤ J := integral_nonneg fun η =>
      mul_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (hS0 t η)
    have hJint : IntegrableOn (fun η => (1 - Real.cos (inner ℝ (toE x) η)) * S t η) torusBox :=
      ((continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.inner continuous_id))).mul (hSc t ht)).continuousOn.integrableOn_compact
        hcpt
    have hJ1 : J ≤ 2 * (C1 / t ^ 4) := by
      have h : J ≤ ∫ η in torusBox, 2 * S t η := by
        refine setIntegral_mono_on hJint ((hSint t ht).const_mul 2) hmeas fun η _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (hS0 t η)
        have := Real.neg_one_le_cos (inner ℝ (toE x) η)
        linarith
      rw [integral_const_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hIS t ht) (by norm_num))
    have hJ2 : J ≤ ‖toE x‖ ^ 2 / 2 * (C2 / t ^ 6) := by
      have hg : IntegrableOn (fun η => ‖toE x‖ ^ 2 / 2 * (‖η‖ ^ 2 * S t η)) torusBox :=
        (((continuous_norm.pow 2).mul (hSc t ht)).continuousOn.integrableOn_compact
          hcpt).const_mul _
      have h : J ≤ ∫ η in torusBox, ‖toE x‖ ^ 2 / 2 * (‖η‖ ^ 2 * S t η) := by
        refine setIntegral_mono_on hJint hg hmeas fun η _ => ?_
        have h1 := Real.one_sub_sq_div_two_le_cos (x := inner ℝ (toE x) η)
        have h2 : (inner ℝ (toE x) η) ^ 2 ≤ (‖toE x‖ * ‖η‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        rw [mul_pow] at h2
        have h3 : 1 - Real.cos (inner ℝ (toE x) η) ≤ ‖toE x‖ ^ 2 / 2 * ‖η‖ ^ 2 := by
          linarith
        exact (mul_le_mul_of_nonneg_right h3 (hS0 t η)).trans_eq (mul_assoc _ _ _)
      rw [integral_const_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hIS2 t ht) (by positivity))
    rw [hd]
    refine ⟨mul_nonneg hP0 (mul_nonneg (hc0 t) hJ0), ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right E1 E2)
      (le_min zero_le_one (by positivity)))
    have hPa : 0 ≤ P * (a4 + a2) := by positivity
    have hstep : ∀ M : ℝ, J ≤ M → P * (c t * J) ≤ P * (a4 + a2) * (t ^ 4 * M) := by
      intro M hM
      have h := mul_le_mul (hcle t ht) hM hJ0 (by positivity)
      refine (mul_le_mul_of_nonneg_left h hP0).trans_eq ?_
      ring
    have hC120 : 0 ≤ C2 / 2 := by positivity
    have h2C1 : 0 ≤ 2 * C1 := by positivity
    rw [mul_min_of_nonneg _ _ (show 0 ≤ E2 by positivity), mul_one]
    refine le_min ?_ ?_
    · refine (hstep _ hJ1).trans ?_
      have e : t ^ 4 * (2 * (C1 / t ^ 4)) = 2 * C1 := by field_simp
      rw [e, hE2]
      exact mul_le_mul_of_nonneg_left (by linarith) hPa
    · refine (hstep _ hJ2).trans ?_
      have e : t ^ 4 * (‖toE x‖ ^ 2 / 2 * (C2 / t ^ 6))
          = C2 / 2 * (‖toE x‖ ^ 2 / t ^ 2) := by field_simp
      rw [e, hE2, mul_assoc (P * (a4 + a2))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hPa

end D4
