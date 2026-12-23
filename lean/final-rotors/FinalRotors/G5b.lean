/-
The heat kernel lemma: five statements as `def ... : Prop` and the proofs that they give the lemma.

  statement      uses
  shiftAverage   heatKernelFacts, heatDiff
  lowFreq        heatKernelFacts, heatDiff
  heatIdentity   heatKernelFacts
  heatSecond     heatKernelFacts, heatDiff
  (composed here) pigeonholeApprox, heatKernelFacts

The torus is `Z²/p Z[i]` with `Q = |p|`. In the uniform bounds it is used with `p = q̄` and
`γ = i v_q / q`.
-/
import FinalRotors.Ready
import FinalRotors.C

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex MeasureTheory

/-- `h_s * f`. -/
noncomputable def hconv (s : ℝ) (f : Z2 → ℝ) (x : Z2) : ℝ := ∑' z : Z2, heat s z * f (x - z)

/-- `ξ = A + G`, `G = ∇g = gradF g` (C.lean). -/
def xiF (A : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ) : Fin 2 → Z2 → ℝ := fun i x => A i x + gradF g i x

/-- The component `i` of `∇ Div ξ`. -/
def gradDiv (ξ : Fin 2 → Z2 → ℝ) (i : Fin 2) : Z2 → ℝ := fun x => divg ξ (x + unitStep i) - divg ξ x

/-- The premises of the heat kernel lemma. `⟨G⟩ = 0` is the periodicity of `g`. -/
structure HeatData (p : Z2) (γ θ : ℂ) (c0 : ℝ) (A : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ) : Prop where
  p0 : p ≠ 0
  c0pos : 0 < c0
  c0le : c0 ≤ 1
  dioph : ∀ w : Z2, 0 < ‖toC w‖ → ‖toC w‖ ≤ ‖toC p‖ ^ ((1 : ℝ) / 6) →
    c0 * ‖toC w‖ ^ (-(2 : ℝ)) ≤ distZi (γ * toC w)
  perA : Periodic p A
  perg : ∀ x z, g (x + mulG p z) = g x
  sol : ∀ x, divg A x = 0
  frac : FracClass (fun x => θ + γ * (starRingEnd ℂ) (toC x)) A
  small : ∀ i x, |xiF A g i x| ≤ 1 / 2

/-- `B` is at least `1 + ‖A‖_∞ + ‖G‖_∞`. -/
def SupB (A : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ) (B : ℝ) : Prop := ∀ i j x y, 1 + |A i x| + |gradF g j y| ≤ B

/-- `t = n - γ ȳ`. The proof takes the circulation `τ_y A - A + t`, the expansion identity, the four shifts
`±y, ±iy`, the `ℓ¹` norm of the first differences and summation by parts. -/
def shiftAverage : Prop :=
  ∃ C : ℝ, ∀ (p : Z2) (γ θ : ℂ) (c0 : ℝ) (A : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ), HeatData p γ θ c0 A g →
    ∀ B : ℝ, SupB A g B → ∀ s : ℝ, 1 ≤ s → ∀ y n : Z2,
      toC n - γ * (starRingEnd ℂ) (toC y) ≠ 0 → ‖toC n - γ * (starRingEnd ℂ) (toC y)‖ ≤ 1 →
      ∀ i x, |hconv s (xiF A g i) x| ≤ C * (‖toC n - γ * (starRingEnd ℂ) (toC y)‖
        + B ^ 2 * ‖toC y‖ / (Real.sqrt s * ‖toC n - γ * (starRingEnd ℂ) (toC y)‖))

/-- -/
def heatDecay : Prop :=
  ∃ C : ℝ, ∀ (p : Z2) (γ θ : ℂ) (c0 : ℝ) (A : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ), HeatData p γ θ c0 A g →
    ∀ B : ℝ, SupB A g B → ∀ s : ℝ, 1 ≤ s → s ≤ ‖toC p‖ ^ 2 →
      ∀ i x, |hconv s (xiF A g i) x| ≤ C * (B ^ 2 / c0 * s ^ (-((1 : ℝ) / 16)))

/-- `h_{Q²} * G` is bounded. The text uses orthogonality for the mean square of `G`, together with
the sum of squared heat multipliers at time `Q²`; the proof in G5bLow.lean bounds the periodised kernel instead. -/
def lowFreq : Prop :=
  ∃ C : ℝ, ∀ (p : Z2) (γ θ : ℂ) (c0 : ℝ) (A : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ), HeatData p γ θ c0 A g →
    ∀ i x, |hconv (‖toC p‖ ^ 2) (gradF g i) x| ≤ C

/-- `G = h_T * G - ∫₀^T (∇ Div h_s) * ξ ds`. -/
def heatIdentity : Prop :=
  ∀ (A : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ), (∀ x, divg A x = 0) → (∀ i x, |xiF A g i x| ≤ 1 / 2) →
    (∃ M : ℝ, ∀ i x, |gradF g i x| ≤ M) → ∀ T : ℝ, 0 ≤ T → ∀ i x,
      IntervalIntegrable (fun s => hconv s (gradDiv (xiF A g) i) x) volume 0 T ∧
      gradF g i x = hconv T (gradF g i) x - ∫ s in (0 : ℝ)..T, hconv s (gradDiv (xiF A g) i) x

/-- The second differences have `ℓ¹` norm `O(1/s)`, half of the time is used on `ξ`. -/
def heatSecond : Prop :=
  ∃ C : ℝ, ∀ ξ : Fin 2 → Z2 → ℝ, (∀ i x, |ξ i x| ≤ 1 / 2) → ∀ i x,
    (∀ s : ℝ, 0 ≤ s → |hconv s (gradDiv ξ i) x| ≤ C) ∧
    (∀ s M : ℝ, 2 ≤ s → (∀ j y, |hconv (s / 2) (ξ j) y| ≤ M) → |hconv s (gradDiv ξ i) x| ≤ C / s * M)

/-- The heat kernel lemma. -/
def lemHeat : Prop :=
  ∃ C : ℝ, ∀ (p : Z2) (γ θ : ℂ) (c0 : ℝ) (A : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ), HeatData p γ θ c0 A g →
    ∀ i j x y, |A i x| + |gradF g j y| ≤ C * Real.log (2 / c0)

/-! ### The compositions -/

theorem abs_hconv_le (hk : heatKernelFacts) {s M : ℝ} (hs : 0 ≤ s) {f : Z2 → ℝ} (hf : ∀ z, |f z| ≤ M)
    (x : Z2) : |hconv s f x| ≤ M := by
  obtain ⟨h0, h1⟩ := hk.2.2.1 s hs
  have hle : ∀ z, ‖heat s z * f (x - z)‖ ≤ heat s z * M := fun z => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 z)]
    exact mul_le_mul_of_nonneg_left (hf _) (h0 z)
  have hsn : Summable fun z => ‖heat s z * f (x - z)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (h1.summable.mul_right M)
  calc |hconv s f x| = ‖∑' z, heat s z * f (x - z)‖ := by rw [Real.norm_eq_abs]; rfl
    _ ≤ ∑' z, ‖heat s z * f (x - z)‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' z, heat s z * M := Summable.tsum_le_tsum hle hsn (h1.summable.mul_right M)
    _ = M := by rw [tsum_mul_right, h1.tsum_eq, one_mul]

theorem distZi_le (z : ℂ) (n : Z2) : distZi z ≤ ‖z - toC n‖ := by
  unfold distZi
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  have h : ∀ (a : ℝ) (k : ℤ), (a - round a) * (a - round a) ≤ (a - k) * (a - k) := fun a k => by
    have := sq_le_sq.2 (round_le a k)
    nlinarith [this]
  have e1 : (toC n).re = (n 0 : ℝ) := by simp [toC]
  have e2 : (toC n).im = (n 1 : ℝ) := by simp [toC]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    e1, e2]
  ring_nf
  nlinarith [h z.re (n 0), h z.im (n 1)]

theorem heatDecay_of (h1 : shiftAverage) (hp : pigeonholeApprox) (hk : heatKernelFacts) : heatDecay := by
  obtain ⟨C1, hC1⟩ := h1
  refine ⟨max 4 (12 * max C1 0), fun p γ θ c0 A g d B hB s hs hsT i x => ?_⟩
  have hs0 : (0 : ℝ) < s := by linarith
  have hB1 : 1 ≤ B := by
    have := hB 0 0 0 0
    have := abs_nonneg (A 0 0)
    have := abs_nonneg (gradF g 0 0)
    linarith
  have hBc : 1 ≤ B ^ 2 / c0 := by
    rw [le_div_iff₀ d.c0pos, one_mul]
    nlinarith [d.c0le]
  set r : ℝ := s ^ ((1 : ℝ) / 16) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hs0 _
  have hrinv : s ^ (-((1 : ℝ) / 16)) = r⁻¹ := by rw [Real.rpow_neg hs0.le]
  have h16 : r ^ 16 = s := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    norm_num
  rw [hrinv]
  rcases lt_or_ge r 8 with hsmall | hbig
  · have h := abs_hconv_le hk hs0.le (fun z => d.small i z) x
    have h8 : (1 : ℝ) / 8 ≤ r⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hr0 hsmall.le
    have : (4 : ℝ) * (1 * (1 / 8)) ≤ max 4 (12 * max C1 0) * (B ^ 2 / c0 * r⁻¹) :=
      mul_le_mul (le_max_left _ _) (mul_le_mul hBc h8 (by norm_num) (by positivity)) (by norm_num)
        (le_trans (by norm_num) (le_max_left _ _))
    linarith
  · set K : ℕ := ⌊r⌋₊ with hK
    have hK8 : 8 ≤ K := Nat.le_floor (by exact_mod_cast hbig)
    have hKr : (K : ℝ) ≤ r := Nat.floor_le hr0.le
    have hrK : r / 2 ≤ (K : ℝ) := by
      have := Nat.lt_floor_add_one r
      rw [← hK] at this
      linarith
    obtain ⟨y, n, hy0, hyK, hyn, -⟩ := hp γ K (by omega)
    set t : ℂ := toC n - γ * (starRingEnd ℂ) (toC y) with ht
    have htn : ‖t‖ = ‖γ * (starRingEnd ℂ) (toC y) - toC n‖ := norm_sub_rev _ _
    have hyr : ‖toC y‖ ≤ 2 * r := le_trans hyK (by linarith)
    have htr : ‖t‖ ≤ 4 / r := by
      rw [htn]
      refine le_trans hyn ?_
      rw [div_le_div_iff₀ (by positivity) hr0]
      linarith
    have hQ0 : (0 : ℝ) ≤ ‖toC p‖ := norm_nonneg _
    have hr8 : r ^ 8 ≤ ‖toC p‖ := by
      have : (r ^ 8) ^ 2 ≤ ‖toC p‖ ^ 2 := by
        rw [← pow_mul]
        norm_num [h16]
        exact hsT
      exact (pow_le_pow_iff_left₀ (by positivity) hQ0 two_ne_zero).1 this
    have h224 : (2 : ℝ) ^ 24 ≤ ‖toC p‖ := by
      refine le_trans ?_ hr8
      have : (8 : ℝ) ^ 8 ≤ r ^ 8 := by gcongr
      norm_num at this ⊢
      exact this
    have hyQ : ‖toC y‖ ≤ ‖toC p‖ ^ ((1 : ℝ) / 6) := by
      have h18 : r ≤ ‖toC p‖ ^ ((1 : ℝ) / 8) := by
        have h := Real.rpow_le_rpow (by positivity) hr8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
          show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h
      have h124 : (2 : ℝ) ≤ ‖toC p‖ ^ ((1 : ℝ) / 24) := by
        have h := Real.rpow_le_rpow (by positivity) h224 (by norm_num : (0 : ℝ) ≤ 1 / 24)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((24 : ℕ) : ℝ) * (1 / 24) = 1 by norm_num, Real.rpow_one] at h
      have hpos : (0 : ℝ) < ‖toC p‖ := lt_of_lt_of_le (by positivity) h224
      calc ‖toC y‖ ≤ 2 * r := hyr
        _ ≤ ‖toC p‖ ^ ((1 : ℝ) / 24) * ‖toC p‖ ^ ((1 : ℝ) / 8) :=
          mul_le_mul h124 h18 hr0.le (Real.rpow_nonneg hQ0 _)
        _ = ‖toC p‖ ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_add hpos]
          norm_num
    have hw : toC ![y 0, -y 1] = (starRingEnd ℂ) (toC y) := by
      apply Complex.ext <;> simp [toC]
    have hwn : ‖toC ![y 0, -y 1]‖ = ‖toC y‖ := by rw [hw, Complex.norm_conj]
    have hdio := d.dioph ![y 0, -y 1] (by rwa [hwn]) (by rwa [hwn])
    rw [hwn, hw] at hdio
    have htlow : c0 / (4 * r ^ 2) ≤ ‖t‖ := by
      rw [htn]
      refine le_trans ?_ (le_trans hdio (distZi_le _ n))
      rw [Real.rpow_neg hy0.le, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hy0 _) ?_) d.c0pos.le
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [hyr, hy0]
    have htpos : 0 < ‖t‖ := lt_of_lt_of_le (by have := d.c0pos; positivity) htlow
    have ht1 : ‖t‖ ≤ 1 := le_trans htr (by rw [div_le_one hr0]; linarith)
    refine le_trans (hC1 p γ θ c0 A g d B hB s hs y n (norm_pos_iff.1 htpos) ht1 i x) ?_
    rw [← ht]
    have hsq : Real.sqrt s = r ^ 8 := by
      rw [← h16, show r ^ 16 = (r ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hc0 := d.c0pos
    have hsecond : B ^ 2 * ‖toC y‖ / (Real.sqrt s * ‖t‖) ≤ 8 * (B ^ 2 / c0) * r⁻¹ := by
      have hden : r ^ 8 * (c0 / (4 * r ^ 2)) ≤ Real.sqrt s * ‖t‖ := by
        rw [hsq]
        exact mul_le_mul_of_nonneg_left htlow (by positivity)
      have hdpos : 0 < r ^ 8 * (c0 / (4 * r ^ 2)) := by positivity
      refine le_trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hyr (sq_nonneg _)) hdpos hden) ?_
      have e : B ^ 2 * (2 * r) / (r ^ 8 * (c0 / (4 * r ^ 2))) = 8 * (B ^ 2 / c0) * (r⁻¹) ^ 5 := by
        field_simp
        ring
      rw [e]
      have hr1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have : (r⁻¹) ^ 5 ≤ r⁻¹ := pow_le_of_le_one (by positivity) hr1 (by norm_num)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hfirst : ‖t‖ ≤ 4 * (B ^ 2 / c0) * r⁻¹ := by
      refine le_trans htr ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hsum : ‖t‖ + B ^ 2 * ‖toC y‖ / (Real.sqrt s * ‖t‖) ≤ 12 * (B ^ 2 / c0 * r⁻¹) := by
      nlinarith [hfirst, hsecond]
    have hnn : 0 ≤ ‖t‖ + B ^ 2 * ‖toC y‖ / (Real.sqrt s * ‖t‖) := by positivity
    calc C1 * (‖t‖ + B ^ 2 * ‖toC y‖ / (Real.sqrt s * ‖t‖))
        ≤ max C1 0 * (12 * (B ^ 2 / c0 * r⁻¹)) :=
          mul_le_mul (le_max_left _ _) hsum hnn (le_max_right _ _)
      _ = 12 * max C1 0 * (B ^ 2 / c0 * r⁻¹) := by ring
      _ ≤ max 4 (12 * max C1 0) * (B ^ 2 / c0 * r⁻¹) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- `∫₂^T min(1/2, K s^{-1/16}) ds / s ≤ 8 log K + 16`. -/
theorem integral_decay_le {f : ℝ → ℝ} {C K T : ℝ} (hC : 0 ≤ C) (hK : 1 ≤ K) (hT : 2 ≤ T)
    (hint : IntervalIntegrable f volume 2 T)
    (h1 : ∀ s, 2 ≤ s → s ≤ T → |f s| ≤ C / s * (1 / 2))
    (h2 : ∀ s, 2 ≤ s → s ≤ T → |f s| ≤ C / s * (K * s ^ (-((1 : ℝ) / 16)))) :
    |∫ s in (2 : ℝ)..T, f s| ≤ C * (8 * Real.log K + 16) := by
  set a : ℝ := min T (max 2 (K ^ 16)) with ha
  have ha2 : 2 ≤ a := le_min hT (le_max_left _ _)
  have haT : a ≤ T := min_le_left _ _
  have hi1 : IntervalIntegrable f volume 2 a := hint.mono_set (by
    rw [Set.uIcc_of_le ha2, Set.uIcc_of_le hT]
    exact Set.Icc_subset_Icc le_rfl haT)
  have hi2 : IntervalIntegrable f volume a T := hint.mono_set (by
    rw [Set.uIcc_of_le haT, Set.uIcc_of_le hT]
    exact Set.Icc_subset_Icc ha2 le_rfl)
  have h0a : (0 : ℝ) < a := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have first : |∫ s in (2 : ℝ)..a, f s| ≤ C * (8 * Real.log K) := by
    have hg : IntervalIntegrable (fun s : ℝ => C / 2 * s⁻¹) volume 2 a :=
      (intervalIntegral.intervalIntegrable_inv (fun s hs => by
        rw [Set.uIcc_of_le ha2] at hs
        exact ne_of_gt (lt_of_lt_of_le two_pos hs.1)) continuousOn_id).const_mul _
    have h := intervalIntegral.norm_integral_le_of_norm_le ha2
      (Filter.Eventually.of_forall fun s (hs : s ∈ Set.Ioc (2 : ℝ) a) => by
        rw [Real.norm_eq_abs]
        refine le_trans (h1 s hs.1.le (hs.2.trans haT)) (le_of_eq ?_)
        ring) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_inv_of_pos two_pos h0a] at h
    refine le_trans h ?_
    have hK16 : (1 : ℝ) ≤ K ^ 16 := one_le_pow₀ hK
    have hle : a / 2 ≤ K ^ 16 := by
      have : a ≤ max 2 (K ^ 16) := min_le_right _ _
      have : max 2 (K ^ 16) ≤ 2 * K ^ 16 := max_le (by linarith) (by linarith)
      linarith
    have hl : Real.log (a / 2) ≤ 16 * Real.log K := by
      refine le_trans (Real.log_le_log (by positivity) hle) (le_of_eq ?_)
      rw [Real.log_pow]
      norm_num
    calc C / 2 * Real.log (a / 2) ≤ C / 2 * (16 * Real.log K) := mul_le_mul_of_nonneg_left hl (by linarith)
      _ = C * (8 * Real.log K) := by ring
  have second : |∫ s in a..T, f s| ≤ C * 16 := by
    rcases le_or_gt (max 2 (K ^ 16)) T with hcase | hcase
    · have hae : a = max 2 (K ^ 16) := min_eq_right hcase
      have h0not : (0 : ℝ) ∉ Set.uIcc a T := by
        rw [Set.uIcc_of_le haT]
        exact fun h => absurd h.1 (not_le.2 h0a)
      have hg : IntervalIntegrable (fun s : ℝ => C * K * s ^ (-((17 : ℝ) / 16))) volume a T :=
        (intervalIntegral.intervalIntegrable_rpow (Or.inr h0not)).const_mul _
      have h := intervalIntegral.norm_integral_le_of_norm_le haT
        (Filter.Eventually.of_forall fun s (hs : s ∈ Set.Ioc a T) => by
          have hs2 : 2 ≤ s := ha2.trans hs.1.le
          have hs0 : (0 : ℝ) < s := by linarith
          rw [Real.norm_eq_abs]
          refine le_trans (h2 s hs2 hs.2) (le_of_eq ?_)
          rw [show (-((17 : ℝ) / 16)) = -((1 : ℝ) / 16) + (-1) by norm_num, Real.rpow_add hs0,
            Real.rpow_neg_one]
          ring) hg
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by norm_num, h0not⟩),
        show (-((17 : ℝ) / 16)) + 1 = -((1 : ℝ) / 16) by norm_num] at h
      refine le_trans h ?_
      have hTp : 0 ≤ T ^ (-((1 : ℝ) / 16)) := Real.rpow_nonneg (by linarith) _
      have hKa : K * a ^ (-((1 : ℝ) / 16)) ≤ 1 := by
        have hK0 : (0 : ℝ) < K := by linarith
        have : K ≤ a ^ ((1 : ℝ) / 16) := by
          have h := Real.rpow_le_rpow (by positivity) (show K ^ 16 ≤ a by rw [hae]; exact le_max_right _ _)
            (by norm_num : (0 : ℝ) ≤ 1 / 16)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul hK0.le,
            show ((16 : ℕ) : ℝ) * (1 / 16) = 1 by norm_num, Real.rpow_one] at h
        rw [Real.rpow_neg h0a.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h0a _)]
        exact this
      have e : C * K * ((T ^ (-((1 : ℝ) / 16)) - a ^ (-((1 : ℝ) / 16))) / (-((1 : ℝ) / 16)))
          = C * 16 * (K * a ^ (-((1 : ℝ) / 16)) - K * T ^ (-((1 : ℝ) / 16))) := by ring
      rw [e]
      have : 0 ≤ K * T ^ (-((1 : ℝ) / 16)) := mul_nonneg (by linarith) hTp
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    · have hae : a = T := min_eq_left hcase.le
      rw [hae, intervalIntegral.integral_same, abs_zero]
      positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  refine le_trans (abs_add_le _ _) ?_
  linarith

/-- A periodic field takes finitely many values. -/
theorem HeatData.bounds {p : Z2} {γ θ : ℂ} {c0 : ℝ} {A : Fin 2 → Z2 → ℝ} {g : Z2 → ℝ}
    (d : HeatData p γ θ c0 A g) : ∃ MA MG : ℝ, (∀ k w, |A k w| ≤ MA) ∧ (∀ k w, |gradF g k w| ≤ MG) ∧
      MA ≤ 1 / 2 + MG ∧ ∀ H, (∀ k w, |gradF g k w| ≤ H) → MG ≤ H := by
  set N : ℤ := p 0 ^ 2 + p 1 ^ 2 with hN
  have hN0 : 0 < N := by
    have : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact d.p0 (funext fun k => by fin_cases k <;> simp [h.1, h.2])
    rcases this with h | h <;> rw [hN] <;> positivity
  set red : Z2 → Z2 := fun w k => w k % N with hred
  have hdec : ∀ w : Z2, ∃ z, w = red w + mulG p z := fun w => by
    refine ⟨mulG ![p 0, -p 1] (fun k => w k / N), funext fun k => ?_⟩
    have h := Int.emod_add_mul_ediv (w k) N
    fin_cases k <;> simp [mulG, hred] at h ⊢ <;> rw [hN] at h ⊢ <;> linear_combination -h
  have hgred : ∀ (w e : Z2), g (w + e) = g (red w + e) := fun w e => by
    obtain ⟨z, hz⟩ := hdec w
    conv_lhs => rw [hz, add_right_comm]
    exact d.perg _ _
  have hGred : ∀ k w, gradF g k w = gradF g k (red w) := fun k w => by
    have h0 := hgred w 0
    simp only [add_zero] at h0
    simp only [gradF, hgred w (unitStep k), h0]
  have hAred : ∀ k w, A k w = A k (red w) := fun k w => by
    obtain ⟨z, hz⟩ := hdec w
    conv_lhs => rw [hz]
    exact d.perA _ _ _
  set box : Finset Z2 := Fintype.piFinset fun _ => Finset.Ico 0 N with hbox
  have hmem : ∀ w, red w ∈ box := fun w => by
    rw [hbox, Fintype.mem_piFinset]
    exact fun k => Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hN0.ne', Int.emod_lt_of_pos _ hN0⟩
  have hne : (Finset.univ ×ˢ box : Finset (Fin 2 × Z2)).Nonempty :=
    ⟨(0, red 0), Finset.mem_product.2 ⟨Finset.mem_univ _, hmem 0⟩⟩
  have hA : ∀ k w, |A k w| ≤ (Finset.univ ×ˢ box).sup' hne fun a => |A a.1 a.2| := fun k w => by
    rw [hAred]
    exact Finset.le_sup' (fun a : Fin 2 × Z2 => |A a.1 a.2|) (b := (k, red w))
      (Finset.mem_product.2 ⟨Finset.mem_univ _, hmem w⟩)
  have hG : ∀ k w, |gradF g k w| ≤ (Finset.univ ×ˢ box).sup' hne fun a => |gradF g a.1 a.2| := fun k w => by
    rw [hGred]
    exact Finset.le_sup' (fun a : Fin 2 × Z2 => |gradF g a.1 a.2|) (b := (k, red w))
      (Finset.mem_product.2 ⟨Finset.mem_univ _, hmem w⟩)
  refine ⟨_, _, hA, hG, Finset.sup'_le hne _ fun a _ => ?_, fun H hH =>
    Finset.sup'_le hne _ fun a _ => hH a.1 a.2⟩
  have e : A a.1 a.2 = xiF A g a.1 a.2 - gradF g a.1 a.2 := by simp [xiF]
  rw [e]
  exact (abs_sub _ _).trans (add_le_add (d.small _ _) (hG _ _))

/-- The time integral split at time `2`. -/
theorem abs_gradF_le (hk : heatKernelFacts) (h4 : heatIdentity) {p : Z2} {γ θ : ℂ} {c0 : ℝ}
    {A : Fin 2 → Z2 → ℝ} {g : Z2 → ℝ} (d : HeatData p γ θ c0 A g) {c3 c5 K T : ℝ}
    (hc5 : 1 ≤ c5) (hK1 : 1 ≤ K) (hT0 : 0 ≤ T) (hbdd' : ∃ M : ℝ, ∀ i x, |gradF g i x| ≤ M)
    (hlow : ∀ i x, |hconv T (gradF g i) x| ≤ c3)
    (hsec : ∀ i x, (∀ s : ℝ, 0 ≤ s → |hconv s (gradDiv (xiF A g) i) x| ≤ c5) ∧
      (∀ s M : ℝ, 2 ≤ s → (∀ j y, |hconv (s / 2) (xiF A g j) y| ≤ M) →
        |hconv s (gradDiv (xiF A g) i) x| ≤ c5 / s * M))
    (hdecay : ∀ s : ℝ, 2 ≤ s → s ≤ T → ∀ j y, |hconv (s / 2) (xiF A g j) y| ≤ K * s ^ (-((1 : ℝ) / 16))) :
    ∀ k w, |gradF g k w| ≤ c3 + c5 * (18 + 8 * Real.log K) := by
  intro k w
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  obtain ⟨hint, hid⟩ := h4 A g d.sol d.small hbdd' T hT0 k w
  set f : ℝ → ℝ := fun s => hconv s (gradDiv (xiF A g) k) w with hf
  have hbdd : ∀ s, 0 ≤ s → |f s| ≤ c5 := (hsec k w).1
  have hshort : ∀ b, 0 ≤ b → b ≤ 2 → |∫ s in (0 : ℝ)..b, f s| ≤ 2 * c5 := fun b hb hb2 => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := c5) (f := f) (a := 0) (b := b)
      (fun s hs => by
        rw [Set.uIoc_of_le hb] at hs
        rw [Real.norm_eq_abs]
        exact hbdd s hs.1.le)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hb] at h
    exact h.trans (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hb2 (by linarith))
  have hI : |∫ s in (0 : ℝ)..T, f s| ≤ c5 * (18 + 8 * Real.log K) := by
    rcases le_or_gt T 2 with hT2 | hT2
    · refine (hshort T hT0 hT2).trans ?_
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · have hi1 : IntervalIntegrable f volume 0 2 := hint.mono_set (by
        rw [Set.uIcc_of_le two_pos.le, Set.uIcc_of_le hT0]
        exact Set.Icc_subset_Icc le_rfl hT2.le)
      have hi2 : IntervalIntegrable f volume 2 T := hint.mono_set (by
        rw [Set.uIcc_of_le hT2.le, Set.uIcc_of_le hT0]
        exact Set.Icc_subset_Icc two_pos.le le_rfl)
      have htail : |∫ s in (2 : ℝ)..T, f s| ≤ c5 * (8 * Real.log K + 16) := by
        refine integral_decay_le (by linarith) hK1 hT2.le hi2 (fun s hs _ => ?_) (fun s hs hsT => ?_)
        · exact (hsec k w).2 s (1 / 2) hs
            (fun a b => abs_hconv_le hk (by linarith) (fun z => d.small a z) b)
        · exact (hsec k w).2 s _ hs (hdecay s hs hsT)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      refine le_trans (abs_add_le _ _) ?_
      refine (add_le_add (hshort 2 two_pos.le le_rfl) htail).trans (le_of_eq ?_)
      ring
  rw [hid]
  exact le_trans (abs_sub _ _) (add_le_add (hlow k w) hI)

/-- From `B ≤ α + 32 c₅ log B - 16 c₅ log c₀` to `B ≤ C log (2 / c₀)`. -/
theorem le_log_two_div {B α c5 c0 : ℝ} (hα : 0 ≤ α) (hc5 : 1 ≤ c5) (hB : 1 ≤ B) (hc0 : 0 < c0)
    (hc1 : c0 ≤ 1) (h : B ≤ α + 32 * c5 * Real.log B - 16 * c5 * Real.log c0) :
    B ≤ ((2 * α + 64 * c5 * Real.log (64 * c5)) / Real.log 2 + 32 * c5) * Real.log (2 / c0) := by
  have hβ0 : (0 : ℝ) < 64 * c5 := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hlogB : Real.log B ≤ B / (64 * c5) + Real.log (64 * c5) - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hB0 hβ0)
    rw [Real.log_div hB0.ne' hβ0.ne'] at h
    linarith
  have h2 : 32 * c5 * Real.log B ≤ B / 2 + 32 * c5 * Real.log (64 * c5) := by
    have h := mul_le_mul_of_nonneg_left hlogB (show (0 : ℝ) ≤ 32 * c5 by linarith)
    have e : 32 * c5 * (B / (64 * c5) + Real.log (64 * c5) - 1)
        = B / 2 + 32 * c5 * Real.log (64 * c5) - 32 * c5 := by
      field_simp
      ring
    rw [e] at h
    linarith
  have hlc : Real.log c0 ≤ 0 := Real.log_nonpos hc0.le hc1
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.log_div two_ne_zero hc0.ne']
  set E : ℝ := 2 * α + 64 * c5 * Real.log (64 * c5) with hE
  have hE0 : 0 ≤ E := by
    have : 0 ≤ Real.log (64 * c5) := Real.log_nonneg (by linarith)
    have : 0 ≤ 64 * c5 * Real.log (64 * c5) := mul_nonneg hβ0.le this
    rw [hE]
    linarith
  have e : (E / Real.log 2 + 32 * c5) * (Real.log 2 - Real.log c0)
      = E - 32 * c5 * Real.log c0 + (E / Real.log 2 * (-Real.log c0) + 32 * c5 * Real.log 2) := by
    field_simp
    ring
  rw [e]
  have h3 : 0 ≤ E / Real.log 2 * (-Real.log c0) := mul_nonneg (div_nonneg hE0 hl2.le) (by linarith)
  have h4 : 0 ≤ 32 * c5 * Real.log 2 := mul_nonneg (by linarith) hl2.le
  linarith

theorem lemHeat_of (h2 : heatDecay) (h3 : lowFreq) (h4 : heatIdentity) (h5 : heatSecond)
    (hk : heatKernelFacts) : lemHeat := by
  obtain ⟨C2, hC2⟩ := h2
  obtain ⟨C3, hC3⟩ := h3
  obtain ⟨C5, hC5⟩ := h5
  obtain ⟨c2, hc2C, hc21⟩ : ∃ c : ℝ, C2 ≤ c ∧ 1 ≤ c := ⟨_, le_max_left C2 1, le_max_right _ _⟩
  obtain ⟨c3, hc3C, hc30⟩ : ∃ c : ℝ, C3 ≤ c ∧ 0 ≤ c := ⟨_, le_max_left C3 0, le_max_right _ _⟩
  obtain ⟨c5, hc5C, hc51⟩ : ∃ c : ℝ, C5 ≤ c ∧ 1 ≤ c := ⟨_, le_max_left C5 1, le_max_right _ _⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 3 / 2 + 2 * c3 + 36 * c5 + 16 * c5 * Real.log (2 * c2) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by
    have : 0 ≤ 16 * c5 * Real.log (2 * c2) :=
      mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
    rw [hα]
    linarith
  refine ⟨(2 * α + 64 * c5 * Real.log (64 * c5)) / Real.log 2 + 32 * c5,
    fun p γ θ c0 A g d i j x y => ?_⟩
  obtain ⟨MA, MG, hA, hG, hMAG, hsup⟩ := d.bounds
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + MA + MG := ⟨_, rfl⟩
  have hMA0 : 0 ≤ MA := le_trans (abs_nonneg _) (hA 0 0)
  have hMG0 : 0 ≤ MG := le_trans (abs_nonneg _) (hG 0 0)
  have hB1 : 1 ≤ B := by linarith
  have hSup : SupB A g B := fun a b u v => by linarith [hA a u, hG b v]
  have hc0 := d.c0pos
  have hBc : 1 ≤ B ^ 2 / c0 := by
    rw [le_div_iff₀ hc0, one_mul]
    nlinarith [d.c0le]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * c2 * (B ^ 2 / c0) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : (2 : ℝ) * 1 * 1 ≤ 2 * c2 * (B ^ 2 / c0) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc21 (by norm_num)) hBc (by norm_num) (by linarith)
    linarith
  have hGH : ∀ k w, |gradF g k w| ≤ c3 + c5 * (18 + 8 * Real.log K) := by
    refine abs_gradF_le hk h4 d hc51 hK1 (sq_nonneg ‖toC p‖) ⟨MG, hG⟩
      (fun k w => (hC3 p γ θ c0 A g d k w).trans hc3C) (fun k w => ?_) (fun s hs hsT a b => ?_)
    · have hsec := hC5 (xiF A g) d.small k w
      refine ⟨fun s hs => (hsec.1 s hs).trans hc5C, fun s M hs hM => ?_⟩
      have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 0)
      exact (hsec.2 s M hs hM).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hc5C (by linarith)) hM0)
    · have hs0 : (0 : ℝ) < s := by linarith
      refine (hC2 p γ θ c0 A g d B hSup (s / 2) (by linarith) (by linarith) a b).trans ?_
      have hhalf : (s / 2) ^ (-((1 : ℝ) / 16)) ≤ 2 * s ^ (-((1 : ℝ) / 16)) := by
        rw [Real.div_rpow hs0.le (by norm_num), div_le_iff₀ (Real.rpow_pos_of_pos two_pos _)]
        have h2p : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-((1 : ℝ) / 16)) := by
          have : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-((1 : ℝ) / 16)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          rw [Real.rpow_neg_one] at this
          linarith
        have := mul_le_mul_of_nonneg_left h2p (Real.rpow_nonneg hs0.le (-((1 : ℝ) / 16)))
        linarith
      have hpos : 0 ≤ (s / 2) ^ (-((1 : ℝ) / 16)) := Real.rpow_nonneg (by linarith) _
      calc C2 * (B ^ 2 / c0 * (s / 2) ^ (-((1 : ℝ) / 16)))
          ≤ c2 * (B ^ 2 / c0 * (2 * s ^ (-((1 : ℝ) / 16)))) :=
            mul_le_mul hc2C (mul_le_mul_of_nonneg_left hhalf (by linarith))
              (mul_nonneg (by linarith) hpos) (by linarith)
        _ = K * s ^ (-((1 : ℝ) / 16)) := by rw [hK]; ring
  have hMGH := hsup _ hGH
  have hlogKe : Real.log K = Real.log (2 * c2) + 2 * Real.log B - Real.log c0 := by
    have hB0 : (0 : ℝ) < B := by linarith
    rw [hK, Real.log_mul (mul_pos two_pos (by linarith)).ne' (by positivity),
      Real.log_div (by positivity) hc0.ne', Real.log_pow]
    push_cast
    ring
  have hBfin : B ≤ α + 32 * c5 * Real.log B - 16 * c5 * Real.log c0 := by
    have e : 3 / 2 + 2 * (c3 + c5 * (18 + 8 * Real.log K))
        = α + 32 * c5 * Real.log B - 16 * c5 * Real.log c0 - c5 * 0 := by
      rw [hlogKe, hα]
      ring
    linarith
  refine le_trans ?_ (le_log_two_div hα0 hc51 hB1 hc0 d.c0le hBfin)
  linarith [hA i x, hG j y]

end FinalRotors

#print axioms FinalRotors.heatDecay_of
#print axioms FinalRotors.lemHeat_of
