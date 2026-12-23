/-
Symmetry in final rotors: the assembly of the second cost estimate. After the cost identity, the
corrections cost a multiple of `|corr| (1 + 𝓛)` at each edge, and what is left are the three products of the
half error estimate.
-/
import FinalRotors.K3
import FinalRotors.M0
import FinalRotors.R0

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

namespace K3Assembly

/-- The correction term at one edge, for weights of total mass one: `a` and `b` are the weighted means of
`A + κ` and of `B - κ/2`. -/
theorem corr_le {α : Type*} (w d A B : α → ℝ) (κ Cs P a b : ℝ) (w0 : ∀ i, 0 ≤ w i) (wsum : HasSum w 1)
    (wd : HasSum (fun i => w i * d i) P) (hA : ∀ i, w i * |A i| ≤ w i * (Cs * (2 + d i)))
    (hB : ∀ i, |B i| ≤ 2 + |A i| / 2) (hκ : |κ| ≤ 1) (ha : HasSum (fun i => w i * (A i + κ)) a)
    (hb : HasSum (fun i => w i * (B i - κ / 2)) b) :
    |κ * (b - a / 2 + κ / 2)| ≤ |κ| * (3 + 2 * Cs + Cs * P) := by
  have h : HasSum (fun i => w i * (B i - A i / 2)) (b - a / 2 + κ * 1) :=
    ((hb.sub (ha.div_const 2)).add (wsum.mul_left κ)).congr_fun fun i => by ring
  have bnd : HasSum (fun i => w i * (2 + 2 * Cs + Cs * d i)) ((2 + 2 * Cs) * 1 + Cs * P) :=
    ((wsum.mul_left (2 + 2 * Cs)).add (wd.mul_left Cs)).congr_fun fun i => by ring
  have le : ∀ i, ‖w i * (B i - A i / 2)‖ ≤ w i * (2 + 2 * Cs + Cs * d i) := by
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0 i)]
    have h1 : |B i - A i / 2| ≤ 2 + |A i| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_two]
      linarith only [hB i]
    refine (mul_le_mul_of_nonneg_left h1 (w0 i)).trans ?_
    linarith only [hA i]
  have m := tsum_of_norm_bounded bnd le
  rw [h.tsum_eq, Real.norm_eq_abs] at m
  have m' : |b - a / 2 + κ / 2| ≤ 3 + 2 * Cs + Cs * P := by
    have e : b - a / 2 + κ / 2 = (b - a / 2 + κ * 1) - κ / 2 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_two]
    linarith only [m, hκ]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left m' (abs_nonneg _)

/-- The correction term of the cost identity at one edge. The losses at scale `s` are summed with the weights
at scale one, `R0` being the ratio of the two weights. -/
theorem vertex_corr {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (X : Sys) (Cst σ : ℝ) (s : Scale)
    (one : Bool) (lam ζ : ℂ) (x : Z2) (Cs R0 : ℝ) (Cs0 : 0 ≤ Cs)
    (w0 : ∀ k ℓ, 0 ≤ wt_a Cst σ s one ζ k ℓ)
    (wz : ∀ k ℓ, ¬ Compatible k ℓ → wt_a Cst σ s one ζ k ℓ = 0)
    (wz1 : ∀ k ℓ, ¬ Compatible k ℓ → wt_a Cst σ .one one ζ k ℓ = 0)
    (wsum : HasSum (fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2) 1)
    (ratio : ∀ k ℓ, Compatible k ℓ → wt_a Cst σ s one ζ k ℓ ≤ R0 * wt_a Cst σ .one one ζ k ℓ)
    (cur : ∀ k ℓ, Compatible k ℓ → (∃ n : ℕ, lossS T R X lam ζ x k ℓ = n) ∧
      ∀ d, |stepVal X.E x d - Eref T lam ζ x k d| ≤ Cs * (1 + Real.sqrt (lossS T R X lam ζ x k ℓ)))
    (sum1 : Summable fun a : Z2 × Z2 => wt_a Cst σ .one one ζ a.1 a.2 * lossS T R X lam ζ x a.1 a.2)
    (d : Fin 4) (hκ : |corr lam q m d| ≤ 1) :
    |corr lam q m d * ((rfTrue X x d - rftil T R Cst σ s one ζ x d)
        - (stepVal X.E x d - Etil T Cst σ s one ζ x d) / 2 + corr lam q m d / 2)|
      ≤ |corr lam q m d| * (3 + 2 * Cs
        + Cs * (R0 * ∑' a : Z2 × Z2, wt_a Cst σ .one one ζ a.1 a.2 * lossS T R X lam ζ x a.1 a.2)) := by
  set κ : ℝ := corr lam q m d with hk
  set w : Z2 × Z2 → ℝ := fun a => wt_a Cst σ s one ζ a.1 a.2 with hw
  set D : Z2 × Z2 → ℝ := fun a => lossS T R X lam ζ x a.1 a.2 with hD
  have D0 : ∀ a : Z2 × Z2, Compatible a.1 a.2 → 0 ≤ D a := by
    intro a h
    obtain ⟨n, hn⟩ := (cur _ _ h).1
    simp only [hD, hn]
    exact Nat.cast_nonneg n
  have nn : ∀ a, 0 ≤ w a * D a := by
    intro a
    by_cases h : Compatible a.1 a.2
    · exact mul_nonneg (w0 _ _) (D0 a h)
    · simp only [hw, wz _ _ h, zero_mul, le_refl]
  have le1 : ∀ a, w a * D a ≤ R0 * (wt_a Cst σ .one one ζ a.1 a.2 * D a) := by
    intro a
    by_cases h : Compatible a.1 a.2
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ratio _ _ h) (D0 a h)
    · simp only [hw, wz _ _ h, wz1 _ _ h, zero_mul, mul_zero, le_refl]
  have sD : Summable fun a => w a * D a := (sum1.mul_left R0).of_nonneg_of_le nn le1
  have P1 : ∑' a, w a * D a ≤ R0 * ∑' a : Z2 × Z2, wt_a Cst σ .one one ζ a.1 a.2 * D a := by
    rw [← tsum_mul_left]
    exact sD.tsum_le_tsum le1 (sum1.mul_left R0)
  set A : Z2 × Z2 → ℝ := fun a => stepVal X.E x d - Eref T lam ζ x a.1 d with hA
  set B : Z2 × Z2 → ℝ := fun a =>
    rfTrue X x d - (pdir d (R.Ta a.1 a.2 x) - stepVal (T.E ζ a.1) x d / 2) + κ / 2 with hB
  have eA : ∀ a : Z2 × Z2, A a + κ = stepVal X.E x d - stepVal (T.E ζ a.1) x d := by
    intro a
    simp only [hA, Eref, ← hk]
    ring
  have Ab : ∀ a, w a * |A a| ≤ w a * (Cs * (2 + D a)) := by
    intro a
    by_cases h : Compatible a.1 a.2
    · refine mul_le_mul_of_nonneg_left (((cur _ _ h).2 d).trans ?_) (w0 _ _)
      have h0 := D0 a h
      have r : Real.sqrt (D a) ≤ 1 + D a := by
        rw [Real.sqrt_le_left (by linarith only [h0])]
        nlinarith only [h0]
      exact mul_le_mul_of_nonneg_left (by simp only [hD] at r ⊢; linarith only [r]) Cs0
    · simp only [hw, wz _ _ h, zero_mul, le_refl]
  have Bb : ∀ a, |B a| ≤ 2 + |A a| / 2 := by
    intro a
    have e : B a = (pdir d (X.arrow x) - pdir d (R.Ta a.1 a.2 x)) - A a / 2 := by
      simp only [hA, hB, Eref, ← hk, rfTrue]
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h1 := (abs_sub (pdir d (X.arrow x)) (pdir d (R.Ta a.1 a.2 x))).trans
      (add_le_add (M0.abs_pdir_le _ _) (M0.abs_pdir_le _ _))
    rw [abs_div, abs_two]
    linarith only [h1]
  -- the two weighted means converge
  have sE : Summable fun a : Z2 × Z2 => w a * stepVal (T.E ζ a.1) x d := by
    refine Summable.of_norm_bounded (g := fun a => (|stepVal X.E x d| + |κ| + 2 * Cs) * w a + Cs * (w a * D a))
      ((wsum.summable.mul_left _).add (sD.mul_left Cs)) fun a => ?_
    have e : stepVal (T.E ζ a.1) x d = stepVal X.E x d - κ - A a := by
      linear_combination (eA a)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ w a from w0 _ _), e]
    have h1 : |stepVal X.E x d - κ - A a| ≤ |stepVal X.E x d| + |κ| + |A a| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    refine (mul_le_mul_of_nonneg_left h1 (w0 _ _)).trans ?_
    linarith only [Ab a]
  have sp : Summable fun a : Z2 × Z2 => w a * pdir d (R.Ta a.1 a.2 x) := by
    refine Summable.of_norm_bounded wsum.summable fun a => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ w a from w0 _ _)]
    exact mul_le_of_le_one_right (w0 _ _) (M0.abs_pdir_le _ _)
  have ha : HasSum (fun a => w a * (A a + κ)) (stepVal X.E x d - Etil T Cst σ s one ζ x d) := by
    have h := (wsum.mul_left (stepVal X.E x d)).sub sE.hasSum
    rw [mul_one] at h
    exact h.congr_fun fun a => by rw [eA a]; ring
  have hb : HasSum (fun a => w a * (B a - κ / 2)) (rfTrue X x d - rftil T R Cst σ s one ζ x d) := by
    have sr : HasSum (fun a : Z2 × Z2 => w a * (pdir d (R.Ta a.1 a.2 x) - stepVal (T.E ζ a.1) x d / 2))
        (rftil T R Cst σ s one ζ x d) :=
      ((sp.sub (sE.div_const 2)).congr fun a => by ring).hasSum
    have h := (wsum.mul_left (rfTrue X x d)).sub sr
    rw [mul_one] at h
    exact h.congr_fun fun a => by simp only [hB]; ring
  refine (corr_le w D A B κ Cs _ _ _ (fun a => w0 _ _) wsum sD.hasSum Ab Bb hκ ha hb).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_left P1 Cs0]) (abs_nonneg _)

/-- A finite sum of losses over a finite set of vertices, as a real number. -/
theorem dsum_toReal {q m : Z2} (T : TorusFields q m) (Cst σ : ℝ) (s : Scale) (one : Bool) (lam θ : ℂ)
    (loss : ℂ → Z2 → Z2 → Z2 → ℝ) (Ω : Finset Z2)
    (nn : ∀ x ∈ Ω, ∀ a : Z2 × Z2,
      0 ≤ wt_a Cst σ s one (zetaAt T lam θ x) a.1 a.2 * loss (zetaAt T lam θ x) x a.1 a.2)
    (fin : DsumOf T Cst σ s one lam θ loss Ω ≠ ⊤) :
    (∀ x ∈ Ω, Summable fun a : Z2 × Z2 =>
      wt_a Cst σ s one (zetaAt T lam θ x) a.1 a.2 * loss (zetaAt T lam θ x) x a.1 a.2) ∧
    (DsumOf T Cst σ s one lam θ loss Ω).toReal = ∑ x ∈ Ω, ∑' a : Z2 × Z2,
      wt_a Cst σ s one (zetaAt T lam θ x) a.1 a.2 * loss (zetaAt T lam θ x) x a.1 a.2 := by
  have e : DsumOf T Cst σ s one lam θ loss Ω = ∑ x ∈ Ω, ∑' a : Z2 × Z2, ENNReal.ofReal
      (wt_a Cst σ s one (zetaAt T lam θ x) a.1 a.2 * loss (zetaAt T lam θ x) x a.1 a.2) :=
    Finset.tsum_subtype' Ω fun x => ∑' a : Z2 × Z2, ENNReal.ofReal
      (wt_a Cst σ s one (zetaAt T lam θ x) a.1 a.2 * loss (zetaAt T lam θ x) x a.1 a.2)
  rw [e] at fin
  have fx := ENNReal.sum_ne_top.1 fin
  refine ⟨fun x hx => (ENNReal.summable_toReal (fx x hx)).congr fun a => ENNReal.toReal_ofReal (nn x hx a), ?_⟩
  rw [e, ENNReal.toReal_sum fx]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [ENNReal.tsum_toReal_eq fun a => ENNReal.ofReal_ne_top]
  exact tsum_congr fun a => ENNReal.toReal_ofReal (nn x hx a)

end K3Assembly

open K3Assembly in
/-- The difference of the two sums of stack losses is the trial sum, up to `σ²` times the sizes. -/
theorem k3_assembly_holds : k3_assembly := by
  intro hsplit hhalf hstack _ hup hlow hcorr c0 Cu C hc0
  obtain ⟨Cst₀, H⟩ := hhalf c0 Cu C hc0
  refine ⟨Cst₀, fun Cst hC hCst => ?_⟩
  obtain ⟨Kh, C1, hC1, σh, σh0, Hh⟩ := H Cst hC hCst
  obtain ⟨σs, σs0, Hs⟩ := hsplit c0 Cu Cst hc0 hCst
  obtain ⟨Cs, Cs0, hcur⟩ := hstack
  obtain ⟨Cw, Cw0, hw⟩ := hup
  obtain ⟨cw, cw0, hl⟩ := hlow
  set M : ℝ := 8 * ((3 + 2 * Cs) + Cs * (Cw / cw)) with hM
  have R00 : 0 ≤ Cw / cw := div_nonneg Cw0.le cw0.le
  have M00 : 0 ≤ M := mul_nonneg (by norm_num) (add_nonneg (by linarith only [Cs0]) (mul_nonneg Cs0 R00))
  refine ⟨max Kh 0 + M, C1, hC1, min (min σh σs) (min 1 (1 / (2 * (Cst + 1)))),
    lt_min (lt_min σh0 σs0) (lt_min one_pos (by positivity)), fun σ hσ hσle => ?_⟩
  have le1 : σ ≤ 1 := hσle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have le2 : σ ≤ 1 / (2 * (Cst + 1)) := hσle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have half : Cst * σ ^ 2 ≤ 1 / 2 := by
    have h1 : σ ^ 2 ≤ σ := by nlinarith only [hσ, le1]
    have h2 : Cst * σ ≤ Cst * (1 / (2 * (Cst + 1))) := mul_le_mul_of_nonneg_left le2 hCst
    have h3 : Cst * (1 / (2 * (Cst + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith only [hCst]
    exact (mul_le_mul_of_nonneg_left h1 hCst).trans (h2.trans h3)
  obtain ⟨Qh, HQh⟩ := Hh σ hσ (hσle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨Qs, HQs⟩ := Hs σ hσ (hσle.trans ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨max Qh Qs, fun one lam q m hA hQ T R hU θ c L hL X hX Ω hΩ s hs F => ?_⟩
  have q5 : 5 ≤ ‖toC q‖ := hA.1
  have q0 : q ≠ 0 := by
    intro h
    have : toC q = 0 := by rw [h]; apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at q5
    linarith only [q5]
  have N25 : 25 ≤ NN q := by
    unfold NN
    rw [Complex.normSq_eq_norm_sq]
    nlinarith only [q5]
  have N0 : 0 < NN q := by linarith only [N25]
  -- the vertices of `Ω` and their neighbours lie in the square of the system
  have inB : ∀ x ∈ Ω, x ∈ boxAt c (L + 2 * C1 * ‖toC q‖ + 2) ∧
      ∀ d, x + step d ∈ boxAt c (L + 2 * C1 * ‖toC q‖ + 2) := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hΩ hx
    have p : 0 ≤ C1 * ‖toC q‖ := mul_nonneg hC1 (norm_nonneg _)
    refine ⟨⟨by linarith only [h1, p], by linarith only [h2, p], by linarith only [h3, p],
      by linarith only [h4, p]⟩, fun d => ?_⟩
    have e : ∀ i, -1 ≤ (step d i : ℝ) ∧ (step d i : ℝ) ≤ 1 := by
      intro i
      fin_cases d <;> fin_cases i <;> norm_num [step]
    obtain ⟨a0, a1⟩ := e 0
    obtain ⟨b0, b1⟩ := e 1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Int.cast_add]
    · linarith only [h1, p, a0]
    · linarith only [h2, p, a1]
    · linarith only [h3, p, b0]
    · linarith only [h4, p, b1]
  have split := HQs one lam q m hA ((le_max_right _ _).trans hQ) T R hU θ _ X hX Ω inB s hs
  have halves := HQh one lam q m hA ((le_max_left _ _).trans hQ) T R hU θ c L hL X hX Ω hΩ s hs F
  have cur := fun x (hx : x ∈ Ω) k ℓ (h : Compatible k ℓ) =>
    hcur q m q0 T R _ lam θ X hX x (inB x hx).1 (inB x hx).2 k ℓ h
  -- the losses at scale one converge
  have weights := fun (s' : Scale) (ζ : ℂ) => hw Cst σ hCst hσ le1 half s' one ζ
  have w0 : ∀ s' ζ k ℓ, 0 ≤ wt_a Cst σ s' one ζ k ℓ := fun s' ζ k ℓ => ((weights s' ζ).1 k ℓ).1
  have wz : ∀ s' ζ k ℓ, ¬ Compatible k ℓ → wt_a Cst σ s' one ζ k ℓ = 0 :=
    fun s' ζ k ℓ => ((weights s' ζ).1 k ℓ).2
  have fin := (sumsFinite_holds Cu q m (by linarith only [q5]) T R hU X Cst σ hσ hCst half .one one lam θ
    Ω Ω.finite_toSet).2.1
  obtain ⟨sum1, D1⟩ := dsum_toReal T Cst σ .one one lam θ (fun ζ x k ℓ => lossS T R X lam ζ x k ℓ) Ω
    (fun x hx a => by
      by_cases h : Compatible a.1 a.2
      · obtain ⟨n, hn⟩ := (cur x hx _ _ h).1
        rw [hn]
        exact mul_nonneg (w0 _ _ _ _) (Nat.cast_nonneg n)
      · rw [wz _ _ _ _ h, zero_mul]) fin
  set P : Z2 → ℝ := fun x => ∑' a : Z2 × Z2,
    wt_a Cst σ .one one (zetaAt T lam θ x) a.1 a.2 * lossS T R X lam (zetaAt T lam θ x) x a.1 a.2 with hP
  -- the two weights
  have allow : Allowed s 1 := Or.inr ⟨rfl, by rcases hs with rfl | rfl <;> exact fun h => nomatch h⟩
  have sv : 0 ≤ sval σ s := by
    rcases hs with rfl | rfl
    · exact hσ.le
    · exact zero_le_one
  have ratio : ∀ ζ k ℓ, Compatible k ℓ →
      wt_a Cst σ s one ζ k ℓ ≤ Cw / cw * wt_a Cst σ .one one ζ k ℓ := by
    intro ζ k ℓ h
    have up := (((weights s ζ).2.2.2.2.2 1 allow).1 k ℓ)
    have up' := (le_add_of_nonneg_right (mul_nonneg sv (norm_nonneg _))).trans up
    have low := (hl Cst σ hCst hσ le1 half one ζ k ℓ h).2.1
    refine up'.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ cw0]
    have := mul_le_mul_of_nonneg_left low Cw0.le
    linarith only [this]
  have edge : ∀ x ∈ Ω, ∀ d : Fin 4,
      |corr lam q m d * ((rfTrue X x d - rftil T R Cst σ s one (zetaAt T lam θ x) x d)
          - (stepVal X.E x d - Etil T Cst σ s one (zetaAt T lam θ x) x d) / 2 + corr lam q m d / 2)|
        ≤ 2 * σ ^ 2 / NN q * (3 + 2 * Cs + Cs * (Cw / cw * P x)) := by
    intro x hx d
    have κ0 : |corr lam q m d| ≤ 2 * σ ^ 2 / NN q := by
      refine ((hcorr q m T q0 lam θ x 0 0).2.2.1 d).trans (div_le_div_of_nonneg_right ?_ N0.le)
      refine hA.2.2.2.1.trans ?_
      have : σ ^ 3 ≤ σ ^ 2 := pow_le_pow_of_le_one hσ.le le1 (by norm_num)
      linarith only [this]
    have κ1 : |corr lam q m d| ≤ 1 := by
      refine κ0.trans ?_
      have : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le le1
      rw [div_le_one N0]
      linarith only [this, N25]
    have P0 : 0 ≤ P x := by
      refine tsum_nonneg fun a => ?_
      by_cases h : Compatible a.1 a.2
      · obtain ⟨n, hn⟩ := (cur x hx _ _ h).1
        rw [hn]
        exact mul_nonneg (w0 _ _ _ _) (Nat.cast_nonneg n)
      · rw [wz _ _ _ _ h, zero_mul]
    refine (vertex_corr T R X Cst σ s one lam (zetaAt T lam θ x) x Cs (Cw / cw) Cs0 (w0 _ _) (wz _ _)
      (wz _ _) (weights s _).2.1 (ratio _) (cur x hx) (sum1 x hx) d κ1).trans ?_
    exact mul_le_mul_of_nonneg_right κ0
      (add_nonneg (by linarith only [Cs0]) (mul_nonneg Cs0 (mul_nonneg R00 P0)))
  -- the identity
  rw [split]
  set c1 : Z2 → ℝ := fun x => ∑ d : Fin 4,
    corr lam q m d * ((rfTrue X x d - rftil T R Cst σ s one (zetaAt T lam θ x) x d)
      - (stepVal X.E x d - Etil T Cst σ s one (zetaAt T lam θ x) x d) / 2 + corr lam q m d / 2) with hc1
  set p1 : Z2 → ℝ := fun x => ∑ d : Fin 4, (stepVal X.E x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
    * (F.rft x d - rftil T R Cst σ s one (zetaAt T lam θ x) x d) with hp1
  set p2 : Z2 → ℝ := fun x => ∑ d : Fin 4, (stepVal F.Et x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
    * ((pdir d (X.arrow x) - stepVal X.E x d / 2) - rftil T R Cst σ s one (zetaAt T lam θ x) x d) with hp2
  set p3 : Z2 → ℝ := fun x => ∑ d : Fin 4, (stepVal F.Et x d - Etil T Cst σ s one (zetaAt T lam θ x) x d)
    * (F.rft x d - rftil T R Cst σ s one (zetaAt T lam θ x) x d) with hp3
  have key : (-∑ x ∈ Ω, ∑ d : Fin 4,
        (stepVal X.E x d - Etil T Cst σ s one (zetaAt T lam θ x) x d - corr lam q m d)
          * (rfTrue X x d - rftil T R Cst σ s one (zetaAt T lam θ x) x d + corr lam q m d / 2))
      - F.TsumS X Ω = ∑ x ∈ Ω, (c1 x - (p1 x + p2 x - p3 x)) := by
    unfold TrialFields.TsumS
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hc1, hp1, hp2, hp3, Fin.sum_univ_four, rfTrue]
    ring
  rw [key]
  have each : ∀ x ∈ Ω, |c1 x - (p1 x + p2 x - p3 x)|
      ≤ 4 * (2 * σ ^ 2 / NN q * (3 + 2 * Cs + Cs * (Cw / cw * P x))) + (|p1 x| + |p2 x| + |p3 x|) := by
    intro x hx
    refine (abs_sub _ _).trans (add_le_add ?_ ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun d _ => edge x hx d).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum each).trans ?_)
  rw [Finset.sum_add_distrib]
  have D1' : ∑ x ∈ Ω, P x = (DsumOf T Cst σ .one one lam θ (fun ζ x k ℓ => lossS T R X lam ζ x k ℓ) Ω).toReal :=
    D1.symm
  have corrSum : ∑ x ∈ Ω, 4 * (2 * σ ^ 2 / NN q * (3 + 2 * Cs + Cs * (Cw / cw * P x)))
      = σ ^ 2 * (8 * (3 + 2 * Cs)) * ((Ω.card : ℝ) / NN q)
        + σ ^ 2 * (8 * (Cs * (Cw / cw))) * ((∑ x ∈ Ω, P x) / NN q) := by
    have e : ∀ x, 4 * (2 * σ ^ 2 / NN q * (3 + 2 * Cs + Cs * (Cw / cw * P x)))
        = σ ^ 2 * (8 * (3 + 2 * Cs)) / NN q + σ ^ 2 * (8 * (Cs * (Cw / cw))) / NN q * P x :=
      fun x => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  set D1s : ℝ := (DsumOf T Cst σ .one one lam θ (fun ζ x k ℓ => lossS T R X lam ζ x k ℓ) Ω).toReal
  set D32 : ℝ := (DsumOf T Cst σ .thirtytwo one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ)
    (boxAt c (L + 2 * C1 * ‖toC q‖))).toReal
  set V : ℝ := ((boxAt c L).ncard : ℝ) / NN q with hV
  have D10 : 0 ≤ D1s := ENNReal.toReal_nonneg
  have D320 : 0 ≤ D32 := ENNReal.toReal_nonneg
  have V0 : 0 ≤ V := div_nonneg (Nat.cast_nonneg _) N0.le
  have card : (Ω.card : ℝ) / NN q ≤ V := by
    refine div_le_div_of_nonneg_right ?_ N0.le
    have h := Set.ncard_le_ncard hΩ (boxAt_finite c L)
    rw [Set.ncard_coe_finset] at h
    exact_mod_cast h
  have D1N : (∑ x ∈ Ω, P x) / NN q ≤ D1s := by
    rw [D1', div_le_iff₀ N0]
    exact le_mul_of_one_le_right D10 (by linarith only [N25])
  have σ0 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have t1 := mul_le_mul_of_nonneg_left card
    (mul_nonneg σ0 (by linarith only [Cs0] : 0 ≤ 8 * (3 + 2 * Cs)))
  have t2 := mul_le_mul_of_nonneg_left D1N
    (mul_nonneg σ0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (mul_nonneg Cs0 R00)))
  have S0 : 0 ≤ σ ^ 2 * (D1s + D32 + V) := mul_nonneg σ0 (by linarith only [D10, D320, V0])
  have t3 : Kh * σ ^ 2 * (D1s + D32 + V) ≤ max Kh 0 * (σ ^ 2 * (D1s + D32 + V)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) S0
  have t4 : σ ^ 2 * (8 * (3 + 2 * Cs)) * V + σ ^ 2 * (8 * (Cs * (Cw / cw))) * D1s
      ≤ M * (σ ^ 2 * (D1s + D32 + V)) := by
    have a1 : 0 ≤ σ ^ 2 * (8 * (3 + 2 * Cs)) * (D1s + D32) :=
      mul_nonneg (mul_nonneg σ0 (by linarith only [Cs0])) (add_nonneg D10 D320)
    have a2 : 0 ≤ σ ^ 2 * (8 * (Cs * (Cw / cw))) * (D32 + V) :=
      mul_nonneg (mul_nonneg σ0 (mul_nonneg (by norm_num) (mul_nonneg Cs0 R00))) (add_nonneg D320 V0)
    rw [hM]
    linarith only [a1, a2]
  rw [corrSum]
  refine (add_le_add (add_le_add t1 t2) halves).trans ?_
  have fin' : (max Kh 0 + M) * σ ^ 2 * (D1s + D32 + V)
      = max Kh 0 * (σ ^ 2 * (D1s + D32 + V)) + M * (σ ^ 2 * (D1s + D32 + V)) := by ring
  rw [fin']
  linarith only [t3, t4]

end FinalRotors

#print axioms FinalRotors.k3_assembly_holds
