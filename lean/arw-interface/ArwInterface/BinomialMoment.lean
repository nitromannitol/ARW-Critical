/-
The centred sum of `N` independent indicators of events of one probability `q` has `p`-th
absolute moment at most a constant, which depends on `p` only, times `max 1 (N q)` to the power
`p / 2`. The proof bounds the exponential moments of the sum at the scale
`(max 1 (N q)) ^ (-1/2)` and compares the power `y ^ p` with the exponential.
-/
import ArwInterface.SpatialPieces

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace ArwInterface

/-- For `y ≥ 0` and `p > 0`, the power `y ^ p` is at most `p ^ p * exp y`. -/
private lemma rpow_le_pow_mul_exp {p y : ℝ} (hp : 0 < p) (hy : 0 ≤ y) :
    y ^ p ≤ p ^ p * Real.exp y := by
  have hp0 : p ≠ 0 := hp.ne'
  have h1 : y / p ≤ Real.exp (y / p) := by linarith [Real.add_one_le_exp (y / p)]
  calc y ^ p = (p * (y / p)) ^ p := by rw [mul_div_cancel₀ y hp0]
    _ = p ^ p * (y / p) ^ p := Real.mul_rpow hp.le (div_nonneg hy hp.le)
    _ ≤ p ^ p * Real.exp (y / p) ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hy hp.le) h1 hp.le)
        (Real.rpow_nonneg hp.le _)
    _ = p ^ p * Real.exp y := by rw [← Real.exp_mul, mul_comm (y / p), mul_div_cancel₀ y hp0]

/-- The exponential moment of one centred indicator: for `|t| ≤ 1` it is at most
`exp (q t²)`, where `q` is the probability of the event. -/
private lemma exp_moment_single {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} {q t : ℝ} (hA : MeasurableSet A) (hq : P.real A = q)
    (ht : |t| ≤ 1) :
    Integrable (fun ω => Real.exp (t * (A.indicator (fun _ => (1 : ℝ)) ω - q))) P ∧
      ∫ ω, Real.exp (t * (A.indicator (fun _ => (1 : ℝ)) ω - q)) ∂P ≤ Real.exp (q * t ^ 2) := by
  have hq0 : 0 ≤ q := by rw [← hq]; exact measureReal_nonneg
  set c := Real.exp (-(t * q)) with hc
  -- The exponential takes the value `c` off the event and `c * exp t` on it.
  have heq : (fun ω => Real.exp (t * (A.indicator (fun _ => (1 : ℝ)) ω - q)))
      = fun ω => c + c * (Real.exp t - 1) * A.indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    by_cases h : ω ∈ A
    · simp only [Set.indicator_of_mem h, hc]
      have : t * (1 - q) = -(t * q) + t := by ring
      rw [this, Real.exp_add]; ring
    · simp only [Set.indicator_of_notMem h, hc]
      have : t * (0 - q) = -(t * q) := by ring
      rw [this]; ring
  have hint : Integrable (fun ω => c * (Real.exp t - 1) * A.indicator (fun _ => (1 : ℝ)) ω) P :=
    ((integrable_const (1 : ℝ)).indicator hA).const_mul _
  rw [heq]
  refine ⟨(integrable_const _).add hint, ?_⟩
  rw [integral_add (integrable_const _) hint, integral_const, integral_const_mul,
    integral_indicator_const _ hA, hq]
  simp only [probReal_univ, smul_eq_mul, one_mul, mul_one]
  calc c + c * (Real.exp t - 1) * q = c * (q * (Real.exp t - 1) + 1) := by ring
    _ ≤ c * Real.exp (q * (Real.exp t - 1)) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = Real.exp (q * (Real.exp t - 1 - t)) := by
      rw [hc, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (q * t ^ 2) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (le_trans (le_abs_self _) (Real.abs_exp_sub_one_sub_id_le ht)) hq0)

/-- The moments of a centred sum of independent indicators of one probability. -/
theorem BinomialMoment_holds : BinomialMoment := by
  intro p hp
  have hpp : 0 ≤ p ^ p := Real.rpow_nonneg (by linarith) _
  refine ⟨2 * Real.exp 1 * p ^ p, mul_nonneg (by positivity) hpp, ?_⟩
  intro Ω _ P _ N A q hA hind hq
  set X : Fin N → Ω → ℝ := fun r ω => (A r).indicator (fun _ => (1 : ℝ)) ω - q
  have hmeasX : ∀ r, Measurable (X r) := fun r => (measurable_const.indicator (hA r)).sub_const q
  have hindX : iIndepFun X P := by
    have := (hind.iIndepFun_indicator (β := ℝ) (m := inferInstance)).comp (fun _ x => x - q)
      (fun _ => measurable_id.sub_const q)
    exact this
  -- Independence turns the exponential moment of the sum into a product.
  have hexp : ∀ t : ℝ, |t| ≤ 1 → (N : ℝ) * (q * t ^ 2) ≤ 1 →
      Integrable (fun ω => Real.exp (t * ∑ r, X r ω)) P ∧
        ∫ ω, Real.exp (t * ∑ r, X r ω) ∂P ≤ Real.exp 1 := by
    intro t ht htN
    have h1 := fun r => exp_moment_single (P := P) (hA r) (hq r) ht
    have hint := hindX.integrable_exp_mul_sum hmeasX (s := Finset.univ) (fun r _ => (h1 r).1)
    have hm := hindX.mgf_sum hmeasX Finset.univ (t := t)
    simp only [Finset.sum_apply] at hint
    refine ⟨hint, ?_⟩
    have hprod : ∫ ω, Real.exp (t * ∑ r, X r ω) ∂P = ∏ r, mgf (X r) P t := by
      rw [← hm]; simp only [mgf, Finset.sum_apply]
    rw [hprod]
    calc ∏ r, mgf (X r) P t ≤ ∏ _r : Fin N, Real.exp (q * t ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun r _ => (h1 r).2)
      _ = Real.exp ((N : ℝ) * (q * t ^ 2)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 htN
  set V := max 1 ((N : ℝ) * q) with hV
  have hV1 : 1 ≤ V := by rw [hV]; exact le_max_left _ _
  have hV0 : 0 < V := by linarith
  have hs : 0 < √V := Real.sqrt_pos.2 hV0
  set θ := (√V)⁻¹ with hθ
  have hθ1 : |θ| ≤ 1 := by
    rw [hθ, abs_of_pos (inv_pos.2 hs)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hV1)
  have hθ2 : (N : ℝ) * (q * θ ^ 2) ≤ 1 := by
    rw [hθ, inv_pow, Real.sq_sqrt hV0.le, ← mul_assoc, ← div_eq_mul_inv, div_le_one₀ hV0, hV]
    exact le_max_right _ _
  obtain ⟨hi1, hb1⟩ := hexp θ hθ1 hθ2
  obtain ⟨hi2, hb2⟩ := hexp (-θ) (by rwa [abs_neg]) (by rwa [neg_sq])
  -- Pointwise, the power of the sum is bounded by the two exponentials at the scale `θ`.
  have hpt : ∀ ω, |∑ r, X r ω| ^ p ≤ V ^ (p / 2) * (p ^ p *
      (Real.exp (θ * ∑ r, X r ω) + Real.exp (-θ * ∑ r, X r ω))) := by
    intro ω
    set y := ∑ r, X r ω
    have hy : |y| = √V * |θ * y| := by
      rw [hθ, abs_mul, abs_of_pos (inv_pos.2 hs), ← mul_assoc, mul_inv_cancel₀ hs.ne',
        one_mul]
    have hsV : √V ^ p = V ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV0.le]; congr 1; ring
    rw [hy, Real.mul_rpow hs.le (abs_nonneg _), hsV]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hV0.le _)
    have key : ∀ x : ℝ, Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
      intro x
      rcases abs_choice x with h | h <;> rw [h] <;>
        linarith [Real.exp_pos x, Real.exp_pos (-x)]
    calc |θ * y| ^ p ≤ p ^ p * Real.exp |θ * y| :=
          rpow_le_pow_mul_exp (by linarith) (abs_nonneg _)
      _ ≤ p ^ p * (Real.exp (θ * y) + Real.exp (-θ * y)) :=
          mul_le_mul_of_nonneg_left (by simpa only [neg_mul] using key (θ * y)) hpp
  change ∫ ω, |∑ r, X r ω| ^ p ∂P ≤ _
  calc ∫ ω, |∑ r, X r ω| ^ p ∂P
      ≤ ∫ ω, V ^ (p / 2) * (p ^ p *
          (Real.exp (θ * ∑ r, X r ω) + Real.exp (-θ * ∑ r, X r ω))) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)
          (((hi1.add hi2).const_mul _).const_mul _) (ae_of_all _ hpt)
    _ = V ^ (p / 2) * (p ^ p * (∫ ω, Real.exp (θ * ∑ r, X r ω) ∂P
          + ∫ ω, Real.exp (-θ * ∑ r, X r ω) ∂P)) := by
        rw [integral_const_mul, integral_const_mul, integral_add hi1 hi2]
    _ ≤ V ^ (p / 2) * (p ^ p * (Real.exp 1 + Real.exp 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hpp)
          (Real.rpow_nonneg hV0.le _)
    _ = 2 * Real.exp 1 * p ^ p * V ^ (p / 2) := by ring

end ArwInterface
