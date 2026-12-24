/-
Activated random walk in dimension one: Bernstein's inequality for the walks from the two ends
(line 458), from the moment generating function of the exit counts.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The moment generating function of one coin, to second order. -/
private theorem p1bn_coin {p θ : ℝ} (hp : 0 ≤ p) (hθ : |θ| ≤ 1) :
    1 - p + p * Real.exp θ ≤ Real.exp (p * (θ + θ ^ 2)) := by
  have h : Real.exp θ ≤ 1 + θ + θ ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hθ)).2
    linarith
  calc 1 - p + p * Real.exp θ ≤ p * (θ + θ ^ 2) + 1 := by
        nlinarith [mul_le_mul_of_nonneg_left h hp]
    _ ≤ Real.exp (p * (θ + θ ^ 2)) := Real.add_one_le_exp _

/-- Two-sided Chernoff bound for a variable with a quadratic exponential moment near zero. -/
private theorem p1bn_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (m V : ℝ) (hV : 0 ≤ V)
    (hi : ∀ θ : ℝ, |θ| ≤ 1 → Integrable (fun ω => Real.exp (θ * X ω)) P)
    (hm : ∀ θ : ℝ, |θ| ≤ 1 → ∫ ω, Real.exp (θ * X ω) ∂P ≤ Real.exp (θ * m + V * θ ^ 2))
    (t : ℝ) (ht : 1 ≤ t) :
    P {ω | 2 * (Real.sqrt (t * V) + t) < |X ω - m|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  set s : ℝ := 2 * (Real.sqrt (t * V) + t) with hs
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ V * θ ^ 2 - θ * s ≤ -t := by
    rcases le_or_gt t V with h | h
    · have hVp : 0 < V := lt_of_lt_of_le (lt_of_lt_of_le one_pos ht) h
      refine ⟨Real.sqrt (t / V), Real.sqrt_nonneg _,
        Real.sqrt_le_one.2 ((div_le_one hVp).2 h), ?_⟩
      have h1 : Real.sqrt (t / V) ^ 2 = t / V := Real.sq_sqrt (div_nonneg ht0 hV)
      have h2 : Real.sqrt (t / V) * Real.sqrt (t * V) = t := by
        rw [← Real.sqrt_mul (div_nonneg ht0 hV)]
        have : t / V * (t * V) = t ^ 2 := by field_simp
        rw [this, Real.sqrt_sq ht0]
      have h3 : V * (t / V) = t := by field_simp
      have h4 : 0 ≤ Real.sqrt (t / V) * t := mul_nonneg (Real.sqrt_nonneg _) ht0
      rw [h1, h3, hs]
      linear_combination (norm := nlinarith) (-2 : ℝ) * h2
    · refine ⟨1, zero_le_one, le_rfl, ?_⟩
      have := Real.sqrt_nonneg (t * V)
      rw [hs]
      linarith
  have hθa : |θ| ≤ 1 := by rwa [abs_of_nonneg hθ0]
  have hθb : |-θ| ≤ 1 := by rwa [abs_neg]
  have hup : P.real {ω | m + s ≤ X ω} ≤ Real.exp (-t) := by
    refine (measure_ge_le_exp_mul_mgf (m + s) hθ0 (hi θ hθa)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hm θ hθa) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hlo : P.real {ω | X ω ≤ m - s} ≤ Real.exp (-t) := by
    refine (measure_le_le_exp_mul_mgf (m - s) (neg_nonpos.2 hθ0) (hi (-θ) hθb)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hm (-θ) hθb) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hsub : {ω | s < |X ω - m|} ⊆ {ω | m + s ≤ X ω} ∪ {ω | X ω ≤ m - s} := by
    intro ω hω
    rcases lt_abs.1 (show s < |X ω - m| from hω) with h | h
    · exact Or.inl (show m + s ≤ X ω by linarith)
    · exact Or.inr (show X ω ≤ m - s by linarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [← ofReal_measureReal, ← ofReal_measureReal, two_mul,
    ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  exact add_le_add (ENNReal.ofReal_le_ofReal hup) (ENNReal.ofReal_le_ofReal hlo)

theorem P1_Bernstein_holds (𝓜 : Set Model) : P1_Bernstein 𝓜 := by
  intro hmgf
  refine ⟨2, two_pos, fun lam hlam n hn a c t ht => ?_⟩
  have hv : ∀ x, 0 ≤ endSrc n a c x := by
    intro x
    unfold endSrc
    split_ifs <;> positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hnr : (n : ℝ) / (n + 1) = 1 - r := by rw [hr]; field_simp; ring
  have hE : ∀ θ₁ θ₂ : ℝ,
      ∫ ω, Real.exp (θ₁ * (exitsW n (endSrc n a c) ω).1
          + θ₂ * (exitsW n (endSrc n a c) ω).2) ∂lawTree lam n
        = ((1 - r) * Real.exp θ₁ + r * Real.exp θ₂) ^ a
          * (r * Real.exp θ₁ + (1 - r) * Real.exp θ₂) ^ c := by
    intro θ₁ θ₂
    rw [hmgf lam hlam n hn (endSrc n a c) hv θ₁ θ₂]
    have h1n : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨le_rfl, hn⟩
    have hnn : n ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨hn, le_rfl⟩
    have he : ∀ i : ℕ, (endSrc n a c i).toNat = (if i = 1 then a else 0)
        + (if i = n then c else 0) := by
      intro i
      unfold endSrc
      simp only [Nat.cast_eq_one, Nat.cast_inj]
      split_ifs <;> omega
    simp only [he, pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero,
      Finset.prod_ite_eq', ite_eq_left h1n, ite_eq_left hnn, Nat.cast_one]
    have h1 : (1 : ℝ) / (n + 1) = r := hr.symm
    rw [h1, hnr, sub_sub_cancel]
  have hprob : IsProbabilityMeasure (lawTree lam n) := by
    have h := hE 0 0
    simp only [zero_mul, add_zero, Real.exp_zero, mul_one, sub_add_cancel, add_sub_cancel,
      one_pow, integral_const, smul_eq_mul] at h
    exact ⟨(ENNReal.toReal_eq_one_iff _).1 h⟩
  have hpos : ∀ θ₁ θ₂ : ℝ, 0 < ((1 - r) * Real.exp θ₁ + r * Real.exp θ₂) ^ a
      * (r * Real.exp θ₁ + (1 - r) * Real.exp θ₂) ^ c := by
    intro θ₁ θ₂
    have h : ∀ p x y : ℝ, 0 ≤ p → p ≤ 1 → 0 < (1 - p) * Real.exp x + p * Real.exp y := by
      intro p x y hp hp1
      have h1 := Real.exp_pos x
      have h2 := Real.exp_pos y
      rcases hp.eq_or_lt with h0 | h0
      · rw [← h0]; simpa using h1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h1.le) (mul_pos h0 h2)
    have h' := h (1 - r) θ₁ θ₂ (by linarith) (by linarith)
    rw [sub_sub_cancel] at h'
    exact mul_pos (pow_pos (h r θ₁ θ₂ hr0 hr1) _) (pow_pos h' _)
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ((a : ℝ) + c) * r := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hsq : t * ((a : ℝ) + c) / (n + 1) = t * V := by rw [hV, hr]; ring
  have hflip : ∀ θ : ℝ, |θ| ≤ 1 →
      (1 - r) * Real.exp θ + r ≤ Real.exp (θ + r * (-θ + θ ^ 2)) := by
    intro θ hθ
    have h := p1bn_coin (p := r) (θ := -θ) hr0 (by rwa [abs_neg])
    rw [neg_sq] at h
    have he : (1 - r) * Real.exp θ + r = Real.exp θ * (1 - r + r * Real.exp (-θ)) := by
      have : Real.exp θ * Real.exp (-θ) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (-r) * this
    rw [he, Real.exp_add]
    exact mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
  have hstay : ∀ θ : ℝ, |θ| ≤ 1 → r * Real.exp θ + (1 - r) ≤ Real.exp (r * (θ + θ ^ 2)) := by
    intro θ hθ
    rw [add_comm]
    exact p1bn_coin hr0 hθ
  have h0flip : ∀ θ : ℝ, 0 ≤ (1 - r) * Real.exp θ + r := fun θ =>
    add_nonneg (mul_nonneg (by linarith) (Real.exp_nonneg _)) hr0
  have h0stay : ∀ θ : ℝ, 0 ≤ r * Real.exp θ + (1 - r) := fun θ =>
    add_nonneg (mul_nonneg hr0 (Real.exp_nonneg _)) (by linarith)
  have hmean1 : ((a : ℝ) * n + c) / (n + 1) = a * (1 - r) + c * r := by
    rw [← hnr, hr]; ring
  have hmean2 : ((a : ℝ) + c * n) / (n + 1) = a * r + c * (1 - r) := by
    rw [← hnr, hr]; ring
  rw [hsq, hmean1, hmean2]
  constructor
  · have hL : ∀ θ : ℝ, ∫ ω, Real.exp (θ * ((exitsW n (endSrc n a c) ω).1 : ℝ)) ∂lawTree lam n
        = ((1 - r) * Real.exp θ + r) ^ a * (r * Real.exp θ + (1 - r)) ^ c := by
      intro θ
      simpa only [zero_mul, add_zero, Real.exp_zero, mul_one] using hE θ 0
    refine p1bn_tail _ _ _ V hV0 (fun θ _ => ?_) (fun θ hθ => ?_) t ht
    · refine Integrable.of_integral_ne_zero ?_
      rw [hL]
      have := hpos θ 0
      simp only [Real.exp_zero, mul_one] at this
      exact this.ne'
    · rw [hL]
      refine (mul_le_mul (pow_le_pow_left₀ (h0flip θ) (hflip θ hθ) a)
        (pow_le_pow_left₀ (h0stay θ) (hstay θ hθ) c) (pow_nonneg (h0stay θ) _)
        (pow_nonneg (Real.exp_nonneg _) _)).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hV]
      congr 1
      ring
  · have hR : ∀ θ : ℝ, ∫ ω, Real.exp (θ * ((exitsW n (endSrc n a c) ω).2 : ℝ)) ∂lawTree lam n
        = (r * Real.exp θ + (1 - r)) ^ a * ((1 - r) * Real.exp θ + r) ^ c := by
      intro θ
      have h := hE 0 θ
      simp only [zero_mul, zero_add, Real.exp_zero, mul_one] at h
      rw [h, add_comm (1 - r), add_comm r]
    refine p1bn_tail _ _ _ V hV0 (fun θ _ => ?_) (fun θ hθ => ?_) t ht
    · refine Integrable.of_integral_ne_zero ?_
      rw [hR]
      have := hpos 0 θ
      simp only [Real.exp_zero, mul_one] at this
      rw [add_comm (1 - r), add_comm r] at this
      exact this.ne'
    · rw [hR]
      refine (mul_le_mul (pow_le_pow_left₀ (h0stay θ) (hstay θ hθ) a)
        (pow_le_pow_left₀ (h0flip θ) (hflip θ hθ) c) (pow_nonneg (h0flip θ) _)
        (pow_nonneg (Real.exp_nonneg _) _)).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hV]
      congr 1
      ring

end ArwHyper
