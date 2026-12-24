/-
The potential of the initial particles minus their mean is at most `ε R²` on all of `B_{AR}`,
except with probability at most `C e^{-cR}`.

The numbers of particles are independent Poisson variables, so the exponential moment of each
weighted sum is a product; the weights are at most `8AR` and there are at most `3AR` of them.
Markov's inequality at the scale `1/R` and a union over the sites of the interval conclude.
-/
import PairedD1.Density.LimitStatements
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

private lemma poisson_mgf (p : ℝ≥0) (t : ℝ) :
    ∫ n : ℕ, Real.exp (t * ((n : ℝ) - p)) ∂poissonMeasure p
      = Real.exp (p * (Real.exp t - 1 - t)) := by
  rw [integral_poissonMeasure]
  have h : HasSum (fun n : ℕ => ((p : ℝ) * Real.exp t) ^ n / n.factorial)
      (Real.exp ((p : ℝ) * Real.exp t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have e : ∀ n : ℕ, (Real.exp (-p) * p ^ n / n.factorial) • Real.exp (t * ((n : ℝ) - p))
      = Real.exp (-p - t * p) * (((p : ℝ) * Real.exp t) ^ n / n.factorial) := by
    intro n
    rw [smul_eq_mul, mul_sub, sub_eq_add_neg (t * n), Real.exp_add, sub_eq_add_neg (-(p : ℝ)),
      Real.exp_add, mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) t]
    ring
  rw [tsum_congr e, tsum_mul_left, h.tsum_eq, ← Real.exp_add]
  congr 1
  ring

private lemma green_bounds (a b x z : ℤ) (hx : x ∈ Finset.Icc a b) (hz : z ∈ Finset.Icc a b) :
    0 ≤ greenI a b x z ∧ greenI a b x z ≤ 2 * ((b - a + 1 : ℤ) : ℝ) := by
  have e : greenI a b x z = 2 * ((min x z - a + 1 : ℤ) : ℝ) * ((b - max x z + 1 : ℤ) : ℝ)
      / ((b - a + 2 : ℤ) : ℝ) := by
    simp only [greenI, hx, hz, and_self, ↓reduceIte]
  rw [Finset.mem_Icc] at hx hz
  have hu : (0 : ℝ) ≤ ((min x z - a + 1 : ℤ) : ℝ) := by
    exact_mod_cast (show (0 : ℤ) ≤ min x z - a + 1 by omega)
  have hv : (0 : ℝ) ≤ ((b - max x z + 1 : ℤ) : ℝ) := by
    exact_mod_cast (show (0 : ℤ) ≤ b - max x z + 1 by omega)
  have huL : ((min x z - a + 1 : ℤ) : ℝ) ≤ ((b - a + 2 : ℤ) : ℝ) := by
    exact_mod_cast (show min x z - a + 1 ≤ b - a + 2 by omega)
  have hvn : ((b - max x z + 1 : ℤ) : ℝ) ≤ ((b - a + 1 : ℤ) : ℝ) := by
    exact_mod_cast (show b - max x z + 1 ≤ b - a + 1 by omega)
  have hL : (0 : ℝ) < ((b - a + 2 : ℤ) : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < b - a + 2 by omega)
  rw [e]
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg zero_le_two hu) hv) hL.le, ?_⟩
  rw [div_le_iff₀ hL]
  nlinarith [mul_le_mul huL hvn hv hL.le]

theorem PotProb_holds : PotProb := by
  intro p A hA ε hε
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hA0 : (0 : ℝ) < A := by linarith
  set K : ℝ := 192 * p * A ^ 3 with hK
  have hK0 : 0 ≤ K := by positivity
  set c : ℝ := min (1 / (8 * A)) (ε / (2 * (K + 1))) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hcA : 8 * A * c ≤ 1 := by
    have h : c ≤ 1 / (8 * (A : ℝ)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hcK : K * c ≤ ε / 2 := by
    have h : c ≤ ε / (2 * (K + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨c * ε / 4, by positivity, 24 * A / (c * ε), fun R hR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hAR : (1 : ℝ) ≤ A * R := one_le_mul_of_one_le_of_one_le hA1 hR1
  set μ : Measure (Site 1 → ℕ) := Measure.infinitePi fun _ : Site 1 => poissonMeasure p with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  set T : Finset ℤ := Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R) with hT
  set W : ℤ → (Site 1 → ℕ) → ℝ := fun x η => ∑ z ∈ T,
    greenI (-((A : ℤ) * R)) ((A : ℤ) * R) x z * ((η (pt z) : ℝ) - p) with hW
  have hcard : (T.card : ℝ) ≤ 3 * A * R := by
    have h : 1 ≤ A * R := Nat.mul_pos hA hR
    have e : T.card ≤ 3 * (A * R) := by
      have e' : ((A : ℤ) * R) = ((A * R : ℕ) : ℤ) := by push_cast; ring
      rw [hT, Int.card_Icc, e']
      omega
    refine (Nat.cast_le.2 e).trans_eq ?_
    push_cast
    ring
  have hpt : Function.Injective pt := fun k l h => congrFun h 0
  have hind : iIndepFun (fun (z : ℤ) (η : Site 1 → ℕ) => η (pt z)) μ :=
    (iIndepFun_infinitePi (P := fun _ : Site 1 => poissonMeasure p) (X := fun _ n => n)
      (fun _ => measurable_id)).precomp hpt
  -- the exponential moments of the weighted sums
  have hmgf : ∀ x ∈ T, ∀ t : ℝ, |t| ≤ c / R →
      Integrable (fun η => Real.exp (t * W x η)) μ ∧ mgf (W x) μ t ≤ Real.exp (K * c ^ 2 * R) := by
    intro x hx t ht
    set g : ℤ → ℝ := fun z => greenI (-((A : ℤ) * R)) ((A : ℤ) * R) x z with hg
    set Y : ℤ → (Site 1 → ℕ) → ℝ := fun z η => g z * ((η (pt z) : ℝ) - p) with hY
    have hYm : ∀ z, Measurable (Y z) := fun z =>
      (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        (measurable_pi_apply (pt z))).sub_const _).const_mul _
    have hYi : iIndepFun Y μ :=
      hind.comp (fun z (n : ℕ) => g z * ((n : ℝ) - p)) (fun _ => measurable_of_countable _)
    have h1 : ∀ z, mgf (Y z) μ t = Real.exp (p * (Real.exp (t * g z) - 1 - t * g z)) := by
      intro z
      have hev := measurePreserving_eval_infinitePi (fun _ : Site 1 => poissonMeasure p) (pt z)
      rw [← poisson_mgf, ← hev.map_eq, integral_map hev.measurable.aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
      unfold mgf
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      change Real.exp (t * (g z * ((η (pt z) : ℝ) - p)))
        = Real.exp (t * g z * ((η (pt z) : ℝ) - p))
      rw [mul_assoc]
    have hWY : W x = ∑ z ∈ T, Y z := by
      funext η
      rw [Finset.sum_apply]
    have h2 : mgf (W x) μ t = Real.exp (∑ z ∈ T, p * (Real.exp (t * g z) - 1 - t * g z)) := by
      rw [hWY, hYi.mgf_sum hYm, Real.exp_sum]
      exact Finset.prod_congr rfl fun z _ => h1 z
    refine ⟨Integrable.of_integral_ne_zero (show mgf (W x) μ t ≠ 0 by rw [h2]; positivity), ?_⟩
    rw [h2]
    refine Real.exp_le_exp.2 ?_
    have h3 : ∀ z ∈ T, p * (Real.exp (t * g z) - 1 - t * g z) ≤ p * (8 * A * c) ^ 2 := by
      intro z hz
      have hgb := green_bounds (-((A : ℤ) * R)) ((A : ℤ) * R) x z hx hz
      have hg0 : 0 ≤ g z := hgb.1
      have h4 : g z ≤ 8 * A * R := by
        refine hgb.2.trans ?_
        push_cast
        linarith
      have h5 : |t * g z| ≤ 8 * A * c := by
        rw [abs_mul, abs_of_nonneg hg0]
        calc |t| * g z ≤ c / R * (8 * A * R) := mul_le_mul ht h4 hg0 (by positivity)
          _ = 8 * A * c := by field_simp
      refine mul_le_mul_of_nonneg_left ?_ p.coe_nonneg
      have h6 := Real.abs_exp_sub_one_sub_id_le (h5.trans hcA)
      refine (le_abs_self _).trans (h6.trans ?_)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h5 2
    refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul]
    calc (T.card : ℝ) * (p * (8 * A * c) ^ 2) ≤ 3 * A * R * (p * (8 * A * c) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = K * c ^ 2 * R := by rw [hK]; ring
  -- Markov's inequality for both signs
  have htail : ∀ x ∈ T,
      μ.real {η | ε * (R : ℝ) ^ 2 ≤ W x η} ≤ Real.exp (-(c * ε * R / 2)) ∧
      μ.real {η | W x η ≤ -(ε * (R : ℝ) ^ 2)} ≤ Real.exp (-(c * ε * R / 2)) := by
    intro x hx
    have hθ : 0 < c / R := by positivity
    have hexp : Real.exp (-(c / R) * (ε * (R : ℝ) ^ 2)) * Real.exp (K * c ^ 2 * R)
        ≤ Real.exp (-(c * ε * R / 2)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e : -(c / R) * (ε * (R : ℝ) ^ 2) = -(c * ε * R) := by field_simp
      have h := mul_le_mul_of_nonneg_left hcK (mul_nonneg hc0.le hR0.le)
      rw [e]
      nlinarith
    constructor
    · obtain ⟨hi, hm⟩ := hmgf x hx (c / R) (abs_of_pos hθ).le
      refine (measure_ge_le_exp_mul_mgf _ hθ.le hi).trans ?_
      exact (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans hexp
    · obtain ⟨hi, hm⟩ := hmgf x hx (-(c / R)) (by rw [abs_neg, abs_of_pos hθ])
      refine (measure_le_le_exp_mul_mgf _ (neg_nonpos.2 hθ.le) hi).trans ?_
      have e : -(-(c / R)) * -(ε * (R : ℝ) ^ 2) = -(c / R) * (ε * (R : ℝ) ^ 2) := by ring
      rw [e]
      exact (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans hexp
  -- the union over the sites
  have hsub : {ω : SStacks 1 | ¬ PotOK p ε A R ω}
      ⊆ (⋃ x ∈ T, ({η | ε * (R : ℝ) ^ 2 ≤ W x η} ∪ {η | W x η ≤ -(ε * (R : ℝ) ^ 2)}))
        ×ˢ Set.univ := by
    intro ω hω
    refine ⟨?_, Set.mem_univ _⟩
    obtain ⟨x, hx⟩ := not_forall.1 hω
    have hxT : x ∈ T := by
      by_contra h
      refine hx ?_
      rw [Finset.sum_eq_zero fun z _ => ?_, abs_zero]
      · positivity
      · have h0 : greenI (-((A : ℤ) * R)) ((A : ℤ) * R) x z = 0 := by
          unfold greenI
          split_ifs with h'
          exacts [absurd h'.1 h, rfl]
        rw [h0, zero_mul]
    have h : ε * (R : ℝ) ^ 2 < |W x ω.1| := not_le.1 hx
    simp only [Set.mem_iUnion]
    refine ⟨x, hxT, ?_⟩
    rcases le_abs.1 h.le with h' | h'
    · exact Or.inl h'
    · exact Or.inr (show W x ω.1 ≤ -(ε * (R : ℝ) ^ 2) by linarith)
  refine (measure_mono hsub).trans ?_
  unfold pileLaw
  rw [Measure.prod_prod, measure_univ, mul_one, ← hμ]
  refine (measure_biUnion_finset_le T _).trans ?_
  have h1 : ∀ x ∈ T, μ ({η | ε * (R : ℝ) ^ 2 ≤ W x η} ∪ {η | W x η ≤ -(ε * (R : ℝ) ^ 2)})
      ≤ ENNReal.ofReal (2 * Real.exp (-(c * ε * R / 2))) := by
    intro x hx
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((measureReal_union_le _ _).trans ?_)
    rw [two_mul]
    exact add_le_add (htail x hx).1 (htail x hx).2
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the factor `R` goes into the constant
  have hR2 : (R : ℝ) ≤ 4 / (c * ε) * Real.exp (c * ε * R / 4) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have := Real.add_one_le_exp (c * ε * R / 4)
    nlinarith
  have e : Real.exp (-(c * ε * R / 2))
      = Real.exp (-(c * ε / 4 * R)) * Real.exp (-(c * ε * R / 4)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (c * ε * R / 4) * Real.exp (-(c * ε * R / 4)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (T.card : ℝ) * (2 * Real.exp (-(c * ε * R / 2)))
      ≤ 3 * A * (4 / (c * ε) * Real.exp (c * ε * R / 4))
          * (2 * Real.exp (-(c * ε * R / 2))) :=
        mul_le_mul_of_nonneg_right
          (hcard.trans (mul_le_mul_of_nonneg_left hR2 (by positivity))) (by positivity)
    _ = 24 * A / (c * ε) * Real.exp (-(c * ε / 4 * R))
          * (Real.exp (c * ε * R / 4) * Real.exp (-(c * ε * R / 4))) := by
        rw [e]
        ring
    _ = 24 * A / (c * ε) * Real.exp (-(c * ε / 4 * R)) := by rw [e2, mul_one]

end ArwPaired
