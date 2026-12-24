/-
The direction noise paired with a test function, for a fixed step profile of levels: it is a sum of
independent bounded centred variables, hence it has a Gaussian tail.
-/
import ArwPoint.PiecesA

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal NNReal

namespace ArwPoint

variable (d : ℕ) [NeZero d]

private lemma stepDir_arrowLaw_prob : IsProbabilityMeasure (arrowLaw d) := by
  have hd : (0 : ℝ) < 2 * d := by
    have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  refine ⟨?_⟩
  rw [arrowLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  field_simp

omit [NeZero d] in
private lemma stepDir_arrowLaw_single (e : Fin d × Bool) :
    (arrowLaw d).real {e} = 1 / (2 * d) := by
  have h : arrowLaw d {e} = ENNReal.ofReal (1 / (2 * d)) := by
    rw [arrowLaw, Measure.finsetSum_apply, Finset.sum_eq_single e]
    · simp
    · intro p _ hp
      simp [hp]
    · simp
  rw [measureReal_def, h, ENNReal.toReal_ofReal (by positivity)]

/-- The value `D` of the direction taken, centred. -/
private noncomputable def centred (D : Fin d × Bool → ℝ) (p : Fin d × Bool) : ℝ :=
  D p - (∑ e, D e) / (2 * d)

omit [NeZero d] in
/-- The sum over the first `m` arrows of the centred values is the pairing with the discrepancies. -/
private lemma sum_centred (D : Fin d × Bool → ℝ) (a : Site d → ℕ → Fin d × Bool) (y : Site d)
    (m : ℕ) : ∑ k ∈ Finset.range m, centred d D (a y k) = ∑ e, disc a y e m * D e := by
  have h1 : ∑ k ∈ Finset.range m, D (a y k)
      = ∑ e, (((Finset.range m).filter fun k => a y k = e).card : ℝ) * D e := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun k => a y k)
      fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
  simp only [centred, disc, sub_mul, Finset.sum_sub_distrib, h1, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  ring

private lemma subg_centred (D : Fin d × Bool → ℝ) (B : ℝ) (hD : ∀ e, |D e| ≤ B) :
    HasSubgaussianMGF (centred d D) ((‖2 * B - -(2 * B)‖₊ / 2) ^ 2) (arrowLaw d) := by
  have := stepDir_arrowLaw_prob d
  have hd : (0 : ℝ) < 2 * d := by
    have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  have hcard : (Finset.univ : Finset (Fin d × Bool)).card = 2 * d := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have havg : |(∑ e, D e) / (2 * d)| ≤ B := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ B fun e _ => hD e).trans (le_of_eq ?_))
    rw [hcard, nsmul_eq_mul]
    push_cast
    ring
  refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_finite _).aemeasurable (ae_of_all _ fun p => ?_) ?_
  · have h1 := abs_le.1 (hD p)
    have h2 := abs_le.1 havg
    exact ⟨by rw [centred]; linarith [h1.1, h2.2], by rw [centred]; linarith [h1.2, h2.1]⟩
  · rw [integral_fintype (Integrable.of_finite)]
    simp only [stepDir_arrowLaw_single, smul_eq_mul, ← Finset.mul_sum, centred,
      Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ hd.ne', sub_self, mul_zero]

private lemma subg_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {c c' : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (hc : c ≤ c') : HasSubgaussianMGF X c' μ :=
  ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.2
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hc) (sq_nonneg t)) zero_le_two))⟩

/-- The sum over the first `m` arrows at the site `y`. -/
private lemma subg_site (D : Fin d × Bool → ℝ) (B : ℝ) (hD : ∀ e, |D e| ≤ B) (y : Site d)
    (m : ℕ) : HasSubgaussianMGF
      (fun a : Site d → ℕ → Fin d × Bool => ∑ k ∈ Finset.range m, centred d D (a y k))
      (∑ _k ∈ Finset.range m, (‖2 * B - -(2 * B)‖₊ / 2) ^ 2) (arrowMeasure d) := by
  have := stepDir_arrowLaw_prob d
  set ν : Measure (ℕ → Fin d × Bool) := Measure.infinitePi fun _ : ℕ => arrowLaw d with hν
  have hνp : IsProbabilityMeasure ν := by
    rw [hν]
    infer_instance
  have hg : Measurable (centred d D) := measurable_of_finite _
  have hind : iIndepFun (fun k (b : ℕ → Fin d × Bool) => centred d D (b k)) ν :=
    iIndepFun_infinitePi (P := fun _ : ℕ => arrowLaw d) (X := fun _ => centred d D) fun _ => hg
  have hone : ∀ k : ℕ, HasSubgaussianMGF (fun b : ℕ → Fin d × Bool => centred d D (b k))
      ((‖2 * B - -(2 * B)‖₊ / 2) ^ 2) ν := by
    intro k
    have hev : MeasurePreserving (fun b : ℕ → Fin d × Bool => b k) ν (arrowLaw d) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => arrowLaw d) k
    exact HasSubgaussianMGF.of_map (X := centred d D) hev.measurable.aemeasurable
      (by rw [hev.map_eq]; exact subg_centred d D B hD)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.range m) fun k _ => hone k
  have hev : MeasurePreserving (fun a : Site d → ℕ → Fin d × Bool => a y) (arrowMeasure d) ν :=
    measurePreserving_eval_infinitePi (fun _ : Site d => ν) y
  exact HasSubgaussianMGF.of_map
    (X := fun b : ℕ → Fin d × Bool => ∑ k ∈ Finset.range m, centred d D (b k))
    hev.measurable.aemeasurable (by rw [hev.map_eq]; exact hsum)

omit [NeZero d] in
private lemma dist_scaled_nbr (R : ℕ) (y : Site d) (e : Fin d × Bool) :
    dist (scaled R (nbr y e)) (scaled R y) = 1 / (R : ℝ) := by
  have h : scaled R (nbr y e) - scaled R y
      = EuclideanSpace.single e.1 ((if e.2 then 1 else -1) / (R : ℝ)) := by
    ext i
    by_cases hi : i = e.1
    · subst hi
      cases h2 : e.2 <;> simp [scaled, nbr, h2] <;> ring
    · simp [scaled, nbr, hi]
  rw [dist_eq_norm, h, PiLp.norm_single, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  split_ifs <;> simp

theorem StepDirProb_holds : StepDirProb := by
  intro d _ hd A M hA hM n hn φ hφ δ hδ
  obtain ⟨L0, hL0⟩ := hφ.1.lipschitzWith_of_hasCompactSupport hφ.2.1 (by simp)
  set L : ℝ := (L0 : ℝ) + 1 with hL
  have hLpos : 0 < L := by positivity
  set W := (2 * A + 3) ^ d with hW
  have hW0 : 0 < W := by positivity
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM
  set V := W * (4 * M * L ^ 2) with hV
  have hV0 : 0 < V := by positivity
  refine ⟨δ ^ 2 / (2 * V), by positivity, 2, fun lev hlev R hR => ?_⟩
  have := stepDir_arrowLaw_prob d
  have hμp : IsProbabilityMeasure (arrowMeasure d) := by
    unfold arrowMeasure
    infer_instance
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set N := ⌈A * R⌉₊ with hN
  set box := nbox (0 : Site d) N with hbox
  set m := stepLevel n lev R with hm
  set D : Site d → Fin d × Bool → ℝ :=
    fun y e => φ (scaled R (nbr y e)) - φ (scaled R y) with hD
  have hDb : ∀ y e, |D y e| ≤ L / R := by
    intro y e
    have h := hL0.dist_le_mul (scaled R (nbr y e)) (scaled R y)
    rw [Real.dist_eq, dist_scaled_nbr] at h
    refine h.trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hR0.le
  set X : Site d → (Site d → ℕ → Fin d × Bool) → ℝ :=
    fun y a => ∑ k ∈ Finset.range (m y), centred d (D y) (a y k) with hX
  have hind : iIndepFun X (arrowMeasure d) := by
    refine iIndepFun_infinitePi
      (P := fun _ : Site d => Measure.infinitePi fun _ : ℕ => arrowLaw d)
      (X := fun y (b : ℕ → Fin d × Bool) => ∑ k ∈ Finset.range (m y), centred d (D y) (b k))
      fun y => ?_
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_of_finite (centred d (D y))).comp (measurable_pi_apply k)
  set c : ℝ≥0 := (‖2 * (L / R) - -(2 * (L / R))‖₊ / 2) ^ 2 with hc
  have hcv : (c : ℝ) = (2 * (L / R)) ^ 2 := by
    rw [hc]
    push_cast
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    ring
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind (s := box)
    (c := fun y => ∑ _k ∈ Finset.range (m y), c) fun y _ => subg_site d (D y) _ (hDb y) y (m y)
  have hcard : (box.card : ℝ) ≤ W * (R : ℝ) ^ d := by
    have h1 : box.card = (2 * N + 1) ^ d := by
      have h : ∀ i : Fin d, (Finset.Icc ((0 : Site d) i - (N : ℕ))
          ((0 : Site d) i + (N : ℕ))).card = 2 * N + 1 := by
        intro i
        rw [Int.card_Icc, Pi.zero_apply]
        omega
      rw [hbox, nbox, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => h i,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : (N : ℝ) < A * R + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (2 * N + 1 : ℝ) ≤ (2 * A + 3) * R := by nlinarith
    rw [h1, hW, ← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) h3 d
  have hlevel : ∀ y, (m y : ℝ) ≤ M * (R : ℝ) ^ 2 := by
    intro y
    have h := hlev fun i => ⌊(n : ℝ) * (y i : ℝ) / R⌋
    refine (Nat.floor_le ?_).trans (mul_le_mul_of_nonneg_right h.2 (sq_nonneg _))
    exact mul_nonneg (by exact_mod_cast h.1) (sq_nonneg _)
  have hproxy : ∑ y ∈ box, ∑ _k ∈ Finset.range (m y), c
      ≤ (V * (R : ℝ) ^ d).toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    push_cast
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcv]
    have h1 : ∀ y ∈ box, (m y : ℝ) * (2 * (L / R)) ^ 2 ≤ 4 * M * L ^ 2 := by
      intro y _
      refine (mul_le_mul_of_nonneg_right (hlevel y) (sq_nonneg _)).trans (le_of_eq ?_)
      field_simp
      ring
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
    rw [hV]
    ring
  have hS := subg_mono hsum hproxy
  set S : (Site d → ℕ → Fin d × Bool) → ℝ := fun a => ∑ y ∈ box, X y a with hSdef
  have hRd : (0 : ℝ) < (R : ℝ) ^ d := by positivity
  have hstep : ∀ a, stepSum a N R m φ = S a / (R : ℝ) ^ d := by
    intro a
    rw [stepSum, hSdef]
    congr 1
    exact Finset.sum_congr rfl fun y _ => (sum_centred d (D y) a y (m y)).symm
  have htail : ∀ Y : (Site d → ℕ → Fin d × Bool) → ℝ,
      HasSubgaussianMGF Y (V * (R : ℝ) ^ d).toNNReal (arrowMeasure d) →
      arrowMeasure d {a | δ * (R : ℝ) ^ d ≤ Y a}
        ≤ ENNReal.ofReal (Real.exp (-(δ ^ 2 / (2 * V)) * (R : ℝ) ^ d)) := by
    intro Y hY
    have h := hY.measure_ge_le (ε := δ * (R : ℝ) ^ d) (by positivity)
    rw [Real.coe_toNNReal _ (by positivity)] at h
    have he : -(δ * (R : ℝ) ^ d) ^ 2 / (2 * (V * (R : ℝ) ^ d))
        = -(δ ^ 2 / (2 * V)) * (R : ℝ) ^ d := by
      field_simp
    rw [he] at h
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h
  have hsub : {a : Site d → ℕ → Fin d × Bool | δ < |stepSum a N R m φ|} ⊆
      {a | δ * (R : ℝ) ^ d ≤ S a} ∪ {a | δ * (R : ℝ) ^ d ≤ (-S) a} := by
    intro a ha
    change δ < |stepSum a N R m φ| at ha
    rw [hstep, abs_div, abs_of_pos hRd, lt_div_iff₀ hRd] at ha
    rcases lt_abs.1 ha with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (htail S hS) (htail (-S) hS.neg)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]

end ArwPoint
