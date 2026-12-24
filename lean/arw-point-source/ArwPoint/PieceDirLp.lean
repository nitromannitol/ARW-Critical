/-
The sum over a box of the `2d`-th powers of the local maximal direction discrepancies, from their
Gaussian tail: truncation at the level `√R` and one Chernoff bound over the independent sites.
-/
import ArwPoint.PiecesA

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal NNReal

namespace ArwPoint

variable (d : ℕ) [NeZero d]

private lemma dirLp_arrowLaw_prob : IsProbabilityMeasure (arrowLaw d) := by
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

/-- The discrepancy of one site, as a function of the instructions at that site. -/
private noncomputable def siteDir (M : ℝ) (R : ℕ) (b : ℕ → Fin d × Bool) : ℝ :=
  phiDir (fun _ : Site d => b) M R 0

omit [NeZero d] in
private lemma siteDir_nonneg (M : ℝ) (R : ℕ) (b : ℕ → Fin d × Bool) : 0 ≤ siteDir d M R b :=
  div_nonneg (Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _) (Nat.cast_nonneg _)

omit [NeZero d] in
private lemma siteDir_measurable (M : ℝ) (R : ℕ) : Measurable (siteDir d M R) := by
  unfold siteDir phiDir disc
  refine Measurable.div_const (Measurable.iSup fun e => Measurable.iSup fun l => ?_) _
  have h : (fun b : ℕ → Fin d × Bool => (((Finset.range l).filter fun k => b k = e).card : ℝ))
      = fun b => ∑ k ∈ Finset.range l, if b k = e then (1 : ℝ) else 0 := by
    funext b
    rw [Finset.sum_boole]
  have hm : Measurable fun b : ℕ → Fin d × Bool =>
      (((Finset.range l).filter fun k => b k = e).card : ℝ) := by
    rw [h]
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_of_finite fun p : Fin d × Bool => if p = e then (1 : ℝ) else 0).comp
        (measurable_pi_apply k)
  exact continuous_abs.measurable.comp (hm.sub_const _)

/-- The exponential square moment of a variable with a Gaussian tail. -/
private lemma lintegral_exp_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (c C : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C)
    (htail : ∀ t : ℝ, 0 < t → μ {ω | t < f ω} ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ 2))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c / 2 * f ω ^ 2)) ∂μ
      ≤ ENNReal.ofReal (Real.exp (c / 2) * (1 + C * ∑' k : ℕ, Real.exp (-(c / 2)) ^ k)) := by
  set q := Real.exp (-(c / 2)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set S : ℕ → Set Ω := fun k => {ω | Real.sqrt (k + 1) < f ω} with hS
  have hSm : ∀ k, MeasurableSet (S k) := fun k => measurableSet_lt measurable_const hf
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (c / 2 * f ω ^ 2)) ≤
      ENNReal.ofReal (Real.exp (c / 2)) +
        ∑' k : ℕ, (S k).indicator (fun _ => ENNReal.ofReal (Real.exp (c / 2 * (k + 2)))) ω := by
    intro ω
    by_cases h1 : f ω ^ 2 ≤ 1
    · refine le_add_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      exact mul_le_of_le_one_right (by linarith) h1
    · rw [not_le] at h1
      set n := ⌈f ω ^ 2⌉₊ with hn
      have hn2 : 2 ≤ n := Nat.lt_ceil.2 (by exact_mod_cast h1)
      have hle : f ω ^ 2 ≤ n := Nat.le_ceil _
      have hlt : (n : ℝ) < f ω ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
      obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [hk] at hle hlt
      push_cast at hle hlt
      have hmem : ω ∈ S k := by
        refine (Real.sqrt_lt' ?_).2 (by linarith)
        exact lt_of_le_of_ne (hf0 ω) fun h => by
          rw [← h] at h1
          norm_num at h1
      refine le_add_left (le_trans ?_ (ENNReal.le_tsum k))
      rw [Set.indicator_of_mem hmem]
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle (by linarith)))
  have hterm : ∀ k : ℕ, ∫⁻ ω, (S k).indicator
      (fun _ => ENNReal.ofReal (Real.exp (c / 2 * (k + 2)))) ω ∂μ
      ≤ ENNReal.ofReal (Real.exp (c / 2) * C * q ^ k) := by
    intro k
    rw [lintegral_indicator_const (hSm k)]
    have h := htail (Real.sqrt (k + 1)) (Real.sqrt_pos.2 (by positivity))
    rw [Real.sq_sqrt (by positivity)] at h
    refine (mul_le_mul_right h _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have he : Real.exp (c / 2 * (k + 2)) * (C * Real.exp (-c * (k + 1))) = C * q ^ k := by
      rw [hq, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    refine ENNReal.ofReal_le_ofReal ?_
    rw [he, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by linarith))
  have hsum : Summable fun k : ℕ => Real.exp (c / 2) * C * q ^ k :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun k => (measurable_const.indicator (hSm k)).aemeasurable]
  refine (add_le_add_right (ENNReal.tsum_le_tsum hterm) _).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (tsum_nonneg fun k => by positivity), tsum_mul_left]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The `2d`-th power of `f`, cut off where `f² > R`. -/
private noncomputable def cut {Ω : Type*} (d R : ℕ) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  if f ω ^ 2 ≤ R then f ω ^ (2 * d) else 0

private lemma cut_measurable {Ω : Type*} [MeasurableSpace Ω] (d R : ℕ) (f : Ω → ℝ)
    (hf : Measurable f) : Measurable (cut d R f) :=
  Measurable.ite (measurableSet_le (hf.pow_const 2) measurable_const) (hf.pow_const _)
    measurable_const

private lemma exp_cut_le (d R : ℕ) (hd : 1 ≤ d) (hR : 1 ≤ R) (x lam : ℝ) (hl : 0 < lam) :
    Real.exp (lam / (R : ℝ) ^ (d - 1) * (if x ^ 2 ≤ R then x ^ (2 * d) else 0))
      ≤ 1 + lam / (R : ℝ) ^ (d - 1) * ((d.factorial : ℝ) / lam ^ d)
        * Real.exp (2 * lam * x ^ 2) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set θ := lam / (R : ℝ) ^ (d - 1) with hθ
  have hθ0 : 0 < θ := by positivity
  split_ifs with h
  swap
  · rw [mul_zero, Real.exp_zero]
    exact le_add_of_nonneg_right (by positivity)
  have hz : θ * x ^ (2 * d) ≤ lam * x ^ 2 := by
    have h1 : (x ^ 2) ^ (d - 1) ≤ (R : ℝ) ^ (d - 1) := pow_le_pow_left₀ (sq_nonneg _) h _
    have h2 : x ^ (2 * d) = (x ^ 2) ^ (d - 1) * x ^ 2 := by
      rw [pow_mul, ← pow_succ, Nat.sub_add_cancel hd]
    rw [h2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [hθ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 hl.le
  have hz0 : 0 ≤ θ * x ^ (2 * d) := by
    rw [pow_mul]
    positivity
  have hexp : Real.exp (θ * x ^ (2 * d)) ≤ 1 + θ * x ^ (2 * d) * Real.exp (θ * x ^ (2 * d)) := by
    have h1 := Real.add_one_le_exp (-(θ * x ^ (2 * d)))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (θ * x ^ (2 * d))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  have hpow : x ^ (2 * d) ≤ (d.factorial : ℝ) / lam ^ d * Real.exp (lam * x ^ 2) := by
    have h1 := Real.pow_div_factorial_le_exp (x := lam * x ^ 2) (by positivity) d
    rw [div_le_iff₀ (by positivity), mul_pow] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), pow_mul]
    linarith
  refine hexp.trans (by
    refine add_le_add_right ?_ 1
    calc θ * x ^ (2 * d) * Real.exp (θ * x ^ (2 * d))
        ≤ θ * ((d.factorial : ℝ) / lam ^ d * Real.exp (lam * x ^ 2)) * Real.exp (lam * x ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hθ0.le) (Real.exp_le_exp.2 hz)
            (Real.exp_pos _).le (by positivity)
      _ = θ * ((d.factorial : ℝ) / lam ^ d) * Real.exp (2 * lam * x ^ 2) := by
          rw [show 2 * lam * x ^ 2 = lam * x ^ 2 + lam * x ^ 2 by ring, Real.exp_add]
          ring)

/-- The moment generating function of the cut-off power, from the exponential square moment. -/
private lemma mgf_cut_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d R : ℕ) (hd : 1 ≤ d) (hR : 1 ≤ R) (f : Ω → ℝ) (hf : Measurable f) (lam Mx : ℝ)
    (hl : 0 < lam) (hMx : 0 ≤ Mx)
    (hm : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * lam * f ω ^ 2)) ∂μ ≤ ENNReal.ofReal Mx) :
    mgf (cut d R f) μ (lam / (R : ℝ) ^ (d - 1))
      ≤ Real.exp (lam / (R : ℝ) ^ (d - 1) * ((d.factorial : ℝ) / lam ^ d) * Mx) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set θ := lam / (R : ℝ) ^ (d - 1) with hθ
  set K := (d.factorial : ℝ) / lam ^ d with hK
  have hθ0 : 0 < θ := by positivity
  have hg : Measurable fun ω => Real.exp (2 * lam * f ω ^ 2) :=
    Real.measurable_exp.comp ((hf.pow_const 2).const_mul _)
  have hgi : Integrable (fun ω => Real.exp (2 * lam * f ω ^ 2)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm)
  have hint : ∫ ω, Real.exp (2 * lam * f ω ^ 2) ∂μ ≤ Mx := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      hg.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hMx hm
  have h1 : mgf (cut d R f) μ θ ≤ ∫ ω, 1 + θ * K * Real.exp (2 * lam * f ω ^ 2) ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
      ((integrable_const 1).add (hgi.const_mul _))
      (ae_of_all _ fun ω => exp_cut_le d R hd hR (f ω) lam hl)
  rw [integral_add (integrable_const 1) (hgi.const_mul _), integral_const_mul] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  have h2 : θ * K * ∫ ω, Real.exp (2 * lam * f ω ^ 2) ∂μ ≤ θ * K * Mx :=
    mul_le_mul_of_nonneg_left hint (by positivity)
  have h3 := Real.add_one_le_exp (θ * K * Mx)
  linarith

theorem PieceDirLp_holds : PieceDirLp := by
  intro hphi d _ hd A M hA hM
  obtain ⟨c, hc, C, htail⟩ := hphi d hd M hM
  have hd1 : 1 ≤ d := by omega
  set C' := max C 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  set lam := c / 4 with hlam
  have hl : 0 < lam := by positivity
  set Mx := Real.exp (c / 2) * (1 + C' * ∑' k : ℕ, Real.exp (-(c / 2)) ^ k) with hMx
  have hMx0 : 0 ≤ Mx :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one
      (mul_nonneg hC0 (tsum_nonneg fun _ => by positivity)))
  set K := (d.factorial : ℝ) / lam ^ d with hK
  set B := (2 * A + 5) ^ d with hB
  have hB0 : 0 < B := by positivity
  set C1 := B * K * Mx + 1 with hC1
  set P := B * C' * ((d.factorial : ℝ) / (c / 2) ^ d) with hP
  refine ⟨lam, hl, P + 1, C1, fun R hR => ?_⟩
  have := dirLp_arrowLaw_prob d
  set ν : Measure (ℕ → Fin d × Bool) := Measure.infinitePi fun _ : ℕ => arrowLaw d with hν
  have hνp : IsProbabilityMeasure ν := by
    rw [hν]
    infer_instance
  have hμp : IsProbabilityMeasure (arrowMeasure d) := by
    unfold arrowMeasure
    infer_instance
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hfm := siteDir_measurable d M R
  set f := siteDir d M R with hf
  have hev : ∀ y : Site d, MeasurePreserving (fun a : Site d → ℕ → Fin d × Bool => a y)
      (arrowMeasure d) ν :=
    fun y => measurePreserving_eval_infinitePi (fun _ : Site d => ν) y
  have hft : ∀ t : ℝ, 0 < t → ν {b | t < f b} ≤ ENNReal.ofReal (C' * Real.exp (-c * t ^ 2)) := by
    intro t ht
    rw [← (hev 0).measure_preimage
      (measurableSet_lt measurable_const hfm).nullMeasurableSet]
    exact (htail R hR 0 t ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  have hmom := lintegral_exp_sq_le ν f hfm (siteDir_nonneg d M R) c C' hc hC0 hft
  have h2l : 2 * lam = c / 2 := by
    rw [hlam]
    ring
  rw [← h2l] at hmom
  rw [h2l, ← hMx, ← h2l] at hmom
  have hmgf := mgf_cut_le ν d R hd1 hR f hfm lam Mx hl hMx0 hmom
  set θ := lam / (R : ℝ) ^ (d - 1) with hθ
  have hθ0 : 0 < θ := by positivity
  set N := ⌈A * R⌉₊ with hN
  set box := nbox (0 : Site d) (N + 1) with hbox
  set Z : Site d → (Site d → ℕ → Fin d × Bool) → ℝ := fun y a => cut d R f (a y) with hZ
  have hZm : ∀ y, Measurable (Z y) := fun y =>
    (cut_measurable d R f hfm).comp (measurable_pi_apply y)
  have hind : iIndepFun Z (arrowMeasure d) :=
    iIndepFun_infinitePi (P := fun _ : Site d => ν) (X := fun _ => cut d R f)
      fun _ => cut_measurable d R f hfm
  have hcard : (box.card : ℝ) ≤ B * (R : ℝ) ^ d := by
    have h1 : box.card = (2 * (N + 1) + 1) ^ d := by
      have h : ∀ i : Fin d, (Finset.Icc ((0 : Site d) i - (N + 1 : ℕ))
          ((0 : Site d) i + (N + 1 : ℕ))).card = 2 * (N + 1) + 1 := by
        intro i
        rw [Int.card_Icc, Pi.zero_apply]
        omega
      rw [hbox, nbox, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => h i,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : (N : ℝ) < A * R + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (2 * (N + 1) + 1 : ℝ) ≤ (2 * A + 5) * R := by nlinarith
    rw [h1, hB, ← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) h3 d
  have hmgfZ : ∀ y, mgf (Z y) (arrowMeasure d) θ ≤ Real.exp (θ * K * Mx) := by
    intro y
    have h : mgf (Z y) (arrowMeasure d) θ = mgf (cut d R f) ν θ := by
      rw [← (hev y).map_eq]
      exact (mgf_map (hev y).measurable.aemeasurable
        (Real.measurable_exp.comp
          ((cut_measurable d R f hfm).const_mul θ)).aestronglyMeasurable).symm
    rw [h]
    exact hmgf
  have hchern : (arrowMeasure d).real {a | C1 * (R : ℝ) ^ d ≤ (∑ y ∈ box, Z y) a}
      ≤ Real.exp (-lam * R) := by
    have hbound : ∀ a, (∑ y ∈ box, Z y) a ≤ box.card * (R : ℝ) ^ d := by
      intro a
      rw [Finset.sum_apply, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun y _ => ?_
      simp only [hZ, cut]
      split_ifs with h
      · rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) h _
      · positivity
    have hsm : Measurable (∑ y ∈ box, Z y) := by
      rw [Finset.sum_fn]
      exact Finset.measurable_sum _ fun y _ => hZm y
    have hint : Integrable (fun a => Real.exp (θ * (∑ y ∈ box, Z y) a)) (arrowMeasure d) := by
      refine Integrable.of_bound (Real.measurable_exp.comp (hsm.const_mul θ)).aestronglyMeasurable
        (Real.exp (θ * (box.card * (R : ℝ) ^ d))) (ae_of_all _ fun a => ?_)
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hbound a) hθ0.le)
    refine (measure_ge_le_exp_mul_mgf _ hθ0.le hint).trans ?_
    rw [hind.mgf_sum hZm]
    refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg)
      fun y _ => hmgfZ y) (Real.exp_pos _).le).trans ?_
    rw [Finset.prod_const, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hθR : θ * (R : ℝ) ^ d = lam * R := by
      have h : (R : ℝ) ^ d = (R : ℝ) ^ (d - 1) * R := by
        rw [← pow_succ, Nat.sub_add_cancel hd1]
      rw [hθ, h, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hR0.ne')]
    have h1 : (box.card : ℝ) * (θ * K * Mx) ≤ B * (R : ℝ) ^ d * (θ * K * Mx) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h2 : B * (R : ℝ) ^ d * (θ * K * Mx) = lam * R * (B * K * Mx) := by
      rw [← hθR]
      ring
    have h3 : -θ * (C1 * (R : ℝ) ^ d) = -(lam * R * C1) := by
      rw [← hθR]
      ring
    rw [h3]
    have h4 : lam * R * C1 = lam * R * (B * K * Mx) + lam * R := by
      rw [hC1]
      ring
    linarith
  have hunion : arrowMeasure d (⋃ y ∈ box, {a | Real.sqrt R < f (a y)})
      ≤ ENNReal.ofReal (P * Real.exp (-lam * R)) := by
    have h1 : ∀ y ∈ box, arrowMeasure d {a | Real.sqrt R < f (a y)}
        ≤ ENNReal.ofReal (C' * Real.exp (-c * R)) := by
      intro y _
      have h := hft (Real.sqrt R) (Real.sqrt_pos.2 hR0)
      rw [Real.sq_sqrt hR0.le, ← (hev y).measure_preimage
        (measurableSet_lt measurable_const hfm).nullMeasurableSet] at h
      exact h
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (R : ℝ) ^ d ≤ (d.factorial : ℝ) / (c / 2) ^ d * Real.exp (c / 2 * R) := by
      have h := Real.pow_div_factorial_le_exp (x := c / 2 * R) (by positivity) d
      rw [div_le_iff₀ (by positivity), mul_pow] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have h3 : Real.exp (c / 2 * R) * Real.exp (-c * R) ≤ Real.exp (-lam * R) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ lam * R := by positivity
      rw [hlam] at this ⊢
      linarith
    calc (box.card : ℝ) * (C' * Real.exp (-c * R))
        ≤ B * ((d.factorial : ℝ) / (c / 2) ^ d * Real.exp (c / 2 * R))
            * (C' * Real.exp (-c * R)) :=
          mul_le_mul_of_nonneg_right (hcard.trans (mul_le_mul_of_nonneg_left h2 hB0.le))
            (mul_nonneg hC0 (Real.exp_pos _).le)
      _ = P * (Real.exp (c / 2 * R) * Real.exp (-c * R)) := by
          rw [hP]
          ring
      _ ≤ P * Real.exp (-lam * R) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hsub : {a : Site d → ℕ → Fin d × Bool | ¬ T1 a N M R C1} ⊆
      (⋃ y ∈ box, {a | Real.sqrt R < f (a y)}) ∪
        {a | C1 * (R : ℝ) ^ d ≤ (∑ y ∈ box, Z y) a} := by
    intro a ha
    by_cases h : ∃ y ∈ box, Real.sqrt R < f (a y)
    · obtain ⟨y, hy, h⟩ := h
      exact Or.inl (Set.mem_biUnion hy h)
    refine Or.inr ?_
    have hZa : (∑ y ∈ box, Z y) a = ∑ y ∈ box, phiDir a M R y ^ (2 * d) := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hle : f (a y) ≤ Real.sqrt R := not_lt.1 fun hlt => h ⟨y, hy, hlt⟩
      have hsq : f (a y) ^ 2 ≤ R := by
        have := pow_le_pow_left₀ (siteDir_nonneg d M R (a y)) hle 2
        rwa [Real.sq_sqrt hR0.le] at this
      exact ite_eq_left hsq
    change C1 * (R : ℝ) ^ d ≤ (∑ y ∈ box, Z y) a
    rw [hZa]
    exact (not_le.1 ha).le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h2 : arrowMeasure d {a | C1 * (R : ℝ) ^ d ≤ (∑ y ∈ box, Z y) a}
      ≤ ENNReal.ofReal (Real.exp (-lam * R)) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hchern
  refine (add_le_add hunion h2).trans ?_
  have hP0 : 0 ≤ P := by positivity
  rw [← ENNReal.ofReal_add (mul_nonneg hP0 (Real.exp_pos _).le) (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end ArwPoint
