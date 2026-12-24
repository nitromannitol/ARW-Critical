/-
Finite range of the lattice kernel and of `κ` (lem:scales).  The periodisation
of `χ` has Fourier coefficients given by the Fourier transform of `χ`, so it is a
polynomial in `cos θ = λ`; the support of `κ` follows from eq:scalebounds.
-/
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter Polynomial
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform

namespace D4

lemma S02_range_compact : IsCompact torusBox := by
  have h : torusBox = (fun y : Fin 4 → ℝ => (WithLp.toLp 2 y : E4)) ''
      Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi) := by
    ext ξ
    constructor
    · intro hξ
      exact ⟨WithLp.ofLp ξ, fun i _ => hξ i, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (Set.mem_univ i)
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private lemma S02_range_one (n : ℤ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (((n : ℂ) * Complex.I) * t)
      = if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  split_ifs with h
  · subst h
    simp
    ring
  · have hc : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have e : Complex.exp ((n : ℂ) * Complex.I * (Real.pi : ℂ))
        = Complex.exp ((n : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n, by push_cast; ring⟩
    rw [e, sub_self, zero_div]

/-- Orthogonality of the characters on the torus. -/
lemma S02_range_box (v : Z4) :
    ∫ ξ in torusBox, Real.cos (inner ℝ (toE v) ξ) = if v = 0 then (2 * Real.pi) ^ 4 else 0 := by
  have hmp := PiLp.volume_preserving_toLp (Fin 4)
  have hpre : (fun y : Fin 4 → ℝ => (WithLp.toLp 2 y : E4)) ⁻¹' torusBox
      = Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi) := by
    ext y
    exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩
  have hemb : MeasurableEmbedding (fun y : Fin 4 → ℝ => (WithLp.toLp 2 y : E4)) :=
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding
  have hC : ∫ ξ in torusBox, Complex.exp ((inner ℝ (toE v) ξ : ℝ) * Complex.I)
      = if v = 0 then (((2 * Real.pi) ^ 4 : ℝ) : ℂ) else 0 := by
    rw [← hmp.setIntegral_preimage_emb hemb, hpre, volume_pi, Measure.restrict_pi_pi]
    have e : ∀ y : Fin 4 → ℝ,
        Complex.exp ((inner ℝ (toE v) (WithLp.toLp 2 y : E4) : ℝ) * Complex.I)
          = ∏ i, Complex.exp ((((v i : ℤ) : ℂ) * Complex.I) * (y i : ℂ)) := by
      intro y
      rw [← Complex.exp_sum]
      congr 1
      rw [PiLp.inner_apply]
      push_cast [toE]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring
    simp_rw [e]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
      (fun (i : Fin 4) (t : ℝ) => Complex.exp ((((v i : ℤ) : ℂ) * Complex.I) * (t : ℂ)))]
    simp_rw [S02_range_one]
    split_ifs with h
    · subst h
      simp
    · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi])
  have hint : IntegrableOn (fun ξ : E4 => Complex.exp ((inner ℝ (toE v) ξ : ℝ) * Complex.I))
      torusBox := by
    refine ContinuousOn.integrableOn_compact S02_range_compact (Continuous.continuousOn ?_)
    fun_prop
  have hre : ∫ ξ in torusBox, Real.cos (inner ℝ (toE v) ξ)
      = (∫ ξ in torusBox, Complex.exp ((inner ℝ (toE v) ξ : ℝ) * Complex.I)).re := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    exact (Complex.exp_ofReal_mul_I_re _).symm
  rw [hre, hC]
  split_ifs
  · exact Complex.ofReal_re _
  · exact Complex.zero_re

lemma S02_range_lam_cont : Continuous lam := by
  unfold lam
  fun_prop

private lemma S02_range_pow (m : ℕ) : ∀ v : Z4, (m : ℤ) < ∑ i, |v i| →
    ∫ ξ in torusBox, Real.cos (inner ℝ (toE v) ξ) * lam ξ ^ m = 0 := by
  induction m with
  | zero =>
      intro v hv
      have h0 : v ≠ 0 := by
        rintro rfl
        simp at hv
      simp only [pow_zero, mul_one]
      rw [S02_range_box, ite_eq_right h0]
  | succ m ih =>
      intro v hv
      have hstep : ∀ (i : Fin 4) (s : ℤ), |s| = 1 →
          (m : ℤ) < ∑ j, |(v + Pi.single i s : Z4) j| := by
        intro i s hs
        have h1 : ∑ j, |v j| ≤ ∑ j, |(v + Pi.single i s : Z4) j| + 1 := by
          have h2 : ∀ j, |v j| ≤ |(v + Pi.single i s : Z4) j| + if j = i then 1 else 0 := by
            intro j
            rw [Pi.add_apply]
            rcases eq_or_ne j i with rfl | hj
            · rw [Pi.single_eq_same, ite_eq_left rfl]
              have := abs_sub_abs_le_abs_sub (v j) (v j + s)
              have e : v j - (v j + s) = -s := by ring
              rw [e, abs_neg, hs] at this
              linarith
            · rw [Pi.single_eq_of_ne hj, ite_eq_right hj, add_zero, add_zero]
          refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
          rw [Finset.sum_add_distrib]
          simp
        push_cast at hv ⊢
        omega
      have hinner : ∀ (i : Fin 4) (s : ℤ) (ξ : E4),
          inner ℝ (toE (v + Pi.single i s)) ξ = inner ℝ (toE v) ξ + (s : ℝ) * ξ i := by
        intro i s ξ
        have e : toE (v + Pi.single i s) = toE v + EuclideanSpace.single i (s : ℝ) := by
          ext j
          rcases eq_or_ne j i with rfl | hj
          · simp [toE]
          · simp [toE, hj]
        rw [e, inner_add_left, EuclideanSpace.inner_single_left]
        simp
      have hint : ∀ w : Z4, IntegrableOn (fun ξ => Real.cos (inner ℝ (toE w) ξ) * lam ξ ^ m)
          torusBox := by
        intro w
        refine ContinuousOn.integrableOn_compact S02_range_compact (Continuous.continuousOn ?_)
        have := S02_range_lam_cont
        fun_prop
      have e : ∀ ξ : E4, Real.cos (inner ℝ (toE v) ξ) * lam ξ ^ (m + 1)
          = ∑ i : Fin 4, (Real.cos (inner ℝ (toE (v + Pi.single i 1)) ξ) * lam ξ ^ m
              + Real.cos (inner ℝ (toE (v + Pi.single i (-1))) ξ) * lam ξ ^ m) / 8 := by
        intro ξ
        have h2 : ∀ i : Fin 4, (Real.cos (inner ℝ (toE (v + Pi.single i 1)) ξ) * lam ξ ^ m
              + Real.cos (inner ℝ (toE (v + Pi.single i (-1))) ξ) * lam ξ ^ m) / 8
            = (Real.cos (inner ℝ (toE v) ξ) * lam ξ ^ m / 4) * Real.cos (ξ i) := by
          intro i
          rw [hinner, hinner]
          push_cast
          rw [one_mul, neg_one_mul, Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]
          ring
        rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, pow_succ]
        unfold lam
        ring
      simp_rw [e]
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_div, integral_add (hint _) (hint _),
          ih _ (hstep i 1 (by norm_num)), ih _ (hstep i (-1) (by norm_num))]
        simp
      · exact fun i _ => ((hint _).add (hint _)).div_const 8

/-- A polynomial in `λ` of degree below `|v|₁` is orthogonal to the character `v`. -/
lemma S02_range_orth (p : ℝ[X]) (v : Z4) (hv : (p.natDegree : ℤ) < ∑ i, |v i|) :
    ∫ ξ in torusBox, Real.cos (inner ℝ (toE v) ξ) * p.eval (lam ξ) = 0 := by
  have hint : ∀ k : ℕ, IntegrableOn
      (fun ξ => p.coeff k * (Real.cos (inner ℝ (toE v) ξ) * lam ξ ^ k)) torusBox := by
    intro k
    refine ContinuousOn.integrableOn_compact S02_range_compact (Continuous.continuousOn ?_)
    have := S02_range_lam_cont
    fun_prop
  have e : ∀ ξ : E4, Real.cos (inner ℝ (toE v) ξ) * p.eval (lam ξ)
      = ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k * (Real.cos (inner ℝ (toE v) ξ) * lam ξ ^ k) := by
    intro ξ
    rw [eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => hint k]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [integral_const_mul, S02_range_pow k v, mul_zero]
  have : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  omega

/-- The periodisation of `χ` at scale `t` is a polynomial in `cos θ` of degree `O(t)`. -/
private lemma S02_range_period {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t → ∃ p : ℝ[X], (p.natDegree : ℝ) ≤ B * t ∧
      ∀ θ : ℝ, ∑' j : ℤ, χ (t * (θ + 2 * Real.pi * j)) = p.eval (Real.cos θ) := by
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ w : ℝ, A < |w| →
      𝓕 (fun s : ℝ => (χ s : ℂ)) w = 0 := by
    obtain ⟨A, hA⟩ := hχ.fourier_support.isCompact.isBounded.exists_norm_le
    refine ⟨max A 0, le_max_right _ _, fun w hw => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    have h1 := hA w h
    rw [Real.norm_eq_abs] at h1
    exact absurd (h1.trans (le_max_left A 0)) (not_le.mpr hw)
  refine ⟨2 * Real.pi * A, by positivity, fun t ht => ?_⟩
  set a : ℝ := 2 * Real.pi * t with ha
  have ha0 : 0 < a := by positivity
  set g : C(ℝ, ℂ) := ⟨fun u => (χ (a * u) : ℂ), by fun_prop⟩ with hg
  -- decay of `g`
  have hdecay : (g : ℝ → ℂ) =O[cocompact ℝ] fun u => |u| ^ (-(2 : ℝ)) := by
    obtain ⟨C, hC0, hC⟩ := χ.decay 2 0
    refine Asymptotics.IsBigO.of_bound (C / a ^ 2) ?_
    have hne : ∀ᶠ u : ℝ in cocompact ℝ, u ≠ 0 :=
      (isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact
    filter_upwards [hne] with u hu
    have h1 := hC (a * u)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos ha0] at h1
    have hu2 : 0 < |u| ^ 2 := by positivity
    have e : |u| ^ (-(2 : ℝ)) = (|u| ^ 2)⁻¹ := by
      rw [Real.rpow_neg (abs_nonneg u), Real.rpow_two]
    have e1 : ‖g u‖ = |χ (a * u)| := Complex.norm_real _
    rw [e1, Real.norm_of_nonneg (by positivity), e, ← div_eq_mul_inv, div_div,
      le_div_iff₀ (by positivity)]
    calc |χ (a * u)| * (a ^ 2 * |u| ^ 2) = (a * |u|) ^ 2 * |χ (a * u)| := by ring
      _ ≤ C := h1
  have hsum : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable fun n : ℤ => ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ := fun K =>
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((isBigO_norm_restrict_cocompact g zero_lt_two hdecay K).comp_tendsto
        Int.tendsto_coe_cofinite)
  let F : C(UnitAddCircle, ℂ) :=
    ⟨(g.periodic_tsum_comp_add_zsmul 1).lift, continuous_coinduced_dom.mpr (map_continuous _)⟩
  have hcoef : ∀ m : ℤ, fourierCoeff F m = 𝓕 (g : ℝ → ℂ) m := fun m =>
    Real.fourierCoeff_tsum_comp_add hsum m
  set M : ℕ := ⌊a * A⌋₊ with hM
  have hzero : ∀ m : ℤ, m ∉ Finset.Icc (-(M : ℤ)) M → fourierCoeff F m = 0 := by
    intro m hm
    have h1 : (M : ℤ) < |m| := by
      rw [Finset.mem_Icc, ← abs_le, not_le] at hm
      exact hm
    have h2 : a * A < |(m : ℝ)| := by
      have h3 : (M : ℤ) + 1 ≤ |m| := by omega
      have h4 : (M : ℝ) + 1 ≤ |(m : ℝ)| := by exact_mod_cast h3
      exact lt_of_lt_of_le (Nat.lt_floor_add_one _) h4
    rw [hcoef, Real.fourier_real_eq_integral_exp_smul]
    have e : (fun v : ℝ => Complex.exp (((-2 * Real.pi * v * (m : ℝ) : ℝ) : ℂ) * Complex.I) • g v)
        = fun v : ℝ => (fun s : ℝ =>
            Complex.exp (((-2 * Real.pi * s * ((m : ℝ) / a) : ℝ) : ℂ) * Complex.I) • (χ s : ℂ))
              (a * v) := by
      funext v
      have : -2 * Real.pi * v * (m : ℝ) = -2 * Real.pi * (a * v) * ((m : ℝ) / a) := by
        field_simp
      rw [this]
      rfl
    rw [e, Measure.integral_comp_mul_left (fun s : ℝ =>
      Complex.exp (((-2 * Real.pi * s * ((m : ℝ) / a) : ℝ) : ℂ) * Complex.I) • (χ s : ℂ)) a,
      ← Real.fourier_real_eq_integral_exp_smul (fun s : ℝ => (χ s : ℂ)), hA, smul_zero]
    rw [abs_div, abs_of_pos ha0, lt_div_iff₀ ha0, mul_comm]
    exact h2
  have hsumm : Summable (fourierCoeff F) :=
    summable_of_ne_finset_zero hzero
  have hser : ∀ θ : ℝ, ((∑' j : ℤ, χ (t * (θ + 2 * Real.pi * j)) : ℝ) : ℂ)
      = ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          fourierCoeff F m * Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) := by
    intro θ
    set u : ℝ := θ / (2 * Real.pi) with hu
    have h1 := has_pointwise_sum_fourier_series_of_summable hsumm (u : UnitAddCircle)
    have h2 : HasSum (fun m : ℤ => fourierCoeff F m • fourier m (u : UnitAddCircle))
        (∑ m ∈ Finset.Icc (-(M : ℤ)) M, fourierCoeff F m • fourier m (u : UnitAddCircle)) :=
      hasSum_sum_of_ne_finset_zero fun m hm => by rw [hzero m hm, zero_smul]
    have h3 : F (u : UnitAddCircle) = ((∑' j : ℤ, χ (t * (θ + 2 * Real.pi * j)) : ℝ) : ℂ) := by
      have h4 : F (u : UnitAddCircle) = ∑' n : ℤ, (g.comp (ContinuousMap.addRight (n • (1 : ℝ)))) u
          := by
        have hs : Summable fun n : ℤ => g.comp (ContinuousMap.addRight (n • (1 : ℝ))) := by
          have : Summable fun n : ℤ => g.comp (ContinuousMap.addRight (n : ℝ)) :=
            ContinuousMap.summable_of_locally_summable_norm hsum
          simpa only [zsmul_one] using this
        exact (ContinuousMap.hasSum_apply hs.hasSum u).tsum_eq.symm
      rw [h4, Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      show ((χ (a * (u + n • (1 : ℝ))) : ℝ) : ℂ) = _
      rw [zsmul_one]
      have : a * (u + n) = t * (θ + 2 * Real.pi * n) := by
        rw [ha, hu]
        field_simp
      rw [this]
    rw [← h3, h1.unique h2]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_eq_mul, fourier_coe_apply]
    congr 2
    rw [hu]
    push_cast
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have heven : ∀ θ : ℝ, ∑' j : ℤ, χ (t * (-θ + 2 * Real.pi * j))
      = ∑' j : ℤ, χ (t * (θ + 2 * Real.pi * j)) := by
    intro θ
    rw [← (Equiv.neg ℤ).tsum_eq fun j : ℤ => χ (t * (-θ + 2 * Real.pi * j))]
    refine tsum_congr fun j => ?_
    have : t * (-θ + 2 * Real.pi * ((Equiv.neg ℤ) j : ℤ))
        = -(t * (θ + 2 * Real.pi * j)) := by
      simp
      ring
    rw [this, hχ.even]
  refine ⟨∑ m ∈ Finset.Icc (-(M : ℤ)) M,
    C (fourierCoeff F m).re * Chebyshev.T ℝ m, ?_, fun θ => ?_⟩
  · have h1 : (∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        C (fourierCoeff F m).re * Chebyshev.T ℝ m).natDegree ≤ M := by
      refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [Chebyshev.natDegree_T]
      rw [Finset.mem_Icc] at hm
      omega
    refine (Nat.cast_le.mpr h1).trans ((Nat.floor_le (by positivity)).trans (le_of_eq ?_))
    rw [ha]
    ring
  · have h1 := congrArg Complex.re (hser θ)
    have h2 := congrArg Complex.re (hser (-θ))
    rw [Complex.ofReal_re, Complex.re_sum] at h1 h2
    rw [heven] at h2
    have h3 : ∑' j : ℤ, χ (t * (θ + 2 * Real.pi * j))
        = ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
            ((fourierCoeff F m * Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I)).re
              + (fourierCoeff F m * Complex.exp (((m : ℝ) * (-θ) : ℝ) * Complex.I)).re) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← h1, ← h2]
      ring
    rw [h3, eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eval_mul, eval_C, Chebyshev.T_real_cos]
    simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      mul_neg, Real.cos_neg, Real.sin_neg]
    ring

/-- `K̂_t` is a polynomial in `λ` of degree `O(t)`. -/
lemma S02_range_poly {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t → ∃ p : ℝ[X], (p.natDegree : ℝ) ≤ B * t ∧
      ∀ ξ : E4, Khat χ t ξ = p.eval (lam ξ) := by
  obtain ⟨B, hB0, hB⟩ := S02_range_period hχ
  refine ⟨B, hB0, fun t ht => ?_⟩
  obtain ⟨p, hp, he⟩ := hB t ht
  refine ⟨C (4 * nuStar ^ 2 * (t ^ 4 / moment χ 4 + t ^ 2 / (6 * moment χ 2))) * p,
    le_trans (Nat.cast_le.mpr (natDegree_C_mul_le _ _)) hp, fun ξ => ?_⟩
  have hl : |lam ξ| ≤ 1 := by
    unfold lam
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (by norm_num)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Real.abs_cos_le_one (ξ i)).trans ?_
    simp
  have hc : Real.cos (theta ξ) = lam ξ :=
    Real.cos_arccos (abs_le.mp hl).1 (abs_le.mp hl).2
  unfold Khat
  rw [eval_mul, eval_C, he, hc]

private lemma S02_range_l1 (x : Z4) : ‖toE x‖ ≤ ((∑ i, |x i| : ℤ) : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by exact_mod_cast Finset.sum_nonneg fun i _ => abs_nonneg (x i), ?_⟩
  push_cast
  refine Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg ((x i : ℤ) : ℝ)) |>.trans' ?_
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  simp [toE]

theorem S02_range_holds (h1 : S06_scalebounds) (h2 : S07_kappa) : S02_range := by
  intro χ hχ
  obtain ⟨B, hB0, hB⟩ := S02_range_poly hχ
  set R : ℝ := max 1 B with hR
  have hK : ∀ t : ℝ, 0 < t → ∀ x : Z4, R * t < ‖toE x‖ → Klat χ t x = 0 := by
    intro t ht x hx
    obtain ⟨p, hp, he⟩ := hB t ht
    have hdeg : (p.natDegree : ℤ) < ∑ i, |x i| := by
      have h3 : (p.natDegree : ℝ) < ((∑ i, |x i| : ℤ) : ℝ) :=
        lt_of_le_of_lt (hp.trans (mul_le_mul_of_nonneg_right (le_max_right 1 B) ht.le))
          (lt_of_lt_of_le hx (S02_range_l1 x))
      exact_mod_cast h3
    unfold Klat
    simp_rw [he]
    rw [S02_range_orth p x hdeg, mul_zero]
  refine ⟨R, le_max_left _ _, hK, fun x hx => ?_⟩
  obtain ⟨C₀, hC⟩ := h1 χ hχ
  have hcont := (h2 χ hχ).1
  set z : ℕ → Z4 := fun n => cell n x with hz
  have herr : ∀ n : ℕ, ‖toE (z n) - (n : ℝ) • x‖ ≤ 2 := by
    intro n
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h3 : ∀ i : Fin 4, ‖(toE (z n) - (n : ℝ) • x) i‖ ^ 2 ≤ 1 := by
      intro i
      have e : (toE (z n) - (n : ℝ) • x) i = (⌊(n : ℝ) * x i⌋ : ℝ) - (n : ℝ) * x i := by
        simp [toE, hz, cell]
      rw [e, Real.norm_eq_abs, sq_abs]
      have ha := Int.floor_le ((n : ℝ) * x i)
      have hb := Int.lt_floor_add_one ((n : ℝ) * x i)
      nlinarith
    refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
    norm_num
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toE (z n)) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (n : ℝ)⁻¹ • toE (z n) - x = (n : ℝ)⁻¹ • (toE (z n) - (n : ℝ) • x) := by
      rw [smul_sub, inv_smul_smul₀ hn0.ne']
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hn0.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (herr n) (inv_nonneg.mpr hn0.le)
  have hbig : ∀ᶠ n : ℕ in atTop, R < ‖(n : ℝ)⁻¹ • toE (z n)‖ :=
    hlim.norm.eventually (eventually_gt_nhds hx)
  have hk0 : Tendsto (fun n : ℕ => kappa χ ((n : ℝ)⁻¹ • toE (z n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => |C₀| / (n : ℝ)) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (|C₀|))
    filter_upwards [hbig, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hbig' : R * n < ‖toE (z n)‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hn0.le, ← div_eq_inv_mul,
        lt_div_iff₀ hn0] at hn
      exact hn
    have h3 := (hC n hn1').1 (z n)
    rw [hK n hn0 (z n) hbig', zero_sub, abs_neg] at h3
    rw [Real.norm_eq_abs]
    refine h3.trans ?_
    refine (div_le_div_of_nonneg_right (le_abs_self C₀) (by positivity)).trans ?_
    refine div_le_div_of_nonneg_left (abs_nonneg _) hn0 ?_
    nlinarith
  exact tendsto_nhds_unique ((hcont.tendsto x).comp hlim) hk0

end D4
