/-
A square integrable function on `ℝ⁴` which is weakly harmonic vanishes (`Q1_unique`): cut off
a Schwartz function, then pass to the Fourier side.
-/
import D4.Stage2.Large

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped NNReal Topology SchwartzMap FourierTransform ContDiff Laplacian InnerProductSpace

namespace D4

/-- A derivative of a smooth compactly supported function, rescaled by a factor at most one, obeys
the bound of the function itself. -/
private theorem Q1_unique_scale {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) {β c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) {i : ℕ} (hβ : ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ β) (x : E4) :
    ‖iteratedFDeriv ℝ i (fun y => f (c • y)) x‖ ≤ β := by
  set L : E4 →L[ℝ] E4 := c • ContinuousLinearMap.id ℝ E4 with hL
  have hcomp : (fun y => f (c • y)) = f ∘ L := by
    funext y; simp [hL]
  have hLn : ‖L‖ ≤ 1 := by
    rw [hL, norm_smul, Real.norm_of_nonneg hc0]
    exact (mul_le_mul hc1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans
        (mul_one 1).le
  rw [hcomp, L.iteratedFDeriv_comp_right hf x ENat.LEInfty.out]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hβ _)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hLn)

/-- The Laplacian is at most four times the second derivative. -/
private theorem Q1_unique_lap_le (f : E4 → ℝ) (x : E4) :
    ‖Δ f x‖ ≤ 4 * ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 4) ℝ)]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i : Fin 4, ‖iteratedFDeriv ℝ 2 f x ![EuclideanSpace.basisFun (Fin 4) ℝ i,
      EuclideanSpace.basisFun (Fin 4) ℝ i]‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
    intro i
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp [Fin.prod_univ_two]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  simp

/-- Weak harmonicity against the tests gives it against every real Schwartz function. -/
private theorem Q1_unique_cut (g : E4 → ℝ) (hg : MemLp g 2 volume)
    (h0 : ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ → ∫ x, g x * Δ ψ x = 0) (S : 𝓢(E4, ℝ)) :
    ∫ x, g x * Δ (S : E4 → ℝ) x = 0 := by
  let b : ContDiffBump (0 : E4) := ⟨1, 2, one_pos, one_lt_two⟩
  set B : 𝓢(E4, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff with hB
  set β : ℕ → ℝ := fun i => SchwartzMap.seminorm ℝ 0 i B with hβ
  have hβ0 : ∀ i, 0 ≤ β i := fun i => apply_nonneg _ _
  have hbβ : ∀ i x, ‖iteratedFDeriv ℝ i (b : E4 → ℝ) x‖ ≤ β i := fun i x =>
    B.norm_iteratedFDeriv_le_seminorm ℝ i x
  set c : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with hc
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  set χ : ℕ → E4 → ℝ := fun n y => b (c n • y) with hχ
  have hχs : ∀ n, ContDiff ℝ ∞ (χ n) := fun n =>
    (b.contDiff (n := ⊤)).comp (contDiff_const_smul _)
  set ψ : ℕ → E4 → ℝ := fun n y => χ n y * S y with hψ
  have hψs : ∀ n, ContDiff ℝ ∞ (ψ n) := fun n => (hχs n).mul (S.smooth _)
  have hψt : ∀ n, IsTestFn Set.univ (ψ n) := fun n =>
    ⟨hψs n, (b.hasCompactSupport.comp_smul (hc0 n).ne').mul_right, Set.subset_univ _⟩
  set D1 := SchwartzMap.fderivCLM ℝ E4 ℝ S with hD1
  set D2 := SchwartzMap.fderivCLM ℝ E4 (E4 →L[ℝ] ℝ) D1 with hD2
  set M : E4 → ℝ := fun x => 4 * (β 0 * ‖D2 x‖ + 2 * β 1 * ‖D1 x‖ + β 2 * ‖S x‖) with hM
  have hMmem : MemLp M 2 volume :=
    (((D2.memLp 2).norm.const_mul (β 0)).add ((D1.memLp 2).norm.const_mul (2 * β 1))
      |>.add ((S.memLp 2).norm.const_mul (β 2))).const_mul 4
  have hbound : ∀ n x, ‖Δ (ψ n) x‖ ≤ M x := by
    intro n x
    refine (Q1_unique_lap_le _ _).trans ?_
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (A := ℝ) (hχs n) (S.smooth ⊤) x (n := 2)
      ENat.LEInfty.out
    have h1 : ‖iteratedFDeriv ℝ 1 (S : E4 → ℝ) x‖ = ‖D1 x‖ := by
      rw [norm_iteratedFDeriv_one]; rfl
    have h2 : ‖iteratedFDeriv ℝ 2 (S : E4 → ℝ) x‖ = ‖D2 x‖ := by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]; rfl
    have hχb : ∀ i, ‖iteratedFDeriv ℝ i (χ n) x‖ ≤ β i := fun i =>
      Q1_unique_scale b.contDiff (hc0 n).le (hc1 n) (hbβ i) x
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, Nat.sub_zero, Nat.cast_one,
      one_mul, Nat.cast_ofNat,
      norm_iteratedFDeriv_zero, h1, h2] at hmul
    have h00 : ‖χ n x‖ ≤ β 0 := by
      simpa only [norm_iteratedFDeriv_zero] using hχb 0
    refine mul_le_mul_of_nonneg_left (hmul.trans ?_) (by norm_num)
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h00 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hχb 1) (by norm_num))
        (norm_nonneg _))) (mul_le_mul (hχb 2) (le_of_eq norm_iteratedFDeriv_zero)
        (norm_nonneg _) (hβ0 2))
  have hlim : ∀ x, Tendsto (fun n => g x * Δ (ψ n) x) atTop (𝓝 (g x * Δ (S : E4 → ℝ) x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx : ‖x‖ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith
    have heq : ψ n =ᶠ[𝓝 x] (S : E4 → ℝ) := by
      have hopen : Metric.ball (0 : E4) ((n : ℝ) + 1) ∈ 𝓝 x :=
        Metric.isOpen_ball.mem_nhds (by simpa using hx)
      filter_upwards [hopen] with y hy
      have hy' : ‖y‖ < (n : ℝ) + 1 := by simpa using hy
      have h1 : χ n y = 1 := by
        refine b.one_of_mem_closedBall ?_
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hc0 n).le]
        show c n * ‖y‖ ≤ 1
        exact (inv_mul_le_one₀ (by positivity)).2 hy'.le
      simp [hψ, h1]
    rw [(InnerProductSpace.laplacian_congr_nhds heq).eq_of_nhds]
  have htend : Tendsto (fun n => ∫ x, g x * Δ (ψ n) x) atTop (𝓝 (∫ x, g x * Δ (S : E4 → ℝ) x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * M x) (fun n => ?_)
      (hg.norm.integrable_mul hMmem) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ hlim)
    · refine hg.aestronglyMeasurable.mul ?_
      have : Continuous (Δ (ψ n)) := by
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (ψ n)
          (EuclideanSpace.basisFun (Fin 4) ℝ)]
        refine continuous_finsetSum _ fun i _ => ?_
        exact (continuous_eval_const _).comp
          ((hψs n).continuous_iteratedFDeriv ENat.LEInfty.out)
      exact this.aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound n x) (norm_nonneg _)
  have hzero : (fun n => ∫ x, g x * Δ (ψ n) x) = fun _ => (0 : ℝ) := funext fun n => h0 _ (hψt n)
  rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

theorem Q1_unique_holds : Q1_unique := by
  intro g hg h0
  have hgC : MemLp (fun x => (g x : ℂ)) 2 volume := hg.ofReal
  set G : Lp (α := E4) ℂ 2 := hgC.toLp _ with hG
  have hGae : (G : E4 → ℂ) =ᵐ[volume] fun x => (g x : ℂ) := hgC.coeFn_toLp
  set Gh := 𝓕 G with hGh
  -- the transform, weighted by `‖ξ‖²`, is zero against every real test
  have key : ∀ θ : E4 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ∫ ξ, θ ξ • ((‖ξ‖ ^ 2 : ℝ) • (Gh : E4 → ℂ) ξ) = 0 := by
    intro θ hθ hθc
    have hθC : HasCompactSupport (fun x => (θ x : ℂ)) := hθc.comp_left Complex.ofReal_zero
    set Θ : 𝓢(E4, ℂ) := hθC.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hθ) with hΘ
    set h : 𝓢(E4, ℂ) := 𝓕⁻ Θ with hh
    have hFh : 𝓕 h = Θ := FourierTransform.fourier_fourierInv_eq Θ
    have hFD : ∀ ξ, 𝓕 (Δ h) ξ = -(((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * θ ξ : ℝ) : ℂ) := by
      intro ξ
      have htg : (fun x : E4 => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
      have e : 𝓕 (Δ h) = -(2 * Real.pi) ^ 2 • SchwartzMap.smulLeftCLM ℂ
          (fun x : E4 => ‖x‖ ^ 2) Θ := by
        rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
          SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq, hFh]
      rw [e, smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg]
      rw [show Θ ξ = (θ ξ : ℂ) from rfl]
      simp only [Complex.real_smul]
      push_cast
      ring
    -- the function side
    have hzero : ∫ x, (g x : ℂ) * Δ (h : E4 → ℂ) x = 0 := by
      have hint : Integrable (fun x => (g x : ℂ) * Δ h x) volume :=
        hgC.integrable_mul ((Δ h).memLp 2)
      have hpart : ∀ L : ℂ →L[ℝ] ℝ, ∫ x, g x * L (Δ h x) = 0 := by
        intro L
        have h1 := Q1_unique_cut g hg h0 (SchwartzMap.postcompCLM L h)
        rw [← h1]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have h2 : (SchwartzMap.postcompCLM L h : E4 → ℝ) = L ∘ h := by
          funext y; simp
        simp only
        rw [h2, ContDiffAt.laplacian_CLM_comp_left (h.smooth 2).contDiffAt, Function.comp_apply,
          SchwartzMap.laplacian_apply]
      refine Complex.ext ?_ ?_
      · have h1 := Complex.reCLM.integral_comp_comm hint
        simp only [Complex.reCLM_apply, Complex.re_ofReal_mul] at h1
        rw [Complex.zero_re]
        simp only [← SchwartzMap.laplacian_apply]
        rw [← h1]
        exact hpart Complex.reCLM
      · have h1 := Complex.imCLM.integral_comp_comm hint
        simp only [Complex.imCLM_apply, Complex.im_ofReal_mul] at h1
        rw [Complex.zero_im]
        simp only [← SchwartzMap.laplacian_apply]
        rw [← h1]
        exact hpart Complex.imCLM
    -- Plancherel
    have hP : ⟪((Δ h).toLp 2 volume), G⟫_ℂ = ⟪(𝓕 (Δ h)).toLp 2 volume, Gh⟫_ℂ := by
      rw [← SchwartzMap.toLp_fourier_eq, hGh, Lp.inner_fourier_eq]
    have hleft : ⟪((Δ h).toLp 2 volume), G⟫_ℂ = 0 := by
      rw [MeasureTheory.L2.inner_def]
      have e : ∫ x, ⟪((Δ h).toLp 2 volume : E4 → ℂ) x, (G : E4 → ℂ) x⟫_ℂ
          = ∫ x, (starRingEnd ℂ) ((g x : ℂ) * Δ (h : E4 → ℂ) x) := by
        refine integral_congr_ae ?_
        filter_upwards [(Δ h).coeFn_toLp 2 volume, hGae] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal, SchwartzMap.laplacian_apply]
      rw [e, integral_conj, hzero, map_zero]
    have hright : ⟪(𝓕 (Δ h)).toLp 2 volume, Gh⟫_ℂ
        = -(((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ∫ ξ, θ ξ • ((‖ξ‖ ^ 2 : ℝ) • (Gh : E4 → ℂ) ξ) := by
      rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(𝓕 (Δ h)).coeFn_toLp 2 volume] with ξ h1
      rw [h1, RCLike.inner_apply, hFD, map_neg, Complex.conj_ofReal]
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [hleft, hright] at hP
    have hpi : -(((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      refine neg_ne_zero.2 (Complex.ofReal_ne_zero.2 ?_)
      positivity
    exact (mul_eq_zero.1 hP.symm).resolve_left hpi
  have hloc : LocallyIntegrable (fun ξ => (‖ξ‖ ^ 2 : ℝ) • (Gh : E4 → ℂ) ξ) volume := by
    have h1 : LocallyIntegrable (Gh : E4 → ℂ) volume :=
      (Lp.memLp Gh).locallyIntegrable one_le_two
    rw [← locallyIntegrableOn_univ] at h1 ⊢
    exact h1.continuousOn_smul isOpen_univ.isLocallyClosed
      (continuous_norm.pow 2).continuousOn
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc key
  have hGh0 : Gh = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have h0ae : ∀ᵐ ξ : E4 ∂volume, ξ ≠ 0 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hae, h0ae] with ξ h1 h2
    exact (smul_eq_zero.1 h1).resolve_left (by positivity)
  have hG0 : G = 0 := by
    have h1 : ‖Gh‖ = ‖G‖ := Lp.norm_fourier_eq G
    rw [hGh0, norm_zero] at h1
    exact norm_eq_zero.1 h1.symm
  have h2 : (G : E4 → ℂ) =ᵐ[volume] 0 := (Lp.eq_zero_iff_ae_eq_zero).1 hG0
  filter_upwards [h2, hGae] with x h3 h4
  have : (g x : ℂ) = 0 := by rw [← h4, h3]; rfl
  exact_mod_cast this

end D4

#print axioms D4.Q1_unique_holds
