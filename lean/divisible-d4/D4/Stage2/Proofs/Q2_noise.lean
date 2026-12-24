/-
The white noise of the large scale limit is the one of its potential (`Q2_noise`): for a test
`ψ` the mean square of `Y(φ) + ν_* W(ψ)` is `ν_*² ‖g_φ - ψ‖²`, by polarising the variance.
-/
import D4.Stage2.Large

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped NNReal Topology SchwartzMap FourierTransform Laplacian InnerProductSpace

namespace D4

private theorem Q2_noise_lap_zero {ψ : E4 → ℝ} {x : E4} (hx : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ)) :
    Δ ψ x = 0 := by
  rw [(InnerProductSpace.laplacian_congr_nhds hx).eq_of_nhds,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 4) ℝ)]
  simp

/-- The Laplacian of a test function is a test function. -/
private theorem Q2_noise_lap_test {ψ : E4 → ℝ} (hψ : IsTestFn Set.univ ψ) :
    IsTestFn Set.univ (Δ ψ) := by
  set H : 𝓢(E4, ℝ) := hψ.2.1.toSchwartzMap hψ.1 with hH
  have e : ((Δ H : 𝓢(E4, ℝ)) : E4 → ℝ) = Δ ψ := funext fun x => by
    rw [SchwartzMap.laplacian_apply]; rfl
  refine ⟨e ▸ (Δ H).smooth ⊤, ?_, Set.subset_univ _⟩
  refine HasCompactSupport.intro hψ.2.1 fun x hx => ?_
  exact Q2_noise_lap_zero (notMem_tsupport_iff_eventuallyEq.1 hx)

/-- Green's identity for test functions. -/
private theorem Q2_noise_green {ψ θ : E4 → ℝ} (hψ : IsTestFn Set.univ ψ)
    (hθ : IsTestFn Set.univ θ) : ∫ x, ψ x * Δ θ x = ∫ x, Δ ψ x * θ x := by
  have h := SchwartzMap.integral_mul_laplacian_right_eq_left (𝕜 := ℝ) (μ := (volume : Measure E4))
    (hψ.2.1.toSchwartzMap hψ.1) (hθ.2.1.toSchwartzMap hθ.1)
  simp only [SchwartzMap.laplacian_apply] at h
  exact h

private theorem Q2_noise_lap_integral {ψ : E4 → ℝ} (hψ : IsTestFn Set.univ ψ) :
    ∫ x, Δ ψ x = 0 := by
  obtain ⟨R, hR⟩ := hψ.2.1.isCompact.isBounded.subset_closedBall (0 : E4)
  have hR1 : (0 : ℝ) < |R| + 1 := by positivity
  let b : ContDiffBump (0 : E4) := ⟨|R| + 1, |R| + 2, hR1, by linarith⟩
  have hb : IsTestFn Set.univ (b : E4 → ℝ) :=
    ⟨b.contDiff, b.hasCompactSupport, Set.subset_univ _⟩
  have hsupp : ∀ x, x ∈ tsupport ψ → x ∈ Metric.ball (0 : E4) (|R| + 1) := by
    intro x hx
    have h := hR hx
    rw [mem_closedBall_zero_iff] at h
    rw [mem_ball_zero_iff]
    linarith [le_abs_self R]
  have h1 : ∫ x, Δ ψ x = ∫ x, Δ ψ x * b x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport ψ
    · have : (b : E4 → ℝ) x = 1 :=
        b.one_of_mem_closedBall (Metric.ball_subset_closedBall (hsupp x hx))
      simp [this]
    · simp [Q2_noise_lap_zero (notMem_tsupport_iff_eventuallyEq.1 hx)]
  rw [h1, ← Q2_noise_green hψ hb]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport ψ
  · have h2 : (b : E4 → ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hsupp x hx)] with y hy
      exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    have h3 : Δ (b : E4 → ℝ) x = 0 := by
      rw [(InnerProductSpace.laplacian_congr_nhds h2).eq_of_nhds,
        InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
          (EuclideanSpace.basisFun (Fin 4) ℝ)]
      simp [iteratedFDeriv_const_of_ne (two_ne_zero)]
    simp [h3]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem Q2_noise_memLp_test {ψ : E4 → ℝ} (hψ : IsTestFn Set.univ ψ) :
    MemLp ψ 2 volume :=
  hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1

private theorem Q2_noise_sq_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (c : ℝ) :
    ∫ x, (a x + c * b x) ^ 2 ∂μ
      = (∫ x, a x ^ 2 ∂μ) + 2 * c * (∫ x, a x * b x ∂μ) + c ^ 2 * ∫ x, b x ^ 2 ∂μ := by
  have h1 : Integrable (fun x => a x ^ 2) μ := ha.integrable_sq
  have h2 : Integrable (fun x => a x * b x) μ := ha.integrable_mul hb
  have h3 : Integrable (fun x => b x ^ 2) μ := hb.integrable_sq
  have e : (fun x => (a x + c * b x) ^ 2)
      = fun x => (a x ^ 2 + (2 * c) * (a x * b x)) + c ^ 2 * b x ^ 2 := by
    funext x; ring
  have h12 : Integrable (fun x => a x ^ 2 + (2 * c) * (a x * b x)) μ := h1.add (h2.const_mul _)
  rw [e, integral_add h12 (h3.const_mul _), integral_add h1 (h2.const_mul _),
    integral_const_mul, integral_const_mul]

theorem Q2_noise_holds (q1p : Q1_potential) (q1u : Q1_unique) (q2v : Q2_variance) : Q2_noise := by
  intro χ hχ Ω _ P _ X F hin Xlim hXlim Wn hN φ hφ hφ0 g hg hpot
  have hν : 0 < nuStar := by
    unfold nuStar
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))
  set Y : (E4 → ℝ) → Ω → ℝ := fun ψ ω => Xlim ψ ω + ∫ x, F x ω * ψ x with hY
  -- the variance, for any square integrable potential
  have hvar : ∀ φ' : E4 → ℝ, IsTestFn Set.univ φ' → ∫ x, φ' x = 0 →
      ∀ g' : E4 → ℝ, MemLp g' 2 volume → IsPotential φ' g' →
      MemLp (Y φ') 2 P ∧ ∫ ω, Y φ' ω ^ 2 ∂P = nuStar ^ 2 * ∫ x, g' x ^ 2 := by
    intro φ' hφ' hφ'0 g' hg' hpot'
    obtain ⟨g0, hg0, hpot0, hcov⟩ := q1p φ' hφ' hφ'0
    have hae : g' =ᵐ[volume] g0 := by
      have h := q1u (g' - g0) (hg'.sub hg0) fun θ hθ => by
        have hL := Q2_noise_memLp_test (Q2_noise_lap_test hθ)
        have h1 : Integrable (fun x => g' x * Δ θ x) volume := hg'.integrable_mul hL
        have h2 : Integrable (fun x => g0 x * Δ θ x) volume := hg0.integrable_mul hL
        simp only [Pi.sub_apply, sub_mul]
        rw [integral_sub h1 h2, hpot' θ hθ, hpot0 θ hθ, sub_self]
      filter_upwards [h] with x hx
      simpa [sub_eq_zero] using hx
    have hsq : ∫ x, g' x ^ 2 = membraneCov4 1 φ' φ' := by
      rw [← hcov]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    have hnn : 0 ≤ membraneCov4 1 φ' φ' := hsq ▸ integral_nonneg fun x => sq_nonneg _
    have hscale : membraneCov4 (nuStar ^ 2) φ' φ' = nuStar ^ 2 * membraneCov4 1 φ' φ' := by
      unfold membraneCov4; ring
    obtain ⟨hm, hlaw⟩ := q2v χ hχ Ω P X F hin Xlim hXlim φ' hφ' hφ'0
    have hm' : AEMeasurable (Y φ') P := hm
    have hlaw' : P.map (Y φ')
        = gaussianReal 0 (membraneCov4 (nuStar ^ 2) φ' φ').toNNReal := hlaw
    have hmem : MemLp (Y φ') 2 P := by
      have h : MemLp id 2 (P.map (Y φ')) := by
        rw [hlaw']; exact memLp_id_gaussianReal 2
      exact (memLp_map_measure_iff aestronglyMeasurable_id hm').1 h
    refine ⟨hmem, ?_⟩
    have h1 : ∫ ω, Y φ' ω ^ 2 ∂P = ∫ y, y ^ 2 ∂(P.map (Y φ')) :=
      (integral_map hm' (by fun_prop : AEStronglyMeasurable (fun y : ℝ => y ^ 2) _)).symm
    have h2 : ∫ y, y ^ 2 ∂(gaussianReal 0 (membraneCov4 (nuStar ^ 2) φ' φ').toNNReal)
        = ((membraneCov4 (nuStar ^ 2) φ' φ').toNNReal : ℝ) := by
      rw [← variance_id_gaussianReal (μ := 0),
        variance_of_integral_eq_zero aemeasurable_id (by simp)]
      rfl
    rw [h1, hlaw', h2, Real.coe_toNNReal _ (by rw [hscale]; positivity), hscale, hsq]
  -- linearity
  have hint : ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ → ∀ ω,
      Integrable (fun x => F x ω * ψ x) volume ∧
      ∀ l, Integrable (fun x => X l x ω * ψ x) volume := by
    intro ψ hψ ω
    refine ⟨?_, fun l => ?_⟩
    · exact ((hin.pinned.continuous ω).mul hψ.1.continuous).integrable_of_hasCompactSupport
        hψ.2.1.mul_left
    · have h : Continuous fun x => X l x ω :=
        (hin.scale.continuous ω).comp (Continuous.prodMk_right l)
      exact (h.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left
  have hadd : ∀ ψ₁ ψ₂ : E4 → ℝ, IsTestFn Set.univ ψ₁ → IsTestFn Set.univ ψ₂ →
      IsTestFn Set.univ (ψ₁ + ψ₂) → Y (ψ₁ + ψ₂) =ᵐ[P] fun ω => Y ψ₁ ω + Y ψ₂ ω := by
    intro ψ₁ ψ₂ h₁ h₂ h₁₂
    set D : Ω → ℝ := fun ω => Xlim (ψ₁ + ψ₂) ω - Xlim ψ₁ ω - Xlim ψ₂ ω with hD
    set a : (E4 → ℝ) → ℝ≥0 → Ω → ℝ := fun ψ l ω => (∫ x, X l x ω * ψ x) - Xlim ψ ω with ha
    have hle : ∀ l, eLpNorm D 2 P
        ≤ eLpNorm (a ψ₁ l) 2 P + eLpNorm (a ψ₂ l) 2 P + eLpNorm (a (ψ₁ + ψ₂) l) 2 P := by
      intro l
      have e : D = a ψ₁ l + a ψ₂ l - a (ψ₁ + ψ₂) l := by
        funext ω
        have h : ∫ x, X l x ω * (ψ₁ + ψ₂) x
            = (∫ x, X l x ω * ψ₁ x) + ∫ x, X l x ω * ψ₂ x := by
          simp only [Pi.add_apply, mul_add]
          exact integral_add ((hint ψ₁ h₁ ω).2 l) ((hint ψ₂ h₂ ω).2 l)
        simp only [hD, ha, Pi.add_apply, Pi.sub_apply]
        simp only [Pi.add_apply] at h
        rw [h]; ring
      rw [e]
      refine (eLpNorm_sub_le one_le_two).trans ?_
      exact add_le_add (eLpNorm_add_le one_le_two) le_rfl
    have hlim : Tendsto (fun l => eLpNorm (a ψ₁ l) 2 P + eLpNorm (a ψ₂ l) 2 P
        + eLpNorm (a (ψ₁ + ψ₂) l) 2 P) atTop (𝓝 0) := by
      have h := ((hXlim ψ₁ h₁).2.add (hXlim ψ₂ h₂).2).add (hXlim _ h₁₂).2
      simp only [add_zero] at h
      exact h
    have h0 : eLpNorm D 2 P = 0 :=
      le_antisymm (ge_of_tendsto' hlim hle) zero_le
    have h3 := (eLpNorm_eq_zero_iff two_ne_zero).1 h0
    filter_upwards [h3] with ω hω
    have hF : ∫ x, F x ω * (ψ₁ + ψ₂) x = (∫ x, F x ω * ψ₁ x) + ∫ x, F x ω * ψ₂ x := by
      simp only [Pi.add_apply, mul_add]
      exact integral_add (hint ψ₁ h₁ ω).1 (hint ψ₂ h₂ ω).1
    simp only [hD, Pi.zero_apply] at hω
    simp only [hY]
    rw [hF]
    linarith
  -- the noise
  have hWm : ∀ f : E4 → ℝ, MemLp f 2 volume → MemLp (Wn f) 2 P := fun f hf =>
    (hN.white.gaussian.hasGaussianLaw_eval ⟨f, hf⟩).memLp_two
  have hWsq : ∀ f : E4 → ℝ, MemLp f 2 volume → ∫ ω, Wn f ω ^ 2 ∂P = ∫ x, f x ^ 2 := by
    intro f hf
    simp only [sq]
    exact hN.white.covariance f f hf hf
  obtain ⟨hYφ, hYφ2⟩ := hvar φ hφ hφ0 g hg hpot
  have htest : ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ →
      ∫ ω, (Y φ ω + nuStar * Wn ψ ω) ^ 2 ∂P = nuStar ^ 2 * ∫ x, (g x - ψ x) ^ 2 := by
    intro ψ hψ
    have hψm := Q2_noise_memLp_test hψ
    have hD := Q2_noise_lap_test hψ
    have hD0 := Q2_noise_lap_integral hψ
    have hDm := Q2_noise_memLp_test hD
    have hsumT : IsTestFn Set.univ (φ + Δ ψ) :=
      ⟨hφ.1.add hD.1, hφ.2.1.add hD.2.1, Set.subset_univ _⟩
    have hsum0 : ∫ x, (φ + Δ ψ) x = 0 := by
      have h1 : Integrable φ volume := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
      have h2 : Integrable (Δ ψ) volume := hD.1.continuous.integrable_of_hasCompactSupport hD.2.1
      simp only [Pi.add_apply]
      rw [integral_add h1 h2, hφ0, hD0, add_zero]
    have hpotD : IsPotential (Δ ψ) (fun x => (-8) * ψ x) := by
      intro θ hθ
      simp only [mul_assoc]
      rw [integral_const_mul, Q2_noise_green hψ hθ]
      ring
    have hpotS : IsPotential (φ + Δ ψ) (fun x => g x + (-8) * ψ x) := by
      intro θ hθ
      have hL := Q2_noise_memLp_test (Q2_noise_lap_test hθ)
      have hθm := Q2_noise_memLp_test hθ
      have h1 : Integrable (fun x => g x * Δ θ x) volume := hg.integrable_mul hL
      have h2 : Integrable (fun x => ψ x * Δ θ x) volume := hψm.integrable_mul hL
      have h3 : Integrable (fun x => φ x * θ x) volume :=
        (Q2_noise_memLp_test hφ).integrable_mul hθm
      have h4 : Integrable (fun x => Δ ψ x * θ x) volume := hDm.integrable_mul hθm
      have e1 : (fun x => (g x + (-8) * ψ x) * Δ θ x)
          = fun x => g x * Δ θ x + (-8) * (ψ x * Δ θ x) := by funext x; ring
      have e2 : (fun x => (φ + Δ ψ) x * θ x) = fun x => φ x * θ x + Δ ψ x * θ x := by
        funext x; simp only [Pi.add_apply]; ring
      rw [e1, e2, integral_add h1 (h2.const_mul _), integral_const_mul, integral_add h3 h4,
        hpot θ hθ, Q2_noise_green hψ hθ]
      ring
    obtain ⟨hYD, hYD2⟩ := hvar (Δ ψ) hD hD0 (fun x => (-8) * ψ x) (hψm.const_mul (-8)) hpotD
    obtain ⟨_, hYS2⟩ := hvar (φ + Δ ψ) hsumT hsum0 (fun x => g x + (-8) * ψ x)
      (hg.add (hψm.const_mul (-8))) hpotS
    have hlin := hadd φ (Δ ψ) hφ hD hsumT
    have e1 : ∫ ω, Y (φ + Δ ψ) ω ^ 2 ∂P = ∫ ω, (Y φ ω + 1 * Y (Δ ψ) ω) ^ 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hlin] with ω h
      rw [h, one_mul]
    have e2 : ∫ x, (g x + (-8) * ψ x) ^ 2
        = (∫ x, g x ^ 2) + 2 * (-8) * (∫ x, g x * ψ x) + (-8) ^ 2 * ∫ x, ψ x ^ 2 :=
      Q2_noise_sq_add hg hψm (-8)
    have e3 : ∫ x, ((-8) * ψ x) ^ 2 = 64 * ∫ x, ψ x ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have hcross : ∫ ω, Y φ ω * Y (Δ ψ) ω ∂P = -8 * nuStar ^ 2 * ∫ x, g x * ψ x := by
      rw [e1, Q2_noise_sq_add hYφ hYD 1, e2, hYφ2, hYD2, e3] at hYS2
      linear_combination hYS2 / 2
    have hW : Wn ψ =ᵐ[P] fun ω => Y (Δ ψ) ω / (8 * nuStar) := hN.laplacian ψ hψ
    have hYW : ∫ ω, Y φ ω * Wn ψ ω ∂P = -nuStar * ∫ x, g x * ψ x := by
      have h : ∫ ω, Y φ ω * Wn ψ ω ∂P = ∫ ω, (Y φ ω * Y (Δ ψ) ω) / (8 * nuStar) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hW] with ω h
        rw [h]; ring
      rw [h, integral_div, hcross]
      field_simp
    have e4 : ∫ x, (g x - ψ x) ^ 2
        = (∫ x, g x ^ 2) + 2 * (-1) * (∫ x, g x * ψ x) + (-1) ^ 2 * ∫ x, ψ x ^ 2 := by
      rw [← Q2_noise_sq_add hg hψm (-1)]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [Q2_noise_sq_add hYφ (hWm ψ hψm), hYφ2, hYW, hWsq ψ hψm, e4]
    ring
  -- density of the tests
  have hZ : MemLp (fun ω => Y φ ω + nuStar * Wn g ω) 2 P := hYφ.add ((hWm g hg).const_mul _)
  have hbound : ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ →
      ∫ ω, (Y φ ω + nuStar * Wn g ω) ^ 2 ∂P ≤ 4 * nuStar ^ 2 * ∫ x, (g x - ψ x) ^ 2 := by
    intro ψ hψ
    have hψm := Q2_noise_memLp_test hψ
    have hA : MemLp (fun ω => Y φ ω + nuStar * Wn ψ ω) 2 P :=
      hYφ.add ((hWm ψ hψm).const_mul _)
    have hB : MemLp (fun ω => Wn g ω - Wn ψ ω) 2 P := (hWm g hg).sub (hWm ψ hψm)
    have hB2 : ∫ ω, (Wn g ω - Wn ψ ω) ^ 2 ∂P = ∫ x, (g x - ψ x) ^ 2 := by
      have h1 : ∫ ω, (Wn g ω - Wn ψ ω) ^ 2 ∂P = ∫ ω, (Wn g ω + (-1) * Wn ψ ω) ^ 2 ∂P :=
        integral_congr_ae (ae_of_all _ fun x => by ring)
      have h2 : ∫ x, (g x - ψ x) ^ 2 = ∫ x, (g x + (-1) * ψ x) ^ 2 :=
        integral_congr_ae (ae_of_all _ fun x => by ring)
      rw [h1, h2, Q2_noise_sq_add (hWm g hg) (hWm ψ hψm), Q2_noise_sq_add hg hψm,
        hWsq g hg, hWsq ψ hψm, hN.white.covariance g ψ hg hψm]
    have hle : ∫ ω, (Y φ ω + nuStar * Wn g ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (Y φ ω + nuStar * Wn ψ ω) ^ 2
          + 2 * nuStar ^ 2 * (Wn g ω - Wn ψ ω) ^ 2) ∂P := by
      refine integral_mono hZ.integrable_sq
        ((hA.integrable_sq.const_mul 2).add (hB.integrable_sq.const_mul _)) fun ω => ?_
      nlinarith [sq_nonneg (Y φ ω + nuStar * Wn ψ ω - nuStar * (Wn g ω - Wn ψ ω))]
    rw [integral_add (hA.integrable_sq.const_mul 2) (hB.integrable_sq.const_mul _),
      integral_const_mul, integral_const_mul, htest ψ hψ, hB2] at hle
    linarith
  have hzero : ∫ ω, (Y φ ω + nuStar * Wn g ω) ^ 2 ∂P ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    set δ : ℝ := Real.sqrt (ε / (4 * nuStar ^ 2)) with hδ
    have hδ0 : 0 < δ := Real.sqrt_pos.2 (by positivity)
    obtain ⟨ψ, hψc, hψs, hψd⟩ := hg.exist_eLpNorm_sub_le ENNReal.ofNat_ne_top one_le_two hδ0
    have hψ : IsTestFn Set.univ ψ := ⟨hψs, hψc, Set.subset_univ _⟩
    have hd : MemLp (g - ψ) 2 volume := hg.sub (Q2_noise_memLp_test hψ)
    have h1 : ∫ x, (g x - ψ x) ^ 2 = ‖hd.toLp (g - ψ)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hd.coeFn_toLp] with x hx
      rw [hx]
      simp [sq]
    have h2 : ‖hd.toLp (g - ψ)‖ ≤ δ := by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal hδ0.le hψd
    have h3 : ∫ x, (g x - ψ x) ^ 2 ≤ ε / (4 * nuStar ^ 2) := by
      rw [h1]
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)
      exact Real.sq_sqrt (by positivity)
    refine (hbound ψ hψ).trans ?_
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h0 : ∫ ω, (Y φ ω + nuStar * Wn g ω) ^ 2 ∂P = 0 :=
    le_antisymm hzero (integral_nonneg fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hZ.integrable_sq).1 h0
  filter_upwards [hae] with ω hω
  have h1 : Y φ ω + nuStar * Wn g ω = 0 := by
    exact pow_eq_zero_iff two_ne_zero |>.1 hω
  show Y φ ω = -(nuStar * Wn g ω)
  linarith

end D4

#print axioms D4.Q2_noise_holds
