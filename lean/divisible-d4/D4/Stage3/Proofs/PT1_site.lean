/-
The representation of the odometer at one site by the lattice Gaussian fields: the law of the
height at time `V(√j)` and an `L²` bound for the remainder that is linear in `ν`.
-/
import D4.Stage3.Pieces
import D4.Stage2.All2

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma PT1_site_var (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) :
    Tendsto (fun j : ℕ => Vsc χ (Real.sqrt j) - 1 / 2 * Real.log j) atTop (𝓝 (cstar χ)) := by
  obtain ⟨C, hC⟩ := (S08_variance_proved χ hχ).2.2.2.2.2.2
  have hlim : Tendsto (fun N : ℝ => Vsc χ N - Real.log N - cstar χ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℝ => C / N ^ 2) ?_
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    exact hC N hN
  have h := (hlim.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).add_const
    (cstar χ)
  rw [zero_add] at h
  refine h.congr fun j => ?_
  simp only [Function.comp_apply, Real.log_sqrt (Nat.cast_nonneg j)]
  ring

private lemma PT1_site_nonneg (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (N : ℝ) (hN : 0 ≤ N) :
    0 ≤ Vsc χ N := by
  have h := S08_variance_proved χ hχ
  have h1 := h.2.1.monotoneOn (Set.self_mem_Ici) (Set.mem_Ici.2 hN) hN
  rwa [h.2.2.1] at h1

private lemma PT1_site_law (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (N : ℝ) (hN : 1 ≤ N)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) (hin : IsLatticeInput χ N P h Fl) :
    P.map (h (Vsc χ N) 0) = gaussianReal 0 (Vsc χ N).toNNReal := by
  have hn : 0 ≤ Vsc χ N := PT1_site_nonneg χ hχ N (zero_le_one.trans hN)
  have hg : HasGaussianLaw (h (Vsc χ N) 0) P :=
    hin.gaussian.hasGaussianLaw_eval (Sum.inl (Vsc χ N, (0 : Z4)))
  have hm : AEMeasurable (h (Vsc χ N) 0) P := (hin.measurable_h _ _).aemeasurable
  have h0 : ∫ ω, h (Vsc χ N) 0 ω ∂P = 0 := hin.centred_h _ _
  have hv : variance (h (Vsc χ N) 0) P = Vsc χ N := by
    rw [variance_of_integral_eq_zero hm h0]
    have hc := hin.cov_h (Vsc χ N) ⟨hn, le_rfl⟩ (Vsc χ N) ⟨hn, le_rfl⟩ 0 0
    rw [P02_brownian_proved χ hχ N hN 0 _ ⟨hn, le_rfl⟩ _ ⟨hn, le_rfl⟩, min_self] at hc
    simpa only [sq] using hc
  rw [hg.map_eq_gaussianReal, h0, hv]

theorem PT1_site_holds : PT1_site := by
  intro χ hχ
  have hstar : 0 < nuStar := by unfold nuStar; positivity
  refine ⟨PT1_site_var χ hχ, fun j hj => S09_latticeInput_proved χ hχ _
    (Real.one_le_sqrt.2 (by exact_mod_cast hj)), ?_⟩
  obtain ⟨C1, hC1⟩ := L03_moments_proved χ hχ 1 1 one_pos one_pos
  set S : ℝ := 2 * |C1| + 2 * C1 ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨Real.sqrt S / nuStar + 1, by positivity, ?_⟩
  filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually hC1,
    eventually_ge_atTop 1] with j hj hj1
  simp only [Function.comp_apply] at hj
  intro Ω _ P _ h Fl hin n Y
  have hN : (1 : ℝ) ≤ Real.sqrt j := Real.one_le_sqrt.2 (by exact_mod_cast hj1)
  refine ⟨PT1_site_law χ hχ _ hN Ω P h Fl hin, fun ν hν => ?_⟩
  intro Z R
  have hid : IdentDistrib (fun σ => Sandpile.odometer σ j 0) Z (massesLaw ν) P :=
    (S15_representation_proved χ hχ _ hN Ω P h Fl hin ν hν j).comp (measurable_pi_apply 0)
  have hx : ‖toE (0 : Z4)‖ ≤ 1 * Real.sqrt j := by
    have h0 : toE (0 : Z4) = 0 := by
      unfold toE
      simp only [Pi.zero_apply, Int.cast_zero]
      exact WithLp.toLp_zero 2
    rw [h0, norm_zero]
    positivity
  have htime : ⌊(1 : ℝ) * Real.sqrt j ^ 2⌋₊ = j := by
    rw [one_mul, Real.sq_sqrt (Nat.cast_nonneg j), Nat.floor_natCast]
  obtain ⟨hmem, hint⟩ := hj.1 Ω P h Fl hin 0 hx
  have hb := hj.2
  rw [htime] at hmem hint hb
  set a : Ω → ℝ := fun ω => Sval (Y ω) j 0 - mlat n with ha
  set b : ℝ := Sandpile.meanOdometer (massesLaw nuStar) j - mlat n with hbdef
  change MemLp a 2 P at hmem
  change ∫ ω, a ω ^ 2 ∂P ≤ C1 at hint
  change |b| ≤ C1 at hb
  have hR : R = fun ω => ν / nuStar * (a ω - b) := by
    funext ω
    have hY : Y ω 0 = h n 0 ω := by
      show h (Vsc χ (Real.sqrt j)) 0 ω + Fl 0 ω = h (Vsc χ (Real.sqrt j)) 0 ω
      rw [hin.F_zero, add_zero]
    simp only [R, Z, ha, hbdef, hY, MT02_meanScale S01_admissible_proved
      S09_latticeInput_proved S15_representation_proved ν hν j]
    ring
  have hsub : MemLp (fun ω => a ω - b) 2 P := hmem.sub (memLp_const b)
  refine ⟨hid, by rw [hR]; exact hsub.const_mul _, ?_⟩
  have hb2 : b ^ 2 ≤ C1 ^ 2 := sq_le_sq.2 (hb.trans (le_abs_self _))
  have h2 : ∫ ω, (a ω - b) ^ 2 ∂P ≤ S := by
    have hle : ∫ ω, (a ω - b) ^ 2 ∂P ≤ ∫ ω, (2 * a ω ^ 2 + 2 * b ^ 2) ∂P := by
      refine integral_mono hsub.integrable_sq
        ((hmem.integrable_sq.const_mul 2).add (integrable_const _)) fun ω => ?_
      nlinarith [sq_nonneg (a ω + b)]
    rw [integral_add (hmem.integrable_sq.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hle
    have := le_abs_self C1
    rw [hS]
    linarith
  have h3 : ∫ ω, R ω ^ 2 ∂P = (ν / nuStar) ^ 2 * ∫ ω, (a ω - b) ^ 2 ∂P := by
    rw [hR, ← integral_const_mul]
    simp only [mul_pow]
  have h4 : (ν / nuStar) ^ 2 * S = (Real.sqrt S / nuStar * ν) ^ 2 := by
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hS0]
    ring
  rw [h3]
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (h4.le.trans ?_)
  have h5 : (0 : ℝ) ≤ Real.sqrt S / nuStar * ν := by positivity
  exact pow_le_pow_left₀ h5 (by nlinarith) 2

end D4
