/-
MT02, eq:meanintro (l.1533-1539 of the text): MT01 at `T = 1` and `N = √j`, the expansion
`V(√j) = (log j)/2 + c_* + o(1)` (S08), and the passage to a general `ν` by the
representation S15, which makes the mean proportional to `ν`.
-/
import D4.Stage2.MeanTime

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The mean odometer is proportional to `ν`. -/
theorem MT02_meanScale (s01 : S01_admissible) (s09 : S09_latticeInput)
    (s15 : S15_representation) (ν : ℝ) (hν : 0 < ν) (j : ℕ) :
    Sandpile.meanOdometer (massesLaw ν) j
      = ν / nuStar * Sandpile.meanOdometer (massesLaw nuStar) j := by
  obtain ⟨χ, hχ⟩ := s01
  have hstar : 0 < nuStar := by
    unfold nuStar
    positivity
  obtain ⟨Ω, _, P, _, h, Fl, hin⟩ := s09 χ hχ 1 le_rfl
  set Z : Ω → ℝ := fun ω => Sval (YN χ 1 h Fl ω) j 0 - YN χ 1 h Fl ω 0 with hZ
  have hmean : ∀ μ : ℝ, 0 < μ →
      Sandpile.meanOdometer (massesLaw μ) j = μ / nuStar * ∫ ω, Z ω ∂P := by
    intro μ hμ
    have h1 := (s15 χ hχ 1 le_rfl Ω P h Fl hin μ hμ j).comp
      (measurable_pi_apply (0 : Sandpile.Site 4))
    have h2 := h1.integral_eq
    simp only [Function.comp_def] at h2
    unfold Sandpile.meanOdometer
    rw [h2, integral_const_mul]
  rw [hmean ν hν, hmean nuStar hstar, div_self hstar.ne', one_mul]

/-- eq:meanintro with its constant, from the limit `L` of the centred mean at `T = 1`. -/
theorem MT02_meanIntro_explicit (s08 : S08_variance) (s09 : S09_latticeInput)
    (s15 : S15_representation) (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (L : ℝ)
    (hL : Tendsto (fun N : ℝ => Sandpile.meanOdometer (massesLaw nuStar) ⌊1 * N ^ 2⌋₊ -
      mlat (Vsc χ N)) atTop (𝓝 L)) (ν : ℝ) (hν : 0 < ν) :
    Tendsto (fun j : ℕ => Sandpile.meanOdometer (massesLaw ν) j / (ν / nuStar) -
      (Real.log j - 3 / 4 * Real.log (Real.log j))) atTop
      (𝓝 (L + 2 * cstar χ + 3 / 4 * Real.log 2)) := by
  obtain ⟨-, -, -, -, -, -, C, hC⟩ := s08 χ hχ
  have hstar : 0 < nuStar := by
    unfold nuStar
    positivity
  have hscale := MT02_meanScale ⟨χ, hχ⟩ s09 s15 ν hν
  -- the scales along `N = √j`
  have hsqrt : Tendsto (fun j : ℕ => Real.sqrt j) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun j : ℕ => Real.log j) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set e : ℕ → ℝ := fun j => Vsc χ (Real.sqrt j) - Real.log j / 2 with he
  have hetend : Tendsto e atTop (𝓝 (cstar χ)) := by
    have h0 : Tendsto (fun j : ℕ => C / (j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have h1 : 1 ≤ Real.sqrt j := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hj1
    have h2 := hC _ h1
    rw [Real.log_sqrt (Nat.cast_nonneg j), Real.sq_sqrt (Nat.cast_nonneg j)] at h2
    rw [Real.norm_eq_abs]
    exact h2
  have hratio : Tendsto (fun j : ℕ => Vsc χ (Real.sqrt j) / Real.log j) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun j : ℕ => 1 / 2 + e j / Real.log j) atTop (𝓝 (1 / 2 + 0)) :=
      (hetend.div_atTop hlog).const_add _
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with j hj
    simp only [he]
    field_simp
    ring
  have hmlat : Tendsto (fun j : ℕ => mlat (Vsc χ (Real.sqrt j)) -
      (Real.log j - 3 / 4 * Real.log (Real.log j))) atTop
      (𝓝 (2 * cstar χ + 3 / 4 * Real.log 2)) := by
    have h1 := (hetend.const_mul 2).sub
      ((hratio.log (by norm_num)).const_mul (3 / 4))
    have h2 : 2 * cstar χ - 3 / 4 * Real.log (1 / 2) = 2 * cstar χ + 3 / 4 * Real.log 2 := by
      rw [one_div, Real.log_inv]
      ring
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0,
      hratio.eventually_const_lt (show (0 : ℝ) < 1 / 2 by norm_num)] with j hj hr
    have hV : 0 < Vsc χ (Real.sqrt j) := by
      have := mul_pos hr hj
      rwa [div_mul_cancel₀ _ hj.ne'] at this
    rw [Real.log_div hV.ne' hj.ne']
    simp only [he, mlat]
    ring
  have hmain : Tendsto (fun j : ℕ => Sandpile.meanOdometer (massesLaw nuStar) j -
      mlat (Vsc χ (Real.sqrt j))) atTop (𝓝 L) := by
    refine (hL.comp hsqrt).congr fun j => ?_
    simp only [Function.comp_def, one_mul, Real.sq_sqrt (Nat.cast_nonneg j),
      Nat.floor_natCast]
  have hsum := hmain.add hmlat
  rw [← add_assoc] at hsum
  refine hsum.congr fun j => ?_
  rw [hscale j, mul_div_cancel_left₀ _ (div_pos hν hstar).ne']
  ring

theorem MT02_meanIntro_holds : MT02_meanIntro := by
  intro mt01 s01 s08 s09 s15
  obtain ⟨χ, hχ⟩ := s01
  obtain ⟨L, hL⟩ := mt01 χ hχ 1 one_pos
  exact ⟨L + 2 * cstar χ + 3 / 4 * Real.log 2,
    MT02_meanIntro_explicit s08 s09 s15 χ hχ L hL⟩

end D4

#print axioms D4.MT02_meanIntro_holds
