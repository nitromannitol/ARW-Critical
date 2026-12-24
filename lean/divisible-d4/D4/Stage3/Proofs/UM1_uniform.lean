/-
For the Gaussian laws with variance bounded below and a bounded exponential moment, the mean
odometer lies between two constant multiples of `log j`.
-/
import D4.Stage3.Pieces
import D4.Stage3.Proofs.CN5_twoRegime
import D4.Stage2.All2
import Sandpile.Support.HeightLower

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private theorem UM1_uniform_star : 0 < nuStar := by
  unfold nuStar
  positivity

/-- The mean at time one is positive. -/
private theorem UM1_uniform_one :
    0 < Sandpile.meanOdometer (massesLaw nuStar) 1 := by
  set γ : Measure ℝ := gaussianReal 0 (nuStar ^ 2).toNNReal with hγ
  have hv : (nuStar ^ 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (pow_pos UM1_uniform_star 2)).ne'
  have hint : Integrable (fun z => max z 0) γ :=
    ((memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl).pos_part
  have h1 : Sandpile.meanOdometer (massesLaw nuStar) 1 = ∫ z, max z 0 ∂γ := by
    have h := Sandpile.meanOdometer_eq 4 γ (by norm_num) 1
    refine h.trans ?_
    have hone : (fun ζ : Z4 → ℝ => Sandpile.odometerOf ζ 1 0) = fun ζ => max (ζ 0) 0 := by
      funext ζ
      simp [Sandpile.odometerOf, Sandpile.avg, LatticeProb.walkOp, LatticeProb.nbrSum, max_comm]
    rw [hone]
    have hmp : MeasurePreserving (fun ζ : Z4 → ℝ => ζ 0) (LatticeProb.iidLaw 4 γ) γ :=
      measurePreserving_eval_infinitePi (fun _ : Z4 => γ) 0
    have h2 := integral_map (μ := LatticeProb.iidLaw 4 γ) (φ := fun ζ : Z4 → ℝ => ζ 0)
      (f := fun z => max z 0) hmp.measurable.aemeasurable (by fun_prop)
    rw [hmp.map_eq] at h2
    exact h2.symm
  rw [h1, integral_pos_iff_support_of_nonneg (fun z => le_max_right z 0) hint]
  have hsupp : Function.support (fun z : ℝ => max z 0) = Set.Ioi 0 := by
    ext z
    rw [Function.mem_support, Set.mem_Ioi]
    constructor
    · intro h
      by_contra h0
      exact h (max_eq_right (not_lt.1 h0))
    · intro h
      rw [max_eq_left h.le]
      exact h.ne'
  rw [hsupp, pos_iff_ne_zero]
  intro h0
  have h3 := gaussianReal_absolutelyContinuous' 0 hv h0
  rw [Real.volume_Ioi] at h3
  exact ENNReal.top_ne_zero h3

/-- The bounds at `ν_*`, for all `j ≥ 2`. -/
private theorem UM1_uniform_atStar :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ, 2 ≤ j →
      c * Real.log j ≤ Sandpile.meanOdometer (massesLaw nuStar) j ∧
      Sandpile.meanOdometer (massesLaw nuStar) j ≤ C * Real.log j := by
  set m : ℕ → ℝ := fun j => Sandpile.meanOdometer (massesLaw nuStar) j with hm
  have hmono : Monotone m :=
    Sandpile.meanOdometer_mono (d := 4) (by norm_num) (gaussianReal 0 (nuStar ^ 2).toNNReal)
      ((memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl).pos_part
  have h1 : 0 < m 1 := UM1_uniform_one
  obtain ⟨D, hD⟩ := MeanIntro_proved
  have hlog : Tendsto (fun j : ℕ => Real.log j) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ j : ℕ in atTop, Real.log j / 2 ≤ m j ∧ m j ≤ 2 * Real.log j := by
    have h := hD nuStar UM1_uniform_star
    rw [div_self UM1_uniform_star.ne'] at h
    filter_upwards [h.eventually_const_lt (show D - 1 < D by linarith),
      h.eventually_lt_const (show D < D + 1 by linarith),
      hlog.eventually (Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < 1 / 3 by norm_num)),
      hlog.eventually_ge_atTop (4 * (1 - D)), hlog.eventually_ge_atTop (D + 1),
      hlog.eventually_ge_atTop 1] with j h2 h3 h4 h5 h6 h7
    have h0 : 0 ≤ Real.log j := by linarith
    rw [Real.norm_eq_abs, id, Real.norm_of_nonneg h0] at h4
    have h8 := (le_abs_self _).trans h4
    have h9 : 0 ≤ Real.log (Real.log j) := Real.log_nonneg h7
    rw [div_one] at h2 h3
    change D - 1 < m j - (Real.log j - 3 / 4 * Real.log (Real.log j)) at h2
    change m j - (Real.log j - 3 / 4 * Real.log (Real.log j)) < D + 1 at h3
    constructor <;> linarith
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 2))
  have hj2 : (2 : ℝ) ≤ j₀ := by exact_mod_cast (hj₀ j₀ le_rfl).2
  have hL0 : 0 < Real.log j₀ := Real.log_pos (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm0 : 0 < m j₀ := h1.trans_le (hmono (le_trans (by norm_num) (hj₀ j₀ le_rfl).2))
  refine ⟨min (1 / 2) (m 1 / Real.log j₀), max 2 (m j₀ / Real.log 2),
    lt_min (by norm_num) (div_pos h1 hL0), lt_max_of_lt_left two_pos, fun j hj => ?_⟩
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hLj : 0 < Real.log j := Real.log_pos (by linarith)
  change min (1 / 2) (m 1 / Real.log j₀) * Real.log j ≤ m j ∧
    m j ≤ max 2 (m j₀ / Real.log 2) * Real.log j
  rcases le_total j₀ j with h | h
  · obtain ⟨hl, hu⟩ := (hj₀ j h).1
    constructor
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hLj.le).trans ?_
      linarith
    · exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLj.le)
  · constructor
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hLj.le).trans ?_
      have h3 : Real.log j ≤ Real.log j₀ :=
        Real.log_le_log (by linarith) (by exact_mod_cast h)
      refine (mul_le_mul_of_nonneg_left h3 (div_pos h1 hL0).le).trans ?_
      rw [div_mul_cancel₀ _ hL0.ne']
      exact hmono (le_trans (by norm_num) hj)
    · refine (hmono h).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hLj.le)
      have h3 : Real.log 2 ≤ Real.log j := Real.log_le_log two_pos hj'
      have h4 := mul_le_mul_of_nonneg_left h3 (div_pos hm0 h2).le
      rwa [div_mul_cancel₀ _ h2.ne'] at h4

theorem UM1_uniform_holds : UM1_uniform := by
  intro ν₀ θ₀ K₀ hν₀ hθ hK₀
  obtain ⟨c, C, hc, hC, h⟩ := UM1_uniform_atStar
  have hstar := UM1_uniform_star
  set B : ℝ := Real.sqrt (2 * K₀ / θ₀ ^ 2) with hB
  have hB0 : 0 < B := Real.sqrt_pos.2 (by positivity)
  refine ⟨ν₀ / nuStar * c, B / nuStar * C, by positivity, by positivity,
    fun ν hν hνν hK => ?_⟩
  have hv := CN5_twoRegime_var θ₀ K₀ ν hθ hK
  refine ⟨hv, fun j hj => ?_⟩
  have hlow : ν₀ ≤ ν := (sq_le_sq₀ hν₀.le hν.le).1 hνν
  have hup : ν ≤ B := Real.le_sqrt_of_sq_le hv
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hLj : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
  have hm0 : 0 ≤ Sandpile.meanOdometer (massesLaw nuStar) j :=
    (mul_nonneg hc.le hLj).trans (h j hj).1
  rw [MT02_meanScale S01_admissible_proved S09_latticeInput_proved S15_representation_proved
    ν hν j]
  constructor
  · rw [mul_assoc]
    exact mul_le_mul (div_le_div_of_nonneg_right hlow hstar.le) (h j hj).1
      (mul_nonneg hc.le hLj) (by positivity)
  · rw [mul_assoc]
    exact mul_le_mul (div_le_div_of_nonneg_right hup hstar.le) (h j hj).2 hm0 (by positivity)

end D4
