import StoredChipsShape.StepFunctions
import StoredChipsShape.WeakSubsequence

/-!
Bounded fields on the lattice, read on the cells of any real scales, have a subsequence with a weak
limit. The step functions are multiplied by the weight `(1 + ‖x‖)^(-(d+1))`, which is square
integrable, so that they are bounded in `L²(ℝ^d)`; a weakly convergent subsequence is taken there,
and the weight is divided out of the limit.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d : ℕ}

/-! ### The weight -/

/-- The weight. -/
private noncomputable def wt (x : Pt d) : ℝ := (1 + ‖x‖) ^ (-((d : ℝ) + 1))

private lemma wt_pos (x : Pt d) : 0 < wt x := Real.rpow_pos_of_pos (by positivity) _

private lemma wt_le_one (x : Pt d) : wt x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg x))
    (neg_nonpos.2 (by positivity))

private lemma wt_cont : Continuous (wt : Pt d → ℝ) := by
  have h : Continuous fun x : Pt d => 1 + ‖x‖ := by fun_prop
  exact h.rpow_const fun x => Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne'

private lemma wt_memLp : MemLp (wt : Pt d → ℝ) 2 volume := by
  have h1 : Integrable (wt : Pt d → ℝ) volume :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact lt_add_one _)
  refine (memLp_two_iff_integrable_sq wt_cont.aestronglyMeasurable).2
    (h1.mono' (wt_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_left (wt_pos x).le (wt_le_one x)

private lemma cancel {w : ℝ} (hw : 0 < w) (a p : ℝ) : a * w * (p * w⁻¹) = a * p := by
  have h : w * w⁻¹ = 1 := mul_inv_cancel₀ hw.ne'
  linear_combination a * p * h

/-! ### Weak compactness with a majorant -/

/-- A sequence of functions with a common majorant in `L²` has a subsequence whose integrals
against every function of `L²` converge to those of one function of `L²`. -/
private lemma extract {W : Pt d → ℝ} (hW : MemLp W 2 volume) (s : ℕ → Pt d → ℝ)
    (hm : ∀ k, Measurable (s k)) (hs : ∀ k x, |s k x| ≤ W x) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : Pt d → ℝ, Measurable F ∧ MemLp F 2 volume ∧
      ∀ g : Pt d → ℝ, MemLp g 2 volume →
        Tendsto (fun k => ∫ x, s (ψ k) x * g x) atTop (𝓝 (∫ x, F x * g x)) := by
  have hle : ∀ k x, ‖s k x‖ ≤ ‖W x‖ := fun k x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hs k x).trans (le_abs_self _)
  have hsm : ∀ k, MemLp (s k) 2 volume := fun k =>
    hW.of_le (hm k).aestronglyMeasurable (Eventually.of_forall (hle k))
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Pt d))) := by infer_instance
  have hnorm : ∀ k, ‖(hsm k).toLp (s k)‖ ≤ (eLpNorm W 2 volume).toReal := fun k => by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hW.eLpNorm_ne_top
      (eLpNorm_mono (hm k).aestronglyMeasurable (hle k))
  obtain ⟨ψ, hψ, F, hF⟩ := weak_subseq (fun k => (hsm k).toLp (s k)) _ hnorm
  refine ⟨ψ, hψ, F, (Lp.stronglyMeasurable F).measurable, Lp.memLp F, fun g hg => ?_⟩
  have e : ∀ h : Lp ℝ 2 (volume : Measure (Pt d)),
      inner ℝ h (hg.toLp g) = ∫ x, h x * g x := by
    intro h
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    simp [mul_comm]
  have h := hF (hg.toLp g)
  rw [e F] at h
  refine h.congr fun k => ?_
  rw [e]
  refine integral_congr_ae ?_
  filter_upwards [(hsm (ψ k)).coeFn_toLp] with x hx
  rw [hx]

private lemma integral_ind {S : Set (Pt d)} (hS : MeasurableSet S) (h : Pt d → ℝ) :
    ∫ x, h x * S.indicator (fun _ => (1 : ℝ)) x = ∫ x in S, h x := by
  rw [← integral_indicator hS]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ S <;> simp [hx]

private lemma integrableOn_of_memLp {h : Pt d → ℝ} (hh : MemLp h 2 volume) {S : Set (Pt d)}
    (hS : volume S < ⊤) : IntegrableOn h S volume := by
  have : IsFiniteMeasure ((volume : Measure (Pt d)).restrict S) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact (hh.restrict S).integrable one_le_two

/-- Bounds pass to the weak limit. -/
private lemma limit_mem {W F : Pt d → ℝ} (hW : MemLp W 2 volume) (hF : MemLp F 2 volume)
    {s : ℕ → Pt d → ℝ} (hsm : ∀ k, MemLp (s k) 2 volume) (hs : ∀ k x, 0 ≤ s k x ∧ s k x ≤ W x)
    (hlim : ∀ g : Pt d → ℝ, MemLp g 2 volume →
      Tendsto (fun k => ∫ x, s k x * g x) atTop (𝓝 (∫ x, F x * g x))) :
    ∀ᵐ x, 0 ≤ F x ∧ F x ≤ W x := by
  have hset : ∀ S : Set (Pt d), MeasurableSet S → volume S < ⊤ →
      0 ≤ ∫ x in S, F x ∧ ∫ x in S, F x ≤ ∫ x in S, W x := by
    intro S hS hSf
    have h := hlim _ (memLp_indicator_const 2 hS (1 : ℝ) (Or.inr hSf.ne))
    simp only [integral_ind hS] at h
    refine ⟨ge_of_tendsto' h fun k => ?_, le_of_tendsto' h fun k => ?_⟩
    · exact integral_nonneg fun x => (hs k x).1
    · exact integral_mono (integrableOn_of_memLp (hsm k) hSf) (integrableOn_of_memLp hW hSf)
        fun x => (hs k x).2
  have h0 : 0 ≤ᵐ[volume] F := ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    (fun S _ hSf => integrableOn_of_memLp hF hSf) fun S hS hSf => (hset S hS hSf).1
  have h1 : 0 ≤ᵐ[volume] fun x => W x - F x :=
    ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun S _ hSf => (integrableOn_of_memLp hW hSf).sub (integrableOn_of_memLp hF hSf))
      fun S hS hSf => by
        rw [integral_sub (integrableOn_of_memLp hW hSf) (integrableOn_of_memLp hF hSf)]
        exact sub_nonneg.2 (hset S hS hSf).2
  filter_upwards [h0, h1] with x hx0 hx1
  exact ⟨hx0, sub_nonneg.1 hx1⟩

/-! ### The proof -/

theorem weakCompactness_holds :
    WeakCompactness := by
  intro d _ B L η hη
  have hB : 0 ≤ B := (hη 0 0).1.trans (hη 0 0).2
  have hW : MemLp (fun x : Pt d => B * wt x) 2 volume := wt_memLp.const_mul B
  have hm : ∀ k, Measurable fun x : Pt d => η k (cellOf (L k) x) * wt x := fun k =>
    (measurable_step (L k) (η k)).mul wt_cont.measurable
  have hs : ∀ k (x : Pt d), 0 ≤ η k (cellOf (L k) x) * wt x ∧
      η k (cellOf (L k) x) * wt x ≤ B * wt x := fun k x =>
    ⟨mul_nonneg (hη k _).1 (wt_pos x).le, mul_le_mul_of_nonneg_right (hη k _).2 (wt_pos x).le⟩
  have ha : ∀ k (x : Pt d), |η k (cellOf (L k) x) * wt x| ≤ B * wt x := fun k x => by
    rw [abs_of_nonneg (hs k x).1]
    exact (hs k x).2
  obtain ⟨ψ, hψ, F, hFm, hF, hlim⟩ :=
    extract hW (fun k x => η k (cellOf (L k) x) * wt x) hm ha
  have hbd : ∀ᵐ x, 0 ≤ F x ∧ F x ≤ B * wt x := by
    refine limit_mem hW hF (s := fun k x => η (ψ k) (cellOf (L (ψ k)) x) * wt x) (fun k => ?_)
      (fun k x => hs (ψ k) x) hlim
    refine hW.of_le (hm (ψ k)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (ha (ψ k) x).trans (le_abs_self _)
  have hgm : Measurable fun x => max 0 (min B (F x / wt x)) :=
    measurable_const.max (measurable_const.min (hFm.div wt_cont.measurable))
  have hg : ∀ x, 0 ≤ max 0 (min B (F x / wt x)) ∧ max 0 (min B (F x / wt x)) ≤ B := fun x =>
    ⟨le_max_left _ _, max_le hB (min_le_left _ _)⟩
  refine ⟨ψ, hψ, fun x => max 0 (min B (F x / wt x)), hgm, hg, ?_, fun φ hφ hφc => ?_⟩
  · refine (locallyIntegrable_const B).mono hgm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg x).1, abs_of_nonneg hB]
    exact (hg x).2
  have hc : Continuous fun x => φ x * (wt x)⁻¹ :=
    hφ.mul (wt_cont.inv₀ fun x => (wt_pos x).ne')
  have hs' : HasCompactSupport fun x => φ x * (wt x)⁻¹ :=
    HasCompactSupport.mul_right (f' := fun x => (wt x)⁻¹) hφc
  have h := hlim _ (hc.memLp_of_hasCompactSupport hs')
  have e : ∫ x, F x * (φ x * (wt x)⁻¹) = ∫ x, max 0 (min B (F x / wt x)) * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hbd] with x hx
    rw [min_eq_right ((div_le_iff₀ (wt_pos x)).2 hx.2),
      max_eq_right (div_nonneg hx.1 (wt_pos x).le)]
    ring
  rw [e] at h
  refine h.congr fun k => integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact cancel (wt_pos x) _ _

end HeightStacks.Shape
