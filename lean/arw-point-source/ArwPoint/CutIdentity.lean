/-
The distributional Laplacian of a continuous function with a bounded distributional Laplacian
after a cut-off by a test function. For the limit equation.
-/
import ArwPoint.MollDeriv

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace ArwPoint.Moll

variable {d : ℕ}

lemma pd_mul {a b : E d → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : E d) :
    pd j (fun x => a x * b x) = fun x => a x * pd j b x + b x * pd j a x := by
  funext x
  unfold pd
  rw [fderiv_fun_mul (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)]
  simp

lemma laplacian_mul {a b : E d → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (x : E d) : Laplacian.laplacian (fun x => a x * b x) x
      = a x * Laplacian.laplacian b x + 2 * ∑ k, pd (bv k) a x * pd (bv k) b x
        + b x * Laplacian.laplacian a x := by
  rw [laplacian_eq (w := fun x => a x * b x) (ha.mul hb), laplacian_eq ha, laplacian_eq hb,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ContDiff ℝ ∞ fun x => a x * pd (bv k) b x := ha.mul (contDiff_pd hb _)
  have h2 : ContDiff ℝ ∞ fun x => b x * pd (bv k) a x := hb.mul (contDiff_pd ha _)
  rw [pd_mul ha hb, pd_add h1 h2, pd_mul ha (contDiff_pd hb _), pd_mul hb (contDiff_pd ha _)]
  ring

lemma test_laplacian {ψ : E d → ℝ} (hψ : Test ψ) :
    Test (Laplacian.laplacian ψ) ∧ tsupport (Laplacian.laplacian ψ) ⊆ tsupport ψ := by
  have hsub : tsupport (Laplacian.laplacian ψ) ⊆ tsupport ψ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ψ)
    by_contra h
    refine hx ?_
    rw [laplacian_eq hψ.1]
    refine Finset.sum_eq_zero fun k _ => image_eq_zero_of_notMem_tsupport fun h' => h ?_
    exact tsupport_fderiv_apply_subset ℝ (bv k) (tsupport_fderiv_apply_subset ℝ (bv k) h')
  refine ⟨⟨?_, hψ.2.of_isClosed_subset (isClosed_tsupport _) hsub⟩, hsub⟩
  rw [show Laplacian.laplacian ψ = fun x => ∑ k, pd (bv k) (pd (bv k) ψ) x from
    funext (laplacian_eq hψ.1)]
  exact ContDiff.sum fun k _ => contDiff_pd (contDiff_pd hψ.1 _) _

lemma continuous_cut {Ω : Set (E d)} (hΩ : IsOpen Ω) {U ψ : E d → ℝ}
    (hU : ContinuousOn U Ω) (hψ : Continuous ψ) (hs : tsupport ψ ⊆ Ω) :
    Continuous fun x => ψ x * U x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ Ω
  · exact hψ.continuousAt.mul (hU.continuousAt (hΩ.mem_nhds hx))
  · have := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)
    refine (continuousAt_const (y := (0 : ℝ))).congr (this.mono fun y hy => ?_)
    simp [hy]

lemma integrable_cc {a b : E d → ℝ} (ha : Continuous a) (hs : HasCompactSupport a)
    (hb : Continuous b) : Integrable (fun x => a x * b x) volume :=
  (ha.mul hb).integrable_of_hasCompactSupport hs.mul_right

lemma abs_integral_le_half {a b : E d → ℝ} (ha : MemLp a 2 volume)
    (hb : MemLp b 2 volume) : |∫ x, a x * b x| ≤ ((∫ x, a x ^ 2) + ∫ x, b x ^ 2) / 2 := by
  refine (abs_integral_mul_le ha hb).trans ?_
  have h1 : (0 : ℝ) ≤ ∫ x, a x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h2 : (0 : ℝ) ≤ ∫ x, b x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have := two_mul_le_add_sq (Real.sqrt (∫ x, a x ^ 2)) (Real.sqrt (∫ x, b x ^ 2))
  rw [Real.sq_sqrt h1, Real.sq_sqrt h2] at this
  linarith

section

variable {Ω : Set (E d)} (hΩ : IsOpen Ω) {U f : E d → ℝ} (hU : ContinuousOn U Ω)
  (hfm : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
  (hdist : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, U x * Laplacian.laplacian φ x = ∫ x, f x * φ x)
include hΩ hU hfm hB

lemma memLp_h0 {ψ : E d → ℝ} (hψ : Test ψ) (hs : tsupport ψ ⊆ Ω) :
    MemLp (fun x => ψ x * f x - U x * Laplacian.laplacian ψ x) 2 volume := by
  refine MemLp.sub ?_ ?_
  · refine hψ.memLp.of_le_mul (c := B)
      (hψ.continuous.aestronglyMeasurable.mul hfm.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  · obtain ⟨hL, hLs⟩ := test_laplacian hψ
    have hc := continuous_cut hΩ hU hL.continuous (hLs.trans hs)
    simp only [mul_comm (U _)]
    exact hc.memLp_of_hasCompactSupport hL.2.mul_right

include hdist

omit hfm hB hdist in
lemma memLp_hk {ψ : E d → ℝ} (hψ : Test ψ) (hs : tsupport ψ ⊆ Ω) (k : Fin d) :
    Continuous (fun x => 2 * (pd (bv k) ψ x * U x)) ∧
      HasCompactSupport (fun x => 2 * (pd (bv k) ψ x * U x)) := by
  refine ⟨continuous_const.mul (continuous_cut hΩ hU (hψ.pd _).continuous
    ((tsupport_fderiv_apply_subset ℝ _).trans hs)), ?_⟩
  exact ((hψ.pd (bv k)).2.mul_right (f' := U)).mul_left

/-- The distributional Laplacian of the cut-off function. -/
lemma cut_identity {ψ φ : E d → ℝ} (hψ : Test ψ) (hs : tsupport ψ ⊆ Ω) (hφ : Test φ) :
    ∫ x, ψ x * U x * Laplacian.laplacian φ x
      = (∫ x, (ψ x * f x - U x * Laplacian.laplacian ψ x) * φ x)
        - ∑ k, ∫ x, 2 * (pd (bv k) ψ x * U x) * pd (bv k) φ x := by
  have h := hdist (fun x => ψ x * φ x) (hψ.1.mul hφ.1) hψ.2.mul_right
    ((tsupport_mul_subset_left).trans hs)
  obtain ⟨hL, hLs⟩ := test_laplacian hψ
  have hv := continuous_cut hΩ hU hψ.continuous hs
  have i1 : Integrable (fun x => ψ x * U x * Laplacian.laplacian φ x) volume :=
    integrable_cc hv hψ.2.mul_right (test_laplacian hφ).1.continuous
  have i2 : ∀ k : Fin d, Integrable (fun x => 2 * (pd (bv k) ψ x * U x) * pd (bv k) φ x)
      volume := fun k =>
    integrable_cc (memLp_hk hΩ hU hψ hs k).1 (memLp_hk hΩ hU hψ hs k).2
      (hφ.pd _).continuous
  have i3 : Integrable (fun x => U x * Laplacian.laplacian ψ x * φ x) volume := by
    have := integrable_cc (continuous_cut hΩ hU hL.continuous (hLs.trans hs)) hL.2.mul_right
      hφ.continuous
    simpa only [mul_comm (U _)] using this
  have i4 : Integrable (fun x => ψ x * f x * φ x) volume := by
    have := (integrable_cc hψ.continuous hψ.2 hφ.continuous).bdd_mul (c := B)
      hfm.aestronglyMeasurable (Eventually.of_forall hB)
    refine this.congr (Eventually.of_forall fun x => ?_)
    ring
  have i5 : Integrable (fun x => ∑ k, 2 * (pd (bv k) ψ x * U x) * pd (bv k) φ x) volume :=
    integrable_finsetSum _ fun k _ => i2 k
  have i15 : Integrable (fun x => ψ x * U x * Laplacian.laplacian φ x
      + ∑ k, 2 * (pd (bv k) ψ x * U x) * pd (bv k) φ x) volume := i1.add i5
  have e : (fun x => U x * Laplacian.laplacian (fun x => ψ x * φ x) x)
      = fun x => (ψ x * U x * Laplacian.laplacian φ x
        + ∑ k, 2 * (pd (bv k) ψ x * U x) * pd (bv k) φ x)
          + U x * Laplacian.laplacian ψ x * φ x := by
    funext x
    have : ∑ k, 2 * (pd (bv k) ψ x * U x) * pd (bv k) φ x
        = U x * (2 * ∑ k, pd (bv k) ψ x * pd (bv k) φ x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [laplacian_mul hψ.1 hφ.1, this]
    ring
  have e' : (fun x => f x * (ψ x * φ x)) = fun x => ψ x * f x * φ x := by
    funext x
    ring
  rw [e, e', integral_add i15 i3, integral_add i1 i5, integral_finsetSum _ fun k _ => i2 k] at h
  have e'' : (fun x => (ψ x * f x - U x * Laplacian.laplacian ψ x) * φ x)
      = fun x => ψ x * f x * φ x - U x * Laplacian.laplacian ψ x * φ x := by
    funext x
    ring
  rw [e'', integral_sub i4 i3]
  linarith

end

end ArwPoint.Moll
