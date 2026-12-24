/-
The Laplacian of a radial function, and Green's identity against a test function. For the maximum
principles of the growth of the support and of the removable point.
-/
import ArwPoint.CutIdentity

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace ArwPoint

open ArwPoint.Moll

variable {d : ℕ}

private lemma hasFDerivAt_normSq_sub (y x : E d) :
    HasFDerivAt (fun z => ‖z - y‖ ^ 2) (2 • innerSL ℝ (x - y)) x := by
  have := (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const y)
  simpa [Function.comp_def] using this

private lemma pd_radial (y : E d) {g g' : ℝ → ℝ}
    (h1 : ∀ x : E d, HasDerivAt g (g' (‖x - y‖ ^ 2)) (‖x - y‖ ^ 2)) (k : Fin d) :
    pd (bv k) (fun x => g (‖x - y‖ ^ 2))
      = fun x => g' (‖x - y‖ ^ 2) * (2 * (x k - y k)) := by
  funext x
  have h := (h1 x).comp_hasFDerivAt x (hasFDerivAt_normSq_sub y x)
  unfold pd
  rw [show (fun x => g (‖x - y‖ ^ 2)) = g ∘ fun z => ‖z - y‖ ^ 2 from rfl, h.fderiv]
  simp [EuclideanSpace.inner_single_right]

/-- The Laplacian of a radial function `g (‖x - y‖²)`. -/
lemma laplacian_radial (y : E d) {g g' g'' : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ fun x : E d => g (‖x - y‖ ^ 2))
    (h1 : ∀ x : E d, HasDerivAt g (g' (‖x - y‖ ^ 2)) (‖x - y‖ ^ 2))
    (h2 : ∀ x : E d, HasDerivAt g' (g'' (‖x - y‖ ^ 2)) (‖x - y‖ ^ 2)) (x : E d) :
    Laplacian.laplacian (fun x => g (‖x - y‖ ^ 2)) x
      = 4 * ‖x - y‖ ^ 2 * g'' (‖x - y‖ ^ 2) + 2 * d * g' (‖x - y‖ ^ 2) := by
  have hk : ∀ k, pd (bv k) (pd (bv k) fun x => g (‖x - y‖ ^ 2)) x
      = 4 * g'' (‖x - y‖ ^ 2) * (x k - y k) ^ 2 + 2 * g' (‖x - y‖ ^ 2) := by
    intro k
    rw [pd_radial y h1 k]
    have hc : HasFDerivAt (fun z : E d => 2 * (z k - y k))
        ((2 : ℝ) • (EuclideanSpace.proj k : E d →L[ℝ] ℝ)) x :=
      (((EuclideanSpace.proj k : E d →L[ℝ] ℝ).hasFDerivAt).sub_const (y k)).const_mul 2
    have hm := ((h2 x).comp_hasFDerivAt x (hasFDerivAt_normSq_sub y x)).fun_mul hc
    simp only [Function.comp_def] at hm
    unfold pd
    rw [hm.fderiv]
    simp [EuclideanSpace.inner_single_right]
    ring
  have hsum : ∑ k, (x k - y k) ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [laplacian_eq hg, Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib,
    ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Green's identity for a smooth function against a test function. -/
lemma integral_mul_laplacian_test {h φ : E d → ℝ} (hh : ContDiff ℝ ∞ h) (hφ : Test φ) :
    ∫ x, h x * Laplacian.laplacian φ x = ∫ x, Laplacian.laplacian h x * φ x := by
  have key : ∀ k, ∫ x, h x * pd (bv k) (pd (bv k) φ) x
      = ∫ x, pd (bv k) (pd (bv k) h) x * φ x := by
    intro k
    have a := integral_pd_mul (hφ.pd (bv k)) hh (bv k)
    have b := integral_pd_mul hφ (contDiff_pd hh (bv k)) (bv k)
    calc ∫ x, h x * pd (bv k) (pd (bv k) φ) x
        = ∫ x, pd (bv k) (pd (bv k) φ) x * h x :=
          integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
      _ = ∫ x, φ x * pd (bv k) (pd (bv k) h) x := by rw [a, b, neg_neg]
      _ = _ := integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have i1 : ∀ k, Integrable (fun x => h x * pd (bv k) (pd (bv k) φ) x) volume := fun k =>
    (hh.continuous.mul ((hφ.pd (bv k)).pd (bv k)).continuous).integrable_of_hasCompactSupport
      ((hφ.pd (bv k)).pd (bv k)).2.mul_left
  have i2 : ∀ k, Integrable (fun x => pd (bv k) (pd (bv k) h) x * φ x) volume := fun k =>
    ((contDiff_pd (contDiff_pd hh (bv k)) (bv k)).continuous.mul
      hφ.continuous).integrable_of_hasCompactSupport hφ.2.mul_left
  simp_rw [laplacian_eq hφ.1, laplacian_eq hh, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => i1 k, integral_finsetSum _ fun k _ => i2 k]
  exact Finset.sum_congr rfl fun k _ => key k

/-- A function continuous on an open set is integrable against the Laplacian of a test function
supported there. -/
lemma integrable_mul_laplacian_test {Ω : Set (E d)} (hΩ : IsOpen Ω) {U φ : E d → ℝ}
    (hU : ContinuousOn U Ω) (hφ : Test φ) (hs : tsupport φ ⊆ Ω) :
    Integrable (fun x => U x * Laplacian.laplacian φ x) volume := by
  obtain ⟨hΔ, hsub⟩ := test_laplacian hφ
  exact ((continuous_cut hΩ hU hΔ.continuous (hsub.trans hs)).integrable_of_hasCompactSupport
    hΔ.2.mul_right).congr (Eventually.of_forall fun x => mul_comm _ _)

end ArwPoint
