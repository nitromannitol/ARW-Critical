/-
A compactly supported continuous function with square integrable first derivatives and square
integrable distributional Laplacian has square integrable second derivatives, whose trace is the
Laplacian. For the limit equation.
-/
import ArwPoint.MollDeriv

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace ArwPoint

open Moll

variable {d : ℕ}

/-- Two integrations by parts turn a squared mixed derivative into a product of pure ones. -/
private lemma integral_sq_pd_pd {w : E d → ℝ} (hw : Test w) (j k : E d) :
    ∫ x, pd k (pd j w) x * pd k (pd j w) x = ∫ x, pd k (pd k w) x * pd j (pd j w) x := by
  have e : pd k (pd k (pd j w)) = pd j (pd k (pd k w)) := by
    rw [pd_comm hw.1 k j, pd_comm (contDiff_pd hw.1 k) k j]
  rw [integral_pd_mul (hw.pd j) (contDiff_pd (contDiff_pd hw.1 j) k), e]
  have h := integral_pd_mul ((hw.pd k).pd k) (contDiff_pd hw.1 j) j
  simp only [mul_comm (pd j w _), h, neg_neg]

/-- The second derivatives are bounded in `L^2` by the Laplacian. -/
private lemma integral_sq_le_laplacian {w : E d → ℝ} (hw : Test w) (j k : Fin d) :
    ∫ x, pd (bv k) (pd (bv j) w) x ^ 2 ≤ ∫ x, Laplacian.laplacian w x ^ 2 := by
  have hi : ∀ j k : Fin d, Integrable
      (fun x => pd (bv k) (pd (bv k) w) x * pd (bv j) (pd (bv j) w) x) volume := fun j k =>
    ((hw.pd _).pd _).memLp.integrable_mul ((hw.pd _).pd _).memLp
  have e : ∑ j : Fin d, ∑ k : Fin d, ∫ x, pd (bv k) (pd (bv j) w) x ^ 2
      = ∫ x, Laplacian.laplacian w x ^ 2 := by
    have e1 : ∀ j k : Fin d, ∫ x, pd (bv k) (pd (bv j) w) x ^ 2
        = ∫ x, pd (bv k) (pd (bv k) w) x * pd (bv j) (pd (bv j) w) x := by
      intro j k
      simp only [sq]
      exact integral_sq_pd_pd hw _ _
    have e2 : ∫ x, Laplacian.laplacian w x ^ 2
        = ∑ k : Fin d, ∑ j : Fin d, ∫ x, pd (bv k) (pd (bv k) w) x * pd (bv j) (pd (bv j) w) x := by
      simp only [sq, laplacian_eq hw.1, Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hi j k]
      exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun j _ => hi j k
    simp only [e1, e2]
    exact Finset.sum_comm
  have h0 : ∀ j k : Fin d, 0 ≤ ∫ x, pd (bv k) (pd (bv j) w) x ^ 2 := fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _
  rw [← e]
  exact (Finset.single_le_sum (f := fun k => ∫ x, pd (bv k) (pd (bv j) w) x ^ 2)
    (fun k _ => h0 j k) (Finset.mem_univ k)).trans (Finset.single_le_sum
    (f := fun j => ∑ k : Fin d, ∫ x, pd (bv k) (pd (bv j) w) x ^ 2)
    (fun j _ => Finset.sum_nonneg fun k _ => h0 j k) (Finset.mem_univ j))

theorem SecondDeriv_holds : SecondDeriv := by
  intro d _ v G g hvc hvs hG hg hdist
  have hvl : LocallyIntegrable v volume := hvc.locallyIntegrable
  have hGl : LocallyIntegrable G volume := hG.locallyIntegrable one_le_two
  have key : ∀ n, Laplacian.laplacian (mol n v) = mol n G := by
    intro n
    funext x
    have hφ := test_flip (test_rho (d := d) n) x
    rw [laplacian_mol hvl, hdist _ hφ.1 hφ.2]
    simp only [mol, conv, mul_comm]
  have hi : ∀ j k : Fin d, ∀ φ : E d → ℝ, Test φ →
      Integrable (fun x => v x * pd (bv j) (pd (bv k) φ) x) volume := fun j k φ hφ =>
    (hvc.mul ((hφ.pd _).pd _).continuous).integrable_of_hasCompactSupport hvs.mul_right
  have rep : ∀ j k : Fin d, ∃ H : E d → ℝ, MemLp H 2 volume ∧
      ∀ φ, Test φ → ∫ x, v x * pd (bv j) (pd (bv k) φ) x = ∫ x, H x * φ x := by
    intro j k
    refine exists_L2 (fun φ => ∫ x, v x * pd (bv j) (pd (bv k) φ) x)
      (fun φ ψ hφ hψ => ?_) (fun c φ hφ => ?_) (Real.sqrt (∫ x, G x ^ 2)) (fun φ hφ => ?_)
    · rw [← integral_add (hi j k _ hφ) (hi j k _ hψ)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change v x * pd (bv j) (pd (bv k) fun y => φ y + ψ y) x = _
      rw [pd_add hφ.1 hψ.1, pd_add (contDiff_pd hφ.1 _) (contDiff_pd hψ.1 _), mul_add]
    · rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change v x * pd (bv j) (pd (bv k) fun y => c * φ y) x = _
      rw [pd_const_mul hφ.1, pd_const_mul (contDiff_pd hφ.1 _)]
      ring
    · have hlim := tendsto_integral_mol hvc hvs (((hφ.pd (bv k)).pd (bv j)
        ).continuous.integrable_of_hasCompactSupport (μ := volume) ((hφ.pd (bv k)).pd (bv j)).2)
      refine le_of_tendsto' hlim.abs fun n => ?_
      have hw : Test (mol n v) := test_conv (test_rho n) hvl hvs
      have e1 : ∫ x, mol n v x * pd (bv j) (pd (bv k) φ) x
          = ∫ x, φ x * pd (bv k) (pd (bv j) (mol n v)) x := by
        have h1 := integral_pd_mul (hφ.pd (bv k)) hw.1 (bv j)
        have h2 := integral_pd_mul hφ (contDiff_pd hw.1 (bv j)) (bv k)
        simp only [mul_comm (mol n v _)]
        rw [h1, h2, neg_neg]
      have h3 : ∫ x, pd (bv k) (pd (bv j) (mol n v)) x ^ 2 ≤ ∫ x, G x ^ 2 := by
        refine (integral_sq_le_laplacian hw j k).trans ?_
        rw [key]
        exact (mol_L2 hG n).2
      rw [e1, mul_comm (Real.sqrt _)]
      exact (abs_integral_mul_le hφ.memLp ((hw.pd _).pd _).memLp).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _))
  choose H hH hrep using rep
  refine ⟨H, fun j k => ⟨hH j k, fun φ h1 h2 => ?_⟩, ?_⟩
  · have hφ : Test φ := ⟨h1, h2⟩
    have hk := hφ.pd (bv k)
    have := (hg j).2 _ hk.1 hk.2
    change ∫ x, v x * pd (bv j) (pd (bv k) φ) x = -∫ x, g j x * pd (bv k) φ x at this
    change ∫ x, g j x * pd (bv k) φ x = _
    rw [← hrep j k φ hφ, this, neg_neg]
  · have hsum : LocallyIntegrable (fun x => ∑ j, H j j x) volume :=
      (memLp_finsetSum _ fun j _ => hH j j).locallyIntegrable one_le_two
    refine ae_eq_of_integral_contDiff_smul_eq hsum hGl fun φ h1 h2 => ?_
    have hφ : Test φ := ⟨h1, h2⟩
    have i1 : ∀ j : Fin d, Integrable (fun x => H j j x * φ x) volume := fun j =>
      (hH j j).integrable_mul hφ.memLp
    have e1 : ∫ x, φ x • ∑ j, H j j x = ∑ j, ∫ x, H j j x * φ x := by
      rw [← integral_finsetSum _ fun j _ => i1 j]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul, mul_comm (φ x), Finset.sum_mul]
    have e2 : ∫ x, φ x • G x = ∫ x, v x * Laplacian.laplacian φ x := by
      rw [hdist φ h1 h2]
      simp only [smul_eq_mul, mul_comm]
    rw [e1, e2]
    simp only [← hrep _ _ φ hφ, laplacian_eq h1, Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => hi j j φ hφ]

end ArwPoint
