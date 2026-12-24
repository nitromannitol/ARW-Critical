/-
A continuous function with a bounded distributional Laplacian on an open set, cut off by a test
function, has weak first derivatives in `L^2` and a distributional Laplacian in `L^2`. For the
limit equation.
-/
import ArwPoint.CutIdentity

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace ArwPoint

open Moll

variable {d : ℕ}

section

variable {Ω : Set (E d)} (hΩ : IsOpen Ω) {U f : E d → ℝ} (hU : ContinuousOn U Ω)
  (hfm : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
  (hdist : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, U x * Laplacian.laplacian φ x = ∫ x, f x * φ x)
include hΩ hU hfm hB hdist

/-- The cut-off function has weak first derivatives in `L^2`. -/
private lemma cut_weak {ψ : E d → ℝ} (hψ : Test ψ) (hs : tsupport ψ ⊆ Ω) (j : Fin d) :
    ∃ g : E d → ℝ, MemLp g 2 volume ∧ WeakDeriv (fun x => ψ x * U x) g (bv j) := by
  set v : E d → ℝ := fun x => ψ x * U x with hv
  set h0 : E d → ℝ := fun x => ψ x * f x - U x * Laplacian.laplacian ψ x with hh0
  set h : Fin d → E d → ℝ := fun k x => 2 * (pd (bv k) ψ x * U x) with hh
  have hvc : Continuous v := continuous_cut hΩ hU hψ.continuous hs
  have hvs : HasCompactSupport v := hψ.2.mul_right
  have hvl : LocallyIntegrable v volume := hvc.locallyIntegrable
  have hv2 : MemLp v 2 volume := hvc.memLp_of_hasCompactSupport hvs
  have h02 : MemLp h0 2 volume := memLp_h0 hΩ hU hfm hB hψ hs
  have hk2 : ∀ k, MemLp (h k) 2 volume := fun k =>
    (memLp_hk hΩ hU hψ hs k).1.memLp_of_hasCompactSupport (memLp_hk hΩ hU hψ hs k).2
  have h0l : LocallyIntegrable h0 volume := h02.locallyIntegrable one_le_two
  have hkl : ∀ k, LocallyIntegrable (h k) volume := fun k =>
    (hk2 k).locallyIntegrable one_le_two
  have key : ∀ n x, Laplacian.laplacian (mol n v) x
      = mol n h0 x + ∑ k, pd (bv k) (mol n (h k)) x := by
    intro n x
    have hK := test_rho (d := d) n
    have hφ := test_flip hK x
    rw [laplacian_mol hvl]
    refine (cut_identity hΩ hU hfm hB hdist hψ hs hφ).trans ?_
    have e1 : ∫ y, h0 y * rho n (x - y) = mol n h0 x := by
      simp only [mol, conv, mul_comm]
    have e2 : ∀ k : Fin d, ∫ y, h k y * pd (bv k) (fun y => rho n (x - y)) y
        = -pd (bv k) (mol n (h k)) x := by
      intro k
      rw [mol, pd_conv hK (hkl k), pd_flip hK.1]
      simp only [conv, mul_neg, integral_neg, mul_comm]
    change (∫ y, h0 y * rho n (x - y)) - ∑ k, ∫ y, h k y * pd (bv k) (fun y => rho n (x - y)) y
      = _
    rw [e1]
    simp only [e2, Finset.sum_neg_distrib, sub_neg_eq_add]
  set M := (∫ x, v x ^ 2) + (∫ x, h0 x ^ 2) + ∑ k, ∫ x, h k x ^ 2 with hM
  have energy : ∀ n, ∫ x, pd (bv j) (mol n v) x ^ 2 ≤ M := by
    intro n
    have hw : Test (mol n v) := test_conv (test_rho n) hvl hvs
    have hm0 : ContDiff ℝ ∞ (mol n h0) := contDiff_conv (test_rho n) h0l
    have hmk : ∀ k, ContDiff ℝ ∞ (mol n (h k)) := fun k => contDiff_conv (test_rho n) (hkl k)
    set A : Fin d → ℝ := fun k => ∫ x, pd (bv k) (mol n v) x ^ 2 with hA
    have a1 : ∀ k : Fin d, A k = -∫ x, mol n v x * pd (bv k) (pd (bv k) (mol n v)) x := by
      intro k
      simp only [hA, sq]
      exact integral_pd_mul hw (contDiff_pd hw.1 _) _
    have i1 : ∀ k : Fin d, Integrable
        (fun x => mol n v x * pd (bv k) (pd (bv k) (mol n v)) x) volume := fun k =>
      integrable_cc hw.continuous hw.2 ((hw.pd _).pd _).continuous
    have i2 : Integrable (fun x => mol n v x * mol n h0 x) volume :=
      integrable_cc hw.continuous hw.2 hm0.continuous
    have i3 : ∀ k : Fin d, Integrable (fun x => mol n v x * pd (bv k) (mol n (h k)) x)
        volume := fun k =>
      integrable_cc hw.continuous hw.2 (contDiff_pd (hmk k) _).continuous
    have a2 : ∑ k, A k = -(∫ x, mol n v x * mol n h0 x)
        + ∑ k, ∫ x, pd (bv k) (mol n v) x * mol n (h k) x := by
      have e1 : ∑ k, A k = -∫ x, mol n v x * Laplacian.laplacian (mol n v) x := by
        simp only [a1, laplacian_eq hw.1, Finset.mul_sum]
        rw [integral_finsetSum _ fun k _ => i1 k, Finset.sum_neg_distrib]
      have i4 : Integrable (fun x => ∑ k, mol n v x * pd (bv k) (mol n (h k)) x) volume :=
        integrable_finsetSum _ fun k _ => i3 k
      rw [e1]
      simp only [key, mul_add, Finset.mul_sum]
      rw [integral_add i2 i4, integral_finsetSum _ fun k _ => i3 k, neg_add,
        ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ => (integral_pd_mul hw (hmk k) _).symm
    have b0 := abs_integral_le_half (mol_L2 hv2 n).1 (mol_L2 h02 n).1
    have bk : ∀ k : Fin d, ∫ x, pd (bv k) (mol n v) x * mol n (h k) x
        ≤ (A k + ∫ x, h k x ^ 2) / 2 := by
      intro k
      have := abs_integral_le_half (hw.pd (bv k)).memLp (mol_L2 (hk2 k) n).1
      refine (le_abs_self _).trans (this.trans ?_)
      have := (mol_L2 (hk2 k) n).2
      simp only [hA]
      linarith
    have hs1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => bk k
    rw [← Finset.sum_div, Finset.sum_add_distrib] at hs1
    have hAj : A j ≤ ∑ k, A k := Finset.single_le_sum
      (f := A) (fun k _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
    have := (mol_L2 hv2 n).2
    have := (mol_L2 h02 n).2
    have := neg_le_abs (∫ x, mol n v x * mol n h0 x)
    change A j ≤ M
    linarith
  have bound : ∀ φ : E d → ℝ, Test φ →
      |∫ x, v x * pd (bv j) φ x| ≤ Real.sqrt M * Real.sqrt (∫ x, φ x ^ 2) := by
    intro φ hφ
    have hlim := tendsto_integral_mol hvc hvs
      ((hφ.pd (bv j)).continuous.integrable_of_hasCompactSupport (μ := volume) (hφ.pd (bv j)).2)
    refine le_of_tendsto' hlim.abs fun n => ?_
    have hw : Test (mol n v) := test_conv (test_rho n) hvl hvs
    have e1 : ∫ x, mol n v x * pd (bv j) φ x = -∫ x, φ x * pd (bv j) (mol n v) x := by
      simp only [mul_comm (mol n v _)]
      exact integral_pd_mul hφ hw.1 _
    rw [e1, abs_neg, mul_comm (Real.sqrt M)]
    exact (abs_integral_mul_le hφ.memLp (hw.pd _).memLp).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (energy n)) (Real.sqrt_nonneg _))
  have hi : ∀ φ : E d → ℝ, Test φ → Integrable (fun x => v x * pd (bv j) φ x) volume :=
    fun φ hφ => integrable_cc hvc hvs (hφ.pd _).continuous
  obtain ⟨g, hg, hrep⟩ := exists_L2 (fun φ => ∫ x, v x * pd (bv j) φ x)
    (fun φ ψ' hφ hψ' => by
      rw [← integral_add (hi _ hφ) (hi _ hψ')]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change v x * pd (bv j) (fun y => φ y + ψ' y) x = _
      rw [pd_add hφ.1 hψ'.1, mul_add])
    (fun c φ hφ => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change v x * fderiv ℝ (c • φ) x (bv j) = c * (v x * fderiv ℝ φ x (bv j))
      rw [fderiv_const_smul (hφ.1.differentiable (by simp) x)]
      change v x * (c * fderiv ℝ φ x (bv j)) = _
      ring)
    (Real.sqrt M) bound
  refine ⟨fun x => -g x, hg.neg, fun φ h1 h2 => ?_⟩
  simp only [neg_mul, integral_neg, neg_neg]
  exact hrep φ ⟨h1, h2⟩

end

theorem CutLap_holds : CutLap := by
  intro d _ Ω hΩ U f hU hfm ⟨B, hB⟩ hdist χ hχ1 hχ2 hχs
  have hχ : Test χ := ⟨hχ1, hχ2⟩
  have hs : ∀ k : Fin d, tsupport (pd (bv k) χ) ⊆ Ω := fun k =>
    (tsupport_fderiv_apply_subset ℝ _).trans hχs
  choose g hg hgw using fun j => cut_weak hΩ hU hfm hB hdist hχ hχs j
  choose D hD hDw using fun k => cut_weak hΩ hU hfm hB hdist (hχ.pd (bv k)) (hs k) k
  set h0 : E d → ℝ := fun x => χ x * f x - U x * Laplacian.laplacian χ x with hh0
  have h02 : MemLp h0 2 volume := memLp_h0 hΩ hU hfm hB hχ hχs
  have hsum : MemLp (fun x => ∑ k, D k x) 2 volume := memLp_finsetSum _ fun k _ => hD k
  have hG : MemLp (fun x => h0 x + 2 * ∑ k, D k x) 2 volume := h02.add (hsum.const_mul 2)
  refine ⟨g, fun x => h0 x + 2 * ∑ k, D k x, fun j => ⟨hg j, hgw j⟩, hG, fun φ h1 h2 => ?_, ?_⟩
  · have hφ : Test φ := ⟨h1, h2⟩
    rw [cut_identity hΩ hU hfm hB hdist hχ hχs hφ]
    have e1 : ∀ k : Fin d, ∫ x, 2 * (pd (bv k) χ x * U x) * pd (bv k) φ x
        = -(2 * ∫ x, D k x * φ x) := by
      intro k
      simp only [mul_assoc (2 : ℝ), integral_const_mul]
      rw [← mul_neg]
      exact congrArg _ (hDw k φ h1 h2)
    have i1 : ∀ k : Fin d, Integrable (fun x => D k x * φ x) volume := fun k =>
      (hD k).integrable_mul hφ.memLp
    have i2 : Integrable (fun x => h0 x * φ x) volume := h02.integrable_mul hφ.memLp
    have i3 : Integrable (fun x => 2 * ∑ k, D k x * φ x) volume :=
      (integrable_finsetSum _ fun k _ => i1 k).const_mul 2
    have e2 : (fun x => (h0 x + 2 * ∑ k, D k x) * φ x)
        = fun x => h0 x * φ x + 2 * ∑ k, D k x * φ x := by
      funext x
      rw [add_mul, mul_assoc, Finset.sum_mul]
    change (∫ x, h0 x * φ x) - _ = _
    rw [e2, integral_add i2 i3, integral_const_mul, integral_finsetSum _ fun k _ => i1 k,
      Finset.mul_sum]
    simp only [e1, Finset.sum_neg_distrib, sub_neg_eq_add]
  · set I := interior (χ ⁻¹' {1}) with hI
    have hIo : IsOpen I := isOpen_interior
    have h1I : ∀ x ∈ I, χ x = 1 := fun x hx => interior_subset (s := χ ⁻¹' {1}) hx
    have hpd : ∀ (k : Fin d), ∀ x ∈ I, pd (bv k) χ x = 0 := by
      intro k x hx
      have : χ =ᶠ[𝓝 x] fun _ => 1 := eventually_of_mem (hIo.mem_nhds hx) h1I
      unfold pd
      rw [this.fderiv_eq]
      simp
    have hlap : ∀ x ∈ I, Laplacian.laplacian χ x = 0 := by
      intro x hx
      rw [laplacian_eq hχ.1]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : pd (bv k) χ =ᶠ[𝓝 x] fun _ => 0 :=
        eventually_of_mem (hIo.mem_nhds hx) (hpd k)
      change fderiv ℝ (pd (bv k) χ) x (bv k) = 0
      rw [this.fderiv_eq]
      simp
    have hD0 : ∀ k : Fin d, ∀ᵐ x : E d, x ∈ I → D k x = 0 := by
      intro k
      refine hIo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (((hD k).locallyIntegrable one_le_two).locallyIntegrableOn I) fun φ h1 h2 h3 => ?_
      have := hDw k φ h1 h2
      have e0 : ∫ x, pd (bv k) χ x * U x * fderiv ℝ φ x (bv k) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ I
        · simp [hpd k x hx]
        · have : fderiv ℝ φ x = 0 := by
            refine image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ) fun h => hx (h3 ?_)
            exact tsupport_fderiv_subset ℝ h
          simp [this]
      rw [e0, eq_comm, neg_eq_zero] at this
      simpa only [smul_eq_mul, mul_comm] using this
    filter_upwards [ae_all_iff.2 hD0] with x hx hxI
    simp [hh0, h1I x hxI, hlap x hxI, hx _ hxI]

end ArwPoint
