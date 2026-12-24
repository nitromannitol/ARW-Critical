/-
Step 3 of Lemma good-points for `H`: Jensen's lemma in `ℝ × ℝ^d` with the Euclidean norm.

-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.Shared.WithLpTransfer
import DirectedSandpile.Proofs.jensen_contact
import DirectedSandpile.Proofs.regularized_convex

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

theorem contact_pos (vbar v : ℝ × Rd d → ℝ) (R : Regularized vbar v)
    (hc1 : ContinuousOn vbar (Dom d)) (hc2 : ContinuousOn v (Dom d)) (κ : ℝ) (hκ : 0 < κ)
    (hsmall : ∀ z ∈ Omg d R.T R.r 0, ∀ z' ∈ Omg d R.T R.r 0,
      κ ^ 2 * sqd z z' ≤ (R.m / 8) ^ 2) :
    0 < volume (contactSet R.H (Omg d R.T R.r R.τ) κ) := by
  obtain ⟨-, -, -, -, hcont, lam, -, hconv⟩ :=
    DirectedSandpile.regularized_convex vbar v R hc1 hc2
  have hτ := R.τ_pos
  let e : WithLp 2 (ℝ × Rd d) ≃L[ℝ] ℝ × Rd d := withLpL d
  have he : ∀ x, e x = x.ofLp := fun x => rfl
  set Ω : Set (ℝ × Rd d) := Omg d R.T R.r R.τ with hΩdef
  set U : Set (ℝ × Rd d) := {z | z.1 < R.T - R.τ / 2} with hUdef
  have hclΩ : ∀ z ∈ closure Ω, R.τ ≤ z.1 ∧ z.1 ≤ R.T - R.τ ∧ ‖z.2‖ ≤ R.r - R.τ := by
    have hC : IsClosed {z : ℝ × Rd d | R.τ ≤ z.1 ∧ z.1 ≤ R.T - R.τ ∧ ‖z.2‖ ≤ R.r - R.τ} :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))
    have h0 : Ω ⊆ {z : ℝ × Rd d | R.τ ≤ z.1 ∧ z.1 ≤ R.T - R.τ ∧ ‖z.2‖ ≤ R.r - R.τ} :=
      fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
    exact fun z hz => closure_minimal h0 hC hz
  have hΩo : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
  have hΩb : Bornology.IsBounded Ω := by
    refine ((Metric.isBounded_Icc R.τ (R.T - R.τ)).prod
      (Metric.isBounded_closedBall (x := (0 : Rd d)) (r := R.r - R.τ))).subset (fun z hz => ?_)
    exact ⟨⟨hz.1.le, hz.2.1.le⟩, by simpa using hz.2.2.le⟩
  have hcl : closure (e ⁻¹' Ω) = e ⁻¹' closure Ω := (e.toHomeomorph.preimage_closure Ω).symm
  have hfr : frontier (e ⁻¹' Ω) = e ⁻¹' frontier Ω := (e.toHomeomorph.preimage_frontier Ω).symm
  -- `H` on the frontier and at `z0`
  have hz0 : e.symm R.z0 ∈ e ⁻¹' Ω := by
    rw [Set.mem_preimage, e.apply_symm_apply]; exact R.z0_mem
  have key := DirectedSandpile.jensen_contact (E := WithLp 2 (ℝ × Rd d))
    (fun x => R.H (e x)) (e ⁻¹' Ω) (e ⁻¹' U) lam κ (R.m / 4) (e.symm R.z0)
    (hΩo.preimage e.continuous)
    (by
      have h := e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hΩb
      refine h.subset (fun x hx => ⟨e x, hx, ?_⟩)
      exact e.symm_apply_apply x)
    ((isOpen_lt continuous_fst continuous_const).preimage e.continuous)
    ((convex_halfSpace_lt (LinearMap.fst ℝ ℝ (Rd d)).isLinear (R.T - R.τ / 2)).linear_preimage
      (e : WithLp 2 (ℝ × Rd d) →ₗ[ℝ] ℝ × Rd d))
    (by
      rw [hcl]
      intro x hx
      have h := (hclΩ _ hx).2.1
      show (e x).1 < R.T - R.τ / 2
      linarith)
    (by
      rw [hcl]
      refine hcont.comp e.continuous.continuousOn (fun x hx => ?_)
      have h := (hclΩ _ hx).2.1
      show (e x).1 < R.T
      linarith)
    (by
      have h := hconv.comp_linearMap (e : WithLp 2 (ℝ × Rd d) →ₗ[ℝ] ℝ × Rd d)
      refine h.congr (fun x _ => ?_)
      show R.H (e x) + lam / 2 * sqd (e x) 0 = R.H (e x) + lam / 2 * ‖x‖ ^ 2
      rw [he, withLp_sqd_zero])
    hz0 hκ (by linarith [R.m_pos])
    (by
      intro x hx
      rw [hfr] at hx
      have h1 : R.H (e x) ≤ R.m / 4 := R.low _ hx
      have h2 : R.m / 2 ≤ R.H R.z0 := R.high
      rw [e.apply_symm_apply]
      linarith)
    (by
      intro x hx
      rw [hcl] at hx
      have hsub0 : Ω ⊆ Omg d R.T R.r 0 := fun w hw =>
        ⟨hτ.trans hw.1, by have := hw.2.1; linarith, by have := hw.2.2; linarith⟩
      have hb : κ ^ 2 * sqd (e x) R.z0 ≤ (R.m / 8) ^ 2 := by
        have hC : IsClosed {w : ℝ × Rd d | κ ^ 2 * sqd w R.z0 ≤ (R.m / 8) ^ 2} := by
          refine isClosed_le ?_ continuous_const
          unfold sqd
          fun_prop
        exact closure_minimal (s := Ω) (t := {w : ℝ × Rd d | κ ^ 2 * sqd w R.z0 ≤ (R.m / 8) ^ 2})
          (fun w hw => by
            rw [Set.mem_ofPred_eq]
            exact hsmall w (hsub0 hw) R.z0 (hsub0 R.z0_mem)) hC hx
      have hn : sqd (e x) R.z0 = ‖x - e.symm R.z0‖ ^ 2 := by
        rw [← withLp_sqd]
        rfl
      rw [hn, ← mul_pow] at hb
      have hm := R.m_pos
      have h1 := (sq_le_sq₀ (by positivity) (by positivity)).1 hb
      linarith)
  have hset : {z | z ∈ e ⁻¹' Ω ∧ ∃ p : WithLp 2 (ℝ × Rd d), ‖p‖ ≤ κ ∧
        ∀ z' ∈ closure (e ⁻¹' Ω), R.H (e z') ≤ R.H (e z) + inner ℝ p (z' - z)}
      ⊆ (WithLp.ofLp : WithLp 2 (ℝ × Rd d) → ℝ × Rd d) ⁻¹' contactSet R.H Ω κ := by
    rintro x ⟨hx, p, hp, h⟩
    refine ⟨hx, p.ofLp, ?_, fun z' hz' => ?_⟩
    · rw [← withLp_norm_sq, WithLp.toLp_ofLp]
      exact pow_le_pow_left₀ (norm_nonneg _) hp 2
    · have h1 := h (e.symm z') (by rw [hcl, Set.mem_preimage, e.apply_symm_apply]; exact hz')
      rw [e.apply_symm_apply, he] at h1
      rw [← withLp_inner, WithLp.toLp_ofLp, WithLp.toLp_sub, WithLp.toLp_ofLp]
      exact h1
  have h := key.trans_le (measure_mono hset)
  rwa [withLp_volume_preimage] at h

end DirectedSandpile
