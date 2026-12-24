/-
A finite chain whose `h` steps contract the oscillation has a stationary law. A stationary law of
such a chain is invariant under every bijection of the states which preserves the chain.
-/
import HighDimSeeded.Proofs.Moment

set_option autoImplicit false

open Filter
open scoped Topology Matrix

namespace ArwHighDim.Seeded.Stationary

section Chain

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {T : Matrix S S ℝ}

/-- A chain whose `h` steps contract the oscillation has a stationary law. -/
theorem exists_stationary (hT0 : ∀ s t, 0 ≤ T s t) (hT1 : ∀ s, ∑ t, T s t = 1)
    (h : ℕ) (hh : 1 ≤ h) (δ : ℝ) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2)
    (hc : ∀ φ : S → ℝ, osc ((T ^ h).mulVec φ) ≤ δ * osc φ) :
    ∃ ϖ : S → ℝ, (∀ s, 0 ≤ ϖ s) ∧ (∑ s, ϖ s = 1) ∧ (∀ t, ∑ s, ϖ s * T s t = ϖ t) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hstep : ∀ (ψ : S → ℝ) (k : ℕ), |(T ^ k).mulVec ψ s₀ - ψ s₀| ≤ osc ψ := by
    intro ψ k
    have h1 := Moment.pow_le hT0 hT1 ψ (ψ s₀ + osc ψ)
      (fun t => by linarith [Moment.sub_le_osc ψ t s₀]) k s₀
    have h2 := Moment.le_pow hT0 hT1 ψ (ψ s₀ - osc ψ)
      (fun t => by linarith [Moment.sub_le_osc ψ s₀ t]) k s₀
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hosc : ∀ (φ : S → ℝ) (m : ℕ),
      osc ((T ^ (h * m)).mulVec φ) ≤ (1 / 2) ^ m * osc φ := by
    intro φ m
    have h1 := Moment.osc_contract hT0 hT1 h δ hδ hc φ (h * m)
    rw [Nat.mul_div_cancel_left _ (by omega)] at h1
    have h0 : 0 ≤ osc φ := by simpa using Moment.sub_le_osc φ s₀ s₀
    exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ hδ2 _) h0)
  have hcomm : ∀ (φ : S → ℝ) (a b : ℕ),
      (T ^ (a + b)).mulVec φ = (T ^ a).mulVec ((T ^ b).mulVec φ) := by
    intro φ a b
    rw [Matrix.mulVec_mulVec, ← pow_add]
  have hlim : ∀ φ : S → ℝ, ∃ c, Tendsto (fun m => (T ^ (h * m)).mulVec φ s₀) atTop (𝓝 c) := by
    intro φ
    refine cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 2) (osc φ) (by norm_num) fun m => ?_)
    rw [Real.dist_eq, abs_sub_comm, mul_comm (osc φ),
      show h * (m + 1) = h + h * m by ring, hcomm]
    exact (hstep _ _).trans (hosc φ m)
  choose L hL using hlim
  have hsum : ∀ φ : S → ℝ,
      Tendsto (fun m => (T ^ (h * m)).mulVec φ s₀) atTop
        (𝓝 (∑ t, L (Pi.single t 1) * φ t)) := by
    intro φ
    have e : (fun m => (T ^ (h * m)).mulVec φ s₀)
        = fun m => ∑ t, (T ^ (h * m)).mulVec (Pi.single t 1) s₀ * φ t := by
      funext m
      simp only [Matrix.mulVec_single_one, Matrix.col_apply]
      rfl
    rw [e]
    exact tendsto_finsetSum _ fun t _ => (hL _).mul_const _
  have hL' : ∀ φ, L φ = ∑ t, L (Pi.single t 1) * φ t := fun φ =>
    tendsto_nhds_unique (hL φ) (hsum φ)
  have hinv : ∀ φ : S → ℝ, L (T.mulVec φ) = L φ := by
    intro φ
    refine tendsto_nhds_unique (hL (T.mulVec φ)) ?_
    have h0 : Tendsto (fun m => (T ^ (h * m)).mulVec (T.mulVec φ) s₀
        - (T ^ (h * m)).mulVec φ s₀) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun m => (1 / 2) ^ m * osc φ) (fun m => ?_) ?_
      · have e : (T ^ (h * m)).mulVec (T.mulVec φ)
            = (T ^ 1).mulVec ((T ^ (h * m)).mulVec φ) := by
          rw [← hcomm, Matrix.mulVec_mulVec, ← pow_succ, Nat.add_comm]
        rw [Real.norm_eq_abs, e]
        exact (hstep _ 1).trans (hosc φ m)
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).mul_const (osc φ)
    simpa using h0.add (hL φ)
  refine ⟨fun t => L (Pi.single t 1), fun t => ?_, ?_, fun t => ?_⟩
  · refine ge_of_tendsto' (hL _) fun m => ?_
    exact Moment.le_pow hT0 hT1 _ 0 (fun u => by
      rw [Pi.single_apply]; split <;> norm_num) _ _
  · have h1 := hL' (fun _ => 1)
    simp only [mul_one] at h1
    rw [← h1]
    refine tendsto_nhds_unique (hL _) (tendsto_const_nhds.congr fun m => ?_)
    exact le_antisymm (Moment.le_pow hT0 hT1 _ 1 (fun _ => le_rfl) _ _)
      (Moment.pow_le hT0 hT1 _ 1 (fun _ => le_rfl) _ _)
  · have h1 := hinv (Pi.single t 1)
    rw [hL' (T.mulVec _)] at h1
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at h1
    exact h1

/-- A stationary law of a contracting chain is invariant under the symmetries of the chain. -/
theorem stationary_equiv (hT0 : ∀ s t, 0 ≤ T s t)
    (hT1 : ∀ s, ∑ t, T s t = 1) (h : ℕ) (hh : 1 ≤ h) (δ : ℝ) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2)
    (hc : ∀ φ : S → ℝ, osc ((T ^ h).mulVec φ) ≤ δ * osc φ) (ϖ : S → ℝ) (h0 : ∀ s, 0 ≤ ϖ s)
    (h1 : ∑ s, ϖ s = 1) (hst : ∀ t, ∑ s, ϖ s * T s t = ϖ t) (e : S ≃ S)
    (he : ∀ s t, T (e s) (e t) = T s t) (s : S) : ϖ (e s) = ϖ s := by
  have hst' : ∀ t, ∑ s, ϖ (e s) * T s t = ϖ (e t) := by
    intro t
    rw [← hst (e t), ← Equiv.sum_comp e (fun u => ϖ u * T u (e t))]
    simp only [he]
  have h1' : ∑ s, ϖ (e s) = 1 := by rw [Equiv.sum_comp e ϖ, h1]
  have key : ∀ φ : S → ℝ, ∑ t, ϖ (e t) * φ t = ∑ t, ϖ t * φ t := by
    intro φ
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hlim : ∀ μ : S → ℝ, (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 → (∀ t, ∑ s, μ s * T s t = μ t) →
        Tendsto (fun m => (T ^ (h * m)).mulVec φ s₀) atTop (𝓝 (∑ t, μ t * φ t)) := by
      intro μ m0 m1 mst
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (g := fun m => (1 / 2) ^ m * osc φ)
        (fun m => ?_) ?_
      · rw [Real.norm_eq_abs]
        refine (Moment.abs_pow_sub_le μ m0 m1 mst φ _ _).trans ?_
        have h2 := Moment.osc_contract hT0 hT1 h δ hδ hc φ (h * m)
        rw [Nat.mul_div_cancel_left _ (by omega)] at h2
        have h3 : 0 ≤ osc φ := by simpa using Moment.sub_le_osc φ s₀ s₀
        exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ hδ2 _) h3)
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).mul_const (osc φ)
    exact tendsto_nhds_unique (hlim (fun s => ϖ (e s)) (fun _ => h0 _) h1' hst') (hlim ϖ h0 h1 hst)
  have h2 := key (Pi.single s 1)
  simpa [Pi.single_apply] using h2

omit [Nonempty S] in
/-- The powers of a chain commute with the symmetries of the chain. -/
theorem pow_equiv (e : S ≃ S) (he : ∀ s t, T (e s) (e t) = T s t) (φ : S → ℝ) (k : ℕ)
    (s : S) : (T ^ k).mulVec φ (e s) = (T ^ k).mulVec (fun t => φ (e t)) s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Moment.pow_succ_mulVec, Moment.pow_succ_mulVec, Moment.mulVec_eq, Moment.mulVec_eq,
      ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun t _ => by rw [he, ih]

end Chain

end ArwHighDim.Seeded.Stationary
