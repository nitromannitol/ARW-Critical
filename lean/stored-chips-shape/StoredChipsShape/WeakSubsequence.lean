import StoredChipsShape.Claims

/-! A bounded sequence in a separable real Hilbert space has a weakly convergent subsequence. The
dual of the space is identified with the space, and closed balls of the dual are sequentially
compact for the weak topology. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

theorem weak_subseq :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (f : ℕ → H) (C : ℝ), (∀ k, ‖f k‖ ≤ C) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : H, ∀ g : H,
      Tendsto (fun k => inner ℝ (f (ψ k)) g) atTop (𝓝 (inner ℝ F g)) := by
  intro H _ _ _ _ f C hf
  let w : ℕ → WeakDual ℝ H := fun k =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (f k))
  have hw : ∀ k, w k ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ H) C := by
    intro k
    simp only [w, Set.mem_preimage, mem_closedBall_zero_iff]
    rw [show WeakDual.toStrongDual (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (f k)))
      = InnerProductSpace.toDual ℝ H (f k) from rfl, LinearIsometryEquiv.norm_map]
    exact hf k
  obtain ⟨a, _, ψ, hψ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 C hw
  refine ⟨ψ, hψ, (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual a), fun g => ?_⟩
  have h := ((WeakDual.eval_continuous g).tendsto a).comp hlim
  rw [InnerProductSpace.toDual_symm_apply]
  exact h

end HeightStacks.Shape
