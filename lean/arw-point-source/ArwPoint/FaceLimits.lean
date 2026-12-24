/-
The faces of a sequence of lattice cubes, rescaled, converge in the extended reals along a
subsequence.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

theorem FaceLimits_holds : FaceLimits := by
  intro d W R hW _
  by_cases huniv : ∃ᶠ k in atTop, W k = Set.univ
  · obtain ⟨ψ, hψ, hU⟩ := extraction_of_frequently_atTop huniv
    exact ⟨ψ, hψ, fun _ => ⊥, fun _ => ⊤, Or.inl ⟨hU, fun _ => rfl, fun _ => rfl⟩⟩
  rw [not_frequently, eventually_atTop] at huniv
  obtain ⟨k0, hk0⟩ := huniv
  have hc : ∀ k, ∃ (z : Site d) (n : ℕ), 1 ≤ n ∧
      W (k + k0) = ↑(ArwDensity.shift d z (cube d n)) := by
    intro k
    rcases hW (k + k0) with ⟨Q, ⟨z, n, hn, rfl⟩, h⟩ | h
    · exact ⟨z, n, hn, h⟩
    · exact absurd h (hk0 _ (Nat.le_add_left _ _))
  choose z n hn hz using hc
  let p : ℕ → Fin d → EReal × EReal := fun k i =>
    (((((z k i : ℝ)) / R (k + k0) : ℝ) : EReal),
      ((((z k i : ℝ) + n k) / R (k + k0) : ℝ) : EReal))
  obtain ⟨a, _, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := p) fun _ => Set.mem_univ _
  refine ⟨fun k => φ k + k0, fun _ _ hab => Nat.add_lt_add_right (hφ hab) _,
    fun i => (a i).1, fun i => (a i).2,
    Or.inr ⟨fun k => z (φ k), fun k => n (φ k), fun k => ⟨hn _, hz _⟩, fun i => ?_⟩⟩
  have h := tendsto_pi_nhds.1 hlim i
  exact ⟨(continuous_fst.tendsto _).comp h, (continuous_snd.tendsto _).comp h⟩

end ArwPoint
