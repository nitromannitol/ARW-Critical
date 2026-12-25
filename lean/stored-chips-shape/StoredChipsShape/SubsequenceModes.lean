import StoredChipsShape.Claims

/-!
`CompactnessAndLine`, subsequences. If every subsequence has a further one that converges to `u` in
each of the modes of `ConvModes`, then the whole sequence does.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

/-- A property holds for large indices if every subsequence has a further one along which it holds
for large indices. -/
private theorem eventually_of_subseq {p : ℕ → Prop} (h : ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ k in atTop, p (φ (ψ k))) : ∀ᶠ k in atTop, p k := by
  by_contra hn
  obtain ⟨φ, hφ, hp⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
  obtain ⟨ψ, -, hψ⟩ := h φ hφ
  obtain ⟨k, hk⟩ := hψ.exists
  exact hp _ hk

theorem convModes_of_subseq :
    ∀ (d : ℕ) [NeZero d] (g : ℕ → Pt d → ℝ) (u : Pt d → ℝ),
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ConvModes (fun k => g (φ (ψ k))) u) →
      ConvModes g u := by
  intro d _ g u h
  have hO : IsOpen ({0}ᶜ : Set (Pt d)) := isOpen_compl_singleton
  refine ⟨?_, ?_, fun hd => ?_⟩
  · refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    refine eventually_of_subseq (p := fun k => ∫⁻ x, ENNReal.ofReal |g k x - u x| ≤ ε)
      fun φ hφ => ?_
    obtain ⟨ψ, hψ, hc⟩ := h φ hφ
    exact ⟨ψ, hψ, ENNReal.tendsto_nhds_zero.1 hc.1 ε hε⟩
  · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).2 fun K hKO hK => ?_
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    refine eventually_of_subseq (p := fun k => ∀ x ∈ K, dist (u x) (g k x) < ε) fun φ hφ => ?_
    obtain ⟨ψ, hψ, hc⟩ := h φ hφ
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).1 hc.2.1 K hKO hK
    exact ⟨ψ, hψ, Metric.tendstoUniformlyOn_iff.1 hu ε hε⟩
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    refine eventually_of_subseq (p := fun k => ∀ x, dist (u x) (g k x) < ε) fun φ hφ => ?_
    obtain ⟨ψ, hψ, hc⟩ := h φ hφ
    exact ⟨ψ, hψ, Metric.tendstoUniformly_iff.1 (hc.2.2 hd) ε hε⟩

end HeightStacks.Shape
