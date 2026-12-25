import StoredChipsShape.Claims

/-!
`CompactnessAndLine`, compactness. A sequence that is bounded and equicontinuous on a compact set
for large indices has a subsequence with a uniform and continuous limit there. The functions of the
sequence need not be continuous.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

/-- Sequences that are bounded for large indices at each point of a countable set have one
subsequence that converges at all of these points. -/
private theorem exists_subseq_countable {α : Type*} [Countable α] (g : ℕ → α → ℝ)
    (h : ∀ q, ∃ B : ℝ, ∀ᶠ k in atTop, |g k q| ≤ B) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ q, ∃ v, Tendsto (fun j => g (ψ j) q) atTop (𝓝 v) := by
  choose B hB using h
  let c : ℕ → α → ℝ := fun k q => max (-B q) (min (B q) (g k q))
  have hmem : ∀ k, c k ∈ Set.univ.pi fun q => Set.Icc (-B q) (max (-B q) (B q)) := fun k q _ =>
    ⟨le_max_left _ _, max_le_max le_rfl (min_le_left _ _)⟩
  obtain ⟨v, -, ψ, hψ, hv⟩ := (isCompact_univ_pi fun q =>
    isCompact_Icc (a := -B q) (b := max (-B q) (B q))).tendsto_subseq hmem
  refine ⟨ψ, hψ, fun q => ⟨v q, (tendsto_pi_nhds.1 hv q).congr' ?_⟩⟩
  filter_upwards [hψ.tendsto_atTop.eventually (hB q)] with j hj
  obtain ⟨h1, h2⟩ := abs_le.1 hj
  simp [c, Function.comp_apply, min_eq_right h2, max_eq_right h1]

/-- Convergence at the points of a dense subset, with equicontinuity for large indices, gives a
uniform Cauchy sequence on a compact set. -/
private theorem cauchy_of_dense {d : ℕ} {K D : Set (Pt d)} (hK : IsCompact K) (hDK : D ⊆ K)
    (hDd : K ⊆ closure D) {f : ℕ → Pt d → ℝ}
    (heq : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ y ∈ K,
      dist x y < η → |f k x - f k y| < ε)
    (hlim : ∀ q : D, ∃ v, Tendsto (fun j => f j q) atTop (𝓝 v)) :
    UniformCauchySeqOn f atTop K := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨η, hη, hev⟩ := heq (ε / 3) hε3
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hcov : K ⊆ ⋃ q : D, Metric.ball (q : Pt d) η := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := Metric.mem_closure_iff.1 (hDd hx) η hη
    exact Set.mem_iUnion.2 ⟨⟨q, hq⟩, Metric.mem_ball.2 hxq⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun q : D => Metric.ball (q : Pt d) η)
    (fun _ => Metric.isOpen_ball) hcov
  have hNq : ∀ q : D, ∃ n, ∀ j ≥ n, ∀ k ≥ n, dist (f j q) (f k q) < ε / 3 := by
    intro q
    obtain ⟨v, hv⟩ := hlim q
    exact Metric.cauchySeq_iff.1 hv.cauchySeq _ hε3
  choose Nq hNq using hNq
  refine ⟨max N (T.sup Nq), fun j hj k hk x hx => ?_⟩
  obtain ⟨q, hqT, hxq⟩ := Set.mem_iUnion₂.1 (hT hx)
  have hxq' : dist x q < η := Metric.mem_ball.1 hxq
  have h1 := hN j ((le_max_left _ _).trans hj) x hx q (hDK q.2) hxq'
  have h2 := hN k ((le_max_left _ _).trans hk) x hx q (hDK q.2) hxq'
  have hsup : Nq q ≤ max N (T.sup Nq) := (Finset.le_sup hqT).trans (le_max_right _ _)
  have h3 := hNq q j (hsup.trans hj) k (hsup.trans hk)
  rw [Real.dist_eq] at h3 ⊢
  have h4 := abs_sub_le (f j x) (f j q) (f k x)
  have h5 := abs_sub_le (f j q) (f k q) (f k x)
  rw [abs_sub_comm (f k q) (f k x)] at h5
  linarith

theorem exists_uniform_subseq :
    ∀ (d : ℕ) [NeZero d] (K : Set (Pt d)), IsCompact K → ∀ g : ℕ → Pt d → ℝ, AsymEquicont K g →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ G : Pt d → ℝ, ContinuousOn G K ∧
      TendstoUniformlyOn (fun k => g (ψ k)) G atTop K := by
  intro d _ K hK g ⟨⟨M, hM⟩, heq⟩
  obtain ⟨D, hDK, hDc, hDd⟩ := hK.isSeparable.exists_countable_dense_subset
  have : Countable D := hDc.to_subtype
  obtain ⟨ψ, hψ, hlim⟩ := exists_subseq_countable (fun k (q : D) => g k q) fun q =>
    ⟨M, hM.mono fun k hk => hk q (hDK q.2)⟩
  have heq' : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ∀ x ∈ K, ∀ y ∈ K,
      dist x y < η → |g (ψ j) x - g (ψ j) y| < ε := by
    intro ε hε
    obtain ⟨η, hη, hev⟩ := heq ε hε
    exact ⟨η, hη, hψ.tendsto_atTop.eventually hev⟩
  have hunif : UniformCauchySeqOn (fun j => g (ψ j)) atTop K :=
    cauchy_of_dense hK hDK hDd heq' hlim
  have hpt : ∀ x, ∃ v, x ∈ K → Tendsto (fun j => g (ψ j) x) atTop (𝓝 v) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (hunif.cauchySeq hx)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose G hG using hpt
  refine ⟨ψ, hψ, G, ?_, hunif.tendstoUniformlyOn_of_tendsto hG⟩
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  obtain ⟨η, hη, hev⟩ := heq' (ε / 2) (by linarith)
  refine ⟨η, hη, fun a ha hab => ?_⟩
  have ht : Tendsto (fun j => |g (ψ j) a - g (ψ j) b|) atTop (𝓝 |G a - G b|) :=
    ((hG a ha).sub (hG b hb)).abs
  have hle := le_of_tendsto ht (hev.mono fun j hj => (hj a ha b hb hab).le)
  rw [Real.dist_eq]
  linarith

end HeightStacks.Shape
