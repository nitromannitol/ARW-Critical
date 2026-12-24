/-
Arzelà-Ascoli on an open set for a sequence of continuous functions which is bounded and
equicontinuous on compact sets only from some index on.
-/
import ArwPoint.PiecesB

open Filter
open scoped Topology

namespace ArwPoint

/-- Sequences which are eventually bounded at each point of a countable set have one subsequence
which converges at all of these points. -/
private lemma exists_subseq_on_countable {α : Type*} [Countable α] (g : ℕ → α → ℝ)
    (h : ∀ q, ∃ B : ℝ, ∀ᶠ k in atTop, |g k q| ≤ B) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ q, ∃ v, Tendsto (fun j => g (ψ j) q) atTop (𝓝 v) := by
  choose B hB using h
  -- cut the values off at the bound; from some index on this changes nothing
  let c : ℕ → α → ℝ := fun k q => max (-B q) (min (B q) (g k q))
  have hmem : ∀ k, c k ∈ Set.univ.pi fun q => Set.Icc (-B q) (max (-B q) (B q)) := fun k q _ =>
    ⟨le_max_left _ _, max_le_max le_rfl (min_le_left _ _)⟩
  obtain ⟨v, -, ψ, hψ, hv⟩ :=
    (isCompact_univ_pi fun q => isCompact_Icc (a := -B q) (b := max (-B q) (B q))).tendsto_subseq hmem
  refine ⟨ψ, hψ, fun q => ⟨v q, (tendsto_pi_nhds.1 hv q).congr' ?_⟩⟩
  filter_upwards [hψ.tendsto_atTop.eventually (hB q)] with j hj
  obtain ⟨h1, h2⟩ := abs_le.1 hj
  simp [c, Function.comp_apply, min_eq_right h2, max_eq_right h1]

theorem AsymArzela_holds : AsymArzela := by
  intro d O hO f hf hbd heq
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (E d)
  have : Countable ↥(D ∩ O) := (hDc.mono Set.inter_subset_left).to_subtype
  obtain ⟨ψ, hψ, hlim⟩ := exists_subseq_on_countable (fun k (q : ↥(D ∩ O)) => f k q) fun q => by
    obtain ⟨B, hB⟩ := hbd {(q : E d)} isCompact_singleton (Set.singleton_subset_iff.2 q.2.2)
    exact ⟨B, hB.mono fun k hk => hk q rfl⟩
  have hunif : ∀ Kc : Set (E d), IsCompact Kc → Kc ⊆ O →
      UniformCauchySeqOn (fun j => f (ψ j)) atTop Kc := by
    intro Kc hKc hKO
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨r, hr, hrO⟩ := hKc.exists_cthickening_subset_open hO hKO
    obtain ⟨θ, hθ, hev⟩ := heq _ (hKc.cthickening (r := r)) hrO (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hψ.tendsto_atTop.eventually hev)
    -- finitely many dense points are within `min θ r` of all of `Kc`
    have hρ : 0 < min θ r := lt_min hθ hr
    have hcov : Kc ⊆ ⋃ q : ↥(D ∩ O), Metric.ball (q : E d) (min θ r) := by
      intro x hx
      obtain ⟨q, hq, hxq⟩ := hDd.exists_dist_lt x hρ
      have hqO : q ∈ O := hrO (Metric.mem_cthickening_of_dist_le q x r Kc hx
        (by rw [dist_comm]; exact (hxq.trans_le (min_le_right _ _)).le))
      exact Set.mem_iUnion.2 ⟨⟨q, hq, hqO⟩, Metric.mem_ball.2 hxq⟩
    obtain ⟨T, hT⟩ := hKc.elim_finite_subcover (fun q : ↥(D ∩ O) => Metric.ball (q : E d) (min θ r))
      (fun _ => Metric.isOpen_ball) hcov
    have hNq : ∀ q : ↥(D ∩ O), ∃ n, ∀ j ≥ n, ∀ k ≥ n,
        dist (f (ψ j) q) (f (ψ k) q) < ε / 4 := by
      intro q
      obtain ⟨v, hv⟩ := hlim q
      exact Metric.cauchySeq_iff.1 hv.cauchySeq _ (by positivity)
    choose Nq hNq using hNq
    refine ⟨max N (T.sup Nq), fun j hj k hk x hx => ?_⟩
    obtain ⟨q, hqT, hxq⟩ := Set.mem_iUnion₂.1 (hT hx)
    have hxq' : dist x q < min θ r := Metric.mem_ball.1 hxq
    have hxK : x ∈ Metric.cthickening r Kc := Metric.self_subset_cthickening Kc hx
    have hqK : (q : E d) ∈ Metric.cthickening r Kc := Metric.mem_cthickening_of_dist_le _ x r Kc hx
      (by rw [dist_comm]; exact (hxq'.trans_le (min_le_right _ _)).le)
    have hxqθ : ‖x - q‖ ≤ θ := by
      rw [← dist_eq_norm]; exact (hxq'.trans_le (min_le_left _ _)).le
    have h1 := hN j (le_trans (le_max_left _ _) hj) x hxK q hqK hxqθ
    have h2 := hN k (le_trans (le_max_left _ _) hk) x hxK q hqK hxqθ
    have h3 := hNq q j (le_trans (le_trans (Finset.le_sup hqT) (le_max_right _ _)) hj)
      k (le_trans (le_trans (Finset.le_sup hqT) (le_max_right _ _)) hk)
    rw [Real.dist_eq] at h3 ⊢
    have h4 := abs_sub_le (f (ψ j) x) (f (ψ j) q) (f (ψ k) x)
    have h5 := abs_sub_le (f (ψ j) q) (f (ψ k) q) (f (ψ k) x)
    rw [abs_sub_comm (f (ψ k) q) (f (ψ k) x)] at h5
    linarith
  have hpt : ∀ x, ∃ v, x ∈ O → Tendsto (fun j => f (ψ j) x) atTop (𝓝 v) := by
    intro x
    by_cases hx : x ∈ O
    · obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
        ((hunif {x} isCompact_singleton (Set.singleton_subset_iff.2 hx)).cauchySeq rfl)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose U hU using hpt
  have hloc : TendstoLocallyUniformlyOn (fun k => f (ψ k)) U atTop O := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hO]
    intro Kc hKO hKc
    exact (hunif Kc hKc hKO).tendstoUniformlyOn_of_tendsto fun x hx => hU x (hKO hx)
  exact ⟨ψ, hψ, U, hloc,
    hloc.continuousOn (Eventually.of_forall fun k => (hf (ψ k)).continuousOn).frequently⟩

end ArwPoint
