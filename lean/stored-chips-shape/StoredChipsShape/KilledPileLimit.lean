import StoredChipsShape.Claims

/-!
# The limit in the killing box (S l.375-391)

Every subsequence has a further one along which the heights converge weakly and the counts
converge; the limit of the counts is the profile by uniqueness, and then the limit of the heights
is `ρ` on the ball of radius `r` and `0` outside. So the whole sequences converge.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

/-- A change of the limit at the origin, for `d = 1` not even there. -/
private lemma modes_congr {d : ℕ} [NeZero d] {g : ℕ → Pt d → ℝ} {u F : Pt d → ℝ}
    (h : ConvModes g u) (heq : ∀ x, x ≠ 0 → u x = F x)
    (h1 : d = 1 → Continuous u ∧ Continuous F) : ConvModes g F := by
  have : Nontrivial (Pt d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos d)
  refine ⟨?_, ?_, fun hd => ?_⟩
  · refine h.1.congr fun k => lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : Pt d)] with x hx
    simp only [heq x hx]
  · exact h.2.1.congr_right fun x hx => heq x (Set.mem_compl_singleton_iff.1 hx)
  · have e : u = F := Continuous.ext_on (dense_compl_singleton (0 : Pt d)) (h1 hd).1 (h1 hd).2
      fun x hx => heq x (Set.mem_compl_singleton_iff.1 hx)
    exact e ▸ h.2.2 hd

/-- Proof of `KilledPileLimit` (S l.375-391). -/
theorem killedPileLimit_holds : BoxSubsequences → DensityOnPositiveSet → EmptyOnZeroSet →
    ObstacleEquation → ObstacleUnique → CompactnessAndLine → KilledPileLimit := by
  intro h5 h6 h7 h8 h9 h0 R d _ ρ J hs
  obtain ⟨hcomp, S, hS, hS1, -, hae⟩ := h5 R d ρ J hs
  obtain ⟨h8ae, -, -, hF1, hFnn, hFpos, -, -⟩ := h8 R d ρ J hs
  have : Nontrivial (Pt d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos d)
  set g : Pt d → ℝ := Set.indicator (Metric.ball (0 : Pt d) (radius d ρ)) fun _ => ρ with hg
  filter_upwards [hae, h6 R d ρ J hs, h7 R d ρ J hs, h8ae] with ω h5ω h6ω h7ω h8ω
  -- along a further subsequence both limits exist and are the expected ones
  have key : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ConvModes (fun k => scaledJumps J (φ (ψ k)) ω) (profile d ρ) ∧
      WeakLim (fun k => boxEta J (φ (ψ k)) ω) (fun k => scale d (φ (ψ k))) g := by
    intro φ hφ
    obtain ⟨ψ, hψ, f, hf⟩ := (hcomp ω φ hφ).1
    have hφψ : StrictMono fun k => φ (ψ k) := hφ.comp hψ
    obtain ⟨W, hW, -, hconv, hnn⟩ := h5ω (fun k => φ (ψ k)) f hφψ hf
    have hcont : ContinuousOn (S - W) {0}ᶜ := hS.1.sub hW.1.continuousOn
    have hcont1 : d = 1 → Continuous (S - W) := fun hd => (hS1 hd).sub hW.1
    have hout : ∀ x ∉ bigCube d J, (S - W) x = 0 := fun x hx => by
      rw [Pi.sub_apply, hS.2.1 x hx, hW.2.1 x hx, sub_zero]
    have hsol : SolvesObstacle d ρ J (S - W) := h8ω (fun k => φ (ψ k)) f _ hφψ hf hconv
    have heq : ∀ x, x ≠ 0 → (S - W) x = profile d ρ x :=
      h9 R d ρ J hs (S - W) hnn hcont hcont1 hout hsol
    have hfg : f =ᵐ[volume] g := by
      filter_upwards [h6ω (fun k => φ (ψ k)) f _ hφψ hf hconv,
        h7ω (fun k => φ (ψ k)) f _ hφψ hf hconv, Measure.ae_ne volume (0 : Pt d)]
        with x hx6 hx7 hx0
      by_cases hx : ‖x‖ < radius d ρ
      · have hpos : 0 < (S - W) x := by
          rw [heq x hx0]
          exact (hFpos x hx0).2 hx
        rw [hg, Set.indicator_of_mem (mem_ball_zero_iff.2 hx)]
        exact hx6 hpos
      · have hz : (S - W) x = 0 := by
          rw [heq x hx0]
          exact le_antisymm (not_lt.1 fun h => hx ((hFpos x hx0).1 h)) (hFnn x)
        rw [hg, Set.indicator_of_notMem (mt mem_ball_zero_iff.1 hx)]
        exact hx7 hz
    refine ⟨ψ, hψ, modes_congr hconv heq fun hd => ⟨hcont1 hd, hF1 hd⟩, ?_, fun t ht htc => ?_⟩
    · rw [hg]
      exact (locallyIntegrable_const ρ).indicator measurableSet_ball
    · have e : ∫ x, f x * t x = ∫ x, g x * t x := by
        refine integral_congr_ae ?_
        filter_upwards [hfg] with x hx
        simp only [hx]
      exact e ▸ hf.2 t ht htc
  refine ⟨h0.2.1 d _ _ fun φ hφ => ?_, ?_, fun t ht htc => ?_⟩
  · obtain ⟨ψ, hψ, h, -⟩ := key φ hφ
    exact ⟨ψ, hψ, h⟩
  · obtain ⟨ψ, -, -, h⟩ := key id strictMono_id
    exact h.1
  · refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨χ, hχ, hmono⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨ψ, -, -, h⟩ := key (ns ∘ χ) hmono
    exact ⟨χ ∘ ψ, h.2 t ht htc⟩

end HeightStacks.Shape
