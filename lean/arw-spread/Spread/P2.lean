/-
Almost surely the instruction lists are tame (`spread.tex`, l.52): every list has infinitely many
jumps, and every finite stabilization is finite.
-/
import Spread.Pieces
import ArwPoint.CapStab
import ArwDensity.BoxOdo
import ArwDensity.BoxPush
import ArwDensity.ReachStep
import ArwDensity.OdoExchange
import ArwDensity.OdoMeas
import ArwDensity.MoveLawSpec
import ArwDensity.FirstStep

open Filter MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwSpread

/-- On a finite network, almost surely every number of instructions used is finite. -/
private lemma modo_ne_top_ae {V : Type} [Fintype V] [DecidableEq V] {N : Data V}
    (hN : Admissible N) :
    ∀ᵐ s ∂moveMeasure N, ∀ (h : V → ℕ) (x : V), modo s (fun v => some (h v)) x ≠ ⊤ := by
  have : ∀ i, IsProbabilityMeasure (moveLaw N i) := fun i =>
    (moveLawSpec_holds V N hN i).1
  have : IsProbabilityMeasure (moveMeasure N) := by
    unfold moveMeasure
    infer_instance
  refine ae_all_iff.2 fun h => ae_all_iff.2 fun x => ?_
  set η : Conf V := fun v => some (h v)
  have hle : ∀ K : ℕ, (moveMeasure N).real {s | modo s η x = ⊤}
      ≤ reachX N x (Finset.univ.erase x) K η := by
    intro K
    rw [← reachStep_holds odoExchange_holds odoMeas_holds moveLawSpec_holds firstStep_holds
      V N hN x K η]
    refine measureReal_mono fun s hs => ?_
    simp only [Set.mem_ofPred_eq] at hs ⊢
    rw [hs]
    exact le_top
  have h0 : (moveMeasure N).real {s | modo s η x = ⊤} = 0 :=
    le_antisymm (ge_of_tendsto' (tailAtSite V N hN x η) hle) measureReal_nonneg
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact (measureReal_eq_zero_iff).1 h0

theorem TameAE_holds : TameAE := by
  intro d lam hd hlam
  have h1 : ∀ᵐ ω ∂stackMeasure d lam 0, Tame d ω.2 := by
    have hj : ∀ᵐ ω ∂stackMeasure d lam 0, ∀ y : Site d, {j | ω.2 y j ≠ none}.Infinite := by
      have := isProbabilityMeasure_instrLaw d lam hd hlam
      have h := ae_infinite_jumps (d := d) hd hlam
      unfold instrMeasure at h
      exact Measure.quasiMeasurePreserving_snd.ae h
    have hb : ∀ V : Finset (Site d), ∀ᵐ ω ∂stackMeasure d lam 0,
        ∀ (h : V → ℕ) (x : V), modo (boxMoves V ω) (fun v => some (h v)) x ≠ ⊤ := by
      intro V
      obtain ⟨hm, hmap⟩ := boxPush_holds d lam 0 hd hlam V
      have : ∀ i, IsProbabilityMeasure (moveLaw (grid d lam V) i) := fun i =>
        (moveLawSpec_holds V _ (gridAdmissible d hd lam hlam V) i).1
      have : IsProbabilityMeasure (moveMeasure (grid d lam V)) := by
        unfold moveMeasure
        infer_instance
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := input (V := V) 0)).ae
        (modo_ne_top_ae (gridAdmissible d hd lam hlam V))
      rw [← hmap] at h2
      exact ae_of_ae_map hm.aemeasurable h2
    filter_upwards [hj, ae_all_iff.2 hb] with ω hω hω'
    refine ⟨hω, fun V h x => ?_⟩
    by_cases hx : x ∈ V
    · rw [boxOdo_holds d V (h, ω.2) ⟨x, hx⟩]
      exact hω' V (fun v => h v) ⟨x, hx⟩
    · have : odoV d V (h, ω.2) x = 0 := by
        refine le_antisymm (iSup₂_le fun l hl => ?_) zero_le
        have : x ∉ l := fun hm => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
          exact hx (hl k hk).1
        simp [List.count_eq_zero_of_not_mem this]
      rw [this]
      exact ENat.zero_ne_top
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  unfold stackMeasure at h1
  exact (Measure.ae_ae_of_ae_prod h1).exists.choose_spec

end ArwSpread
