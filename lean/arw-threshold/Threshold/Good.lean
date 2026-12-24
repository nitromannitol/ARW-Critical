/-
Almost every environment has every direction infinitely often in every stack.
-/
import Threshold.Pieces
import ArwDensity.JumpsOften
import ArwDensity.BoxPush

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal NNReal

namespace ArwThreshold

variable {d : ℕ}

/-- If the number of jumps from `x` to its neighbour in the direction `p` is unbounded, then the
instruction `some p` occurs infinitely often at `x`. -/
private lemma infinite_of_jumpsTo (ω : Stacks d) (x : Site d) (p : Fin d × Bool)
    (h : ∀ M : ℕ, ∃ k, M ≤ jumpsTo d ω x (nbr x p) k) :
    {j : ℕ | ω.2 x j = some p}.Infinite := by
  intro hfin
  obtain ⟨k, hk⟩ := h (hfin.toFinset.card + 1)
  have hsub : jumpsTo d ω x (nbr x p) k ≤ hfin.toFinset.card := by
    unfold jumpsTo
    refine Finset.card_le_card fun j hj => ?_
    obtain ⟨q, hq, hn⟩ := (Finset.mem_filter.1 hj).2
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hq, nbr_injective x hn]
  omega

theorem GoodPiece_holds : GoodPiece := by
  intro d lam ρ hd hlam _
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : SFinite (stacksLaw d lam) := by
    unfold stacksLaw
    infer_instance
  have h0 := jumpsOften_holds d lam 0 hd hlam
  have h1 := Measure.ae_ae_of_ae_prod
    (μ := Measure.infinitePi fun _ : Site d => ProbabilityTheory.poissonMeasure 0)
    (ν := stacksLaw d lam) h0
  obtain ⟨n, hn⟩ := h1.exists
  have h2 : ∀ᵐ ins ∂stacksLaw d lam, ∀ x p, {j : ℕ | ins x j = some p}.Infinite := by
    filter_upwards [hn] with ins hins x p
    exact infinite_of_jumpsTo (n, ins) x p (hins x p)
  exact (Measure.quasiMeasurePreserving_snd
    (μ := Measure.infinitePi fun _ : Site d => coin ρ) (ν := stacksLaw d lam)).ae h2

end ArwThreshold
