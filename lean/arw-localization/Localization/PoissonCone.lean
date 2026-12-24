/-
`localization.tex` (l.541-542): the law of the final state from independent Poisson numbers of
active particles is a probability measure in the cone.
-/
import Localization.Pieces
import ArwMonotonicity.Coupling
import ArwMonotonicity.Grid
import ArwMonotonicity.StartCone

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped NNReal Classical

namespace ArwLocalization

/-- The law from Poisson input is a probability measure in the cone. -/
theorem PoissonCone_holds : PoissonCone := by
  intro d lam hd hlam V q
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  have start : ∀ h : V → ℕ, InCone (net d lam V) Finset.univ
      (fun g => stab (net d lam V) Finset.univ g (fun i => some (h i))) := fun h =>
    startInCone V (net d lam V) hN Finset.univ (fun i => some (h i)) fun _ _ =>
      Option.some_ne_none _
  -- The stabilization is bounded, since there are finitely many stable states.
  have int : ∀ g : Conf V → ℝ,
      Integrable (fun h : V → ℕ => stab (net d lam V) Finset.univ g (fun i => some (h i)))
        (Measure.pi (fun i => poissonMeasure (q i))) := by
    intro g
    set M : ℝ := ∑ b : V → Bool, |g (fun i => if b i then none else some 0)| with hM
    have hg : ∀ ζ : Conf V, StableOn Finset.univ ζ → |g ζ| ≤ M := by
      intro ζ hs
      have e : (fun i => if decide (ζ i = none) then none else some 0) = ζ := by
        funext i
        have h0 := hs i (Finset.mem_univ i)
        cases h : ζ i with
        | none => simp
        | some n =>
          rw [h] at h0
          obtain rfl : n = 0 := h0
          simp
      calc |g ζ| = |g (fun i => if decide (ζ i = none) then none else some 0)| := by rw [e]
        _ ≤ M := Finset.single_le_sum
            (f := fun b : V → Bool => |g (fun i => if b i then none else some 0)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ fun i => decide (ζ i = none))
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable M
      (ae_of_all _ fun h => ?_)
    have := abs_stab_le_mass (U := Finset.univ) hN (f := g) (g := fun _ => M)
      (fun ζ (_ : mass ζ ≤ mass (fun i => some (h i))) hs => hg ζ hs) le_rfl
    rwa [stab_const hN] at this
  refine ⟨⟨⟨fun f g => ?_, fun a f => ?_⟩, fun g hg => ?_, fun i hi g hr hg => ?_⟩, ?_⟩
  · have e : ∀ h : V → ℕ,
        stab (net d lam V) Finset.univ (f + g) (fun i => some (h i))
          = stab (net d lam V) Finset.univ f (fun i => some (h i))
            + stab (net d lam V) Finset.univ g (fun i => some (h i)) :=
      fun h => (start h).lin.map_add f g
    simp only [muP, e]
    exact integral_add (int f) (int g)
  · have e : ∀ h : V → ℕ,
        stab (net d lam V) Finset.univ (a • f) (fun i => some (h i))
          = a • stab (net d lam V) Finset.univ f (fun i => some (h i)) :=
      fun h => (start h).lin.map_smul a f
    simp only [muP, e]
    exact integral_smul a _
  · exact integral_nonneg fun h => (start h).nonneg g hg
  · exact integral_nonneg fun h => (start h).proj i hi g hr hg
  · simp [muP, stab_one hN]

end ArwLocalization
