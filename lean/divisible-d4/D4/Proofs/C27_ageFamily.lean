-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
An age family exists (l.1012-1016): one lattice input for every `L`, all on the
product of the spaces given by `S09`.  For the `L` with `tau χ L < 1`, where
nothing is asked, the input at `N = 1` is used.

Uses: S09_latticeInput.
-/
import D4.Pieces.Charge
import D4.Pieces.Scales
import Mathlib.Probability.ProductMeasure

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- A lattice input read through a measure preserving map is a lattice input. -/
private lemma C27_ageFamily_transport {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {g : Ω → Ω'} (hg : MeasurePreserving g P Q)
    {χ : ℝ → ℝ} {N : ℝ} {h : ℝ → Z4 → Ω' → ℝ} {Fl : Z4 → Ω' → ℝ}
    (hi : IsLatticeInput χ N Q h Fl) :
    IsLatticeInput χ N P (fun s y ω => h s y (g ω)) (fun y ω => Fl y (g ω)) := by
  have hint : ∀ f : Ω' → ℝ, Measurable f → ∫ ω, f (g ω) ∂P = ∫ ω, f ω ∂Q := by
    intro f hf
    rw [← hg.map_eq, integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable]
  have hmv : ∀ t : (ℝ × Z4) ⊕ Z4,
      Measurable (Sum.elim (fun p : ℝ × Z4 => h p.1 p.2) Fl t) := by
    rintro (p | y)
    · exact hi.measurable_h p.1 p.2
    · exact hi.measurable_F y
  refine
    { measurable_h := fun s x => (hi.measurable_h s x).comp hg.measurable
      measurable_F := fun x => (hi.measurable_F x).comp hg.measurable
      continuous := fun x ω => hi.continuous x (g ω)
      clamp := fun s x ω => hi.clamp s x (g ω)
      gaussian := ?_
      centred_h := fun s x => ?_
      centred_F := fun x => ?_
      cov_h := fun s hs s' hs' x y => ?_
      cov_F := fun x y => ?_
      cov_hF := fun s x y => ?_
      F_zero := fun ω => hi.F_zero (g ω) }
  · refine ⟨fun I => ?_⟩
    have hv : Measurable fun ω' => I.restrict
        (fun t => Sum.elim (fun p : ℝ × Z4 => h p.1 p.2) Fl t ω') :=
      measurable_pi_iff.2 fun t => hmv t.1
    have e : (fun ω => I.restrict (fun t => Sum.elim
          (fun p : ℝ × Z4 => fun ω => h p.1 p.2 (g ω)) (fun y ω => Fl y (g ω)) t ω)) =
        (fun ω' => I.restrict
          (fun t => Sum.elim (fun p : ℝ × Z4 => h p.1 p.2) Fl t ω')) ∘ g := by
      funext ω
      funext t
      obtain ⟨t | t, ht⟩ := t <;> rfl
    refine ⟨(e ▸ hv.comp hg.measurable).aemeasurable, ?_⟩
    rw [e, ← Measure.map_map hv hg.measurable, hg.map_eq]
    exact (hi.gaussian.hasGaussianLaw I).isGaussian_map
  · exact (hint _ (hi.measurable_h s x)).trans (hi.centred_h s x)
  · exact (hint _ (hi.measurable_F x)).trans (hi.centred_F x)
  · exact (hint (fun ω => h s x ω * h s' y ω)
      ((hi.measurable_h s x).mul (hi.measurable_h s' y))).trans (hi.cov_h s hs s' hs' x y)
  · exact (hint (fun ω => Fl x ω * Fl y ω)
      ((hi.measurable_F x).mul (hi.measurable_F y))).trans (hi.cov_F x y)
  · exact (hint (fun ω => h s x ω * Fl y ω)
      ((hi.measurable_h s x).mul (hi.measurable_F y))).trans (hi.cov_hF s x y)

theorem C27_ageFamily_holds (h1 : S09_latticeInput) : C27_ageFamily := by
  intro χ hχ
  have key : ∀ L : ℝ, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ),
      IsLatticeInput χ (max 1 (tau χ L)) P h Fl :=
    fun L => h1 χ hχ _ (le_max_left _ _)
  choose Ω mΩ P hP h Fl hin using key
  let := mΩ
  have := hP
  refine ⟨∀ L, Ω L, inferInstance, Measure.infinitePi P, inferInstance,
    fun L s y ω => h L s y (ω L), fun L y ω => Fl L y (ω L), fun L _ hL => ?_⟩
  have e : max 1 (tau χ L) = tau χ L := max_eq_right hL
  have hi := hin L
  rw [e] at hi
  exact C27_ageFamily_transport (measurePreserving_eval_infinitePi P L) hi

end D4
