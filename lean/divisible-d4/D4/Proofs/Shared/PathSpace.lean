/-
The fields `(X, F)` carried to the space of pairs of continuous functions, where they are
again an input.
-/
import D4.Pieces.Removal
import D4.Pieces.Heat
import D4.Pieces.Scales
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

abbrev PathSpace_E : Type := C(ℝ≥0 × E4, ℝ) × C(E4, ℝ)

def PathSpace_X0 (l : ℝ≥0) (x : E4) (q : PathSpace_E) : ℝ := q.1 (l, x)

/-- The pinned field, moved so that it vanishes at the origin at every point of the space. -/
def PathSpace_F0 (x : E4) (q : PathSpace_E) : ℝ := q.2 x - q.2 0

section Carry

variable {χ : ℝ → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ}

def PathSpace_Phi (hI : IsInput χ P X F) (ω : Ω) : PathSpace_E :=
  (⟨fun p => X p.1 p.2 ω, hI.scale.continuous ω⟩, ⟨fun x => F x ω, hI.pinned.continuous ω⟩)

omit [IsProbabilityMeasure P] in
theorem PathSpace_Phi_measurable (hI : IsInput χ P X F) :
    Measurable (PathSpace_Phi hI) :=
  Measurable.prodMk (ContinuousMap.measurable_iff_eval.2 fun p => hI.scale.measurable p.1 p.2)
    (ContinuousMap.measurable_iff_eval.2 fun x => hI.pinned.measurable x)

omit [IsProbabilityMeasure P] in
theorem PathSpace_F0_Phi (hI : IsInput χ P X F) (ω : Ω) (x : E4) :
    PathSpace_F0 x (PathSpace_Phi hI ω) = F x ω := by
  change F x ω - F 0 ω = F x ω
  rw [hI.pinned.at_zero, sub_zero]

/-- The two fields on the space of paths, under the common law. -/
theorem PathSpace_input (hI : IsInput χ P X F) :
    IsInput χ (P.map (PathSpace_Phi hI)) PathSpace_X0 PathSpace_F0 := by
  have mΦ := PathSpace_Phi_measurable hI
  set ν := P.map (PathSpace_Phi hI) with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff mΦ.aemeasurable).2 inferInstance
  have m0 : ∀ l x, Measurable (PathSpace_X0 l x) := fun l x =>
    (ContinuousMap.measurable_eval (l, x)).comp measurable_fst
  have mF0 : ∀ x, Measurable (PathSpace_F0 x) := fun x =>
    ((ContinuousMap.measurable_eval x).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval 0).comp measurable_snd)
  have mpX : Measurable fun q (p : ℝ≥0 × E4) => PathSpace_X0 p.1 p.2 q :=
    Measurable.of_eval fun p => m0 _ _
  have mpF : Measurable fun q x => PathSpace_F0 x q := Measurable.of_eval mF0
  have eF : (fun ω x => PathSpace_F0 x (PathSpace_Phi hI ω)) = fun ω x => F x ω :=
    funext fun ω => funext fun x => PathSpace_F0_Phi hI ω x
  have lawX : IdentDistrib (fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω)
      (fun q (p : ℝ≥0 × E4) => PathSpace_X0 p.1 p.2 q) P ν :=
    ⟨(Measurable.of_eval fun p => hI.scale.measurable _ _).aemeasurable, mpX.aemeasurable,
      by rw [hν, Measure.map_map mpX mΦ]; rfl⟩
  have lawF : IdentDistrib (fun ω x => F x ω) (fun q x => PathSpace_F0 x q) P ν :=
    ⟨(Measurable.of_eval fun x => hI.pinned.measurable x).aemeasurable, mpF.aemeasurable,
      by rw [hν, Measure.map_map mpF mΦ, ← eF]; rfl⟩
  have gauss : ∀ {T : Type} (Z : T → Ω → ℝ) (W : T → PathSpace_E → ℝ),
      IdentDistrib (fun ω t => Z t ω) (fun q t => W t q) P ν → IsGaussianProcess Z P →
      IsGaussianProcess W ν := by
    intro T Z W h hZ
    refine ⟨fun I => ?_⟩
    have h1 : IdentDistrib (fun ω => I.restrict (Z · ω)) (fun q => I.restrict (W · q)) P ν :=
      h.comp (u := fun z : T → ℝ => I.restrict z) (Finset.measurable_restrict I)
    refine ⟨h1.aemeasurable_snd, ?_⟩
    have h2 := (hZ.hasGaussianLaw I).isGaussian_map
    rwa [h1.map_eq] at h2
  refine ⟨⟨m0, fun q => q.1.continuous, ?_, fun l x => ?_, fun l x k y => ?_⟩,
    ⟨mF0, fun q => q.2.continuous.sub continuous_const, ?_, fun x => ?_, fun q => sub_self _,
      fun x y => ?_⟩, ?_⟩
  · exact gauss (fun p : ℝ≥0 × E4 => X p.1 p.2)
      (fun p : ℝ≥0 × E4 => PathSpace_X0 p.1 p.2) lawX hI.scale.gaussian
  · exact ((lawX.comp (measurable_pi_apply (l, x))).integral_eq).symm.trans
      (hI.scale.centred l x)
  · exact ((lawX.comp ((measurable_pi_apply (l, x)).mul
      (measurable_pi_apply (k, y)))).integral_eq).symm.trans (hI.scale.covariance l x k y)
  · exact gauss F PathSpace_F0 lawF hI.pinned.gaussian
  · exact ((lawF.comp (measurable_pi_apply x)).integral_eq).symm.trans (hI.pinned.centred x)
  · exact ((lawF.comp ((measurable_pi_apply x).mul
      (measurable_pi_apply y))).integral_eq).symm.trans (hI.pinned.covariance x y)
  · rw [indepFun_iff_map_prod_eq_prod_map_map mpX.aemeasurable mpF.aemeasurable]
    have mX : Measurable fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω :=
      Measurable.of_eval fun p => hI.scale.measurable _ _
    have mF : Measurable fun ω x => F x ω := Measurable.of_eval fun x => hI.pinned.measurable x
    have h0 := (indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable mF.aemeasurable).1
      hI.indep
    rw [← lawX.map_eq, ← lawF.map_eq, ← h0, hν, Measure.map_map (mpX.prodMk mpF) mΦ]
    congr 1
    funext ω
    exact Prod.ext rfl (congrFun eF ω)

end Carry

end D4
