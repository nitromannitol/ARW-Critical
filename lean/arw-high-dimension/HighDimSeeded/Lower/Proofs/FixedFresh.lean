/-
What depends only on the sleepers and on the instructions and coins below fixed counts is
independent of the instructions and coins above them.

The two splicing lemmas are those of `HighDimSeeded.Proofs.Fresh`, which are private there.
-/
import HighDimSeeded.Lower.Cuts.Redirect
import HighDimSeeded.Proofs.Fresh
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

/-! ## Splicing two families of independent variables (copied) -/

section Splice

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]

private lemma splice_mp' {W : Type*} [Countable W] (c : W → ℕ) :
    MeasurePreserving (fun z : (W → ℕ → α) × (W → ℕ → α) => Seeded.Fresh.splice c z.1 z.2)
      ((Measure.infinitePi fun _ : W => Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : W => Measure.infinitePi fun _ : ℕ => ν))
      (Measure.infinitePi fun _ : W => Measure.infinitePi fun _ : ℕ => ν) := by
  have hcur : MeasurePreserving (MeasurableEquiv.curry W ℕ α)
      (Measure.infinitePi fun _ : W × ℕ => ν)
      (Measure.infinitePi fun _ : W => Measure.infinitePi fun _ : ℕ => ν) :=
    ⟨(MeasurableEquiv.curry W ℕ α).measurable, Measure.infinitePi_map_curry fun _ _ => ν⟩
  have flat := Fresh.splice_flat ν (fun q : W × ℕ => q.2 < c q.1) (fun q => (q.1, q.2 - c q.1)) (by
    rintro ⟨x, i⟩ ⟨x', i'⟩ h h' heq
    simp only [Prod.mk.injEq] at h h' heq
    obtain ⟨rfl, h2⟩ := heq
    exact Prod.ext rfl (show i = i' by omega))
  exact hcur.comp (flat.comp ((hcur.symm _).prod (hcur.symm _)))

end Splice

/-! ## The statement -/

theorem FixedFreshStmt_holds : FixedFreshStmt := by
  intro d n lam r p hd hlam hr _ m A hA hdep g hg
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (coin r) := by
    have e : coin r = coin01 r := by
      unfold coin01
      rw [min_eq_left hr.2, max_eq_right hr.1]
    rw [e]
    infer_instance
  set S : Measure (Torus d n → Bool) := Measure.infinitePi fun _ => coin r with hS
  set MI : Measure (Torus d n → ℕ → Instr d) :=
    Measure.infinitePi fun _ => Measure.infinitePi fun _ : ℕ => instrLaw d lam with hMI
  set MB : Measure (Torus d n → ℕ → Bool) :=
    Measure.infinitePi fun _ => Measure.infinitePi fun _ : ℕ => coin01 p with hMB
  have hins : MeasurePreserving (insOf : KEnvV (Torus d n) d → Ins d n) (lawT d n lam r p)
      (MI.prod MB) :=
    (measurePreserving_snd (μ := S) (ν := MI)).prod (MeasurePreserving.id MB)
  -- new stacks put in beyond the counts `m`
  let Φ : KEnvV (Torus d n) d × Ins d n → KEnvV (Torus d n) d := fun z =>
    ((z.1.1.1, Seeded.Fresh.splice m z.1.1.2 z.2.1), Seeded.Fresh.splice m z.1.2 z.2.2)
  have hΦ : MeasurePreserving Φ ((lawT d n lam r p).prod (MI.prod MB)) (lawT d n lam r p) := by
    have h1 := Fresh.comm4 (S.prod MI) MB MI MB
    have h2 := (measurePreserving_prodAssoc S MI MI).prod (MeasurePreserving.id (MB.prod MB))
    have h3 := ((MeasurePreserving.id S).prod (splice_mp' (instrLaw d lam) m)).prod
      (splice_mp' (coin01 p) m)
    exact h3.comp (h2.comp h1)
  have hmem : ∀ z, Φ z ∈ A ↔ z.1 ∈ A := by
    intro z
    have hag : AgreeBelow m (insOf z.1) (insOf (Φ z)) := fun x i hi => by
      constructor <;> simp only [insOf, Φ, Seeded.Fresh.splice, hi, ite_true]
    exact ⟨hdep (Φ z) z.1 rfl fun x i hi => ⟨(hag x i hi).1.symm, (hag x i hi).2.symm⟩,
      hdep z.1 (Φ z) rfl hag⟩
  have hnew : ∀ z, shiftK (Φ z) m = z.2 := fun z => by
    refine Prod.ext (funext fun x => funext fun i => ?_) (funext fun x => funext fun i => ?_)
    all_goals simp [shiftK, Φ, Seeded.Fresh.splice]
  have hsh : Measurable fun κ : KEnvV (Torus d n) d => shiftK κ m := by
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
      exact (measurable_pi_apply _).comp
        ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst))
    · refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
      exact (measurable_pi_apply _).comp ((measurable_pi_apply x).comp measurable_snd)
  have hF : Measurable (A.indicator fun κ => g (shiftK κ m)) := (hg.comp hsh).indicator hA
  have e : (fun z => A.indicator (fun κ => g (shiftK κ m)) (Φ z))
      = fun z => A.indicator 1 z.1 * g z.2 := by
    funext z
    by_cases h : z.1 ∈ A
    · rw [Set.indicator_of_mem ((hmem z).2 h), Set.indicator_of_mem h, hnew]
      simp
    · rw [Set.indicator_of_notMem (mt (hmem z).1 h), Set.indicator_of_notMem h, zero_mul]
  rw [← lintegral_indicator hA, ← hΦ.lintegral_comp hF, e,
    lintegral_prod_mul (measurable_one.indicator hA).aemeasurable hg.aemeasurable,
    lintegral_indicator_one hA, hins.lintegral_comp hg]

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.FixedFreshStmt_holds
