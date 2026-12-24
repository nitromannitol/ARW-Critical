import StoredChips.Network
import ArwStacks.FreshDirections
import ArwStacks.PopCompare
import StoredChips.PopComparison

/-
Taken from `lean/arw-stacks/ArwStacks/FreshDirections.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
Under either conditioning the letters at positive indices stay independent of the rest and keep
their law: both events only see the letters at indices at most zero and the bits.
-/

open MeasureTheory ProbabilityTheory
open scoped Classical

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

namespace Fresh

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

instance (i : V) (k : ℤ) : IsProbabilityMeasure ((fun (j : V) (_ : ℤ) => (net.p j).toMeasure) i k) :=
  PMF.toMeasure.isProbabilityMeasure _

instance : IsProbabilityMeasure net.dirLaw := by
  unfold Net.dirLaw
  infer_instance

/-- The letters at positive indices are independent of the other letters and the bits. -/
lemma indep_law (ν : Measure (Bits Ht V)) [IsProbabilityMeasure ν] :
    IndepFun (fun (ω : Env Ht A) i (k : ℕ) => ω.1 i (k + 1))
      (fun ω => ((fun i (k : ℕ) => ω.1 i (-(k : ℤ))), ω.2)) (net.law ν) := by
  set f : Dirs A → ∀ i, ℕ → A i := fun d i k => d i (k + 1) with hfdef
  set g : Dirs A → ∀ i, ℕ → A i := fun d i k => d i (-(k : ℤ)) with hgdef
  have hf : Measurable f := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hg : Measurable g := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hfg : IndepFun f g net.dirLaw := ArwStacks.Fresh.indep_dirs net
  have hind := indepFun_iff_measure_inter_preimage_eq_mul.1 hfg
  change IndepFun (fun ω : Env Ht A => f ω.1) (fun ω => (g ω.1, ω.2)) (net.dirLaw.prod ν)
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht => ?_
  have hp : Measurable fun ω : Env Ht A => (g ω.1, ω.2) := (hg.comp measurable_fst).prodMk measurable_snd
  have hsec : ∀ b : Bits Ht V, MeasurableSet {d : Dirs A | (g d, b) ∈ t} := fun b =>
    (hg.prodMk measurable_const) ht
  have h1 : (fun ω : Env Ht A => f ω.1) ⁻¹' s = (f ⁻¹' s) ×ˢ Set.univ := by
    ext ω
    simp
  have h2 : (net.dirLaw.prod ν) ((fun ω : Env Ht A => (g ω.1, ω.2)) ⁻¹' t)
      = ∫⁻ b, net.dirLaw {d | (g d, b) ∈ t} ∂ν :=
    Measure.prod_apply_symm (hp ht)
  have h3 : (net.dirLaw.prod ν)
        ((fun ω : Env Ht A => f ω.1) ⁻¹' s ∩ (fun ω : Env Ht A => (g ω.1, ω.2)) ⁻¹' t)
      = ∫⁻ b, net.dirLaw (f ⁻¹' s) * net.dirLaw {d | (g d, b) ∈ t} ∂ν := by
    have hfs : MeasurableSet ((fun ω : Env Ht A => f ω.1) ⁻¹' s) := (hf.comp measurable_fst) hs
    refine (Measure.prod_apply_symm (hfs.inter (hp ht))).trans ?_
    refine lintegral_congr fun b => ?_
    exact hind s {x | (x, b) ∈ t} hs ((measurable_id.prodMk measurable_const) ht)
  rw [h3, h2, h1, Measure.prod_prod, measure_univ, mul_one,
    lintegral_const_mul' _ _ (measure_ne_top _ _)]

end Fresh

open Fresh

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A) (ν : Measure (Bits Ht V))

theorem FreshDirections_holds (hsel : SelectionProb net ν) (hmeas : AllMeasurable Ht net) :
    FreshDirections net ν := by
  intro hstat htr future past E hE
  have : IsProbabilityMeasure ν := hstat.prob
  have : IsProbabilityMeasure (net.law ν) := by
    unfold Net.law
    infer_instance
  obtain ⟨hdet, hF, hG⟩ := hsel hstat htr
  -- the environment rebuilt from the past
  let back : (∀ i, ℕ → A i) × Bits Ht V → Env Ht A := fun x => (fun i l => x.1 i (-l).toNat, x.2)
  have hback : Measurable back := by
    refine Measurable.prodMk ?_ measurable_snd
    refine Measurable.of_eval fun i => Measurable.of_eval fun l => ?_
    exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  have hsame : ∀ ω : Env Ht A, ∀ i, ∀ l ≤ 0, (back (past ω)).1 i l = ω.1 i l := by
    intro ω i l hl
    exact congrArg (ω.1 i) (show -(((-l).toNat : ℕ) : ℤ) = l by omega)
  have hbits : ∀ ω : Env Ht A, (back (past ω)).2 = ω.2 := fun ω => rfl
  have hEm : MeasurableSet E ∧ net.law ν E ≠ 0 ∧ past ⁻¹' (back ⁻¹' E) = E := by
    have hne : ENNReal.ofReal (1 - net.P).det ≠ 0 := (ENNReal.ofReal_pos.2 hdet).ne'
    rcases List.mem_cons.1 hE with rfl | hE'
    · refine ⟨hmeas.1, hF ▸ hne, ?_⟩
      ext ω
      have h : (fun i => (back (past ω)).1 i 0) = fun i => ω.1 i 0 :=
        funext fun i => hsame ω i 0 le_rfl
      show net.Acyclic (fun i => (back (past ω)).1 i 0) ↔ net.Acyclic (fun i => ω.1 i 0)
      rw [h]
    · rw [List.mem_singleton] at hE'
      subst hE'
      refine ⟨hmeas.2.1, hG ▸ hne, ?_⟩
      ext ω
      have hdep : ∀ (w : V → ℕ) (i : V),
          (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) i ≤ 0 := by
        intro w i
        rcases Nat.eq_zero_or_pos (w i) with h | h
        · simp [dep, bit, h]
        · have h1 := dep_mono ω.2 (z := fun i => -(w i : ℤ)) (w := 0)
            (fun j => by show -(w j : ℤ) ≤ 0; omega) i
          exact sub_nonpos.2 h1
      have h : ∀ (w : V → ℕ) (j : V),
          net.arr (back (past ω)).1 (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) j
            = net.arr ω.1 (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) j := by
        intro w j
        exact Finset.sum_congr rfl fun i _ =>
          Compare.count_congr (hsame ω i) _ (hdep w i)
      show (back (past ω)) ∈ (net.Gev (Ht := Ht)) ↔ ω ∈ (net.Gev (Ht := Ht))
      simp only [Net.Gev, Set.mem_ofPred_eq, hbits, h]
  obtain ⟨hEmeas, hE0, hpre⟩ := hEm
  have hfuture : Measurable future := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  have hpast : Measurable past := by
    refine Measurable.prodMk ?_ measurable_snd
    refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
    exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  have h := ArwStacks.Fresh.cond_indep (net.law ν) hfuture hpast (indep_law net ν) (hback hEmeas)
    (by rw [hpre]; exact hE0)
  rwa [hpre] at h

end HeightStacks
