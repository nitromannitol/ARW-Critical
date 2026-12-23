import ArwDensity.StackProb
import LatticeProb.Prob.ProductMeasuresAndResampling.Translation

/-!
An event of the stacks which is invariant under every translation has probability `0` or `1`.
The zero-one law is `LatticeProb.measure_zero_or_one_of_translationInvariant`.
-/

open MeasureTheory ArwMonotonicity
open scoped NNReal ENNReal

namespace ArwDensity

/-- The square cylinders contain the whole space, so they span every finite measure. -/
def spanSquare {ι γ : Type*} [MeasurableSpace γ] (κ : Measure (ι → γ)) [IsFiniteMeasure κ] :
    κ.FiniteSpanningSetsIn (squareCylinders fun _ : ι => {s : Set γ | MeasurableSet s}) :=
  ⟨fun _ => Set.univ,
    fun _ => ⟨∅, fun _ => Set.univ, fun _ _ => MeasurableSet.univ, by simp⟩,
    fun _ => measure_lt_top _ _, Set.iUnion_const _⟩

/-- Two independent i.i.d. fields are the two coordinates of one i.i.d. field of pairs. -/
lemma map_unzip_infinitePi {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (p : Measure α) (q : Measure β) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    (Measure.infinitePi fun _ : ι => p.prod q).map
        (fun w => ((fun i => (w i).1), (fun i => (w i).2))) =
      (Measure.infinitePi fun _ : ι => p).prod (Measure.infinitePi fun _ : ι => q) := by
  classical
  have hm : Measurable fun w : ι → α × β => ((fun i => (w i).1), (fun i => (w i).2)) :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  refine (Measure.prod_eq_generateFrom generateFrom_squareCylinders
    generateFrom_squareCylinders
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => MeasurableSet.univ))
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => MeasurableSet.univ))
    (spanSquare _) (spanSquare _) ?_).symm
  rintro _ ⟨s, a, ha, rfl⟩ _ ⟨t, b, hb, rfl⟩
  have ham : ∀ i, MeasurableSet (a i) := fun i => ha i (Set.mem_univ i)
  have hbm : ∀ i, MeasurableSet (b i) := fun i => hb i (Set.mem_univ i)
  set a' : ι → Set α := fun i => if i ∈ s then a i else Set.univ with ha'
  set b' : ι → Set β := fun i => if i ∈ t then b i else Set.univ with hb'
  have ha'm : ∀ i, MeasurableSet (a' i) := fun i => by
    simp only [ha']
    split_ifs
    exacts [ham i, .univ]
  have hb'm : ∀ i, MeasurableSet (b' i) := fun i => by
    simp only [hb']
    split_ifs
    exacts [hbm i, .univ]
  have hpre : (fun w : ι → α × β => ((fun i => (w i).1), (fun i => (w i).2))) ⁻¹'
      (Set.pi (s : Set ι) a ×ˢ Set.pi (t : Set ι) b) =
        Set.pi ((s ∪ t : Finset ι) : Set ι) (fun i => a' i ×ˢ b' i) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_union,
      ha', hb']
    constructor
    · rintro ⟨h1, h2⟩ i _
      refine ⟨?_, ?_⟩
      · split_ifs with hi
        exacts [h1 i hi, trivial]
      · split_ifs with hi
        exacts [h2 i hi, trivial]
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have := (h i (Or.inl hi)).1
        rwa [ite_eq_left hi] at this
      · have := (h i (Or.inr hi)).2
        rwa [ite_eq_left hi] at this
  have h1 : ∏ i ∈ s ∪ t, p (a' i) = ∏ i ∈ s, p (a i) := by
    rw [← Finset.prod_subset Finset.subset_union_left (f := fun i => p (a' i))]
    · exact Finset.prod_congr rfl fun i hi => by simp [ha', hi]
    · intro i _ hi
      simp [ha', hi]
  have h2 : ∏ i ∈ s ∪ t, q (b' i) = ∏ i ∈ t, q (b i) := by
    rw [← Finset.prod_subset Finset.subset_union_right (f := fun i => q (b' i))]
    · exact Finset.prod_congr rfl fun i hi => by simp [hb', hi]
    · intro i _ hi
      simp [hb', hi]
  rw [Measure.map_apply hm ((MeasurableSet.pi (Finset.countable_toSet _) fun i _ => ham i).prod
      (MeasurableSet.pi (Finset.countable_toSet _) fun i _ => hbm i)), hpre,
    Measure.infinitePi_pi _ (fun i _ => (ha'm i).prod (hb'm i)),
    Measure.infinitePi_pi _ (fun i _ => ham i), Measure.infinitePi_pi _ (fun i _ => hbm i),
    ← h1, ← h2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Measure.prod_prod _ _

theorem zeroOne_holds : ZeroOne := by
  intro d lam r hd hlam A hA hinv
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set p : Measure ℕ := ProbabilityTheory.poissonMeasure r with hp
  set q : Measure (ℕ → Instr d) := Measure.infinitePi fun _ : ℕ => instrLaw d lam with hq
  set U : (Site d → ℕ × (ℕ → Instr d)) → Stacks d :=
    fun w => ((fun x => (w x).1), (fun x => (w x).2)) with hU
  have hUm : Measurable U :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  set v : Site d := Pi.single ⟨0, hd⟩ 1 with hv
  have hv0 : v ≠ 0 := fun h => by
    have := congrFun h ⟨0, hd⟩
    simp [hv] at this
  have hAU : stackMeasure d lam r A =
      (Measure.infinitePi fun _ : Site d => p.prod q) (U ⁻¹' A) := by
    have h := map_unzip_infinitePi (ι := Site d) p q
    unfold stackMeasure
    rw [← hp, ← hq, ← h, Measure.map_apply hUm hA]
  have hinvU : LatticeProb.coordShift (fun x : Site d => x + v) ⁻¹' (U ⁻¹' A) = U ⁻¹' A := by
    conv_rhs => rw [← hinv v]
    rfl
  rw [hAU]
  exact LatticeProb.measure_zero_or_one_of_translationInvariant (p.prod q) hv0 (hUm hA) hinvU

end ArwDensity
