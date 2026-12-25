/- The zero-one law for the triple of inputs, directions and heights: a measurable event that is
invariant under every translation has probability `0` or `1`.

The declarations `spanSquare` and `map_unzip_infinitePi` are carried over, as private ones, from
`ArwDensity/ZeroOne.lean` of the library arw-density. -/
import StoredChipsThreshold.AlmostSure
import LatticeProb.Prob.ProductMeasuresAndResampling.Translation

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ArwMonotonicity
open StoredChips (Rule centred)

namespace HeightStacks.Threshold

/-- The square cylinders contain the whole space, so they span every finite measure. -/
private def spanSquare {ι γ : Type*} [MeasurableSpace γ] (κ : Measure (ι → γ)) [IsFiniteMeasure κ] :
    κ.FiniteSpanningSetsIn (squareCylinders fun _ : ι => {s : Set γ | MeasurableSet s}) :=
  ⟨fun _ => Set.univ,
    fun _ => ⟨∅, fun _ => Set.univ, fun _ _ => MeasurableSet.univ, by simp⟩,
    fun _ => measure_lt_top _ _, Set.iUnion_const _⟩

/-- Two independent i.i.d. fields are the two coordinates of one i.i.d. field of pairs. -/
private lemma map_unzip_infinitePi {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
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

/-- A measurable event of the triple that is invariant under every translation has probability
`0` or `1`. -/
theorem zero_or_one_of_translationInvariant (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ)
    [IsProbabilityMeasure ν]
    {A : Set ((Site d → ℕ) × DirSt d × HtSt R d)} (hA : MeasurableSet A)
    (hinv : ∀ z : Site d, (fun ω : (Site d → ℕ) × DirSt d × HtSt R d =>
      ((fun w => ω.1 (w + z)), (fun w => ω.2.1 (w + z)), fun w => ω.2.2 (w + z))) ⁻¹' A = A) :
    iidLaw R d ν A = 0 ∨ iidLaw R d ν A = 1 := by
  set q : Measure (ℕ → Fin d × Bool) :=
    Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype (Fin d × Bool)).toMeasure with hq
  set c : Measure (ℕ → Fin (R.B + 1)) := chainLaw R 0 with hc
  have hqp : IsProbabilityMeasure q := by
    rw [hq]
    infer_instance
  have hcp : IsProbabilityMeasure c := by
    rw [hc]
    unfold chainLaw
    infer_instance
  set U : (Site d → ℕ × ((ℕ → Fin d × Bool) × (ℕ → Fin (R.B + 1)))) →
      (Site d → ℕ) × DirSt d × HtSt R d :=
    fun w => ((fun x => (w x).1), (fun x => (w x).2.1), fun x => (w x).2.2) with hU
  set U1 : (Site d → ℕ × ((ℕ → Fin d × Bool) × (ℕ → Fin (R.B + 1)))) →
      (Site d → ℕ) × (Site d → (ℕ → Fin d × Bool) × (ℕ → Fin (R.B + 1))) :=
    fun w => ((fun x => (w x).1), fun x => (w x).2) with hU1
  set U2 : (Site d → (ℕ → Fin d × Bool) × (ℕ → Fin (R.B + 1))) → DirSt d × HtSt R d :=
    fun w => ((fun x => (w x).1), fun x => (w x).2) with hU2
  have hU1m : Measurable U1 :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  have hU2m : Measurable U2 :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  have hcomp : U = Prod.map id U2 ∘ U1 := rfl
  have hUm : Measurable U := hcomp ▸ (measurable_id.prodMap hU2m).comp hU1m
  have hmap : (Measure.infinitePi fun _ : Site d => ν.prod (q.prod c)).map U = iidLaw R d ν := by
    have h1 := map_unzip_infinitePi (ι := Site d) ν (q.prod c)
    have h2 := map_unzip_infinitePi (ι := Site d) q c
    rw [← hU1] at h1
    rw [← hU2] at h2
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap hU2m) hU1m, h1,
      ← Measure.map_prod_map _ _ measurable_id hU2m, Measure.map_id, h2]
    rfl
  set v : Site d := Pi.single 0 1 with hv
  have hv0 : v ≠ 0 := fun h => by
    have := congrFun h 0
    simp [hv] at this
  have hAU : iidLaw R d ν A =
      (Measure.infinitePi fun _ : Site d => ν.prod (q.prod c)) (U ⁻¹' A) := by
    rw [← hmap, Measure.map_apply hUm hA]
  have hinvU : LatticeProb.coordShift (fun x : Site d => x + v) ⁻¹' (U ⁻¹' A) = U ⁻¹' A := by
    conv_rhs => rw [← hinv v]
    rfl
  rw [hAU]
  exact LatticeProb.measure_zero_or_one_of_translationInvariant (ν.prod (q.prod c)) hv0
    (hUm hA) hinvU

end HeightStacks.Threshold
