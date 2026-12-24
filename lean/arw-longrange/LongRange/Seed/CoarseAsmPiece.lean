/-
`CoarseAsmPiece`: the coarse comparison from the law of the boxes read in breadth first order and the
legal comparison. The event that box `0` reaches infinitely many boxes is measurable.

Text: lines 165-167.
-/
import LongRange.StageBBox
import LongRange.WalkMassPiece
import LongRange.StepLaw
import LongRange.Seed.LaplaceCut

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange.StageB

variable {d : ℕ}

lemma measurableSet_coarseEdge (m : ℕ) (i j : Site d) :
    MeasurableSet {ω : Coarse d | coarseEdge m ω i j} := by
  have hopen : ∀ i : Site d, MeasurableSet {ω : Coarse d | ω.1 i = true} := fun i => by
    have h : Measurable fun ω : Coarse d => ω.1 i := (measurable_pi_apply i).comp measurable_fst
    exact h (measurableSet_singleton true)
  have hstep : ∀ n : ℕ, MeasurableSet {ω : Coarse d | i + ω.2 i n = j} := fun n =>
    (Measurable.of_discrete (f := fun y : Site d => i + y) |>.comp
      ((measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_snd)))
      (measurableSet_singleton j)
  have e : {ω : Coarse d | coarseEdge m ω i j}
      = {ω | ω.1 i = true} ∩ ({ω | ω.1 j = true}
        ∩ ⋃ n : ℕ, ⋃ _ : n < m, {ω | i + ω.2 i n = j}) := by
    ext ω
    simp [coarseEdge]
  rw [e]
  exact (hopen i).inter ((hopen j).inter
    (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hstep n))

/-- The boxes reached in at most `n` steps. -/
def reachIn (m : ℕ) (ω : Coarse d) (a : Site d) : ℕ → Site d → Prop
  | 0, i => i = a
  | n + 1, i => reachIn m ω a n i ∨ ∃ j, reachIn m ω a n j ∧ coarseEdge m ω j i

lemma measurableSet_reachIn (m : ℕ) (a : Site d) (n : ℕ) (i : Site d) :
    MeasurableSet {ω : Coarse d | reachIn m ω a n i} := by
  induction n generalizing i with
  | zero => exact MeasurableSet.const (i = a)
  | succ n ih =>
    have e : {ω : Coarse d | reachIn m ω a (n + 1) i}
        = {ω | reachIn m ω a n i}
          ∪ ⋃ j, ({ω | reachIn m ω a n j} ∩ {ω | coarseEdge m ω j i}) := by
      ext ω
      simp [reachIn]
    rw [e]
    exact (ih i).union (MeasurableSet.iUnion fun j => (ih j).inter (measurableSet_coarseEdge m j i))

lemma reach_iff (m : ℕ) (ω : Coarse d) (a i : Site d) :
    Relation.ReflTransGen (coarseEdge m ω) a i ↔ ∃ n, reachIn m ω a n i := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr ⟨_, hn, hbc⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing i with
    | zero =>
      obtain rfl : i = a := hn
      exact .refl
    | succ n ih =>
      rcases hn with h | ⟨j, hj, he⟩
      · exact ih i h
      · exact (ih j hj).tail he

lemma measurableSet_coarseReach (m : ℕ) : MeasurableSet (coarseReach (d := d) m) := by
  have hr : ∀ i : Site d,
      MeasurableSet {ω : Coarse d | Relation.ReflTransGen (coarseEdge m ω) 0 i} := fun i => by
    have e : {ω : Coarse d | Relation.ReflTransGen (coarseEdge m ω) 0 i}
        = ⋃ n, {ω | reachIn m ω 0 n i} := by
      ext ω
      simp [reach_iff]
    rw [e]
    exact MeasurableSet.iUnion fun n => measurableSet_reachIn m 0 n i
  have e : coarseReach (d := d) m = {ω | ω.1 0 = true}
      ∩ ⋂ F : Finset (Site d), ⋃ i, ⋃ _ : i ∉ F,
        {ω | Relation.ReflTransGen (coarseEdge m ω) 0 i} := by
    ext ω
    simp only [coarseReach, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      exists_prop]
    refine and_congr Iff.rfl ⟨fun h F => ?_, fun h hfin => ?_⟩
    · obtain ⟨i, hi, hF⟩ := h.exists_notMem_finset F
      exact ⟨i, hF, hi⟩
    · obtain ⟨i, hF, hi⟩ := h hfin.toFinset
      exact hF (hfin.mem_toFinset.2 hi)
  have h0 : MeasurableSet {ω : Coarse d | ω.1 0 = true} := by
    have h : Measurable fun ω : Coarse d => ω.1 0 := (measurable_pi_apply 0).comp measurable_fst
    exact h (measurableSet_singleton true)
  rw [e]
  refine h0.inter (MeasurableSet.iInter fun F => MeasurableSet.iUnion fun i => ?_)
  exact MeasurableSet.iUnion fun _ => hr i

/-- The coarse law is not a point mass: the step law is symmetric and does not charge `0`. -/
lemma coarseLaw_ne_dirac {α a : ℝ} [IsProbabilityMeasure (stepLaw d α)]
    (hsym : ∀ x : Site d, stepP α (-x) = stepP α x) (x : Coarse d) :
    coarseLaw d α a ≠ Measure.dirac x := by
  intro h
  set ν := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => stepLaw d α with hνdef
  have hm : ∀ z : Site d, MeasurableSet {f : Site d → ℕ → Site d | f 0 0 = z} := fun z => by
    have h1 : Measurable fun f : Site d → ℕ → Site d => f 0 0 :=
      (measurable_pi_apply 0).comp (measurable_pi_apply 0)
    exact h1 (measurableSet_singleton z)
  have hν : ∀ z : Site d, ν {f | f 0 0 = z} = stepLaw d α {z} := fun z => by
    have m1 := measurePreserving_eval_infinitePi
      (fun _ : Site d => Measure.infinitePi fun _ : ℕ => stepLaw d α) 0
    have m2 := measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw d α) 0
    exact (m2.comp m1).measure_preimage (measurableSet_singleton z).nullMeasurableSet
  have hfst : (Measure.infinitePi fun _ : Site d => coin a) Set.univ = 1 := by
    have h1 : coarseLaw d α a Set.univ = 1 := by rw [h]; exact measure_univ
    rwa [coarseLaw, ← hνdef, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := ν),
      mul_one] at h1
  have key : ∀ z : Site d,
      stepLaw d α {z} = Measure.dirac x (Prod.snd ⁻¹' {f | f 0 0 = z}) := fun z => by
    rw [← h, coarseLaw, ← hνdef, ← Set.univ_prod, Measure.prod_prod, hfst, one_mul, hν]
  set y := x.2 0 0 with hydef
  have hy : stepLaw d α {y} = 1 := by
    rw [key]
    exact Measure.dirac_apply_of_mem rfl
  have hy0 : y ≠ 0 := fun e => by
    rw [e, Short.StepLawFacts.zero] at hy
    exact zero_ne_one hy
  have hneg : stepLaw d α {-y} = 1 := by
    rwa [Short.StepLawFacts.single, hsym, ← Short.StepLawFacts.single]
  have hnot : x ∉ (Prod.snd ⁻¹' {f : Site d → ℕ → Site d | f 0 0 = -y} : Set (Coarse d)) := by
    intro (e : y = -y)
    refine hy0 (funext fun i => ?_)
    have := congrFun e i
    simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
    omega
  rw [key, Measure.dirac_apply' x (measurable_snd (hm _)), Set.indicator_of_notMem hnot] at hneg
  exact zero_ne_one hneg

theorem CoarseAsmPiece_holds : CoarseAsmPiece := by
  intro hOrd hLeg d hd
  obtain ⟨c₁, hc₁, H₁⟩ := hOrd d hd
  obtain ⟨c₂, hc₂, H₂⟩ := hLeg d hd
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun c hc lam hlam k hk => ?_⟩
  obtain ⟨α₁, hα₁, K₁⟩ := H₁ c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩ lam hlam k hk
  obtain ⟨α₂, hα₂, K₂⟩ := H₂ c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩ lam hlam k hk
  refine ⟨min (min α₁ α₂) (1 / 4), lt_min (lt_min hα₁ hα₂) (by norm_num), fun α hα r hr => ?_⟩
  have h1 : α ∈ Set.Ioc (0 : ℝ) α₁ :=
    ⟨hα.1, hα.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have h2 : α ∈ Set.Ioc (0 : ℝ) α₂ :=
    ⟨hα.1, hα.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨-, c₀, C₀, -, -, hw⟩ := WalkMassPiece_holds d hd
  have hw' := hw α ⟨hα.1, hα.2.trans (min_le_right _ _)⟩
  have : IsProbabilityMeasure (stepLaw d α) :=
    Short.StepLawFacts.prob _ (fun y => (hw'.2.2.1 y).1) hw'.2.2.2
  have : IsProbabilityMeasure (law d lam α r) := Laplace.law_prob hlam hr
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hsource : IsProbabilityMeasure (sourceLaw d lam α r) := by
    unfold sourceLaw
    infer_instance
  have hlaw : (sourceLaw d lam α r).map (coarseOut d k α c)
      = coarseLaw d α (openProb d k lam α r c) := K₁ α h1 r hr
  by_cases hm : AEMeasurable (coarseOut d k α c) (sourceLaw d lam α r)
  swap
  · rw [Measure.map_of_not_aemeasurable_of_ne_zero hm (IsProbabilityMeasure.ne_zero _)] at hlaw
    exact (coarseLaw_ne_dirac (fun x => (hw'.2.2.1 x).2.2) _ hlaw.symm).elim
  rw [← hlaw, theta, map_measureReal_apply_of_aemeasurable hm (measurableSet_coarseReach _)]
  have hsub : (sourceLaw d lam α r) (coarseOut d k α c ⁻¹' coarseReach (seedEmit d k α))
      ≤ (sourceLaw d lam α r) (Prod.fst ⁻¹' {η : Env d | R η = ⊤}) :=
    measure_mono_ae ((K₂ α h2 r hr).mono fun ζ h hζ => h hζ)
  have hfst : (sourceLaw d lam α r) (Prod.fst ⁻¹' {η : Env d | R η = ⊤})
      = law d lam α r {η | R η = ⊤} := by
    rw [← Set.prod_univ, sourceLaw, Measure.prod_prod, measure_univ, mul_one]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hsub.trans_eq hfst)

end ArwLongrange.StageB
