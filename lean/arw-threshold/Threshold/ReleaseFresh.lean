/-
Disjoint events which read the instructions below given heights, and the freshness of the
instructions above the heights of the run which topples one site only with two particles.
-/
import Threshold.ReleaseCut
import Threshold.WeakRun
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ}

lemma release_nbr_ne (v : Site d) (p : Fin d × Bool) : nbr v p ≠ v := by
  intro h
  have h' := congrFun h p.1
  obtain ⟨i, b⟩ := p
  cases b <;> simp [nbr] at h'

/-- The unused instructions of two different sites are independent. -/
lemma release_stacksLaw_two (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) {v w : Site d} (h : w ≠ v)
    (S T : Set (ℕ → Instr d)) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (stacksLaw d lam).real {a | a v ∈ S ∧ a w ∈ T}
      = (Measure.infinitePi fun _ : ℕ => instrLaw d lam).real S
        * (Measure.infinitePi fun _ : ℕ => instrLaw d lam).real T := by
  classical
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hset : {a : Site d → ℕ → Instr d | a v ∈ S ∧ a w ∈ T}
      = Set.pi ({v, w} : Finset (Site d)) fun x => if x = v then S else T := by
    ext a
    simp [h]
  have hm : ∀ x ∈ ({v, w} : Finset (Site d)), MeasurableSet (if x = v then S else T) := by
    intro x _
    split_ifs
    exacts [hS, hT]
  unfold stacksLaw Measure.real
  rw [hset, Measure.infinitePi_pi _ hm, Finset.prod_pair h.symm]
  simp [h, ENNReal.toReal_mul]

lemma release_stacksLaw_one (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (v : Site d)
    (S : Set (ℕ → Instr d)) (hS : MeasurableSet S) :
    (stacksLaw d lam).real {a | a v ∈ S}
      = (Measure.infinitePi fun _ : ℕ => instrLaw d lam).real S := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  unfold stacksLaw Measure.real
  have hset : {a : Site d → ℕ → Instr d | a v ∈ S}
      = Set.pi ({v} : Finset (Site d)) fun _ => S := by
    ext a
    simp
  rw [hset, Measure.infinitePi_pi _ fun _ _ => hS, Finset.prod_singleton]

/-- Events which read only the instructions below heights `h i`, one for each `i`, and are
disjoint: the instructions above these heights are fresh on their union. -/
lemma release_fresh_union (hFresh : FreshPiece) {lam ρ : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) [IsProbabilityMeasure (law d lam ρ)]
    {ι : Type*} [Countable ι] (h : ι → Site d → ℕ) (B : ι → Set (Env d))
    (A : Set (Site d → ℕ → Instr d)) (hB : ∀ i, MeasurableSet (B i)) (hA : MeasurableSet A)
    (hread : ∀ i (ω ω' : Env d), ω.1 = ω'.1 → (∀ x j, j < h i x → ω.2 x j = ω'.2 x j) →
      (ω ∈ B i ↔ ω' ∈ B i))
    (hdis : Pairwise (Function.onFun (AEDisjoint (law d lam ρ)) B)) :
    Pr d lam ρ (⋃ i, B i ∩ {ω | (fun x j => ω.2 x (h i x + j)) ∈ A})
      = Pr d lam ρ (⋃ i, B i) * (stacksLaw d lam).real A := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stacksLaw d lam) := by
    unfold stacksLaw
    infer_instance
  have hsh : ∀ i, MeasurableSet {ω : Env d | (fun x j => ω.2 x (h i x + j)) ∈ A} := fun i =>
    hA.preimage (Measurable.of_eval fun x => Measurable.of_eval fun j =>
      (measurable_pi_apply (h i x + j)).comp ((measurable_pi_apply x).comp measurable_snd))
  have hone : ∀ i, law d lam ρ (B i ∩ {ω | (fun x j => ω.2 x (h i x + j)) ∈ A})
      = law d lam ρ (B i) * stacksLaw d lam A := by
    intro i
    have e := hFresh d lam ρ hd hlam hρ (h i) (B i) A (hB i) hA (hread i)
    unfold Pr Measure.real at e
    rw [← ENNReal.toReal_mul] at e
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 e
  unfold Pr Measure.real
  rw [← ENNReal.toReal_mul]
  congr 1
  rw [measure_iUnion₀ (fun i j hij => (hdis hij).mono Set.inter_subset_left Set.inter_subset_left)
      fun i => ((hB i).inter (hsh i)).nullMeasurableSet,
    measure_iUnion₀ hdis fun i => (hB i).nullMeasurableSet, ← ENNReal.tsum_mul_right]
  exact tsum_congr hone

private lemma release_count_outside {K H : Finset (Site d)} {ω : Env d} {l : List (Site d)}
    (hl : LegalFor (thr K H) ω l) {x : Site d} (hx : x ∉ K) : l.count x = 0 := by
  refine List.count_eq_zero.2 fun hmem => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hmem
  have h := hl k hk
  simp [thr, hx] at h

/-- The instructions above the heights of the run which topples `v` only with two particles are
fresh, also on the event that `v` is visited and `w` ends in a given state. -/
theorem release_fresh (hW : WeakRunPiece) (hM : MeasurePiece)
    (hLA : LeastActionPiece) (hBS : BoxStablePiece) (hGood : GoodPiece)
    (hFresh : FreshPiece) {lam ρ : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {K : Finset (Site d)} {v : Site d} (hv : v ∈ K) (w : Site d)
    (o : Option ℕ) (A : Set (Site d → ℕ → Instr d)) (hA : MeasurableSet A) :
    Pr d lam ρ ({ω | v ∈ visK K ω} ∩ {ω | final (thr K {v}) ω w = o}
        ∩ {ω | (fun x j => ω.2 x ((stabList (thr K {v}) ω).count x + j)) ∈ A})
      = Pr d lam ρ ({ω | v ∈ visK K ω} ∩ {ω | final (thr K {v}) ω w = o})
        * (stacksLaw d lam).real A := by
  classical
  have := (hM d lam ρ hd hlam hρ).1
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set μ := law d lam ρ with hμ
  set th := thr K {v} with hth
  have hthr : ∀ x, 1 ≤ th x := hW.1 d K {v}
  have hgood : ∀ᵐ ω ∂μ, Good ω := hGood d lam ρ hd hlam hρ
  set V : Set (Env d) := {ω | v ∈ visK K ω} with hV
  have hrun : ∀ (l : List (Site d)) (x : Site d) (P : Option ℕ → Prop),
      MeasurableSet {ω : Env d | P ((runList ω l).1 x)} := by
    intro l x P
    have e : {ω : Env d | P ((runList ω l).1 x)}
        = ⋃ o ∈ {o | P o}, {ω : Env d | (runList ω l).1 x = o} := by
      ext ω
      simp
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _)
      fun o _ => (hM d lam ρ hd hlam hρ).2.2.2.1 l x o
  -- the weak run with the heights `g`, with `w` in the state `o` at the end
  let D : Site d → Option ℕ → (K → ℕ) → Set (Env d) := fun w o g =>
    {ω | ∃ l, LegalFor th ω l ∧ StableFor th ω l ∧ (∀ x, l.count x = relHeights K g x) ∧
      (runList ω l).1 v = some 1 ∧ (runList ω l).1 w = o}
  have hDm : ∀ w o g, MeasurableSet (D w o g) := by
    intro w o g
    have e : D w o g = ⋃ l : List (Site d),
        (⋂ k : ℕ, {ω | ∀ h : k < l.length,
            th l[k] ≤ (actives ((runList ω (l.take k)).1 l[k]) : ℕ∞)}) ∩
          (⋂ x : Site d, {ω | (actives ((runList ω l).1 x) : ℕ∞) < th x}) ∩
          {_ω | ∀ x, l.count x = relHeights K g x} ∩
          {ω | (runList ω l).1 v = some 1} ∩ {ω | (runList ω l).1 w = o} := by
      ext ω
      simp only [D, LegalFor, StableFor, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_iInter, and_assoc]
    rw [e]
    refine MeasurableSet.iUnion fun l => ((((MeasurableSet.iInter fun k => ?_).inter
      (MeasurableSet.iInter fun x => hrun l x fun o => (actives o : ℕ∞) < th x)).inter
      (MeasurableSet.const _)).inter (hrun l v fun o => o = some 1)).inter
      (hrun l w fun o' => o' = o)
    by_cases h : k < l.length
    · simpa only [h, forall_true_left] using
        hrun (l.take k) l[k] fun o => th l[k] ≤ (actives o : ℕ∞)
    · simp [h]
  have hDread : ∀ w o g (ω ω' : Env d), ω.1 = ω'.1 →
      (∀ x j, j < relHeights K g x → ω.2 x j = ω'.2 x j) → ω ∈ D w o g → ω' ∈ D w o g := by
    rintro w o g ω ω' h1 h2 ⟨l, hl, hs, hc, hv1, hwo⟩
    have h := hW.2.2.2.2.2.2.2.1 d ω ω' l h1 fun x j hj => h2 x j (hc x ▸ hj)
    refine ⟨l, h.2 th hl, ?_, hc, ?_, ?_⟩
    · intro x
      rw [h.1]
      exact hs x
    · rw [h.1]
      exact hv1
    · rw [h.1]
      exact hwo
  have hDdis : ∀ w o, Pairwise (Function.onFun (AEDisjoint μ) (D w o)) := by
    intro w o g g' hg
    refine Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
    rintro ω ⟨l, hl, hs, hc, -, -⟩ ⟨m, hm, hs', hc', -, -⟩
    refine hg (funext fun x => ?_)
    have h1 := (hLA d th ω hthr l m hl hm hs').1 x
    have h2 := (hLA d th ω hthr m l hm hl hs).1 x
    have h := le_antisymm h1 h2
    rw [hc, hc'] at h
    simpa [relHeights] using h
  -- what the events `D` are in a good environment
  have hDgood : ∀ ω : Env d, Good ω → ∀ w o g, ω ∈ D w o g ↔
      (ω ∈ V ∧ final th ω w = o) ∧ ∀ x, (stabList th ω).count x = relHeights K g x := by
    intro ω hω w o g
    have hst := hW.2.1 hBS d hd K {v} ω hω
    have hvis := hW.2.2.2.2.2.1 hLA hBS d hd K ω v hω hv
    constructor
    · rintro ⟨l, hl, hs, hc, hv1, hwo⟩
      have h := hW.2.2.1 hLA d th ω hthr l hl hs
      refine ⟨⟨hvis.2 ?_, ?_⟩, fun x => (h.2 x).trans (hc x)⟩
      · rw [h.1]
        exact hv1
      · rw [h.1]
        exact hwo
    · rintro ⟨⟨hvV, hwo⟩, hc⟩
      exact ⟨_, hst.1, hst.2, hc, hvis.1 hvV, hwo⟩
  have hheights : ∀ ω : Env d, Good ω → ∀ x, (stabList th ω).count x
      = relHeights K (fun y => (stabList th ω).count y.1) x := by
    intro ω hω x
    unfold relHeights
    split_ifs with hx
    · rfl
    · exact release_count_outside (hW.2.1 hBS d hd K {v} ω hω).1 hx
  -- the instructions above the heights of the weak run are fresh
  have h1 : (V ∩ {ω | final th ω w = o} : Set (Env d)) =ᵐ[μ] ⋃ g, D w o g := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hgood] with ω hω
    simp only [Set.mem_iUnion, hDgood ω hω, exists_and_left]
    exact ⟨fun h => ⟨h, _, hheights ω hω⟩, fun h => h.1⟩
  have h2 : (V ∩ {ω | final th ω w = o}
        ∩ {ω | (fun x j => ω.2 x ((stabList th ω).count x + j)) ∈ A} : Set (Env d))
      =ᵐ[μ] ⋃ g, D w o g ∩ {ω | (fun x j => ω.2 x (relHeights K g x + j)) ∈ A} := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hgood] with ω hω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, hDgood ω hω, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hA'⟩
      refine ⟨_, ⟨h, hheights ω hω⟩, ?_⟩
      simpa only [← hheights ω hω] using hA'
    · rintro ⟨g, ⟨h, hc⟩, hA'⟩
      refine ⟨h, ?_⟩
      simpa only [hc] using hA'
  have h := release_fresh_union hFresh hd hlam hρ (fun g => relHeights K g) (D w o) A (hDm w o) hA
    (fun g ω ω' e1 e2 => ⟨hDread w o g ω ω' e1 e2,
      hDread w o g ω' ω e1.symm fun x j hj => (e2 x j hj).symm⟩) (hDdis w o)
  unfold Pr at h ⊢
  rw [measureReal_congr h1, measureReal_congr h2]
  exact h

end ArwThreshold
