/-
`reach` is `Q(E)`: the bridge gives the probability that no site of `E'` is reached, and
inclusion-exclusion over `E' ⊆ E` gives the probability that every site of `E` is reached.

Text: line 179.
-/
import LongRange.StageBReleaseModel
import LongRange.Model.MeasurablePiece
import LongRange.Model.TorusDominatePiece

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

/-- The torus model is a probability space when the step weights add up to `1`. -/
private lemma prob_of_sum (d N : ℕ) [NeZero N] {lam α r p : ℝ} (hlam : 0 < lam) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hsum : (∑ x : Torus d N, torusStep α x) = 1) :
    IsProbabilityMeasure (torusLaw d N lam α r p) := by
  have w : ∀ y : Torus d N, 0 ≤ torusWeight α y := fun y => by
    unfold torusWeight weight
    split
    exacts [le_rfl, Real.rpow_nonneg (Real.sqrt_nonneg _) _]
  have h0 : ∀ x : Torus d N, 0 ≤ torusStep α x := fun x =>
    mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun y _ => w y)) (w x)
  have : IsProbabilityMeasure (torusStepLaw d N α) := by
    refine ⟨?_⟩
    rw [torusStepLaw, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => h0 x, hsum, ENNReal.ofReal_one]
  have : IsProbabilityMeasure (sleepLaw (torusStepLaw d N α) lam) :=
    TorusDominate.sleepLaw_prob _ .of_discrete hlam
  have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob hr0 hr1
  have : IsProbabilityMeasure (coin p) := Short.MarkLaws.coin_prob hp0 hp1
  unfold torusLaw keepLaw
  infer_instance

/-- That a site of the torus is reached is an event. -/
private lemma measurableSet_reached (d N : ℕ) [NeZero N] (β : Torus d N → ℕ) (v : Torus d N) :
    MeasurableSet {ω : TorusEnv d N |
      v ∈ visitedSites (fun _ => 1) (torusMoves ω) (initConf β ω.1)} := by
  have moves : ∀ (x : Torus d N) j m, MeasurableSet {ω : TorusEnv d N | torusMoves ω x j = m} := by
    intro x j m
    have f : Measurable fun ω : TorusEnv d N => (ω.2.2 x j, ω.2.1 x j) := by fun_prop
    exact f (MeasurableSet.of_discrete (s := {q : Bool × TorusInstr d N |
      (if q.1 then q.2.map fun y => some (x + y)
        else (q.2.map fun y => some (x + y)).map fun _ => none) = m}))
  have conf : ∀ (x : Torus d N) o,
      MeasurableSet {ω : TorusEnv d N | initConf β ω.1 x = o} := by
    intro x o
    have f : Measurable fun ω : TorusEnv d N => ω.1 x := by fun_prop
    exact f (MeasurableSet.of_discrete (s := {b : Bool |
      (if β x = 0 then (if b then none else some 0)
        else some (β x + if b then 1 else 0)) = o}))
  exact (((_root_.ArwLongrange.MeasurablePiece_holds.1 (Torus d N) (TorusEnv d N) torusMoves
    (fun ω => initConf β ω.1) moves conf (fun _ => 1)).1 v).2)

theorem ReachPiece_holds : ReachPiece := by
  intro hB d N _ lam α r p hlam hr0 hr1 hp0 hp1 hsum β E
  have := prob_of_sum d N hlam hr0 hr1 hp0 hp1.le hsum
  set A : Torus d N → Set (TorusEnv d N) := fun v =>
    {ω | v ∈ visitedSites (fun _ => 1) (torusMoves ω) (initConf β ω.1)} with hA
  have hm : ∀ v, MeasurableSet (A v) := measurableSet_reached d N β
  set none' : Finset (Torus d N) → Set (TorusEnv d N) := fun E' => {ω | ∀ v ∈ E', ω ∉ A v}
    with hnone
  have mnone : ∀ E', MeasurableSet (none' E') := fun E' => by
    have e : none' E' = ⋂ v ∈ E', (A v)ᶜ := by
      ext ω
      simp [hnone]
    rw [e]
    exact MeasurableSet.biInter E'.countable_toSet fun v _ => (hm v).compl
  have mall : MeasurableSet {ω | ∀ v ∈ E, ω ∈ A v} := by
    have e : {ω | ∀ v ∈ E, ω ∈ A v} = ⋂ v ∈ E, A v := by
      ext ω
      simp
    rw [e]
    exact MeasurableSet.biInter E.countable_toSet fun v _ => hm v
  have h1 : ∀ E' : Finset (Torus d N),
      pmean (torusChain d N α p lam) r β (fun _ => 1) (Finset.univ \ E') (noneActive E')
        = (torusLaw d N lam α r p).real (none' E') := fun E' =>
    (((hB d N lam α r p hlam hr0 hr1 hp0 hp1 hsum) β).1 E').symm
  have key : ∀ ω, Set.indicator {ω | ∀ v ∈ E, ω ∈ A v} (1 : TorusEnv d N → ℝ) ω
      = ∑ E' ∈ E.powerset, (-1 : ℝ) ^ E'.card * Set.indicator (none' E') 1 ω := by
    intro ω
    classical
    have e1 : ∀ v, (if ω ∈ A v then (1 : ℝ) else 0)
        = -(if ω ∉ A v then (1 : ℝ) else 0) + 1 := fun v => by
      by_cases h : ω ∈ A v <;> simp [h]
    calc Set.indicator {ω | ∀ v ∈ E, ω ∈ A v} (1 : TorusEnv d N → ℝ) ω
        = ∏ v ∈ E, (if ω ∈ A v then (1 : ℝ) else 0) := by
          rw [Finset.prod_boole]
          by_cases h : ∀ v ∈ E, ω ∈ A v
          · rw [Set.indicator_of_mem (s := {ω | ∀ v ∈ E, ω ∈ A v}) h, ite_eq_left h]
            rfl
          · rw [Set.indicator_of_notMem (s := {ω | ∀ v ∈ E, ω ∈ A v}) h, ite_eq_right h]
      _ = ∑ E' ∈ E.powerset, ∏ v ∈ E', -(if ω ∉ A v then (1 : ℝ) else 0) := by
          rw [Finset.prod_congr rfl fun v _ => e1 v, Finset.prod_add]
          simp
      _ = _ := by
          refine Finset.sum_congr rfl fun E' _ => ?_
          rw [Finset.prod_neg, Finset.prod_boole]
          congr 1
          by_cases h : ∀ v ∈ E', ω ∉ A v
          · rw [Set.indicator_of_mem (s := none' E') h, ite_eq_left h]
            rfl
          · rw [Set.indicator_of_notMem (s := none' E') h, ite_eq_right h]
  change _ = (torusLaw d N lam α r p).real {ω | ∀ v ∈ E, ω ∈ A v}
  unfold reach
  simp only [h1]
  rw [← integral_indicator_one mall]
  simp only [key]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun E' _ => ?_
    rw [integral_const_mul, integral_indicator_one (mnone E')]
  · exact fun E' _ => ((integrable_const 1).indicator (mnone E')).const_mul _

end Release
end StageB
end ArwLongrange
