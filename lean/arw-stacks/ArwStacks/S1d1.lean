/-
`S1d1`: on one cube, both properties of `LocalGood` hold with high probability. The popped
environment has the conditioned law, so the good departures follow from `S1b1` summed over the
terminal states, and the popped counts from `S1b2`. The other statements which are used are
hypotheses.
-/
import ArwStacks.S1

open MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity

namespace ArwStacks

private lemma measurable_occupation {V : Type*} [Fintype V] [DecidableEq V] {A : V → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (h : ∀ t, Measurable fun ω => net.zsol ω t) (t : V → ℤ) :
    Measurable fun ω => net.eta ω t := by
  refine Measurable.of_eval fun i => ?_
  have hb : Measurable fun p : Env A × ℤ => p.1.2 i p.2 :=
    measurable_from_prod_countable_left fun n =>
      (measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_snd)
  exact hb.comp (measurable_id.prodMk ((measurable_pi_apply i).comp (h t)))

/-- `S1d1`. -/
theorem S1d1_holds (ha : S1a) (hb1 : S1b1) (hb2 : S1b2)
    (hpop : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (ν : Measure (Bits V)),
      PopLaw (gridNet d V) ν)
    (htr : GridTransient)
    (hmeas : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), AllMeasurable (gridNet d V)) : S1d1 := by
  intro d _ hd c2 ε τ hε hτ
  obtain ⟨r1, hr1, H1⟩ := hb1 d hd 1 c2 ε (τ / 2) le_rfl hε (by positivity)
  obtain ⟨r2, _, H2⟩ := hb2 d hd 1 ε (τ / 2) le_rfl hε (by positivity)
  refine ⟨max r1 r2, le_trans hr1 (le_max_left _ _), ?_⟩
  intro r hr z0 A hA ν hν ξ m hm1 hm2 hpotA
  have hνp : IsProbabilityMeasure ν := hν.prob
  set net := gridNet d A with hnet
  set t : A → ℤ := src A ξ (m : ℤ) with ht
  set err : ℝ := ε * (r : ℝ) ^ 2 with herr
  have hr' : 1 ≤ r := le_trans hr1 (le_trans (le_max_left _ _) hr)
  have hN : r ≤ 1 * r ^ (d + 2) := by
    rw [one_mul]
    exact Nat.le_self_pow (by omega) r
  have hdm : (0 : ℝ) ≤ d * m := by positivity
  have hpot : ∀ (η : A → Bool) (i : A),
      ∑ j, greenMat d A i j * (bitReal (η j) - (t j : ℝ)) = diffPot A η ξ i + 2 * d * m := by
    intro η i
    have h3 := (ha d A).2.2 i
    have hj : ∀ j, greenMat d A i j * (bitReal (η j) - (t j : ℝ))
        = greenMat d A i j * (bitReal (η j) - bitReal (ξ j))
          + (m : ℝ) * (greenMat d A i j * (exits A j : ℝ)) := by
      intro j
      rw [ht]
      simp only [src, bitReal]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_add_distrib, ← Finset.mul_sum, h3]
    unfold diffPot pot Matrix.mulVec dotProduct
    ring
  have hdir : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have hlaw : IsProbabilityMeasure (net.law ν) := by unfold Net.law; infer_instance
  have hF : IsZeroOrProbabilityMeasure (net.lawF ν) := by unfold Net.lawF; infer_instance
  set F := net.lawF ν with hFdef
  have hetam : Measurable fun ω => net.eta ω t :=
    measurable_occupation net (hmeas d A).2.2.1 t
  have hκm : Measurable fun ω : GridEnv d A => net.kappa ω.1 :=
    (hmeas d A).2.2.2.2.2.1.comp measurable_fst
  have hpm : Measurable net.popped := (hmeas d A).2.2.2.2.2.2
  -- the law of the popped environment
  have hp := hpop d A ν hν (htr d A)
  rw [← hnet, ← hFdef] at hp
  have hκprob : IsProbabilityMeasure (Measure.map (fun ω => net.kappa ω.1) (net.law ν)) :=
    (Measure.isProbabilityMeasure_map_iff hκm.aemeasurable).2 hlaw
  have hFfin : IsFiniteMeasure F := by infer_instance
  have hpopped : Measure.map net.popped (net.law ν) = F := by
    have h1 := congrArg (Measure.map Prod.snd) hp
    rw [Measure.map_map measurable_snd (hκm.prodMk hpm), Measure.map_snd_prod, measure_univ,
      one_smul] at h1
    exact h1
  -- the departures are bad with small probability
  set bad : Set (GridEnv d A) := {ω | ¬ InvGood A ω t err} with hbad
  have hbadF : F bad ≤ ENNReal.ofReal (τ / 2) := by
    have hcover : bad ⊆ ⋃ η ∈ (Finset.univ : Finset (A → Bool)),
        {ω | net.eta ω t = η ∧ ¬ InvGood A ω t err} := by
      intro ω h
      simp only [Set.mem_iUnion]
      exact ⟨net.eta ω t, Finset.mem_univ _, rfl, h⟩
    have hone : ∀ η : A → Bool, F {ω | net.eta ω t = η ∧ ¬ InvGood A ω t err}
        ≤ ENNReal.ofReal (τ / 2) * F ((fun ω => net.eta ω t) ⁻¹' {η}) := by
      intro η
      exact H1 r r (le_trans (le_max_left _ _) hr) le_rfl hN z0 A hA ν hν t η (2 * d * m) hm1 hm2
        fun i => by
          rw [hpot]
          have := abs_le.1 (hpotA η i)
          constructor <;> linarith [this.1, this.2]
    have hsum : ∑ η : A → Bool, F ((fun ω => net.eta ω t) ⁻¹' {η}) ≤ 1 := by
      rw [sum_measure_preimage_singleton _ fun η _ => hetam (measurableSet_singleton η)]
      exact prob_le_one
    refine le_trans (measure_mono hcover) (le_trans (measure_biUnion_finset_le _ _) ?_)
    refine le_trans (Finset.sum_le_sum fun η _ => hone η) ?_
    rw [← Finset.mul_sum]
    exact le_trans (mul_le_mul_right hsum _) (mul_one _).le
  set M := toMeasurable F bad with hM
  have hbadp : net.law ν (net.popped ⁻¹' M) ≤ ENNReal.ofReal (τ / 2) := by
    rw [← Measure.map_apply hpm (measurableSet_toMeasurable _ _), hpopped]
    exact (measure_toMeasurable bad).le.trans hbadF
  -- the popped counts are large with small probability
  set S : Set (Dirs fun _ : A => Fin d × Bool) := {e | ∃ i, err < (net.kappa e i : ℝ)} with hS
  have hκbad : net.law ν (S ×ˢ Set.univ) ≤ ENNReal.ofReal (τ / 2) := by
    rw [Net.law, Measure.prod_prod, measure_univ, mul_one]
    exact H2 r r (le_trans (le_max_right _ _) hr) le_rfl hN z0 A hA
  have hsub : {ω | ¬ LocalGood A ω t err} ⊆ (S ×ˢ Set.univ) ∪ (net.popped ⁻¹' M) := by
    intro ω h
    by_cases hk : ∀ i, (net.kappa ω.1 i : ℝ) ≤ err
    · right
      exact subset_toMeasurable F bad fun hg => h ⟨hk, hg⟩
    · left
      push Not at hk
      exact ⟨hk, Set.mem_univ _⟩
  refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)
  refine le_trans (add_le_add hκbad hbadp) (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end ArwStacks
