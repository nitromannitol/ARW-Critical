import StoredChipsThreshold.InputLaw

/-!
Independent inputs with a common law of full support: after the addition of finitely many particles
the law is absolutely continuous to the old one. The number at one site is drawn again, which does
not change the law, and the sites of the addition are taken one after the other.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Heights Concentration centred)

namespace HeightStacks.Threshold

/-- Every law on the numbers is absolutely continuous to one that charges every number. -/
private theorem ac_of_full {ν μ : Measure ℕ} (hν : ∀ n, ν {n} ≠ 0) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun N _ h0 => ?_
  have hN : N = ∅ := Set.eq_empty_of_forall_notMem fun n hn =>
    hν n (measure_mono_null (Set.singleton_subset_iff.2 hn) h0)
  rw [hN, measure_empty]

private theorem measurable_put {d : ℕ} (z : Site d) :
    Measurable fun p : ℕ × (Site d → ℕ) => Function.update p.2 z p.1 := by
  refine Measurable.of_eval fun x => ?_
  by_cases h : x = z
  · subst h
    simp only [Function.update_self]
    exact measurable_fst
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply x).comp measurable_snd

/-- Drawing the number at one site again does not change the law. -/
private theorem redraw {d : ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν] (z : Site d) :
    (ν.prod (iidInput d ν)).map (fun p => Function.update p.2 z p.1) = iidInput d ν := by
  unfold iidInput
  refine Measure.eq_infinitePi (μ := fun _ : Site d => ν) fun s t ht => ?_
  have hpre : (fun p : ℕ × (Site d → ℕ) => Function.update p.2 z p.1) ⁻¹' Set.pi (↑s) t
      = (if z ∈ s then t z else Set.univ) ×ˢ Set.pi (↑(s.erase z)) t := by
    ext ⟨n, u⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · split_ifs with hz
        · simpa using h z hz
        · trivial
      · simpa [Function.update_of_ne hi.1] using h i hi.2
    · rintro ⟨h1, h2⟩ i hi
      by_cases hiz : i = z
      · subst hiz
        rw [ite_eq_left hi] at h1
        simpa using h1
      · rw [Function.update_of_ne hiz]
        exact h2 i ⟨hiz, hi⟩
  rw [Measure.map_apply (measurable_put z) (MeasurableSet.pi s.countable_toSet fun i _ => ht i),
    hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i]
  split_ifs with hz
  · exact Finset.mul_prod_erase s (fun i => ν (t i)) hz
  · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem hz]

private theorem measurable_bump {d : ℕ} (z : Site d) (k : ℕ) :
    Measurable fun t : Site d → ℕ => Function.update t z (t z + k) := by
  have h1 : Measurable fun t : Site d → ℕ => t z + k :=
    (measurable_of_countable fun n : ℕ => n + k).comp (measurable_pi_apply z)
  have h := (measurable_put z).comp (h1.prodMk measurable_id)
  exact h

/-- The addition of `k` particles at one site. -/
private theorem bump_ac {d : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν : ∀ n, ν {n} ≠ 0)
    (z : Site d) (k : ℕ) :
    ((iidInput d ν).map fun t => Function.update t z (t z + k)) ≪ iidInput d ν := by
  have hP : IsProbabilityMeasure (iidInput d ν) := by
    unfold iidInput
    infer_instance
  have hg := measurable_put z
  have hk : Measurable fun n : ℕ => n + k := measurable_of_countable _
  have hcomp : (fun t : Site d → ℕ => Function.update t z (t z + k))
        ∘ (fun p : ℕ × (Site d → ℕ) => Function.update p.2 z p.1)
      = (fun p : ℕ × (Site d → ℕ) => Function.update p.2 z p.1)
        ∘ Prod.map (fun n => n + k) id := by
    funext p
    simp
  have he : ((iidInput d ν).map fun t => Function.update t z (t z + k))
      = ((ν.map fun n => n + k).prod (iidInput d ν)).map
        fun p => Function.update p.2 z p.1 := by
    calc ((iidInput d ν).map fun t => Function.update t z (t z + k))
        = ((ν.prod (iidInput d ν)).map fun p => Function.update p.2 z p.1).map
            fun t => Function.update t z (t z + k) := by rw [redraw]
      _ = _ := by
          rw [Measure.map_map (measurable_bump z k) hg, hcomp,
            ← Measure.map_map hg (hk.prodMap measurable_id),
            ← Measure.map_prod_map _ _ hk measurable_id, Measure.map_id]
  have h := ((ac_of_full (μ := ν.map fun n => n + k) hν).prod
    (Measure.AbsolutelyContinuous.rfl (μ := iidInput d ν))).map hg
  rwa [← he, redraw] at h

private theorem measurable_plus {d : ℕ} (s : Site d → ℕ) :
    Measurable fun t : Site d → ℕ => t + s :=
  Measurable.of_eval fun x =>
    (measurable_of_countable fun n : ℕ => n + s x).comp (measurable_pi_apply x)

private theorem add_finset_ac {d : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ∀ n, ν {n} ≠ 0) (s : Site d → ℕ) (S : Finset (Site d)) :
    ((iidInput d ν).map fun t => t + fun x => if x ∈ S then s x else 0) ≪ iidInput d ν := by
  induction S using Finset.induction_on with
  | empty =>
    have h : (fun t : Site d → ℕ => t + fun x => if x ∈ (∅ : Finset (Site d)) then s x else 0)
        = id := by
      funext t x
      simp
    rw [h, Measure.map_id]
  | insert z S hz ih =>
    have h : (fun t : Site d → ℕ => t + fun x => if x ∈ insert z S then s x else 0)
        = (fun t => Function.update t z (t z + s z))
          ∘ fun t => t + fun x => if x ∈ S then s x else 0 := by
      funext t x
      by_cases hx : x = z
      · subst hx
        simp [hz]
      · simp [hx]
    rw [h, ← Measure.map_map (measurable_bump z (s z)) (measurable_plus _)]
    exact (ih.map (measurable_bump z (s z))).trans (bump_ac hν z (s z))

theorem iidInput_add_ac (d : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν : ∀ n, ν {n} ≠ 0)
    (s : Site d → ℕ) (hs : (Function.support s).Finite) :
    ((iidInput d ν).map fun t => t + s) ≪ iidInput d ν := by
  have h := add_finset_ac hν s hs.toFinset
  have he : (fun x => if x ∈ hs.toFinset then s x else 0) = s := by
    funext x
    by_cases hx : s x = 0 <;> simp [hx]
  rwa [he] at h

end HeightStacks.Threshold
