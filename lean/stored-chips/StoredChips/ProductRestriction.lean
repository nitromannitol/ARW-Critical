import StoredChips.Claims.RestrictionAndIndependence
import ArwStacks.GridRestrict
import ArwStacks.GridTranslate
import ArwStacks.RestrictIndep

/-!
Restriction and independence for independent copies of one law at the sites.
The lemmas on product measures are those of `ArwStacks/GridRestrict.lean` and
`ArwStacks/RestrictIndep.lean`.
-/

open MeasureTheory ProbabilityTheory
open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht]

/-- Forgetting the sites outside a set sends the law to the law of the restricted network. -/
theorem RestrictLaw_holds {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) : RestrictLaw Ht net := by
  intro ν hν S
  have := hν.prob
  have hb : Measurable fun (b : Bits Ht V) (i : S) => b i.1 := by fun_prop
  have he : Measurable fun (e : Dirs A) (i : S) => e i.1 := by fun_prop
  have h1 : MeasurePreserving (fun (e : Dirs A) (i : S) => e i.1) (ArwStacks.Net.dirLaw net)
      (ArwStacks.Net.dirLaw (net.restrict S)) := by
    refine ⟨he, ?_⟩
    have h := Measure.infinitePi_map_restrict
      (μ := fun i => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure) (I := S)
    exact h.trans (Measure.infinitePi_eq_pi (μ := fun i : S =>
      Measure.infinitePi fun _ : ℤ => (net.p i.1).toMeasure)).symm
  have h2 : MeasurePreserving (fun (b : Bits Ht V) (i : S) => b i.1) ν (restrictBits S ν) :=
    ⟨hb, rfl⟩
  have : IsProbabilityMeasure (restrictBits S ν) :=
    (Measure.isProbabilityMeasure_map_iff hb.aemeasurable).2 hν.prob
  have : IsProbabilityMeasure (ArwStacks.Net.dirLaw net) := by
    unfold ArwStacks.Net.dirLaw
    infer_instance
  exact h1.prod h2

variable {κ : Measure (Seq Ht)}

/-- Independent copies, read along an injection of the sites, are independent copies. -/
lemma prodLaw_comp (hκ : SiteStationary κ) {V W : Type u} (g : W → V)
    (hg : Function.Injective g) :
    Measure.map (fun (b : Bits Ht V) w => b (g w)) (prodLaw κ V) = prodLaw κ W := by
  have := hκ.prob
  exact infinitePi_comp_inj κ g hg

theorem RestrictNu_holds (hκ : SiteStationary κ) : RestrictNu κ := fun _ _ _ _ =>
  prodLaw_comp hκ _ Subtype.val_injective

theorem RestrictIndep_holds (hκ : SiteStationary κ) : RestrictIndep κ := by
  have := hκ.prob
  intro V _ _ A _ _ _ net n S hS
  let P : ∀ i, Measure ((ℤ → A i) × Seq Ht) := fun i =>
    (Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure).prod κ
  have hE : MeasurePreserving (fun (ω : Env Ht A) i => (ω.1 i, ω.2 i))
      (net.law (prodLaw κ V)) (Measure.infinitePi P) := by
    have h := Indep.pairs (fun i => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure)
      fun _ : V => κ
    unfold Net.law ArwStacks.Net.dirLaw prodLaw
    rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]
    exact h
  have hg : ∀ k, Measurable fun x : (i : S k) → (ℤ → A i.1) × Seq Ht =>
      ((fun i => (x i).1, fun i => (x i).2) : Env Ht fun i : S k => A i.1) := fun k => by fun_prop
  have h := (Indep.blocks P S hS).comp _ hg
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro T s hs
  have hm : ∀ k ∈ T, MeasurableSet
      ((fun (x : ∀ i, (ℤ → A i) × Seq Ht) =>
        ((fun i => (x i.1).1, fun i => (x i.1).2) : Env Ht fun i : S k => A i.1)) ⁻¹' s k) :=
    fun k hk => (show Measurable fun (x : ∀ i, (ℤ → A i) × Seq Ht) =>
      ((fun i => (x i.1).1, fun i => (x i.1).2) : Env Ht fun i : S k => A i.1) by fun_prop) (hs k hk)
  have e : (⋂ k ∈ T, (restrictEnv (S k) : Env Ht A → _) ⁻¹' s k)
      = (fun (ω : Env Ht A) i => (ω.1 i, ω.2 i)) ⁻¹' ⋂ k ∈ T,
        (fun (x : ∀ i, (ℤ → A i) × Seq Ht) =>
          ((fun i => (x i.1).1, fun i => (x i.1).2) : Env Ht fun i : S k => A i.1)) ⁻¹' s k := by
    simp only [Set.preimage_iInter]
    rfl
  rw [e]
  refine Eq.trans (hE.measure_preimage (Finset.measurableSet_biInter T hm).nullMeasurableSet)
    ((h T hs).trans (Finset.prod_congr rfl fun k hk => ?_))
  exact (hE.measure_preimage (hm k hk).nullMeasurableSet).symm

theorem GridRestrict_holds (hκ : SiteStationary κ) : GridRestrict κ := by
  intro d _ V A hAV S
  obtain ⟨e, he, hR, -⟩ := ArwStacks.GridRestrict_holds d V A hAV
  refine ⟨e, he, hR, ?_⟩
  rw [RestrictNu_holds hκ]
  exact prodLaw_comp hκ _ e.symm.injective

theorem GridTranslate_holds (hκ : SiteStationary κ) : GridTranslate κ := by
  intro d _ V z
  obtain ⟨e, he, hR, -⟩ := ArwStacks.GridTranslate_holds d V z
  exact ⟨e, he, hR, prodLaw_comp hκ _ e.symm.injective⟩

end HeightStacks
