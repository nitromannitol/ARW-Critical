import StoredChips.Network
import ArwStacks.S1c2
import StoredChips.S1
import StoredChips.Claims.RestrictionAndIndependence

/-
Taken from `lean/arw-stacks/ArwStacks/S1c2.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
Restriction of the walk on a finite set of sites to a subset: the law of the restricted network is the law of the
walk on the subset, and disjoint subsets give independent data.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwMonotonicity ArwDensity

open ArwStacks

namespace HeightStacks

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

namespace Restriction

open ArwStacks.Restriction (sub equiv piCongrLeft_const inj)

variable {d : ℕ} {V A : Finset (Site d)} (h : A ⊆ V)

/-- Forget the sites of `V` outside `A`, on the bits alone. -/
def resBits (b : Bits Ht V) : Bits Ht A := fun a => b ⟨a.1, h a.2⟩

lemma measurable_resBits : Measurable (resBits (Ht := Ht) h) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

lemma bits_marginal (κ : Measure (Seq Ht)) (hκ : SiteStationary κ)
    (ν : ∀ V : Finset (Site d), Measure (Bits Ht V)) (hν : BitFamily κ ν) :
    (ν V).map (resBits h) = ν A := by
  have := hκ.prob
  rw [hν V, hν A]
  unfold prodLaw
  exact Measure.map_infinitePi_infinitePi_of_inj (inj h)

variable [NeZero d]

/-- The relabelling of the sites of the restricted network. -/
def relab (ω : Env Ht fun _ : sub A V => Fin d × Bool) : GridEnv Ht d A :=
  (fun a => ω.1 ((equiv h).symm a), fun a => ω.2 ((equiv h).symm a))

omit [NeZero d] in
lemma resEnv_eq (ω : GridEnv Ht d V) : resEnv h ω = relab h (restrictEnv (sub A V) ω) := rfl

omit [NeZero d] in
lemma measurable_resEnv : Measurable (resEnv h : GridEnv Ht d V → GridEnv Ht d A) :=
  (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)

lemma map_law (κ : Measure (Seq Ht)) (hκ : SiteStationary κ)
    (hLaw : ∀ (W : Type) [Fintype W] [DecidableEq W] (B : W → Type)
      [∀ i, Fintype (B i)] [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableSingletonClass (B i)]
      (net : Net W B), RestrictLaw Ht net)
    (hStat : ∀ (W : Type) [Fintype W] [DecidableEq W], Stationary (prodLaw κ W))
    (ν : ∀ V : Finset (Site d), Measure (Bits Ht V)) (hν : BitFamily κ ν) :
    MeasurePreserving (resEnv h) ((gridNet d V).law (ν V)) ((gridNet d A).law (ν A)) := by
  have hst : Stationary (ν V) := by
    rw [hν V]
    exact hStat V
  have h1 := hLaw V (fun _ => Fin d × Bool) (gridNet d V) (ν V) hst (sub A V)
  have hbits : Measurable fun (b : Bits Ht (sub A V)) (a : A) => b ((equiv h).symm a) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have h2 : MeasurePreserving (relab h)
      (((gridNet d V).restrict (sub A V)).law (restrictBits (sub A V) (ν V)))
      ((gridNet d A).law (ν A)) := by
    have hdir : MeasurePreserving
        (fun (e : sub A V → ℤ → Fin d × Bool) (a : A) => e ((equiv h).symm a))
        ((gridNet d V).restrict (sub A V)).dirLaw (gridNet d A).dirLaw := by
      refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _, ?_⟩
      rw [← piCongrLeft_const (γ := ℤ → Fin d × Bool) (equiv h)]
      exact Measure.infinitePi_map_piCongrLeft
        (μ := fun _ : A => Measure.infinitePi fun _ : ℤ =>
          (PMF.uniformOfFintype (Fin d × Bool)).toMeasure) (equiv h)
    have hb : MeasurePreserving (fun (b : Bits Ht (sub A V)) (a : A) => b ((equiv h).symm a))
        (restrictBits (sub A V) (ν V)) (ν A) := by
      refine ⟨hbits, ?_⟩
      unfold restrictBits
      rw [Measure.map_map hbits (Measurable.of_eval fun _ => measurable_pi_apply _)]
      exact bits_marginal h κ hκ ν hν
    have : IsProbabilityMeasure (ν V) := hst.prob
    have : IsProbabilityMeasure (restrictBits (sub A V) (ν V)) :=
      (Measure.isProbabilityMeasure_map_iff
        (Measurable.of_eval fun _ => measurable_pi_apply _).aemeasurable).2 hst.prob
    have : IsProbabilityMeasure ((gridNet d V).restrict (sub A V)).dirLaw := by
      unfold Net.dirLaw; infer_instance
    exact hdir.prod hb
  exact h2.comp h1

omit [NeZero d] in
lemma measurable_relab : Measurable (relab h : (Env Ht fun _ : sub A V => Fin d × Bool) → _) :=
  (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)

lemma law_inter (κ : Measure (Seq Ht)) (hκ : SiteStationary κ)
    (hIndep : ∀ κ : Measure (Seq Ht), SiteStationary κ → RestrictIndep κ)
    (ν : ∀ V : Finset (Site d), Measure (Bits Ht V)) (hν : BitFamily κ ν)
    {n : ℕ} (B : Fin n → Finset (Site d)) (hB : ∀ k, B k ⊆ V)
    (hS : Pairwise fun k l => Disjoint (sub (B k) V) (sub (B l) V))
    (F : ∀ k, Set (GridEnv Ht d (B k))) (hF : ∀ k, MeasurableSet (F k)) :
    (gridNet d V).law (ν V) (⋂ k ∈ (Finset.univ : Finset (Fin n)), resEnv (hB k) ⁻¹' F k)
      = ∏ k, (gridNet d V).law (ν V) (resEnv (hB k) ⁻¹' F k) := by
  rw [hν V]
  have hind := hIndep κ hκ V (fun _ => Fin d × Bool) (gridNet d V) n (fun k => sub (B k) V) hS
  exact hind.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun k => relab (hB k) ⁻¹' F k) fun k _ => measurable_relab (hB k) (hF k)

end Restriction

open ArwStacks.Restriction (sub equiv) in
open HeightStacks.Restriction in
theorem S1c2_holds
    (hLaw : ∀ (W : Type) [Fintype W] [DecidableEq W] (B : W → Type)
      [∀ i, Fintype (B i)] [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableSingletonClass (B i)]
      (net : Net W B), RestrictLaw Ht net)
    (hIndep : ∀ κ : Measure (Seq Ht), SiteStationary κ → RestrictIndep κ)
    (hStat : ∀ κ : Measure (Seq Ht), SiteStationary κ →
      ∀ (W : Type) [Fintype W] [DecidableEq W], Stationary (prodLaw κ W)) : S1c2 Ht := by
  intro κ hκ d _ ν hν V
  refine ⟨fun A h => map_law h κ hκ hLaw (hStat κ hκ) ν hν, fun Z A h hdisj F hF => ?_⟩
  set e := Z.equivFin with he
  let S : Fin Z.card → Finset V := fun k => sub (A (e.symm k).1) V
  have hS : Pairwise fun k l => Disjoint (S k) (S l) := by
    intro k l hkl
    have hne : ((e.symm k).1 : Site d) ≠ (e.symm l).1 := fun hh =>
      hkl (e.symm.injective (Subtype.ext hh))
    have := hdisj (e.symm k).2 (e.symm l).2 hne
    rw [Finset.disjoint_left]
    intro i hik hil
    exact Finset.disjoint_left.1 this (Finset.mem_filter.1 hik).2 (Finset.mem_filter.1 hil).2
  have hsub : ∀ k : Fin Z.card, A (e.symm k).1 ⊆ V := fun k => h _ (e.symm k).2
  have hprod := law_inter κ hκ hIndep ν hν _ hsub hS (fun k => F (e.symm k).1) fun k => hF _
  have hset : (⋂ z, ⋂ hz : z ∈ Z, resEnv (h z hz) ⁻¹' F z)
      = ⋂ k ∈ (Finset.univ : Finset (Fin Z.card)),
          resEnv (hsub k) ⁻¹' F (e.symm k).1 := by
    have h1 : (⋂ z, ⋂ hz : z ∈ Z, resEnv (h z hz) ⁻¹' F z)
        = ⋂ w : Z, resEnv (h w.1 w.2) ⁻¹' F w.1 :=
      (Set.iInter_subtype (fun z => z ∈ Z) fun w => resEnv (h w.1 w.2) ⁻¹' F w.1).symm
    rw [h1, ← e.symm.surjective.iInter_comp]
    simp only [Finset.mem_univ, Set.iInter_true] <;> rfl
  rw [hset, hprod, ← Finset.prod_coe_sort Z]
  refine Fintype.prod_equiv e.symm _ _ fun k => ?_
  exact (map_law (hsub k) κ hκ hLaw (hStat κ hκ) ν hν).measure_preimage (hF _).nullMeasurableSet

end HeightStacks
