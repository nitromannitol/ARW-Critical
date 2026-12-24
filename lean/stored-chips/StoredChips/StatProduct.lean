import StoredChips.Network
import ArwStacks.StatProduct
import StoredChips.LeastSolutions
import StoredChips.ProductRestriction
import StoredChips.Claims.RestrictionAndIndependence
import StoredChips.AllMeasurable

/-
Taken from `lean/arw-stacks/ArwStacks/StatProduct.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
If no letter leads from a set of sites to its complement or back, the terminal law is the product of
the terminal laws of the two restrictions.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

namespace Product

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- On a closed set the terminal occupation is that of the restriction. -/
lemma eta_restrict [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] {S : Finset V} (hS : ArwStacks.Product.Closed net S) (ω : Env Ht A) (t : V → ℤ)
    (h : ∃ z, IsLeast {z | net.Super ω t z} z) :
    (net.restrict S).eta (restrictEnv S ω) (fun i => t i.1) = fun i => net.eta ω t i.1 := by
  have hz : IsLeast {z | net.Super ω t z} (net.zsol ω t) := by
    unfold Net.zsol least
    rw [dite_eq_left h]
    exact h.choose_spec
  have hr := LeastRestrict_holds net S ω t _ hz
  have h0 : (fun j : S => t j.1 + ∑ i ∈ Sᶜ,
      count (ω.1 i) {a | net.head i a = some j.1} (dep ω.2 (net.zsol ω t) i))
      = fun j : S => t j.1 := by
    funext j
    rw [Finset.sum_eq_zero, add_zero]
    intro i hi
    have hi' : {a : A i | net.head i a = some j.1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun a ha => Finset.mem_compl.1 hi ((hS _ _ _ ha).2 j.2)
    simp [hi', count]
  rw [h0] at hr
  have hzS : (net.restrict S).zsol (restrictEnv S ω) (fun i => t i.1)
      = fun i : S => net.zsol ω t i.1 := by
    have hex : ∃ z, IsLeast {z | (net.restrict S).Super (restrictEnv S ω) (fun i => t i.1) z} z :=
      ⟨_, hr⟩
    unfold Net.zsol least
    rw [dite_eq_left hex]
    exact hex.choose_spec.unique hr
  funext i
  unfold Net.eta
  rw [hzS]
  rfl

end Product

open HeightStacks.Product

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

private lemma measurable_eta (net : Net V A) (t : V → ℤ) :
    Measurable fun ω : Env Ht A => net.eta ω t := by
  refine Measurable.of_eval fun i => ?_
  have hz : Measurable fun ω : Env Ht A => net.zsol ω t i :=
    (measurable_pi_apply i).comp ((AllMeasurable_holds (Ht := Ht) (net := net)).2.2.1 t)
  have hb : Measurable fun ω : Env Ht A => (ω.2 i).val :=
    (comap_measurable Seq.val).comp ((measurable_pi_apply i).comp measurable_snd)
  have he : Measurable fun p : (ℤ → Ht) × ℤ => p.1 p.2 :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  exact he.comp (hb.prodMk hz)

theorem StatProduct_holds {κ : Measure (Seq Ht)} (hκ : SiteStationary κ)
    (hst : ∀ (V : Type) [Fintype V] [DecidableEq V], Stationary (prodLaw κ V)) :
    StatProduct κ := by
  intro V _ _ A _ _ _ net htr S hS
  have hstat := hst V
  have hind := RestrictIndep_holds hκ V A net 2
  rw [← RestrictNu_holds hκ V S, ← RestrictNu_holds hκ V Sᶜ]
  generalize prodLaw κ V = ν at *
  have := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by
    unfold Net.dirLaw
    infer_instance
  have : IsProbabilityMeasure (net.law ν) := by
    unfold Net.law
    infer_instance
  have hR : ∀ T : Finset V, MeasurePreserving (restrictEnv T : Env Ht A → _) (net.law ν)
      ((net.restrict T).law (restrictBits T ν)) :=
    fun T => RestrictLaw_holds net ν hstat T
  have hfin : ∀ T : Finset V, IsProbabilityMeasure ((net.restrict T).law (restrictBits T ν)) :=
    fun T => by
      rw [← (hR T).map_eq]
      exact (Measure.isProbabilityMeasure_map_iff (hR T).measurable.aemeasurable).2 inferInstance
  have := hfin S
  have := hfin Sᶜ
  -- the two blocks of stacks are independent
  set g : Env Ht A → Env Ht (fun i : S => A i.1) × Env Ht (fun i : ↥(Sᶜ) => A i.1) :=
    fun ω => (restrictEnv S ω, restrictEnv Sᶜ ω) with hgdef
  have hg : Measurable g := (hR S).measurable.prodMk (hR Sᶜ).measurable
  have hlaw : Measure.map g (net.law ν)
      = ((net.restrict S).law (restrictBits S ν)).prod
          ((net.restrict Sᶜ).law (restrictBits Sᶜ ν)) := by
    have hdisj : Pairwise fun k l : Fin 2 => Disjoint (![S, Sᶜ] k) (![S, Sᶜ] l) := by
      intro k l hkl
      fin_cases k <;> fin_cases l
      exacts [absurd rfl hkl, disjoint_compl_right, disjoint_compl_left, absurd rfl hkl]
    have h := (hind ![S, Sᶜ] hdisj).indepFun
      (show (0 : Fin 2) ≠ 1 by decide)
    have h' : IndepFun (restrictEnv S : Env Ht A → _) (restrictEnv Sᶜ : Env Ht A → _) (net.law ν) := h
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hR S).measurable.aemeasurable
      (hR Sᶜ).measurable.aemeasurable).1 h', (hR S).map_eq, (hR Sᶜ).map_eq]
  -- the conditioning splits
  have hF : (net.Fev (Ht := Ht)) = g ⁻¹' ((net.restrict S).Fev ×ˢ (net.restrict Sᶜ).Fev) := by
    ext ω
    exact ArwStacks.Product.acyclic_iff net hS fun i => ω.1 i 0
  have hFm : ∀ T : Finset V, MeasurableSet ((net.restrict T).Fev (Ht := Ht)) :=
    fun T => (AllMeasurable_holds (net := net.restrict T)).1
  have hlawF : Measure.map g (net.lawF ν)
      = ((net.restrict S).lawF (restrictBits S ν)).prod
          ((net.restrict Sᶜ).lawF (restrictBits Sᶜ ν)) := by
    unfold Net.lawF
    rw [hF, ArwStacks.Product.cond_map _ hg ((hFm S).prod (hFm Sᶜ)), hlaw, ArwStacks.Product.cond_prod]
  -- the terminal occupations split
  have hae : ∀ᵐ ω ∂net.lawF ν,
      (fun x : V → Ht => (fun i : S => x i.1, fun i : ↥(Sᶜ) => x i.1)) (net.eta ω 1)
        = Prod.map (fun ω => (net.restrict S).eta ω 1) (fun ω => (net.restrict Sᶜ).eta ω 1)
            (g ω) := by
    have h := LeastExists_holds net ν hstat htr
    unfold Net.lawF
    filter_upwards [cond_absolutelyContinuous.ae_le h] with ω hω
    exact Prod.ext (eta_restrict net hS ω 1 (hω 1).1).symm
      (eta_restrict net (ArwStacks.Product.closed_compl net hS) ω 1 (hω 1).1).symm
  have hsplit : Measurable fun x : V → Ht => (fun i : S => x i.1, fun i : ↥(Sᶜ) => x i.1) :=
    measurable_of_countable _
  unfold Net.stat
  have hsf : ∀ T : Finset V, IsFiniteMeasure ((net.restrict T).lawF (restrictBits T ν)) := by
    intro T
    have := hfin T
    unfold Net.lawF
    infer_instance
  have := hsf S
  have := hsf Sᶜ
  rw [Measure.map_map hsplit (measurable_eta net 1),
    Measure.map_prod_map _ _ (measurable_eta _ 1) (measurable_eta _ 1), ← hlawF,
    Measure.map_map ((measurable_eta _ 1).prodMap (measurable_eta _ 1)) hg]
  exact Measure.map_congr hae

end HeightStacks
