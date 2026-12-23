/-
If no letter leads from a set of sites to its complement or back, the terminal law is the product of
the terminal laws of the two restrictions.
-/
import ArwStacks.LeastExists
import ArwStacks.LeastRestrict
import ArwStacks.RestrictIndep
import ArwStacks.RestrictLaw
import ArwStacks.BitLawsStationary
import ArwStacks.AllMeasurable

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace ArwStacks

universe u v

namespace Product

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-- No letter leads from `S` to its complement or back. -/
def Closed (S : Finset V) : Prop := ∀ i a j, net.head i a = some j → (i ∈ S ↔ j ∈ S)

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

lemma closed_compl {S : Finset V} (h : Closed net S) : Closed net Sᶜ := by
  intro i a j hj
  simp only [Finset.mem_compl, h i a j hj]

omit [Fintype V] in
lemma restrict_head (S : Finset V) (i j : S) (a : A i.1) :
    (net.restrict S).head i a = some j ↔ net.head i.1 a = some j.1 := by
  change (net.head i.1 a).bind (fun k => if h : k ∈ S then some (⟨k, h⟩ : S) else none) = some j ↔ _
  constructor
  · intro e
    obtain ⟨k, hk, hkj⟩ := Option.bind_eq_some_iff.1 e
    by_cases hks : k ∈ S
    · rw [dite_eq_left hks, Option.some_inj] at hkj
      rw [hk, ← hkj]
    · rw [dite_eq_right hks] at hkj
      exact absurd hkj (by simp)
  · intro e
    rw [e, Option.bind_some, dite_eq_left j.2]

/-- The letters have no cycle on the whole set if they have none on the restriction. -/
lemma acyclic_restrict (S : Finset V) {a : ∀ i, A i} (h : net.Acyclic a) :
    (net.restrict S).Acyclic fun i => a i.1 := by
  intro C hC
  obtain ⟨i, hi, hnot⟩ := h (C.map (Function.Embedding.subtype _)) (hC.map)
  obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hi
  refine ⟨i', hi', fun j hj e => ?_⟩
  exact hnot j.1 (Finset.mem_map_of_mem _ hj) ((restrict_head net S i' j _).1 e)

/-- A nonempty set which meets a closed set has a site whose letter leaves it. -/
lemma leaves_of_meets {S : Finset V} (hS : Closed net S) {a : ∀ i, A i}
    (h : (net.restrict S).Acyclic fun i => a i.1) (C : Finset V) (hC : ∃ i ∈ C, i ∈ S) :
    ∃ i ∈ C, ∀ j ∈ C, net.head i (a i) ≠ some j := by
  obtain ⟨i0, hi0, hi0S⟩ := hC
  obtain ⟨i, hi, hnot⟩ := h (C.subtype (· ∈ S)) ⟨⟨i0, hi0S⟩, Finset.mem_subtype.2 hi0⟩
  refine ⟨i.1, Finset.mem_subtype.1 hi, fun j hj e => ?_⟩
  have hjS : j ∈ S := (hS _ _ _ e).1 i.2
  exact hnot ⟨j, hjS⟩ (Finset.mem_subtype.2 hj) ((restrict_head net S i ⟨j, hjS⟩ _).2 e)

lemma acyclic_iff {S : Finset V} (hS : Closed net S) (a : ∀ i, A i) :
    net.Acyclic a ↔ ((net.restrict S).Acyclic fun i => a i.1)
      ∧ (net.restrict Sᶜ).Acyclic fun i => a i.1 := by
  refine ⟨fun h => ⟨acyclic_restrict net S h, acyclic_restrict net Sᶜ h⟩, fun h C hC => ?_⟩
  by_cases hm : ∃ i ∈ C, i ∈ S
  · exact leaves_of_meets net hS h.1 C hm
  · obtain ⟨i, hi⟩ := hC
    exact leaves_of_meets net (closed_compl net hS) h.2 C
      ⟨i, hi, Finset.mem_compl.2 fun hiS => hm ⟨i, hi, hiS⟩⟩

/-- On a closed set the terminal occupation is that of the restriction. -/
lemma eta_restrict [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] {S : Finset V} (hS : Closed net S) (ω : Env A) (t : V → ℤ)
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

/-- Conditioning a product on a product event. -/
lemma cond_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ρ : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ρ] (s : Set α) (t : Set β) :
    (μ.prod ρ)[|s ×ˢ t] = (μ[|s]).prod (ρ[|t]) := by
  unfold ProbabilityTheory.cond
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict,
    Measure.prod_prod, ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inl (measure_ne_top _ _))]

lemma cond_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) {g : α → β}
    (hg : Measurable g) {s : Set β} (hs : MeasurableSet s) :
    Measure.map g (μ[|g ⁻¹' s]) = (Measure.map g μ)[|s] := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul, Measure.map_apply hg hs, Measure.restrict_map hg hs]
  exact hg.aemeasurable

end Product

open Product

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

private lemma measurable_eta (net : Net V A) (t : V → ℤ) : Measurable fun ω => net.eta ω t := by
  refine Measurable.of_eval fun i => ?_
  have hz : Measurable fun ω => net.zsol ω t i :=
    (measurable_pi_apply i).comp ((AllMeasurable_holds (net := net)).2.2.1 t)
  have hb : Measurable fun ω : Env A => ω.2 i := (measurable_pi_apply i).comp measurable_snd
  have he : Measurable fun p : (ℤ → Bool) × ℤ => p.1 p.2 :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  exact he.comp (hb.prodMk hz)

theorem StatProduct_holds : StatProduct.{u, v} := by
  intro V _ _ A _ _ _ net htr S hS ν hν
  have hstat : Stationary ν := by
    have h := BitLawsStationary_holds V
    rcases hν with ⟨s, rfl⟩ | rfl
    exacts [h.1 s, h.2]
  have := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by
    unfold Net.dirLaw
    infer_instance
  have : IsProbabilityMeasure (net.law ν) := by
    unfold Net.law
    infer_instance
  have hR : ∀ T : Finset V, MeasurePreserving (restrictEnv T : Env A → _) (net.law ν)
      ((net.restrict T).law (restrictBits T ν)) :=
    fun T => RestrictLaw_holds net ν hstat T
  have hfin : ∀ T : Finset V, IsProbabilityMeasure ((net.restrict T).law (restrictBits T ν)) :=
    fun T => by
      rw [← (hR T).map_eq]
      exact (Measure.isProbabilityMeasure_map_iff (hR T).measurable.aemeasurable).2 inferInstance
  have := hfin S
  have := hfin Sᶜ
  -- the two blocks of stacks are independent
  set g : Env A → Env (fun i : S => A i.1) × Env (fun i : ↥(Sᶜ) => A i.1) :=
    fun ω => (restrictEnv S ω, restrictEnv Sᶜ ω) with hgdef
  have hg : Measurable g := (hR S).measurable.prodMk (hR Sᶜ).measurable
  have hlaw : Measure.map g (net.law ν)
      = ((net.restrict S).law (restrictBits S ν)).prod
          ((net.restrict Sᶜ).law (restrictBits Sᶜ ν)) := by
    have hdisj : Pairwise fun k l : Fin 2 => Disjoint (![S, Sᶜ] k) (![S, Sᶜ] l) := by
      intro k l hkl
      fin_cases k <;> fin_cases l
      exacts [absurd rfl hkl, disjoint_compl_right, disjoint_compl_left, absurd rfl hkl]
    have h := (RestrictIndep_holds net ν hν 2 ![S, Sᶜ] hdisj).indepFun
      (show (0 : Fin 2) ≠ 1 by decide)
    have h' : IndepFun (restrictEnv S : Env A → _) (restrictEnv Sᶜ : Env A → _) (net.law ν) := h
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hR S).measurable.aemeasurable
      (hR Sᶜ).measurable.aemeasurable).1 h', (hR S).map_eq, (hR Sᶜ).map_eq]
  -- the conditioning splits
  have hF : net.Fev = g ⁻¹' ((net.restrict S).Fev ×ˢ (net.restrict Sᶜ).Fev) := by
    ext ω
    exact acyclic_iff net hS fun i => ω.1 i 0
  have hFm : ∀ T : Finset V, MeasurableSet (net.restrict T).Fev :=
    fun T => (AllMeasurable_holds (net := net.restrict T)).1
  have hlawF : Measure.map g (net.lawF ν)
      = ((net.restrict S).lawF (restrictBits S ν)).prod
          ((net.restrict Sᶜ).lawF (restrictBits Sᶜ ν)) := by
    unfold Net.lawF
    rw [hF, cond_map _ hg ((hFm S).prod (hFm Sᶜ)), hlaw, cond_prod]
  -- the terminal occupations split
  have hae : ∀ᵐ ω ∂net.lawF ν,
      (fun x : V → Bool => (fun i : S => x i.1, fun i : ↥(Sᶜ) => x i.1)) (net.eta ω 1)
        = Prod.map (fun ω => (net.restrict S).eta ω 1) (fun ω => (net.restrict Sᶜ).eta ω 1)
            (g ω) := by
    have h := LeastExists_holds net ν hstat htr
    unfold Net.lawF
    filter_upwards [cond_absolutelyContinuous.ae_le h] with ω hω
    exact Prod.ext (eta_restrict net hS ω 1 (hω 1).1).symm
      (eta_restrict net (closed_compl net hS) ω 1 (hω 1).1).symm
  have hsplit : Measurable fun x : V → Bool => (fun i : S => x i.1, fun i : ↥(Sᶜ) => x i.1) :=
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

end ArwStacks
