/-
The data on disjoint sets of sites are independent under the two product bit laws.
-/
import ArwStacks.Statements
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArwStacks

universe u v

namespace Indep

/-- Under a product law, the blocks of coordinates on disjoint finite sets are independent. -/
theorem blocks {ι κ : Type*} [Fintype κ] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)] (S : κ → Finset ι)
    (hS : Pairwise fun k l => Disjoint (S k) (S l)) :
    iIndepFun (fun k (x : ∀ i, X i) (i : S k) => x i.1) (Measure.infinitePi P) := by
  have hf : Function.Injective fun p : (k : κ) × S k => p.2.1 := by
    rintro ⟨k, i, hi⟩ ⟨l, j, hj⟩ (h : i = j)
    subst h
    have : k = l := by
      by_contra hkl
      exact Finset.disjoint_left.1 (hS hkl) hi hj
    subst this
    rfl
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (fun k => by fun_prop)).2 ?_
  have hb : ∀ k, (Measure.infinitePi P).map (fun x (i : S k) => x i.1)
      = Measure.infinitePi fun i : S k => P i.1 := fun k =>
    Measure.map_infinitePi_infinitePi_of_inj (f := fun i : S k => i.1) Subtype.val_injective
  simp only [hb]
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := P) hf
  have h2 := Measure.infinitePi_map_piCurry (ι := κ) (κ := fun k => S k)
    (X := fun _ i => X i.1) (μ := fun _ i => P i.1)
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- A pair of product laws is the product law of the pairs, over a finite set of sites. -/
theorem pairs {ι : Type*} [Fintype ι] {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (X i)) (ρ : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ρ i)] :
    MeasurePreserving (fun (ω : (∀ i, X i) × (∀ i, Y i)) i => (ω.1 i, ω.2 i))
      ((Measure.pi μ).prod (Measure.pi ρ)) (Measure.pi fun i => (μ i).prod (ρ i)) := by
  have hf : Measurable fun (ω : (∀ i, X i) × (∀ i, Y i)) i => (ω.1 i, ω.2 i) := by fun_prop
  refine ⟨hf, (Measure.pi_eq_generateFrom (fun i => generateFrom_prod)
    (fun i => isPiSystem_prod)
    (fun i => (μ i).toFiniteSpanningSetsIn.prod (ρ i).toFiniteSpanningSetsIn)
    fun s hs => ?_).symm⟩
  choose a ha b hb hab using hs
  have h : (fun (ω : (∀ i, X i) × (∀ i, Y i)) i => (ω.1 i, ω.2 i)) ⁻¹' Set.univ.pi s
      = Set.univ.pi a ×ˢ Set.univ.pi b := by
    ext ω
    simp [← hab, Set.mem_pi, forall_and]
  rw [Measure.map_apply hf (.univ_pi fun i => hab i ▸ (ha i).prod (hb i)), h,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← hab, Measure.prod_prod]

end Indep

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

omit [DecidableEq V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
theorem RestrictIndep_holds : RestrictIndep (V := V) (A := A) := by
  intro net ν hν n S hS
  obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ : V → Measure (ℤ → Bool), (∀ i, IsProbabilityMeasure (ρ i)) ∧
      ν = Measure.infinitePi ρ := by
    rcases hν with ⟨s, rfl⟩ | rfl
    · exact ⟨_, fun i => inferInstance, rfl⟩
    · have hf : Measurable fun (h : Bool) (k : ℤ) => xor h (decide (Odd k)) :=
        measurable_of_countable _
      exact ⟨fun _ => (coin (1 / 2)).toMeasure.map fun h (k : ℤ) => xor h (decide (Odd k)),
        fun _ => (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance,
        Measure.infinitePi_map_pi (fun _ : V => (coin (1 / 2)).toMeasure) (fun _ => hf)⟩
  let P : ∀ i, Measure ((ℤ → A i) × (ℤ → Bool)) := fun i =>
    (Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure).prod (ρ i)
  have hE : MeasurePreserving (fun (ω : Env A) i => (ω.1 i, ω.2 i))
      (net.law (Measure.infinitePi ρ)) (Measure.infinitePi P) := by
    have h := Indep.pairs (fun i => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure) ρ
    unfold Net.law Net.dirLaw
    rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]
    exact h
  have hg : ∀ k, Measurable fun x : (i : S k) → (ℤ → A i.1) × (ℤ → Bool) =>
      ((fun i => (x i).1, fun i => (x i).2) : Env fun i : S k => A i.1) := fun k => by fun_prop
  have h := (Indep.blocks P S hS).comp _ hg
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro T s hs
  have hm : ∀ k ∈ T, MeasurableSet
      ((fun (x : ∀ i, (ℤ → A i) × (ℤ → Bool)) =>
        ((fun i => (x i.1).1, fun i => (x i.1).2) : Env fun i : S k => A i.1)) ⁻¹' s k) :=
    fun k hk => (show Measurable fun (x : ∀ i, (ℤ → A i) × (ℤ → Bool)) =>
      ((fun i => (x i.1).1, fun i => (x i.1).2) : Env fun i : S k => A i.1) by fun_prop) (hs k hk)
  have e : (⋂ k ∈ T, (restrictEnv (S k) : Env A → _) ⁻¹' s k)
      = (fun (ω : Env A) i => (ω.1 i, ω.2 i)) ⁻¹' ⋂ k ∈ T,
        (fun (x : ∀ i, (ℤ → A i) × (ℤ → Bool)) =>
          ((fun i => (x i.1).1, fun i => (x i.1).2) : Env fun i : S k => A i.1)) ⁻¹' s k := by
    simp only [Set.preimage_iInter]
    rfl
  rw [e]
  refine Eq.trans (hE.measure_preimage (Finset.measurableSet_biInter T hm).nullMeasurableSet)
    ((h T hs).trans (Finset.prod_congr rfl fun k hk => ?_))
  exact (hE.measure_preimage (hm k hk).nullMeasurableSet).symm

end ArwStacks
