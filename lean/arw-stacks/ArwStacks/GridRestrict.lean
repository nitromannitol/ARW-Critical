/-
The walk on a finite set, restricted to the sites of a smaller set, is the walk on the smaller set,
and both product laws of the bits restrict to the same product law.
-/
import ArwStacks.StatRelabel

open MeasureTheory ProbabilityTheory
open ArwMonotonicity ArwDensity
open scoped Topology ENNReal Classical

namespace ArwStacks

/-- A product of equal laws, read along an injection of the indices, is again such a product. -/
lemma infinitePi_comp_inj {V W X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (g : W → V) (hg : Function.Injective g) :
    Measure.map (fun (x : V → X) w => x (g w)) (Measure.infinitePi fun _ : V => μ)
      = Measure.infinitePi fun _ : W => μ := by
  set e : Set.range g ≃ W := (Equiv.ofInjective g hg).symm with he
  have h : (fun (x : V → X) w => x (g w))
      = ⇑(MeasurableEquiv.piCongrLeft (fun _ : W => X) e) ∘ (Set.range g).domRestrict := by
    funext x w
    obtain ⟨p, rfl⟩ := e.surjective w
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => X)
      ((Set.range g).domRestrict x) p
    rw [Function.comp_apply, h1]
    have h2 : g (e p) = p.1 := Equiv.apply_ofInjective_symm hg p
    rw [h2]
    rfl
  have hm : Measurable ((Set.range g).domRestrict : (V → X) → Set.range g → X) :=
    Set.measurable_restrict _
  rw [h, ← Measure.map_map (MeasurableEquiv.measurable _) hm, Measure.infinitePi_map_restrict']
  exact Measure.infinitePi_map_piCongrLeft (μ := fun _ : W => μ) e

lemma iidBits_comp {V W : Type*} (g : W → V) (hg : Function.Injective g) (s : ℝ) :
    Measure.map (fun (b : Bits V) w => b (g w)) (iidBits fun _ : V => s)
      = iidBits fun _ : W => s :=
  infinitePi_comp_inj _ g hg

private lemma measurable_phase (U : Type*) :
    Measurable fun (h : U → Bool) i (k : ℤ) => xor (h i) (decide (Odd k)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun k =>
    ((measurable_of_finite fun c : Bool => xor c (decide (Odd k))).comp (measurable_pi_apply i) :
      Measurable fun h : U → Bool => xor (h i) (decide (Odd k)))

lemma parityBits_comp {V W : Type*} (g : W → V) (hg : Function.Injective g) :
    Measure.map (fun (b : Bits V) w => b (g w)) (parityBits (V := V))
      = parityBits (V := W) := by
  have hb : Measurable fun (b : Bits V) w => b (g w) :=
    Measurable.of_eval fun w => (measurable_pi_apply (g w) : Measurable fun b : Bits V => b (g w))
  have hc : Measurable fun (x : V → Bool) w => x (g w) :=
    Measurable.of_eval fun w => (measurable_pi_apply (g w) : Measurable fun x : V → Bool => x (g w))
  unfold parityBits
  rw [Measure.map_map hb (measurable_phase V),
    ← infinitePi_comp_inj (coin (1 / 2)).toMeasure g hg,
    Measure.map_map (measurable_phase W) hc]
  rfl

theorem GridRestrict_holds : GridRestrict := by
  intro d _ V A hAV S
  let e : S ≃ A :=
    { toFun := fun i => ⟨((i : V) : Site d), (Finset.mem_filter.1 i.2).2⟩
      invFun := fun a => ⟨⟨a.1, hAV a.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hg : Function.Injective fun a : A => ((e.symm a : S) : V) :=
    Subtype.val_injective.comp e.symm.injective
  have hcomp : ∀ ν : Measure (Bits V), Measure.map (relabel e) (restrictBits S ν)
      = Measure.map (fun (b : Bits V) (a : A) => b ((e.symm a : S) : V)) ν := by
    intro ν
    have hr : Measurable fun (b : Bits V) (i : S) => b i.1 :=
      Measurable.of_eval fun i => (measurable_pi_apply i.1 : Measurable fun b : Bits V => b i.1)
    unfold restrictBits
    rw [Measure.map_map (measurable_relabel e) hr]
    rfl
  refine ⟨e, fun _ => rfl, ⟨fun i => (PMF.map_id _).symm, fun i a => ?_⟩, fun s => ?_, ?_⟩
  · have hx : (((e i : A)) : Site d) = ((i : V) : Site d) := rfl
    simp only [gridNet, Net.restrict, Equiv.refl_apply, hx]
    by_cases hA : nbr ((i : V) : Site d) a ∈ A
    · have hV := hAV hA
      have hS : (⟨_, hV⟩ : V) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hA⟩
      rw [dite_eq_left hA, dite_eq_left hV, Option.bind_some, dite_eq_left hS]
      rfl
    · rw [dite_eq_right hA]
      by_cases hV : nbr ((i : V) : Site d) a ∈ V
      · have hS : (⟨_, hV⟩ : V) ∉ S := fun h => hA (Finset.mem_filter.1 h).2
        rw [dite_eq_left hV, Option.bind_some, dite_eq_right hS]
        rfl
      · rw [dite_eq_right hV]
        rfl
  · rw [hcomp, iidBits_comp _ hg]
  · rw [hcomp, parityBits_comp _ hg]

end ArwStacks
