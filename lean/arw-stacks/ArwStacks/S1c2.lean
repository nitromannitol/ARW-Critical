/-
Restriction of the walk on a finite set of sites to a subset: the law of the restricted network is the law of the
walk on the subset, and disjoint subsets give independent data.
-/
import ArwStacks.S1

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwMonotonicity ArwDensity

namespace ArwStacks

namespace Restriction

variable {d : ℕ} {V A : Finset (Site d)} (h : A ⊆ V)

/-- The sites of `V` which lie in `A`. -/
def sub (A V : Finset (Site d)) : Finset V := Finset.univ.filter fun i => (i : Site d) ∈ A

def equiv : sub A V ≃ A where
  toFun i := ⟨i.1.1, (Finset.mem_filter.1 i.2).2⟩
  invFun a := ⟨⟨a.1, h a.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma piCongrLeft_const {α β γ : Type*} [MeasurableSpace γ] (e : α ≃ β) :
    ⇑(MeasurableEquiv.piCongrLeft (fun _ : β => γ) e) = fun f b => f (e.symm b) := by
  funext f b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [MeasurableEquiv.piCongrLeft_apply_apply, e.symm_apply_apply]

/-- Forget the sites of `V` outside `A`, on the bits alone. -/
def resBits (b : Bits V) : Bits A := fun a => b ⟨a.1, h a.2⟩

lemma measurable_resBits : Measurable (resBits h) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

lemma inj : Function.Injective fun a : A => (⟨a.1, h a.2⟩ : V) := fun _ _ e =>
  Subtype.ext (congrArg (fun v : V => (v : Site d)) e)

lemma bits_marginal (ν : ∀ V : Finset (Site d), Measure (Bits V)) (hν : BitFamily ν) :
    (ν V).map (resBits h) = ν A := by
  rcases hν with ⟨q, hq⟩ | hq
  · rw [hq V, hq A]
    exact Measure.map_infinitePi_infinitePi_of_inj (inj h)
  · rw [hq V, hq A]
    have hpar : ∀ W : Finset (Site d),
        Measurable (fun (c : W → Bool) i (k : ℤ) => xor (c i) (decide (Odd k))) := fun W =>
      Measurable.of_eval fun i => Measurable.of_eval fun k =>
        (measurable_of_finite (fun x : Bool => xor x (decide (Odd k)))).comp (measurable_pi_apply i)
    have hres : Measurable fun (c : V → Bool) (a : A) => c ⟨a.1, h a.2⟩ :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    unfold parityBits
    rw [Measure.map_map (measurable_resBits h) (hpar V)]
    have e : resBits h ∘ (fun (c : V → Bool) i (k : ℤ) => xor (c i) (decide (Odd k)))
        = (fun (c : A → Bool) i (k : ℤ) => xor (c i) (decide (Odd k)))
          ∘ fun (c : V → Bool) (a : A) => c ⟨a.1, h a.2⟩ := rfl
    rw [e, ← Measure.map_map (hpar A) hres, Measure.map_infinitePi_infinitePi_of_inj (inj h)]

variable [NeZero d]

/-- The relabelling of the sites of the restricted network. -/
def relab (ω : Env fun _ : sub A V => Fin d × Bool) : GridEnv d A :=
  (fun a => ω.1 ((equiv h).symm a), fun a => ω.2 ((equiv h).symm a))

omit [NeZero d] in
lemma resEnv_eq (ω : GridEnv d V) : resEnv h ω = relab h (restrictEnv (sub A V) ω) := rfl

omit [NeZero d] in
lemma measurable_resEnv : Measurable (resEnv h : GridEnv d V → GridEnv d A) :=
  (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)

lemma map_law
    (hLaw : ∀ (W : Type) [Fintype W] [DecidableEq W] (B : W → Type)
      [∀ i, Fintype (B i)] [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableSingletonClass (B i)],
      RestrictLaw (V := W) (A := B))
    (hStat : ∀ (W : Type) [Fintype W] [DecidableEq W], BitLawsStationary (V := W))
    (ν : ∀ V : Finset (Site d), Measure (Bits V)) (hν : BitFamily ν) :
    MeasurePreserving (resEnv h) ((gridNet d V).law (ν V)) ((gridNet d A).law (ν A)) := by
  have hst : Stationary (ν V) := by
    rcases hν with ⟨q, hq⟩ | hq
    · rw [hq V]; exact (hStat V).1 _
    · rw [hq V]; exact (hStat V).2
  have h1 := hLaw V (fun _ => Fin d × Bool) (gridNet d V) (ν V) hst (sub A V)
  have hbits : Measurable fun (b : Bits (sub A V)) (a : A) => b ((equiv h).symm a) :=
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
    have hb : MeasurePreserving (fun (b : Bits (sub A V)) (a : A) => b ((equiv h).symm a))
        (restrictBits (sub A V) (ν V)) (ν A) := by
      refine ⟨hbits, ?_⟩
      unfold restrictBits
      rw [Measure.map_map hbits (Measurable.of_eval fun _ => measurable_pi_apply _)]
      exact bits_marginal h ν hν
    have : IsProbabilityMeasure (ν V) := hst.prob
    have : IsProbabilityMeasure (restrictBits (sub A V) (ν V)) :=
      (Measure.isProbabilityMeasure_map_iff
        (Measurable.of_eval fun _ => measurable_pi_apply _).aemeasurable).2 hst.prob
    have : IsProbabilityMeasure ((gridNet d V).restrict (sub A V)).dirLaw := by
      unfold Net.dirLaw; infer_instance
    exact hdir.prod hb
  exact h2.comp h1

end Restriction

open Restriction in
theorem S1c2_holds
    (hLaw : ∀ (W : Type) [Fintype W] [DecidableEq W] (B : W → Type)
      [∀ i, Fintype (B i)] [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableSingletonClass (B i)],
      RestrictLaw (V := W) (A := B))
    (hIndep : ∀ (W : Type) [Fintype W] [DecidableEq W] (B : W → Type)
      [∀ i, Fintype (B i)] [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableSingletonClass (B i)],
      RestrictIndep (V := W) (A := B))
    (hStat : ∀ (W : Type) [Fintype W] [DecidableEq W], BitLawsStationary (V := W)) : S1c2 := by
  intro d _ ν hν V
  refine ⟨fun A h => map_law h hLaw hStat ν hν, fun Z A h hdisj F hF => ?_⟩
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
  have hν' : (∃ s : V → ℝ, ν V = iidBits s) ∨ ν V = parityBits := by
    rcases hν with ⟨q, hq⟩ | hq
    · exact Or.inl ⟨_, hq V⟩
    · exact Or.inr (hq V)
  have hind := hIndep V (fun _ => Fin d × Bool) (gridNet d V) (ν V) hν' Z.card S hS
  have hsub : ∀ k : Fin Z.card, A (e.symm k).1 ⊆ V := fun k => h _ (e.symm k).2
  have hrel : ∀ k, Measurable (relab (hsub k)) := fun k =>
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
      (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)
  have hprod := hind.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun k => relab (hsub k) ⁻¹' F (e.symm k).1) fun k _ => hrel k (hF _)
  have hset : (⋂ z, ⋂ hz : z ∈ Z, resEnv (h z hz) ⁻¹' F z)
      = ⋂ k ∈ (Finset.univ : Finset (Fin Z.card)),
          restrictEnv (S k) ⁻¹' (relab (hsub k) ⁻¹' F (e.symm k).1) := by
    have h1 : (⋂ z, ⋂ hz : z ∈ Z, resEnv (h z hz) ⁻¹' F z)
        = ⋂ w : Z, resEnv (h w.1 w.2) ⁻¹' F w.1 :=
      (Set.iInter_subtype (fun z => z ∈ Z) fun w => resEnv (h w.1 w.2) ⁻¹' F w.1).symm
    rw [h1, ← e.symm.surjective.iInter_comp]
    simp only [Finset.mem_univ, Set.iInter_true]
    rfl
  rw [hset, hprod, ← Finset.prod_coe_sort Z]
  refine Fintype.prod_equiv e.symm _ _ fun k => ?_
  exact (map_law (hsub k) hLaw hStat ν hν).measure_preimage (hF _).nullMeasurableSet

end ArwStacks
