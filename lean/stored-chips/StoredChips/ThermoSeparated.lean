import StoredChips.Network
import StoredChips.DeletionSteps
import ArwStacks.BNet
import StoredChips.Claims.RestrictionAndIndependence
import ArwStacks.RestrictTransient
import StoredChips.RestrictStationary

/-
Taken from `lean/arw-stacks/ArwStacks/ThermoSeparated.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
On finite sets with no edge between them the terminal occupations of the walk are independent: the
probability that the restriction to every set of a family lies in a given event is at most the
product of the probabilities on the single sets.
-/

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

open ArwStacks

namespace HeightStacks

namespace Th

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

variable {β : Measure (Seq Ht)}

/-- The terminal law has mass at most one. -/
private lemma law_zeroOrProb (d : ℕ) [NeZero d] (β : Measure (Seq Ht)) (V : Finset (Site d)) :
    IsZeroOrProbabilityMeasure (law d β V) := by
  unfold law Net.stat Net.lawF
  infer_instance

/-- The walk on `V`, restricted to the sites of `B`, has the terminal law of the walk on `B`. -/
private lemma restrict_law
    (hst : ∀ (V : Type) [Fintype V] [DecidableEq V], Stationary (prodLaw β V))
    (hrel : StatRelabel Ht) (hres : GridRestrict β) (hnu : RestrictNu β) (d : ℕ) [NeZero d]
    (V B : Finset (Site d)) (h : B ⊆ V) (T : Finset V)
    (hT : ∀ x : V, x ∈ T ↔ (x : Site d) ∈ B) :
    ∃ e : T ≃ B, (∀ i, (e i : Site d) = ((i : V) : Site d)) ∧
      Measure.map (relabel e)
          (((gridNet d V).restrict T).stat (prodLaw β T))
        = law d β B := by
  obtain rfl : T = Finset.univ.filter fun x : V => (x : Site d) ∈ B := by
    ext x
    simp [hT x]
  obtain ⟨e, he, hR, hmap⟩ := hres d V B h
  refine ⟨e, he, ?_⟩
  have htr := RestrictTransient_holds (gridNet d V) (GridTransient_holds d V)
    (Finset.univ.filter fun x : V => (x : Site d) ∈ B)
  have key := hrel _ _ _ _ _ (gridNet d B) e (fun _ => Equiv.refl _) hR htr _
    (RestrictStationary_holds _ (hst V) _)
  rw [hmap, hnu] at key
  exact key.symm

private lemma adj_comm' {d : ℕ} {x y : Site d} (h : Adj x y) : Adj y x := by
  unfold Adj at h ⊢
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => by omega

private lemma adj_of_head (d : ℕ) [NeZero d] (V : Finset (Site d)) (i j : V) (a : Fin d × Bool)
    (h : (gridNet d V).head i a = some j) : Adj (i : Site d) j := by
  change (if h : nbr (i : Site d) a ∈ V then some (⟨_, h⟩ : V) else none) = some j at h
  split at h
  · obtain rfl := Option.some.inj h
    unfold Adj
    rw [Finset.sum_eq_single a.1]
    · simp only [nbr, Function.update_self]
      split <;> omega
    · intro k _ hk
      simp [nbr, Function.update_of_ne hk]
    · simp
  · simp at h

/-- Two parts with no edge between them: the probability of an event on each is at most the product
of the two probabilities. -/
private lemma two_parts
    (hst : ∀ (V : Type) [Fintype V] [DecidableEq V], Stationary (prodLaw β V))
    (hrel : StatRelabel Ht) (hres : GridRestrict β) (hprod : StatProduct β) (hnu : RestrictNu β)
    (d : ℕ) [NeZero d] (V B C : Finset (Site d))
    (hB : B ⊆ V) (hC : C ⊆ V) (hV : ∀ x ∈ V, x ∈ B ∨ x ∈ C)
    (hsep : ∀ x ∈ B, ∀ y ∈ C, x ≠ y ∧ ¬Adj x y) (E : Set (B → Ht)) (F : Set (C → Ht)) :
    law d β V {η | res d hB η ∈ E ∧ res d hC η ∈ F} ≤ law d β B E * law d β C F := by
  set S : Finset V := Finset.univ.filter fun x : V => (x : Site d) ∈ B with hS
  have hmS : ∀ x : V, x ∈ S ↔ (x : Site d) ∈ B := fun x => by simp [hS]
  have hmSc : ∀ x : V, x ∈ Sᶜ ↔ (x : Site d) ∈ C := fun x => by
    rw [Finset.mem_compl, hmS]
    exact ⟨fun h => (hV _ x.2).resolve_left h, fun h h' => (hsep _ h' _ h).1 rfl⟩
  have hclosed : ∀ i a j, (gridNet d V).head i a = some j → (i ∈ S ↔ j ∈ S) := by
    intro i a j h
    have hadj := adj_of_head d V i j a h
    rw [hmS, hmS]
    constructor
    · intro hi
      exact (hV _ j.2).resolve_right fun hj => (hsep _ hi _ hj).2 hadj
    · intro hj
      exact (hV _ i.2).resolve_right fun hi => (hsep _ hj _ hi).2 (adj_comm' hadj)
  have hp := hprod V (fun _ => Fin d × Bool) (gridNet d V) (GridTransient_holds d V) S hclosed
  obtain ⟨e, he, hlaw⟩ := restrict_law hst hrel hres hnu d V B hB S hmS
  obtain ⟨e', he', hlaw'⟩ := restrict_law hst hrel hres hnu d V C hC Sᶜ hmSc
  have hset : {η : V → Ht | res d hB η ∈ E ∧ res d hC η ∈ F}
      = (fun x : V → Ht => (fun i : S => x i.1, fun i : ↥(Sᶜ) => x i.1)) ⁻¹'
        ((relabel e ⁻¹' E) ×ˢ (relabel e' ⁻¹' F)) := by
    ext η
    have h1 : relabel e (fun i : S => η i.1) = res d hB η := by
      funext b
      refine congrArg η (Subtype.ext ?_)
      have := he (e.symm b)
      rw [e.apply_symm_apply] at this
      exact this.symm
    have h2 : relabel e' (fun i : ↥(Sᶜ) => η i.1) = res d hC η := by
      funext b
      refine congrArg η (Subtype.ext ?_)
      have := he' (e'.symm b)
      rw [e'.apply_symm_apply] at this
      exact this.symm
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, h1, h2]
  rw [← hlaw, ← hlaw',
    Measure.map_apply (measurable_of_finite _) (Set.toFinite E).measurableSet,
    Measure.map_apply (measurable_of_finite _) (Set.toFinite F).measurableSet, hset]
  unfold law
  rw [← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet, hp]
  have : IsZeroOrProbabilityMeasure (((gridNet d V).restrict Sᶜ).stat
      (prodLaw β ↥(Sᶜ))) := by
    unfold Net.stat Net.lawF
    infer_instance
  rw [Measure.prod_prod]

theorem Separated_of
    (hst : ∀ (V : Type) [Fintype V] [DecidableEq V], Stationary (prodLaw β V))
    (hrel : StatRelabel Ht) (hres : GridRestrict β) (hprod : StatProduct β)
    (hnu : RestrictNu β) : Separated β := by
  intro d _ J A
  induction J using Finset.induction with
  | empty =>
    intro _ F I hI
    have := law_zeroOrProb d β (Finset.biUnion ∅ A)
    rw [Finset.subset_empty.1 hI, Finset.prod_empty]
    exact prob_le_one
  | insert k0 J hk0 ih =>
    intro hsep F I hI
    have hsub : A k0 ⊆ (insert k0 J).biUnion A :=
      Finset.subset_biUnion_of_mem A (Finset.mem_insert_self _ _)
    have hsub' : J.biUnion A ⊆ (insert k0 J).biUnion A :=
      Finset.biUnion_subset_biUnion_of_subset_left A (Finset.subset_insert _ _)
    have hI' : I.erase k0 ⊆ J := Finset.subset_insert_iff.1 hI
    set E : Set (A k0 → Ht) := if k0 ∈ I then F k0 else Set.univ with hE
    set G : Set (J.biUnion A → Ht) :=
      {ζ | ∀ k ∈ I.erase k0, ∀ h : A k ⊆ J.biUnion A, res d h ζ ∈ F k} with hG
    have hev : {η : (insert k0 J).biUnion A → Ht |
          ∀ k ∈ I, ∀ h : A k ⊆ (insert k0 J).biUnion A, res d h η ∈ F k}
        ⊆ {η | res d hsub η ∈ E ∧ res d hsub' η ∈ G} := by
      intro η hη
      refine ⟨?_, fun k hk h => ?_⟩
      · rw [hE]
        split
        · exact hη k0 ‹_› hsub
        · trivial
      · exact hη k (Finset.mem_of_mem_erase hk) (h.trans hsub')
    have h2 := two_parts hst hrel hres hprod hnu d ((insert k0 J).biUnion A) (A k0) (J.biUnion A)
      hsub hsub'
      (fun x hx => by
        rwa [Finset.biUnion_insert, Finset.mem_union] at hx)
      (fun x hx y hy => by
        obtain ⟨k, hk, hyk⟩ := Finset.mem_biUnion.1 hy
        exact hsep k0 (Finset.mem_insert_self _ _) k (Finset.mem_insert_of_mem hk)
          (fun h => hk0 (h ▸ hk)) x hx y hyk) E G
    have h3 := ih (fun k hk k' hk' => hsep k (Finset.mem_insert_of_mem hk) k'
      (Finset.mem_insert_of_mem hk')) F (I.erase k0) hI'
    refine (measure_mono hev).trans (h2.trans ?_)
    have := law_zeroOrProb d β (A k0)
    by_cases hk : k0 ∈ I
    · rw [← Finset.mul_prod_erase I _ hk]
      refine mul_le_mul' (le_of_eq ?_) h3
      rw [hE, ite_eq_left hk]
    · conv_rhs => rw [← Finset.erase_eq_of_notMem hk]
      exact (mul_le_mul' (prob_le_one (μ := law d β (A k0)) (s := E)) h3).trans_eq (one_mul _)

end Th

end HeightStacks
