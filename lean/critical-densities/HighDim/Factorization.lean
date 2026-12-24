/-
The probability of an intersection of elementary events factorizes into the product of the
chosen step probabilities and the probability of the bit conditions, and events that live on
disjoint sets of sites are independent.
-/
import HighDim.Pieces
import HighDim.Shared
import Mathlib.Probability.ProductMeasure

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-- Under a product over the sites of a law of letters and a law of bits, an event which depends
only on the sites of `A` is independent of an event which depends only on the other sites. -/
private lemma indep_sites {V : Type} [Fintype V] {L : Type} [MeasurableSpace L]
    (μd : V → Measure (ℤ → L)) [∀ i, IsProbabilityMeasure (μd i)]
    (ν : V → Measure (ℤ → Bool)) [∀ i, IsProbabilityMeasure (ν i)]
    (A : V → Prop) [DecidablePred A] (P Q : Set ((V → ℤ → L) × (V → ℤ → Bool)))
    (hP : ∀ ω ω' : (V → ℤ → L) × (V → ℤ → Bool),
      (∀ i, A i → ω.1 i = ω'.1 i ∧ ω.2 i = ω'.2 i) → ω ∈ P → ω' ∈ P)
    (hQ : ∀ ω ω' : (V → ℤ → L) × (V → ℤ → Bool),
      (∀ i, ¬ A i → ω.1 i = ω'.1 i ∧ ω.2 i = ω'.2 i) → ω ∈ Q → ω' ∈ Q) :
    (Measure.pi μd).prod (Measure.pi ν) (P ∩ Q)
      = (Measure.pi μd).prod (Measure.pi ν) P * (Measure.pi μd).prod (Measure.pi ν) Q := by
  obtain ⟨e1, h1, he1⟩ : ∃ e1 : ((V → ℤ → L) × (V → ℤ → Bool)) ≃ᵐ (V → (ℤ → L) × (ℤ → Bool)),
      MeasurePreserving e1 ((Measure.pi μd).prod (Measure.pi ν))
        (Measure.pi fun i => (μd i).prod (ν i)) ∧ ∀ ω i, e1 ω i = (ω.1 i, ω.2 i) :=
    ⟨_, (measurePreserving_arrowProdEquivProdArrow _ _ V μd ν).symm _, fun _ _ => rfl⟩
  obtain ⟨e2, h2, he2⟩ : ∃ e2 : (V → (ℤ → L) × (ℤ → Bool)) ≃ᵐ
      ((Subtype A → (ℤ → L) × (ℤ → Bool)) × ({i // ¬ A i} → (ℤ → L) × (ℤ → Bool))),
      MeasurePreserving e2 (Measure.pi fun i => (μd i).prod (ν i))
        ((Measure.pi fun i : Subtype A => (μd i.1).prod (ν i.1)).prod
          (Measure.pi fun i : {i // ¬ A i} => (μd i.1).prod (ν i.1))) ∧
      ∀ f, e2 f = (fun i => f i.1, fun i => f i.1) :=
    ⟨_, measurePreserving_piEquivPiSubtypeProd (fun i => (μd i).prod (ν i)) A, fun _ => rfl⟩
  have key : ∀ S, (Measure.pi μd).prod (Measure.pi ν) (e1 ⁻¹' (e2 ⁻¹' S)) =
      ((Measure.pi fun i : Subtype A => (μd i.1).prod (ν i.1)).prod
        (Measure.pi fun i : {i // ¬ A i} => (μd i.1).prod (ν i.1))) S := fun S => by
    rw [h1.measure_preimage_equiv, h2.measure_preimage_equiv]
  obtain ⟨P', rfl⟩ : ∃ P', P = e1 ⁻¹' (e2 ⁻¹' (P' ×ˢ Set.univ)) := by
    refine ⟨(fun ω => (e2 (e1 ω)).1) '' P, Set.ext fun ω => ?_⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, Set.mem_image]
    refine ⟨fun h => ⟨ω, h, rfl⟩, ?_⟩
    rintro ⟨ω0, h0, he⟩
    refine hP ω0 ω (fun i hi => ?_) h0
    have := congrFun he ⟨i, hi⟩
    simpa only [he1, he2, Prod.mk.injEq] using this
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = e1 ⁻¹' (e2 ⁻¹' (Set.univ ×ˢ Q')) := by
    refine ⟨(fun ω => (e2 (e1 ω)).2) '' Q, Set.ext fun ω => ?_⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_image]
    refine ⟨fun h => ⟨ω, h, rfl⟩, ?_⟩
    rintro ⟨ω0, h0, he⟩
    refine hQ ω0 ω (fun i hi => ?_) h0
    have := congrFun he ⟨i, hi⟩
    simpa only [he1, he2, Prod.mk.injEq] using this
  rw [← Set.preimage_inter, ← Set.preimage_inter, Set.prod_inter_prod, Set.inter_univ,
    Set.univ_inter]
  simp only [key, Measure.prod_prod, measure_univ, mul_one, one_mul]

section Stacks
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

omit [Fintype V] in
/-- An elementary event uses only the letters and bits of the origins of its slots, which lie in
its support. -/
private lemma mem_sverts {S : Finset (Slot V ℓ)} {a : Slot V ℓ} (ha : a ∈ S) :
    a.1 ∈ sverts S :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)

omit [DecidableEq V] in
private lemma net_p_some {x : Matrix V V ℝ} (hx : Sub x) (i j : V) :
    (net x).p i (some j) = ENNReal.ofReal (x i j) :=
  rowPMF_some (hx.1 i) (hx.2 i) j

/-- The letters prescribed by a consistent set of slots have the product of the step
probabilities as their probability, since distinct slots are distinct independent letters. -/
private lemma letters_cyl {x : Matrix V V ℝ} (hx : Sub x) (s : Finset (Slot V ℓ))
    (hc : ∀ a ∈ s, ∀ b ∈ s, a.1 = b.1 → a.2.1 = b.2.1 → a.2.2 = b.2.2) :
    (net x).dirLaw {e : Dirs (fun _ : V => Letter V) |
        ∀ a ∈ s, e a.1 (-(a.2.1.val : ℤ)) = (some a.2.2 : Option V)}
      = ∏ a ∈ s, ENNReal.ofReal (x a.1 a.2.2) := by
  have hL : {e : Dirs (fun _ : V => Letter V) |
      ∀ a ∈ s, e a.1 (-(a.2.1.val : ℤ)) = (some a.2.2 : Option V)} =
      Set.univ.pi fun i => {f : ℤ → Letter V |
        ∀ a ∈ s, a.1 = i → f (-(a.2.1.val : ℤ)) = (some a.2.2 : Option V)} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro h i a ha rfl
      exact h a ha
    · intro h a ha
      exact h a.1 a ha rfl
  rw [hL, ArwStacks.Net.dirLaw]
  simp only [Measure.infinitePi_eq_pi]
  rw [Measure.pi_pi, ← Finset.prod_fiberwise s (fun a => a.1)
    (fun a => ENNReal.ofReal (x a.1 a.2.2))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hC : {f : ℤ → Letter V |
      ∀ a ∈ s, a.1 = i → f (-(a.2.1.val : ℤ)) = (some a.2.2 : Option V)} =
      Set.pi ↑((s.filter fun a => a.1 = i).image fun a => -(a.2.1.val : ℤ))
        (fun k => {y : Letter V | ∀ a ∈ s, a.1 = i → -(a.2.1.val : ℤ) = k →
          y = (some a.2.2 : Option V)}) := by
    ext f
    constructor
    · intro h k _ a ha hai hak
      rw [← hak]
      exact h a ha hai
    · intro h a ha hai
      exact h _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, hai⟩, rfl⟩))
        a ha hai rfl
  have hinj : Set.InjOn (fun a : Slot V ℓ => -(a.2.1.val : ℤ))
      ↑(s.filter fun a => a.1 = i) := by
    intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
    have hab' : -(a.2.1.val : ℤ) = -(b.2.1.val : ℤ) := hab
    have h21 : a.2.1 = b.2.1 := Fin.ext (by omega)
    exact Prod.ext (ha2.trans hb2.symm)
      (Prod.ext h21 (hc a ha1 b hb1 (ha2.trans hb2.symm) h21))
  rw [hC]
  refine (Measure.infinitePi_pi _ (fun _ _ => MeasurableSpace.measurableSet_top)).trans
    ((Finset.prod_image hinj).trans (Finset.prod_congr rfl fun a ha => ?_))
  obtain ⟨has, hai⟩ := Finset.mem_filter.1 ha
  have hT : {y : Letter V | ∀ b ∈ s, b.1 = i → -(b.2.1.val : ℤ) = -(a.2.1.val : ℤ) →
      y = (some b.2.2 : Option V)} = {(some a.2.2 : Option V)} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      exact h a has hai rfl
    · rintro rfl b hb hbi hbk
      have h21 : a.2.1 = b.2.1 := Fin.ext (by omega)
      exact congrArg some (hc a has b hb (hai.trans hbi.symm) h21)
  refine (congrArg (fun T => ((net x).p i).toMeasure T) hT).trans
    ((PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)).trans ?_)
  subst hai
  exact net_p_some hx a.1 a.2.2

end Stacks

/-- **A4.** The probability of an intersection of elementary events is the product of the step
probabilities of its distinct slots (zero if one slot has two targets) times the probability of
its bit conditions; and an intersection is independent of the avoidance of events on disjoint
sites. -/
theorem Factorization_holds : Factorization := by
  intro β _ V _ _ x hx t ℓ
  refine ⟨fun F => ?_, fun F G hFG => ?_⟩
  · have hinter : inter F = {e : Dirs (fun _ : V => Letter V) |
          ∀ a ∈ slots F, e a.1 (-(a.2.1.val : ℤ)) = (some a.2.2 : Option V)} ×ˢ
        {b : Bits V | ∀ S ∈ F, ∀ a ∈ S.1, (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1)} := by
      ext ω
      simp only [inter, Elem, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun a ha => ?_, fun S hS a ha => (h S hS a ha).2⟩
        obtain ⟨S, hS, haS⟩ := Finset.mem_biUnion.1 ha
        exact (h S hS a haS).1
      · rintro ⟨h1, h2⟩ S hS a ha
        exact ⟨h1 a (Finset.mem_biUnion.2 ⟨S, hS, ha⟩), h2 S hS a ha⟩
    have : IsProbabilityMeasure (bitsT (V := V) β t) := by
      unfold bitsT
      infer_instance
    rw [probI, hinter, show mu β x t = (net x).dirLaw.prod (bitsT β t) from rfl,
      Measure.prod_prod, ENNReal.toReal_mul]
    refine congrArg₂ (· * ·) ?_ rfl
    split_ifs with hc
    · rw [letters_cyl hx _ hc, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun a _ => ENNReal.toReal_ofReal (hx.1 _ _)
    · push Not at hc
      obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := hc
      have hE : {e : Dirs (fun _ : V => Letter V) |
          ∀ a ∈ slots F, e a.1 (-(a.2.1.val : ℤ)) = (some a.2.2 : Option V)} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun e he => h3 ?_
        have hea := he a ha
        have heb := he b hb
        rw [h1, h2, heb] at hea
        exact (Option.some_inj.1 hea).symm
      rw [hE, measure_empty, ENNReal.toReal_zero]
  · have hmu : mu β x t = (Measure.pi fun i : V =>
        Measure.infinitePi fun _ : ℤ => ((net x).p i).toMeasure).prod
          (Measure.pi fun _ : V => β t) := by
      simp only [mu, ArwStacks.Net.law, ArwStacks.Net.dirLaw, bitsT, Measure.infinitePi_eq_pi]
    rw [hmu, indep_sites (fun i : V => Measure.infinitePi fun _ : ℤ => ((net x).p i).toMeasure)
      (fun _ : V => β t) (· ∈ fverts F) (inter F) (avoid G) ?_ ?_, ENNReal.toReal_mul]
    · intro ω ω' h hω
      simp only [inter, Set.mem_iInter] at hω ⊢
      intro S hS
      have hωS := hω S hS
      simp only [Elem, Set.mem_ofPred_eq] at hωS ⊢
      intro a ha
      obtain ⟨h1, h2⟩ := h a.1 (mem_sverts (Finset.mem_biUnion.2 ⟨S, hS, ha⟩))
      have hr : ∀ m, rr ω'.2 a.1 m = rr ω.2 a.1 m := fun m => by simp only [rr, h2]
      rw [← h1, hr]
      exact hωS a ha
    · intro ω ω' h hω
      simp only [avoid, Set.mem_iInter, Set.mem_compl_iff] at hω ⊢
      intro S hS hS'
      apply hω S hS
      simp only [Elem, Set.mem_ofPred_eq] at hS' ⊢
      intro a ha
      obtain ⟨h1, h2⟩ := h a.1 (Finset.disjoint_right.1 (hFG S hS) (mem_sverts ha))
      have hr : ∀ m, rr ω.2 a.1 m = rr ω'.2 a.1 m := fun m => by simp only [rr, h2]
      rw [h1, hr]
      exact hS' a ha

end ArwHighDim
