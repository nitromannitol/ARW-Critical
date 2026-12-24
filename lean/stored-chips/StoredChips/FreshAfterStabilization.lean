import StoredChips.Claims.TwoSidedChain
import StoredChips.Claims.MarkovProperty
import StoredChips.Claims.ShiftsAndInverseEquation
import StoredChips.Claims.SourceShift
import StoredChips.Claims.FreshAfterStabilization
import StoredChips.SitesMarkovProperty
import ArwStacks.GridRestrict

/-!
Given the first event the data shifted by the solution have the law given the event of minimality.
That event reads the letters and the chains only at indices at most zero. So the letters at positive
indices are fresh, and by the Markov property of the chain at the index zero the heights at indices
from zero on are, given the heights `x` at zero, the chains of the rule from `x`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open StoredChips (Rule)

namespace HeightStacks

/-- A family of measurable maps, the member picked by a measurable index from a countable set. -/
lemma measurable_pick {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] {n : Ω → ι} {g : ι → Ω → β} (hn : Measurable n)
    (hg : ∀ i, Measurable (g i)) : Measurable fun ω => g (n ω) ω := by
  intro s hs
  have : (fun ω => g (n ω) ω) ⁻¹' s = ⋃ i, n ⁻¹' {i} ∩ g i ⁻¹' s := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.iUnion fun i => (hn (measurableSet_singleton i)).inter (hg i hs)

/-! ### Freshness after stabilization -/

/-- Proof of `P4b`. -/
theorem P4b_holds (h3a : P3a1) (h3b : P3a2) (h4 : T4a) (h4a : P4a) : P4b := by
  intro R V _ _ A _ _ _ net htr t x D H hD hH
  have hsite := h3a.1 R
  obtain ⟨mu, hmu⟩ := hsite.1
  have := hmu.prob
  have hst : Stationary (nuK R V) := h3a.2 (Fin (R.B + 1)) (siteLaw R) hsite.2 V
  have := hst.prob
  have hmeas := (h4 (Fin (R.B + 1)) V A net).1
  have hshift := ((h4 (Fin (R.B + 1)) V A net).2.2.2 (nuK R V)).1 hst
  obtain ⟨hsel, hbij, hfresh, hterm⟩ := h4a (Fin (R.B + 1)) V A net (nuK R V)
  obtain ⟨hdet, -, hG⟩ := hsel hst htr
  have hdir : IsProbabilityMeasure (ArwStacks.Net.dirLaw net) := by
    unfold ArwStacks.Net.dirLaw
    infer_instance
  have hlaw : IsProbabilityMeasure (net.law (nuK R V)) := by
    unfold Net.law
    infer_instance
  have hGm : MeasurableSet (net.Gev (Ht := Fin (R.B + 1))) := hmeas.2.1
  have hG0 : net.law (nuK R V) net.Gev ≠ 0 := by
    rw [hG]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have hlawG : IsProbabilityMeasure (net.lawG (nuK R V)) := cond_isProbabilityMeasure hG0
  -- the shifted data
  have hmap := hbij hst htr t
  have hz : Measurable fun ω : Env (Fin (R.B + 1)) A => net.zsol ω t := hmeas.2.2.1 t
  have hy : Measurable fun ω : Env (Fin (R.B + 1)) A => net.ysol ω t := by
    refine measurable_pick (g := fun n (ω : Env (Fin (R.B + 1)) A) => dep ω.2 n) hz fun n => ?_
    refine Measurable.of_eval fun i => ?_
    have h1 : Measurable fun ω : Env (Fin (R.B + 1)) A => ω.2 i (n i) :=
      (measurable_seq_at (n i)).comp ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_of_countable fun h : Fin (R.B + 1) => n i - (hgt h : ℤ)).comp h1
  have hPhi : Measurable (net.Phi (Ht := Fin (R.B + 1)) t) :=
    measurable_pick (g := fun p : (V → ℤ) × (V → ℤ) => shift p.1 p.2) (hy.prodMk hz)
      fun p => (hshift.1 p.1 p.2).measurable
  have hpull : ∀ B : Set (Env (Fin (R.B + 1)) A), MeasurableSet B →
      net.lawF (nuK R V) (net.Phi t ⁻¹' B) = net.lawG (nuK R V) B := by
    intro B hB
    rw [← hmap, Measure.map_apply hPhi hB]
  let future : Env (Fin (R.B + 1)) A → ∀ i, ℕ → A i := fun ω i k => ω.1 i (k + 1)
  let past : Env (Fin (R.B + 1)) A → (∀ i, ℕ → A i) × Bits (Fin (R.B + 1)) V :=
    fun ω => (fun i k => ω.1 i (-(k : ℤ)), ω.2)
  have hfuture : Measurable future := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  have hpast : Measurable past := by
    refine Measurable.prodMk ?_ measurable_snd
    refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
    exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  have hat : ∀ (i : V) (k : ℤ), Measurable fun q : (∀ i, ℕ → A i) × Bits (Fin (R.B + 1)) V =>
      q.2 i k :=
    fun i k => (measurable_seq_at k).comp ((measurable_pi_apply i).comp measurable_snd)
  have hat' : ∀ (i : V) (k : ℤ), Measurable fun ω : Env (Fin (R.B + 1)) A => ω.2 i k :=
    fun i k => (measurable_seq_at k).comp ((measurable_pi_apply i).comp measurable_snd)
  set X : Set (Env (Fin (R.B + 1)) A) := {ω | ∀ i, ω.2 i 0 = x i} with hX
  set S : Set ((∀ i, ℕ → A i) × Bits (Fin (R.B + 1)) V) :=
    {q | (∀ i, q.2 i 0 = x i) ∧ (fun i (n : ℕ) => q.2 i (n : ℤ)) ∈ H} with hS
  have hXm : MeasurableSet X := by
    simp only [hX, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_singleton (x i)).preimage (hat' i 0)
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {q : (∀ i, ℕ → A i) × Bits (Fin (R.B + 1)) V |
        ∀ i, q.2 i 0 = x i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => (measurableSet_singleton (x i)).preimage (hat i 0)
    refine h1.inter (?_ : MeasurableSet ((fun q : (∀ i, ℕ → A i) × Bits (Fin (R.B + 1)) V =>
      fun i (n : ℕ) => q.2 i (n : ℤ)) ⁻¹' H))
    exact (Measurable.of_eval fun i => Measurable.of_eval fun n => hat i _) hH
  -- the event is the preimage of an event of the shifted data
  have hev : {ω | net.eta ω t = x ∧ net.restDirs ω t ∈ D ∧ net.restHeights ω t ∈ H}
      = net.Phi t ⁻¹' (future ⁻¹' D ∩ past ⁻¹' S) := by
    ext ω
    have h1 : (∀ i, (net.Phi t ω).2 i 0 = x i) ↔ net.eta ω t = x := by
      rw [funext_iff]
      refine forall_congr' fun i => ?_
      show ω.2 i (net.zsol ω t i + 0) = x i ↔ ω.2 i (net.zsol ω t i) = x i
      rw [add_zero]
    show _ ↔ net.restDirs ω t ∈ D ∧ (∀ i, (net.Phi t ω).2 i 0 = x i) ∧ net.restHeights ω t ∈ H
    rw [h1]
    exact and_left_comm
  have hx : net.stat (nuK R V) {x} = net.lawG (nuK R V) X := by
    have heta : Measurable fun ω : Env (Fin (R.B + 1)) A => net.eta ω t := by
      have h1 : (fun ω : Env (Fin (R.B + 1)) A => net.eta ω t)
          = (fun ω i => ω.2 i 0) ∘ net.Phi t := by
        funext ω i
        show ω.2 i (net.zsol ω t i) = ω.2 i (net.zsol ω t i + 0)
        rw [add_zero]
      rw [h1]
      exact (Measurable.of_eval fun i => hat' i 0).comp hPhi
    rw [← hterm hst htr t, Measure.map_apply heta (measurableSet_singleton x),
      ← hpull X hXm]
    congr 1
    ext ω
    show net.eta ω t = x ↔ ∀ i, ω.2 i (net.zsol ω t i + 0) = x i
    simp only [add_zero]
    exact funext_iff
  -- the letters at positive indices are fresh
  obtain ⟨hind, hfl⟩ := hfresh hst htr net.Gev (by simp)
  have hind' : net.lawG (nuK R V) (future ⁻¹' D ∩ past ⁻¹' S)
      = net.lawG (nuK R V) (future ⁻¹' D) * net.lawG (nuK R V) (past ⁻¹' S) :=
    indepFun_iff_measure_inter_preimage_eq_mul.1 hind D S hD hSm
  have hdirs : net.lawG (nuK R V) (future ⁻¹' D) = dirStack net D := by
    have h1 : Measure.map future (net.lawG (nuK R V)) = Measure.map future (net.law (nuK R V)) := hfl
    rw [← Measure.map_apply hfuture hD, h1]
    have h2 : Measure.map future (net.law (nuK R V))
        = Measure.map (fun (d : ∀ i, ℤ → A i) i (k : ℕ) => d i (k + 1))
          (ArwStacks.Net.dirLaw net) := by
      have hg : Measurable fun (d : ∀ i, ℤ → A i) i (k : ℕ) => d i (k + 1) :=
        Measurable.of_eval fun i => Measurable.of_eval fun k =>
          (measurable_pi_apply _).comp (measurable_pi_apply i)
      have h3 : future = (fun (d : ∀ i, ℤ → A i) i (k : ℕ) => d i (k + 1)) ∘ Prod.fst := rfl
      rw [h3, ← Measure.map_map hg measurable_fst]
      unfold Net.law
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [h2]
    unfold ArwStacks.Net.dirLaw dirStack
    rw [Measure.infinitePi_map_pi (f := fun i (d : ℤ → A i) (k : ℕ) => d (k + 1))
      (fun _ => Measure.infinitePi fun _ : ℤ => (net.p _).toMeasure)
      fun i => Measurable.of_eval fun k => measurable_pi_apply _]
    congr 2
    funext i
    exact ArwStacks.infinitePi_comp_inj (net.p i).toMeasure (fun k : ℕ => (k : ℤ) + 1)
      fun a b h => by simpa using h
  -- the heights from the index zero on are the chains from `x`
  have hheights : net.lawG (nuK R V) (past ⁻¹' S)
      = net.lawG (nuK R V) X * heightStack R x H := by
    have hSm' : MeasurableSet (past ⁻¹' S) := hpast hSm
    unfold Net.lawG
    rw [cond_apply hGm, cond_apply hGm, mul_assoc]
    congr 1
    unfold Net.law
    rw [Measure.prod_apply (hGm.inter hSm'), Measure.prod_apply (hGm.inter hXm),
      ← lintegral_mul_const' _ _ (by
        have : IsProbabilityMeasure (heightStack R x) := by
          have hch : ∀ i, IsProbabilityMeasure (chainLaw R (x i)) := fun i => by
            unfold chainLaw
            infer_instance
          unfold heightStack
          infer_instance
        exact measure_ne_top _ _)]
    refine lintegral_congr fun d => ?_
    -- the event of minimality, for fixed letters, as an event of the past of the chains
    set P : Set (V → ℕ → Fin (R.B + 1)) := {p | ∀ w : V → ℕ, w ≠ 0 → ∃ j,
      -net.arr d (fun i => -(w i : ℤ) - (p i (w i) : ℕ) + (p i 0 : ℕ)) j < w j} with hP
    have hPm : MeasurableSet P := by
      simp only [hP, Set.ofPred_forall]
      refine MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ => ?_
      have hq : Measurable fun (p : V → ℕ → Fin (R.B + 1)) i => (p i (w i), p i 0) :=
        Measurable.of_eval fun i =>
          ((measurable_pi_apply _).comp (measurable_pi_apply i)).prodMk
            ((measurable_pi_apply _).comp (measurable_pi_apply i))
      exact hq (Set.to_countable {q : V → Fin (R.B + 1) × Fin (R.B + 1) | ∃ j,
        -net.arr d (fun i => -(w i : ℤ) - ((q i).1 : ℕ) + ((q i).2 : ℕ)) j < w j}).measurableSet
    have hsec : ∀ b : Bits (Fin (R.B + 1)) V,
        ((d, b) : Env (Fin (R.B + 1)) A) ∈ (net.Gev (Ht := Fin (R.B + 1)))
          ↔ (fun i (n : ℕ) => b i (-(n : ℤ))) ∈ P := by
      intro b
      have h1 : ∀ w : V → ℕ, dep b (fun i => -(w i : ℤ)) - dep b 0
          = fun i => -(w i : ℤ) - (b i (-(w i : ℤ)) : ℕ) + (b i (-((0 : ℕ) : ℤ)) : ℕ) := by
        intro w
        funext i
        simp only [dep, bit, hgt_fin, Pi.sub_apply, Pi.zero_apply, Nat.cast_zero, neg_zero]
        ring
      simp only [Net.Gev, hP, Set.mem_ofPred_eq, h1]
    have hS1 : Prod.mk d ⁻¹' (net.Gev ∩ past ⁻¹' S)
        = {b : Bits (Fin (R.B + 1)) V | (fun i (n : ℕ) => b i (-(n : ℤ))) ∈ P ∧ (∀ i, b i 0 = x i)
            ∧ (fun i (n : ℕ) => b i (n : ℤ)) ∈ H} := by
      ext b
      exact and_congr_left' (hsec b)
    have hX1 : Prod.mk d ⁻¹' (net.Gev ∩ X)
        = {b : Bits (Fin (R.B + 1)) V | (fun i (n : ℕ) => b i (-(n : ℤ))) ∈ P ∧
            (∀ i, b i 0 = x i)} := by
      ext b
      exact and_congr_left' (hsec b)
    rw [hS1, hX1]
    exact sites_markov R h3b V x P H hPm hH
  rw [hev, hpull _ ((hfuture hD).inter (hpast hSm)), hind', hdirs, hheights, hx]
  ring

#print axioms P4b_holds

end HeightStacks
