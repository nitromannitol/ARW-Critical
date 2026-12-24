/-
The law of the terminal pattern is a stationary law of the driven chain. The sources `1` and
`1 + δ_i` give one law; the second is the first followed by forward toppling of the pattern with
one more particle, and the instructions not yet used are independent of the pattern.
-/
import Thermodynamic.Sandpile.Root
import Thermodynamic.Sandpile.Split
import ArwStacks.AllMeasurable
import ArwStacks.FreshDirections
import ArwStacks.SelectionProb
import ArwStacks.ShiftsPreserve
import ArwStacks.TerminalLawSourceFree

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology ENNReal Classical

namespace ArwThermodynamic.Sandpile

variable {d : ℕ} [NeZero d] {V : Finset (Site d)}

private lemma measurable_eta (t : V → ℤ) : Measurable fun ω => (gridNet d V).eta ω t := by
  have hz : Measurable fun ω => (gridNet d V).zsol ω t :=
    (AllMeasurable_holds (gridNet d V)).2.2.1 t
  refine Measurable.of_eval fun i => ?_
  have hb : Measurable fun p : ℤ × Env (fun _ : V => Fin d × Bool) => p.2.2 i p.1 :=
    measurable_from_prod_countable_right fun n =>
      (measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_snd)
  exact hb.comp (((measurable_pi_apply i).comp hz).prodMk measurable_id)

private lemma measurable_Phi_one : Measurable ((gridNet d V).Phi 1) :=
  (ArwStacks.Bij.measure_inter_preimage_Phi CountCocycle_holds
    (ShiftsPreserve_holds _ parityBits) (AllMeasurable_holds _) (BitLawsStationary_holds V).2
    (GridTransient_holds d V) 1).1

/-- The unused instructions and the pattern are read off the environment shifted by the source
`1`. -/
private lemma unused_eta_eq : (fun ω => (unused ω, (gridNet d V).eta ω 1))
    = (fun ω : Env (fun _ : V => Fin d × Bool) =>
        (fun i (k : ℕ) => ω.1 i (k + 1), fun i => ω.2 i 0)) ∘ (gridNet d V).Phi 1 := by
  funext ω
  refine Prod.ext rfl (funext fun i => ?_)
  simp [Net.Phi, ArwStacks.shift, shiftBits, Net.eta]

omit [NeZero d] in
private lemma measurable_future : Measurable fun ω : Env (fun _ : V => Fin d × Bool) =>
    fun i (k : ℕ) => ω.1 i (k + 1) :=
  Measurable.of_eval fun i => Measurable.of_eval fun _ =>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)

omit [NeZero d] in
private lemma measurable_bits0 : Measurable fun ω : Env (fun _ : V => Fin d × Bool) =>
    fun i => ω.2 i 0 :=
  Measurable.of_eval fun i =>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)

/-- The unused instructions and the pattern of the source `1` are independent, and the
instructions are independent and uniform. -/
private lemma map_unused_eta :
    ((gridNet d V).lawF parityBits).map (fun ω => (unused ω, (gridNet d V).eta ω 1))
      = (stackLaw d V).prod ((gridNet d V).stat parityBits) := by
  set net := gridNet d V with hnet
  have hstat : Stationary (parityBits (V := V)) := (BitLawsStationary_holds V).2
  have htr : net.Transient := GridTransient_holds d V
  have hmeas : AllMeasurable net := AllMeasurable_holds net
  have hsel : SelectionProb net parityBits := SelectionProb_holds
  have : IsProbabilityMeasure (parityBits (V := V)) := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law parityBits) := by unfold Net.law; infer_instance
  obtain ⟨hdet, -, hG⟩ := hsel hstat htr
  have : IsProbabilityMeasure (net.lawG parityBits) :=
    cond_isProbabilityMeasure (by rw [hG]; exact (ENNReal.ofReal_pos.2 hdet).ne')
  have hbij : Measure.map (net.Phi 1) (net.lawF parityBits) = net.lawG parityBits :=
    ShiftBijection_holds CountCocycle_holds (ShiftsPreserve_holds net parityBits) hmeas hstat htr 1
  have hPhi : AEMeasurable (net.Phi 1) (net.lawF parityBits) := measurable_Phi_one.aemeasurable
  obtain ⟨hind, hfut⟩ :=
    FreshDirections_holds net parityBits hsel hmeas hstat htr net.Gev (by simp)
  set future : Env (fun _ : V => Fin d × Bool) → (V → ℕ → Fin d × Bool) :=
    fun ω i k => ω.1 i (k + 1) with hfdef
  set bits0 : Env (fun _ : V => Fin d × Bool) → (V → Bool) := fun ω i => ω.2 i 0 with hbdef
  have hf : Measurable future := measurable_future
  have hb : Measurable bits0 := measurable_bits0
  have hind' : IndepFun future bits0 (net.lawG parityBits) := by
    have hm : Measurable fun p : (V → ℕ → Fin d × Bool) × Bits V => fun i => p.2 i 0 :=
      Measurable.of_eval fun i =>
        (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)
    exact hind.comp measurable_id hm
  have hstack : (net.lawG parityBits).map future = stackLaw d V := by
    change Measure.map future ((net.law parityBits)[|net.Gev]) = _
    rw [show Measure.map future ((net.law parityBits)[|net.Gev])
      = Measure.map future (net.law parityBits) from hfut]
    have e : future = (fun x i (k : ℕ) => x i (k + 1)) ∘ Prod.fst := rfl
    have hm : Measurable fun (x : Dirs (fun _ : V => Fin d × Bool)) i (k : ℕ) => x i (k + 1) :=
      Measurable.of_eval fun i => Measurable.of_eval fun k =>
        (measurable_pi_apply _).comp (measurable_pi_apply i)
    rw [e, ← Measure.map_map hm measurable_fst]
    unfold Net.law
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact Chain.map_positive fun _ : V => (PMF.uniformOfFintype (Fin d × Bool)).toMeasure
  have hzero : (fun ω => bits0 (net.Phi 1 ω)) = fun ω => net.eta ω 1 := by
    funext ω i
    simp [hbdef, Net.Phi, ArwStacks.shift, shiftBits, Net.eta]
  have heta : (net.lawG parityBits).map bits0 = net.stat parityBits := by
    rw [← hbij, AEMeasurable.map_map_of_aemeasurable hb.aemeasurable hPhi]
    exact congrArg (fun g => Measure.map g (net.lawF parityBits)) hzero
  have hpair : (fun ω => (unused ω, net.eta ω 1))
      = (fun ω => (future ω, bits0 ω)) ∘ net.Phi 1 := unused_eta_eq
  rw [hpair, ← AEMeasurable.map_map_of_aemeasurable (hf.prodMk hb).aemeasurable hPhi, hbij,
    (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hb.aemeasurable).1 hind', hstack, heta]

theorem statInvariant_holds : StatInvariant := by
  intro d _ V hV
  set net := gridNet d V with hnet
  have hstat : Stationary (parityBits (V := V)) := (BitLawsStationary_holds V).2
  have htr : net.Transient := GridTransient_holds d V
  have hmeas : AllMeasurable net := AllMeasurable_holds net
  have hsel : SelectionProb net parityBits := SelectionProb_holds
  have : IsProbabilityMeasure (parityBits (V := V)) := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law parityBits) := by unfold Net.law; infer_instance
  obtain ⟨hdet, hF, -⟩ := hsel hstat htr
  have : IsProbabilityMeasure (net.lawF parityBits) :=
    cond_isProbabilityMeasure (by rw [hF]; exact (ENNReal.ofReal_pos.2 hdet).ne')
  have hprob : IsProbabilityMeasure (net.stat parityBits) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_eta 1).aemeasurable).2 inferInstance
  have hsum : ∑ x, statVec d V x = 1 := by
    unfold statVec
    rw [← ENNReal.toReal_sum fun x _ => measure_ne_top _ _, ← hnet, sum_measure_singleton,
      Finset.coe_univ, measure_univ, ENNReal.toReal_one]
  refine ⟨hprob, fun x => ENNReal.toReal_nonneg, hsum, funext fun y => ?_⟩
  have key : ∀ i : V, ∑ x, statVec d V x * ends (conf x + Pi.single i 1) y = statVec d V y := by
    intro i
    set T : (V → Bool) → Set (V → ℕ → Fin d × Bool) :=
      fun x => ⋃ k, {e | fwd k (conf x + Pi.single i 1) e = conf y} with hT
    have hTm : ∀ x, MeasurableSet (T x) := fun x =>
      MeasurableSet.iUnion fun k => measurable_fwd k _ (measurableSet_singleton _)
    set S := ⋃ x, T x ×ˢ ({x} : Set (V → Bool)) with hS
    have hSm : MeasurableSet S :=
      MeasurableSet.iUnion fun x => (hTm x).prod (measurableSet_singleton _)
    have hae : {ω | net.eta ω (1 + Pi.single i 1) = y}
        =ᵐ[net.lawF parityBits] (fun ω => (unused ω, net.eta ω 1)) ⁻¹' S := by
      have h : ∀ᵐ ω ∂net.lawF parityBits, ∀ i : V,
          ∃ k, fwd k (conf (net.eta ω 1) + Pi.single i 1) (unused ω)
            = conf (net.eta ω (1 + Pi.single i 1)) :=
        cond_absolutelyContinuous.ae_le (ae_forward (d := d) (V := V))
      filter_upwards [h] with ω hω
      refine propext ?_
      change net.eta ω (1 + Pi.single i 1) = y ↔ (unused ω, net.eta ω 1) ∈ S
      have hmem : (unused ω, net.eta ω 1) ∈ S ↔ unused ω ∈ T (net.eta ω 1) := by
        simp [hS, Set.mem_iUnion]
      obtain ⟨k0, hk0⟩ := hω i
      rw [hmem, hT, Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨k0, h ▸ hk0⟩
      · rintro ⟨k, hk⟩
        have h1 := monotone_stopped (conf (net.eta ω 1) + Pi.single i 1)
          (net.eta ω (1 + Pi.single i 1)) (le_max_left k0 k) hk0
        have h2 := monotone_stopped (conf (net.eta ω 1) + Pi.single i 1) y
          (le_max_right k0 k) hk
        exact conf_injective (h1.symm.trans h2)
    have hsrc : net.stat parityBits {y}
        = net.lawF parityBits {ω | net.eta ω (1 + Pi.single i 1) = y} := by
      have hbij : ShiftBijection net parityBits :=
        ShiftBijection_holds CountCocycle_holds (ShiftsPreserve_holds net parityBits) hmeas
      rw [← TerminalLawSourceFree_holds net parityBits hbij hmeas hstat htr (1 + Pi.single i 1),
        Measure.map_apply (measurable_eta _) (measurableSet_singleton _)]
      rfl
    have hpm : Measurable fun ω => (unused ω, net.eta ω 1) := by
      rw [hnet, unused_eta_eq]
      exact (measurable_future.prodMk measurable_bits0).comp measurable_Phi_one
    have hmain : net.stat parityBits {y}
        = ∑ x, stackLaw d V (T x) * net.stat parityBits {x} := by
      rw [hsrc, measure_congr hae, ← Measure.map_apply hpm hSm, map_unused_eta, hS,
        measure_iUnion _ fun x => (hTm x).prod (measurableSet_singleton _), tsum_fintype]
      · exact Finset.sum_congr rfl fun x _ => Measure.prod_prod _ _
      · intro x x' hxx
        exact Set.disjoint_left.2 fun p hp hp' => hxx (hp.2.symm.trans hp'.2)
    unfold statVec
    rw [← hnet, hmain, ENNReal.toReal_sum fun x _ =>
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, ends_eq, mul_comm]
  unfold driven
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.2 (Finset.card_pos.2 hV).ne'

end ArwThermodynamic.Sandpile
