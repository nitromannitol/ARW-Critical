/-
For the stochastic sandpile on a finite set of sites, tilting the coin that fixes the phase of the
bits at each site multiplies the probability of the event `G` by the generating function of the
number of occupied sites in the stationary configuration. The coins are the bits at index zero.
Given the coins, the stacks have the same law with or without the tilt, and the tilt changes the
weight of a pattern `y` of the coins by the factor `exp (t * occ y) / ((1 + exp t) / 2) ^ |V|`.
Without the tilt, the shift bijection carries the law conditioned on `F` to the law conditioned on
`G`, and under it the bits at index zero become the terminal configuration. The event `G` reads the
letters only through their destinations, so the stacks of letters may be replaced by stacks of
destinations.
-/
import HighDim.SSMPieces
import HighDim.Shared
import HighDim.TiltIdentity
import ArwStacks.SelectionProb
import ArwStacks.ShiftBijection
import ArwStacks.TerminalLawSourceFree
import ArwStacks.BitLawsStationary
import ArwStacks.AllMeasurable
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve
import Mathlib.Probability.ProductMeasure

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Independent coins, one at each site. -/
private noncomputable def coins (V : Type) (q : ℝ) : Measure (V → Bool) :=
  Measure.infinitePi fun _ : V => (coin q).toMeasure

/-- The bits that alternate, with the given values at index zero. -/
private def phase (h : V → Bool) : Bits V := fun i k => xor (h i) (decide (Odd k))

private def zeroIs (y : V → Bool) : Set (Bits V) := (fun b : Bits V => fun i => b i 0) ⁻¹' {y}

omit [DecidableEq V] in
private lemma measurableSet_zeroIs (y : V → Bool) : MeasurableSet (zeroIs y) :=
  (by fun_prop : Measurable fun b : Bits V => fun i => b i 0) (measurableSet_singleton y)

omit [DecidableEq V] in
private lemma measurable_phase : Measurable (phase (V := V)) := Measurable.of_discrete

omit [Fintype V] [DecidableEq V] in
private lemma isProbability_coins (q : ℝ) : IsProbabilityMeasure (coins V q) := by
  unfold coins
  infer_instance

omit [Fintype V] [DecidableEq V] in
private lemma bits_ssm (t : ℝ) :
    bitsT (V := V) ssmSite t = (coins V (tilt (1 / 2) t)).map phase :=
  (Measure.infinitePi_map_pi (fun _ : V => (coin (tilt (1 / 2) t)).toMeasure)
    (f := fun _ (h : Bool) (k : ℤ) => xor h (decide (Odd k)))
    fun _ => Measurable.of_discrete).symm

omit [Fintype V] [DecidableEq V] in
private lemma bits_parity : parityBits (V := V) = (coins V (1 / 2)).map phase := rfl

omit [DecidableEq V] in
/-- The tilted mass of a pattern of the coins. -/
private lemma coins_tilt (t : ℝ) (y : V → Bool) :
    (coins V (tilt (1 / 2) t) {y}).toReal * ((1 + Real.exp t) / 2) ^ Fintype.card V
      = (coins V (1 / 2) {y}).toReal * Real.exp (t * occ y) := by
  have ht := tilt_mem (s := 1 / 2) (by norm_num) (by norm_num) t
  have hc : (1 + Real.exp t) / 2 ≠ 0 := (by positivity : 0 < (1 + Real.exp t) / 2).ne'
  have htilt : tilt (1 / 2) t * ((1 + Real.exp t) / 2) = Real.exp t / 2 := by
    rw [tilt, show (1 : ℝ) - 1 / 2 + 1 / 2 * Real.exp t = (1 + Real.exp t) / 2 by ring,
      div_mul_cancel₀ _ hc]
    ring
  unfold coins
  rw [Measure.infinitePi_singleton_of_fintype, Measure.infinitePi_singleton_of_fintype,
    ENNReal.toReal_prod, ENNReal.toReal_prod, ← prod_exp, ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [coin_toReal ht.1 ht.2, coin_toReal (x := 1 / 2) (by norm_num) (by norm_num)]
  cases y i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sub_mul, htilt]
    ring
  · simp only [↓reduceIte]
    rw [htilt]
    ring

variable {A : V → Type} [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)]

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
/-- Given the coins, the law of the stacks of letters does not depend on the law of the coins. -/
private lemma slice (N : Net V A) (q : ℝ) {B : Set (Env A)} (hB : MeasurableSet B)
    (y : V → Bool) :
    N.law ((coins V q).map phase) (B ∩ Prod.snd ⁻¹' zeroIs y)
      = coins V q {y} * N.dirLaw {e | (e, phase y) ∈ B} := by
  have : IsProbabilityMeasure N.dirLaw := by unfold Net.dirLaw; infer_instance
  have := isProbability_coins (V := V) q
  have hm : N.law ((coins V q).map phase)
      = (N.dirLaw.prod (coins V q)).map (Prod.map id phase) := by
    rw [Net.law, ← Measure.map_prod_map _ _ measurable_id measurable_phase, Measure.map_id]
  have hpre : Prod.map id phase ⁻¹' (B ∩ Prod.snd ⁻¹' zeroIs y)
      = {e : Dirs A | (e, phase y) ∈ B} ×ˢ ({y} : Set (V → Bool)) := by
    ext ⟨e, c⟩
    have key : (fun i => phase c i 0) = c := funext fun i => by simp [phase]
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : (fun i => phase c i 0) = y := h2
      obtain rfl : c = y := key.symm.trans h2'
      exact ⟨h1, rfl⟩
    · rintro ⟨h1, h2⟩
      obtain rfl : c = y := h2
      exact ⟨h1, key⟩
  rw [hm, Measure.map_apply (measurable_id.prodMap measurable_phase)
    (hB.inter (measurable_snd (measurableSet_zeroIs y))), hpre, Measure.prod_prod, mul_comm]

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma sum_over (μ : Measure (Env A)) (G : Set (Env A)) :
    ∑ y, μ (G ∩ Prod.snd ⁻¹' zeroIs y) = μ G := by
  have hm : ∀ y : V → Bool, MeasurableSet (Prod.snd ⁻¹' zeroIs y : Set (Env A)) :=
    fun y => measurable_snd (measurableSet_zeroIs y)
  have h := sum_measure_preimage_singleton (μ := μ.restrict G) Finset.univ
    (f := fun ω : Env A => fun i => ω.2 i 0) fun y _ => hm y
  rw [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Set.inter_comm]
  exact (Measure.restrict_apply (hm y)).symm

/-- The destination of a letter. -/
private def dest (N : Net V A) (i : V) : A i → Letter V := N.head i

omit [∀ i, MeasurableSingletonClass (A i)] [∀ i, MeasurableSpace (A i)] in
private lemma sub_P (N : Net V A) : Sub N.P := by
  refine ⟨fun i j => Finset.sum_nonneg fun a _ => by split_ifs <;> positivity, fun i => ?_⟩
  show ∑ j, ∑ a, (if N.head i a = some j then ((N.p i) a).toReal else 0) ≤ 1
  rw [Finset.sum_comm]
  have h1 : ∑ a, ((N.p i) a).toReal = 1 := by
    have h := PMF.tsum_coe (N.p i)
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ a, h, ENNReal.toReal_one]
  rw [← h1]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases N.head i a with _ | k
  · simp
  · simp

omit [∀ i, MeasurableSingletonClass (A i)] [∀ i, MeasurableSpace (A i)] in
private lemma map_row (N : Net V A) (i : V) : (N.p i).map (dest N i) = rowPMF (N.P i) := by
  obtain ⟨h0, h1⟩ := sub_P N
  have hsome : ∀ j : V, (N.p i).map (dest N i) (some j : Letter V)
      = rowPMF (N.P i) (some j : Letter V) := by
    intro j
    rw [rowPMF_some (r := N.P i) (h0 i) (h1 i) j]
    refine (PMF.map_apply _ _ _).trans ?_
    rw [tsum_fintype]
    show _ = ENNReal.ofReal (∑ a, if N.head i a = some j then ((N.p i) a).toReal else 0)
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => by split_ifs <;> positivity]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h1 h2 h2
    · exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ a)).symm
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact ENNReal.ofReal_zero.symm
  have split : ∀ P : PMF (Letter V),
      P (none : Option V) + ∑ j : V, P (some j : Option V) = 1 := by
    intro P
    have h := PMF.tsum_coe P
    rw [tsum_fintype] at h
    exact (Fintype.sum_option fun b : Option V => P b).symm.trans h
  refine PMF.ext fun a => ?_
  rcases a with _ | j
  · have e1 := split ((N.p i).map (dest N i))
    have e2 := split (rowPMF (N.P i))
    rw [Finset.sum_congr rfl fun j _ => hsome j] at e1
    exact WithTop.add_right_cancel (ENNReal.sum_ne_top.2 fun j _ => PMF.apply_ne_top _ _)
      (e1.trans e2.symm)
  · exact hsome j

/-- The event `G` reads the letters only through their destinations. -/
private lemma law_dest (N : Net V A) (ν : Measure (Bits V)) [SFinite ν] :
    (net N.P).law ν (net N.P).Gev = N.law ν N.Gev := by
  have : IsProbabilityMeasure N.dirLaw := by unfold Net.dirLaw; infer_instance
  set g : Dirs A → Dirs (fun _ : V => Letter V) := fun e i k => dest N i (e i k) with hg_def
  have hg : Measurable g :=
    Measurable.of_eval fun i => Measurable.of_eval fun k =>
      (Measurable.of_discrete : Measurable (dest N i)).comp
        ((measurable_pi_apply k).comp (measurable_pi_apply i))
  have hrow : ∀ i, (N.p i).toMeasure.map (dest N i) = ((net N.P).p i).toMeasure := by
    intro i
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply Measurable.of_discrete hs,
      ← PMF.toMeasure_map_apply (dest N i) (N.p i) s Measurable.of_discrete hs, map_row]
    rfl
  have hinner : ∀ i, (Measure.infinitePi fun _ : ℤ => (N.p i).toMeasure).map
        (fun (s : ℤ → A i) k => dest N i (s k))
      = Measure.infinitePi fun _ : ℤ => ((net N.P).p i).toMeasure := by
    intro i
    rw [Measure.infinitePi_map_pi (fun _ : ℤ => (N.p i).toMeasure)
      (f := fun _ => dest N i) fun _ => Measurable.of_discrete]
    simp only [hrow]
  have hdir : N.dirLaw.map g = (net N.P).dirLaw := by
    unfold Net.dirLaw
    rw [hg_def, Measure.infinitePi_map_pi
      (fun i => Measure.infinitePi fun _ : ℤ => (N.p i).toMeasure)
      (f := fun i (s : ℤ → A i) k => dest N i (s k))
      fun i => Measurable.of_eval fun k =>
        (Measurable.of_discrete : Measurable (dest N i)).comp (measurable_pi_apply k)]
    simp only [hinner]
  have hlaw : (net N.P).law ν = (N.law ν).map (Prod.map g id) := by
    rw [Net.law, Net.law, ← hdir, ← Measure.map_prod_map _ _ hg measurable_id, Measure.map_id]
  rw [hlaw, Measure.map_apply (hg.prodMap measurable_id)
    (AllMeasurable_holds (net := net N.P)).2.1]
  rfl

end

theorem SSMTilt_holds : SSMTilt := by
  intro V _ _ A _ _ _ N htr t
  have hstat : Stationary (parityBits (V := V)) := (BitLawsStationary_holds V).2
  have hmeas := AllMeasurable_holds (net := N)
  obtain ⟨hdet, -, hG⟩ := SelectionProb_holds (net := N) hstat htr
  have hsp := ShiftsPreserve_holds (net := N) (ν := parityBits)
  have hbij := ShiftBijection_holds (net := N) (ν := parityBits) CountCocycle_holds hsp hmeas
  have hPhi := (Bij.measure_inter_preimage_Phi (net := N) CountCocycle_holds hsp hmeas hstat
    htr 0).1
  have hL := hbij hstat htr 0
  have hT := TerminalLawSourceFree_holds N parityBits hbij hmeas hstat htr 0
  have := hstat.prob
  have : IsProbabilityMeasure N.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (N.law parityBits) := by unfold Net.law; infer_instance
  have : IsFiniteMeasure (N.stat parityBits) := by unfold Net.stat Net.lawF; infer_instance
  have := isProbability_coins (V := V) (tilt (1 / 2) t)
  have : IsProbabilityMeasure ((coins V (tilt (1 / 2) t)).map phase) :=
    (Measure.isProbabilityMeasure_map_iff measurable_phase.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (N.law ((coins V (tilt (1 / 2) t)).map phase)) := by
    unfold Net.law
    infer_instance
  -- Without the tilt, the coins are distributed on `G` as the terminal configuration.
  have hslice : ∀ y : V → Bool,
      (N.law parityBits (N.Gev ∩ Prod.snd ⁻¹' zeroIs y)).toReal
        = (1 - N.P).det * (N.stat parityBits).real {y} := by
    intro y
    have heta : (fun ω : Env A => N.eta ω 0) = fun ω i => (N.Phi 0 ω).2 i 0 := by
      funext ω i
      simp [Net.eta, Net.Phi, ArwStacks.shift, shiftBits]
    have hm : Measurable fun ω : Env A => N.eta ω 0 := by
      rw [heta]
      exact (by fun_prop : Measurable fun ω : Env A => fun i => ω.2 i 0).comp hPhi
    have h1 : N.stat parityBits {y}
        = N.lawG parityBits (Prod.snd ⁻¹' zeroIs y) := by
      rw [← hT, ← hL, Measure.map_apply hm (measurableSet_singleton y),
        Measure.map_apply hPhi (measurable_snd (measurableSet_zeroIs y)), heta]
      rfl
    have h2 : N.lawG parityBits (Prod.snd ⁻¹' zeroIs y) * N.law parityBits N.Gev
        = N.law parityBits (N.Gev ∩ Prod.snd ⁻¹' zeroIs y) :=
      cond_mul_eq_inter hmeas.2.1 _ _
    rw [← h2, ← h1, hG, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdet.le, mul_comm]
    rfl
  have htilted : ∀ y : V → Bool,
      (N.law ((coins V (tilt (1 / 2) t)).map phase) (N.Gev ∩ Prod.snd ⁻¹' zeroIs y)).toReal
          * ((1 + Real.exp t) / 2) ^ Fintype.card V
        = Real.exp (t * occ y)
          * (N.law parityBits (N.Gev ∩ Prod.snd ⁻¹' zeroIs y)).toReal := by
    intro y
    rw [bits_parity, slice N _ hmeas.2.1, slice N _ hmeas.2.1, ENNReal.toReal_mul,
      ENNReal.toReal_mul, mul_right_comm, coins_tilt]
    ring
  show ((net N.P).law (bitsT ssmSite t) (net N.P).Gev).toReal
      * ((1 + Real.exp t) / 2) ^ Fintype.card V
    = (1 - N.P).det * ∫ η, Real.exp (t * occ η) ∂N.stat parityBits
  rw [bits_ssm, law_dest, ← sum_over _ N.Gev,
    ENNReal.toReal_sum fun y _ => measure_ne_top _ _, Finset.sum_mul,
    integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [htilted, hslice, smul_eq_mul]
  ring

end ArwHighDim
