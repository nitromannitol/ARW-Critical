/-
The gain of the marked edges: under the law given the minimality event, the mean number of
particles is at least half the volume and a ninth of the mean number of marked edges (`eq:gain`).
Lines of the text: l.227 of driven.tex.
-/
import HighDim.Strict.Pieces
import ArwStacks.ShiftBijection
import ArwStacks.SelectionProb
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve
import ArwStacks.AllMeasurable
import ArwStacks.BitLawsStationary
import ArwStacks.BNet

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim.Strict

/-- The terminal law is the law of the bits at time zero on the event of minimality. -/
private lemma Gain_stat {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (ν : Measure (Bits V)) (hstat : Stationary ν) (htr : net.Transient) :
    net.stat ν = Measure.map (fun (ω : Env A) (i : V) => ω.2 i 0) (net.lawG ν) := by
  have hm0 : Measurable fun (ω : Env A) (i : V) => ω.2 i 0 :=
    Measurable.of_eval fun i =>
      (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd)
  have hmeas : AllMeasurable net := AllMeasurable_holds net
  have hsp : ShiftsPreserve net ν := ShiftsPreserve_holds (net := net) (ν := ν)
  have hPhi : Measurable (net.Phi 1) :=
    (Bij.measure_inter_preimage_Phi (net := net) (ν := ν) CountCocycle_holds hsp hmeas hstat
      htr 1).1
  have hmap : Measure.map (net.Phi 1) (net.lawF ν) = net.lawG ν :=
    ShiftBijection_holds (net := net) (ν := ν) CountCocycle_holds hsp hmeas hstat htr 1
  rw [← hmap, Measure.map_map hm0 hPhi]
  unfold Net.stat
  congr 1
  funext ω i
  change ω.2 i (net.zsol ω 1 i) = ω.2 i (net.zsol ω 1 i + 0)
  rw [add_zero]

/-- A site has two letters, so the graph of the marked edges has degree at most two. -/
private lemma Gain_degree {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
    (head : ∀ i, A i → Option V) (f : ∀ i, A i × A i) (i : V) :
    (markG head f).degree i ≤ 2 := by
  have h1 : ∀ o : Option V, (Finset.univ.filter fun j => o = some j).card ≤ 1 := by
    intro o
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Option.some_injective _ (ha.symm.trans hb)
  have hsub : (markG head f).neighborFinset i ⊆
      (Finset.univ.filter fun j => head i (f i).1 = some j) ∪
        (Finset.univ.filter fun j => head i (f i).2 = some j) := by
    intro j hj
    rw [SimpleGraph.mem_neighborFinset] at hj
    simpa [Finset.mem_union, Finset.mem_filter, Points] using hj.2.1
  calc (markG head f).degree i = ((markG head f).neighborFinset i).card :=
        (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 := by
        have a := h1 (head i (f i).1)
        have b := h1 (head i (f i).2)
        omega

/-- The inequality for fixed letters, summed over the phases. -/
private lemma Gain_phases (s1 : Rising) (s2 : Forbids) (s3 : Matching) (s4 : Averaging)
    {V : Type} [Fintype V] [DecidableEq V] {A : V → Type} (net : Net V A) (e : Dirs A) :
    ∑ h : V → Bool, (if (e, par h) ∈ net.Gev then
        (Fintype.card V : ℝ) / 2 + (marks net.head (two e) : ℝ) / 9 else 0)
      ≤ ∑ h : V → Bool, (if (e, par h) ∈ net.Gev then ∑ i, bitReal (h i) else 0) := by
  set U : Finset (V → Bool) := Finset.univ.filter fun h => (e, par h) ∈ net.Gev with hU
  have hmem : ∀ h, h ∈ U ↔ (e, par h) ∈ net.Gev := fun h => by simp [hU]
  obtain ⟨M, hadj, hdisj, hcard⟩ := s3 V (markG net.head (two e))
    fun i => Gain_degree net.head (two e) i
  have havg := s4 V U M
    (fun h hh h' hle => (hmem h').2 (s1 V A net e h h' hle ((hmem h).1 hh)))
    (fun p hp => (hadj p hp).ne) hdisj
    (fun p hp h hh => s2 V A net e h p.1 p.2 (hadj p hp) ((hmem h).1 hh))
  have hmarks : (marks net.head (two e) : ℝ) / 9 ≤ (M.card : ℝ) / 3 := by
    have h3 : marks net.head (two e) ≤ 3 * M.card := by
      unfold marks
      exact hcard
    have h4 : (marks net.head (two e) : ℝ) ≤ 3 * (M.card : ℝ) := by exact_mod_cast h3
    linarith
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (U.card : ℝ) * _ ≤ ∑ h ∈ U, ∑ i, bitReal (h i)
  refine le_trans ?_ havg
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem Gain_holds : Gain := by
  intro s1 s2 s3 s4 d _ V
  set net := gridNet d V with hnet
  set ν : Measure (Bits V) := parityBits with hν
  have hstat : Stationary ν := (BitLawsStationary_holds V).2
  have htr : net.Transient := GridTransient_holds d V
  have : IsProbabilityMeasure ν := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law ν) := by unfold Net.law; infer_instance
  obtain ⟨hdet, -, hG⟩ :=
    (SelectionProb_holds (net := net) (ν := ν)) hstat htr
  have hG0 : net.law ν net.Gev ≠ 0 := by
    rw [hG]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have : IsProbabilityMeasure (net.lawG ν) := cond_isProbabilityMeasure hG0
  have hGm : MeasurableSet net.Gev := (AllMeasurable_holds net).2.1
  have hm0 : Measurable fun (ω : Env (fun _ : V => Fin d × Bool)) (i : V) => ω.2 i 0 :=
    Measurable.of_eval fun i =>
      (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd)
  -- the two functions
  set F : Env (fun _ : V => Fin d × Bool) → ℝ :=
    fun ω => (Fintype.card V : ℝ) / 2 + (marks net.head (two ω.1) : ℝ) / 9 with hF
  set S : Env (fun _ : V => Fin d × Bool) → ℝ := fun ω => ∑ i, bitReal (ω.2 i 0) with hS
  have htwo : Measurable fun ω : Env (fun _ : V => Fin d × Bool) => two ω.1 :=
    Measurable.of_eval fun i =>
      ((measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((measurable_pi_apply (-1 : ℤ)).comp ((measurable_pi_apply i).comp measurable_fst))
  have hMm : Measurable fun ω : Env (fun _ : V => Fin d × Bool) =>
      (marks net.head (two ω.1) : ℝ) :=
    (Measurable.of_discrete (f := fun t : V → (Fin d × Bool) × (Fin d × Bool) =>
      (marks net.head t : ℝ))).comp htwo
  have hFm : Measurable F := (hMm.div_const 9).const_add _
  have hSm : Measurable S :=
    (Measurable.of_discrete (f := fun t : V → Bool => ∑ i, bitReal (t i))).comp hm0
  have hFi : ∀ μ : Measure (Env (fun _ : V => Fin d × Bool)), IsFiniteMeasure μ →
      Integrable F μ := by
    intro μ _
    obtain ⟨C, hC⟩ := Finite.exists_le fun t : V → (Fin d × Bool) × (Fin d × Bool) =>
      ‖(Fintype.card V : ℝ) / 2 + (marks net.head t : ℝ) / 9‖
    exact Integrable.of_bound hFm.aestronglyMeasurable C (ae_of_all _ fun ω => hC (two ω.1))
  have hSi : ∀ μ : Measure (Env (fun _ : V => Fin d × Bool)), IsFiniteMeasure μ →
      Integrable S μ := by
    intro μ _
    obtain ⟨C, hC⟩ := Finite.exists_le fun t : V → Bool => ‖∑ i, bitReal (t i)‖
    exact Integrable.of_bound hSm.aestronglyMeasurable C
      (ae_of_all _ fun ω => hC fun i => ω.2 i 0)
  -- on the event, before normalizing
  have key : ∫ ω in net.Gev, F ω ∂net.law ν ≤ ∫ ω in net.Gev, S ω ∂net.law ν := by
    rw [← integral_indicator hGm, ← integral_indicator hGm]
    have i1 : Integrable (net.Gev.indicator F) (net.dirLaw.prod ν) :=
      (hFi (net.law ν) inferInstance).indicator hGm
    have i2 : Integrable (net.Gev.indicator S) (net.dirLaw.prod ν) :=
      (hSi (net.law ν) inferInstance).indicator hGm
    unfold Net.law
    rw [integral_prod _ i1, integral_prod _ i2]
    refine integral_mono i1.integral_prod_left i2.integral_prod_left fun e => ?_
    set π : Measure (V → Bool) :=
      Measure.infinitePi fun _ : V => (coin (1 / 2)).toMeasure with hπ
    have hpar : Measurable fun (h : V → Bool) => (par h : Bits V) :=
      Measurable.of_discrete
    have hνπ : ν = Measure.map (fun h : V → Bool => (par h : Bits V)) π := rfl
    have hsum : ∀ f : Env (fun _ : V => Fin d × Bool) → ℝ, Measurable f →
        ∫ b, net.Gev.indicator f (e, b) ∂ν
          = ∑ h : V → Bool, π.real {h} * net.Gev.indicator f (e, par h) := by
      intro f hf
      have hm' : AEStronglyMeasurable (fun b : Bits V => net.Gev.indicator f (e, b))
          (Measure.map (fun h : V → Bool => (par h : Bits V)) π) :=
        ((hf.indicator hGm).comp measurable_prodMk_left).aestronglyMeasurable
      rw [hνπ, integral_map hpar.aemeasurable hm', integral_fintype Integrable.of_finite]
      rfl
    obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ h : V → Bool, π.real {h} = c := by
      have hcoin : ∀ b : Bool, (coin (1 / 2)).toMeasure {b} = 2⁻¹ := by
        intro b
        have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
        have h3 : min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹ := by
          rw [h2]
          exact min_eq_left (by simp)
        rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton b)]
        cases b
        · change 1 - min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹
          rw [h3, ENNReal.one_sub_inv_two]
        · change min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹
          exact h3
      refine ⟨((2⁻¹ : ℝ≥0∞) ^ Fintype.card V).toReal, ENNReal.toReal_nonneg, fun h => ?_⟩
      rw [measureReal_def, hπ, Measure.infinitePi_eq_pi, Measure.pi_singleton,
        Finset.prod_congr rfl fun i _ => hcoin (h i), Finset.prod_const, Finset.card_univ]
    rw [hsum F hFm, hsum S hSm]
    simp only [hc, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have h0 : ∀ (h : V → Bool) (i : V), (par h : Bits V) i 0 = h i := by
      intro h i
      simp [par]
    simp only [Set.indicator_apply, hF, hS, h0]
    exact Gain_phases s1 s2 s3 s4 net e
  have key' : ∫ ω, F ω ∂net.lawG ν ≤ ∫ ω, S ω ∂net.lawG ν := by
    unfold Net.lawG ProbabilityTheory.cond
    rw [integral_smul_measure, integral_smul_measure]
    exact smul_le_smul_of_nonneg_left key ENNReal.toReal_nonneg
  have hL : ∫ ω, F ω ∂net.lawG ν = (V.card : ℝ) / 2
      + (∫ ω, (marks net.head (two ω.1) : ℝ) ∂net.lawG ν) / 9 := by
    have hi : Integrable (fun ω => (marks net.head (two ω.1) : ℝ)) (net.lawG ν) := by
      obtain ⟨C, hC⟩ := Finite.exists_le fun t : V → (Fin d × Bool) × (Fin d × Bool) =>
        ‖(marks net.head t : ℝ)‖
      exact Integrable.of_bound hMm.aestronglyMeasurable C (ae_of_all _ fun ω => hC (two ω.1))
    rw [hF, integral_add (integrable_const _) (hi.div_const 9), integral_const, probReal_univ,
      one_smul, integral_div, Fintype.card_coe]
  have hR : ∫ η, ∑ i, bitReal (η i) ∂net.stat ν = ∫ ω, S ω ∂net.lawG ν := by
    rw [Gain_stat net ν hstat htr, integral_map hm0.aemeasurable
      (Measurable.of_discrete (f := fun t : V → Bool =>
        ∑ i, bitReal (t i))).aestronglyMeasurable]
  rw [hL] at key'
  rw [hR]
  exact key'

end ArwHighDim.Strict

