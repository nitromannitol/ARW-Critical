/-
Added particles do not spoil what fixation gives on average and for the maximum: the Poisson field
with added particles is absolutely continuous with respect to the Poisson field, so both limits
follow from the same limits without added particles (l.220).
-/
import HighDim.Ident.Pieces
import ArwPoint.PoissonPot
import ArwStacks.GridRestrict
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

variable {d : ℕ}

private lemma sp_arrow_prob [NeZero d] : IsProbabilityMeasure (arrowMeasure d) := by
  have hd : (0 : ℝ) < 2 * d := by
    have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  have : IsProbabilityMeasure (arrowLaw d) := by
    refine ⟨?_⟩
    rw [arrowLaw, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    push_cast
    have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    field_simp
  unfold arrowMeasure
  infer_instance

/-- Resampling one coordinate of a product keeps the product. -/
private lemma sp_resample (π : Measure ℕ) [IsProbabilityMeasure π] (x : Site d) :
    ((Measure.infinitePi fun _ : Site d => π).prod π).map
        (fun q => Function.update q.1 x q.2)
      = Measure.infinitePi fun _ : Site d => π := by
  have hm : Measurable fun q : (Site d → ℕ) × ℕ => Function.update q.1 x q.2 := measurable_update'
  refine Measure.eq_infinitePi (μ := fun _ : Site d => π) fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun q : (Site d → ℕ) × ℕ => Function.update q.1 x q.2) ⁻¹' Set.pi s t
      = Set.pi (s.erase x) t ×ˢ (if x ∈ s then t x else Set.univ) := by
    ext ⟨ν, k⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i hi.2
        rwa [Function.update_of_ne hi.1] at this
      · split_ifs with hx
        · have := h x hx
          rwa [Function.update_self] at this
        · trivial
    · rintro ⟨h1, h2⟩ i hi
      by_cases hix : i = x
      · subst hix
        rw [Function.update_self]
        rwa [ite_eq_left hi] at h2
      · rw [Function.update_of_ne hix]
        exact h1 i ⟨hix, hi⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i]
  split_ifs with hx
  · rw [Finset.prod_erase_mul s (fun i => π (t i)) hx]
  · rw [measure_univ, mul_one, Finset.erase_eq_of_notMem hx]

private lemma sp_ac_one (p : ℝ≥0) (hp : 0 < p) (x : Site d) :
    (Measure.infinitePi fun _ : Site d => poissonMeasure p).map
        (fun ν => Function.update ν x (ν x + 2))
      ≪ Measure.infinitePi fun _ : Site d => poissonMeasure p := by
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have hm : Measurable fun ν : Site d → ℕ => Function.update ν x (ν x + 2) :=
    measurable_update'.comp (measurable_id.prodMk ((measurable_pi_apply x).add_const 2))
  have hu : Measurable fun q : (Site d → ℕ) × ℕ => Function.update q.1 x q.2 := measurable_update'
  rw [← sp_resample (poissonMeasure p) x, Measure.map_apply hu hN,
    Measure.prod_apply_symm (hu hN),
    lintegral_eq_zero_iff (measurable_measure_prodMk_right (hu hN))] at h0
  rw [Measure.map_apply hm hN]
  have h1 : ∀ k : ℕ, (Measure.infinitePi fun _ : Site d => poissonMeasure p)
      ((fun ν => (ν, k)) ⁻¹' ((fun q : (Site d → ℕ) × ℕ => Function.update q.1 x q.2) ⁻¹' N))
        = 0 := by
    intro k
    refine (ae_iff_of_countable.1 h0) k fun h => ?_
    have := poissonMeasure_real_singleton_pos k hp
    rw [measureReal_def, h] at this
    simp at this
  exact measure_mono_null (fun ν hν => Set.mem_iUnion.2 ⟨ν x + 2, hν⟩) (measure_iUnion_null h1)

private lemma sp_ac (p : ℝ≥0) (hp : 0 < p) (S : Finset (Site d)) :
    (Measure.infinitePi fun _ : Site d => poissonMeasure p).map
        (fun ν y => ν y + if y ∈ S then 2 else 0)
      ≪ Measure.infinitePi fun _ : Site d => poissonMeasure p := by
  induction S using Finset.induction with
  | empty =>
      simp only [Finset.notMem_empty, ite_false, add_zero]
      rw [Measure.map_id']
  | insert x S hx ih =>
      have hm : Measurable fun ν : Site d → ℕ => Function.update ν x (ν x + 2) :=
        measurable_update'.comp (measurable_id.prodMk ((measurable_pi_apply x).add_const 2))
      have hT : Measurable fun (ν : Site d → ℕ) y => ν y + if y ∈ S then 2 else 0 :=
        measurable_pi_iff.2 fun y => (measurable_pi_apply y).add_const _
      have e : (fun (ν : Site d → ℕ) y => ν y + if y ∈ insert x S then 2 else 0)
          = (fun ν => Function.update ν x (ν x + 2))
            ∘ fun ν y => ν y + if y ∈ S then 2 else 0 := by
        funext ν y
        by_cases h : y = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, ← Measure.map_map hm hT]
      exact (ih.map hm).trans (sp_ac_one p hp x)

private lemma sp_sets {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ν ≪ μ) (E : ℕ → Set α)
    (hE : Tendsto (fun n => μ (E n)) atTop (𝓝 0)) :
    Tendsto (fun n => ν (E n)) atTop (𝓝 0) := by
  have := tendsto_setLIntegral_zero (μ := μ) (f := ν.rnDeriv μ) (s := E) (l := atTop)
    (Measure.lintegral_rnDeriv_lt_top ν μ).ne hE
  simpa only [Measure.setLIntegral_rnDeriv h] using this

private lemma sp_fun {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] (h : ν ≪ μ) (f : ℕ → α → ℝ≥0∞) (hf : ∀ n, Measurable (f n))
    (h1 : ∀ n x, f n x ≤ 1) (h0 : Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, f n x ∂ν) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases htop : ε = ⊤
  · exact Eventually.of_forall fun n => htop ▸ le_top
  have hδ0 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  have hδt : ε / 2 ≠ ⊤ := ENNReal.div_ne_top htop two_ne_zero
  have hμ : Tendsto (fun n => μ {x | ε / 2 ≤ f n x}) atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.div_const (b := ε / 2) h0 (Or.inr hδ0)
    rw [ENNReal.zero_div] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => meas_ge_le_lintegral_div (hf n).aemeasurable hδ0 hδt
  have hν := ENNReal.tendsto_nhds_zero.1 (sp_sets h _ hμ) (ε / 2) (pos_iff_ne_zero.2 hδ0)
  filter_upwards [hν] with n hn
  have hs : MeasurableSet {x | ε / 2 ≤ f n x} := measurableSet_le measurable_const (hf n)
  calc ∫⁻ x, f n x ∂ν
      ≤ ∫⁻ x, ε / 2 + {x | ε / 2 ≤ f n x}.indicator 1 x ∂ν := by
        refine lintegral_mono fun x => ?_
        by_cases hx : ε / 2 ≤ f n x
        · rw [Set.indicator_of_mem (show x ∈ {x | ε / 2 ≤ f n x} from hx)]
          exact (h1 n x).trans le_add_self
        · exact (le_of_not_ge hx).trans le_self_add
    _ = ε / 2 + ν {x | ε / 2 ≤ f n x} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hs]
    _ ≤ ε / 2 + ε / 2 := add_le_add le_rfl hn
    _ = ε := ENNReal.add_halves ε

private lemma sp_box (n : ℕ) :
    nbox (0 : Site d) n = ArwDensity.shift d (fun _ => -(n : ℤ)) (cube d (2 * n + 1)) := by
  ext x
  simp only [nbox, ArwDensity.shift, Finset.mem_map_equiv, cube, Fintype.mem_piFinset,
    Finset.mem_Ico, Finset.mem_Icc, Pi.zero_apply, zero_sub, zero_add]
  refine forall_congr' fun i => ?_
  have e : (Equiv.addRight fun _ : Fin d => -(n : ℤ)).symm x i = x i + n := by simp
  rw [e]
  omega

private lemma sp_card (n : ℕ) : (nbox (0 : Site d) n).card = (2 * n + 1) ^ d := by
  have h : ∀ i : Fin d, (Finset.Icc ((0 : Site d) i - (n : ℤ)) ((0 : Site d) i + n)).card
      = 2 * n + 1 := by
    intro i
    rw [Int.card_Icc, Pi.zero_apply]
    omega
  rw [nbox, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => h i, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The stochastic sandpile makes at most as many jumps as the walks. -/
private lemma sp_walk [NeZero d] (hjl : JumpsLeWalk) (hweave : WeavePiece) (Q : Finset (Site d))
    (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (x : Site d) :
    sOdoV d Q (h, a) x ≤ walkOdo d Q h a x := by
  obtain ⟨-, harrow, hjumps, -⟩ := hweave d 1 one_pos
  have h1 : sOdoV d Q (h, a) x = (arwModel d 1).jumps Q h (weave (fun _ => false) a) x :=
    hjumps Q h a x
  have h2 := hjl d 1 Q h (weave (fun _ => false) a) (fun y _ => by
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 3 * m + 1)
      (fun i j hij => by simpa using hij) fun m => ?_
    show weaveSite false (a y) (3 * m + 1) ≠ none
    unfold weaveSite
    rw [ite_eq_right (by simp)]
    simp) x
  have h3 : (arwModel d 1).arrow (weave (fun _ => false) a) = a := by
    funext y k
    exact harrow _ a y k
  rw [h3] at h2
  rw [h1]
  exact h2

private lemma sp_meas_iSup {α : Type*} [MeasurableSpace α] (g : ℕ → α → ℕ∞)
    (h : ∀ n, Measurable (g n)) : Measurable fun x => ⨆ n, g n x := by
  refine measurable_to_countable' fun y => ?_
  have e : (fun x => ⨆ n, g n x) ⁻¹' {y}
      = (⋂ n, g n ⁻¹' Set.Iic y) ∩ ⋂ z < y, ⋃ n, g n ⁻¹' Set.Ioi z := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · rintro rfl
      exact ⟨fun n => le_iSup (fun n => g n x) n, fun z hz => lt_iSup_iff.1 hz⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm (iSup_le h1) (le_of_forall_lt fun z hz => lt_iSup_iff.2 (h2 z hz))
  rw [e]
  exact (MeasurableSet.iInter fun n => h n .of_discrete).inter
    (.iInter fun z => .iInter fun _ => .iUnion fun n => h n .of_discrete)

/-- The average part, without added particles. -/
private lemma sp_average [NeZero d] (hodo : SOdoFacts d) (p : ℝ≥0) (hfix : SFixates d p) :
    Tendsto (fun n : ℕ => ∫⁻ ω, (∑ x ∈ nbox (0 : Site d) n,
        min 1 (ENNReal.ofReal (((sOdoV d (nbox 0 n) ω x).toNat : ℝ) / (n : ℝ) ^ 2)))
          / (nbox (0 : Site d) n).card ∂sLaw d p) atTop (𝓝 0) := by
  have := sp_arrow_prob (d := d)
  have : IsProbabilityMeasure (sLaw d p) := by unfold sLaw; infer_instance
  set S : Site d → SStacks d → SStacks d := fun z => Prod.map (shiftCfg z) (shiftCfg z) with hSdef
  have hS : ∀ z, MeasurePreserving (S z) (sLaw d p) (sLaw d p) := by
    intro z
    refine MeasurePreserving.prod ⟨?_, ?_⟩ (hodo.law_shift z)
    · exact measurable_pi_iff.2 fun y => measurable_pi_apply _
    · exact infinitePi_comp_inj (poissonMeasure p) (fun y => y + z) (add_left_injective z)
  set H : ℕ → SStacks d → ℝ≥0∞ := fun n ω =>
    min 1 (ENNReal.ofReal (((sOdometer d ω 0).toNat : ℝ) / (n : ℝ) ^ 2)) with hH
  have hmeasO : Measurable fun ω : SStacks d => sOdometer d ω 0 := by
    simp only [hodo.cubes]
    exact sp_meas_iSup _ fun n => hodo.meas _ _
  have hHm : ∀ n, Measurable (H n) := fun n =>
    (Measurable.of_discrete (f := fun e : ℕ∞ =>
      min 1 (ENNReal.ofReal ((e.toNat : ℝ) / (n : ℝ) ^ 2)))).comp hmeasO
  have hH0 : Tendsto (fun n => ∫⁻ ω, H n ω ∂sLaw d p) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := sLaw d p) (F := H)
      (f := fun _ => 0) (fun _ => 1) hHm (fun n => Eventually.of_forall fun ω => min_le_left _ _)
      (by simp) (Eventually.of_forall fun ω => by
        have h1 : Tendsto (fun n : ℕ => ((sOdometer d ω 0).toNat : ℝ) / (n : ℝ) ^ 2)
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
        have h2 := ENNReal.tendsto_ofReal h1
        rw [ENNReal.ofReal_zero] at h2
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
          fun n => min_le_right _ _)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hH0 (fun _ => zero_le)
    fun n => ?_
  set g : Site d → SStacks d → ℝ≥0∞ := fun x ω =>
    min 1 (ENNReal.ofReal (((sOdoV d (nbox 0 n) ω x).toNat : ℝ) / (n : ℝ) ^ 2)) with hg
  have hgm : ∀ x, Measurable (g x) := fun x =>
    (Measurable.of_discrete (f := fun e : ℕ∞ =>
      min 1 (ENNReal.ofReal ((e.toNat : ℝ) / (n : ℝ) ^ 2)))).comp (hodo.meas _ x)
  have hgH : ∀ x, ∫⁻ ω, g x ω ∂sLaw d p ≤ ∫⁻ ω, H n ω ∂sLaw d p := by
    intro x
    rw [← (hS x).lintegral_comp (hHm n)]
    refine lintegral_mono_ae ?_
    have hae : ∀ᵐ ω ∂sLaw d p, sOdometer d (S x ω) 0 ≠ ⊤ :=
      (hS x).quasiMeasurePreserving.ae (p := fun ω => sOdometer d ω 0 ≠ ⊤) hfix
    filter_upwards [hae] with ω hω
    have h1 : sOdoV d (nbox 0 n) ω x ≤ sOdometer d (S x ω) 0 := by
      have h2 := hodo.translate x (nbox 0 n) ω.1 ω.2 0
      rw [zero_add] at h2
      rw [show ω = (ω.1, ω.2) from rfl, ← h2]
      exact le_iSup (fun V => sOdoV d V (S x ω) 0) _
    refine min_le_min le_rfl (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_right (by exact_mod_cast ENat.toNat_le_toNat h1 hω) (by positivity)
  have e : ∫⁻ ω, (∑ x ∈ nbox (0 : Site d) n, g x ω) / (nbox (0 : Site d) n).card ∂sLaw d p
      = (∫⁻ ω, ∑ x ∈ nbox (0 : Site d) n, g x ω ∂sLaw d p) / (nbox (0 : Site d) n).card := by
    simp only [div_eq_mul_inv]
    exact lintegral_mul_const _ (Finset.measurable_sum _ fun x _ => hgm x)
  show ∫⁻ ω, (∑ x ∈ nbox (0 : Site d) n, g x ω) / (nbox (0 : Site d) n).card ∂sLaw d p ≤ _
  rw [e, lintegral_finsetSum _ fun x _ => hgm x]
  refine ENNReal.div_le_of_le_mul ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => hgH x).trans ?_
  rw [nsmul_eq_mul, mul_comm]

/-- The maximum part, without added particles. -/
private lemma sp_max [NeZero d] (hd : 2 ≤ d) (hwalk : WalkConc) (hjl : JumpsLeWalk)
    (hgreen : GreenBasic) (hweave : WeavePiece) (hodo : SOdoFacts d) (p : ℝ≥0) :
    ∃ M : ℝ, 1 ≤ M ∧ Tendsto (fun n : ℕ => sLaw d p
      {ω | ∃ x ∈ nbox (0 : Site d) n,
        M * (n : ℝ) ^ 2 < ((sOdoV d (nbox 0 n) ω x).toNat : ℝ)}) atTop (𝓝 0) := by
  have := sp_arrow_prob (d := d)
  obtain ⟨C, hC, hG⟩ := hgreen d hd
  obtain ⟨c, hc, hW⟩ := hwalk d (by omega)
  have hp0 : (0 : ℝ) ≤ p := p.coe_nonneg
  set M : ℝ := 2 * (18 * C * p + 1) with hM
  have hCp : 0 ≤ C * p := mul_nonneg hC.le hp0
  have hM1 : 1 ≤ M := by
    rw [hM]
    nlinarith
  refine ⟨M, hM1, ?_⟩
  set b1 : ℝ := 1 / (6 * C) with hb1
  set b2 : ℝ := c * M / 24 with hb2
  have hb10 : 0 < b1 := by positivity
  have hb20 : 0 < b2 := by
    have : 0 < M := by linarith
    positivity
  set u : ℕ → ℝ := fun n =>
    (3 * (n : ℝ)) ^ d * Real.exp (-b1 * n) + (3 * (n : ℝ)) ^ d * (2 * Real.exp (-b2 * n)) with hu
  have hlim : ∀ b : ℝ, 0 < b →
      Tendsto (fun n : ℕ => (n : ℝ) ^ d * Real.exp (-b * n)) atTop (𝓝 0) := by
    intro b hb
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) b hb).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Real.rpow_natCast] using h
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h := ((hlim b1 hb10).const_mul ((3 : ℝ) ^ d)).add
      ((hlim b2 hb20).const_mul ((3 : ℝ) ^ d * 2))
    rw [mul_zero, mul_zero, add_zero] at h
    refine h.congr fun n => ?_
    simp only [hu, mul_pow]
    ring
  have hu' := ENNReal.tendsto_ofReal hu0
  rw [ENNReal.ofReal_zero] at hu'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set m : ℕ := 2 * n + 1 with hm
  set z : Site d := fun _ => -(n : ℤ) with hz
  set Q := ArwDensity.shift d z (cube d m) with hQ
  have hbox : nbox (0 : Site d) n = Q := sp_box n
  have hcard : (Q.card : ℝ) ≤ (3 * (n : ℝ)) ^ d := by
    rw [← hbox, sp_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hm1 : 1 ≤ m := by omega
  have hmR : (m : ℝ) = 2 * n + 1 := by
    rw [hm]
    push_cast
    ring
  have hL0 : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by rw [hmR]; linarith)
  have hL : Real.log (2 * (m : ℝ)) ≤ 6 * n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * m by rw [hmR]; linarith)
    rw [hmR] at this ⊢
    linarith
  set G : ℝ := C * Real.log (2 * (m : ℝ)) with hGdef
  have hG0 : 0 < G := mul_pos hC hL0
  obtain ⟨hpot, hgr⟩ := hG m hm1 z Q le_rfl
  have hCm : C * (m : ℝ) ^ 2 ≤ 9 * C * (n : ℝ) ^ 2 := by
    have : (m : ℝ) ^ 2 ≤ (3 * (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by rw [hmR]; linarith) 2
    nlinarith
  -- the potential of the particles, as a sum over the box
  have hsum : ∀ (x : Q) (f : Site d → ℝ),
      ∑ y ∈ Q, greenAt d Q x y * f y = ∑ i : Q, greenMat d Q x i * f i := by
    intro x f
    rw [← Finset.sum_coe_sort Q]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [greenAt, x.2, i.2]
  have hmv : ∀ (x : Q) (h : Site d → ℕ),
      meanVisits d Q h x = ∑ y ∈ Q, greenAt d Q x y * (h y : ℝ) := by
    intro x h
    rw [hsum x fun y => (h y : ℝ)]
    rfl
  have hg0 : ∀ (x : Q), ∀ y ∈ Q, 0 ≤ greenAt d Q x y ∧ greenAt d Q x y ≤ G := by
    intro x y hy
    have e : greenAt d Q x y = greenMat d Q x ⟨y, hy⟩ := by simp [greenAt, x.2, hy]
    rw [e]
    exact ⟨(hgr x ⟨y, hy⟩).1, (hgr x ⟨y, hy⟩).2.1.trans (hgr x ⟨y, hy⟩).2.2⟩
  have hg1 : ∀ x : Q, ∑ y ∈ Q, greenAt d Q x y ≤ C * (m : ℝ) ^ 2 := by
    intro x
    have h := hsum x fun _ => 1
    simp only [mul_one] at h
    rw [h]
    have h2 := hpot x
    simpa [pot, Matrix.mulVec, dotProduct] using h2
  set Bad : Set (Site d → ℕ) := ⋃ x : Q, {h | M * (n : ℝ) ^ 2 / 2 < meanVisits d Q h x} with hBad
  have hBadm : MeasurableSet Bad := by
    refine MeasurableSet.iUnion fun x => measurableSet_lt measurable_const ?_
    simp only [hmv]
    exact Finset.measurable_sum _ fun y _ =>
      (measurable_of_countable fun k : ℕ => greenAt d Q x y * (k : ℝ)).comp (measurable_pi_apply y)
  have hPBad : (Measure.infinitePi fun _ : Site d => poissonMeasure p) Bad
      ≤ (Q.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-b1 * n)) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    rw [← Fintype.card_coe Q, ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
    have htail := poisson_field_tail p Q (fun y => greenAt d Q x y) (1 / G)
      ((9 * C * p + 1) * (n : ℝ) ^ 2) (G * (C * (m : ℝ) ^ 2)) (by positivity)
      (fun y hy => by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (hg0 x y hy).1), one_div_mul_eq_div]
        exact (div_le_one hG0).2 (hg0 x y hy).2)
      (by
        refine (Finset.sum_le_sum (g := fun y => G * greenAt d Q x y) fun y hy => ?_).trans ?_
        · rw [sq]
          exact mul_le_mul_of_nonneg_right (hg0 x y hy).2 (hg0 x y hy).1
        · rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hg1 x) hG0.le)
    refine (measure_mono fun h hh => ?_).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
    · show (9 * C * p + 1) * (n : ℝ) ^ 2 ≤ ∑ y ∈ Q, greenAt d Q x y * ((h y : ℝ) - p)
      have hh' : M * (n : ℝ) ^ 2 / 2 < meanVisits d Q h x := hh
      rw [hmv] at hh'
      have e : ∑ y ∈ Q, greenAt d Q x y * ((h y : ℝ) - p)
          = (∑ y ∈ Q, greenAt d Q x y * (h y : ℝ)) - (∑ y ∈ Q, greenAt d Q x y) * p := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      have h2 := mul_le_mul_of_nonneg_right ((hg1 x).trans hCm) hp0
      rw [e]
      rw [hM] at hh'
      nlinarith
    · refine Real.exp_le_exp.2 ?_
      have e : -(1 / G) * ((9 * C * p + 1) * (n : ℝ) ^ 2)
            + p * (1 / G) ^ 2 * (G * (C * (m : ℝ) ^ 2))
          = (p * (C * (m : ℝ) ^ 2) - (9 * C * p + 1) * (n : ℝ) ^ 2) / G := by
        field_simp
        ring
      rw [e, div_le_iff₀ hG0]
      have h2 := mul_le_mul_of_nonneg_left hCm hp0
      have h3 : b1 * n * G ≤ (n : ℝ) ^ 2 := by
        have e2 : b1 * n * G = n * Real.log (2 * (m : ℝ)) / 6 := by
          rw [hb1, hGdef]
          field_simp
        rw [e2]
        nlinarith
      nlinarith
  set E : Set (SStacks d) := {ω | ∃ x ∈ Q, M * (n : ℝ) ^ 2 < ((sOdoV d Q ω x).toNat : ℝ)} with hE
  have hEm : MeasurableSet E := by
    have e : E = ⋃ x ∈ Q, {ω | M * (n : ℝ) ^ 2 < ((sOdoV d Q ω x).toNat : ℝ)} := by
      ext ω
      simp [hE]
    rw [e]
    refine Finset.measurableSet_biUnion _ fun x _ => measurableSet_lt measurable_const ?_
    exact (Measurable.of_discrete (f := fun e : ℕ∞ => (e.toNat : ℝ))).comp (hodo.meas Q x)
  rw [hbox]
  show sLaw d p E ≤ ENNReal.ofReal (u n)
  have h1 : sLaw d p (E ∩ Prod.fst ⁻¹' Bad)
      ≤ ENNReal.ofReal ((3 * (n : ℝ)) ^ d * Real.exp (-b1 * n)) := by
    refine (measure_mono Set.inter_subset_right).trans ?_
    rw [← Set.prod_univ, sLaw, Measure.prod_prod, measure_univ, mul_one]
    refine hPBad.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hcard) le_rfl
  have h2 : sLaw d p (E \ Prod.fst ⁻¹' Bad)
      ≤ ENNReal.ofReal ((3 * (n : ℝ)) ^ d * (2 * Real.exp (-b2 * n))) := by
    rw [sLaw, Measure.prod_apply (hEm.diff (measurable_fst hBadm))]
    refine (lintegral_mono (g := fun _ =>
      ENNReal.ofReal ((3 * (n : ℝ)) ^ d * (2 * Real.exp (-b2 * n)))) fun h => ?_).trans
      (by rw [lintegral_const, measure_univ, mul_one])
    by_cases hh : h ∈ Bad
    · have : Prod.mk h ⁻¹' (E \ Prod.fst ⁻¹' Bad) = ∅ := by
        ext a
        simp [hh]
      rw [this, measure_empty]
      exact zero_le
    set t : ℝ := M * (n : ℝ) ^ 2 / 2 with ht
    have ht0 : 0 < t := by
      have : 0 < M := by linarith
      positivity
    have hsub : Prod.mk h ⁻¹' (E \ Prod.fst ⁻¹' Bad)
        ⊆ ⋃ x : Q, {a | ∀ k : ℕ, walkOdo d Q h a x = k → t ≤ |(k : ℝ) - meanVisits d Q h x|} := by
      rintro a ⟨⟨x, hx, hbig⟩, -⟩
      refine Set.mem_iUnion.2 ⟨⟨x, hx⟩, fun k hk => ?_⟩
      have hle : (sOdoV d Q (h, a) x).toNat ≤ k :=
        ENat.toNat_le_of_le_natCast ((sp_walk hjl hweave Q h a x).trans_eq hk)
      have hleR : ((sOdoV d Q (h, a) x).toNat : ℝ) ≤ k := by exact_mod_cast hle
      have hw : meanVisits d Q h ⟨x, hx⟩ ≤ t :=
        not_lt.1 fun hlt => hh (Set.mem_iUnion.2 ⟨⟨x, hx⟩, hlt⟩)
      refine le_trans ?_ (le_abs_self _)
      rw [ht] at hw ⊢
      linarith
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    have hx : ∀ x : Q,
        arrowMeasure d {a | ∀ k : ℕ, walkOdo d Q h a x = k → t ≤ |(k : ℝ) - meanVisits d Q h x|}
          ≤ ENNReal.ofReal (2 * Real.exp (-b2 * n)) := by
      intro x
      refine (hW m hm1 z h x t ht0).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [gBound_of_two_le hd]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
      have hw0 : 0 ≤ meanVisits d Q h x := by
        rw [hmv]
        exact Finset.sum_nonneg fun y hy => mul_nonneg (hg0 x y hy).1 (Nat.cast_nonneg _)
      have hw : meanVisits d Q h x ≤ t :=
        not_lt.1 fun hlt => hh (Set.mem_iUnion.2 ⟨x, hlt⟩)
      have hden : 0 < Real.log (2 * (m : ℝ)) * (meanVisits d Q h x + t) :=
        mul_pos hL0 (by linarith)
      show -c * t ^ 2 / (Real.log (2 * (m : ℝ)) * (meanVisits d Q h x + t)) ≤ -b2 * n
      rw [div_le_iff₀ hden]
      have h3 : Real.log (2 * (m : ℝ)) * (meanVisits d Q h x + t) ≤ 6 * n * (2 * t) :=
        mul_le_mul hL (by linarith) (by linarith) (by positivity)
      have h4 : b2 * n * (6 * n * (2 * t)) = c * t ^ 2 := by
        rw [hb2, ht]
        ring
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ b2 * n by positivity)
      nlinarith
    refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => hx x).trans ?_
    rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ENNReal.ofReal_mul (p := (3 * (n : ℝ)) ^ d)
      (by positivity), ← ENNReal.ofReal_natCast]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hcard) le_rfl
  refine (measure_le_inter_add_sdiff _ E (Prod.fst ⁻¹' Bad)).trans ?_
  rw [hu]
  dsimp only
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add h1 h2

/-- **SuperProb.** -/
theorem SuperProb_holds : SuperProb := by
  intro hwalk hjl hgreen hweave hodo d _ hd p hp hfix k
  have := sp_arrow_prob (d := d)
  have : IsProbabilityMeasure (sLaw d p) := by unfold sLaw; infer_instance
  set F : (Site d → ℕ) → (Site d → ℕ) := fun ν y => ν y + if y ∈ nbox (0 : Site d) k then 2 else 0
    with hF
  set T : SStacks d → SStacks d := Prod.map F id with hT
  have hFm : Measurable F := measurable_pi_iff.2 fun y => (measurable_pi_apply y).add_const _
  have hTm : Measurable T := hFm.prodMap measurable_id
  have hac : (sLaw d p).map T ≪ sLaw d p := by
    have e : (sLaw d p).map T = ((Measure.infinitePi fun _ : Site d => poissonMeasure p).map F).prod
        (arrowMeasure d) := by
      have h := Measure.map_prod_map (Measure.infinitePi fun _ : Site d => poissonMeasure p)
        (arrowMeasure d) hFm measurable_id
      rw [Measure.map_id] at h
      exact h.symm
    rw [e]
    exact (sp_ac p hp _).prod Measure.AbsolutelyContinuous.rfl
  have hadd : ∀ (n : ℕ) (ω : SStacks d) (x : Site d),
      addedOdo d k n ω x = (sOdoV d (nbox 0 n) (T ω) x).toNat := fun n ω x => rfl
  refine ⟨?_, ?_⟩
  · set f : ℕ → SStacks d → ℝ≥0∞ := fun n ω => (∑ x ∈ nbox (0 : Site d) n,
      min 1 (ENNReal.ofReal (((sOdoV d (nbox 0 n) ω x).toNat : ℝ) / (n : ℝ) ^ 2)))
        / (nbox (0 : Site d) n).card with hf
    have hfm : ∀ n, Measurable (f n) := fun n => by
      refine Measurable.div_const (Finset.measurable_sum _ fun x _ => ?_) _
      exact (Measurable.of_discrete (f := fun e : ℕ∞ =>
        min 1 (ENNReal.ofReal ((e.toNat : ℝ) / (n : ℝ) ^ 2)))).comp ((hodo d).meas _ x)
    have hf1 : ∀ n ω, f n ω ≤ 1 := fun n ω => by
      refine ENNReal.div_le_of_le_mul ?_
      rw [one_mul]
      refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => min_le_left _ _).trans ?_
      rw [nsmul_eq_mul, mul_one]
    have h := sp_fun hac f hfm hf1 (sp_average (hodo d) p hfix)
    refine h.congr fun n => ?_
    rw [lintegral_map (hfm n) hTm]
    rfl
  · obtain ⟨M, hM1, hM⟩ := sp_max hd hwalk hjl hgreen hweave (hodo d) p
    refine ⟨M, hM1, ?_⟩
    have h := sp_sets hac _ hM
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => ?_
    exact Measure.le_map_apply hTm.aemeasurable {ω : SStacks d | ∃ x ∈ nbox (0 : Site d) n,
      M * (n : ℝ) ^ 2 < ((sOdoV d (nbox 0 n) ω x).toNat : ℝ)}

end ArwHighDim
