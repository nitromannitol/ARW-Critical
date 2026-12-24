/-
From the discrete maps to the limit (lines 1093 to 1098 and 1588 to 1590).

The coupling at level `i` gives a law of the map of the given stacks together with the maps of the
independent stacks at the translated inputs. Its two marginals tend to the law of the limiting map
and to the product of copies of that law; a subsequential limit of the joint law exists. The
disagreement at rational inputs near the boxes is controlled by the oscillation estimate in the
independent stacks and passes to the limit on open sets; the maps at real inputs are limits of the
values at rational inputs.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import PairedD1.LimitFamily.ScaleFacts
import PairedD1.LimitFamily.Measurability

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

/-! ### Weak convergence on a countable product from the finite sets of coordinates -/

lemma LimitCouplingPiece_tight {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : ℕ → ProbabilityMeasure X) (ν' : ProbabilityMeasure X)
    (h : Tendsto ν atTop (𝓝 ν')) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ∀ n, (ν n : Measure X) Kᶜ ≤ ε := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have hc : IsCompact (closure (Set.range ν)) :=
    h.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) h.isCompact_insert_range.isClosed)
  obtain ⟨K, hK, hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_of_isCompact_closure hc) ε hε
  exact ⟨K, hK, fun n => hb _ ⟨ν n, Set.mem_range_self n, rfl⟩⟩

lemma LimitCouplingPiece_conv {ι : Type*} [Countable ι]
    (ν : ℕ → ProbabilityMeasure (ι → ℝ × ℝ)) (ν' : ProbabilityMeasure (ι → ℝ × ℝ))
    (h : ∀ s : Finset ι, Tendsto
      (fun n => (ν n).map s.restrict) atTop
      (𝓝 (ν'.map s.restrict))) :
    Tendsto ν atTop (𝓝 ν') := by
  classical
  -- each coordinate converges
  have hcoord : ∀ i : ι, ∃ μ' : ProbabilityMeasure (ℝ × ℝ), Tendsto
      (fun n => (ν n).map (fun d => d i)) atTop
      (𝓝 μ') := by
    intro i
    let ev : (({i} : Finset ι) → ℝ × ℝ) → ℝ × ℝ := fun v => v ⟨i, Finset.mem_singleton_self i⟩
    have hev : Continuous ev := continuous_apply _
    have := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h {i}) hev
    refine ⟨_, this.congr fun n => ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hev.measurable (Finset.measurable_restrict _)]
    rfl
  -- hence the family is tight
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (ι → ℝ × ℝ)) : Measure (ι → ℝ × ℝ)) | μ ∈ Set.range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ι
    have hK : ∀ i : ι, ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ n,
        (((ν n).map (fun d => d i) :
          ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) Kᶜ ≤ δ i := by
      intro i
      obtain ⟨μ', hμ'⟩ := hcoord i
      exact LimitCouplingPiece_tight _ μ' hμ' (δ i) (ENNReal.coe_pos.2 (hδ i))
    choose K hKc hKb using hK
    refine ⟨Set.univ.pi K, isCompact_univ_pi hKc, ?_⟩
    rintro μ ⟨μ₀, ⟨n, rfl⟩, rfl⟩
    have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ i, (fun d : ι → ℝ × ℝ => d i) ⁻¹' (K i)ᶜ := by
      intro d hd
      simp only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hd
      obtain ⟨i, hi⟩ := hd
      exact Set.mem_iUnion.2 ⟨i, hi⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) hsum.le
    have := hKb i n
    rwa [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_pi_apply i) (hKc i).measurableSet.compl] at this
  have hc : IsCompact (closure (Set.range ν)) := isCompact_closure_of_isTightMeasureSet htight
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a, _, ms, hms, hlim⟩ := hc.tendsto_subseq (x := fun n => ν (ns n))
    fun n => subset_closure (Set.mem_range_self _)
  refine ⟨ms, ?_⟩
  have ha : a = ν' := by
    have hfd : ∀ s : Finset ι, (a : Measure (ι → ℝ × ℝ)).map s.restrict
        = (ν' : Measure (ι → ℝ × ℝ)).map s.restrict := by
      intro s
      have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
        (Finset.continuous_restrict (A := fun _ : ι => ℝ × ℝ) s)
      have h2 := (h s).comp (hns.comp hms.tendsto_atTop)
      have h3 := tendsto_nhds_unique h1 h2
      have h4 := congrArg ProbabilityMeasure.toMeasure h3
      simpa only [ProbabilityMeasure.toMeasure_map] using h4
    apply ProbabilityMeasure.toMeasure_injective
    exact IsProjectiveLimit.unique
      (P := fun s : Finset ι => (ν' : Measure (ι → ℝ × ℝ)).map s.restrict)
      (μ := (a : Measure (ι → ℝ × ℝ))) (ν := (ν' : Measure (ι → ℝ × ℝ))) hfd fun _ => rfl
  rwa [ha] at hlim

/-! ### The inputs in the units of the interval -/

lemma LimitCouplingPiece_near (D B τ : ℕ → ℝ) (ρ v δ : ℝ) (hδ : 0 < δ)
    (hD : ∀ᶠ j in atTop, 0 < D j) (hB : ∀ᶠ j in atTop, 0 < B j)
    (hρ : Tendsto (fun j => D j / B j) atTop (𝓝 ρ)) (hτ : Tendsto τ atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ z : ℤ, |(z : ℝ) / D j - v| ≤ τ j → |(z : ℝ) - v * ρ * B j| ≤ δ * B j := by
  have h1 : Tendsto (fun j => τ j * |D j / B j| + |v| * |D j / B j - ρ|) atTop
      (𝓝 (0 * |ρ| + |v| * |ρ - ρ|)) :=
    (hτ.mul hρ.abs).add ((hρ.sub_const ρ).abs.const_mul _)
  rw [sub_self, abs_zero, mul_zero, zero_mul, add_zero] at h1
  filter_upwards [hD, hB, h1.eventually (gt_mem_nhds hδ)] with j hDj hBj hj z hz
  have h2 : (z : ℝ) / B j - v * ρ
      = ((z : ℝ) / D j - v) * (D j / B j) + v * (D j / B j - ρ) := by
    field_simp
    ring
  have h3 : |(z : ℝ) / B j - v * ρ| ≤ δ := by
    rw [h2]
    refine (abs_add_le _ _).trans (le_trans ?_ hj.le)
    rw [abs_mul, abs_mul v]
    exact add_le_add (mul_le_mul_of_nonneg_right hz (abs_nonneg _)) le_rfl
  have h4 : (z : ℝ) - v * ρ * B j = ((z : ℝ) / B j - v * ρ) * B j := by
    field_simp
  rw [h4, abs_mul, abs_of_pos hBj]
  exact mul_le_mul_of_nonneg_right h3 hBj.le

lemma LimitCouplingPiece_floor (D v : ℝ) (hD : 0 < D) : |(⌊D * v⌋ : ℝ) / D - v| ≤ 1 / D := by
  have h1 := Int.floor_le (D * v)
  have h2 := Int.sub_one_lt_floor (D * v)
  have h3 : (⌊D * v⌋ : ℝ) / D - v = ((⌊D * v⌋ : ℝ) - D * v) / D := by
    field_simp
  rw [h3, abs_div, abs_of_pos hD]
  refine div_le_div_of_nonneg_right ?_ hD.le
  rw [abs_le]
  constructor <;> linarith

lemma LimitCouplingPiece_below (a : ℝ) (n : ℕ) : |(below a n : ℝ) - a| ≤ (1 / 2 : ℝ) ^ n := by
  have h1 := Int.ceil_lt_add_one (a * 2 ^ n)
  have h2 := Int.le_ceil (a * 2 ^ n)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : (below a n : ℝ) - a = (((⌈a * 2 ^ n⌉ : ℝ) - 1) - a * 2 ^ n) / 2 ^ n := by
    unfold below
    push_cast
    field_simp
  rw [h3, abs_div, abs_of_pos h2n, one_div, inv_pow, ← one_div]
  refine div_le_div_of_nonneg_right ?_ h2n.le
  rw [abs_le]
  constructor <;> linarith

lemma LimitCouplingPiece_bigger {p p' z aff : ℝ × ℝ} {U e : ℝ} (hU : 0 < U)
    (h1 : |z.1 / U - aff.1| ≤ e) (h2 : |z.2 / U - aff.2| ≤ e) :
    bigger (((p + z).1 / U, (p + z).2 / U) - ((p'.1 / U, p'.2 / U) + aff))
      ≤ bigger (p - p') / U + e := by
  have key : ∀ x y w t : ℝ, |w / U - t| ≤ e → |(x + w) / U - (y / U + t)| ≤ |x - y| / U + e := by
    intro x y w t h
    have h3 : (x + w) / U - (y / U + t) = (x - y) / U + (w / U - t) := by ring
    rw [h3]
    refine (abs_add_le _ _).trans (add_le_add ?_ h)
    rw [abs_div, abs_of_pos hU]
  unfold bigger
  refine max_le ?_ ?_
  · refine (key _ _ _ _ h1).trans (add_le_add (div_le_div_of_nonneg_right ?_ hU.le) le_rfl)
    exact le_max_left _ _
  · refine (key _ _ _ _ h2).trans (add_le_add (div_le_div_of_nonneg_right ?_ hU.le) le_rfl)
    exact le_max_right _ _

/-! ### The proof -/

set_option maxHeartbeats 1600000 in
theorem LimitCouplingPiece_holds (𝓜 : Set Model) : LimitCouplingPiece 𝓜 := by
  intro hOsc _ _ lam b B κ q S hS φ hφ Ω _ P _ F G R hlim l hl K α γ h p _ hp g hg θ hag
  classical
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hlawP : IsProbabilityMeasure (lawLeft lam) := by
    unfold lawLeft
    infer_instance
  -- the levels and the couplings
  obtain ⟨t, ht, hagt⟩ := extraction_forall_of_eventually
    (P := fun m k => DiscAgree lam (θ (φ k)) S (φ k) l α γ h g p (1 / ((m : ℝ) + 1)))
    fun m => hag _ (by positivity)
  set ψ : ℕ → ℕ := fun m => φ (t m) with hψdef
  have hψ : StrictMono ψ := hφ.comp ht
  have hagψ : ∀ m, DiscAgree lam (θ (ψ m)) S (ψ m) l α γ h g p (1 / ((m : ℝ) + 1)) := hagt
  choose Ω' mΩ' μ ω₀ W da dc z hprob hω₀ hW _ _ _ hlaw0 hlawW hind hbad using hagψ
  -- the discrete maps
  set sites : ℕ → ℕ := fun i => ⌊(S.n i : ℚ) * l⌋.toNat with hsites
  set D : ℕ → ℝ := fun i => S.inUnit i with hDdef
  set U : ℕ → ℝ := fun i => S.unit i with hUdef
  let f : ℕ → LineEnv → MapData := fun i ω p => disc lam (θ i) S i ⟨0, l, hl, p.1, p.2⟩ ω
  let aff : Fin K → ℝ × ℝ := fun k => ((α k - γ k) / l, (γ k - α k) / l)
  let gm : Fin K → ℕ → LineEnv → MapData := fun k i ω p =>
    disc lam (θ i) S i ⟨0, l, hl, p.1 - α k, p.2 - γ k⟩ ω + aff k
  have hdisc : ∀ (i : ℕ) (a c : ℤ) (ω : LineEnv), discAt lam (θ i) S i 0 l a c ω
      = ((resp lam (θ i) ω 0 (sites i) a c).1 / U i,
        (resp lam (θ i) ω 0 (sites i) a c).2 / U i) := by
    intro i a c ω
    unfold discAt
    simp only [mul_zero, Int.floor_zero, sub_zero, hsites, hUdef]
  have hmeasdisc : ∀ (i : ℕ) (a c : ℤ), Measurable fun ω => discAt lam (θ i) S i 0 l a c ω := by
    intro i a c
    simp only [hdisc]
    have hr := ArwHyper.L1bAux.measurable_resp lam (θ i) 0 (sites i) a c
    exact (hr.fst.div_const _).prodMk (hr.snd.div_const _)
  have hf : ∀ i, Measurable (f i) := fun i =>
    measurable_pi_iff.2 fun p => hmeasdisc i _ _
  have hgm : ∀ k i, Measurable (gm k i) := fun k i =>
    measurable_pi_iff.2 fun p => (hmeasdisc i _ _).add_const _
  -- the limiting map
  have hdata : Measurable (dataOf F G 0 l) := by
    refine measurable_pi_iff.2 fun p => ?_
    have hpair : Measurable fun ω : Ω => (((p.1 : ℝ), (p.2 : ℝ)), ω) :=
      measurable_const.prodMk measurable_id
    exact ((hlim.measF 0 l hl).comp hpair).prodMk ((hlim.measG 0 l hl).comp hpair)
  let ML : ProbabilityMeasure MapData :=
    ⟨P.map (dataOf F G 0 l), inferInstance⟩
  let ν₀ : ℕ → ProbabilityMeasure MapData := fun m =>
    ⟨(lawLeft lam).map (f (ψ m)), inferInstance⟩
  let ν : Fin K → ℕ → ProbabilityMeasure MapData := fun k m =>
    ⟨(lawLeft lam).map (gm k (ψ m)), inferInstance⟩
  -- convergence in law of finitely many coordinates
  have hfin : ∀ (s : Finset (ℚ × ℚ)) (a₀ c₀ : ℝ)
      (u : BoundedContinuousFunction (s → ℝ × ℝ) ℝ) (w : s → ℝ × ℝ),
      Tendsto (fun m => ∫ ω, u (fun p => disc lam (θ (ψ m)) S (ψ m)
          ⟨0, l, hl, (p.1.1 : ℝ) - a₀, (p.1.2 : ℝ) - c₀⟩ ω + w p) ∂lawLeft lam) atTop
        (𝓝 (∫ ω, u (fun p => val F G ⟨0, l, hl, (p.1.1 : ℝ) - a₀, (p.1.2 : ℝ) - c₀⟩ ω + w p)
          ∂P)) := by
    intro s a₀ c₀ u w
    let e := s.equivFin
    let T : C(Fin s.card → ℝ × ℝ, s → ℝ × ℝ) :=
      ⟨fun v p => v (e p) + w p, continuous_pi fun p => (continuous_apply _).add continuous_const⟩
    have h1 := (hlim.anyPhase θ s.card
      (fun j => ⟨0, l, hl, ((e.symm j).1.1 : ℝ) - a₀, ((e.symm j).1.2 : ℝ) - c₀⟩)
      (u.compContinuous T)).comp ht.tendsto_atTop
    have hT : ∀ V : s → ℝ × ℝ, (fun p => V (e.symm (e p)) + w p) = fun p => V p + w p := by
      intro V
      funext p
      rw [e.symm_apply_apply]
    have h2 : ∀ V : s → ℝ × ℝ,
        (u.compContinuous T) (fun j => V (e.symm j)) = u (fun p => V p + w p) := by
      intro V
      change u (fun p => V (e.symm (e p)) + w p) = _
      rw [hT V]
    refine (h1.congr fun m => ?_).trans_eq (congrArg 𝓝 ?_)
    · exact integral_congr_ae (Eventually.of_forall fun ω => h2 fun p =>
        disc lam (θ (ψ m)) S (ψ m) ⟨0, l, hl, (p.1.1 : ℝ) - a₀, (p.1.2 : ℝ) - c₀⟩ ω)
    · exact integral_congr_ae (Eventually.of_forall fun ω => h2 fun p =>
        val F G ⟨0, l, hl, (p.1.1 : ℝ) - a₀, (p.1.2 : ℝ) - c₀⟩ ω)
  have hν₀ : Tendsto ν₀ atTop (𝓝 ML) := by
    refine LimitCouplingPiece_conv ν₀ ML fun s => ?_
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro u
    have hr : Measurable (s.restrict (π := fun _ : ℚ × ℚ => ℝ × ℝ)) := Finset.measurable_restrict s
    have h1 := hfin s 0 0 u 0
    simp only [sub_zero, Pi.zero_apply, add_zero] at h1
    have e1 : ∀ m, ∫ v, u v ∂(((ν₀ m).map s.restrict :
          ProbabilityMeasure (s → ℝ × ℝ)) : Measure (s → ℝ × ℝ))
        = ∫ ω, u (s.restrict (f (ψ m) ω)) ∂lawLeft lam := by
      intro m
      rw [ProbabilityMeasure.toMeasure_map]
      change ∫ v, u v ∂(((lawLeft lam).map (f (ψ m))).map s.restrict) = _
      rw [Measure.map_map hr (hf _), integral_map (hr.comp (hf _)).aemeasurable
        u.continuous.aestronglyMeasurable]
      rfl
    have e2 : ∫ v, u v ∂((ML.map s.restrict :
          ProbabilityMeasure (s → ℝ × ℝ)) : Measure (s → ℝ × ℝ))
        = ∫ ω, u (s.restrict (dataOf F G 0 l ω)) ∂P := by
      rw [ProbabilityMeasure.toMeasure_map]
      change ∫ v, u v ∂((P.map (dataOf F G 0 l)).map s.restrict) = _
      rw [Measure.map_map hr hdata, integral_map (hr.comp hdata).aemeasurable
        u.continuous.aestronglyMeasurable]
      rfl
    simp only [e1, e2]
    exact h1
  have hν : ∀ k, Tendsto (ν k) atTop (𝓝 ML) := by
    intro k
    refine LimitCouplingPiece_conv (ν k) ML fun s => ?_
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro u
    have hr : Measurable (s.restrict (π := fun _ : ℚ × ℚ => ℝ × ℝ)) := Finset.measurable_restrict s
    have h1 := hfin s (α k) (γ k) u fun _ => aff k
    have e1 : ∀ m, ∫ v, u v ∂(((ν k m).map s.restrict :
          ProbabilityMeasure (s → ℝ × ℝ)) : Measure (s → ℝ × ℝ))
        = ∫ ω, u (s.restrict (gm k (ψ m) ω)) ∂lawLeft lam := by
      intro m
      rw [ProbabilityMeasure.toMeasure_map]
      change ∫ v, u v ∂(((lawLeft lam).map (gm k (ψ m))).map s.restrict) = _
      rw [Measure.map_map hr (hgm _ _), integral_map (hr.comp (hgm _ _)).aemeasurable
        u.continuous.aestronglyMeasurable]
      rfl
    have e2 : ∫ v, u v ∂((ML.map s.restrict :
          ProbabilityMeasure (s → ℝ × ℝ)) : Measure (s → ℝ × ℝ))
        = ∫ ω, u (fun p => val F G ⟨0, l, hl, (p.1.1 : ℝ) - α k, (p.1.2 : ℝ) - γ k⟩ ω + aff k)
            ∂P := by
      -- the residual field does not see the translation of the inputs
      let Rs : ℝ → ℝ → Ω → (ℝ × ℝ → ℝ × ℝ) := fun a₀ c₀ ω x =>
        resid F G 0 l (x.1 + a₀) (x.2 + c₀) ω
      have hRs : ∀ a₀ c₀, Measurable (Rs a₀ c₀) := by
        intro a₀ c₀
        refine measurable_pi_iff.2 fun x => ?_
        have hpair : Measurable fun ω : Ω => ((x.1 + a₀, x.2 + c₀), ω) :=
          measurable_const.prodMk measurable_id
        exact (((hlim.measF 0 l hl).comp hpair).sub_const _).prodMk
          (((hlim.measG 0 l hl).comp hpair).sub_const _)
      let T : (ℝ × ℝ → ℝ × ℝ) → (s → ℝ × ℝ) := fun r p =>
        r ((p.1.1 : ℝ), (p.1.2 : ℝ))
          + (((p.1.1 : ℝ) - (p.1.2 : ℝ)) / l, ((p.1.2 : ℝ) - (p.1.1 : ℝ)) / l)
      have hT : Measurable T :=
        measurable_pi_iff.2 fun p => (measurable_pi_apply _).add_const _
      have hsh : P.map (Rs (-α k) (-γ k)) = P.map (Rs 0 0) := by
        have h0 := hlim.inputShift 0 l hl (-α k) (-γ k)
        have h00 : Rs 0 0 = fun ω (x : ℝ × ℝ) => resid F G 0 l x.1 x.2 ω := by
          funext ω x
          simp only [Rs, add_zero]
        rw [h00]
        exact h0
      have hA : (fun ω p => val F G ⟨0, l, hl, ((p : s).1.1 : ℝ) - α k, (p.1.2 : ℝ) - γ k⟩ ω
          + aff k) = T ∘ Rs (-α k) (-γ k) := by
        funext ω p
        simp only [Function.comp, T, Rs, val, resid, aff, Rat.cast_zero, sub_zero,
          ← sub_eq_add_neg]
        refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      have hB : s.restrict ∘ dataOf F G 0 l = T ∘ Rs 0 0 := by
        funext ω p
        simp only [Function.comp, Finset.restrict, dataOf, T, Rs, resid, add_zero, Rat.cast_zero,
          sub_zero]
        refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      have hmap : (P.map (dataOf F G 0 l)).map s.restrict
          = P.map (fun ω p => val F G ⟨0, l, hl, ((p : s).1.1 : ℝ) - α k, (p.1.2 : ℝ) - γ k⟩ ω
            + aff k) := by
        rw [Measure.map_map hr hdata, hA, hB, ← Measure.map_map hT (hRs _ _),
          ← Measure.map_map hT (hRs _ _), hsh]
      have hm : Measurable fun ω p =>
          val F G ⟨0, l, hl, ((p : s).1.1 : ℝ) - α k, (p.1.2 : ℝ) - γ k⟩ ω + aff k := by
        rw [hA]
        exact hT.comp (hRs _ _)
      rw [ProbabilityMeasure.toMeasure_map]
      change ∫ v, u v ∂((P.map (dataOf F G 0 l)).map s.restrict) = _
      rw [hmap, integral_map hm.aemeasurable u.continuous.aestronglyMeasurable]
    simp only [e1, e2]
    exact h1
  -- the joint laws
  let J : ∀ m, Ω' m → MapData × (Fin K → MapData) := fun m w =>
    (f (ψ m) (ω₀ m w), fun k => gm k (ψ m) (W m k w))
  have hJ : ∀ m, Measurable (J m) := fun m =>
    ((hf _).comp (hω₀ m)).prodMk (measurable_pi_iff.2 fun k => (hgm _ _).comp (hW m k))
  let Γ : ℕ → ProbabilityMeasure (MapData × (Fin K → MapData)) := fun m =>
    haveI := hprob m
    ⟨(μ m).map (J m), inferInstance⟩
  have hfst : ∀ m, (Γ m).map Prod.fst = ν₀ m := by
    intro m
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change ((μ m).map (J m)).map Prod.fst = (lawLeft lam).map (f (ψ m))
    rw [Measure.map_map measurable_fst (hJ m), ← hlaw0 m, Measure.map_map (hf _) (hω₀ m)]
    rfl
  have hsnd : ∀ m, (Γ m).map Prod.snd
      = ProbabilityMeasure.pi (fun k => ν k m) := by
    intro m
    have := hprob m
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi]
    change ((μ m).map (J m)).map Prod.snd
      = Measure.pi (fun k => (lawLeft lam).map (gm k (ψ m)))
    rw [Measure.map_map measurable_snd (hJ m)]
    have hi : iIndepFun (fun k => gm k (ψ m) ∘ W m k) (μ m) :=
      (hind m).comp _ fun k => hgm k (ψ m)
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map
      (fun k => ((hgm k (ψ m)).comp (hW m k)).aemeasurable)).1 hi
    refine h1.trans ?_
    congr 1
    funext k
    rw [← hlawW m k, Measure.map_map (hgm _ _) (hW m k)]
  have hpi : Tendsto (fun m => ProbabilityMeasure.pi (fun k => ν k m)) atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : Fin K => ML))) :=
    (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 hν)
  -- a subsequential limit
  have htight : IsTightMeasureSet
      {((x : ProbabilityMeasure (MapData × (Fin K → MapData))) :
          Measure (MapData × (Fin K → MapData))) | x ∈ Set.range Γ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K1, hK1, hb1⟩ := LimitCouplingPiece_tight ν₀ ML hν₀ (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨K2, hK2, hb2⟩ := LimitCouplingPiece_tight _ _ hpi (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨K1 ×ˢ K2, hK1.prod hK2, ?_⟩
    rintro x ⟨x₀, ⟨m, rfl⟩, rfl⟩
    have hsub : (K1 ×ˢ K2)ᶜ ⊆ Prod.fst ⁻¹' K1ᶜ ∪ Prod.snd ⁻¹' K2ᶜ := by
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hy
      exact hy
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add ?_ ?_).trans (ENNReal.add_halves ε).le
    · have := hb1 m
      rwa [← hfst m, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply measurable_fst hK1.measurableSet.compl] at this
    · have := hb2 m
      rwa [← hsnd m, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply measurable_snd hK2.measurableSet.compl] at this
  have hc : IsCompact (closure (Set.range Γ)) := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨Γ', _, σ, hσ, hΓ⟩ := hc.tendsto_subseq (x := Γ)
    fun n => subset_closure (Set.mem_range_self _)
  have hΓfst : Γ'.map Prod.fst = ML := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hΓ
      (continuous_fst (X := MapData) (Y := Fin K → MapData))
    refine tendsto_nhds_unique h1 ((hν₀.comp hσ.tendsto_atTop).congr fun n => ?_)
    exact (hfst (σ n)).symm
  have hΓsnd : Γ'.map Prod.snd
      = ProbabilityMeasure.pi (fun _ : Fin K => ML) := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hΓ
      (continuous_snd (X := MapData) (Y := Fin K → MapData))
    refine tendsto_nhds_unique h1 ((hpi.comp hσ.tendsto_atTop).congr fun n => ?_)
    exact (hsnd (σ n)).symm
  refine ⟨Γ', inferInstance, ?_, ?_, ?_⟩
  · have := congrArg ProbabilityMeasure.toMeasure hΓfst
    rwa [ProbabilityMeasure.toMeasure_map] at this
  · have := congrArg ProbabilityMeasure.toMeasure hΓsnd
    rwa [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi] at this
  -- the disagreement
  have hsc := Scale_scales 𝓜 hS ψ hψ 0 l hl
  have hm0 : ∀ i, Scale_m S i 0 l = sites i := by
    intro i
    simp only [Scale_m, mul_zero, Int.floor_zero, sub_zero, hsites]
  simp only [Rat.cast_zero, sub_zero, hm0] at hsc
  obtain ⟨hratio, hsitesT, hnT, hUT, hq, hconv⟩ := hsc
  have hDT : Tendsto (fun m => D (ψ m)) atTop atTop := hnT.atTop_mul_atTop₀ hUT
  set ρ : ℝ := ((l : ℝ) * q l)⁻¹ with hρdef
  have hρ : Tendsto (fun m => D (ψ m) / bigD (S.Q (ψ m)) (sites (ψ m))) atTop (𝓝 ρ) := by
    have h0 : Tendsto (fun m => ((S.n (ψ m) : ℝ))⁻¹) atTop (𝓝 0) := hnT.inv_tendsto_atTop
    have hlq : (l : ℝ) * q l ≠ 0 := (mul_pos hlR hq).ne'
    refine (((hratio.add h0).mul hconv).inv₀ (by rwa [add_zero])).congr' ?_ |>.trans_eq
      (by rw [add_zero])
    filter_upwards [hnT.eventually_ge_atTop 1] with m hj
    have hpos : (0 : ℝ) < S.n (ψ m) := one_pos.trans_le hj
    have hQn : S.unit (ψ m) ≠ 0 := (hS.pos _ (S.n (ψ m)) (by exact_mod_cast hj)).ne'
    simp only [hDdef]
    unfold Scales.inUnit bigD
    field_simp
  have hinv : Tendsto (fun m => 1 / D (ψ m)) atTop (𝓝 0) := by
    exact hDT.inv_tendsto_atTop.congr fun m => by rw [Pi.inv_apply, one_div]
  have he : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  set Good : Fin K × ℚ × ℚ → Prop := fun i =>
    |(i.2.1 : ℝ) - α i.1| < h i.1 + g / 2 ∧ |(i.2.2 : ℝ) - γ i.1| < h i.1 + g / 2 with hGood
  let Δ : MapData × (Fin K → MapData) → Fin K × ℚ × ℚ → ℝ := fun x i =>
    bigger (x.1 i.2 - x.2 i.1 i.2)
  have hΔ : ∀ i, Continuous fun x => Δ x i := by
    intro i
    have h1 : Continuous fun x : MapData × (Fin K → MapData) => x.1 i.2 - x.2 i.1 i.2 :=
      ((continuous_apply _).comp continuous_fst).sub
        ((continuous_apply _).comp ((continuous_apply _).comp continuous_snd))
    exact (h1.fst.abs).max h1.snd.abs
  -- finitely many points and one gap
  have hkey : ∀ (Fs : Finset (Fin K × ℚ × ℚ)), (∀ i ∈ Fs, Good i) → ∀ η : ℝ, 0 < η →
      (Γ' : Measure _) {x | ∃ i ∈ Fs, η < Δ x i} ≤ ENNReal.ofReal p := by
    intro Fs hFs η hη
    have hopen : IsOpen {x : MapData × (Fin K → MapData) | ∃ i ∈ Fs, η < Δ x i} := by
      have : {x : MapData × (Fin K → MapData) | ∃ i ∈ Fs, η < Δ x i}
          = ⋃ i ∈ Fs, {x | η < Δ x i} := by
        ext x
        simp
      rw [this]
      exact isOpen_biUnion fun i _ => isOpen_lt continuous_const (hΔ i)
    have hstep : ∀ ε : ℝ, 0 < ε → (Γ' : Measure _) {x | ∃ i ∈ Fs, η < Δ x i}
        ≤ ENNReal.ofReal (p + 2 * ε) := by
      intro ε hε
      refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hΓ hopen).trans ?_
      refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      refine hσ.tendsto_atTop.eventually (p := fun m =>
        (Γ m : Measure _) {x | ∃ i ∈ Fs, η < Δ x i} ≤ ENNReal.ofReal (p + 2 * ε)) ?_
      set ε' : ℝ := min (η / (4 * q l)) (ε / (Fs.card + 1)) with hε'def
      have hε' : 0 < ε' := lt_min (div_pos hη (by positivity)) (div_pos hε (by positivity))
      have hosc := fun i : Fin K × ℚ × ℚ => hOsc lam b B ⟨hS.lam_mem, hS.b_pos, hS.b_le, hS.B_lt⟩
        (((i.2.1 : ℝ) - α i.1) * ρ) (((i.2.2 : ℝ) - γ i.1) * ρ) ε' hε'
      choose δ Q0 n0 hδ hosc using hosc
      have hB : ∀ᶠ m in atTop, 0 < bigD (S.Q (ψ m)) (sites (ψ m)) := by
        filter_upwards [hsitesT.eventually_ge_atTop 1] with m hm
        exact mul_pos (by positivity) (hS.pos _ _ hm)
      have hτ : Tendsto (fun m : ℕ => 1 / D (ψ m) + 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [add_zero] using hinv.add he
      have hD0 : ∀ᶠ m in atTop, 0 < D (ψ m) := hDT.eventually_gt_atTop 0
      have hpts : ∀ᶠ m in atTop, ∀ i ∈ Fs,
          (max (n0 i) 1 ≤ sites (ψ m) ∧ Q0 i ≤ S.Q (ψ m) 1) ∧
          (∀ z : ℤ, |(z : ℝ) / D (ψ m) - ((i.2.1 : ℝ) - α i.1)|
              ≤ 1 / D (ψ m) + 1 / ((m : ℝ) + 1) →
            |(z : ℝ) - ((i.2.1 : ℝ) - α i.1) * ρ * bigD (S.Q (ψ m)) (sites (ψ m))|
              ≤ δ i * bigD (S.Q (ψ m)) (sites (ψ m))) ∧
          (∀ z : ℤ, |(z : ℝ) / D (ψ m) - ((i.2.2 : ℝ) - γ i.1)|
              ≤ 1 / D (ψ m) + 1 / ((m : ℝ) + 1) →
            |(z : ℝ) - ((i.2.2 : ℝ) - γ i.1) * ρ * bigD (S.Q (ψ m)) (sites (ψ m))|
              ≤ δ i * bigD (S.Q (ψ m)) (sites (ψ m))) := by
        refine (eventually_all_finset Fs).2 fun i _ => ?_
        have hlow := (hS.low_top.comp hψ.tendsto_atTop).eventually_ge_atTop (Q0 i)
        refine ((hsitesT.eventually_ge_atTop (max (n0 i) 1)).and hlow).and (Eventually.and ?_ ?_)
        · exact LimitCouplingPiece_near _ _ _ _ _ _ (hδ i) hD0 hB hρ hτ
        · exact LimitCouplingPiece_near _ _ _ _ _ _ (hδ i) hD0 hB hρ hτ
      filter_upwards [hpts, hD0, hinv.eventually (ge_mem_nhds (half_pos hg)),
        he.eventually (ge_mem_nhds hε), he.eventually (ge_mem_nhds (half_pos hη)),
        hconv.eventually (gt_mem_nhds (show q l < 2 * q l by linarith)),
        hnT.eventually_ge_atTop 1] with m hm hDm hDg heε heη hQm hnm
      have := hprob m
      have hsm : ∀ i ∈ Fs, 1 ≤ sites (ψ m) := fun i hi =>
        (le_max_right _ _).trans (hm i hi).1.1
      set E : Fin K × ℚ × ℚ → Set LineEnv := fun i => {ω | ∃ a c a' c' : ℤ,
        |(a : ℝ) - ((i.2.1 : ℝ) - α i.1) * ρ * bigD (S.Q (ψ m)) (sites (ψ m))|
          ≤ δ i * bigD (S.Q (ψ m)) (sites (ψ m)) ∧
        |(c : ℝ) - ((i.2.2 : ℝ) - γ i.1) * ρ * bigD (S.Q (ψ m)) (sites (ψ m))|
          ≤ δ i * bigD (S.Q (ψ m)) (sites (ψ m)) ∧
        |(a' : ℝ) - ((i.2.1 : ℝ) - α i.1) * ρ * bigD (S.Q (ψ m)) (sites (ψ m))|
          ≤ δ i * bigD (S.Q (ψ m)) (sites (ψ m)) ∧
        |(c' : ℝ) - ((i.2.2 : ℝ) - γ i.1) * ρ * bigD (S.Q (ψ m)) (sites (ψ m))|
          ≤ δ i * bigD (S.Q (ψ m)) (sites (ψ m)) ∧
        ε' * S.Q (ψ m) (sites (ψ m))
          < bigger (resp lam (θ (ψ m)) ω 0 (sites (ψ m)) a c
              - resp lam (θ (ψ m)) ω 0 (sites (ψ m)) a' c')} with hE
      have hEb : ∀ i ∈ Fs, lawLeft lam (E i) ≤ ENNReal.ofReal ε' := by
        intro i hi
        have hScales : ScalesUpTo lam b B (S.Q (ψ m)) (sites (ψ m)) :=
          ⟨fun k hk _ => hS.pos _ k hk, fun k k' hk hkk _ => hS.ratio _ k k' hk hkk,
            fun k hk _ => hS.moment _ k hk⟩
        exact hosc i (sites (ψ m)) (S.Q (ψ m)) hScales (hm i hi).1.2 (sites (ψ m))
          ((le_max_left _ _).trans (hm i hi).1.1) (hsm i hi) le_rfl (θ (ψ m))
      set Bad : Set (Ω' m) := {w | ∃ j : Fin K,
        1 / ((m : ℝ) + 1) < |(da m j w : ℝ) / S.inUnit (ψ m) - α j| ∨
        1 / ((m : ℝ) + 1) < |(dc m j w : ℝ) / S.inUnit (ψ m) - γ j| ∨
        1 / ((m : ℝ) + 1) < |(z m j w).1 / S.unit (ψ m) - (α j - γ j) / l| ∨
        1 / ((m : ℝ) + 1) < |(z m j w).2 / S.unit (ψ m) - (γ j - α j) / l| ∨
        ∃ a c : ℤ, |(a : ℝ) / S.inUnit (ψ m) - α j| ≤ h j + g ∧
          |(c : ℝ) / S.inUnit (ψ m) - γ j| ≤ h j + g ∧
          resp lam (θ (ψ m)) (ω₀ m w) 0 (sites (ψ m)) a c
            ≠ resp lam (θ (ψ m)) (W m j w) 0 (sites (ψ m)) (a - da m j w) (c - dc m j w)
              + z m j w} with hBaddef
      have hBad : μ m Bad ≤ ENNReal.ofReal (p + 1 / ((m : ℝ) + 1)) := hbad m
      have hsub : J m ⁻¹' {x | ∃ i ∈ Fs, η < Δ x i} ⊆ Bad ∪ ⋃ i ∈ Fs, W m i.1 ⁻¹' E i := by
        intro w hw
        obtain ⟨i, hi, hηi⟩ := hw
        by_contra hcon
        rw [Set.mem_union, not_or] at hcon
        obtain ⟨hgood, hnE⟩ := hcon
        have hnE' : W m i.1 w ∉ E i := fun hx => hnE (Set.mem_biUnion hi hx)
        simp only [hBaddef, Set.mem_ofPred_eq, not_exists, not_or, not_lt] at hgood
        obtain ⟨hda, hdc, hz1, hz2, hbox⟩ := hgood i.1
        have hDm' : (0 : ℝ) < S.inUnit (ψ m) := hDm
        set a : ℤ := ⌊S.inUnit (ψ m) * (i.2.1 : ℝ)⌋ with hadef
        set c : ℤ := ⌊S.inUnit (ψ m) * (i.2.2 : ℝ)⌋ with hcdef
        set a' : ℤ := ⌊S.inUnit (ψ m) * ((i.2.1 : ℝ) - α i.1)⌋ with ha'def
        set c' : ℤ := ⌊S.inUnit (ψ m) * ((i.2.2 : ℝ) - γ i.1)⌋ with hc'def
        have hfa : |(a : ℝ) / S.inUnit (ψ m) - (i.2.1 : ℝ)| ≤ 1 / D (ψ m) :=
          LimitCouplingPiece_floor _ _ hDm'
        have hfc : |(c : ℝ) / S.inUnit (ψ m) - (i.2.2 : ℝ)| ≤ 1 / D (ψ m) :=
          LimitCouplingPiece_floor _ _ hDm'
        have hinbox : ∀ (x v w₀ r : ℝ), |x - v| ≤ 1 / D (ψ m) → |v - w₀| < r + g / 2 →
            |x - w₀| ≤ r + g := by
          intro x v w₀ r h1 h2
          have := abs_sub_le x v w₀
          linarith
        have heq := not_ne_iff.1 fun hne => hbox a c
          ⟨hinbox _ _ _ _ hfa (hFs i hi).1, hinbox _ _ _ _ hfc (hFs i hi).2, hne⟩
        have hshift : ∀ (x d : ℤ) (v w₀ : ℝ),
            |(x : ℝ) / S.inUnit (ψ m) - v| ≤ 1 / D (ψ m) →
            |(d : ℝ) / S.inUnit (ψ m) - w₀| ≤ 1 / ((m : ℝ) + 1) →
            |((x - d : ℤ) : ℝ) / D (ψ m) - (v - w₀)| ≤ 1 / D (ψ m) + 1 / ((m : ℝ) + 1) := by
          intro x d v w₀ h1 h2
          have h3 : ((x - d : ℤ) : ℝ) / D (ψ m) - (v - w₀)
              = ((x : ℝ) / S.inUnit (ψ m) - v) - ((d : ℝ) / S.inUnit (ψ m) - w₀) := by
            simp only [hDdef]
            push_cast
            ring
          rw [h3]
          exact (abs_sub _ _).trans (add_le_add h1 h2)
        have hle : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
        have h1 := (hm i hi).2.1 (a - da m i.1 w) (hshift _ _ _ _ hfa hda)
        have h2 := (hm i hi).2.2 (c - dc m i.1 w) (hshift _ _ _ _ hfc hdc)
        have h3 := (hm i hi).2.1 a'
          ((LimitCouplingPiece_floor _ _ hDm').trans (le_add_of_nonneg_right hle))
        have h4 := (hm i hi).2.2 c'
          ((LimitCouplingPiece_floor _ _ hDm').trans (le_add_of_nonneg_right hle))
        have hres : bigger (resp lam (θ (ψ m)) (W m i.1 w) 0 (sites (ψ m))
              (a - da m i.1 w) (c - dc m i.1 w)
            - resp lam (θ (ψ m)) (W m i.1 w) 0 (sites (ψ m)) a' c')
            ≤ ε' * S.Q (ψ m) (sites (ψ m)) := by
          by_contra hlt
          exact hnE' ⟨_, _, _, _, h1, h2, h3, h4, not_le.1 hlt⟩
        have hU : 0 < S.unit (ψ m) := hS.pos _ _ (by exact_mod_cast hnm)
        have hΔval : Δ (J m w) i = bigger
            (((resp lam (θ (ψ m)) (ω₀ m w) 0 (sites (ψ m)) a c).1 / S.unit (ψ m),
              (resp lam (θ (ψ m)) (ω₀ m w) 0 (sites (ψ m)) a c).2 / S.unit (ψ m))
            - (((resp lam (θ (ψ m)) (W m i.1 w) 0 (sites (ψ m)) a' c').1 / S.unit (ψ m),
              (resp lam (θ (ψ m)) (W m i.1 w) 0 (sites (ψ m)) a' c').2 / S.unit (ψ m))
              + aff i.1)) := by
          simp only [Δ, J, f, gm, disc, hdisc, hUdef, ← hadef, ← hcdef, ← ha'def, ← hc'def]
        rw [hΔval, heq] at hηi
        have hfin := hηi.trans_le (LimitCouplingPiece_bigger hU hz1 hz2)
        have h5 : S.Q (ψ m) (sites (ψ m)) ≤ 2 * q l * S.unit (ψ m) := ((div_lt_iff₀ hU).1 hQm).le
        have h6 : ε' * S.Q (ψ m) (sites (ψ m)) ≤ η / 2 * S.unit (ψ m) := by
          have hQpos : 0 < S.Q (ψ m) (sites (ψ m)) := hS.pos _ _ (hsm i hi)
          calc ε' * S.Q (ψ m) (sites (ψ m)) ≤ η / (4 * q l) * (2 * q l * S.unit (ψ m)) :=
                mul_le_mul (min_le_left _ _) h5 hQpos.le (div_pos hη (by positivity)).le
            _ = η / 2 * S.unit (ψ m) := by
                have : q l ≠ 0 := hq.ne'
                field_simp
                ring
        have h7 := (div_le_iff₀ hU).2 (hres.trans h6)
        linarith
      have hE' : ∀ i ∈ Fs, μ m (W m i.1 ⁻¹' E i) ≤ ENNReal.ofReal ε' := by
        intro i hi
        refine (Measure.le_map_apply (hW m i.1).aemeasurable _).trans ?_
        rw [hlawW m i.1]
        exact hEb i hi
      have hsum : ∑ i ∈ Fs, μ m (W m i.1 ⁻¹' E i) ≤ ENNReal.ofReal ε := by
        refine (Finset.sum_le_sum hE').trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ε' ≤ ε / (Fs.card + 1) := min_le_right _ _
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Fs.card : ℝ) + 1)] at h1
        nlinarith [hε'.le]
      change ((μ m).map (J m)) {x | ∃ i ∈ Fs, η < Δ x i} ≤ _
      rw [Measure.map_apply (hJ m) hopen.measurableSet]
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      refine (add_le_add hBad ((measure_biUnion_finset_le _ _).trans hsum)).trans ?_
      rw [← ENNReal.ofReal_add (add_nonneg hp (by positivity)) hε.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hlimit : Tendsto (fun n : ℕ => ENNReal.ofReal (p + 2 * (1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (ENNReal.ofReal p)) := by
      have := ENNReal.tendsto_ofReal ((he.const_mul 2).const_add p)
      simpa only [mul_zero, add_zero] using this
    exact ge_of_tendsto' hlimit fun n => hstep _ (by positivity)
  -- all rational points near the boxes
  have hrat : (Γ' : Measure (MapData × (Fin K → MapData)))
      {x : MapData × (Fin K → MapData) | ∃ i, Good i ∧ x.1 i.2 ≠ x.2 i.1 i.2}
        ≤ ENNReal.ofReal p := by
    let V : ℕ → Set (MapData × (Fin K → MapData)) := fun n =>
      {x | ∃ i, Encodable.encode i < n ∧ Good i ∧ 1 / ((n : ℝ) + 1) < Δ x i}
    have hmono : Monotone V := by
      intro n n' hnn x ⟨i, h1, h2, h3⟩
      refine ⟨i, h1.trans_le hnn, h2, lt_of_le_of_lt ?_ h3⟩
      gcongr
    have hsub : {x : MapData × (Fin K → MapData) | ∃ i, Good i ∧ x.1 i.2 ≠ x.2 i.1 i.2}
        ⊆ ⋃ n, V n := by
      intro x ⟨i, hi, hne⟩
      have hpos : 0 < Δ x i := by
        have h0 : x.1 i.2 - x.2 i.1 i.2 ≠ 0 := sub_ne_zero.2 hne
        refine lt_of_not_ge fun hle => h0 ?_
        have h1 := abs_nonpos_iff.1 ((le_max_left _ _).trans hle)
        have h2 := abs_nonpos_iff.1 ((le_max_right _ _).trans hle)
        exact Prod.ext h1 h2
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine Set.mem_iUnion.2 ⟨max n (Encodable.encode i + 1), i, ?_, hi, lt_of_le_of_lt ?_ hn⟩
      · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      · exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (le_max_left _ _))
    refine (measure_mono hsub).trans ?_
    rw [hmono.measure_iUnion]
    refine iSup_le fun n => ?_
    have hfinite : {i : Fin K × ℚ × ℚ | Encodable.encode i < n ∧ Good i}.Finite := by
      refine Set.Finite.subset ((Set.finite_Iio n).preimage
        (Encodable.encode_injective.injOn)) fun i hi => hi.1
    refine le_trans (measure_mono ?_) (hkey hfinite.toFinset
      (fun i hi => (hfinite.mem_toFinset.1 hi).2) (1 / ((n : ℝ) + 1)) (by positivity))
    intro x ⟨i, h1, h2, h3⟩
    exact ⟨i, hfinite.mem_toFinset.2 ⟨h1, h2⟩, h3⟩
  -- real inputs of the boxes
  refine le_trans (measure_mono ?_) hrat
  intro x ⟨j, a, c, ha, hc, hne⟩
  by_contra hcon
  apply hne
  have hnear : ∀ (a w₀ r : ℝ), |a - w₀| ≤ r →
      ∀ᶠ n in atTop, |(below a n : ℝ) - w₀| < r + g / 2 := by
    intro a w₀ r har
    have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [h0.eventually (gt_mem_nhds (half_pos hg))] with n hn
    have h1 := LimitCouplingPiece_below a n
    have h2 := abs_sub_le (below a n : ℝ) a w₀
    linarith
  have hev : (fun n => x.1 (below a n, below c n))
      =ᶠ[atTop] fun n => x.2 j (below a n, below c n) := by
    filter_upwards [hnear a (α j) (h j) ha, hnear c (γ j) (h j) hc] with n h1 h2
    by_contra hn
    exact hcon ⟨(j, below a n, below c n), ⟨h1, h2⟩, hn⟩
  unfold MapData.ev limUnder
  rw [Filter.map_congr hev]

end ArwHyper.Paths

#print axioms ArwHyper.Paths.LimitCouplingPiece_holds
