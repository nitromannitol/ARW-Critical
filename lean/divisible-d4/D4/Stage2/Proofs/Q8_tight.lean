/- Q8 (l.1919-1930): the norms of `(Y_N^{(N)})^ω` in `H^{-s}(U)` are bounded in
probability.  By the representation (l.274-287) `Y_N` is `S Y_N` minus a copy of the
odometer: the first is bounded in `L²` by eq:moments, the second is tight since it
converges in law at `T = 1`, and `Z ↦ Z^ω` kills the constants. -/
import D4.Stage2.Proofs.Shared.DualField

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

set_option maxSynthPendingDepth 3

/-- A family of real variables which converges in law is bounded in probability. -/
private lemma Q8_tight_real {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : ℝ → Ω → ℝ) (Z : Ω' → ℝ)
    (h : TendstoInDistribution Y atTop Z (fun _ => P) P') (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ᶠ N in atTop, P {ω | M < Y N ω} ≤ ENNReal.ofReal ε := by
  have hZ := h.aemeasurable_limit
  have h0 : Tendsto (fun n : ℕ => P'.map Z (Set.Ici (n : ℝ))) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := P'.map Z)
      (s := fun n : ℕ => Set.Ici (n : ℝ)) (fun _ => measurableSet_Ici.nullMeasurableSet)
      (fun a b hab => Set.Ici_subset_Ici.2 (Nat.cast_le.2 hab)) ⟨0, measure_ne_top _ _⟩
    have h2 : ⋂ n : ℕ, Set.Ici (n : ℝ) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact absurd (Set.mem_iInter.1 hx n) (not_le.2 hn)
    rw [h2, measure_empty] at h1
    exact h1
  obtain ⟨M, hM⟩ := (h0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  have h3 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto
    (isClosed_Ici (a := (M : ℝ)))
  refine ⟨M, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt h3 hM)] with N hN
  refine le_trans ?_ hN.le
  change P {ω | (M : ℝ) < Y N ω} ≤ (P.map (Y N)) (Set.Ici (M : ℝ))
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable N) measurableSet_Ici]
  exact measure_mono fun ω (hω : (M : ℝ) < Y N ω) => (le_of_lt hω : (M : ℝ) ≤ Y N ω)

private lemma Q8_tight_cell (N : ℝ) (hN : 1 ≤ N) (z : E4) (R : ℝ) (hz : ‖z‖ ≤ R) :
    ‖toE (cell N z)‖ ≤ (R + 2) * N := by
  have hd : ‖toE (cell N z) - N • z‖ ≤ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left zero_le_two]
    have h1 : ∀ i : Fin 4, ‖(toE (cell N z) - N • z) i‖ ^ 2 ≤ 1 := by
      intro i
      have e : (toE (cell N z) - N • z) i = (⌊N * z i⌋ : ℝ) - N * z i := by
        simp [toE, cell]
      rw [e, Real.norm_eq_abs, sq_abs]
      have a1 := Int.floor_le (N * z i)
      have a2 := Int.lt_floor_add_one (N * z i)
      nlinarith
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    norm_num
  have h2 : ‖N • z‖ ≤ N * R := by
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hN)]
    exact mul_le_mul_of_nonneg_left hz (zero_le_one.trans hN)
  have h3 := norm_le_norm_add_norm_sub' (toE (cell N z)) (N • z)
  nlinarith

private lemma Q8_tight_measurable_cell (N : ℝ) : Measurable fun z : E4 => cell N z := by
  refine Measurable.of_eval fun i => ?_
  exact Int.measurable_floor.comp
    (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin 4 → ℝ))).const_mul N)

theorem Q8_tight_holds (hmain : MainTheorem) (s15 : S15_representation) (l03 : L03_moments) :
    Q8_tight := by
  intro χ hχ s hs U hU w hw proj hp ε hε
  have hb : Bornology.IsBounded U := hU.1.2.1
  have hm : MeasurableSet U := hU.1.1.measurableSet
  have hproj := IsOmegaProj.eq_omegaProj hs.le hb hm hp
  have hw1 : ∫ x in U, w.1 x = 1 := hw.2.2
  have hstar : 0 < nuStar := by unfold nuStar; positivity
  let : MeasurableSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := borel _
  have : BorelSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := ⟨rfl⟩
  have hcont : Continuous fun Z : domainSobolevZero hs.le U →L[ℝ] ℝ => ‖proj Z‖ := by
    have h := proj.continuous.norm
    exact h
  -- the odometer at `T = 1` is bounded in probability
  obtain ⟨M1, h1⟩ : ∃ M : ℝ, ∀ᶠ N : ℝ in atTop,
      massesLaw nuStar {σ | M < ‖proj (latticeField hs.le hU.1 nuStar 1 N σ)‖}
        ≤ ENNReal.ofReal (ε / 2) := by
    obtain ⟨Ω0, mΩ0, P0, hP0, X0, F0, hin⟩ := hmain.input_exists χ hχ
    obtain ⟨Xlim, D, v, W, hc⟩ := hmain.construction_exists χ hχ Ω0 P0 X0 F0 hin
    obtain ⟨μ, hμ⟩ := hmain.converges nuStar hstar 1 one_pos s hs U hU
    obtain ⟨Γ, -, -, -, hconv⟩ := hμ χ hχ Ω0 P0 X0 F0 hin Xlim D v W hc
    exact Q8_tight_real _ _ (hconv.continuous_comp hcont) (ε / 2) (half_pos hε)
  -- the value function is bounded in `L²`
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨u0, hu0⟩ := hU.1.2.2
  have hR0 : 0 ≤ R := (norm_nonneg u0).trans (hR u0 hu0)
  obtain ⟨C, hC⟩ := l03 χ hχ 1 (R + 2) one_pos (by linarith)
  have hvol : volume U < ⊤ := hb.measure_lt_top
  set K : ℝ := ‖proj‖ ^ 2 * (max C 0 * (volume U).toReal) with hK
  have hK0 : 0 ≤ K := by positivity
  set M2 : ℝ := Real.sqrt (2 * K / ε) + 1 with hM2
  have hM20 : 0 < M2 := by positivity
  have hM2K : K / M2 ^ 2 ≤ ε / 2 := by
    have h2 : 2 * K / ε ≤ M2 ^ 2 := by
      have h3 := Real.sq_sqrt (show 0 ≤ 2 * K / ε by positivity)
      have h4 : Real.sqrt (2 * K / ε) ≤ M2 := by rw [hM2]; linarith
      exact h3 ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at h2
    linarith
  refine ⟨M2 + M1, ?_⟩
  filter_upwards [h1, hC, eventually_ge_atTop (1 : ℝ)] with N hN1 hNC hN
  intro Ω _ P _ h Fl hlat
  set j : ℕ := ⌊(1 : ℝ) * N ^ 2⌋₊ with hj
  set Y : Ω → Z4 → ℝ := fun ω => YN χ N h Fl ω with hY
  have hj' : ⌊N ^ 2⌋₊ = j := by rw [hj, one_mul]
  have h15 := s15 χ hχ N hN Ω P h Fl hlat nuStar hstar j
  obtain ⟨u, hum, huae⟩ : ∃ u : Ω → Z4 → ℝ, Measurable u ∧
      (fun ω x => nuStar / nuStar * (Sval (YN χ N h Fl ω) j x - YN χ N h Fl ω x)) =ᵐ[P] u :=
    ⟨_, h15.aemeasurable_snd.measurable_mk, h15.aemeasurable_snd.ae_eq_mk⟩
  have hYm : Measurable Y := Measurable.of_eval fun x =>
    (hlat.measurable_h _ x).add (hlat.measurable_F x)
  set V : Ω → Z4 → ℝ := fun ω x => u ω x + Y ω x with hV
  have hVm : Measurable V := Measurable.of_eval fun x =>
    ((measurable_pi_apply x).comp hum).add ((measurable_pi_apply x).comp hYm)
  have hVS : ∀ᵐ ω ∂P, ∀ x, V ω x = Sval (Y ω) j x := by
    filter_upwards [huae] with ω hω x
    have e := congrFun hω x
    rw [div_self hstar.ne', one_mul] at e
    simp only [hV, ← e, hY]
    ring
  set mean : ℝ := Sandpile.meanOdometer (massesLaw nuStar) j with hmean
  set m : ℝ := mlat (Vsc χ N) with hmm
  set L : (Z4 → ℝ) → (domainSobolevZero hs.le U →L[ℝ] ℝ) := latticeDomainDual hs.le hb hm N
    with hL
  -- the decomposition of `Y`
  have hsplit : ∀ ω, proj (L (Y ω)) =
      proj (L fun x => V ω x - m) - proj (L fun x => u ω x - mean) := by
    intro ω
    have e : Y ω = fun x => ((V ω x - m) - (u ω x - mean)) + (m - mean) := by
      funext x
      simp only [hV]
      ring
    conv_lhs => rw [e]
    rw [hL, latticeDomainDual_add, latticeDomainDual_sub, map_add, map_sub, hproj,
      omegaProj_const hs.le hb hm hw1, add_zero]
  -- the odometer part
  have hB : P {ω | M1 < ‖proj (L fun x => u ω x - mean)‖} ≤ ENNReal.ofReal (ε / 2) := by
    set S : Set (Z4 → ℝ) := {f | M1 < ‖proj (L fun x => f x - mean)‖} with hS
    have hSm : MeasurableSet S := by
      refine measurableSet_lt measurable_const (hcont.measurable.comp ?_)
      exact (measurable_latticeDomainDual hs.le hb hm N).comp
        (Measurable.of_eval fun x => (measurable_pi_apply x).sub_const _)
    have e1 := h15.measure_mem_eq hSm
    have e2 : P (u ⁻¹' S) = P ((fun ω x => nuStar / nuStar * (Sval (YN χ N h Fl ω) j x
        - YN χ N h Fl ω x)) ⁻¹' S) := by
      refine measure_congr ?_
      filter_upwards [huae] with ω hω
      change (u ω ∈ S) = (_ ∈ S)
      rw [← hω]
    change P (u ⁻¹' S) ≤ _
    rw [e2, ← e1]
    refine le_trans (le_of_eq ?_) hN1
    refine congrArg (massesLaw nuStar) (Set.ext fun σ => ?_)
    simp only [hS, hL, hmean, ← hj', Set.mem_preimage, Set.mem_ofPred_eq, latticeField, one_mul]
  -- the value part
  have hA : P {ω | M2 < ‖proj (L fun x => V ω x - m)‖} ≤ ENNReal.ofReal (ε / 2) := by
    set Φ : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (‖proj‖ ^ 2) *
      ∫⁻ z in U, ENNReal.ofReal ((V ω (cell N z) - m) ^ 2) with hΦ
    have hjm : Measurable fun q : Ω × E4 => ENNReal.ofReal ((V q.1 (cell N q.2) - m) ^ 2) := by
      have h0 : Measurable fun p : Z4 × Ω => V p.2 p.1 :=
        measurable_from_prod_countable_right fun x => (measurable_pi_apply x).comp hVm
      have h2 : Measurable fun q : Ω × E4 => V q.1 (cell N q.2) :=
        h0.comp (((Q8_tight_measurable_cell N).comp measurable_snd).prodMk measurable_fst)
      exact ((h2.sub_const m).pow_const 2).ennreal_ofReal
    have hΦm : Measurable Φ := (hjm.lintegral_prod_right' (ν := volume.restrict U)).const_mul _
    have hsub : {ω | M2 < ‖proj (L fun x => V ω x - m)‖} ⊆ {ω | ENNReal.ofReal (M2 ^ 2) ≤ Φ ω} := by
      intro ω hω
      have hω' : M2 < ‖proj (L fun x => V ω x - m)‖ := hω
      have a1 : ‖proj (L fun x => V ω x - m)‖ ^ 2 ≤ ‖proj‖ ^ 2 *
          ∫ z in U, embed N (fun x => V ω x - m) z ^ 2 := by
        have b1 := proj.le_opNorm (L fun x => V ω x - m)
        have b2 := pow_le_pow_left₀ (norm_nonneg _) b1 2
        rw [mul_pow] at b2
        exact b2.trans (mul_le_mul_of_nonneg_left
          (norm_latticeDomainDual_sq_le hs.le hb hm N _) (sq_nonneg _))
      have a2 : ENNReal.ofReal (∫ z in U, embed N (fun x => V ω x - m) z ^ 2)
          = ∫⁻ z in U, ENNReal.ofReal ((V ω (cell N z) - m) ^ 2) :=
        ofReal_integral_eq_lintegral_ofReal
          (memLp_embed_restrict hb hm N (fun x => V ω x - m)).integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _)
      change ENNReal.ofReal (M2 ^ 2) ≤ Φ ω
      rw [hΦ]
      simp only
      rw [← a2, ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hM20.le hω'.le 2).trans a1)
    have hpt : ∀ z ∈ U, ∫⁻ ω, ENNReal.ofReal ((V ω (cell N z) - m) ^ 2) ∂P
        ≤ ENNReal.ofReal (max C 0) := by
      intro z hz
      obtain ⟨c1, c2⟩ := hNC.1 Ω P h Fl hlat (cell N z) (Q8_tight_cell N hN z R (hR z hz))
      have e : ∫⁻ ω, ENNReal.ofReal ((V ω (cell N z) - m) ^ 2) ∂P
          = ∫⁻ ω, ENNReal.ofReal ((Sval (Y ω) j (cell N z) - m) ^ 2) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hVS] with ω hω
        rw [hω]
      rw [e, ← ofReal_integral_eq_lintegral_ofReal c1.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (c2.trans (le_max_left _ _))
    have hE : ∫⁻ ω, Φ ω ∂P ≤ ENNReal.ofReal K := by
      rw [hΦ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap hjm.aemeasurable]
      have b1 : ∫⁻ z in U, ∫⁻ ω, ENNReal.ofReal ((V ω (cell N z) - m) ^ 2) ∂P
          ≤ ∫⁻ _z in U, ENNReal.ofReal (max C 0) := setLIntegral_mono measurable_const hpt
      rw [setLIntegral_const] at b1
      refine (mul_le_mul' le_rfl b1).trans (le_of_eq ?_)
      rw [hK, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (le_max_right _ _),
        ENNReal.ofReal_toReal hvol.ne]
    have hM2pos : ENNReal.ofReal (M2 ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hM20 2)).ne'
    calc P {ω | M2 < ‖proj (L fun x => V ω x - m)‖}
        ≤ P {ω | ENNReal.ofReal (M2 ^ 2) ≤ Φ ω} := measure_mono hsub
      _ ≤ (∫⁻ ω, Φ ω ∂P) / ENNReal.ofReal (M2 ^ 2) :=
          meas_ge_le_lintegral_div hΦm.aemeasurable hM2pos ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal K / ENNReal.ofReal (M2 ^ 2) := ENNReal.div_le_div_right hE _
      _ = ENNReal.ofReal (K / M2 ^ 2) := (ENNReal.ofReal_div_of_pos (pow_pos hM20 2)).symm
      _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hM2K
  have hunion : {ω | M2 + M1 < ‖proj (L (Y ω))‖} ⊆
      {ω | M2 < ‖proj (L fun x => V ω x - m)‖} ∪ {ω | M1 < ‖proj (L fun x => u ω x - mean)‖} := by
    intro ω hω
    have hω' : M2 + M1 < ‖proj (L (Y ω))‖ := hω
    rw [hsplit ω] at hω'
    have h2 := hω'.trans_le (norm_sub_le _ _)
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    exact absurd h2 (not_lt.2 (add_le_add (not_lt.1 hcon.1) (not_lt.1 hcon.2)))
  refine (measure_mono hunion).trans ((measure_union_le _ _).trans ((add_le_add hA hB).trans
    (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end D4
#print axioms D4.Q8_tight_holds
