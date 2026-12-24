/-
Lemma final, Step 1: the weak-* limit of `η̄_n` (eq. eta-mean). First the integrals over
boxes, then every measurable set of finite measure (a Dynkin argument on the boxes), then
every integrable function.
-/
import DirectedSandpile.Defs
import Mathlib

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- A half-open box of `ℝ × ℝ^d`, possibly empty. -/
private def etabar_weakStar_box (t0 t1 : ℝ) (lo hi : Fin d → ℝ) : Set (ℝ × Rd d) :=
  {z | z.1 ∈ Set.Ioc t0 t1 ∧ ∀ i, z.2 i ∈ Set.Ioc (lo i) (hi i)}

private theorem etabar_weakStar_snd (i : Fin d) : Measurable fun z : ℝ × Rd d => z.2 i :=
  (by fun_prop : Continuous fun z : ℝ × Rd d => z.2 i).measurable

private theorem etabar_weakStar_box_meas (t0 t1 : ℝ) (lo hi : Fin d → ℝ) :
    MeasurableSet (etabar_weakStar_box t0 t1 lo hi) := by
  have e : etabar_weakStar_box t0 t1 lo hi = Prod.fst ⁻¹' Set.Ioc t0 t1 ∩
      ⋂ i, (fun z : ℝ × Rd d => z.2 i) ⁻¹' Set.Ioc (lo i) (hi i) := by
    ext z; simp [etabar_weakStar_box]
  rw [e]
  exact (measurable_fst measurableSet_Ioc).inter
    (MeasurableSet.iInter fun i => etabar_weakStar_snd i measurableSet_Ioc)

private theorem etabar_weakStar_vol (I : Set ℝ) (J : Fin d → Set ℝ) (hJ : ∀ i, MeasurableSet (J i)) :
    volume {z : ℝ × Rd d | z.1 ∈ I ∧ ∀ i, z.2 i ∈ J i} = volume I * ∏ i, volume (J i) := by
  have e : {z : ℝ × Rd d | z.1 ∈ I ∧ ∀ i, z.2 i ∈ J i}
      = I ×ˢ (WithLp.ofLp ⁻¹' Set.univ.pi J) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_preimage, Set.mem_univ_pi]
  rw [e, Measure.volume_eq_prod, Measure.prod_prod,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi hJ).nullMeasurableSet, volume_pi_pi]

/-- The point of the scaled lattice below `z`. -/
private noncomputable def etabar_weakStar_corner (R : ℝ) (z : ℝ × Rd d) : ℝ × Rd d :=
  ((⌊R ^ 2 * z.1⌋ : ℝ) / R ^ 2, WithLp.toLp 2 fun i => (⌊R * z.2 i⌋ : ℝ) / R)

private theorem etabar_weakStar_mem (W : Box d) {R : ℝ} (hR : 0 < R) (k : ℤ) (y : Site d) :
    (k, y) ∈ W.lattice R ↔ (k : ℝ) / R ^ 2 ∈ Set.Ioc W.t0 W.t1 ∧
      ∀ i, (y i : ℝ) / R ∈ Set.Ioc (W.lo i) (W.hi i) := by
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  simp only [Box.lattice, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Ioc, Set.mem_Ioc,
    Int.floor_lt, Int.le_floor, lt_div_iff₀ hR2, div_le_iff₀ hR2, lt_div_iff₀ hR, div_le_iff₀ hR,
    mul_comm]

/-- One cell of the lattice has volume `R^{-(d+2)}`. -/
private theorem etabar_weakStar_cell (n : ℕ) (hR : 0 < Rn d n) (p : Pt d) :
    MeasurableSet (latticePt d n ⁻¹' {p}) ∧
      volume (latticePt d n ⁻¹' {p}) = ENNReal.ofReal ((Rn d n ^ (d + 2))⁻¹) := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = Rn d n := ⟨_, rfl⟩
  rw [← hRdef] at hR ⊢
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  have key : ∀ (c : ℝ), 0 < c → ∀ (m : ℤ) (t : ℝ),
      ⌊c * t⌋ = m ↔ t ∈ Set.Ico ((m : ℝ) / c) (((m : ℝ) + 1) / c) := by
    intro c hc m t
    rw [Int.floor_eq_iff, Set.mem_Ico, div_le_iff₀ hc, lt_div_iff₀ hc, mul_comm]
  have e : latticePt d n ⁻¹' {p} = {z : ℝ × Rd d |
      z.1 ∈ Set.Ico ((p.1 : ℝ) / R ^ 2) (((p.1 : ℝ) + 1) / R ^ 2) ∧
      ∀ i, z.2 i ∈ Set.Ico ((p.2 i : ℝ) / R) (((p.2 i : ℝ) + 1) / R)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, latticePt, ← hRdef, Prod.ext_iff,
      funext_iff, Set.mem_ofPred_eq, key _ hR2, key _ hR]
  rw [e]
  constructor
  · have e2 : {z : ℝ × Rd d |
        z.1 ∈ Set.Ico ((p.1 : ℝ) / R ^ 2) (((p.1 : ℝ) + 1) / R ^ 2) ∧
        ∀ i, z.2 i ∈ Set.Ico ((p.2 i : ℝ) / R) (((p.2 i : ℝ) + 1) / R)}
        = Prod.fst ⁻¹' Set.Ico ((p.1 : ℝ) / R ^ 2) (((p.1 : ℝ) + 1) / R ^ 2) ∩
          ⋂ i, (fun z : ℝ × Rd d => z.2 i) ⁻¹'
            Set.Ico ((p.2 i : ℝ) / R) (((p.2 i : ℝ) + 1) / R) := by
      ext z; simp
    rw [e2]
    exact (measurable_fst measurableSet_Ico).inter
      (MeasurableSet.iInter fun i => etabar_weakStar_snd i measurableSet_Ico)
  · rw [etabar_weakStar_vol _ _ fun i => measurableSet_Ico]
    have h1 : ∀ (m : ℤ) (c : ℝ), ((m : ℝ) + 1) / c - (m : ℝ) / c = c⁻¹ := fun m c => by
      rw [← sub_div, add_sub_cancel_left, one_div]
    simp only [Real.volume_Ico, h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (inv_nonneg.2 hR.le), ← ENNReal.ofReal_mul (inv_nonneg.2 hR2.le),
      inv_pow, ← mul_inv, ← pow_add, add_comm]

private theorem etabar_weakStar_latticePt (d n : ℕ) : Measurable (latticePt d n) := by
  refine Measurable.prodMk ?_ (Measurable.of_eval fun i => ?_)
  · exact Int.measurable_floor.comp (measurable_fst.const_mul _)
  · exact Int.measurable_floor.comp ((etabar_weakStar_snd i).const_mul _)

private theorem etabar_weakStar_etabar (η : Config d) (n : ℕ) : Measurable (etabar η n) :=
  (measurable_of_countable fun p : Pt d => (η p : ℝ)).comp (etabar_weakStar_latticePt d n)

/-- The lattice sum over `W^R` as an integral. -/
private theorem etabar_weakStar_sum (η : Config d) (n : ℕ) (hR : 0 < Rn d n) (S : Finset (Pt d)) :
    ∫ z, (latticePt d n ⁻¹' (S : Set (Pt d))).indicator (etabar η n) z
      = (∑ p ∈ S, (η p : ℝ)) / Rn d n ^ (d + 2) := by
  have e : (latticePt d n ⁻¹' (S : Set (Pt d))).indicator (etabar η n)
      = fun z => ∑ p ∈ S, (latticePt d n ⁻¹' {p}).indicator (fun _ => (η p : ℝ)) z := by
    funext z
    by_cases h : latticePt d n z ∈ S
    · rw [Set.indicator_of_mem (show z ∈ latticePt d n ⁻¹' (S : Set (Pt d)) from h),
        Finset.sum_eq_single_of_mem _ h]
      · rw [Set.indicator_of_mem (show z ∈ latticePt d n ⁻¹' {latticePt d n z} from rfl)]
        rfl
      · intro p _ hp
        refine Set.indicator_of_notMem ?_ _
        exact fun h' => hp (Eq.symm h')
    · rw [Set.indicator_of_notMem (show z ∉ latticePt d n ⁻¹' (S : Set (Pt d)) from h)]
      refine (Finset.sum_eq_zero fun p hp => Set.indicator_of_notMem (fun h' => h ?_) _).symm
      rw [Set.mem_preimage, Set.mem_singleton_iff] at h'
      rw [h']; exact hp
  have hcell := etabar_weakStar_cell (d := d) n hR
  rw [e, integral_finsetSum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_indicator_const _ (hcell p).1, measureReal_def, (hcell p).2,
      ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg hR.le _)), smul_eq_mul, inv_mul_eq_div]
  · intro p _
    refine (integrable_indicator_iff (hcell p).1).2 (integrableOn_const ?_)
    rw [(hcell p).2]
    exact ENNReal.ofReal_ne_top

/-- eq. eta-mean for one box. -/
private theorem etabar_weakStar_boxes (η : Config d) (C : ℝ) (hC : ∀ p, |(η p : ℝ)| ≤ C) (a : ℝ)
    (W : Box d)
    (hbox : Tendsto (fun R : ℝ => (∑ z ∈ W.lattice R, (η z : ℝ)) / R ^ (d + 2)) atTop
      (𝓝 (a * W.vol))) :
    Tendsto (fun n => ∫ z in W.set, etabar η n z) atTop (𝓝 (a * W.vol)) := by
  have hRn : Tendsto (fun n : ℕ => Rn d n) atTop atTop := by
    unfold Rn
    exact (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hWm : MeasurableSet W.set := etabar_weakStar_box_meas W.t0 W.t1 W.lo W.hi
  obtain ⟨B, hB⟩ : ∃ B : Set (ℝ × Rd d), B = etabar_weakStar_box (W.t0 - 1) (W.t1 + 1)
      (fun i => W.lo i - 1) (fun i => W.hi i + 1) := ⟨_, rfl⟩
  have hBm : MeasurableSet B := hB ▸ etabar_weakStar_box_meas _ _ _ _
  have hBfin : volume B ≠ ⊤ := by
    rw [hB]
    unfold etabar_weakStar_box
    rw [etabar_weakStar_vol _ _ fun i => measurableSet_Ioc]
    refine ENNReal.mul_ne_top (by simp) (ENNReal.prod_ne_top fun i _ => by simp)
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set (ℝ × Rd d),
      S = fun n => latticePt d n ⁻¹' (W.lattice (Rn d n) : Set (Pt d)) := ⟨_, rfl⟩
  have hSm : ∀ n, MeasurableSet (S n) := fun n => by
    rw [hS]; exact etabar_weakStar_latticePt d n (W.lattice (Rn d n)).measurableSet
  have hmemS : ∀ n, 0 < Rn d n → ∀ z, z ∈ S n ↔ etabar_weakStar_corner (Rn d n) z ∈ W.set := by
    intro n hn z
    rw [hS]
    exact etabar_weakStar_mem W hn _ _
  -- the corner is near `z`
  have hcorner : ∀ (R : ℝ), 1 ≤ R → ∀ z : ℝ × Rd d,
      (z.1 - (R ^ 2)⁻¹ < (etabar_weakStar_corner R z).1 ∧ (etabar_weakStar_corner R z).1 ≤ z.1) ∧
      ∀ i, z.2 i - R⁻¹ < (etabar_weakStar_corner R z).2 i ∧
        (etabar_weakStar_corner R z).2 i ≤ z.2 i := by
    intro R hR z
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    have key : ∀ (c : ℝ), 0 < c → ∀ t : ℝ,
        t - c⁻¹ < (⌊c * t⌋ : ℝ) / c ∧ (⌊c * t⌋ : ℝ) / c ≤ t := by
      intro c hc t
      have h1 := Int.sub_one_lt_floor (c * t)
      have h2 := Int.floor_le (c * t)
      constructor
      · rw [lt_div_iff₀ hc, sub_mul, inv_mul_cancel₀ hc.ne', mul_comm]; exact h1
      · rw [div_le_iff₀ hc, mul_comm t]; exact h2
    exact ⟨key _ (by positivity) z.1, fun i => key _ hR0 (z.2 i)⟩
  have hout : ∀ n, 1 ≤ Rn d n → ∀ z, z ∉ B → z ∉ W.set ∧ z ∉ S n := by
    intro n hn z hz
    have hn0 : 0 < Rn d n := lt_of_lt_of_le one_pos hn
    have h1 : (Rn d n ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn)
    have h2 : (Rn d n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
    constructor
    · intro h
      apply hz
      rw [hB]
      refine ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, fun i => ?_⟩
      exact ⟨by linarith [(h.2 i).1], by linarith [(h.2 i).2]⟩
    · intro h
      apply hz
      rw [hmemS n hn0] at h
      have hc := hcorner _ hn z
      rw [hB]
      refine ⟨⟨by linarith [h.1.1, hc.1.2], by linarith [h.1.2, hc.1.1]⟩, fun i => ?_⟩
      exact ⟨by linarith [(h.2 i).1, (hc.2 i).2], by linarith [(h.2 i).2, (hc.2 i).1]⟩
  -- almost every point is off the faces of `W`
  have hface : ∀ c : ℝ, (∀ᵐ z : ℝ × Rd d, z.1 ≠ c) ∧ ∀ i, ∀ᵐ z : ℝ × Rd d, z.2 i ≠ c := by
    intro c
    constructor
    · rw [ae_iff]
      have e : {z : ℝ × Rd d | ¬ z.1 ≠ c}
          = {z : ℝ × Rd d | z.1 ∈ ({c} : Set ℝ) ∧ ∀ i, z.2 i ∈ (Set.univ : Set ℝ)} := by
        ext z; simp
      rw [e, etabar_weakStar_vol _ _ fun i => MeasurableSet.univ, Real.volume_singleton, zero_mul]
    · intro i
      rw [ae_iff]
      have e : {z : ℝ × Rd d | ¬ z.2 i ≠ c}
          = {z : ℝ × Rd d | z.1 ∈ (Set.univ : Set ℝ) ∧
              ∀ j, z.2 j ∈ Function.update (fun _ => (Set.univ : Set ℝ)) i {c} j} := by
        ext z
        simp only [ne_eq, not_not, Set.mem_ofPred_eq, Set.mem_univ, true_and]
        constructor
        · intro h j
          rcases eq_or_ne j i with rfl | hj
          · rw [Function.update_self]; exact h
          · rw [Function.update_of_ne hj]; trivial
        · intro h
          have := h i
          rwa [Function.update_self] at this
      rw [e, etabar_weakStar_vol, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      · rw [Function.update_self, Real.volume_singleton]
      · intro j
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self]; exact measurableSet_singleton _
        · rw [Function.update_of_ne hj]; exact MeasurableSet.univ
  have hae : ∀ᵐ z : ℝ × Rd d, z.1 ≠ W.t0 ∧ z.1 ≠ W.t1 ∧ ∀ i, z.2 i ≠ W.lo i ∧ z.2 i ≠ W.hi i := by
    filter_upwards [(hface W.t0).1, (hface W.t1).1,
      ae_all_iff.2 fun i => (hface (W.lo i)).2 i, ae_all_iff.2 fun i => (hface (W.hi i)).2 i]
      with z h1 h2 h3 h4
    exact ⟨h1, h2, fun i => ⟨h3 i, h4 i⟩⟩
  -- membership is eventually the same
  have hIoc : ∀ (u : ℕ → ℝ) (t p q : ℝ), Tendsto u atTop (𝓝 t) → t ≠ p → t ≠ q →
      ∀ᶠ n in atTop, (u n ∈ Set.Ioc p q ↔ t ∈ Set.Ioc p q) := by
    intro u t p q hu hp hq
    have h1 : ∀ᶠ n in atTop, (p < u n ↔ p < t) := by
      rcases lt_or_gt_of_ne hp with h | h
      · filter_upwards [hu.eventually_lt_const h] with n hn
        exact iff_of_false hn.le.not_gt h.le.not_gt
      · filter_upwards [hu.eventually_const_lt h] with n hn
        exact iff_of_true hn h
    have h2 : ∀ᶠ n in atTop, (u n ≤ q ↔ t ≤ q) := by
      rcases lt_or_gt_of_ne hq with h | h
      · filter_upwards [hu.eventually_lt_const h] with n hn
        exact iff_of_true hn.le h.le
      · filter_upwards [hu.eventually_const_lt h] with n hn
        exact iff_of_false hn.not_ge h.not_ge
    filter_upwards [h1, h2] with n hn1 hn2
    exact and_congr hn1 hn2
  have hsq : ∀ (u : ℕ → ℝ) (t : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) →
      (∀ᶠ n in atTop, t - e n < u n ∧ u n ≤ t) → Tendsto u atTop (𝓝 t) := by
    intro u t e he h
    have h1 : Tendsto (fun n => t - e n) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
      (h.mono fun n hn => hn.1.le) (h.mono fun n hn => hn.2)
  have hmem : ∀ᵐ z : ℝ × Rd d, ∀ᶠ n in atTop, (z ∈ S n ↔ z ∈ W.set) := by
    filter_upwards [hae] with z hz
    have hR1 := hRn.eventually_ge_atTop 1
    have ht : Tendsto (fun n => (etabar_weakStar_corner (Rn d n) z).1) atTop (𝓝 z.1) :=
      hsq _ _ (fun n => (Rn d n ^ 2)⁻¹)
        (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hRn))
        (hR1.mono fun n hn => (hcorner _ hn z).1)
    have hx : ∀ i, Tendsto (fun n => (etabar_weakStar_corner (Rn d n) z).2 i) atTop (𝓝 (z.2 i)) :=
      fun i => hsq _ _ (fun n => (Rn d n)⁻¹) (tendsto_inv_atTop_zero.comp hRn)
        (hR1.mono fun n hn => (hcorner _ hn z).2 i)
    filter_upwards [hR1, hIoc _ _ _ _ ht hz.1 hz.2.1,
      eventually_all.2 fun i => hIoc _ _ _ _ (hx i) (hz.2.2 i).1 (hz.2.2 i).2] with n hn h1 h2
    rw [hmemS n (lt_of_lt_of_le one_pos hn)]
    exact and_congr h1 (forall_congr' h2)
  have hbound : ∀ n z, ‖etabar η n z‖ ≤ C := fun n z => by
    rw [Real.norm_eq_abs]; exact hC _
  -- the difference of the two integrals
  have hdiff : Tendsto (fun n => ∫ z, (W.set.indicator (etabar η n) z
      - (S n).indicator (etabar η n) z)) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
      (F := fun n z => W.set.indicator (etabar η n) z - (S n).indicator (etabar η n) z)
      (f := fun _ => (0 : ℝ)) (B.indicator fun _ => C) ?_ ?_ ?_ ?_
    · simpa using h
    · exact Eventually.of_forall fun n =>
        (((etabar_weakStar_etabar η n).indicator hWm).sub
          ((etabar_weakStar_etabar η n).indicator (hSm n))).aestronglyMeasurable
    · filter_upwards [hRn.eventually_ge_atTop 1] with n hn
      refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ B
      · rw [Set.indicator_of_mem hz]
        by_cases h1 : z ∈ W.set <;> by_cases h2 : z ∈ S n <;>
          simp only [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, not_false_eq_true,
            sub_self, sub_zero, zero_sub, norm_neg, norm_zero] <;>
          first
            | exact hC0
            | exact hbound n z
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (hout n hn z hz).1,
          Set.indicator_of_notMem (hout n hn z hz).2, sub_self, norm_zero]
    · exact (integrable_indicator_iff hBm).2 (integrableOn_const hBfin)
    · filter_upwards [hmem] with z hz
      refine tendsto_const_nhds.congr' (hz.mono fun n hn => ?_)
      dsimp only
      by_cases h1 : z ∈ W.set
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hn.2 h1), sub_self]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hn.1 h1), sub_self]
  have hsum := hdiff.add (hbox.comp hRn)
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hRn.eventually_ge_atTop 1] with n hn
  have hn0 : 0 < Rn d n := lt_of_lt_of_le one_pos hn
  have hSeq : S n = latticePt d n ⁻¹' (W.lattice (Rn d n) : Set (Pt d)) := by rw [hS]
  have hint : ∀ A : Set (ℝ × Rd d), MeasurableSet A → A ⊆ B →
      Integrable (A.indicator (etabar η n)) := by
    intro A hA hAB
    refine (integrable_indicator_iff hA).2 (Measure.integrableOn_of_bounded
      (ne_top_of_le_ne_top hBfin (measure_mono hAB))
      (etabar_weakStar_etabar η n).aestronglyMeasurable (M := C) ?_)
    exact Eventually.of_forall (hbound n)
  have hWB : W.set ⊆ B := fun z hz => by
    by_contra h
    exact (hout n hn z h).1 hz
  have hSB : S n ⊆ B := fun z hz => by
    by_contra h
    exact (hout n hn z h).2 hz
  change (∫ z, (W.set.indicator (etabar η n) z - (S n).indicator (etabar η n) z))
      + (∑ p ∈ W.lattice (Rn d n), (η p : ℝ)) / Rn d n ^ (d + 2) = _
  rw [integral_sub (hint _ hWm hWB) (hint _ (hSm n) hSB), ← etabar_weakStar_sum η n hn0, ← hSeq,
    sub_add_cancel, integral_indicator hWm]

/-- The boxes generate the Borel sets. -/
private theorem etabar_weakStar_generate :
    (inferInstance : MeasurableSpace (ℝ × Rd d)) = MeasurableSpace.generateFrom
      {s | ∃ (t0 t1 : ℝ) (lo hi : Fin d → ℝ), s = etabar_weakStar_box t0 t1 lo hi} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  swap
  · rintro s ⟨t0, t1, lo, hi, rfl⟩
    exact etabar_weakStar_box_meas _ _ _ _
  obtain ⟨m, hm⟩ : ∃ m : MeasurableSpace (ℝ × Rd d), m = MeasurableSpace.generateFrom
      {s | ∃ (t0 t1 : ℝ) (lo hi : Fin d → ℝ), s = etabar_weakStar_box t0 t1 lo hi} := ⟨_, rfl⟩
  rw [← hm]
  have hbox : ∀ t0 t1 lo hi, MeasurableSet[m] (etabar_weakStar_box (d := d) t0 t1 lo hi) := by
    intro t0 t1 lo hi
    rw [hm]
    exact MeasurableSpace.measurableSet_generateFrom ⟨t0, t1, lo, hi, rfl⟩
  have hlarge : ∀ x : ℝ, ∀ᶠ N : ℕ in atTop, -(N : ℝ) < x ∧ x ≤ N := by
    intro x
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |x|] with N hN
    have := abs_lt.1 hN
    exact ⟨this.1, this.2.le⟩
  have h1 : @Measurable _ _ m _ (fun z : ℝ × Rd d => z.1) := by
    let := m
    refine measurable_of_Iic fun b => ?_
    have e : (fun z : ℝ × Rd d => z.1) ⁻¹' Set.Iic b
        = ⋃ N : ℕ, etabar_weakStar_box (-N) b (fun _ => -N) (fun _ => N) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, etabar_weakStar_box,
        Set.mem_ofPred_eq, Set.mem_Ioc]
      constructor
      · intro h
        obtain ⟨N, hN1, hN2⟩ := ((hlarge z.1).and (eventually_all.2 fun i => hlarge (z.2 i))).exists
        exact ⟨N, ⟨hN1.1, h⟩, hN2⟩
      · rintro ⟨N, h, -⟩
        exact h.2
    rw [e]
    exact MeasurableSet.iUnion fun N => hbox _ _ _ _
  have h2 : ∀ i, @Measurable _ _ m _ (fun z : ℝ × Rd d => z.2 i) := by
    intro i
    let := m
    refine measurable_of_Iic fun b => ?_
    have e : (fun z : ℝ × Rd d => z.2 i) ⁻¹' Set.Iic b
        = ⋃ N : ℕ, etabar_weakStar_box (-N) N (fun _ => -N)
            (Function.update (fun _ => (N : ℝ)) i b) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, etabar_weakStar_box,
        Set.mem_ofPred_eq, Set.mem_Ioc]
      constructor
      · intro h
        obtain ⟨N, hN1, hN2⟩ := ((hlarge z.1).and (eventually_all.2 fun j => hlarge (z.2 j))).exists
        refine ⟨N, hN1, fun j => ⟨(hN2 j).1, ?_⟩⟩
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self]; exact h
        · rw [Function.update_of_ne hj]; exact (hN2 j).2
      · rintro ⟨N, -, h⟩
        have := (h i).2
        rwa [Function.update_self] at this
    rw [e]
    exact MeasurableSet.iUnion fun N => hbox _ _ _ _
  have h3 : @Measurable (ℝ × Rd d) (ℝ × Rd d) m Prod.instMeasurableSpace
      (fun z => (z.1, WithLp.toLp 2 fun i => z.2 i)) := by
    let := m
    exact h1.prodMk ((PiLp.volume_preserving_toLp (Fin d)).measurable.comp
      (Measurable.of_eval h2))
  intro s hs
  exact h3 hs

theorem etabar_weakStar (η : Config d) (ηmin ηmax : ℤ) (hη : Bdd ηmin ηmax η) (a : ℝ)
    (hbox : ∀ W : Box d,
      Tendsto (fun R : ℝ => (∑ z ∈ W.lattice R, (η z : ℝ)) / R ^ (d + 2)) atTop (𝓝 (a * W.vol))) :
    WeakStar (fun n => etabar η n) (fun _ => a) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max |(ηmin : ℝ)| |(ηmax : ℝ)| := ⟨_, rfl⟩
  have hηC : ∀ p, |(η p : ℝ)| ≤ C := fun p => by
    rw [hC]
    exact abs_le_max_abs_abs (by exact_mod_cast (hη p).1) (by exact_mod_cast (hη p).2)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ × Rd d → ℝ, g = fun n z => etabar η n z - a := ⟨_, rfl⟩
  have hgm : ∀ n, Measurable (g n) := fun n => by
    rw [hg]; exact (etabar_weakStar_etabar η n).sub_const a
  have hgb : ∀ n z, ‖g n z‖ ≤ C + |a| := fun n z => by
    rw [hg, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hηC _) le_rfl)
  have hC0 : 0 ≤ C + |a| := add_nonneg ((abs_nonneg _).trans (hηC 0)) (abs_nonneg _)
  -- bounded sets of finite measure
  have hgi : ∀ n (A : Set (ℝ × Rd d)), volume A ≠ ⊤ → IntegrableOn (g n) A := fun n A hA =>
    Measure.integrableOn_of_bounded hA (hgm n).aestronglyMeasurable (M := C + |a|)
      (Eventually.of_forall (hgb n))
  have hsmall : ∀ n (A : Set (ℝ × Rd d)), volume A ≠ ⊤ →
      ‖∫ z in A, g n z‖ ≤ (C + |a|) * volume.real A := fun n A hA =>
    norm_setIntegral_le_of_norm_le_const hA.lt_top fun z _ => hgb n z
  obtain ⟨K, hK⟩ : ∃ K : ℕ → Set (ℝ × Rd d), K = fun N : ℕ =>
      etabar_weakStar_box (0 : ℝ) N (fun _ => -(N : ℝ)) (fun _ => N) := ⟨_, rfl⟩
  have hKm : ∀ N, MeasurableSet (K N) := fun N => by
    rw [hK]; exact etabar_weakStar_box_meas _ _ _ _
  have hKfin : ∀ N, volume (K N) ≠ ⊤ := fun N => by
    rw [hK]
    unfold etabar_weakStar_box
    dsimp only
    rw [etabar_weakStar_vol _ _ fun i => measurableSet_Ioc]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.prod_ne_top fun i _ => by simp)
  have hfin : ∀ N (s : Set (ℝ × Rd d)), volume (s ∩ K N) ≠ ⊤ := fun N s =>
    ne_top_of_le_ne_top (hKfin N) (measure_mono Set.inter_subset_right)
  -- boxes
  have hbx : ∀ N t0 t1 (lo hi : Fin d → ℝ),
      Tendsto (fun n => ∫ z in etabar_weakStar_box t0 t1 lo hi ∩ K N, g n z) atTop (𝓝 0) := by
    intro N t0 t1 lo hi
    have e : etabar_weakStar_box t0 t1 lo hi ∩ K N = etabar_weakStar_box (max t0 0) (min t1 N)
        (fun i => max (lo i) (-(N : ℝ))) (fun i => min (hi i) N) := by
      rw [hK]
      ext z
      simp only [etabar_weakStar_box, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc,
        max_lt_iff, le_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨⟨h1.1, h3.1⟩, h1.2, h3.2⟩, fun i => ⟨⟨(h2 i).1, (h4 i).1⟩, (h2 i).2, (h4 i).2⟩⟩
      · rintro ⟨⟨⟨h1, h3⟩, h2, h4⟩, h⟩
        exact ⟨⟨⟨h1, h2⟩, fun i => ⟨(h i).1.1, (h i).2.1⟩⟩, ⟨h3, h4⟩,
          fun i => ⟨(h i).1.2, (h i).2.2⟩⟩
    by_cases hne : max t0 0 < min t1 N ∧ ∀ i, max (lo i) (-(N : ℝ)) < min (hi i) N
    · obtain ⟨W, hW⟩ : ∃ W : Box d, W = ⟨max t0 0, min t1 N, fun i => max (lo i) (-(N : ℝ)),
          fun i => min (hi i) N, hne.1, hne.2⟩ := ⟨_, rfl⟩
      have hWs : W.set = etabar_weakStar_box t0 t1 lo hi ∩ K N := by
        rw [e, hW]; rfl
      have hWf : volume W.set ≠ ⊤ := hWs ▸ hfin N _
      have hWv : volume.real W.set = W.vol := by
        have h : volume W.set = volume (Set.Ioc W.t0 W.t1)
            * ∏ i, volume (Set.Ioc (W.lo i) (W.hi i)) :=
          etabar_weakStar_vol _ _ fun i => measurableSet_Ioc
        rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_prod, Box.vol]
        simp only [Real.volume_Ioc]
        rw [ENNReal.toReal_ofReal (sub_nonneg.2 W.t_lt.le)]
        congr 1
        exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (sub_nonneg.2 (W.lt i).le)
      have h := (etabar_weakStar_boxes η C hηC a W (hbox W)).sub_const (a * W.vol)
      rw [sub_self] at h
      rw [← hWs]
      refine h.congr fun n => ?_
      have hi : IntegrableOn (etabar η n) W.set :=
        Measure.integrableOn_of_bounded hWf
          (etabar_weakStar_etabar η n).aestronglyMeasurable (M := C)
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hηC _)
      rw [hg]
      dsimp only
      rw [integral_sub hi (integrableOn_const hWf), setIntegral_const, hWv, smul_eq_mul, mul_comm]
    · have h0 : etabar_weakStar_box t0 t1 lo hi ∩ K N = ∅ := by
        rw [e, Set.eq_empty_iff_forall_notMem]
        intro z hz
        exact hne ⟨hz.1.1.trans_le hz.1.2, fun i => (hz.2 i).1.trans_le (hz.2 i).2⟩
      simp [h0]
  -- every measurable set, inside one bounded box
  have hK' : ∀ N (s : Set (ℝ × Rd d)), MeasurableSet s →
      Tendsto (fun n => ∫ z in s ∩ K N, g n z) atTop (𝓝 0) := by
    intro N
    have huniv : Tendsto (fun n => ∫ z in K N, g n z) atTop (𝓝 0) := by
      have h := hbx N 0 N (fun _ => -(N : ℝ)) (fun _ => N)
      have e : etabar_weakStar_box (0 : ℝ) N (fun _ : Fin d => -(N : ℝ)) (fun _ => N) = K N := by
        rw [hK]
      rwa [e, Set.inter_self] at h
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ => Tendsto (fun n => ∫ z in s ∩ K N, g n z) atTop (𝓝 0))
      etabar_weakStar_generate ?_ ?_ ?_ ?_ ?_
    · rintro s ⟨t0, t1, lo, hi, rfl⟩ u ⟨t0', t1', lo', hi', rfl⟩ -
      refine ⟨max t0 t0', min t1 t1', fun i => max (lo i) (lo' i), fun i => min (hi i) (hi' i), ?_⟩
      ext z
      simp only [etabar_weakStar_box, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc,
        max_lt_iff, le_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨⟨h1.1, h3.1⟩, h1.2, h3.2⟩, fun i => ⟨⟨(h2 i).1, (h4 i).1⟩, (h2 i).2, (h4 i).2⟩⟩
      · rintro ⟨⟨⟨h1, h3⟩, h2, h4⟩, h⟩
        exact ⟨⟨⟨h1, h2⟩, fun i => ⟨(h i).1.1, (h i).2.1⟩⟩, ⟨h3, h4⟩,
          fun i => ⟨(h i).1.2, (h i).2.2⟩⟩
    · simp
    · rintro s ⟨t0, t1, lo, hi, rfl⟩
      exact hbx N t0 t1 lo hi
    · intro s hs ih
      have h := huniv.sub ih
      rw [sub_zero] at h
      refine h.congr fun n => ?_
      have h1 := integral_inter_add_sdiff (μ := volume) (f := g n) (s := K N) hs
        (hgi n _ (hKfin N))
      have e1 : K N ∩ s = s ∩ K N := Set.inter_comm _ _
      have e2 : K N \ s = sᶜ ∩ K N := by rw [Set.sdiff_eq, Set.inter_comm]
      rw [e1, e2] at h1
      linarith
    · intro f hdisj hf ih
      have hd' : Pairwise (Function.onFun Disjoint fun i => f i ∩ K N) := fun i j hij =>
        (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
      have hsum : ∀ n, ∫ z in (⋃ i, f i) ∩ K N, g n z = ∑' i, ∫ z in f i ∩ K N, g n z := by
        intro n
        rw [Set.iUnion_inter]
        refine integral_iUnion (fun i => (hf i).inter (hKm N)) hd' ?_
        rw [← Set.iUnion_inter]
        exact hgi n _ (hfin N _)
      have hmass : ∑' i, volume (f i ∩ K N) ≠ ⊤ := by
        rw [← measure_iUnion hd' fun i => (hf i).inter (hKm N), ← Set.iUnion_inter]
        exact hfin N _
      have hS : Summable fun i => (C + |a|) * volume.real (f i ∩ K N) :=
        (ENNReal.summable_toReal hmass).mul_left _
      have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
        (f := fun n i => ∫ z in f i ∩ K N, g n z) (g := fun _ => (0 : ℝ)) hS ih
        (Eventually.of_forall fun n i => hsmall n _ (hfin N _))
      rw [tsum_zero] at h
      exact h.congr fun n => (hsum n).symm
  -- sets of finite measure in the half space
  have hset : ∀ (s : Set (ℝ × Rd d)), MeasurableSet s → volume.restrict (Half d) s < ⊤ →
      Tendsto (fun n => ∫ z in s, g n z ∂(volume.restrict (Half d))) atTop (𝓝 0) := by
    intro s hs hsf
    have hHm : MeasurableSet (Half d) := measurableSet_lt measurable_const measurable_fst
    rw [Measure.restrict_apply hs] at hsf
    have e : ∀ n, ∫ z in s, g n z ∂(volume.restrict (Half d)) = ∫ z in s ∩ Half d, g n z :=
      fun n => by rw [Measure.restrict_restrict hs]
    simp only [e]
    obtain ⟨u, hu⟩ : ∃ u : Set (ℝ × Rd d), u = s ∩ Half d := ⟨_, rfl⟩
    rw [← hu] at hsf ⊢
    have hum : MeasurableSet u := hu ▸ hs.inter hHm
    have hKmono : Monotone K := by
      intro M N h z hz
      rw [hK] at hz ⊢
      have h' : (M : ℝ) ≤ N := by exact_mod_cast h
      refine ⟨⟨hz.1.1, hz.1.2.trans h'⟩, fun i => ⟨?_, (hz.2 i).2.trans h'⟩⟩
      exact lt_of_le_of_lt (neg_le_neg h') (hz.2 i).1
    have hcover : u ⊆ ⋃ N, K N := by
      intro z hz
      have hz1 : 0 < z.1 := by
        rw [hu] at hz; exact hz.2
      have h1 : ∀ᶠ N : ℕ in atTop, z.1 ≤ N :=
        tendsto_natCast_atTop_atTop.eventually_ge_atTop _
      have h2 : ∀ᶠ N : ℕ in atTop, ∀ i, |z.2 i| < N :=
        eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_gt_atTop _
      obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
      refine Set.mem_iUnion.2 ⟨N, ?_⟩
      rw [hK]
      exact ⟨⟨hz1, hN1⟩, fun i => ⟨(abs_lt.1 (hN2 i)).1, (abs_lt.1 (hN2 i)).2.le⟩⟩
    have htail : Tendsto (fun N => volume.real (u \ K N)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := volume) (s := fun N => u \ K N)
        (fun N => (hum.diff (hKm N)).nullMeasurableSet)
        (fun M N h => Set.sdiff_subset_sdiff_right (hKmono h))
        ⟨0, ne_top_of_le_ne_top hsf.ne (measure_mono Set.sdiff_subset)⟩
      have h0 : ⋂ N, u \ K N = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro z hz
        rw [Set.mem_iInter] at hz
        obtain ⟨N, hN⟩ := Set.mem_iUnion.1 (hcover (hz 0).1)
        exact (hz N).2 hN
      rw [h0, measure_empty] at h
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : Tendsto (fun N => (C + |a|) * volume.real (u \ K N)) atTop (𝓝 0) := by
      simpa using htail.const_mul (C + |a|)
    obtain ⟨N, hN⟩ := (h1.eventually_lt_const (half_pos hε)).exists
    filter_upwards [Metric.tendsto_nhds.1 (hK' N u hum) (ε / 2) (half_pos hε)] with n hn
    rw [dist_zero_right] at hn ⊢
    have hui : IntegrableOn (g n) u := hgi n _ hsf.ne
    rw [← integral_inter_add_sdiff (hKm N) hui]
    have h2 := hsmall n (u \ K N) (ne_top_of_le_ne_top hsf.ne (measure_mono Set.sdiff_subset))
    have h3 := norm_add_le (∫ z in u ∩ K N, g n z) (∫ z in u \ K N, g n z)
    linarith
  -- every integrable function
  intro f hf
  have key : ∀ f : ℝ × Rd d → ℝ, Integrable f (volume.restrict (Half d)) →
      Tendsto (fun n => ∫ z in Half d, g n z * f z) atTop (𝓝 0) := by
    have hgf : ∀ n (f : ℝ × Rd d → ℝ), Integrable f (volume.restrict (Half d)) →
        Integrable (fun z => g n z * f z) (volume.restrict (Half d)) := fun n f hf =>
      hf.bdd_mul (c := C + |a|) (hgm n).aestronglyMeasurable (Eventually.of_forall (hgb n))
    intro f hf
    refine Integrable.induction
      (fun f => Tendsto (fun n => ∫ z in Half d, g n z * f z) atTop (𝓝 0)) ?_ ?_ ?_ ?_ hf
    · intro c s hs hsf
      have h := (hset s hs hsf).mul_const c
      rw [zero_mul] at h
      refine h.congr fun n => ?_
      rw [← integral_mul_const, ← integral_indicator hs]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      exact Set.indicator_mul_right s (g n) (fun _ => c)
    · intro f1 f2 _ hf1 hf2 h1 h2
      have h := h1.add h2
      rw [add_zero] at h
      refine h.congr fun n => ?_
      rw [← integral_add (hgf n f1 hf1) (hgf n f2 hf2)]
      exact integral_congr_ae (Eventually.of_forall fun z => by
        simp only [Pi.add_apply, mul_add])
    · refine isClosed_of_closure_subset fun f hf => ?_
      change Tendsto (fun n => ∫ z in Half d, g n z * f z) atTop (𝓝 0)
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hC1 : (0 : ℝ) < C + |a| + 1 := by linarith
      obtain ⟨h, hh, hdist⟩ := Metric.mem_closure_iff.1 hf (ε / 2 / (C + |a| + 1))
        (div_pos (half_pos hε) hC1)
      filter_upwards [Metric.tendsto_nhds.1 hh (ε / 2) (half_pos hε)] with n hn
      rw [dist_zero_right] at hn ⊢
      have hfi := L1.integrable_coeFn f
      have hhi := L1.integrable_coeFn h
      have h1 : ‖(∫ z in Half d, g n z * f z) - ∫ z in Half d, g n z * h z‖
          ≤ (C + |a|) * dist f h := by
        rw [← integral_sub (hgf n _ hfi) (hgf n _ hhi), dist_eq_norm, L1.norm_eq_integral_norm,
          ← integral_const_mul]
        refine norm_integral_le_of_norm_le ((L1.integrable_coeFn (f - h)).norm.const_mul _)
          ?_
        filter_upwards [Lp.coeFn_sub f h] with z hz
        rw [← mul_sub, norm_mul, hz, Pi.sub_apply]
        exact mul_le_mul_of_nonneg_right (hgb n z) (norm_nonneg _)
      have h2 : (C + |a|) * dist f h ≤ ε / 2 := by
        have h3 := (lt_div_iff₀ hC1).1 hdist
        have h4 := dist_nonneg (x := f) (y := h)
        linarith
      have h5 := norm_le_norm_add_norm_sub' (∫ z in Half d, g n z * f z)
        (∫ z in Half d, g n z * h z)
      linarith
    · intro f1 f2 h12 _ h1
      refine h1.congr fun n => ?_
      exact integral_congr_ae (h12.mono fun z hz => by simp only [hz])
  have h := (key f hf).add_const (∫ z in Half d, a * f z)
  rw [zero_add] at h
  refine h.congr fun n => ?_
  have hfi : Integrable f (volume.restrict (Half d)) := hf
  have h1 : Integrable (fun z => g n z * f z) (volume.restrict (Half d)) :=
    hfi.bdd_mul (c := C + |a|) (hgm n).aestronglyMeasurable (Eventually.of_forall (hgb n))
  rw [← integral_add h1 (hfi.const_mul a)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hg]
  ring

end DirectedSandpile
