/-
Below the driven density the stochastic sandpile fixates: a chain of scales and a union bound.
-/
import HighDim.Ident.Pieces

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

private lemma sub_arrowLaw_prob (d : ℕ) [NeZero d] : IsProbabilityMeasure (arrowLaw d) := by
  have hd : (0 : ℝ) < 2 * d := by
    have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  refine ⟨?_⟩
  rw [arrowLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  have : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp

private lemma sub_mem_nbox {d : ℕ} (x y : Site d) (L : ℕ) :
    y ∈ nbox x L ↔ ∀ i, x i - L ≤ y i ∧ y i ≤ x i + L := by
  simp [nbox, Fintype.mem_piFinset]

private lemma sub_card_nbox (d L : ℕ) : (nbox (0 : Site d) L).card = (2 * L + 1) ^ d := by
  have h : ((L : ℤ) + 1 + (L : ℤ)).toNat = 2 * L + 1 := by omega
  simp [nbox, Fintype.card_piFinset, Int.card_Icc, h]

private lemma sub_isCube (d n : ℕ) (x : Site d) :
    IsCube ((nbox (0 : Site d) n).image fun w => w - x) := by
  refine ⟨fun i => -(n : ℤ) - x i, 2 * n + 1, by omega, ?_⟩
  ext w
  simp only [Finset.mem_image, ArwDensity.shift, Finset.mem_map, Equiv.toEmbedding_apply,
    Equiv.coe_addRight, ArwDensity.cube, Fintype.mem_piFinset, Finset.mem_Ico, sub_mem_nbox,
    Pi.zero_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun i => v i + n, fun i => ?_, ?_⟩
    · have := hv i
      push_cast
      omega
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fun i => v i - n, fun i => ?_, ?_⟩
    · have := hv i
      push_cast at this ⊢
      omega
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring

/-- A product of one law over the sites does not change when the sites are translated. -/
private lemma sub_translate_preserving {d : ℕ} {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (z : Site d) :
    MeasurePreserving (fun f : Site d → β => fun y => f (y + z))
      (Measure.infinitePi fun _ : Site d => ν) (Measure.infinitePi fun _ : Site d => ν) := by
  have hm : Measurable (fun f : Site d → β => fun y => f (y + z)) :=
    Measurable.of_eval fun y => measurable_pi_apply (y + z)
  refine ⟨hm, ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : Site d => ν) (Equiv.subRight z)
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Site d => β) (Equiv.subRight z) :
        (Site d → β) → Site d → β) = fun f y => f (y + z) := by
    funext f y
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site d => β)
      (Equiv.subRight z) f (y + z)
    simpa using this
  rw [e] at h
  exact h

/-- The terms of the union bound, summed over the scales, are small for a large starting scale. -/
private lemma sub_tail (d A : ℕ) (c C : ℝ) (hc : 0 < c) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧ ∀ R0 : ℕ, 1 ≤ R0 →
      ∑' j : ℕ, ((nbox (0 : Site d) ((A + 1) * (2 ^ j * R0))).card : ℝ≥0∞)
          * ENNReal.ofReal (C * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ)))
        ≤ ENNReal.ofReal (s R0) := by
  set q : ℝ := Real.exp (-(c / 2)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    linarith
  set K : ℝ := (2 * A + 3 : ℝ) ^ d * (d.factorial * (2 / c) ^ d) * max C 0 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨fun R0 => K * q ^ R0 * (1 - q)⁻¹, ?_, fun R0 hR0 => ?_⟩
  · have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul K).mul_const (1 - q)⁻¹
    simpa using h
  have hterm : ∀ j : ℕ, ((nbox (0 : Site d) ((A + 1) * (2 ^ j * R0))).card : ℝ≥0∞)
        * ENNReal.ofReal (C * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ)))
      ≤ ENNReal.ofReal (K * q ^ R0 * q ^ j) := by
    intro j
    set R := 2 ^ j * R0 with hR
    have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hRj : R0 + j ≤ R := by
      have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
      have h2 : (j + 1) * R0 ≤ R := Nat.mul_le_mul_right R0 h1
      have h3 : j ≤ j * R0 := Nat.le_mul_of_pos_right j hR0
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    have hcard : ((nbox (0 : Site d) ((A + 1) * R)).card : ℝ) ≤ (2 * A + 3 : ℝ) ^ d * (R : ℝ) ^ d := by
      rw [sub_card_nbox, ← mul_pow]
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ d
      nlinarith
    have hpow : (R : ℝ) ^ d ≤ d.factorial * (2 / c) ^ d * Real.exp (c / 2 * R) := by
      have h1 := Real.pow_div_factorial_le_exp (c / 2 * R) (by positivity) d
      rw [div_le_iff₀ (by positivity)] at h1
      have h2 : (R : ℝ) ^ d = (2 / c) ^ d * (c / 2 * R) ^ d := by
        rw [← mul_pow]
        congr 1
        field_simp
      rw [h2]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      ring
    have hexp : Real.exp (c / 2 * R) * Real.exp (-c * R) ≤ q ^ R0 * q ^ j := by
      rw [← pow_add, hq, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have : ((R0 + j : ℕ) : ℝ) ≤ R := by exact_mod_cast hRj
      nlinarith
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((nbox (0 : Site d) ((A + 1) * R)).card : ℝ) * (C * Real.exp (-c * R))
        ≤ ((nbox (0 : Site d) ((A + 1) * R)).card : ℝ) * (max C 0 * Real.exp (-c * R)) := by
          gcongr
          exact le_max_left _ _
      _ ≤ ((2 * A + 3 : ℝ) ^ d * (d.factorial * (2 / c) ^ d * Real.exp (c / 2 * R)))
            * (max C 0 * Real.exp (-c * R)) := by
          refine mul_le_mul_of_nonneg_right (hcard.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = K * (Real.exp (c / 2 * R) * Real.exp (-c * R)) := by
          rw [hK]
          ring
      _ ≤ K * (q ^ R0 * q ^ j) := mul_le_mul_of_nonneg_left hexp hK0
      _ = K * q ^ R0 * q ^ j := by ring
  refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
  have hsum : Summable fun j : ℕ => K * q ^ R0 * q ^ j :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum, tsum_mul_left,
    tsum_geometric_of_lt_one hq0.le hq1]

theorem SubPiece_holds : SubPiece := by
  intro hbasic htuple d _ hd ρ hgrow r hr
  have hF := hbasic d
  have := sub_arrowLaw_prob d
  have hprob : IsProbabilityMeasure (arrowMeasure d) := by
    unfold arrowMeasure
    infer_instance
  obtain ⟨A, hA, c, hc, C, hG⟩ := hgrow r hr.ne 4 (by norm_num)
  choose B hBm _ hBp hBs using hG
  set μ := (Measure.infinitePi fun _ : Site d => poissonMeasure r).prod (arrowMeasure d) with hμ
  -- all finite-volume odometers are finite
  have hfin : ∀ᵐ ω ∂μ, ∀ (V : Finset (Site d)) (x : Site d), sOdoV d V ω x ≠ ⊤ := by
    rw [ae_all_iff]
    intro V
    rw [ae_all_iff]
    intro x
    have hS : MeasurableSet {ω : SStacks d | sOdoV d V ω x ≠ ⊤} :=
      (hF.meas V x (measurableSet_singleton ⊤)).compl
    refine (Measure.ae_prod_iff_ae_ae hS).2 (Eventually.of_forall fun h => ?_)
    exact (hF.finite V h).mono fun a ha => ha x
  have hshift : ∀ x : Site d, MeasurePreserving
      (fun ω : SStacks d => (shiftCfg x ω.1, shiftCfg x ω.2)) μ μ := fun x =>
    (sub_translate_preserving (poissonMeasure r) x).prod (hF.law_shift x)
  -- the chain of scales
  have hchain : ∀ (ω : SStacks d), (∀ (V : Finset (Site d)) (x : Site d), sOdoV d V ω x ≠ ⊤) →
      ∀ n R0 : ℕ, 1 ≤ R0 → (R0 : ℕ∞) ^ 2 ≤ sOdoV d (nbox 0 n) ω 0 →
      ∃ j : ℕ, ∃ x ∈ nbox (0 : Site d) ((A + 1) * (2 ^ j * R0)),
        ∃ h1 : 1 ≤ 2 ^ j * R0, (shiftCfg x ω.1, shiftCfg x ω.2) ∈ B (2 ^ j * R0) h1 := by
    intro ω hω n R0 hR0 h0
    by_contra hcon
    push Not at hcon
    set m : Site d → ℕ := fun y => (sOdoV d (nbox 0 n) ω y).toNat with hm
    have hstep : ∀ j : ℕ, ∃ x ∈ nbox (0 : Site d) ((A + 1) * (2 ^ j * R0)),
        (2 ^ j * R0) ^ 2 ≤ m x := by
      intro j
      induction j with
      | zero =>
        refine ⟨0, ?_, ?_⟩
        · rw [sub_mem_nbox]
          intro i
          constructor <;> simp
        · rw [← ENat.natCast_toNat (hω (nbox 0 n) 0)] at h0
          simp only [pow_zero, one_mul]
          exact_mod_cast h0
      | succ j ih =>
        obtain ⟨x, hx, hmx⟩ := ih
        set R := 2 ^ j * R0 with hR
        have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.2 (by positivity)
        have hRs : 2 ^ (j + 1) * R0 = 2 * R := by
          rw [hR, pow_succ]
          ring
        rw [hRs]
        by_cases hbig : ∃ y ∈ nbox x (A * R + 1), (2 * R) ^ 2 ≤ m y
        · obtain ⟨y, hy, hmy⟩ := hbig
          refine ⟨y, ?_, hmy⟩
          rw [sub_mem_nbox] at hx hy ⊢
          intro i
          have h1 := hx i
          have h2 := hy i
          have h3 : A * R + 1 ≤ (A + 1) * R := by
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have h4 : (A + 1) * (2 * R) = (A + 1) * R + (A + 1) * R := by ring
          rw [h4]
          simp only [Pi.zero_apply] at h1 ⊢
          omega
        · exfalso
          push Not at hbig
          set W := (nbox (0 : Site d) n).image (fun w => w - x) with hW
          have htr : ∀ y, sOdoV d W (shiftCfg x ω.1, shiftCfg x ω.2) y
              = sOdoV d (nbox 0 n) ω (y + x) := fun y => hF.translate x _ ω.1 ω.2 y
          have hfinW : ∀ y, sOdoV d W (shiftCfg x ω.1, shiftCfg x ω.2) y ≠ ⊤ := by
            intro y
            rw [htr]
            exact hω _ _
          have hcap : ∀ y ∈ nbox (0 : Site d) (A * R + 1),
              ((sOdoV d W (shiftCfg x ω.1, shiftCfg x ω.2) y).toNat : ℝ) ≤ 4 * (R : ℝ) ^ 2 := by
            intro y hy
            have hyx : y + x ∈ nbox x (A * R + 1) := by
              rw [sub_mem_nbox] at hy ⊢
              intro i
              have := hy i
              simp only [Pi.zero_apply, Pi.add_apply] at this ⊢
              omega
            have h1 := hbig (y + x) hyx
            rw [htr]
            have h2 : m (y + x) ≤ 4 * R ^ 2 := by
              rw [mul_pow] at h1
              omega
            exact_mod_cast h2
          have hst := htuple d (by omega) W (sub_isCube d n x) (shiftCfg x ω.1) (shiftCfg x ω.2) hfinW
            (A * R) R 4 hcap
          have hbad : (shiftCfg x ω.1, shiftCfg x ω.2) ∉ B R hR1 := fun hmem =>
            hcon j x hx hR1 hmem
          refine (hBs R hR1 _ hbad _ hst ?_).1 (by exact_mod_cast hr) rfl
          change (R : ℝ) ^ 2 ≤ ((sOdoV d W (shiftCfg x ω.1, shiftCfg x ω.2) 0).toNat : ℝ)
          rw [htr, zero_add]
          exact_mod_cast hmx
    -- the odometer on the box is bounded
    set M := (nbox (0 : Site d) n).sup m with hM
    have hbound : ∀ x, m x ≤ M := by
      intro x
      by_cases hx : x ∈ nbox (0 : Site d) n
      · exact Finset.le_sup hx
      · simp [hm, hF.outside _ ω x hx]
    obtain ⟨x, _, hx⟩ := hstep M
    have h1 : M < 2 ^ M := Nat.lt_two_pow_self
    have h2 : 2 ^ M ≤ 2 ^ M * R0 := Nat.le_mul_of_pos_right _ hR0
    have h3 : 2 ^ M * R0 ≤ (2 ^ M * R0) ^ 2 := Nat.le_self_pow two_ne_zero _
    have h4 := hbound x
    omega
  -- the union bound
  obtain ⟨s, hs, hsum⟩ := sub_tail d A c C hc
  have hbound : ∀ R0 : ℕ, 1 ≤ R0 →
      μ {ω | (∀ (V : Finset (Site d)) (x : Site d), sOdoV d V ω x ≠ ⊤) ∧
        sOdometer d ω 0 = ⊤} ≤ ENNReal.ofReal (s R0) := by
    intro R0 hR0
    set E : ℕ → Set (SStacks d) := fun n =>
      {ω | (∀ (V : Finset (Site d)) (x : Site d), sOdoV d V ω x ≠ ⊤) ∧
        (R0 : ℕ∞) ^ 2 ≤ sOdoV d (nbox 0 n) ω 0} with hE
    have hmono : Monotone E := by
      intro n n' hnn ω hω
      refine ⟨hω.1, hω.2.trans (hF.mono_set _ _ ω (fun y hy => ?_) 0)⟩
      rw [sub_mem_nbox] at hy ⊢
      intro i
      have := hy i
      omega
    have hsubset : {ω | (∀ (V : Finset (Site d)) (x : Site d), sOdoV d V ω x ≠ ⊤) ∧
        sOdometer d ω 0 = ⊤} ⊆ ⋃ n, E n := by
      intro ω hω
      have htop := hω.2
      rw [hF.cubes ω 0, iSup_eq_top] at htop
      obtain ⟨n, hn⟩ := htop ((R0 : ℕ∞) ^ 2)
        (lt_top_iff_ne_top.2 (by exact_mod_cast ENat.natCast_ne_top (R0 ^ 2)))
      exact Set.mem_iUnion.2 ⟨n, hω.1, hn.le⟩
    refine (measure_mono hsubset).trans ?_
    rw [hmono.measure_iUnion]
    refine iSup_le fun n => ?_
    have hcover : E n ⊆ ⋃ j : ℕ, ⋃ x ∈ nbox (0 : Site d) ((A + 1) * (2 ^ j * R0)),
        (fun ω : SStacks d => (shiftCfg x ω.1, shiftCfg x ω.2)) ⁻¹'
          (B (2 ^ j * R0) (Nat.one_le_iff_ne_zero.2 (by positivity))) := by
      intro ω hω
      obtain ⟨j, x, hx, _, hmem⟩ := hchain ω hω.1 n R0 hR0 hω.2
      exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨x, hx, hmem⟩⟩
    refine (measure_mono hcover).trans ((measure_iUnion_le _).trans ?_)
    refine (ENNReal.tsum_le_tsum fun j => ?_).trans (hsum R0 hR0)
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : 1 ≤ 2 ^ j * R0 := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [(hshift x).measure_preimage (hBm _ h1).nullMeasurableSet]
    exact hBp _ h1
  have hzero : μ {ω | (∀ (V : Finset (Site d)) (x : Site d), sOdoV d V ω x ≠ ⊤) ∧
      sOdometer d ω 0 = ⊤} = 0 := by
    have h1 : Tendsto (fun R0 => ENNReal.ofReal (s R0)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hs
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto h1 ((eventually_ge_atTop 1).mono hbound))
  change ∀ᵐ ω ∂μ, sOdometer d ω 0 ≠ ⊤
  filter_upwards [hfin, measure_eq_zero_iff_ae_notMem.1 hzero] with ω h1 h2 h3
  exact h2 ⟨h1, h3⟩

end ArwHighDim
