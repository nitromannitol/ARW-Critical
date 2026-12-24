/-
Above the driven density the stochastic sandpile does not fixate. If it fixated at a Poisson mean
above the density, two added particles on a box would make some site jump a number of times
proportional to the radius; the chain of scales, run outside the rare bad events of the growth
statement, would then push the odometer to order `n²` somewhere in the box of radius `n` with
probability bounded from below, which the two limits at fixation exclude.
-/
import HighDim.Ident.Pieces
import ArwPoint.EtaCells

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-- A uniform direction is a probability measure. -/
private lemma arrowLaw_prob {d : ℕ} [NeZero d] : IsProbabilityMeasure (arrowLaw d) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨?_⟩
  unfold arrowLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  field_simp

private lemma arrowMeasure_prob {d : ℕ} [NeZero d] : IsProbabilityMeasure (arrowMeasure d) := by
  have := arrowLaw_prob (d := d)
  unfold arrowMeasure
  infer_instance

private lemma sLaw_prob {d : ℕ} [NeZero d] (r : ℝ≥0) : IsProbabilityMeasure (sLaw d r) := by
  have := arrowMeasure_prob (d := d)
  unfold sLaw
  infer_instance

/-- Translating the field and the directions together preserves their joint law. -/
private lemma shift_preserving (hO : SOdoBasics) {d : ℕ} [NeZero d] (r : ℝ≥0) (z : Site d) :
    MeasurePreserving (Prod.map (shiftCfg z) (shiftCfg z)) (sLaw d r) (sLaw d r) := by
  have := arrowMeasure_prob (d := d)
  have hp : MeasurePreserving (shiftCfg z : (Site d → ℕ) → Site d → ℕ)
      (Measure.infinitePi fun _ : Site d => poissonMeasure r)
      (Measure.infinitePi fun _ : Site d => poissonMeasure r) := by
    refine ⟨Measurable.of_eval fun y => measurable_pi_apply (y + z), ?_⟩
    have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : Site d => poissonMeasure r)
      (Equiv.subRight z)
    have e : (MeasurableEquiv.piCongrLeft (fun _ : Site d => ℕ) (Equiv.subRight z) :
        (Site d → ℕ) → Site d → ℕ) = shiftCfg z := by
      funext ν y
      have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site d => ℕ)
        (Equiv.subRight z) ν (y + z)
      simpa [shiftCfg] using this
    rw [e] at h
    exact h
  exact hp.prod ((hO d).law_shift z)

/-- Almost surely every box stabilizes with finitely many jumps from the field with two added
particles on `S`. -/
private lemma ae_finite (hO : SOdoBasics) {d : ℕ} [NeZero d] (r : ℝ≥0) (S : Finset (Site d)) :
    ∀ᵐ ω ∂sLaw d r, ∀ (m : ℕ) (x : Site d),
      sOdoV d (nbox (0 : Site d) m) (ArwPoint.input ω.1 S, ω.2) x ≠ ⊤ := by
  have := arrowMeasure_prob (d := d)
  have hin : Measurable fun ω : SStacks d => (ArwPoint.input ω.1 S, ω.2) := by
    show Measurable fun ω : SStacks d =>
      ((fun x => ω.1 x + if x ∈ S then 2 else 0 : Site d → ℕ), ω.2)
    fun_prop
  have hset : MeasurableSet {ω : SStacks d | ∀ (m : ℕ) (x : Site d),
      sOdoV d (nbox (0 : Site d) m) (ArwPoint.input ω.1 S, ω.2) x ≠ ⊤} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun x =>
      ((hO d).meas _ x).comp hin (measurableSet_singleton ⊤).compl
  exact (Measure.ae_prod_iff_ae_ae hset).2 (Eventually.of_forall fun ν0 =>
    ae_all_iff.2 fun m => (hO d).finite (nbox 0 m) (ArwPoint.input ν0 S))

private lemma nbox_sub {d k n : ℕ} (h : k ≤ n) : nbox (0 : Site d) k ⊆ nbox (0 : Site d) n := by
  intro x hx
  simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_sub,
    zero_add] at hx ⊢
  intro i
  have := hx i
  omega

/-- The configurations which, translated to some centre of the box of radius
`d R₀² + (A + 1) 2ʲ R₀`, lie in the bad event of the scale `2ʲ R₀`, for some `j`. -/
private def badSet {d : ℕ} (A : ℕ) (B : ℕ → Set (SStacks d)) (R0 : ℕ) : Set (SStacks d) :=
  ⋃ j : ℕ, ⋃ x ∈ nbox (0 : Site d) (d * R0 ^ 2 + (A + 1) * (2 ^ j * R0)),
    Prod.map (shiftCfg x) (shiftCfg x) ⁻¹' B (2 ^ j * R0)

/-- At a scale `m ≥ R₀` the box of centres has at most a constant times `m^{2d}` sites. -/
private lemma card_le {d : ℕ} (A R0 m : ℕ) (hR : R0 ≤ m) (hm : 1 ≤ m) :
    (((nbox (0 : Site d) (d * R0 ^ 2 + (A + 1) * m)).card : ℕ) : ℝ)
      ≤ ((2 * d + 2 * A + 3 : ℕ) : ℝ) ^ d * (m : ℝ) ^ (2 * d) := by
  have h1 : d * R0 ^ 2 ≤ d * m ^ 2 := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hR 2)
  have h2 : (A + 1) * m ≤ (A + 1) * m ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero m)
  have h3 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have h : 2 * (d * R0 ^ 2 + (A + 1) * m) + 1 ≤ (2 * d + 2 * A + 3) * m ^ 2 := by nlinarith
  rw [card_nbox_zero, pow_mul, ← mul_pow]
  exact_mod_cast Nat.pow_le_pow_left h d

/-- For a large starting scale the translated bad events of all scales and all centres have
total probability below one. -/
private lemma bad_small (hO : SOdoBasics) {d : ℕ} [NeZero d] (r : ℝ≥0) (A : ℕ) {c : ℝ}
    (hc : 0 < c) (C : ℝ) (B : ℕ → Set (SStacks d))
    (hB : ∀ R, 1 ≤ R → sLaw d r (B R) ≤ ENNReal.ofReal (C * Real.exp (-c * R))) :
    ∃ R0 : ℕ, 1 ≤ R0 ∧ sLaw d r (badSet A B R0) < 1 := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((2 * d + 2 * A + 3 : ℕ) : ℝ) ^ d * max C 0 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (by positivity) (le_max_right _ _)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ≥0∞,
      F = fun m : ℕ => ENNReal.ofReal (K * ((m : ℝ) ^ (2 * d) * Real.exp (-c * m))) := ⟨_, rfl⟩
  have hsum : ∑' m, F m ≠ ⊤ := by
    simp only [hF]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (f := fun m : ℕ => K * ((m : ℝ) ^ (2 * d) * Real.exp (-c * m)))
      (fun m => mul_nonneg hK0 (by positivity))
      ((Real.summable_pow_mul_exp_neg_nat_mul (2 * d) hc).mul_left K)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨R0, hlt, hR0⟩ := (((tendsto_order.1 (ENNReal.tendsto_sum_nat_add F hsum)).2 1
    one_pos).and (eventually_ge_atTop 1)).exists
  refine ⟨R0, hR0, lt_of_le_of_lt ?_ hlt⟩
  have hinj : Function.Injective fun j : ℕ => 2 ^ j * R0 - R0 := by
    refine StrictMono.injective (strictMono_nat_of_lt_succ fun j => ?_)
    have h1 : R0 ≤ 2 ^ j * R0 :=
      le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ two_pos)
    have h2 : 2 ^ (j + 1) * R0 = 2 * (2 ^ j * R0) := by ring
    show 2 ^ j * R0 - R0 < 2 ^ (j + 1) * R0 - R0
    omega
  calc sLaw d r (badSet A B R0)
      ≤ ∑' j : ℕ, ∑ x ∈ nbox (0 : Site d) (d * R0 ^ 2 + (A + 1) * (2 ^ j * R0)),
          sLaw d r (Prod.map (shiftCfg x) (shiftCfg x) ⁻¹' B (2 ^ j * R0)) :=
        (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => measure_biUnion_finset_le _ _)
    _ ≤ ∑' j : ℕ, F (2 ^ j * R0 - R0 + R0) := ENNReal.tsum_le_tsum fun j => ?_
    _ ≤ ∑' k : ℕ, F (k + R0) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj fun k => F (k + R0)
  have h1 : R0 ≤ 2 ^ j * R0 :=
    le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ two_pos)
  have hm1 : 1 ≤ 2 ^ j * R0 := hR0.trans h1
  refine (Finset.sum_le_sum fun x _ => (shift_preserving hO r x).measure_preimage_le _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.sub_add_cancel h1, hF]
  have he : 0 < Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ)) := Real.exp_pos _
  calc ((nbox (0 : Site d) (d * R0 ^ 2 + (A + 1) * (2 ^ j * R0))).card : ℝ≥0∞)
        * sLaw d r (B (2 ^ j * R0))
      ≤ ((nbox (0 : Site d) (d * R0 ^ 2 + (A + 1) * (2 ^ j * R0))).card : ℝ≥0∞)
        * ENNReal.ofReal (C * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ))) := by
        gcongr
        exact hB _ hm1
    _ = ENNReal.ofReal (((nbox (0 : Site d) (d * R0 ^ 2 + (A + 1) * (2 ^ j * R0))).card : ℝ)
        * (C * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ)))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (K * ((((2 ^ j * R0 : ℕ) : ℝ)) ^ (2 * d)
        * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ)))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ ((nbox (0 : Site d) (d * R0 ^ 2 + (A + 1) * (2 ^ j * R0))).card : ℝ)
              * (max C 0 * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ))) := by
              gcongr
              exact le_max_left _ _
          _ ≤ (((2 * d + 2 * A + 3 : ℕ) : ℝ) ^ d * (((2 ^ j * R0 : ℕ) : ℝ)) ^ (2 * d))
              * (max C 0 * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right (card_le A R0 _ h1 hm1)
                (mul_nonneg (le_max_right _ _) he.le)
          _ = _ := by rw [hK]; ring

/-- **Above the driven density the sandpile does not fixate.** -/
theorem SuperAsm_holds : SuperAsm := by
  intro hO hExit hChain hProb hLim d _ hd ρ hρ0 hgrow r hr hfix
  have hd0 : 0 < d := by omega
  have hr0 : 0 < r := by exact_mod_cast hρ0.trans_lt hr
  have := sLaw_prob (d := d) r
  obtain ⟨A, hA, c, hc, C, hG⟩ := hgrow r hr.ne' 4 (by norm_num)
  choose! B _ _ hBp hBg using hG
  obtain ⟨R0, hR0, hbad⟩ := bad_small hO r A hc C B hBp
  set k := d * R0 ^ 2
  have hk1 : 1 ≤ k := Nat.mul_pos hd0 (pow_pos hR0 2)
  obtain ⟨hav, hmax⟩ := hProb d hd r hr0 hfix k
  refine hLim d hd r k hav hmax (1 / 4 / (2 * A + 1) ^ 2) (by positivity)
    (1 - sLaw d r (badSet A B R0)) (tsub_pos_of_lt hbad) ?_
  filter_upwards [eventually_ge_atTop (2 * (k + 1))] with n hn
  have hcompl : 1 - sLaw d r (badSet A B R0) ≤ sLaw d r (badSet A B R0)ᶜ := by
    have := measure_union_le (μ := sLaw d r) (badSet A B R0) (badSet A B R0)ᶜ
    rw [Set.union_compl_self, measure_univ] at this
    exact tsub_le_iff_left.2 this
  refine hcompl.trans (measure_mono_ae ?_)
  filter_upwards [ae_finite hO r (nbox (0 : Site d) k)] with ω hf
  intro hω
  have hω' : ω ∉ badSet A B R0 := hω
  -- Some site of the box of radius `k` makes at least `R₀²` jumps.
  obtain ⟨x, hx, hxk⟩ := hExit d k hk1 (ArwPoint.input ω.1 (nbox 0 k)) ω.2
    (fun y hy => by simp [ArwPoint.input, hy]) (hf k)
  set o := sOdoV d (nbox 0 k) (ArwPoint.input ω.1 (nbox 0 k), ω.2) x
  have ho : o ≠ ⊤ := hf k x
  have h3 : R0 ^ 2 ≤ o.toNat := by
    refine le_of_mul_le_mul_left ?_ hd0
    have h2 := hxk
    rw [← ENat.natCast_toNat ho] at h2
    show k ≤ d * o.toNat
    exact_mod_cast h2
  have hR : (R0 : ℕ∞) ^ 2 ≤ sOdoV d (nbox 0 n) (ArwPoint.input ω.1 (nbox 0 k), ω.2) x := by
    have h4 : ((R0 ^ 2 : ℕ) : ℕ∞) ≤ o := by
      rw [← ENat.natCast_toNat ho]
      exact_mod_cast h3
    exact_mod_cast h4.trans ((hO d).mono_set _ _ _ (nbox_sub (by omega)) x)
  -- Outside the bad events the chain of scales reaches the order `n²`.
  obtain ⟨y, hy, hle⟩ := hChain d hd A R0 k n hA hR0 ω.1 ω.2 (hf n) ⟨x, hx, hR⟩
    fun j z hz t hst hu hV =>
      ((hBg _ (hR0.trans (le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ two_pos)))
        (Prod.map (shiftCfg z) (shiftCfg z) ω)
        (fun hmem => hω' (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨z, hz, hmem⟩⟩))
        t hst hu).2 hr hV)
  show ∃ y ∈ nbox (0 : Site d) n, _
  refine ⟨y, hy, le_trans ?_ hle⟩
  have e : ((n - k - 1 : ℕ) : ℝ) + (k + 1) = n := by
    exact_mod_cast (show n - k - 1 + (k + 1) = n by omega)
  have hn' : 2 * ((k : ℝ) + 1) ≤ n := by exact_mod_cast hn
  have h5 : (n : ℝ) / 2 ≤ ((n - k - 1 : ℕ) : ℝ) := by linarith
  calc 1 / 4 / (2 * (A : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2
        = ((n : ℝ) / 2) ^ 2 / (2 * A + 1) ^ 2 := by ring
    _ ≤ _ := by gcongr

end ArwHighDim
