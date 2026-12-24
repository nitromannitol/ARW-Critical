/-
Extinction after an upper exit has probability `o(ε)` (l.200). Read on the tree of states, the event
is that a generation reaches the width `D^{m₀}` and the tree dies. Every state of positive width
survives with probability at least `ε/2`, and a width is at most `2^{h+1}`, so `ExtinctStmt` gives
`(1 - ε/2)^{D^{m₀}/2^{h+1}}`, which is `o(ε)` since `ε ≥ D^{-k}` and `2 m₀ > 3k`.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.BranchLaplace
import HighDimSeeded.Cuts.Oriented

set_option autoImplicit false

open Filter MeasureTheory ArwMonotonicity ArwThreshold
open scoped Topology ENNReal

namespace ArwHighDim.Seeded

namespace SurviveExitProof

/-- An event of a mixture is at most the common bound of its parts. -/
lemma mixture_le {ι α : Type*} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ι → ℝ≥0∞) (ν : ι → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    (e : μ = ∑ i, c i • ν i) (E : Set α) (b : ℝ≥0∞) (hb : ∀ i, ν i E ≤ b) : μ E ≤ b := by
  have h1 : ∑ i, c i = 1 := by
    have := congrArg (fun m : Measure α => m Set.univ) e
    simpa using this.symm
  rw [e, Measure.coe_finsetSum, Finset.sum_apply]
  refine (Finset.sum_le_sum (g := fun i => c i * b) fun i _ => ?_).trans ?_
  · rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (hb i) _
  · rw [← Finset.sum_mul, h1, one_mul]

/-- `(1 - q)^n` against a power. -/
lemma pow_le {q y : ℝ} {n : ℕ} (hq1 : q ≤ 1) (hy : 0 < y) (hn : y ≤ q * n) :
    (1 - q) ^ n ≤ 2 / y ^ 2 := by
  have h1 : (1 - q) ^ n ≤ Real.exp (-y) := by
    refine (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg q) n).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  refine h1.trans ?_
  have h2 := Real.quadratic_le_exp_of_nonneg hy.le
  rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  nlinarith

end SurviveExitProof

open SurviveExitProof in
theorem SurviveExitStmt_holds : SurviveExitStmt := by
  intro branch tree root count extinct lam hlam k h hk h4 hh ε hε hεk
  have hh1 : 1 ≤ h := by omega
  have hh4 : 4 ≤ h := by omega
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  have hu : uOf lam = 1 - sOf lam := rfl
  have hεpos : ∀ᶠ d in atTop, 0 < ε d := by
    filter_upwards [hεk, eventually_ge_atTop 1] with d hd h1
    refine lt_of_lt_of_le (pow_pos ?_ _) hd
    have : (0 : ℝ) < d := by exact_mod_cast h1
    unfold tauOf
    positivity
  have hrh := (root lam hlam h hh4).1
  have hr : ∀ᶠ d in atTop, rh d lam h + ε d ∈ Set.Icc (0 : ℝ) 1 := by
    have : Tendsto (fun d => rh d lam h + ε d) atTop (𝓝 (sOf lam)) := by
      simpa using hrh.add hε
    filter_upwards [this.eventually (Ioo_mem_nhds hs0 hs1)] with d hd
    exact Set.Ioo_subset_Icc_self hd
  have hsurv : ∀ᶠ d in atTop, ∀ t : State h, 0 < stateWidth t → ε d / 2 ≤
      (gwLaw (offAt lam h (rh d lam h + ε d) 1 (tauOf d))).real
        {ξ | ∀ n, 0 < genSum t ξ (fun _ => 1) n} := by
    refine eventually_all.2 fun t => ?_
    by_cases ht : 0 < stateWidth t
    swap
    · exact Eventually.of_forall fun d h' => absurd h' ht
    have hlim := (branch lam hlam h hh4 ε hε hεpos).2 t
    have h1 : (1 : ℝ) / 2 < stateWidth t / (sOf lam * uOf lam) := by
      have hW := one_le_stateWidth t ht.ne'
      have hsu : 0 < sOf lam * uOf lam := mul_pos hs0 (by rw [hu]; linarith)
      rw [lt_div_iff₀ hsu, hu]
      nlinarith
    filter_upwards [hlim.eventually (eventually_gt_nhds h1), hεpos] with d hd h0 _
    have := (lt_div_iff₀ h0).1 hd
    linarith
  have hbound : ∀ᶠ d in atTop, (marksLaw d lam (rh d lam h + ε d) 1).real
        {ω | UpAt h ω h ((2 * d) ^ m₀ k) ((2 * d) ^ a₀ k) ∧ ¬ Surv h ω} / ε d
      ≤ 8 * ((2 : ℝ) ^ (h + 1)) ^ 2 / (2 * d) := by
    filter_upwards [hr, hsurv, hεpos, hεk, hε.eventually (eventually_le_nhds zero_lt_one),
      eventually_ge_atTop (2 ^ (h + 1))] with d hrd hsd h0 hkd h1 hd
    set D : ℝ := 2 * (d : ℝ) with hD
    have hd1 : 1 ≤ d := le_trans Nat.one_le_two_pow hd
    have hD1 : (1 : ℝ) ≤ D := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      rw [hD]; linarith
    have hD0 : (0 : ℝ) < D := by linarith
    set B : ℝ := 2 ^ (h + 1) with hB
    have hB0 : 0 < B := by positivity
    set M : ℕ := (2 * d) ^ m₀ k with hM
    have hMR : (M : ℝ) = D ^ m₀ k := by rw [hM, hD]; push_cast; ring
    set q : ℝ := ε d / 2 with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := by rw [hq]; linarith
    set r : ℝ := rh d lam h + ε d with hrdef
    set off := offAt lam h r 1 (tauOf d) with hoff
    set n := ⌈(M : ℝ) / B⌉₊ with hn
    have H := tree lam hlam h hh1 d hd r hrd 1 ⟨zero_le_one, le_rfl⟩ true
    have hIs : IsOff off := H.1
    have := BranchLaplace.isProbabilityMeasure_gwLaw hIs
    have : IsProbabilityMeasure (marksLaw d lam r 1) := by unfold marksLaw; infer_instance
    set X : Marks d → ℕ → Option (State h) := fun ω v => vstate true h ω v with hX
    have hXm : Measurable X :=
      Measurable.of_eval fun v => BranchLaplace.measurable_vstate true h d v
    set E : Set (ℕ → Option (State h)) :=
      {x | (∃ j, (M : ℝ) ≤ ∑ v ∈ genSet j, (x v).elim 0 stateWidth) ∧
        ∃ m, ∑ v ∈ genSet m, (x v).elim 0 (fun _ => (1 : ℝ)) = 0} with hE
    have hsum : ∀ (f : State h → ℝ) (m : ℕ), Measurable fun x : ℕ → Option (State h) =>
        ∑ v ∈ genSet m, (x v).elim 0 f := fun f m =>
      Finset.measurable_sum _ fun v _ =>
        (measurable_of_countable fun o : Option (State h) => o.elim 0 f).comp
          (measurable_pi_apply v)
    have hEm : MeasurableSet E := by
      have e : E = (⋃ j, {x | (M : ℝ) ≤ ∑ v ∈ genSet j, (x v).elim 0 stateWidth}) ∩
          ⋃ m, {x | ∑ v ∈ genSet m, (x v).elim 0 (fun _ => (1 : ℝ)) = 0} := by
        ext x
        simp only [hE, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
      rw [e]
      exact (MeasurableSet.iUnion fun j => measurableSet_le measurable_const (hsum _ j)).inter
        (MeasurableSet.iUnion fun m => measurableSet_eq_fun (hsum _ m) measurable_const)
    have hsub : {ω : Marks d | UpAt h ω h M ((2 * d) ^ a₀ k) ∧ ¬ Surv h ω} ⊆ X ⁻¹' E := by
      rintro ω ⟨⟨T, _, hT, _⟩, hns⟩
      have C := count d h ω hh1 hd
      refine ⟨⟨T, ?_⟩, ?_⟩
      · rw [hX]
        dsimp only
        rw [← C.2 T]
        exact_mod_cast hT
      · unfold Surv at hns
        push Not at hns
        obtain ⟨m, hm⟩ := hns
        refine ⟨m, ?_⟩
        rw [hX]
        dsimp only
        rw [← C.1 m, Nat.le_zero.1 hm, Nat.cast_zero]
    have hmap : (marksLaw d lam r 1).map X E ≤ ENNReal.ofReal ((1 - q) ^ n) := by
      have hg : ∀ t : State h, Measurable fun (ξ : ℕ → State h → Off (State h)) (v : ℕ) =>
          gwType t ξ v := fun t =>
        Measurable.of_eval fun v => BranchLaplace.measurable_gwType t v
      have : IsProbabilityMeasure ((marksLaw d lam r 1).map X) :=
        ⟨by rw [Measure.map_apply hXm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : ∀ t : State h, IsProbabilityMeasure
          ((gwLaw off).map fun ξ v => gwType t ξ v) := fun t =>
        ⟨by rw [Measure.map_apply (hg t) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      refine mixture_le _ _ _ H.2.2 E _ fun t => ?_
      rw [Measure.map_apply (hg t) hEm]
      have X1 := extinct (State h) off stateWidth t B M q hIs hB0 hq0 hq1
        (fun t => ⟨stateWidth_nonneg t, stateWidth_le t⟩) hsd
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal X1
    have hP : (marksLaw d lam r 1).real
        {ω : Marks d | UpAt h ω h M ((2 * d) ^ a₀ k) ∧ ¬ Surv h ω} ≤ (1 - q) ^ n := by
      refine ENNReal.toReal_le_of_le_ofReal (pow_nonneg (by linarith) _) ?_
      exact (measure_mono hsub).trans
        ((Measure.le_map_apply hXm.aemeasurable E).trans hmap)
    set y : ℝ := ε d * D ^ m₀ k / (2 * B) with hy
    have hy0 : 0 < y := by positivity
    have hyn : y ≤ q * n := by
      have : (M : ℝ) / B ≤ n := Nat.le_ceil _
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this hq0)
      rw [hy, hq, hMR]
      field_simp
    have hbig : D ≤ ε d ^ 3 * (D ^ m₀ k) ^ 2 := by
      have e1 : D⁻¹ ^ k ≤ ε d := by
        rwa [show D⁻¹ = tauOf d by rw [tauOf, hD, one_div]]
      have e2 : (D⁻¹ ^ k) ^ 3 ≤ ε d ^ 3 := pow_le_pow_left₀ (by positivity) e1 3
      refine le_trans ?_ (mul_le_mul_of_nonneg_right e2 (by positivity))
      rw [← pow_mul, ← pow_mul, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity),
        ← pow_succ']
      refine pow_le_pow_right₀ hD1 ?_
      unfold m₀
      omega
    calc _ ≤ 2 / y ^ 2 / ε d := by
          gcongr
          exact hP.trans (pow_le hq1 hy0 hyn)
      _ = 8 * B ^ 2 / (ε d ^ 3 * (D ^ m₀ k) ^ 2) := by
          rw [hy]
          field_simp
          ring
      _ ≤ 8 * B ^ 2 / D := div_le_div_of_nonneg_left (by positivity) hD0 hbig
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun d : ℕ => 8 * ((2 : ℝ) ^ (h + 1)) ^ 2 / (2 * d)) ?_ ?_ hbound
  · exact tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two)
  · filter_upwards [hεpos] with d hd
    exact div_nonneg measureReal_nonneg hd.le

end ArwHighDim.Seeded
