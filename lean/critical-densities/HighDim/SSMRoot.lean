/-
`DrivenSSMExpansion` from the pieces of SSMPieces.lean and the pieces of the expansion of
activated random walk which hold for every law of the bits. Everything here is proved; the pieces
of SSMPieces.lean are premises.
-/
import HighDim.SSMPieces
import HighDim.Root
import HighDim.LoopBound
import HighDim.Violations
import HighDim.Factorization
import HighDim.Counting
import HighDim.WalkSmall
import HighDim.Bonferroni
import HighDim.OneStep
import HighDim.ExpAlgebra
import HighDim.DepthStep
import HighDim.CondExpansion
import HighDim.LogExpansion
import HighDim.LpolFrom
import HighDim.TinySmall
import HighDim.Embeddings
import ArwStacks.SharedAll

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-- The terminal law of the sandpile on a finite set is a probability. -/
theorem ssm_statProb (d : ℕ) [NeZero d] (V : Finset (Site d)) :
    IsProbabilityMeasure ((gridNet d V).stat parityBits) := by
  have hstat : Stationary (parityBits (V := V)) := (BitLawsStationary_holds V).2
  have := hstat.prob
  obtain ⟨hdet, hF, _⟩ := SelectionProb_holds (net := gridNet d V) (ν := parityBits) hstat
    (GridTransient_holds d V)
  have h0 : (gridNet d V).law parityBits (gridNet d V).Fev ≠ 0 := by
    rw [hF]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have : IsFiniteMeasure ((gridNet d V).law parityBits) := by
    have : IsProbabilityMeasure (gridNet d V).dirLaw := by
      unfold Net.dirLaw
      infer_instance
    unfold Net.law
    infer_instance
  have : IsProbabilityMeasure ((gridNet d V).lawF parityBits) := cond_isProbabilityMeasure h0
  have hm : Measurable fun ω => (gridNet d V).eta ω 1 := by
    refine measurable_pi_iff.2 fun i => ?_
    have hz : Measurable fun ω => (gridNet d V).zsol ω 1 i :=
      (measurable_pi_apply i).comp ((AllMeasurable_holds (net := gridNet d V)).2.2.1 1)
    have hb : Measurable fun ω : Env (fun _ : V => Fin d × Bool) => ω.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    have he : Measurable fun p : (ℤ → Bool) × ℤ => p.1 p.2 :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply k
    exact he.comp (hb.prodMk hz)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

theorem ssm_occ_sum {V : Type} [Fintype V] (η : V → Bool) :
    (∑ x, bitReal (η x)) = (occ η : ℝ) := by
  simp only [bitReal, occ, Finset.sum_boole]

/-- Concentration gives the limit of the mean density on the cubes. -/
theorem ssm_mean_tendsto (d : ℕ) [NeZero d] (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (h : Concentrates d (fun _ => parityBits) ρ) :
    Tendsto (fun n => (∫ η, (occ η : ℝ) ∂(gridNet d (cube d n)).stat parityBits) / (n : ℝ) ^ d)
      atTop (𝓝 ρ) := by
  have hd : d ≠ 0 := NeZero.ne d
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨c, hc, n0, hn0⟩ := h (ε / 3) (by positivity)
  have hexp : Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ d)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (by linarith)
      ((tendsto_pow_atTop hd).comp tendsto_natCast_atTop_atTop)
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (hexp.eventually_lt_const (by positivity : (0 : ℝ) < ε / 3))
  refine ⟨max (max n0 n1) 1, fun n hn => ?_⟩
  have hnn0 : n0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnn1 : n1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1' : 1 ≤ n := le_trans (le_max_right _ _) hn
  have := ssm_statProb d (cube d n)
  set μ := (gridNet d (cube d n)).stat parityBits with hμ
  have hpos : (0 : ℝ) < (n : ℝ) ^ d := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1'
    positivity
  set X : (cube d n → Bool) → ℝ := fun η => (occ η : ℝ) / (n : ℝ) ^ d with hX
  set B : Set (cube d n → Bool) := {η | ε / 3 < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|} with hB
  have hX01 : ∀ η, 0 ≤ X η ∧ X η ≤ 1 := by
    intro η
    refine ⟨by positivity, ?_⟩
    rw [hX]
    refine (div_le_one hpos).2 ?_
    have h1 : occ η ≤ (cube d n).card := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_coe]
    rw [card_cube] at h1
    exact_mod_cast h1
  have hpt : ∀ η, |X η - ρ| ≤ ε / 3 + B.indicator 1 η := by
    intro η
    have hsum : (∑ x, bitReal (η x)) / (n : ℝ) ^ d = X η := by rw [ssm_occ_sum]
    by_cases hη : η ∈ B
    · rw [Set.indicator_of_mem hη]
      have : |X η - ρ| ≤ 1 := by
        rw [abs_le]
        obtain ⟨h1, h2⟩ := hX01 η
        obtain ⟨h3, h4⟩ := hρ
        constructor <;> linarith
      simp only [Pi.one_apply]
      linarith
    · rw [Set.indicator_of_notMem hη, add_zero]
      rw [hB, Set.mem_ofPred_eq, hsum, not_lt] at hη
      exact hη
  have hBm : MeasurableSet B := (Set.toFinite B).measurableSet
  have hμB : μ.real B < ε / 3 := by
    have h1 := hn0 n hnn0
    have h2 : μ.real B ≤ Real.exp (-c * (n : ℝ) ^ d) := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) h1
    exact lt_of_le_of_lt h2 (hn1 n hnn1)
  have hint : (∫ η, (occ η : ℝ) ∂μ) / (n : ℝ) ^ d = ∫ η, X η ∂μ := by
    rw [hX, integral_div]
  have h1 : |∫ η, X η ∂μ - ρ| ≤ ε / 3 + μ.real B := by
    have e : ∫ η, X η ∂μ - ρ = ∫ η, (X η - ρ) ∂μ := by
      rw [integral_sub .of_finite .of_finite, integral_const, probReal_univ, one_smul]
    rw [e]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (g := fun η => ε / 3 + B.indicator 1 η) .of_finite .of_finite hpt).trans
      (le_of_eq ?_)
    rw [integral_add .of_finite .of_finite, integral_const, probReal_univ, one_smul,
      integral_indicator_one hBm]
  rw [Real.dist_eq, hint]
  linarith

/-- The expansion from the truncation and the polynomials. -/
theorem ssm_sorted (P : ℕ → Polynomial ℝ) (hdeg : ∀ n, 2 * (P n).natDegree ≤ n) (f : ℕ → ℝ)
    (h : ∀ J : ℕ, ∃ C : ℝ, ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d →
      |f d - ∑ n ∈ Finset.range (2 * J + 1), (P n).eval (d : ℝ) / (2 * (d : ℝ)) ^ n|
        ≤ C / (2 * (d : ℝ)) ^ (J + 1)) : HasExpansion f (coeffOf P) := by
  intro J
  obtain ⟨C, d0, hC⟩ := h J
  let c : ℕ → ℕ → ℝ := fun n m =>
    if m ≤ n ∧ n ≤ 2 * m then (P n).coeff (n - m) / 2 ^ (n - m) else 0
  let S : ℕ → ℝ := fun m => ∑ n ∈ Finset.range (2 * J + 1), c n m
  have hS : ∀ m ∈ Finset.range (J + 1), S m = coeffOf P m := by
    intro m hm
    have hm' : m ≤ J := by
      have := Finset.mem_range.mp hm; omega
    have h1 : coeffOf P m = ∑ n ∈ Finset.range (2 * m + 1), c n m := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ 2 * m := by
        have := Finset.mem_range.mp hn; omega
      simp [c, hn']
    rw [h1]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_).symm
    have : ¬ n ≤ 2 * m := by
      intro h; exact hn (Finset.mem_range.mpr (by omega))
    simp [c, this]
  refine ⟨C + ∑ m ∈ Finset.Ico (J + 1) (2 * J + 1), |S m|, ?_⟩
  filter_upwards [eventually_ge_atTop (max d0 1)] with d hd
  have hd0 : d0 ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hd
  set x : ℝ := 2 * (d : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    rw [hx]; linarith
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hmain : |f d - ∑ n ∈ Finset.range (2 * J + 1), (P n).eval (d : ℝ) / x ^ n|
      ≤ C / x ^ (J + 1) := hC d hd0
  have hsort : ∑ n ∈ Finset.range (2 * J + 1), (P n).eval (d : ℝ) / x ^ n
      = ∑ m ∈ Finset.range (2 * J + 1), S m / x ^ m := by
    have h1 : ∀ n ∈ Finset.range (2 * J + 1), (P n).eval (d : ℝ) / x ^ n
        = ∑ m ∈ Finset.range (2 * J + 1), c n m / x ^ m := by
      intro n hn
      have hn' : n ≤ 2 * J := by
        have := Finset.mem_range.mp hn; omega
      exact eval_sorted (P n) n (2 * J) d (hdeg n) hn' hd1
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    simp only [S, Finset.sum_div]
  have hsplit : ∑ m ∈ Finset.range (2 * J + 1), S m / x ^ m
      = (∑ m ∈ Finset.range (J + 1), coeffOf P m / x ^ m)
        + ∑ m ∈ Finset.Ico (J + 1) (2 * J + 1), S m / x ^ m := by
    rw [← Finset.sum_range_add_sum_Ico _ (show J + 1 ≤ 2 * J + 1 by omega)]
    congr 1
    exact Finset.sum_congr rfl fun m hm => by rw [hS m hm]
  have htail : |∑ m ∈ Finset.Ico (J + 1) (2 * J + 1), S m / x ^ m|
      ≤ (∑ m ∈ Finset.Ico (J + 1) (2 * J + 1), |S m|) / x ^ (J + 1) := by
    rw [Finset.sum_div]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m hm => ?_)
    have hm' := (Finset.mem_Ico.mp hm).1
    rw [abs_div, abs_of_pos (pow_pos hx0 m)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hx0 _) (pow_le_pow_right₀ hx1 hm')
  rw [hsort, hsplit] at hmain
  rw [add_div]
  calc |f d - ∑ k ∈ Finset.range (J + 1), coeffOf P k / x ^ k|
      = |(f d - ((∑ m ∈ Finset.range (J + 1), coeffOf P m / x ^ m)
            + ∑ m ∈ Finset.Ico (J + 1) (2 * J + 1), S m / x ^ m))
          + ∑ m ∈ Finset.Ico (J + 1) (2 * J + 1), S m / x ^ m| := by
        congr 1; ring
    _ ≤ _ := le_trans (abs_add_le _ _) (add_le_add hmain htail)

/-- The three coefficients `1/2, 1/2, 1/2`. -/
theorem ssm_low (P : ℕ → Polynomial ℝ)
    (hP : ∀ n : ℕ, ∀ d : ℕ, 1 ≤ d →
      Tendsto (fun w => mS d (cube d w) n / (w : ℝ) ^ d) atTop
        (𝓝 ((P n).eval (d : ℝ) / (2 * (d : ℝ)) ^ n)))
    (hL : LowSSM) : CoeffSSM fun m => coeffOf P m + if m = 0 then 1 / 2 else 0 := by
  obtain ⟨e, he⟩ := hL
  have hpoly : ∀ (n : ℕ) (Q : Polynomial ℝ), (∀ d : ℕ, 1 ≤ d →
      Tendsto (fun w => mS d (cube d w) n / (w : ℝ) ^ d) atTop
        (𝓝 (Q.eval (d : ℝ) / (2 * (d : ℝ)) ^ n))) → P n = Q := by
    intro n Q hQ
    refine poly_eq_of_nat _ _ fun d hd => ?_
    have h := tendsto_nhds_unique (hP n d hd) (hQ d hd)
    have : (2 * (d : ℝ)) ^ n ≠ 0 := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    exact (div_left_inj' this).mp h
  have h0 : P 0 = 0 := hpoly 0 _ fun d hd => by simpa using (he d hd).1
  have h1 : P 1 = 0 := hpoly 1 _ fun d hd => by simpa using (he d hd).2.1
  have h2 : P 2 = Polynomial.X := hpoly 2 _ fun d hd => by simpa using (he d hd).2.2.1
  have h3 : P 3 = -Polynomial.X := hpoly 3 _ fun d hd => by simpa using (he d hd).2.2.2.1
  have h4 : P 4 = Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C (e - 3) * Polynomial.X := by
    refine hpoly 4 _ fun d hd => ?_
    have h := (he d hd).2.2.2.2
    have heq : (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C (e - 3) * Polynomial.X).eval
        (d : ℝ) = (d : ℝ) * (2 * d - 1) + 2 * ((d : ℝ) * (d - 1)) + e * d := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [heq]
    exact h
  have c00 : (P 0).coeff 0 = 0 := by rw [h0, Polynomial.coeff_zero]
  have c10 : (P 1).coeff 0 = 0 := by rw [h1, Polynomial.coeff_zero]
  have c20 : (P 2).coeff 0 = 0 := by rw [h2, Polynomial.coeff_X_zero]
  have c21 : (P 2).coeff 1 = 1 := by rw [h2, Polynomial.coeff_X_one]
  have c31 : (P 3).coeff 1 = -1 := by rw [h3, Polynomial.coeff_neg, Polynomial.coeff_X_one]
  have c42 : (P 4).coeff 2 = 4 := by
    rw [h4, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X]
    simp
  refine ⟨?_, ?_, ?_⟩
  · simp [coeffOf, c00]
  · norm_num [coeffOf, Finset.sum_range_succ, c10, c21]
  · norm_num [coeffOf, Finset.sum_range_succ, c20, c31, c42]

/-- **The expansion for the sandpile** from the pieces. -/
theorem driven_ssm
    (b1 : SSMTilt) (b2 : SmoothSSM) (b3 : CutB) (b4 : LevelB) (b5 : ZeroFrom) (b6 : EntropyB)
    (b7 : SupportB) (b8 : InvarianceB) (b9a : DecompB) (b9b : PolyB) (b10a : EdgeTwoSSM)
    (b10b : EdgeThreeSSM) (b11a : PathTwoSSM) (b11b : PathFourSSM) (b11c : PathB)
    (b12 : CycleSSM) (b13 : LowB) : DrivenSSMExpansion := by
  have hlpol : Lpol ssmSite := LpolFrom_holds ssmSite b2 Violations_holds Factorization_holds
    Counting_holds WalkSmall_holds Bonferroni_holds OneStep_holds ExpAlgebra_holds
    DepthStep_holds CondExpansion_holds LogExpansion_holds
  have htrunc : TruncSSM := b6 b1 LoopBound_holds hlpol b4 b3 (b5 b1 b3) Violations_holds
  have hsupp : SupportGen := b7 Violations_holds Factorization_holds Bonferroni_holds
    OneStep_holds ExpAlgebra_holds DepthStep_holds CondExpansion_holds LogExpansion_holds
    TinySmall_holds
  have hdec : DecompS := b9a hsupp b2
  have hpoly : CoeffPolyS := b9b hdec hsupp b2 b8 Embeddings_holds
  have hlow : LowSSM := b13 b10a b10b (b11c b11a b11b) b12 hdec hsupp b2 b8
  choose P hdeg hlim using hpoly
  have hρ : ∀ d : ℕ, ∃ ρ : ℝ, ρ ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ [NeZero d], 2 ≤ d → Concentrates d (fun _ => parityBits) ρ := by
    intro d
    by_cases hd : 2 ≤ d
    · have : NeZero d := ⟨by omega⟩
      obtain ⟨ρ, hρ, r, hr, hfirst⟩ := FirstSSM_proved d (by omega)
      exact ⟨ρ, hρ, fun {_} _ => ThermoSSM_holds d (by omega) ρ hρ r hr hfirst⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun {_} h => absurd h hd⟩
  choose ρ hρ01 hρc using hρ
  refine ⟨fun m => coeffOf P m + if m = 0 then 1 / 2 else 0,
    ssm_low P hlim hlow, ρ, ?_, fun d _ hd => ⟨hρ01 d, hρc d hd⟩⟩
  have hexp : HasExpansion (fun d => ρ d - 1 / 2) (coeffOf P) := by
    refine ssm_sorted P hdeg _ fun J => ?_
    obtain ⟨C, d0, hC⟩ := htrunc J
    refine ⟨C, max d0 2, fun d hd => ?_⟩
    have hd0 : d0 ≤ d := le_trans (le_max_left _ _) hd
    have hd2 : 2 ≤ d := le_trans (le_max_right _ _) hd
    have : NeZero d := ⟨by omega⟩
    have hm := ssm_mean_tendsto d (ρ d) (hρ01 d) (hρc d hd2)
    have hsum := tendsto_finsetSum (Finset.range (2 * J + 1)) fun n _ => hlim n d (by omega)
    refine le_of_tendsto ((hm.sub_const (1 / 2)).sub hsum).abs ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have h := hC d hd0 (cube d w) (cube_nonempty' hw)
    rw [card_cube, Nat.cast_pow] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    ring
  intro J
  obtain ⟨C, hC⟩ := hexp J
  refine ⟨C, hC.mono fun d h => ?_⟩
  refine le_trans (le_of_eq ?_) h
  congr 1
  have : ∑ k ∈ Finset.range (J + 1),
        (coeffOf P k + if k = 0 then 1 / 2 else 0) / (2 * (d : ℝ)) ^ k
      = (∑ k ∈ Finset.range (J + 1), coeffOf P k / (2 * (d : ℝ)) ^ k) + 1 / 2 := by
    simp only [add_div, Finset.sum_add_distrib, ite_div, zero_div, Finset.sum_ite_eq',
      Finset.mem_range]
    simp
  rw [this]
  ring


end ArwHighDim
