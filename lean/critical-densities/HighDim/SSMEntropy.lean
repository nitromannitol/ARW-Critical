/-
The entropy comparison for the stochastic sandpile: the logarithm of the moment generating
function of the number of occupied sites is bounded by the increment of `log P_t(G_ℓ)` and the
logarithm of a determinant. Jensen's inequality at a small tilt of either sign then bounds the
mean density by its Taylor polynomial.
-/
import HighDim.SSMPieces
import HighDim.Entropy
import ArwStacks.BNet
import ArwStacks.SelectionProb
import ArwStacks.ShiftBijection
import ArwStacks.BitLawsStationary
import ArwStacks.AllMeasurable
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve
import ArwMonotonicity.Grid
import ArwMonotonicity.Absorption

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-- The law of the terminal occupation has mass one. -/
private lemma stat_prob {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (N : Net V A) (htr : N.Transient) : IsProbabilityMeasure (N.stat parityBits) := by
  have hstat : Stationary (parityBits (V := V)) := (BitLawsStationary_holds V).2
  have hmeas := AllMeasurable_holds (net := N)
  obtain ⟨hdet, hF, -⟩ := SelectionProb_holds (net := N) hstat htr
  have hsp := ShiftsPreserve_holds (net := N) (ν := parityBits)
  have hPhi := (Bij.measure_inter_preimage_Phi (net := N) CountCocycle_holds hsp hmeas hstat
    htr 1).1
  have := hstat.prob
  have : IsProbabilityMeasure N.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (N.law parityBits) := by unfold Net.law; infer_instance
  have : IsProbabilityMeasure (N.lawF parityBits) :=
    cond_isProbabilityMeasure (by rw [hF]; exact (ENNReal.ofReal_pos.2 hdet).ne')
  have heta : (fun ω : Env A => N.eta ω 1) = fun ω i => (N.Phi 1 ω).2 i 0 := by
    funext ω i
    simp [Net.eta, Net.Phi, ArwStacks.shift, shiftBits]
  have hm : Measurable fun ω : Env A => N.eta ω 1 := by
    rw [heta]
    exact (by fun_prop : Measurable fun ω : Env A => fun i => ω.2 i 0).comp hPhi
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 this

theorem EntropyB_holds : EntropyB := by
  intro hTilt hLoop hLpol hLevel hCut hZero _ J
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    norm_num
  have hs1 : s < 1 := by
    rw [hs]
    norm_num
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 4 * J + 2 := ⟨_, rfl⟩
  obtain ⟨C₀, d0, hL⟩ := hLpol ℓ (by omega)
  obtain ⟨C₂, hC₂⟩ := hLoop ℓ
  obtain ⟨c0, hc0⟩ : ∃ c, c = max C₀ 0 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = max C₂ 0 := ⟨_, rfl⟩
  have hc00 : 0 ≤ c0 := hc0 ▸ le_max_right _ _
  have hc20 : 0 ≤ c2 := hc2 ▸ le_max_right _ _
  refine ⟨(ℓ + 1) * c0 + ((ℓ + 2) * c0 + c2 + 1), max d0 1, fun d _ hd V hV => ?_⟩
  have hd0 : d0 ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hd
  obtain ⟨hdet, hsum, hlog, htail, hcoef⟩ := hC₂ d hd1 V
  obtain ⟨hLa, hLb⟩ := hL d hd0 V
  obtain ⟨W, hW⟩ : ∃ W, W = walkM d V := ⟨_, rfl⟩
  have hgrid : Admissible (grid d 1 V) := gridAdmissible d hd1 1 one_pos V
  have hgood : Good W := by
    rw [hW]
    exact ⟨⟨hgrid.nonneg, hgrid.row_le_one⟩, hgrid.zero_diag, hgrid.transient⟩
  have hP : (gridNet d V).P = W := by
    rw [hW]
    exact GridNetWalk_holds d V
  have htr : (gridNet d V).Transient := GridTransient_holds d V
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (V.card : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast hV.card_pos
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * (d : ℝ) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    rw [hX]; linarith
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX1
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / X ^ (J + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (pow_pos hX0 _)]
    exact one_le_pow₀ hX1
  have hε2 : ε ^ 2 = 1 / X ^ ((ℓ + 2) / 2) := by
    have : (ℓ + 2) / 2 = (J + 1) * 2 := by omega
    rw [this, hε, div_pow, one_pow, ← pow_mul]
  -- the functions of the tilt
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ → ℝ, a = fun n => pcoef ssmSite ℓ d V n := ⟨_, rfl⟩
  have haz : ∀ n ≤ ℓ, a n 0 = coef (fun p => Real.log (1 - p • walkM d V).det) n := by
    intro n hn
    rw [ha]
    exact hZero V (walkM d V) (hW ▸ hgood) ℓ n hn
  have hlev : ∀ n ≤ ℓ, a n = pcoef ssmSite n d V n := by
    intro n hn
    rw [ha]
    funext t
    exact hLevel hCut V (walkM d V) (hW ▸ hgood).1.1 ssmSite t n ℓ n hn le_rfl
  have hstat := stat_prob (gridNet d V) htr
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ η, (occ η : ℝ) ∂(gridNet d V).stat parityBits := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = N * s + ∑ n ∈ Finset.range (2 * J + 1), mS d V n := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ n ∈ Finset.Ico (2 * J + 1) (ℓ + 1), deriv (a n) 0 := ⟨_, rfl⟩
  have hsplit : (∑ n ∈ Finset.range (ℓ + 1), deriv (a n) 0) + N * s = P + R := by
    have h : ∀ n ∈ Finset.range (2 * J + 1), mS d V n = deriv (a n) 0 := by
      intro n hn
      have hn' := Finset.mem_range.1 hn
      exact (congrArg (fun f => deriv f 0) (hlev n (by omega))).symm
    rw [hPd, Finset.sum_congr rfl h, hR,
      ← Finset.sum_range_add_sum_Ico _ (show 2 * J + 1 ≤ ℓ + 1 by omega)]
    ring
  -- bounds on the derivatives
  have hbound : ∀ n ≤ ℓ, ∀ k ≤ 2, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDeriv k (a n) u| ≤ c0 * N / X ^ ((n + 1) / 2) := by
    intro n hn k hk u hu
    have h := (hLb n hn).2 k hk u hu
    rw [← hN, ← hX] at h
    rw [ha]
    refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hN0.le)
      (pow_nonneg hX0.le _))
    rw [hc0]
    exact le_max_left _ _
  have hK : ∀ n : ℕ, c0 * N / X ^ ((n + 1) / 2) ≤ c0 * N := fun n =>
    div_le_self (mul_nonneg hc00 hN0.le) (one_le_pow₀ hX1)
  have hRb : |R| ≤ (ℓ + 1) * (c0 * N * ε) := by
    have h : ∀ n ∈ Finset.Ico (2 * J + 1) (ℓ + 1), |deriv (a n) 0| ≤ c0 * N * ε := by
      intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hn
      have h := hbound n (by omega) 1 (by omega) 0 ⟨by norm_num, by norm_num⟩
      rw [iteratedDeriv_one] at h
      refine h.trans ?_
      rw [hε, mul_one_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hc00 hN0.le) (pow_pos hX0 _)
        (pow_le_pow_right₀ hX1 (by omega))
    rw [hR]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [nsmul_eq_mul, Nat.card_Ico]
    have hn : ((ℓ + 1 - (2 * J + 1) : ℕ) : ℝ) ≤ (ℓ : ℝ) + 1 := by
      exact_mod_cast Nat.sub_le (ℓ + 1) (2 * J + 1)
    exact mul_le_mul_of_nonneg_right hn (mul_nonneg (mul_nonneg hc00 hN0.le) hε0.le)
  -- the determinant
  have ha00 : a 0 0 = 0 := by
    rw [haz 0 (Nat.zero_le _)]
    simp [coef]
  have hdetb : -Real.log (1 - W).det ≤ -(∑ n ∈ Finset.range (ℓ + 1), a n 0) + c2 * N * ε ^ 2 := by
    obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ => (W ^ (n + 1)).trace / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have hfs : Summable f := by
      rw [hf, hW]
      exact hsum
    have hhead : ∑ n ∈ Finset.range (ℓ + 1), a n 0 = -∑ n ∈ Finset.range ℓ, f n := by
      rw [Finset.sum_range_succ', ha00, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_range.1 hn
      rw [haz (n + 1) (by omega), hcoef (n + 1) (by omega), hf, hW]
      push_cast
      ring
    have htl : (∑' n, if ℓ ≤ n then f n else 0) = ∑' i, f (i + ℓ) := by
      have hg : Summable fun n => if ℓ ≤ n then f n else 0 := by
        refine (summable_nat_add_iff ℓ).1 (((summable_nat_add_iff ℓ).2 hfs).congr fun n => ?_)
        rw [ite_eq_left (by omega)]
      rw [← hg.sum_add_tsum_nat_add ℓ, Finset.sum_eq_zero, zero_add]
      · exact tsum_congr fun n => ite_eq_left (by omega)
      · intro n hn
        exact ite_eq_right (by simpa using hn)
    have hlog' : Real.log (1 - W).det = -∑' n, f n := by
      rw [hf, hW]
      exact hlog
    have htail' : (∑' n, if ℓ ≤ n then f n else 0) ≤ c2 * N * ε ^ 2 := by
      have h : (∑' n, if ℓ ≤ n then f n else 0) ≤ C₂ * N / X ^ ((ℓ + 2) / 2) := by
        rw [hf, hW, hN, hX]
        exact htail
      refine h.trans ?_
      rw [hε2, mul_one_div]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hN0.le)
        (pow_nonneg hX0.le _)
      rw [hc2]
      exact le_max_left _ _
    rw [hlog', neg_neg, hhead, neg_neg, ← hfs.sum_add_tsum_nat_add ℓ, ← htl]
    linarith
  -- the comparison at a tilt
  have hcomp : ∀ t : ℝ, |t| ≤ 1 → t ^ 2 = ε ^ 2 →
      t * (M - P) ≤ t * R + ((ℓ + 2) * c0 + c2 + 1) * N * ε ^ 2 := by
    intro t ht ht2
    have htI : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 ht
    have : IsProbabilityMeasure (mu ssmSite W t) := by
      unfold mu Net.law Net.dirLaw bitsT
      infer_instance
    obtain ⟨p, hp⟩ : ∃ p : (V → Bool) → ℝ,
        p = fun y => ((gridNet d V).stat parityBits).real {y} := ⟨_, rfl⟩
    have hp0 : ∀ y, 0 ≤ p y := fun y => by
      rw [hp]
      exact measureReal_nonneg
    have hp1 : ∑ y, p y = 1 := by
      rw [hp, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    have hint : ∀ g : (V → Bool) → ℝ,
        ∫ η, g η ∂(gridNet d V).stat parityBits = ∑ y, p y * g y := by
      intro g
      rw [integral_fintype Integrable.of_finite, hp]
      rfl
    have hMp : M = ∑ y, p y * (occ y : ℝ) := by
      rw [hM, hint]
    obtain ⟨E, hE⟩ : ∃ E, E = ∑ y, p y * Real.exp (t * occ y) := ⟨_, rfl⟩
    have hJ : Real.exp (t * M) ≤ E := by
      have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := p)
        (p := fun y => t * (occ y : ℝ)) (fun y _ => hp0 y) hp1 (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at h
      rw [hE, hMp, Finset.mul_sum]
      simpa only [mul_left_comm] using h
    have hE0 : 0 < E := lt_of_lt_of_le (Real.exp_pos _) hJ
    have htM : t * M ≤ Real.log E := (Real.le_log_iff_exp_le hE0).2 hJ
    obtain ⟨q, hq⟩ : ∃ q, q = 1 - s + s * Real.exp t := ⟨_, rfl⟩
    have hq0 : 0 < q := by
      have := mul_pos hs0 (Real.exp_pos t)
      rw [hq]; linarith
    have hT : Phi ssmSite W t * q ^ Fintype.card V = (1 - W).det * E := by
      have h := hTilt V (fun _ => Fin d × Bool) (gridNet d V) htr t
      rw [hP, hint] at h
      have hq' : q = (1 + Real.exp t) / 2 := by
        rw [hq, hs]; ring
      rw [hq', hE]
      exact h
    have hdet' : 0 < (1 - W).det := by
      rw [hW]
      exact hdet
    have hPhi0 : 0 < Phi ssmSite W t := by
      refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h => ?_
      rw [← h, zero_mul] at hT
      exact (mul_pos hdet' hE0).ne hT
    have hle : Phi ssmSite W t ≤ Phic ssmSite ℓ W t := by
      refine measureReal_mono fun ω hω w hw _ hv => ?_
      obtain ⟨j, hj⟩ := hω w hw
      exact absurd (hv j) (not_le.2 hj)
    have hlogE : Real.log E = Real.log (Phi ssmSite W t) + N * Real.log q
        - Real.log (1 - W).det := by
      have h := congrArg Real.log hT
      rw [Real.log_mul hPhi0.ne' (pow_ne_zero _ hq0.ne'), Real.log_mul hdet'.ne' hE0.ne',
        Real.log_pow, Fintype.card_coe, ← hN] at h
      linarith
    have hH : Real.log (Phic ssmSite ℓ W t)
        ≤ (∑ n ∈ Finset.range (ℓ + 1), a n t) + c0 * N * ε ^ 2 := by
      have h := (hLa t htI 1 ⟨zero_le_one, le_rfl⟩).2
      simp only [one_smul, one_pow, mul_one, ← hW, ← hN, ← hX] at h
      have h' : C₀ * N / X ^ ((ℓ + 2) / 2) ≤ c0 * N * ε ^ 2 := by
        rw [hε2, mul_one_div]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hN0.le)
          (pow_nonneg hX0.le _)
        rw [hc0]
        exact le_max_left _ _
      have := (abs_le.1 (h.trans h')).2
      rw [ha]
      linarith
    have hm : Real.log q ≤ s * t + ε ^ 2 := by
      have h1 := Real.log_le_sub_one_of_pos hq0
      have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le ht)).2
      have h3 : s * (Real.exp t - 1 - t) ≤ s * t ^ 2 := mul_le_mul_of_nonneg_left h2 hs0.le
      have h4 : s * t ^ 2 ≤ ε ^ 2 := by
        rw [ht2]
        exact mul_le_of_le_one_left (sq_nonneg _) hs1.le
      have h5 : q - 1 = s * t + s * (Real.exp t - 1 - t) := by
        rw [hq]; ring
      linarith
    have htay : ∑ n ∈ Finset.range (ℓ + 1), (a n t - a n 0)
        ≤ t * (∑ n ∈ Finset.range (ℓ + 1), deriv (a n) 0) + (ℓ + 1) * (c0 * N * ε ^ 2) := by
      have h : ∀ n ∈ Finset.range (ℓ + 1),
          a n t - a n 0 ≤ t * deriv (a n) 0 + c0 * N * ε ^ 2 := by
        intro n hn
        have hn' : n ≤ ℓ := by
          have := Finset.mem_range.1 hn
          omega
        have hc : ContDiff ℝ 2 (a n) := by
          rw [ha]
          exact (hLb n hn').1
        have h := ent_taylor (a n) hc (c0 * N)
          (fun u hu => (hbound n hn' 2 le_rfl u hu).trans (hK n)) t ht
        rw [ht2] at h
        have := (abs_le.1 h).2
        linarith
      refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_sub_distrib] at htay
    have hmN : N * Real.log q ≤ N * (s * t + ε ^ 2) := mul_le_mul_of_nonneg_left hm hN0.le
    have hsplit' : t * (∑ n ∈ Finset.range (ℓ + 1), deriv (a n) 0) + t * (N * s)
        = t * P + t * R := by
      rw [← mul_add, ← mul_add, hsplit]
    linear_combination htM + hlogE.le + Real.log_le_log hPhi0 hle + hH + hdetb + hmN + htay
      + hsplit'.le
  -- both signs
  have hmain : |M - P| ≤ ((ℓ + 1) * c0 + ((ℓ + 2) * c0 + c2 + 1)) * N * ε := by
    have hR' : ε * |R| ≤ ε * ((ℓ + 1) * (c0 * N * ε)) := mul_le_mul_of_nonneg_left hRb hε0.le
    have h1 := hcomp ε (by rw [abs_of_pos hε0]; exact hε1) rfl
    have h2 := hcomp (-ε) (by rw [abs_neg, abs_of_pos hε0]; exact hε1) (neg_sq ε)
    have h3 : ε * R ≤ ε * |R| := mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le
    have h4 : ε * -R ≤ ε * |R| := mul_le_mul_of_nonneg_left (neg_le_abs _) hε0.le
    have h5 : ε * |M - P| ≤ ε * (((ℓ + 1) * c0 + ((ℓ + 2) * c0 + c2 + 1)) * N * ε) := by
      rcases le_total 0 (M - P) with h | h
      · rw [abs_of_nonneg h]
        linear_combination h1 + h3 + hR'
      · rw [abs_of_nonpos h]
        linear_combination h2 + h4 + hR'
    exact le_of_mul_le_mul_left h5 hε0
  have e : (∫ η, (occ η : ℝ) ∂(gridNet d V).stat parityBits) / V.card
      - (1 / 2 + ∑ n ∈ Finset.range (2 * J + 1), mS d V n / V.card) = (M - P) / N := by
    rw [← Finset.sum_div, ← hN, ← hM, hPd, sub_div, add_div, mul_div_cancel_left₀ _ hN0.ne', hs]
  rw [e, abs_div, abs_of_pos hN0, div_le_iff₀ hN0, ← hX]
  refine hmain.trans (le_of_eq ?_)
  rw [hε]
  ring

end ArwHighDim
