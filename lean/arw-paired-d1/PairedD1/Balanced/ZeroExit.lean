/-
Lines 767-768: at zero source and zero input each response is within
`t n ^ β` of `ρ n / 2`, with exponential tails, under the tree law. On each pattern of terminal
bits the response has the moment generating function of a sum of independent Bernoulli variables
(`ZeroJoint`); the sum of their means is an average of the prefix counts of the pattern.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

private lemma ZeroExitStmt_meas_arrows (n b : ℕ) : Measurable (setArrows n b) := by
  unfold setArrows
  refine Measurable.prodMk (measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun k => ?_)
    measurable_snd
  by_cases h : k = 0 ∧ 1 ≤ x ∧ x ≤ (n : ℤ)
  · simp only [ite_eq_left h]; exact measurable_const
  · simp only [ite_eq_right h]
    exact (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_fst)

private lemma ZeroExitStmt_prob (lam : Model) (n : ℕ) : IsProbabilityMeasure (lawTree lam n) := by
  constructor
  have h : ∀ b, ((lawLeft lam).map (setArrows n b)) Set.univ = 1 := fun b => by
    rw [Measure.map_apply (ZeroExitStmt_meas_arrows n b) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  unfold lawTree
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  push_cast
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Number of sleepers among the first `k` sites of a pattern. -/
private def ZeroExitStmt_N {n : ℕ} (x : Fin n → Bool) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.1 < k ∧ x i = true then 1 else 0

private lemma ZeroExitStmt_count (n k : ℕ) (y : seg 1 n → Bool) :
    (countIn (seg 1 n) (seg 1 k) y : ℝ) = ZeroExitStmt_N (fun i => y (segSite n i)) k := by
  have mem : ∀ i : Fin n, ((segSite n i : seg 1 n) : Site 1) ∈ seg 1 k ↔ i.1 < k := by
    intro i
    constructor
    · intro h
      obtain ⟨z, hz, e⟩ := Finset.mem_map.1 h
      have e' : z = 1 + (i.1 : ℤ) := congrFun e 0
      have := (Finset.mem_Ico.1 hz).2
      omega
    · intro h
      exact Finset.mem_map.2 ⟨1 + (i.1 : ℤ), Finset.mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩
  unfold ZeroExitStmt_N countIn
  rw [Finset.sum_boole]
  congr 1
  symm
  refine Finset.card_bij (fun i _ => segSite n i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, (mem i).2 hi.2.1, hi.2.2⟩
  · intro i _ i' _ e
    have e' : 1 + (i.1 : ℤ) = 1 + (i'.1 : ℤ) := congrFun (congrArg Subtype.val e) 0
    exact Fin.ext (by omega)
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨z, hz, e⟩ := Finset.mem_map.1 v.2
    obtain ⟨z1, z2⟩ := Finset.mem_Ico.1 hz
    have hlt : (z - 1).toNat < n := by omega
    have ev : segSite n ⟨(z - 1).toNat, hlt⟩ = v := by
      apply Subtype.ext
      rw [← e]
      funext _
      show 1 + (((z - 1).toNat : ℕ) : ℤ) = z
      omega
    refine ⟨⟨(z - 1).toNat, hlt⟩, ?_, ev⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (mem _).1 ?_, ?_⟩
    · show ((segSite n ⟨(z - 1).toNat, hlt⟩ : seg 1 n) : Site 1) ∈ seg 1 k
      rw [ev]; exact hv.2.1
    · show y (segSite n ⟨(z - 1).toNat, hlt⟩) = true
      rw [ev]; exact hv.2.2

private lemma ZeroExitStmt_tailV (lam : Model) (n k : ℕ) (m a : ℝ) :
    piFin lam n {x | a < |ZeroExitStmt_N x k - m|} = tailS lam n (seg 1 k) m a := by
  classical
  unfold piFin tailS
  refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
  rw [Set.mem_ofPred_eq, ← ZeroExitStmt_count]

/-- The weighted count is the average of the prefix counts. -/
private lemma ZeroExitStmt_sum (n : ℕ) (x : Fin n → Bool) :
    ∑ k ∈ Finset.Icc 1 n, ZeroExitStmt_N x k
      = (n + 1) * ∑ i : Fin n, if x i = true then 1 - ((i.1 : ℝ) + 1) / (n + 1) else 0 := by
  unfold ZeroExitStmt_N
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x i = true
  · simp only [hx, and_true, ite_true]
    have e : (Finset.Icc 1 n).filter (fun k => i.1 < k) = Finset.Ioc i.1 n := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [Finset.sum_boole, e, Nat.card_Ioc, Nat.cast_sub i.2.le]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · simp [hx]

private lemma ZeroExitStmt_gauss (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    push_cast
    ring

/-- The centre of the left response is near `ρ n / 2` when all prefix counts are regular. -/
private lemma ZeroExitStmt_centre (n : ℕ) (x : Fin n → Bool) (ρ a : ℝ) (ha : 0 ≤ a)
    (h : ∀ k ∈ Finset.Icc 1 n, |ZeroExitStmt_N x k - ρ * k| ≤ a) :
    |(∑ i : Fin n, if x i = true then 1 - ((i.1 : ℝ) + 1) / (n + 1) else 0) - ρ * n / 2| ≤ a := by
  set S := ∑ i : Fin n, if x i = true then 1 - ((i.1 : ℝ) + 1) / (n + 1) else 0 with hS
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have e : ∑ k ∈ Finset.Icc 1 n, (ZeroExitStmt_N x k - ρ * k) = (n + 1) * (S - ρ * n / 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ZeroExitStmt_sum, ZeroExitStmt_gauss, ← hS]
    ring
  have h1 : |(n + 1) * (S - ρ * n / 2)| ≤ n * a := by
    rw [← e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans ?_)
    simp
  rw [abs_mul, abs_of_pos hn1] at h1
  refine le_of_mul_le_mul_left (h1.trans ?_) hn1
  exact mul_le_mul_of_nonneg_right (by linarith) ha

private lemma ZeroExitStmt_factor (p θ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : |θ| ≤ 1) :
    p * Real.exp θ + (1 - p) ≤ Real.exp (p * θ + θ ^ 2) := by
  have h1 : Real.exp θ - 1 ≤ θ + θ ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hθ)).2
    linarith
  have h2 : p * (Real.exp θ - 1) ≤ p * θ + θ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h1 hp0).trans ?_
    have := mul_le_of_le_one_left (sq_nonneg θ) hp1
    linarith
  have h3 := Real.add_one_le_exp (p * (Real.exp θ - 1))
  exact (le_trans (le_of_eq (by ring)) h3).trans (Real.exp_le_exp.2 h2)

private lemma ZeroExitStmt_prod (n : ℕ) (x : Fin n → Bool) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (θ : ℝ) (hθ : |θ| ≤ 1) (hθn : n * θ ^ 2 ≤ 1) :
    (0 < ∏ i : Fin n, if x i = true then p i * Real.exp θ + (1 - p i) else 1) ∧
    (∏ i : Fin n, if x i = true then p i * Real.exp θ + (1 - p i) else 1)
      ≤ Real.exp (θ * (∑ i : Fin n, if x i = true then p i else 0) + 1) := by
  have hpos : ∀ i, (0 : ℝ) < if x i = true then p i * Real.exp θ + (1 - p i) else 1 := by
    intro i
    split_ifs
    · rcases (hp i).2.lt_or_eq with h | h
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (hp i).1 (Real.exp_pos θ).le) (by linarith)
      · rw [h]; simpa using Real.exp_pos θ
    · exact one_pos
  refine ⟨Finset.prod_pos fun i _ => hpos i, ?_⟩
  have h1 : ∀ i, (if x i = true then p i * Real.exp θ + (1 - p i) else 1)
      ≤ Real.exp (θ * (if x i = true then p i else 0) + θ ^ 2) := by
    intro i
    split_ifs
    · rw [mul_comm θ]
      exact ZeroExitStmt_factor _ _ (hp i).1 (hp i).2 hθ
    · rw [mul_zero, zero_add]
      exact Real.one_le_exp (sq_nonneg θ)
  refine (Finset.prod_le_prod₀ (fun i _ => (hpos i).le) fun i _ => h1 i).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- The patterns of terminal bits have total probability one. -/
private lemma ZeroExitStmt_total (𝓜 : Set Model) (hSP : SamplerPi 𝓜) (lam : Model) (hlam : lam ∈ 𝓜) (n : ℕ) :
    ∑ x : Fin n → Bool, (lawTree lam n).real {ω | termBits ω n = x} = 1 := by
  classical
  have := ZeroExitStmt_prob lam n
  have h1 : ∀ x : Fin n → Bool,
      (lawTree lam n).real {ω | termBits ω n = x} = piFin lam n {x} :=
    fun x => hSP lam hlam n {x}
  have h2 : ∑ x : Fin n → Bool, piFin lam n {x} = piFin lam n Set.univ := by
    unfold piFin
    simp only [Set.mem_singleton_iff, Set.mem_univ, Finset.filter_true]
    exact Finset.sum_fiberwise _ _ _
  rw [Finset.sum_congr rfl fun x _ => h1 x, h2, ← hSP lam hlam n Set.univ]
  simp

/-- The bound for one response, at a fixed length and threshold. -/
private lemma ZeroExitStmt_core (𝓜 : Set Model) (hSP : SamplerPi 𝓜) (lam : Model) (hlam : lam ∈ 𝓜) (n : ℕ)
    (hn : 1 ≤ n) (Z : LineEnv → ℝ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hmgf : ∀ (x : Fin n → Bool) (θ : ℝ),
      ∫ ω in {ω | termBits ω n = x}, Real.exp (θ * Z ω) ∂lawTree lam n
        = (lawTree lam n).real {ω | termBits ω n = x}
          * ∏ i : Fin n, if x i = true then p i * Real.exp θ + (1 - p i) else 1)
    (ρ a w r : ℝ) (hwr : w + a ≤ r)
    (hS : ∀ x : Fin n → Bool, (∀ k ∈ Finset.Icc 1 n, |ZeroExitStmt_N x k - ρ * k| ≤ a) →
      |(∑ i : Fin n, if x i = true then p i else 0) - ρ * n / 2| ≤ w) :
    (lawTree lam n).real {ω | r < |Z ω - ρ * n / 2|}
      ≤ (∑ k ∈ Finset.Icc 1 n, tailS lam n (seg 1 k) (ρ * k) a)
        + 2 * Real.exp (1 - a / Real.sqrt n) := by
  have := ZeroExitStmt_prob lam n
  set μ := lawTree lam n with hμ
  set T : (Fin n → Bool) → Set LineEnv := fun x => {ω | termBits ω n = x} with hT
  set S : (Fin n → Bool) → ℝ := fun x => ∑ i : Fin n, if x i = true then p i else 0 with hSdef
  set θ : ℝ := (Real.sqrt n)⁻¹ with hθdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hn))
  have hθn : (n : ℝ) * θ ^ 2 = 1 := by
    rw [hθdef, inv_pow, Real.sq_sqrt hn0.le, mul_inv_cancel₀ hn0.ne']
  -- the deviation from the centre on one pattern
  have hpat : ∀ x, μ.real (T x ∩ {ω | a ≤ |Z ω - S x|})
      ≤ μ.real (T x) * (2 * Real.exp (1 - θ * a)) := by
    intro x
    have side : ∀ τ : ℝ, |τ| = θ → Integrable (fun ω => Real.exp (τ * Z ω)) (μ.restrict (T x)) ∧
        mgf Z (μ.restrict (T x)) τ ≤ μ.real (T x) * Real.exp (τ * S x + 1) := by
      intro τ hτ
      have hτn : (n : ℝ) * τ ^ 2 ≤ 1 := by rw [← sq_abs, hτ, hθn]
      obtain ⟨hpos, hle⟩ := ZeroExitStmt_prod n x p hp τ (hτ.le.trans hθ1) hτn
      refine ⟨?_, ?_⟩
      · by_cases h0 : μ.real (T x) = 0
        · rw [measureReal_eq_zero_iff] at h0
          rw [Measure.restrict_eq_zero.2 h0]
          exact integrable_zero_measure
        · refine Integrable.of_integral_ne_zero ?_
          rw [hmgf x τ]
          exact mul_ne_zero h0 hpos.ne'
      · unfold mgf
        rw [hmgf x τ]
        exact mul_le_mul_of_nonneg_left hle measureReal_nonneg
    obtain ⟨i1, m1⟩ := side θ (abs_of_nonneg hθ0)
    obtain ⟨i2, m2⟩ := side (-θ) (by rw [abs_neg, abs_of_nonneg hθ0])
    have up : (μ.restrict (T x)).real {ω | S x + a ≤ Z ω}
        ≤ μ.real (T x) * Real.exp (1 - θ * a) := by
      refine (measure_ge_le_exp_mul_mgf (S x + a) hθ0 i1).trans ?_
      refine (mul_le_mul_of_nonneg_left m1 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have low : (μ.restrict (T x)).real {ω | Z ω ≤ S x - a}
        ≤ μ.real (T x) * Real.exp (1 - θ * a) := by
      refine (measure_le_le_exp_mul_mgf (S x - a) (neg_nonpos.2 hθ0) i2).trans ?_
      refine (mul_le_mul_of_nonneg_left m2 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have h1 : μ.real (T x ∩ {ω | a ≤ |Z ω - S x|})
        ≤ (μ.restrict (T x)).real {ω | a ≤ |Z ω - S x|} := by
      rw [Set.inter_comm]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_restrict_apply _ _)
    have h2 : {ω | a ≤ |Z ω - S x|} ⊆ {ω | S x + a ≤ Z ω} ∪ {ω | Z ω ≤ S x - a} := by
      intro ω hω
      rcases le_abs.1 (show a ≤ |Z ω - S x| from hω) with h | h
      · exact Or.inl (show S x + a ≤ Z ω by linarith)
      · exact Or.inr (show Z ω ≤ S x - a by linarith)
    refine h1.trans ((measureReal_mono h2).trans ((measureReal_union_le _ _).trans ?_))
    linarith
  -- the patterns whose prefix counts are irregular
  set Bad : ℕ → Set (Fin n → Bool) := fun k => {x | a < |ZeroExitStmt_N x k - ρ * k|} with hBad
  have hbad : ∀ k, μ.real {ω | termBits ω n ∈ Bad k}
      = tailS lam n (seg 1 k) (ρ * k) a := by
    intro k
    rw [hμ, hSP lam hlam n (Bad k)]
    exact ZeroExitStmt_tailV _ _ _ _ _
  have hsub : {ω | r < |Z ω - ρ * n / 2|}
      ⊆ (⋃ k ∈ Finset.Icc 1 n, {ω | termBits ω n ∈ Bad k})
        ∪ ⋃ x, T x ∩ {ω | a ≤ |Z ω - S x|} := by
    intro ω hω
    by_cases hg : ∀ k ∈ Finset.Icc 1 n, |ZeroExitStmt_N (termBits ω n) k - ρ * k| ≤ a
    · refine Or.inr (Set.mem_iUnion.2 ⟨termBits ω n, rfl, ?_⟩)
      show a ≤ |Z ω - S (termBits ω n)|
      by_contra hc
      rw [not_le] at hc
      have h1 := hS _ hg
      have h2 := abs_sub_le (Z ω) (S (termBits ω n)) (ρ * n / 2)
      have h3 : r < |Z ω - ρ * n / 2| := hω
      simp only [hSdef] at hc h2
      linarith
    · simp only [not_forall, not_le] at hg
      obtain ⟨k, hk, h⟩ := hg
      exact Or.inl (Set.mem_iUnion₂.2 ⟨k, hk, h⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => (hbad k).le)
  · refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun x _ => hpat x).trans
      (le_of_eq ?_))
    rw [← Finset.sum_mul, hμ, hT, ZeroExitStmt_total 𝓜 hSP lam hlam n, one_mul, hθdef,
      inv_mul_eq_div]

theorem ZeroExitStmt_holds (𝓜 : Set Model) : ZeroExitStmt 𝓜 := by
  intro hSP hZJ hNC lam β hlam hβ
  set β' : ℝ := (1 / 2 + β) / 2 with hβ'
  set δ : ℝ := β - β' with hδ
  have hβ'1 : 1 / 2 < β' := by rw [hβ']; linarith
  have hδ0 : 0 < δ := by rw [hδ, hβ']; linarith
  obtain ⟨c', C', hc', hC', hNC⟩ := hNC lam β' hlam hβ'1
  have hK : ∃ K : ℝ, ∀ n : ℕ, (n : ℝ) * Real.exp (-(c' / 2) * (n : ℝ) ^ δ) ≤ K := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / δ) (c' / 2)
      (by positivity)).comp ((tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop)
    obtain ⟨K, hK⟩ := h1.bddAbove_range
    refine ⟨K, fun n => le_trans (le_of_eq ?_) (hK ⟨n, rfl⟩)⟩
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hδ0.ne', Real.rpow_one]
  obtain ⟨K, hK⟩ := hK
  have hK0 : 0 ≤ K := le_trans (by simp) (hK 0)
  set c : ℝ := min (c' / 6) (1 / 3) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by norm_num)
  have hc1 : c ≤ c' / 6 := min_le_left _ _
  have hc2 : c ≤ 1 / 3 := min_le_right _ _
  set C : ℝ := C' * K + 2 * Real.exp 1 + Real.exp 1 with hCdef
  have hC0 : 0 < C := by
    have := mul_nonneg hC'.le hK0
    have := Real.exp_pos 1
    rw [hCdef]; linarith
  refine ⟨c, C, hc0, hC0, fun n hn t ht => ?_⟩
  have := ZeroExitStmt_prob lam n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have fin : ∀ s : Set LineEnv, (lawTree lam n).real s ≤ C * Real.exp (-(c * t)) →
      lawTree lam n s ≤ ENNReal.ofReal (C * Real.exp (-(c * t))) := fun s hs => by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hs
  rcases lt_or_ge t 3 with ht3 | ht3
  · have h1 : (1 : ℝ) ≤ C * Real.exp (-(c * t)) := by
      have h2 : Real.exp 1 ≤ C := by
        have := mul_nonneg hC'.le hK0
        have := Real.exp_pos 1
        rw [hCdef]; linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul hc2 ht3.le (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      linarith
    exact ⟨fin _ (measureReal_le_one.trans h1), fin _ (measureReal_le_one.trans h1)⟩
  set a : ℝ := t / 3 * (n : ℝ) ^ β with ha
  have ha0 : 0 ≤ a := mul_nonneg (by linarith) (by positivity)
  -- the two error terms
  have hsum : ∑ k ∈ Finset.Icc 1 n,
      tailS lam n (seg 1 k) (lam.rho * k) a
        ≤ C' * K * Real.exp (-(c * t)) := by
    set u : ℝ := t / 3 * (n : ℝ) ^ δ with hu
    have hm : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hnR hδ0.le
    have hs : (1 : ℝ) ≤ t / 3 := by linarith
    have hu1 : t / 3 ≤ u := le_mul_of_one_le_right (by linarith) hm
    have hu2 : (n : ℝ) ^ δ ≤ u := le_mul_of_one_le_left (by linarith) hs
    have eu : u * (n : ℝ) ^ β' = a := by
      rw [hu, ha, mul_assoc, ← Real.rpow_add hn0]
      congr 2; rw [hδ]; ring
    have h1 : ∀ k ∈ Finset.Icc 1 n, tailS lam n (seg 1 k) (lam.rho * k) a
        ≤ C' * Real.exp (-(c' * u)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← eu]
      exact hNC n k hk.1 hk.2 u (hs.trans hu1)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have h2 : Real.exp (-(c' * u))
        ≤ Real.exp (-(c' / 2) * (n : ℝ) ^ δ) * Real.exp (-(c * t)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h3 := mul_le_mul_of_nonneg_left hu1 hc'.le
      have h4 := mul_le_mul_of_nonneg_left hu2 hc'.le
      have h5 := mul_le_mul_of_nonneg_right hc1 (by linarith : (0 : ℝ) ≤ t)
      linarith
    calc (n : ℝ) * (C' * Real.exp (-(c' * u)))
        ≤ n * (C' * (Real.exp (-(c' / 2) * (n : ℝ) ^ δ) * Real.exp (-(c * t)))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC'.le) hn0.le
      _ = C' * ((n : ℝ) * Real.exp (-(c' / 2) * (n : ℝ) ^ δ)) * Real.exp (-(c * t)) := by ring
      _ ≤ C' * K * Real.exp (-(c * t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK n) hC'.le) (Real.exp_pos _).le
  have hexp : 2 * Real.exp (1 - a / Real.sqrt n) ≤ 2 * Real.exp 1 * Real.exp (-(c * t)) := by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have h1 : Real.sqrt n ≤ (n : ℝ) ^ β := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hnR hβ.le
    have h2 : t / 3 ≤ a / Real.sqrt n := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 hn0), ha]
      exact mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 := mul_le_mul_of_nonneg_right hc2 (by linarith : (0 : ℝ) ≤ t)
    linarith
  have htot : (∑ k ∈ Finset.Icc 1 n,
        tailS lam n (seg 1 k) (lam.rho * k) a)
      + 2 * Real.exp (1 - a / Real.sqrt n) ≤ C * Real.exp (-(c * t)) := by
    refine (add_le_add hsum hexp).trans ?_
    rw [hCdef, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := Real.exp_pos 1
    linarith
  have h3a : 3 * a = t * (n : ℝ) ^ β := by rw [ha]; ring
  -- the two responses
  have hmgf : ∀ (x : Fin n → Bool) (θ₁ θ₂ : ℝ),
      ∫ ω in {ω | termBits ω n = x}, Real.exp (θ₁ * (respS 0 ω 0 n 0 0).1
          + θ₂ * (respS 0 ω 0 n 0 0).2) ∂lawTree lam n
        = (lawTree lam n).real {ω | termBits ω n = x} * ∏ i : Fin n, if x i = true then
          (1 - ((i.1 : ℝ) + 1) / (n + 1)) * Real.exp θ₁ + ((i.1 : ℝ) + 1) / (n + 1) * Real.exp θ₂
          else 1 := by
    intro x θ₁ θ₂
    rw [hZJ lam hlam n hn x θ₁ θ₂, show (lawTree lam n).real {ω | termBits ω n = x}
      = piFin lam n {x} from hSP lam hlam n {x}]
  have hq : ∀ i : Fin n, 0 ≤ ((i.1 : ℝ) + 1) / (n + 1) ∧ ((i.1 : ℝ) + 1) / (n + 1) ≤ 1 := by
    intro i
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    have : (i.1 : ℝ) ≤ n := by exact_mod_cast i.2.le
    linarith
  constructor
  · refine fin _ (le_trans ?_ htot)
    rw [← h3a]
    refine (ZeroExitStmt_core 𝓜) hSP lam hlam n hn (fun ω => (respS 0 ω 0 n 0 0).1)
      (fun i => 1 - ((i.1 : ℝ) + 1) / (n + 1))
      (fun i => ⟨sub_nonneg.2 (hq i).2, sub_le_self _ (hq i).1⟩) (fun x θ => ?_)
      lam.rho a a (3 * a) (by linarith)
      (fun x hx => ZeroExitStmt_centre n x _ a ha0 hx)
    have := hmgf x θ 0
    simp only [zero_mul, add_zero, Real.exp_zero, mul_one] at this
    rw [this]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sub_sub_cancel]
  · refine fin _ (le_trans ?_ htot)
    rw [← h3a]
    refine (ZeroExitStmt_core 𝓜) hSP lam hlam n hn (fun ω => (respS 0 ω 0 n 0 0).2)
      (fun i => ((i.1 : ℝ) + 1) / (n + 1)) hq (fun x θ => ?_)
      lam.rho a (2 * a) (3 * a) (by linarith) (fun x hx => ?_)
    · have := hmgf x 0 θ
      simp only [zero_mul, zero_add, Real.exp_zero, mul_one] at this
      rw [this]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [add_comm]
    · have h1 := ZeroExitStmt_centre n x _ a ha0 hx
      have h2 := hx n (Finset.mem_Icc.2 ⟨hn, le_rfl⟩)
      have e : (∑ i : Fin n, if x i = true then ((i.1 : ℝ) + 1) / (n + 1) else 0)
          = ZeroExitStmt_N x n
            - ∑ i : Fin n, if x i = true then 1 - ((i.1 : ℝ) + 1) / (n + 1) else 0 := by
        unfold ZeroExitStmt_N
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hxi : x i = true
        · rw [ite_eq_left hxi, ite_eq_left hxi, ite_eq_left ⟨i.2, hxi⟩]; ring
        · rw [ite_eq_right hxi, ite_eq_right hxi, ite_eq_right (fun h => hxi h.2), sub_zero]
      rw [e]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end ArwHyper

#print axioms ArwHyper.ZeroExitStmt_holds
