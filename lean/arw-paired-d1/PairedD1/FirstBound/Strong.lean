import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.LimitFamily.Basics
import ArwStacks.RestrictIndep

/-
Lines 587-602: a stronger exponential moment at the records.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- Functions of the stacks on disjoint finite sets of sites have a product integral under
`P^L`. -/
lemma P1_Strong_prod (lam : Model) {K : ℕ} (S : Fin K → Finset ℤ)
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) (F : Fin K → LineEnv → ℝ≥0∞)
    (hF : ∀ i, Measurable (F i))
    (hloc : ∀ i (ω ω' : LineEnv), (∀ s ∈ S i, ω.1 s = ω'.1 s ∧ ω.2 s = ω'.2 s) → F i ω = F i ω') :
    ∫⁻ ω, ∏ i, F i ω ∂lawLeft lam = ∏ i, ∫⁻ ω, F i ω ∂lawLeft lam := by
  unfold lawLeft Model.all
  set μ₀ : ℤ → Measure (ℤ → Bool) :=
    fun _ => Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure with hμ₀
  set ν₀ : ℤ → Measure (ℤ → Bool) :=
    fun _ => lam.bits with hν₀
  have : ∀ i, IsProbabilityMeasure (μ₀ i) := fun i => by rw [hμ₀]; infer_instance
  have : ∀ i, IsProbabilityMeasure (ν₀ i) := fun i => by rw [hν₀]; infer_instance
  classical
  let ext : (i : Fin K) → (S i → ℤ → Bool) → ℤ → ℤ → Bool := fun i x s =>
    if h : s ∈ S i then x ⟨s, h⟩ else fun _ => false
  have hext : ∀ i, Measurable (ext i) := by
    intro i
    refine measurable_pi_iff.2 fun s => ?_
    by_cases h : s ∈ S i
    · simp only [ext, dite_eq_left h]; exact measurable_pi_apply _
    · simp only [ext, dite_eq_right h]; exact measurable_const
  let G : (i : Fin K) → (S i → ℤ → Bool) × (S i → ℤ → Bool) → ℝ≥0∞ := fun i p =>
    F i (ext i p.1, ext i p.2)
  have hG : ∀ i, Measurable (G i) := fun i =>
    (hF i).comp (((hext i).comp measurable_fst).prodMk ((hext i).comp measurable_snd))
  have hFG : ∀ i (ω : LineEnv), F i ω = G i (fun s => ω.1 s.1, fun s => ω.2 s.1) := by
    intro i ω
    refine hloc i _ _ fun s hs => ?_
    simp only [ext, dite_eq_left hs, and_self]
  have hres : ∀ i, Measurable fun (x : ℤ → ℤ → Bool) (s : S i) => x s.1 := fun i =>
    measurable_pi_iff.2 fun s => measurable_pi_apply _
  have hpair : ∀ i, Measurable fun ω : LineEnv =>
      G i (fun s => ω.1 s.1, fun s => ω.2 s.1) := fun i =>
    (hG i).comp (((hres i).comp measurable_fst).prodMk ((hres i).comp measurable_snd))
  simp only [hFG]
  have hprod : Measurable fun ω : LineEnv =>
      ∏ i, G i (fun s => ω.1 s.1, fun s => ω.2 s.1) :=
    Finset.measurable_prod _ fun i _ => hpair i
  rw [lintegral_prod _ hprod.aemeasurable]
  have hin : ∀ x : ℤ → ℤ → Bool,
      ∫⁻ y, ∏ i, G i (fun s => x s.1, fun s => y s.1) ∂Measure.infinitePi ν₀
        = ∏ i, ∫⁻ y, G i (fun s => x s.1, fun s => y s.1) ∂Measure.infinitePi ν₀ := by
    intro x
    have hGx : ∀ i, Measurable fun u : S i → ℤ → Bool => G i (fun s => x s.1, u) := fun i =>
      (hG i).comp (measurable_const.prodMk measurable_id)
    exact lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
      ((ArwStacks.Indep.blocks ν₀ S hS).comp (fun i u => G i (fun s => x s.1, u)) hGx)
      fun i => (hGx i).comp (hres i)
  simp only [hin]
  let H : (i : Fin K) → (S i → ℤ → Bool) → ℝ≥0∞ := fun i u =>
    ∫⁻ y, G i (u, fun s => y s.1) ∂Measure.infinitePi ν₀
  have hH : ∀ i, Measurable (H i) := by
    intro i
    have : Measurable fun p : (S i → ℤ → Bool) × (ℤ → ℤ → Bool) =>
        G i (p.1, fun s => p.2 s.1) :=
      (hG i).comp (measurable_fst.prodMk ((hres i).comp measurable_snd))
    exact this.lintegral_prod_right'
  have hout : ∫⁻ x, ∏ i, H i (fun s => x s.1) ∂Measure.infinitePi μ₀
      = ∏ i, ∫⁻ x, H i (fun s => x s.1) ∂Measure.infinitePi μ₀ :=
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
      ((ArwStacks.Indep.blocks μ₀ S hS).comp H hH) fun i => (hH i).comp (hres i)
  refine hout.trans (Finset.prod_congr rfl fun i _ => ?_)
  exact (lintegral_prod _ (hpair i).aemeasurable).symm

lemma P1_Strong_le_sup (g : ℤ × ℤ → ℝ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ) (hb : b ∈ S) :
    g b ≤ ((S.sup fun y => Real.toNNReal (g y) : ℝ≥0) : ℝ) :=
  Real.toNNReal_le_iff_le_coe.1 (Finset.le_sup (f := fun y => Real.toNNReal (g y)) hb)

/-- An exponential moment from the tail at the integers. -/
lemma P1_Strong_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hW : Measurable W) (l : ℝ) (hl : 0 ≤ l) (p : ℕ → ℝ≥0∞)
    (hp : ∀ k : ℕ, 1 ≤ k → μ {ω | (k : ℝ) < W ω} ≤ p k) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * W ω)) ∂μ
      ≤ ENNReal.ofReal (Real.exp l)
        + ∑' k : ℕ, ENNReal.ofReal (Real.exp (l * (k + 2))) * p (k + 1) := by
  set T : ℕ → Set Ω := fun k => {ω | ((k + 1 : ℕ) : ℝ) < W ω} with hT
  have hTm : ∀ k, MeasurableSet (T k) := fun k => measurableSet_lt measurable_const hW
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (l * W ω)) ≤ ENNReal.ofReal (Real.exp l)
      + ∑' k : ℕ, (T k).indicator (fun _ => ENNReal.ofReal (Real.exp (l * (k + 2)))) ω := by
    intro ω
    by_cases h : W ω ≤ 1
    · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_self_add
      calc l * W ω ≤ l * 1 := mul_le_mul_of_nonneg_left h hl
        _ = l := mul_one l
    · have h1 : 1 < W ω := not_le.1 h
      have h2 : 1 < ⌈W ω⌉₊ := Nat.lt_ceil.2 (by simpa using h1)
      set k := ⌈W ω⌉₊ - 2 with hk
      have hk2 : k + 2 = ⌈W ω⌉₊ := by omega
      have hk2r : (k : ℝ) + 2 = (⌈W ω⌉₊ : ℝ) := by exact_mod_cast hk2
      have hmem : ω ∈ T k := by
        have h3 : k + 1 < ⌈W ω⌉₊ := by omega
        exact Nat.lt_ceil.1 h3
      have hle : W ω ≤ (k : ℝ) + 2 := hk2r ▸ Nat.le_ceil (W ω)
      refine le_trans ?_ le_add_self
      refine le_trans ?_ (ENNReal.le_tsum k)
      rw [Set.indicator_of_mem hmem]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hl))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const,
    lintegral_tsum fun k => (measurable_const.indicator (hTm k)).aemeasurable,
    lintegral_const, measure_univ, mul_one]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
  rw [lintegral_indicator_const (hTm k)]
  exact mul_le_mul_right (hp (k + 1) (by omega)) _

set_option maxHeartbeats 2000000 in
theorem P1_Strong_holds (𝓜 : Set Model) : P1_Strong 𝓜 := by
  intro hSol hOut hZero _ hRestr hBoxes hGlue lam hlam β hβ hβ1
  obtain ⟨C, hC, hloc, hZb⟩ := hBoxes lam hlam β hβ hβ1
  obtain ⟨C2, hC2, hZ2⟩ := hZb 5 (by norm_num)
  set K : ℕ := ⌈800 * C2 ^ 2⌉₊ + 2 with hKdef
  have hK2 : 2 ≤ K := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hK0 : (0 : ℝ) < K := by linarith
  have hKC : 800 * C2 ^ 2 ≤ (K : ℝ) := by
    have h1 := Nat.le_ceil (800 * C2 ^ 2)
    have h2 : ((⌈800 * C2 ^ 2⌉₊ : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : ⌈800 * C2 ^ 2⌉₊ ≤ K)
    linarith
  have hlamK : 10 * C2 * (2 / (K : ℝ)) ^ β ≤ 1 / 2 := by
    have h0 : (0 : ℝ) < 2 / K := by positivity
    have h1 : (2 / (K : ℝ)) ≤ 1 := (div_le_one hK0).2 hKr
    have h2 : (2 / (K : ℝ)) ^ β ≤ (2 / (K : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge h0 h1 hβ.le
    have h3 : (2 / (K : ℝ)) ^ (1 / 2 : ℝ) ≤ 1 / (20 * C2) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity), div_le_iff₀ hK0, div_pow,
        one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith
    calc 10 * C2 * (2 / (K : ℝ)) ^ β ≤ 10 * C2 * (1 / (20 * C2)) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = 1 / 2 := by field_simp; ring
  obtain ⟨A1a, N0a, hloc⟩ := hloc K hK2
  obtain ⟨A1b, N0b, hZ2⟩ := hZ2 K hK2
  -- the constants
  have hsum0 : Summable fun k : ℕ => Real.exp (-((k : ℝ) / 2)) := by
    have h := Real.summable_exp_nat_mul_iff.2 (by norm_num : (-(1 / 2) : ℝ) < 0)
    refine h.congr fun k => ?_
    congr 1; ring
  set c0 : ℝ := Real.exp (1 / 2) + ∑' k : ℕ, Real.exp (-((k : ℝ) / 2)) with hc0def
  have hc0 : 0 < c0 :=
    add_pos_of_pos_of_nonneg (Real.exp_pos _) (tsum_nonneg fun k => (Real.exp_pos _).le)
  set B : ℝ := 5 * (2 + (K : ℝ)) * c0 with hBdef
  have hB : 0 < B := by positivity
  clear_value B c0
  set q : ℕ → ℝ := fun k => (1 + (B * (2 + (k : ℝ))) ^ K) * Real.exp (-(5 * (k : ℝ))) with hqdef
  have hq : ∀ k, 0 ≤ q k := by
    intro k
    have : (0 : ℝ) ≤ B * (2 + (k : ℝ)) := by positivity
    have := pow_nonneg this K
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  set term : ℕ → ℝ := fun k => Real.exp (2 * ((k : ℝ) + 2)) * q (k + 1) with htermdef
  have hterm0 : ∀ k, 0 ≤ term k := fun k => mul_nonneg (Real.exp_pos _).le (hq _)
  have hsum : Summable term := by
    have h1 : Summable fun k : ℕ => ((k + 3 : ℕ) : ℝ) ^ K * Real.exp (-3 * ((k + 3 : ℕ) : ℝ)) :=
      (summable_nat_add_iff 3).2 (Real.summable_pow_mul_exp_neg_nat_mul K (by norm_num : (0:ℝ) < 3))
    have h2 : Summable fun k : ℕ => Real.exp (-3 * (k : ℝ)) := by
      have h := Real.summable_exp_nat_mul_iff.2 (by norm_num : (-3 : ℝ) < 0)
      refine h.congr fun k => ?_
      congr 1; ring
    refine ((h2.mul_left (Real.exp (-1))).add
      (h1.mul_left (Real.exp (-1) * B ^ K * Real.exp 9))).congr fun k => ?_
    have e1 : Real.exp (2 * ((k : ℝ) + 2)) * Real.exp (-(5 * ((k + 1 : ℕ) : ℝ)))
        = Real.exp (-1) * Real.exp (-3 * (k : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have e2 : Real.exp (-3 * (k : ℝ)) = Real.exp 9 * Real.exp (-3 * ((k + 3 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have e3 : (2 + ((k + 1 : ℕ) : ℝ)) = ((k + 3 : ℕ) : ℝ) := by push_cast; ring
    have e4 : term k = Real.exp (-1) * Real.exp (-3 * (k : ℝ))
        * (1 + (B * ((k + 3 : ℕ) : ℝ)) ^ K) := by
      simp only [htermdef, hqdef]
      rw [e3, ← e1]; ring
    rw [e4, mul_pow, e2]; ring
  set M0 : ℝ := Real.exp 2 + ∑' k, term k with hM0def
  have hM0 : 0 < M0 := add_pos_of_pos_of_nonneg (Real.exp_pos _) (tsum_nonneg hterm0)
  refine ⟨Real.exp (2 * M0) * M0, max (max A1a A1b) 1, max (max N0a N0b) K, ?_⟩
  intro A hA N hN hrec
  have hA1 : (1 : ℝ) ≤ A := (le_max_right _ _).trans hA
  have hAa : A1a ≤ A := ((le_max_left _ _).trans (le_max_left _ _)).trans hA
  have hAb : A1b ≤ A := ((le_max_right _ _).trans (le_max_left _ _)).trans hA
  have hNa : N0a ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNb : N0b ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNK : K ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  set μ := lawLeft lam with hμ
  have hSolμ : ∀ᵐ ω ∂μ, SolEnv ω := (hSol lam hlam).1
  have hQpos : ∀ n : ℕ, 1 ≤ n → 0 < Qs β A n := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos this β)
  have hQN : 0 < Qs β A N := hQpos N hN1
  -- the blocks
  set s : ℕ → ℕ := cutAt N K with hsdef
  set m : ℕ → ℕ := fun i => s (i + 1) - s i with hmdef
  have hs0 : s 0 = 0 := by simp [hsdef, cutAt]
  have hsK : s K = N := by
    simp only [hsdef, cutAt]
    exact Nat.mul_div_cancel_left N (by omega)
  have hsmono : Monotone s := fun i j hij =>
    Nat.div_le_div_right (Nat.mul_le_mul_right N hij)
  have hsN : ∀ i, i ≤ K → s i ≤ N := fun i hi => hsK ▸ hsmono hi
  have hmb : ∀ i, N / K ≤ m i ∧ m i ≤ N / K + 1 := by
    intro i
    have h1 : s (i + 1) = s i + N / K
        + if K ≤ i * N % K + N % K then 1 else 0 := by
      simp only [hsdef, cutAt, Nat.add_mul, one_mul]
      exact Nat.add_div (by omega)
    have h2 : s (i + 1) = s i + N / K ∨ s (i + 1) = s i + N / K + 1 := by
      split_ifs at h1
      · exact Or.inr h1
      · exact Or.inl (by simpa using h1)
    have hm : m i = s (i + 1) - s i := rfl
    rw [hm]
    generalize s (i + 1) = y, N / K = g at h2 ⊢
    rcases h2 with h | h <;> omega
  have hNK1 : 1 ≤ N / K := (Nat.one_le_div_iff (by omega)).2 hNK
  have hm1 : ∀ i, 1 ≤ m i := fun i => hNK1.trans (hmb i).1
  have hmr : ∀ i, (m i : ℝ) / N ≤ 2 / K := by
    intro i
    have h1 : m i ≤ 2 * (N / K) := by have := (hmb i).2; omega
    have h2 : (m i : ℝ) ≤ 2 * ((N / K : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((N / K : ℕ) : ℝ) ≤ (N : ℝ) / K := Nat.cast_div_le
    rw [div_le_div_iff₀ hNr hK0]
    rw [le_div_iff₀ hK0] at h3
    nlinarith
  -- means
  have hresp : ∀ (u : ℤ) (n : ℕ) (a c : ℤ), Measurable fun ω => respS 0 ω u n a c :=
    fun u n a c => (hOut 0 u n a c).2.2
  have hF : ∀ n : ℕ, ∀ᵐ ω ∂μ, 0 ≤ (respS 0 ω 0 n 0 0).1 ∧ 0 ≤ (respS 0 ω 0 n 0 0).2 ∧
      (respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 ≤ n := by
    intro n
    filter_upwards [hSolμ] with ω hω
    obtain ⟨h1, h2, h3, -⟩ := hZero ω hω 0 n
    exact ⟨h1, h2, h3⟩
  have hFint : ∀ n : ℕ, Integrable (fun ω => (respS 0 ω 0 n 0 0).1) μ ∧
      Integrable (fun ω => (respS 0 ω 0 n 0 0).2) μ := by
    intro n
    constructor
    · refine Integrable.of_bound (hresp 0 n 0 0).fst.aestronglyMeasurable (n : ℝ) ?_
      filter_upwards [hF n] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; linarith [hω.2.1, hω.2.2]
    · refine Integrable.of_bound (hresp 0 n 0 0).snd.aestronglyMeasurable (n : ℝ) ?_
      filter_upwards [hF n] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg hω.2.1]; linarith [hω.1, hω.2.2]
  have hmean : ∀ n : ℕ, 0 ≤ fmean lam n ∧ 0 ≤ gmean lam n ∧ fmean lam n + gmean lam n ≤ n := by
    intro n
    refine ⟨integral_nonneg_of_ae ((hF n).mono fun ω h => h.1),
      integral_nonneg_of_ae ((hF n).mono fun ω h => h.2.1), ?_⟩
    have h := integral_mono_ae ((hFint n).1.add (hFint n).2) (integrable_const (n : ℝ))
      ((hF n).mono fun ω h => h.2.2)
    simp only [Pi.add_apply] at h
    rw [integral_add (hFint n).1 (hFint n).2] at h
    simpa [fmean, gmean] using h
  -- the prediction from the gluing identity
  set P : ℝ → ℝ := fun x => 1 - x / ((N : ℝ) + 1) with hPdef
  have hPb : ∀ x : ℝ, 0 ≤ x → x ≤ (N : ℝ) + 1 → 0 ≤ P x ∧ P x ≤ 1 := by
    intro x h0 h1
    have hN1' : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have h2 : x / ((N : ℝ) + 1) ≤ 1 := (div_le_one hN1').2 h1
    have h3 : 0 ≤ x / ((N : ℝ) + 1) := div_nonneg h0 hN1'.le
    simp only [hPdef]; constructor <;> linarith
  have hPs : ∀ i ∈ Finset.range K, (0 ≤ P (s i) ∧ P (s i) ≤ 1) ∧
      (0 ≤ P ((s (i + 1) : ℝ) + 1) ∧ P ((s (i + 1) : ℝ) + 1) ≤ 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : (s i : ℝ) ≤ N := by exact_mod_cast hsN i hi.le
    have h2 : (s (i + 1) : ℝ) ≤ N := by exact_mod_cast hsN (i + 1) hi
    exact ⟨hPb _ (Nat.cast_nonneg _) (by linarith),
      hPb _ (by positivity) (by linarith)⟩
  set h1 : ℝ := ∑ i ∈ Finset.range K,
    (P (s i) * fmean lam (m i) + P ((s (i + 1) : ℝ) + 1) * gmean lam (m i)) with hh1
  set h2 : ℝ := ∑ i ∈ Finset.range K,
    ((1 - P (s i)) * fmean lam (m i) + (1 - P ((s (i + 1) : ℝ) + 1)) * gmean lam (m i)) with hh2
  have hsumm : ∑ i ∈ Finset.range K, (m i : ℝ) = N := by
    have h : ∀ i, (m i : ℝ) = (s (i + 1) : ℝ) - s i := by
      intro i
      simp only [hmdef]
      exact Nat.cast_sub (hsmono (Nat.le_succ i))
    simp only [h]
    rw [Finset.sum_range_sub (fun i => (s i : ℝ)), hs0, hsK]; simp
  have hpred : ∀ a b : ℕ → ℝ, (∀ i ∈ Finset.range K, 0 ≤ a i ∧ a i ≤ 1) →
      (∀ i ∈ Finset.range K, 0 ≤ b i ∧ b i ≤ 1) →
      0 ≤ ∑ i ∈ Finset.range K, (a i * fmean lam (m i) + b i * gmean lam (m i)) ∧
      ∑ i ∈ Finset.range K, (a i * fmean lam (m i) + b i * gmean lam (m i)) ≤ N := by
    intro a b ha hb
    constructor
    · exact Finset.sum_nonneg fun i hi => add_nonneg
        (mul_nonneg (ha i hi).1 (hmean _).1) (mul_nonneg (hb i hi).1 (hmean _).2.1)
    · rw [← hsumm]
      refine Finset.sum_le_sum fun i hi => ?_
      have h3 := mul_le_of_le_one_left (hmean (m i)).1 (ha i hi).2
      have h4 := mul_le_of_le_one_left (hmean (m i)).2.1 (hb i hi).2
      linarith [(hmean (m i)).2.2]
  have hh1b : 0 ≤ h1 ∧ h1 ≤ N := hpred _ _ (fun i hi => (hPs i hi).1) (fun i hi => (hPs i hi).2)
  have hh2b : 0 ≤ h2 ∧ h2 ≤ N := by
    refine hpred _ _ (fun i hi => ?_) (fun i hi => ?_)
    · have := (hPs i hi).1; constructor <;> linarith [this.1, this.2]
    · have := (hPs i hi).2; constructor <;> linarith [this.1, this.2]
  -- the actual inputs
  set R : LineEnv → ℕ → ℤ := fun ω i => cutR 0 ω 0 N 0 0 (s i) with hRdef
  set L : LineEnv → ℕ → ℤ := fun ω i => cutL 0 ω 0 N 0 0 (s i) with hLdef
  set e : LineEnv → ℕ → ℝ := fun ω i =>
    errS lam ω (s i : ℕ) (m i) (R ω i) (L ω (i + 1)) with hedef
  clear_value R L e
  set Y : LineEnv → ℝ := fun ω =>
    max |(respS 0 ω 0 N 0 0).1 - h1| |(respS 0 ω 0 N 0 0).2 - h2| with hYdef
  have hYm : Measurable Y := by
    have h3 := (hresp 0 N 0 0).fst
    have h4 := (hresp 0 N 0 0).snd
    simp only [hYdef]; fun_prop
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => le_max_of_le_left (abs_nonneg _)
  have hYN : ∀ᵐ ω ∂μ, Y ω ≤ N := by
    filter_upwards [hF N] with ω hω
    exact max_le (abs_sub_le_iff.2 ⟨by linarith [hω.2.1, hω.2.2, hh1b.1], by linarith [hω.1, hh1b.2]⟩)
      (abs_sub_le_iff.2 ⟨by linarith [hω.1, hω.2.2, hh2b.1], by linarith [hω.2.1, hh2b.2]⟩)
  have hYe : ∀ ω, SolEnv ω → Y ω ≤ 2 * ∑ i ∈ Finset.range K, e ω i := by
    intro ω hω
    have hblock : ∀ i ∈ Finset.range K,
        respS 0 ω (s i : ℕ) (m i) (R ω i) (L ω (i + 1))
          = (((R ω i - L ω i : ℤ) : ℝ), ((L ω (i + 1) - R ω (i + 1) : ℤ) : ℝ)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have h := hRestr ω hω 0 0 N 0 0 (s i) (s (i + 1)) (hsmono (Nat.le_succ i)) (hsN _ hi)
      rw [zero_add] at h
      simp only [respS, hRdef, hLdef, hmdef, h]
    have hdev : ∀ i ∈ Finset.range K,
        |(((R ω i : ℝ) - L ω i) - ((R ω i : ℝ) - L ω (i + 1)) / ((m i : ℝ) + 1)) - fmean lam (m i)|
            ≤ e ω i ∧
        |(((L ω (i + 1) : ℝ) - R ω (i + 1)) - ((L ω (i + 1) : ℝ) - R ω i) / ((m i : ℝ) + 1))
            - gmean lam (m i)| ≤ e ω i := by
      intro i hi
      have h := hblock i hi
      simp only [hedef, errS, bigger, residS, h, Prod.fst_sub, Prod.snd_sub]
      push_cast
      exact ⟨le_max_left _ _, le_max_right _ _⟩
    have hid := hGlue K s hs0 (fun i _ => hsmono (Nat.le_succ i))
      (fun i => (R ω i : ℝ)) (fun i => (L ω i : ℝ))
    dsimp only at hid
    simp only [Nat.cast_add, Nat.cast_one] at hid
    have hR0 : R ω 0 = 0 := by simp [hRdef, hs0, cutR]
    have hLK : L ω K = 0 := by simp [hLdef, hsK, cutL]
    have hL0 : L ω 0 = (outS 0 ω 0 N 0 0).1 := by
      have hNpos : 0 < N := by omega
      simp [hLdef, hs0, cutL, outS, hNpos]
    have hRK : R ω K = (outS 0 ω 0 N 0 0).2 := by
      have hNpos : 0 < N := by omega
      have hN0 : N ≠ 0 := by omega
      have hlt : N - 1 < N := by omega
      simp [hRdef, hsK, cutR, outS, hNpos, hN0, hlt]
    have hFL : (respS 0 ω 0 N 0 0).1 = -(L ω 0 : ℝ) := by simp [respS, hL0]
    have hGR : (respS 0 ω 0 N 0 0).2 = -(R ω K : ℝ) := by simp [respS, hRK]
    obtain ⟨hid1, hid2⟩ := hid
    simp only [hsK, hR0, hLK, Int.cast_zero, zero_sub, sub_zero, zero_div,
      sub_self] at hid1 hid2
    have key : ∀ (T : ℝ) (a b : ℕ → ℝ), (∀ i ∈ Finset.range K, 0 ≤ a i ∧ a i ≤ 1) →
        (∀ i ∈ Finset.range K, 0 ≤ b i ∧ b i ≤ 1) →
        ∀ U V : ℕ → ℝ, T = ∑ i ∈ Finset.range K, (a i * U i + b i * V i) →
        (∀ i ∈ Finset.range K, |U i - fmean lam (m i)| ≤ e ω i ∧
          |V i - gmean lam (m i)| ≤ e ω i) →
        |T - ∑ i ∈ Finset.range K, (a i * fmean lam (m i) + b i * gmean lam (m i))|
          ≤ 2 * ∑ i ∈ Finset.range K, e ω i := by
      intro T a b ha hb U V hT hUV
      rw [hT, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have e1 : a i * U i + b i * V i - (a i * fmean lam (m i) + b i * gmean lam (m i))
          = a i * (U i - fmean lam (m i)) + b i * (V i - gmean lam (m i)) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (ha i hi).1, abs_of_nonneg (hb i hi).1, two_mul]
      exact add_le_add
        ((mul_le_of_le_one_left (abs_nonneg _) (ha i hi).2).trans (hUV i hi).1)
        ((mul_le_of_le_one_left (abs_nonneg _) (hb i hi).2).trans (hUV i hi).2)
    refine max_le ?_ ?_
    · refine key _ _ _ (fun i hi => (hPs i hi).1) (fun i hi => (hPs i hi).2)
        (fun i => ((R ω i : ℝ) - L ω i) - ((R ω i : ℝ) - L ω (i + 1)) / ((m i : ℝ) + 1))
        (fun i => ((L ω (i + 1) : ℝ) - R ω (i + 1)) - ((L ω (i + 1) : ℝ) - R ω i) / ((m i : ℝ) + 1))
        ?_ hdev
      rw [hFL]
      simp only [hPdef, hmdef]
      exact hid1
    · refine key _ _ _ (fun i hi => ?_) (fun i hi => ?_)
        (fun i => ((R ω i : ℝ) - L ω i) - ((R ω i : ℝ) - L ω (i + 1)) / ((m i : ℝ) + 1))
        (fun i => ((L ω (i + 1) : ℝ) - R ω (i + 1)) - ((L ω (i + 1) : ℝ) - R ω i) / ((m i : ℝ) + 1))
        ?_ hdev
      · have := (hPs i hi).1; constructor <;> linarith [this.1, this.2]
      · have := (hPs i hi).2; constructor <;> linarith [this.1, this.2]
      rw [hGR]
      simp only [hPdef, hmdef]
      exact hid2
  -- the tail
  have htail : ∀ x : ℝ, 1 ≤ x → μ {ω | x * Qs β A N < Y ω}
      ≤ ENNReal.ofReal ((1 + (B * (2 + x)) ^ K) * Real.exp (-(5 * x))) := by
    intro x hx
    have hB2 : (0 : ℝ) ≤ (B * (2 + x)) ^ K := pow_nonneg (mul_nonneg hB.le (by linarith)) _
    by_cases hxN : x ≤ (N : ℝ) / Qs β A N
    swap
    · have hz : μ {ω | x * Qs β A N < Y ω} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hYN] with ω hω h
        have h3 : (N : ℝ) < x * Qs β A N := (div_lt_iff₀ hQN).1 (not_le.1 hxN)
        exact lt_irrefl _ (lt_trans (lt_of_le_of_lt hω h3) h)
      rw [hz]; exact zero_le
    set t : ℝ := 5 * x with ht
    have ht1 : (1 : ℝ) ≤ t := by linarith
    set D : ℝ := bigD (Qs β A) N with hD
    have hD0 : 0 ≤ D := mul_nonneg (by positivity) hQN.le
    set r : ℝ := C * (K : ℝ) ^ 3 * t * D + D with hr
    set box : ℕ → Finset (ℤ × ℤ) := fun i =>
      Finset.Icc ⌈(centre lam N K i).1 - r⌉ ⌊(centre lam N K i).1 + r⌋
        ×ˢ Finset.Icc ⌈(centre lam N K i).2 - r⌉ ⌊(centre lam N K i).2 + r⌋ with hbox
    clear_value box
    have hmem : ∀ i (a c : ℤ), (a, c) ∈ box i ↔
        |(a : ℝ) - (centre lam N K i).1| ≤ r ∧ |(c : ℝ) - (centre lam N K i).2| ≤ r := by
      intro i a c
      simp only [hbox, Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
      constructor
      · rintro ⟨⟨h3, h4⟩, h5, h6⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro ⟨⟨h3, h4⟩, h5, h6⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    set Z : ℕ → LineEnv → ℝ≥0 := fun i ω =>
      (box i).sup fun y => Real.toNNReal (errS lam ω (s i : ℕ) (m i) y.1 y.2) with hZdef
    clear_value Z
    have herrm : ∀ (i : ℕ) (a c : ℤ), Measurable fun ω => errS lam ω (s i : ℕ) (m i) a c := by
      intro i a c
      have h3 := (hresp (s i : ℕ) (m i) a c).fst
      have h4 := (hresp (s i : ℕ) (m i) a c).snd
      simp only [errS, residS, bigger, Prod.fst_sub, Prod.snd_sub]; fun_prop
    have hZm : ∀ i, Measurable (Z i) := by
      intro i
      simp only [hZdef]
      generalize box i = S
      induction S using Finset.cons_induction with
      | empty => simp only [Finset.sup_empty]; exact measurable_const
      | cons y S hy ih =>
        simp only [Finset.sup_cons]
        exact (herrm i y.1 y.2).real_toNNReal.sup ih
    have hZloc : ∀ i (ω ω' : LineEnv),
        (∀ z ∈ Finset.Ioc (s i : ℤ) (s (i + 1) : ℤ), ω.1 z = ω'.1 z ∧ ω.2 z = ω'.2 z) →
        Z i ω = Z i ω' := by
      intro i ω ω' h
      have hm0 : 0 < m i := hm1 i
      have hsite : ∀ j : Fin (m i), ((s i : ℕ) : ℤ) + 1 + (j.1 : ℤ)
          ∈ Finset.Ioc (s i : ℤ) (s (i + 1) : ℤ) := by
        intro j
        have hj := j.2
        have hle : s i ≤ s (i + 1) := hsmono (Nat.le_succ i)
        simp only [hmdef] at hj
        rw [Finset.mem_Ioc]
        omega
      have hrestr : restr (s i : ℕ) (m i) ω = restr (s i : ℕ) (m i) ω' := by
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · exact (h _ (hsite j)).1
        · exact (h _ (hsite j)).2
      have hfirst : ω.1 (((s i : ℕ) : ℤ) + 1) = ω'.1 (((s i : ℕ) : ℤ) + 1) := by
        have := (h _ (hsite ⟨0, hm0⟩)).1
        simpa using this
      have hlast : ω.1 (((s i : ℕ) : ℤ) + (m i : ℤ)) = ω'.1 (((s i : ℕ) : ℤ) + (m i : ℤ)) := by
        have h3 := (h _ (hsite ⟨m i - 1, by omega⟩)).1
        have h4 : ((s i : ℕ) : ℤ) + 1 + ((m i - 1 : ℕ) : ℤ) = ((s i : ℕ) : ℤ) + (m i : ℤ) := by
          omega
        simpa only [h4] using h3
      have hysol : ∀ a c : ℤ, ysolS 0 ω (s i : ℕ) (m i) a c = ysolS 0 ω' (s i : ℕ) (m i) a c := by
        intro a c; simp only [ysolS, hrestr]
      have herr : ∀ a c : ℤ, errS lam ω (s i : ℕ) (m i) a c = errS lam ω' (s i : ℕ) (m i) a c := by
        intro a c
        simp only [errS, residS, respS, outS, dite_eq_left hm0, hysol, hfirst, hlast]
      simp only [hZdef, herr]
    have hZtail : ∀ i < K, ∀ v : ℝ, 1 ≤ v →
        μ {ω | C2 * Qs β A (m i) * (v + Real.log (2 + K) + Real.log (2 + t)) < (Z i ω : ℝ)}
          ≤ ENNReal.ofReal (Real.exp (-v)) := by
      intro i hi v hv
      have htN : t ≤ 5 * (N : ℝ) / Qs β A N := by
        rw [mul_div_assoc]; linarith
      refine le_trans (measure_mono fun ω hω => ?_)
        (hZ2 A hAb N hNb hrec i hi t v ht1 (Or.inl htN) hv)
      have h0 : (0 : ℝ) ≤ C2 * Qs β A (m i) * (v + Real.log (2 + K) + Real.log (2 + t)) := by
        have h3 : 0 ≤ Real.log (2 + (K : ℝ)) := Real.log_nonneg (by linarith)
        have h4 : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
        exact mul_nonneg (mul_pos hC2 (hQpos _ (hm1 i))).le (by linarith)
      have h5 : Real.toNNReal (C2 * Qs β A (m i) * (v + Real.log (2 + K) + Real.log (2 + t)))
          < Z i ω := (Real.toNNReal_lt_iff_lt_coe h0).2 hω
      simp only [hZdef] at h5
      obtain ⟨y, hy, hlt⟩ := Finset.lt_sup_iff.1 h5
      have h6 := (hmem i y.1 y.2).1 hy
      exact ⟨y.1, y.2, h6.1, h6.2, (Real.toNNReal_lt_toNNReal_iff'.1 hlt).1⟩
    -- the exponential moment of the sum of the block errors
    set G : Fin K → LineEnv → ℝ≥0∞ := fun i ω =>
      ENNReal.ofReal (Real.exp (10 * (Z i.1 ω : ℝ) / Qs β A N)) with hGdef
    clear_value G
    have hGm : ∀ i, Measurable (G i) := by
      intro i
      have := (hZm i.1).coe_nnreal_real
      simp only [hGdef]; fun_prop
    have hGint : ∀ i : Fin K, ∫⁻ ω, G i ω ∂μ ≤ ENNReal.ofReal (B * (2 + x)) := by
      intro i
      set Qm : ℝ := Qs β A (m i.1) with hQm
      have hQm0 : 0 < Qm := hQpos _ (hm1 i.1)
      set Lg : ℝ := Real.log (2 + K) + Real.log (2 + t) with hLg
      set l : ℝ := 10 * C2 * Qm / Qs β A N with hl
      have hl0 : 0 ≤ l := div_nonneg (mul_nonneg (by positivity) hQm0.le) hQN.le
      have hlhalf : l ≤ 1 / 2 := by
        have h3 : Qm / Qs β A N = ((m i.1 : ℝ) / N) ^ β := by
          have h4 : (N : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hNr β).ne'
          have h5 : A ≠ 0 := by linarith
          rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), hQm]
          unfold Qs
          rw [mul_div_mul_left _ _ h5]
        have h6 : ((m i.1 : ℝ) / N) ^ β ≤ (2 / (K : ℝ)) ^ β :=
          Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hmr i.1)
            (by linarith)
        rw [hl, mul_div_assoc, h3]
        exact (mul_le_mul_of_nonneg_left h6 (by positivity)).trans hlamK
      set W : LineEnv → ℝ := fun ω => (Z i.1 ω : ℝ) / (C2 * Qm) - Lg with hW
      have hWm : Measurable W := by
        have := (hZm i.1).coe_nnreal_real
        simp only [hW]; fun_prop
      have hCQ : 0 < C2 * Qm := mul_pos hC2 hQm0
      have hp : ∀ k : ℕ, 1 ≤ k → μ {ω | (k : ℝ) < W ω} ≤ ENNReal.ofReal (Real.exp (-(k : ℝ))) := by
        intro k hk
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        refine le_trans (measure_mono fun ω hω => ?_) (hZtail i.1 i.2 k hk')
        have h3 : (k : ℝ) + Lg < (Z i.1 ω : ℝ) / (C2 * Qm) := by
          have h4 : (k : ℝ) < (Z i.1 ω : ℝ) / (C2 * Qm) - Lg := hω
          linarith
        rw [lt_div_iff₀ hCQ] at h3
        show C2 * Qm * ((k : ℝ) + Real.log (2 + K) + Real.log (2 + t)) < (Z i.1 ω : ℝ)
        rw [add_assoc, ← hLg, mul_comm]
        exact h3
      have htl := P1_Strong_tail μ W hWm l hl0 _ hp
      have hc : ∫⁻ ω, ENNReal.ofReal (Real.exp (l * W ω)) ∂μ ≤ ENNReal.ofReal c0 := by
        refine htl.trans ?_
        rw [hc0def, ENNReal.ofReal_add (Real.exp_pos _).le
          (tsum_nonneg fun k => (Real.exp_pos _).le),
          ENNReal.ofReal_tsum_of_nonneg (fun k => (Real.exp_pos _).le) hsum0]
        refine add_le_add (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hlhalf))
          (ENNReal.tsum_le_tsum fun k => ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h3 : l * ((k : ℝ) + 2) ≤ 1 / 2 * ((k : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right hlhalf (by positivity)
        push_cast
        linarith
      have hLg0 : 0 ≤ Lg :=
        add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
      have heq : ∀ ω, G i ω = ENNReal.ofReal (Real.exp (l * Lg))
          * ENNReal.ofReal (Real.exp (l * W ω)) := by
        intro ω
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp only [hGdef]
        congr 2
        have h3 : C2 ≠ 0 := hC2.ne'
        have h4 : Qm ≠ 0 := hQm0.ne'
        have h5 : Qs β A N ≠ 0 := hQN.ne'
        simp only [hl, hW]
        field_simp
        ring
      have hexpL : Real.exp (l * Lg) ≤ 5 * (2 + (K : ℝ)) * (2 + x) := by
        have h3 : l * Lg ≤ Lg := mul_le_of_le_one_left hLg0 (hlhalf.trans (by norm_num))
        refine (Real.exp_le_exp.2 h3).trans ?_
        rw [hLg, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by linarith)]
        have h4 : 2 + t ≤ 5 * (2 + x) := by rw [ht]; linarith
        nlinarith [mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 + K by positivity)]
      calc ∫⁻ ω, G i ω ∂μ
          = ENNReal.ofReal (Real.exp (l * Lg))
              * ∫⁻ ω, ENNReal.ofReal (Real.exp (l * W ω)) ∂μ := by
            simp only [heq]
            exact lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (5 * (2 + (K : ℝ)) * (2 + x)) * ENNReal.ofReal c0 :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hexpL) hc
        _ = ENNReal.ofReal (B * (2 + x)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (by linarith))]
            congr 1; rw [hBdef]; ring
    have hprodint : ∫⁻ ω, ∏ i, G i ω ∂μ ≤ ENNReal.ofReal ((B * (2 + x)) ^ K) := by
      have hdisj : Pairwise fun i j : Fin K =>
          Disjoint (Finset.Ioc (s i.1 : ℤ) (s (i.1 + 1) : ℤ))
            (Finset.Ioc (s j.1 : ℤ) (s (j.1 + 1) : ℤ)) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro z hz hz'
        rw [Finset.mem_Ioc] at hz hz'
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · have h3 : s (i.1 + 1) ≤ s j.1 := hsmono h
          omega
        · have h3 : s (j.1 + 1) ≤ s i.1 := hsmono h
          omega
      rw [hμ, P1_Strong_prod lam (fun i : Fin K => Finset.Ioc (s i.1 : ℤ) (s (i.1 + 1) : ℤ))
        hdisj G hGm (fun i ω ω' h => by simp only [hGdef, hZloc i.1 ω ω' h])]
      rw [ENNReal.ofReal_pow (mul_nonneg hB.le (by linarith))]
      refine (Finset.prod_le_prod fun i _ => hGint i).trans ?_
      simp
    -- the exponential Markov inequality
    set bad : Set LineEnv := {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ D ∧ |(c : ℝ)| ≤ D ∧ ∃ i < K,
        C * (K : ℝ) ^ 3 * t * D
          < bigger (((cutR 0 ω 0 N a c (cutAt N K i) : ℝ),
              (cutL 0 ω 0 N a c (cutAt N K (i + 1)) : ℝ)) - centre lam N K i)} with hbad
    have hbadμ : μ bad ≤ ENNReal.ofReal (Real.exp (-t)) := hloc A hAa N hNa hrec t ht1
    set E : Set LineEnv := {ω | ENNReal.ofReal (Real.exp (5 * x)) ≤ ∏ i, G i ω} with hE
    have hEμ : μ E ≤ ENNReal.ofReal ((B * (2 + x)) ^ K * Real.exp (-(5 * x))) := by
      have hGp : Measurable fun ω => ∏ i, G i ω := Finset.measurable_prod _ fun i _ => hGm i
      have h3 := (mul_meas_ge_le_lintegral₀ (μ := μ) hGp.aemeasurable
        (ENNReal.ofReal (Real.exp (5 * x)))).trans hprodint
      have h4 : ENNReal.ofReal (Real.exp (-(5 * x))) * ENNReal.ofReal (Real.exp (5 * x)) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one]
      calc μ E = ENNReal.ofReal (Real.exp (-(5 * x)))
              * (ENNReal.ofReal (Real.exp (5 * x)) * μ E) := by rw [← mul_assoc, h4, one_mul]
        _ ≤ ENNReal.ofReal (Real.exp (-(5 * x))) * ENNReal.ofReal ((B * (2 + x)) ^ K) :=
            mul_le_mul' le_rfl h3
        _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | x * Qs β A N < Y ω} → ω ∈ bad ∪ E := by
      filter_upwards [hSolμ] with ω hω h
      by_cases hb : ω ∈ bad
      · exact Or.inl hb
      refine Or.inr ?_
      have hZe : ∀ i ∈ Finset.range K, e ω i ≤ (Z i ω : ℝ) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have h3 : ¬ C * (K : ℝ) ^ 3 * t * D
            < bigger (((R ω i : ℝ), (L ω (i + 1) : ℝ)) - centre lam N K i) := by
          intro h4
          simp only [hRdef, hLdef] at h4
          exact hb ⟨0, 0, by simpa using hD0, by simpa using hD0, i, hi, h4⟩
        have h5 := not_lt.1 h3
        simp only [bigger, Prod.fst_sub, Prod.snd_sub, max_le_iff] at h5
        have hin : (R ω i, L ω (i + 1)) ∈ box i :=
          (hmem i _ _).2 ⟨h5.1.trans (le_add_of_nonneg_right hD0),
            h5.2.trans (le_add_of_nonneg_right hD0)⟩
        have h6 := P1_Strong_le_sup (fun y : ℤ × ℤ => errS lam ω (s i : ℕ) (m i) y.1 y.2)
          (box i) _ hin
        rw [hZdef, hedef]
        exact h6
      have h7 : x * Qs β A N < 2 * ∑ i ∈ Finset.range K, (Z i ω : ℝ) :=
        lt_of_lt_of_le h ((hYe ω hω).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hZe) zero_le_two))
      show ENNReal.ofReal (Real.exp (5 * x)) ≤ ∏ i, G i ω
      have h8 : ∏ i, G i ω = ENNReal.ofReal (Real.exp
          (10 * (∑ i ∈ Finset.range K, (Z i ω : ℝ)) / Qs β A N)) := by
        simp only [hGdef]
        rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum,
          ← Fin.sum_univ_eq_sum_range (fun i => (Z i ω : ℝ)), Finset.mul_sum, Finset.sum_div]
      rw [h8]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [le_div_iff₀ hQN]
      linarith
    calc μ {ω | x * Qs β A N < Y ω} ≤ μ (bad ∪ E) := measure_mono_ae hsub
      _ ≤ μ bad + μ E := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-t))
          + ENNReal.ofReal ((B * (2 + x)) ^ K * Real.exp (-(5 * x))) := add_le_add hbadμ hEμ
      _ = _ := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg hB2 (Real.exp_pos _).le), ht]
          congr 1; ring
  -- the two moments of `Y / Q_N`
  set W : LineEnv → ℝ := fun ω => Y ω / Qs β A N with hW
  have hWm : Measurable W := hYm.div_const _
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => div_nonneg (hY0 ω) hQN.le
  have hWexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * W ω)) ∂μ ≤ ENNReal.ofReal M0 := by
    have hp : ∀ k : ℕ, 1 ≤ k → μ {ω | (k : ℝ) < W ω} ≤ ENNReal.ofReal (q k) := by
      intro k hk
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      refine le_trans (measure_mono fun ω hω => ?_) (htail k hk')
      exact (lt_div_iff₀ hQN).1 hω
    refine (P1_Strong_tail μ W hWm 2 zero_le_two _ hp).trans ?_
    rw [hM0def, ENNReal.ofReal_add (Real.exp_pos _).le (tsum_nonneg hterm0),
      ENNReal.ofReal_tsum_of_nonneg hterm0 hsum]
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hWint : Integrable W μ := by
    refine Integrable.of_bound hWm.aestronglyMeasurable ((N : ℝ) / Qs β A N) ?_
    filter_upwards [hYN] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hW0 ω)]
    exact div_le_div_of_nonneg_right hω hQN.le
  have hEW : ∫ ω, W ω ∂μ ≤ M0 := by
    refine (ENNReal.ofReal_le_ofReal_iff hM0.le).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal hWint (ae_of_all _ hW0)]
    refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) hWexp
    have := Real.add_one_le_exp (2 * W ω)
    linarith [hW0 ω]
  have hYint : Integrable Y μ := by
    have h := hWint.mul_const (Qs β A N)
    refine h.congr (ae_of_all _ fun ω => ?_)
    exact div_mul_cancel₀ _ hQN.ne'
  have hEY : (∫ ω, Y ω ∂μ) / Qs β A N ≤ M0 := by
    rw [← integral_div]; exact hEW
  have hdiff : ∀ (g : LineEnv → ℝ) (h : ℝ), Integrable g μ → (∀ ω, |g ω - h| ≤ Y ω) →
      |(∫ ω, g ω ∂μ) - h| ≤ ∫ ω, Y ω ∂μ := by
    intro g h hg hgY
    have e1 : (∫ ω, g ω ∂μ) - h = ∫ ω, (g ω - h) ∂μ := by
      rw [integral_sub hg (integrable_const h)]; simp
    rw [e1, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hYint (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hgY ω)
  have hf1 : |fmean lam N - h1| ≤ ∫ ω, Y ω ∂μ :=
    hdiff _ _ (hFint N).1 fun ω => le_max_left _ _
  have hg1 : |gmean lam N - h2| ≤ ∫ ω, Y ω ∂μ :=
    hdiff _ _ (hFint N).2 fun ω => le_max_right _ _
  have herr : ∀ ω, errS lam ω 0 N 0 0 ≤ Y ω + ∫ ω, Y ω ∂μ := by
    intro ω
    have e1 : (residS 0 ω 0 N 0 0).1 = (respS 0 ω 0 N 0 0).1 := by simp [residS]
    have e2 : (residS 0 ω 0 N 0 0).2 = (respS 0 ω 0 N 0 0).2 := by simp [residS]
    simp only [errS, bigger, Prod.fst_sub, Prod.snd_sub, e1, e2]
    refine max_le ?_ ?_
    · refine (abs_sub_le _ h1 _).trans (add_le_add (le_max_left _ _) ?_)
      rw [abs_sub_comm]; exact hf1
    · refine (abs_sub_le _ h2 _).trans (add_le_add (le_max_right _ _) ?_)
      rw [abs_sub_comm]; exact hg1
  have hfin : ∀ ω, ENNReal.ofReal (Real.exp (errS lam ω 0 N 0 0 / (Qs β A N / 2)))
      ≤ ENNReal.ofReal (Real.exp (2 * M0)) * ENNReal.ofReal (Real.exp (2 * W ω)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h3 : errS lam ω 0 N 0 0 / (Qs β A N / 2)
        ≤ (Y ω + ∫ ω, Y ω ∂μ) / (Qs β A N / 2) :=
      div_le_div_of_nonneg_right (herr ω) (by linarith)
    have h4 : (Y ω + ∫ ω, Y ω ∂μ) / (Qs β A N / 2)
        = 2 * ((∫ ω, Y ω ∂μ) / Qs β A N) + 2 * W ω := by
      simp only [hW]; ring
    linarith
  unfold momS
  refine (lintegral_mono hfin).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul' le_rfl hWexp

end ArwHyper

#print axioms ArwHyper.P1_Strong_holds
