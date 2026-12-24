-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Growth of the pinned field on the lattice (eq:Flimit, l.337-350): dyadic chaining inside
cubes of side about `N`, Gaussian tails, a union bound over the cubes.
-/
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The kernel -/

private theorem S12_pinnedGrowthLattice_meas (χ : 𝓢(ℝ, ℝ)) (x : Z4) :
    Measurable fun t : ℝ => Klat χ t x := by
  have h : Measurable fun p : ℝ × E4 => Real.cos (inner ℝ (toE x) p.2) * Khat χ p.1 p.2 := by
    have hθ : Measurable fun p : ℝ × E4 => theta p.2 := by
      unfold theta lam
      exact Real.continuous_arccos.measurable.comp
        (Continuous.measurable (by fun_prop))
    have hsum : Measurable fun p : ℝ × E4 => ∑' j : ℤ, χ (p.1 * (theta p.2 + 2 * Real.pi * j)) :=
      Measurable.tsum fun j => χ.continuous.measurable.comp
        (measurable_fst.mul (hθ.add_const _))
    have hc : Measurable fun p : ℝ × E4 => Real.cos (inner ℝ (toE x) p.2) :=
      Continuous.measurable (by fun_prop)
    unfold Khat
    exact hc.mul (((measurable_const.mul (((measurable_fst.pow_const 4).div_const _).add
      ((measurable_fst.pow_const 2).div_const _)))).mul hsum)
  unfold Klat
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict torusBox)).measurable.const_mul _

/-! ### The variances of the increments -/

private theorem S12_pinnedGrowthLattice_cube_int {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (t ^ 3)⁻¹) (Set.Ioi a) ∧
      ∫ t in Set.Ioi a, (t ^ 3)⁻¹ = (a ^ 2)⁻¹ / 2 := by
  have e : Set.EqOn (fun t : ℝ => t ^ (-3 : ℝ)) (fun t => (t ^ 3)⁻¹) (Set.Ioi a) := by
    intro t ht
    have ht0 : 0 < t := ha.trans ht
    dsimp only
    rw [Real.rpow_neg ht0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨(integrableOn_Ioi_rpow_of_lt (by norm_num) ha).congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt (by norm_num) ha]
  rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]
  push_cast
  ring

/-- `I(x) = ∫_N^∞ (K_t(0) - K_t(x)) dt / t`: integrable, with its two bounds. -/
private theorem S12_pinnedGrowthLattice_I (χ : 𝓢(ℝ, ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (h6 : ∀ t : ℝ, 1 ≤ t → ∀ x : Z4, 0 ≤ Klat χ t 0 - Klat χ t x ∧
      Klat χ t 0 - Klat χ t x ≤ C * min 1 (‖toE x‖ ^ 2 / t ^ 2))
    (N : ℝ) (hN : 1 ≤ N) (x : Z4) :
    IntegrableOn (fun t => (Klat χ t 0 - Klat χ t x) / t) (Set.Ioi N) ∧
      (∫ t in Set.Ioi N, (Klat χ t 0 - Klat χ t x) / t) ≤ C * (‖toE x‖ / N) ^ 2 / 2 ∧
      (∫ t in Set.Ioi N, (Klat χ t 0 - Klat χ t x) / t) ≤
        C * (1 / 2 + Real.log (1 + ‖toE x‖ / N)) := by
  have hN0 : 0 < N := by linarith
  set ρ : ℝ := ‖toE x‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  set g : ℝ → ℝ := fun t => (Klat χ t 0 - Klat χ t x) / t with hg
  have hgm : Measurable g :=
    ((S12_pinnedGrowthLattice_meas χ 0).sub (S12_pinnedGrowthLattice_meas χ x)).div measurable_id
  have h0 : ∀ t, N < t → 0 ≤ g t := fun t ht =>
    div_nonneg (h6 t (hN.trans ht.le) x).1 (by linarith)
  have h1 : ∀ t, N < t → g t ≤ C * ρ ^ 2 * (t ^ 3)⁻¹ := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have h := (h6 t (hN.trans ht.le) x).2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
    refine (div_le_div_of_nonneg_right h ht0.le).trans (le_of_eq ?_)
    rw [← hρ]
    ring
  have h2 : ∀ t, N < t → g t ≤ C * t⁻¹ := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have h := (h6 t (hN.trans ht.le) x).2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)
    rw [mul_one] at h
    exact (div_le_div_of_nonneg_right h ht0.le).trans (le_of_eq (div_eq_mul_inv _ _))
  have htail : ∀ a, N ≤ a → IntegrableOn g (Set.Ioi a) ∧
      ∫ t in Set.Ioi a, g t ≤ C * ρ ^ 2 * ((a ^ 2)⁻¹ / 2) := by
    intro a ha
    have ha0 : 0 < a := by linarith
    obtain ⟨hi, he⟩ := S12_pinnedGrowthLattice_cube_int ha0
    have hib : IntegrableOn (fun t : ℝ => C * ρ ^ 2 * (t ^ 3)⁻¹) (Set.Ioi a) := hi.const_mul _
    have hig : IntegrableOn g (Set.Ioi a) := by
      refine hib.mono' hgm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htN : N < t := lt_of_le_of_lt ha ht
      rw [Real.norm_of_nonneg (h0 t htN)]
      exact h1 t htN
    refine ⟨hig, ?_⟩
    refine (setIntegral_mono_on hig hib measurableSet_Ioi fun t ht =>
      h1 t (lt_of_le_of_lt ha ht)).trans (le_of_eq ?_)
    rw [integral_const_mul, he]
  obtain ⟨hint, hsq⟩ := htail N le_rfl
  refine ⟨hint, hsq.trans (le_of_eq (by rw [div_pow]; ring)), ?_⟩
  set a : ℝ := max N ρ with ha
  have hNa : N ≤ a := le_max_left _ _
  have ha0 : 0 < a := lt_of_lt_of_le hN0 hNa
  obtain ⟨hia, hsa⟩ := htail a hNa
  have hsplit : ∫ t in Set.Ioi N, g t = (∫ t in Set.Ioc N a, g t) + ∫ t in Set.Ioi a, g t := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) hia, Set.Ioc_union_Ioi_eq_Ioi hNa]
  have hfirst : ∫ t in Set.Ioc N a, g t ≤ C * Real.log (a / N) := by
    have hinv : IntegrableOn (fun t : ℝ => C * t⁻¹) (Set.Ioc N a) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      exact continuousOn_const.mul (continuousOn_inv₀.mono fun t ht =>
        (lt_of_lt_of_le hN0 ht.1).ne')
    refine (setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self) hinv measurableSet_Ioc
      fun t ht => h2 t ht.1).trans (le_of_eq ?_)
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hNa,
      integral_inv_of_pos hN0 ha0]
  have hlog : Real.log (a / N) ≤ Real.log (1 + ρ / N) := by
    refine Real.log_le_log (div_pos ha0 hN0) ?_
    rw [div_le_iff₀ hN0, add_mul, one_mul, div_mul_cancel₀ _ hN0.ne']
    exact max_le (by linarith) (by linarith)
  have hsecond : ∫ t in Set.Ioi a, g t ≤ C * (1 / 2) := by
    refine hsa.trans ?_
    have h : ρ ^ 2 * (a ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos ha0 2)]
      exact pow_le_pow_left₀ hρ0 (le_max_right _ _) 2
    calc C * ρ ^ 2 * ((a ^ 2)⁻¹ / 2) = C * (ρ ^ 2 * (a ^ 2)⁻¹) / 2 := by ring
      _ ≤ C * 1 / 2 := by gcongr
      _ = C * (1 / 2) := by ring
  rw [hsplit, mul_add]
  have := mul_le_mul_of_nonneg_left hlog hC
  linarith

/-- The two variance bounds for the field. -/
private theorem S12_pinnedGrowthLattice_var (χ : 𝓢(ℝ, ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (h6 : ∀ t : ℝ, 1 ≤ t → ∀ x : Z4, 0 ≤ Klat χ t 0 - Klat χ t x ∧
      Klat χ t 0 - Klat χ t x ≤ C * min 1 (‖toE x‖ ^ 2 / t ^ 2))
    (N : ℝ) (hN : 1 ≤ N) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) (hL : IsLatticeInput χ N P h Fl) :
    (∀ x y : Z4, ∫ ω, (Fl x ω - Fl y ω) ^ 2 ∂P ≤ C * (‖toE (x - y)‖ / N) ^ 2) ∧
      ∀ x : Z4, ∫ ω, (Fl x ω - Fl 0 ω) ^ 2 ∂P ≤ C * (1 + 2 * Real.log (1 + ‖toE x‖ / N)) := by
  set I : Z4 → ℝ := fun x => ∫ t in Set.Ioi N, (Klat χ t 0 - Klat χ t x) / t with hI
  have hint := fun x => (S12_pinnedGrowthLattice_I χ C hC h6 N hN x).1
  have hcov : ∀ x y, covF χ N x y = I x + I y - I (x - y) := by
    intro x y
    simp only [hI, covF]
    have e : (fun t => (Klat χ t (x - y) - Klat χ t x - Klat χ t y + Klat χ t 0) / t) =
        fun t => ((Klat χ t 0 - Klat χ t x) / t + (Klat χ t 0 - Klat χ t y) / t) -
          (Klat χ t 0 - Klat χ t (x - y)) / t := by
      funext t
      ring
    have h1 : Integrable (fun t => (Klat χ t 0 - Klat χ t x) / t +
        (Klat χ t 0 - Klat χ t y) / t) (volume.restrict (Set.Ioi N)) := (hint x).add (hint y)
    rw [e, integral_sub h1 (hint (x - y)), integral_add (hint x) (hint y)]
  have hm : ∀ x, MemLp (Fl x) 2 P := fun x =>
    (hL.gaussian.hasGaussianLaw_eval (Sum.inr x)).memLp_two
  have hsq : ∀ x y : Z4, ∫ ω, (Fl x ω - Fl y ω) ^ 2 ∂P = 2 * I (x - y) := by
    intro x y
    have i1 : Integrable (fun ω => Fl x ω * Fl x ω) P := (hm x).integrable_mul (hm x)
    have i2 : Integrable (fun ω => Fl x ω * Fl y ω) P := (hm x).integrable_mul (hm y)
    have i3 : Integrable (fun ω => Fl y ω * Fl y ω) P := (hm y).integrable_mul (hm y)
    have e : (fun ω => (Fl x ω - Fl y ω) ^ 2) =
        fun ω => (Fl x ω * Fl x ω - 2 * (Fl x ω * Fl y ω)) + Fl y ω * Fl y ω := by
      funext ω
      ring
    have i4 : Integrable (fun ω => Fl x ω * Fl x ω - 2 * (Fl x ω * Fl y ω)) P :=
      i1.sub (i2.const_mul 2)
    rw [e, integral_add i4 i3, integral_sub i1 (i2.const_mul 2), integral_const_mul,
      hL.cov_F, hL.cov_F, hL.cov_F, hcov, hcov, hcov]
    have h0 : I 0 = 0 := by simp [hI]
    rw [sub_self, sub_self, h0]
    ring
  constructor
  · intro x y
    rw [hsq]
    have := (S12_pinnedGrowthLattice_I χ C hC h6 N hN (x - y)).2.1
    change I (x - y) ≤ _ at this
    linarith
  · intro x
    rw [hsq, sub_zero]
    have := (S12_pinnedGrowthLattice_I χ C hC h6 N hN x).2.2
    change I x ≤ _ at this
    linarith

/-! ### The Gaussian tail -/

private theorem S12_pinnedGrowthLattice_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : HasGaussianLaw Y P) (hm : ∫ ω, Y ω ∂P = 0)
    (v : ℝ) (hv0 : 0 < v) (hv : ∫ ω, Y ω ^ 2 ∂P ≤ v) (a : ℝ) (ha : 0 ≤ a) :
    P {ω | a < |Y ω|} ≤ ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * v))) := by
  have hYm : AEMeasurable Y P := hY.aemeasurable
  have hvar : Var[Y; P] ≤ v := by
    rw [variance_of_integral_eq_zero hYm hm]
    exact hv
  have hone : ∀ Z : Ω → ℝ, AEMeasurable Z P →
      (∀ s : ℝ, mgf Z P s = Real.exp (Var[Y; P] * s ^ 2 / 2)) →
      P.real {ω | a ≤ Z ω} ≤ Real.exp (-a ^ 2 / (2 * v)) := by
    intro Z hZ hmgf
    have hsub : HasSubgaussianMGF Z v.toNNReal P := by
      refine ⟨fun s => ?_, fun s => ?_⟩
      · by_contra hni
        have h0 := integral_undef hni
        have h1 := hmgf s
        rw [mgf, h0] at h1
        exact (Real.exp_pos _).ne h1
      · rw [hmgf, Real.coe_toNNReal _ hv0.le]
        exact Real.exp_le_exp.2 (by gcongr)
    have := hsub.measure_ge_le ha
    rwa [Real.coe_toNNReal _ hv0.le] at this
  have hlaw := hY.map_eq_gaussianReal
  rw [hm] at hlaw
  have hmgf : ∀ s : ℝ, mgf Y P s = Real.exp (Var[Y; P] * s ^ 2 / 2) := by
    intro s
    rw [mgf_gaussianReal ⟨hYm, hlaw⟩, Real.coe_toNNReal _ (variance_nonneg _ _), zero_mul, zero_add]
  have h1 := hone Y hYm hmgf
  have h2 := hone (fun ω => -Y ω) hYm.neg fun s => by
    have : mgf (fun ω => -Y ω) P s = mgf Y P (-s) := by
      simp only [mgf, mul_neg, neg_mul]
    rw [this, hmgf, neg_sq]
  have hsubset : {ω | a < |Y ω|} ⊆ {ω | a ≤ Y ω} ∪ {ω | a ≤ -Y ω} := by
    intro ω hω
    rcases lt_abs.1 (show a < |Y ω| from hω) with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  rw [← ofReal_measureReal (μ := P) (s := {ω | a < |Y ω|})]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono hsubset).trans
    ((measureReal_union_le _ _).trans ?_))
  linarith

/-! ### The chaining -/

private theorem S12_pinnedGrowthLattice_norm (v : Z4) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ i, |(v i : ℝ)| ≤ a) : ‖toE v‖ ≤ 2 * a := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  have h1 : ∀ i : Fin 4, ‖(toE v) i‖ ^ 2 ≤ a ^ 2 := by
    intro i
    have : ‖(toE v) i‖ ≤ a := by simpa [toE] using h i
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Deterministic chaining: bounds at the corner and on the dyadic edges of a cube of side
`2^M` bound the function on the cube. -/
private theorem S12_pinnedGrowthLattice_chain (f : Z4 → ℝ) (M : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (z w : Z4) (hw : ∀ i, 0 ≤ w i ∧ w i < 2 ^ M)
    (hbase : |f (fun i => 2 ^ M * z i)| ≤ a)
    (hedge : ∀ j ∈ Finset.Icc 1 M, ∀ k b : Z4, (∀ i, 0 ≤ k i ∧ k i < 2 ^ (j - 1)) →
      (∀ i, b i = 0 ∨ b i = 1) →
      |f (fun i => (2 ^ M * z i + 2 ^ (M - j + 1) * k i) + 2 ^ (M - j) * b i) -
        f (fun i => 2 ^ M * z i + 2 ^ (M - j + 1) * k i)| ≤ a * (Real.sqrt 2)⁻¹ ^ j) :
    |f (fun i => 2 ^ M * z i + w i)| ≤ 4 * a := by
  set r : ℝ := (Real.sqrt 2)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 3 / 4 := by
    have h : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    rw [hr]
    exact (inv_anti₀ (by norm_num) h).trans (le_of_eq (by norm_num))
  set p : ℕ → Z4 := fun n i => 2 ^ M * z i + 2 ^ (M - n) * (w i / 2 ^ (M - n)) with hp
  have key : ∀ n ≤ M, |f (p n)| ≤ a * (4 - 3 * r ^ n) := by
    intro n
    induction n with
    | zero =>
      intro _
      have e : p 0 = fun i => 2 ^ M * z i := by
        funext i
        simp only [hp, Nat.sub_zero]
        rw [Int.ediv_eq_zero_of_lt (hw i).1 (hw i).2, mul_zero, add_zero]
      rw [e, pow_zero]
      linarith
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      set k : Z4 := fun i => w i / 2 ^ (M - n) with hk
      set b : Z4 := fun i => w i / 2 ^ (M - (n + 1)) % 2 with hb
      have hpow : (2 : ℤ) ^ (M - n) = 2 ^ (M - (n + 1)) * 2 := by
        rw [← pow_succ]
        congr 1
        omega
      have hk' : ∀ i, 0 ≤ k i ∧ k i < 2 ^ (n + 1 - 1) := by
        intro i
        refine ⟨Int.ediv_nonneg (hw i).1 (by positivity), ?_⟩
        rw [hk]
        dsimp only
        rw [Int.ediv_lt_iff_lt_mul (by positivity), Nat.add_sub_cancel, ← pow_add,
          show n + (M - n) = M by omega]
        exact (hw i).2
      have hb' : ∀ i, b i = 0 ∨ b i = 1 := fun i => Int.emod_two_eq _
      have h2 := hedge (n + 1) (Finset.mem_Icc.2 ⟨by omega, hn⟩) k b hk' hb'
      have e1 : M - (n + 1) + 1 = M - n := by omega
      rw [e1] at h2
      have e2 : (fun i => 2 ^ M * z i + 2 ^ (M - n) * k i) = p n := rfl
      have e3 : (fun i => (2 ^ M * z i + 2 ^ (M - n) * k i) + 2 ^ (M - (n + 1)) * b i) =
          p (n + 1) := by
        funext i
        simp only [hp, hk, hb]
        have hq : w i / 2 ^ (M - n) = w i / 2 ^ (M - (n + 1)) / 2 := by
          rw [hpow, Int.ediv_ediv_of_nonneg (by positivity)]
        have := Int.mul_ediv_add_emod (w i / 2 ^ (M - (n + 1))) 2
        rw [hq, hpow]
        linear_combination (2 : ℤ) ^ (M - (n + 1)) * this
      rw [e2, e3] at h2
      have h3 := abs_sub_abs_le_abs_sub (f (p (n + 1))) (f (p n))
      have h4 : r ^ (n + 1) ≤ 3 / 4 * r ^ n := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hr1 (pow_nonneg hr0 _)
      have h5 := mul_le_mul_of_nonneg_left h4 ha
      nlinarith
  have h := key M le_rfl
  have e : p M = fun i => 2 ^ M * z i + w i := by
    funext i
    simp [hp]
  rw [e] at h
  refine h.trans ?_
  have := mul_nonneg ha (pow_nonneg hr0 M)
  nlinarith

/-! ### The sum over the cubes -/

private theorem S12_pinnedGrowthLattice_tsum_pi (g : ℤ → ℝ≥0∞) (n : ℕ) :
    ∑' z : Fin n → ℤ, ∏ i, g (z i) = (∑' m, g m) ^ n := by
  induction n with
  | zero => rw [pow_zero, tsum_eq_single (fun i => i.elim0) fun z hz =>
      (hz (Subsingleton.elim _ _)).elim, Fin.prod_univ_zero]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]
    rw [pow_succ']

private noncomputable def S12_pinnedGrowthLattice_wt (z : Z4) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 + ‖toE z‖) ^ 10)⁻¹)

private theorem S12_pinnedGrowthLattice_wt_sum :
    ∑' z : Z4, S12_pinnedGrowthLattice_wt z ≠ ⊤ := by
  set g : ℤ → ℝ≥0∞ := fun m => ENNReal.ofReal (((1 + |(m : ℝ)|) ^ 2)⁻¹) with hg
  have hgs : ∑' m, g m ≠ ⊤ := by
    have h1 : Summable fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ := by
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
      simpa using this
    have h2 : Summable fun m : ℤ => ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
      refine Summable.of_nat_of_neg (h1.congr fun n => ?_) (h1.congr fun n => ?_)
      · simp [add_comm]
      · simp [add_comm]
    exact h2.tsum_ofReal_ne_top
  have hle : ∀ z : Z4, S12_pinnedGrowthLattice_wt z ≤ ∏ i, g (z i) := by
    intro z
    have hco : ∀ i, |(z i : ℝ)| ≤ ‖toE z‖ := by
      intro i
      have := PiLp.norm_apply_le (toE z) i
      simpa [toE] using this
    have hprod : ∏ i, g (z i) = ENNReal.ofReal (∏ i, ((1 + |(z i : ℝ)|) ^ 2)⁻¹) :=
      (ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity).symm
    rw [hprod, S12_pinnedGrowthLattice_wt, Finset.prod_inv_distrib]
    refine ENNReal.ofReal_le_ofReal (inv_anti₀ (Finset.prod_pos fun i _ => by positivity) ?_)
    have h1 : ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ 2 ≤ ∏ _i : Fin 4, (2 + ‖toE z‖) ^ 2 :=
      Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
        pow_le_pow_left₀ (by positivity) (by linarith [hco i]) 2
    refine h1.trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith [norm_nonneg (toE z)]) (by norm_num)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [S12_pinnedGrowthLattice_tsum_pi g 4]
  exact ENNReal.pow_ne_top hgs

/-! ### The tail of the supremum -/

private theorem S12_pinnedGrowthLattice_exp (j : ℕ) :
    (16 : ℝ) ^ j * Real.exp (-(4 * j)) ≤ (1 / 2) ^ j := by
  have h : Real.exp (-(4 * j)) = (Real.exp (-4)) ^ j := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [h, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ j
  have h1 : (32 : ℝ) ≤ Real.exp 4 := by
    have h2 := Real.exp_one_gt_d9
    have h3 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    have h4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    exact le_trans (by norm_num) h4
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- The union bound: at level `u` the probability that the supremum of
`|F_N(x)| / log (2 + |x| / N)` exceeds `8 u` has a Gaussian tail. -/
private theorem S12_pinnedGrowthLattice_sup (χ : 𝓢(ℝ, ℝ)) (C : ℝ) (hC : 0 < C)
    (h6 : ∀ t : ℝ, 1 ≤ t → ∀ x : Z4, 0 ≤ Klat χ t 0 - Klat χ t x ∧
      Klat χ t 0 - Klat χ t x ≤ C * min 1 (‖toE x‖ ^ 2 / t ^ 2))
    (N : ℝ) (hN : 1 ≤ N) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) (hL : IsLatticeInput χ N P h Fl)
    (u : ℝ) (hu : 0 ≤ u) (hu' : 160 * C ≤ u ^ 2) :
    P {ω | ENNReal.ofReal (8 * u) <
        ⨆ x : Z4, ENNReal.ofReal (|Fl x ω| / Real.log (2 + ‖toE x‖ / N))} ≤
      ENNReal.ofReal (4 * Real.exp (-u ^ 2 / (40 * C))) *
        ∑' z : Z4, S12_pinnedGrowthLattice_wt z := by
  have hN0 : 0 < N := by linarith
  obtain ⟨hvar, hvar0⟩ := S12_pinnedGrowthLattice_var χ C hC.le h6 N hN Ω P h Fl hL
  have hfl : ⌊N⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by simpa using hN)
    omega
  set M : ℕ := Nat.log 2 ⌊N⌋₊ with hM
  have hM1 : (2 : ℝ) ^ M ≤ N := by
    have h1 : 2 ^ M ≤ ⌊N⌋₊ := Nat.pow_log_le_self 2 hfl
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le hN0.le)
  have hM2 : N < 2 * 2 ^ M := by
    have h1 : ⌊N⌋₊ + 1 ≤ 2 ^ (M + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have h2 : N < ((⌊N⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one N
    refine h2.trans_le ?_
    rw [← pow_succ']
    exact_mod_cast h1
  set ℓ : Z4 → ℝ := fun z => Real.log (2 + ‖toE z‖) with hℓ
  have hℓ0 : ∀ z, (69 / 100 : ℝ) ≤ ℓ z := by
    intro z
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ ℓ z :=
      Real.log_le_log two_pos (by linarith [norm_nonneg (toE z)])
    linarith
  have hwt : ∀ z, Real.exp (-(10 * ℓ z)) = ((2 + ‖toE z‖) ^ 10)⁻¹ := by
    intro z
    have h0 : (0 : ℝ) < 2 + ‖toE z‖ := by linarith [norm_nonneg (toE z)]
    simp only [hℓ]
    rw [Real.exp_neg, show (10 : ℝ) * ℓ z = ((10 : ℕ) : ℝ) * ℓ z by norm_num, Real.exp_nat_mul,
      Real.exp_log h0]
  set lam' : ℝ := u ^ 2 / C with hlam
  have hlam' : 160 ≤ lam' := by
    rw [hlam, le_div_iff₀ hC]
    exact hu'
  have hexp : -u ^ 2 / (40 * C) = -(lam' / 40) := by
    rw [hlam]
    ring
  set q : ℝ := Real.exp (-u ^ 2 / (40 * C)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  set cor : Z4 → Z4 := fun z i => 2 ^ M * z i with hcor
  set e0 : ℕ → Z4 → Z4 → Z4 := fun j z k i => 2 ^ M * z i + 2 ^ (M - j + 1) * k i with he0
  set e1 : ℕ → Z4 → Z4 → Z4 → Z4 := fun j z k b i => e0 j z k i + 2 ^ (M - j) * b i with he1
  set Ks : ℕ → Finset Z4 := fun j => Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) (2 ^ (j - 1))
    with hKs
  set Bs : Finset Z4 := Fintype.piFinset fun _ => ({0, 1} : Finset ℤ) with hBs
  set A : Z4 → Set Ω := fun z => {ω | u * ℓ z < |Fl (cor z) ω - Fl 0 ω|} with hA
  set E : ℕ → Z4 → Z4 → Z4 → Set Ω := fun j z k b =>
    {ω | u * ℓ z * (Real.sqrt 2)⁻¹ ^ j < |Fl (e1 j z k b) ω - Fl (e0 j z k) ω|} with hE
  set bad : Z4 → Set Ω := fun z => A z ∪ ⋃ j ∈ Finset.Icc 1 M, ⋃ k ∈ Ks j, ⋃ b ∈ Bs, E j z k b
    with hbad
  have htail : ∀ (x y : Z4) (v a : ℝ), 0 < v → ∫ ω, (Fl x ω - Fl y ω) ^ 2 ∂P ≤ v → 0 ≤ a →
      P {ω | a < |Fl x ω - Fl y ω|} ≤ ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * v))) := by
    intro x y v a hv0 hv ha
    refine S12_pinnedGrowthLattice_tail P (fun ω => Fl x ω - Fl y ω)
      (hL.gaussian.hasGaussianLaw_fun_sub (s := Sum.inr x) (t := Sum.inr y)) ?_ v hv0 hv a ha
    have hx : Integrable (Fl x) P :=
      ((hL.gaussian.hasGaussianLaw_eval (Sum.inr x)).memLp_two).integrable one_le_two
    have hy : Integrable (Fl y) P :=
      ((hL.gaussian.hasGaussianLaw_eval (Sum.inr y)).memLp_two).integrable one_le_two
    rw [integral_sub hx hy, hL.centred_F, hL.centred_F, sub_zero]
  have hsubset : {ω | ENNReal.ofReal (8 * u) <
      ⨆ x : Z4, ENNReal.ofReal (|Fl x ω| / Real.log (2 + ‖toE x‖ / N))} ⊆ ⋃ z, bad z := by
    intro ω hω
    by_contra hnot
    obtain ⟨x, hx⟩ := lt_iSup_iff.1 (show ENNReal.ofReal (8 * u) < _ from hω)
    set L : ℝ := Real.log (2 + ‖toE x‖ / N) with hL'
    have hxN : 0 ≤ ‖toE x‖ / N := div_nonneg (norm_nonneg _) hN0.le
    have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (by linarith)
    have hL0 : 0 < L := lt_of_lt_of_le (Real.log_pos one_lt_two) hL2
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith), lt_div_iff₀ hL0] at hx
    set z : Z4 := fun i => x i / 2 ^ M with hz
    set w : Z4 := fun i => x i % 2 ^ M with hw
    have hxzw : (fun i => 2 ^ M * z i + w i) = x :=
      funext fun i => Int.mul_ediv_add_emod (x i) _
    have hwr : ∀ i, 0 ≤ w i ∧ w i < 2 ^ M := fun i =>
      ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
    have hz' : ω ∉ bad z := fun h => hnot (Set.mem_iUnion.2 ⟨z, h⟩)
    have hℓz : 0 ≤ u * ℓ z := mul_nonneg hu (le_trans (by norm_num) (hℓ0 z))
    have hF0 : Fl 0 ω = 0 := hL.F_zero ω
    have hc := S12_pinnedGrowthLattice_chain (fun y => Fl y ω) M (u * ℓ z) hℓz z w hwr (by
      have : ω ∉ A z := fun h => hz' (Or.inl h)
      simp only [hA, Set.mem_ofPred_eq, not_lt, hF0, sub_zero] at this
      exact this) (by
      intro j hj k b hk hb
      have : ω ∉ E j z k b := by
        intro h
        refine hz' (Or.inr ?_)
        have hkm : k ∈ Ks j := Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 (hk i)
        have hbm : b ∈ Bs := Fintype.mem_piFinset.2 fun i => by
          rcases hb i with h | h <;> simp [h]
        exact Set.mem_iUnion₂.2 ⟨j, hj, Set.mem_iUnion₂.2 ⟨k, hkm, Set.mem_iUnion₂.2 ⟨b, hbm, h⟩⟩⟩
      simp only [hE, Set.mem_ofPred_eq, not_lt] at this
      exact this)
    rw [hxzw] at hc
    have hzn : ‖toE z‖ ≤ 2 * (‖toE x‖ / N) + 2 := by
      have h2M : (0 : ℝ) < 2 ^ M := by positivity
      have h1 : toE z = ((2 : ℝ) ^ M)⁻¹ • (toE x - toE w) := by
        ext i
        have e : (x i : ℝ) = 2 ^ M * (z i : ℝ) + (w i : ℝ) := by
          exact_mod_cast (congrFun hxzw i).symm
        simp only [toE, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [e, add_sub_cancel_right, inv_mul_cancel_left₀ h2M.ne']
      have h2 : ‖toE w‖ ≤ 2 * 2 ^ M := by
        refine S12_pinnedGrowthLattice_norm w _ h2M.le fun i => ?_
        have h3 : (0 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast (hwr i).1
        rw [abs_of_nonneg h3]
        exact_mod_cast (hwr i).2.le
      rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg h2M.le]
      have h3 := norm_sub_le (toE x) (toE w)
      have h4 : ‖toE x‖ / 2 ^ M ≤ 2 * (‖toE x‖ / N) := by
        rw [← mul_div_assoc, div_le_div_iff₀ h2M hN0]
        nlinarith [mul_le_mul_of_nonneg_left hM2.le (norm_nonneg (toE x))]
      calc (2 ^ M)⁻¹ * ‖toE x - toE w‖ ≤ (2 ^ M)⁻¹ * (‖toE x‖ + 2 * 2 ^ M) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ‖toE x‖ / 2 ^ M + 2 := by
            rw [mul_add, inv_mul_eq_div, mul_comm (2 : ℝ) (2 ^ M), inv_mul_cancel_left₀ h2M.ne']
        _ ≤ 2 * (‖toE x‖ / N) + 2 := by linarith
    have hℓL : ℓ z ≤ 2 * L := by
      have h1 : ℓ z ≤ Real.log (2 * (2 + ‖toE x‖ / N)) :=
        Real.log_le_log (by linarith [norm_nonneg (toE z)]) (by linarith)
      rw [Real.log_mul two_ne_zero (by positivity), ← hL'] at h1
      linarith
    have := mul_le_mul_of_nonneg_left hℓL hu
    linarith
  have hbase : ∀ z, P (A z) ≤ ENNReal.ofReal (2 * q) * S12_pinnedGrowthLattice_wt z := by
    intro z
    have hℓz := hℓ0 z
    have hv : ∫ ω, (Fl (cor z) ω - Fl 0 ω) ^ 2 ∂P ≤ 4 * C * ℓ z := by
      refine (hvar0 (cor z)).trans ?_
      have h1 : ‖toE (cor z)‖ / N ≤ ‖toE z‖ := by
        have e : toE (cor z) = (2 : ℝ) ^ M • toE z := by
          ext i
          simp [toE, hcor]
        rw [e, norm_smul, Real.norm_of_nonneg (by positivity), div_le_iff₀ hN0, mul_comm]
        exact mul_le_mul_of_nonneg_left hM1 (norm_nonneg _)
      have h2 : Real.log (1 + ‖toE (cor z)‖ / N) ≤ ℓ z :=
        Real.log_le_log (by positivity) (by linarith)
      have h3 := mul_le_mul_of_nonneg_left
        (show 1 + 2 * Real.log (1 + ‖toE (cor z)‖ / N) ≤ 4 * ℓ z by linarith) hC.le
      linarith
    have hℓp : 0 < ℓ z := by linarith
    refine (htail (cor z) 0 _ (u * ℓ z) (by positivity) hv
      (mul_nonneg hu hℓp.le)).trans ?_
    rw [S12_pinnedGrowthLattice_wt, ← ENNReal.ofReal_mul (by linarith), ← hwt z]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc (2 : ℝ), hq, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
    have e : -(u * ℓ z) ^ 2 / (2 * (4 * C * ℓ z)) = -(lam' * ℓ z / 8) := by
      rw [hlam]
      have h1 := hℓp.ne'
      have h2 := hC.ne'
      field_simp
      try ring
    rw [e, hexp]
    have h1 := mul_le_mul_of_nonneg_right hlam' hℓp.le
    have h2 := mul_le_mul_of_nonneg_left hℓz (show 0 ≤ lam' by linarith)
    linarith
  have hedge : ∀ j ∈ Finset.Icc 1 M, ∀ z : Z4, ∀ k : Z4, ∀ b ∈ Bs,
      P (E j z k b) ≤ ENNReal.ofReal (2 * q * Real.exp (-(4 * j))) *
        S12_pinnedGrowthLattice_wt z := by
    intro j hj z k b hb
    obtain ⟨hj1, hjM⟩ := Finset.mem_Icc.1 hj
    have hℓz := hℓ0 z
    have hℓp : 0 < ℓ z := by linarith
    have hv : ∫ ω, (Fl (e1 j z k b) ω - Fl (e0 j z k) ω) ^ 2 ∂P ≤ 4 * C / 4 ^ j := by
      refine (hvar _ _).trans ?_
      have h1 : ‖toE (e1 j z k b - e0 j z k)‖ ≤ 2 * 2 ^ (M - j) := by
        refine S12_pinnedGrowthLattice_norm _ _ (by positivity) fun i => ?_
        have h2 := Fintype.mem_piFinset.1 hb i
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        have e : (e1 j z k b - e0 j z k) i = 2 ^ (M - j) * b i := by
          simp only [he1, Pi.sub_apply, add_sub_cancel_left]
        rw [e]
        rcases h2 with h2 | h2 <;> simp [h2]
      have h3 : ‖toE (e1 j z k b - e0 j z k)‖ / N ≤ 2 / 2 ^ j := by
        rw [div_le_div_iff₀ hN0 (by positivity)]
        have h4 : (2 : ℝ) ^ (M - j) * 2 ^ j = 2 ^ M := by
          rw [← pow_add, Nat.sub_add_cancel hjM]
        have h5 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ j by positivity)
        rw [mul_assoc, h4] at h5
        linarith
      have h6' := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hN0.le) h3 2
      refine (mul_le_mul_of_nonneg_left h6' hC.le).trans (le_of_eq ?_)
      have h4 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h4]
      ring
    refine (htail _ _ _ (u * ℓ z * (Real.sqrt 2)⁻¹ ^ j) (by positivity) hv
      (mul_nonneg (mul_nonneg hu hℓp.le) (by positivity))).trans ?_
    rw [S12_pinnedGrowthLattice_wt, ← ENNReal.ofReal_mul (by positivity), ← hwt z]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc 2 q, mul_assoc 2, mul_assoc, hq, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
    have hsq : ((Real.sqrt 2)⁻¹ ^ j) ^ 2 = (2 ^ j)⁻¹ := by
      rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt two_pos.le, inv_pow]
    have e : -(u * (ℓ z * (Real.sqrt 2)⁻¹ ^ j)) ^ 2 / (2 * (4 * C / 4 ^ j)) =
        -(lam' * ℓ z ^ 2 * 2 ^ j / 8) := by
      rw [← mul_assoc u]
      have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by
        rw [← mul_pow]
        norm_num
      rw [mul_pow, hsq, h4, hlam]
      have h1 : (2 : ℝ) ^ j ≠ 0 := by positivity
      have h2 := hC.ne'
      field_simp
      try ring
    rw [e, hexp]
    have h2j : (j : ℝ) + 1 ≤ 2 ^ j := by
      have : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
      exact_mod_cast this
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hlam0 : 0 ≤ lam' := by linarith
    have hA1 : lam' * ℓ z * (69 / 100) ≤ lam' * ℓ z ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hℓz (mul_nonneg hlam0 hℓp.le)
    have hA2 : lam' * ℓ z * (69 / 100) * (j + 1) ≤ lam' * ℓ z ^ 2 * 2 ^ j :=
      mul_le_mul hA1 h2j (by positivity) (by positivity)
    have hB : 160 * (69 / 100) ≤ lam' * ℓ z := mul_le_mul hlam' hℓz (by norm_num) hlam0
    have hB1 : 160 * (69 / 100) * (j : ℝ) ≤ lam' * ℓ z * j :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    have hB2 : lam' * (69 / 100) ≤ lam' * ℓ z * j := by
      calc lam' * (69 / 100) ≤ lam' * ℓ z := mul_le_mul_of_nonneg_left hℓz hlam0
        _ = lam' * ℓ z * 1 := (mul_one _).symm
        _ ≤ lam' * ℓ z * j := mul_le_mul_of_nonneg_left hj' (mul_nonneg hlam0 hℓp.le)
    have hB3 : 160 * ℓ z ≤ lam' * ℓ z := mul_le_mul_of_nonneg_right hlam' hℓp.le
    nlinarith
  have hcube : ∀ z, P (bad z) ≤ ENNReal.ofReal (4 * q) * S12_pinnedGrowthLattice_wt z := by
    intro z
    have hlevel : ∀ j ∈ Finset.Icc 1 M, P (⋃ k ∈ Ks j, ⋃ b ∈ Bs, E j z k b) ≤
        ENNReal.ofReal (2 * q * (1 / 2) ^ j) * S12_pinnedGrowthLattice_wt z := by
      intro j hj
      obtain ⟨hj1, _⟩ := Finset.mem_Icc.1 hj
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => (measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun b hb => hedge j hj z k b hb)).trans ?_
      have hcard : (Ks j).card * Bs.card = 16 ^ j := by
        have h0 : ((2 : ℤ) ^ (j - 1)).toNat = 2 ^ (j - 1) := by
          rw [show (2 : ℤ) ^ (j - 1) = ((2 ^ (j - 1) : ℕ) : ℤ) by norm_num, Int.toNat_natCast]
        have h1 : (Ks j).card = (2 ^ (j - 1)) ^ 4 := by
          simp only [hKs, Fintype.card_piFinset, Int.card_Ico, sub_zero, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, h0]
        have h2 : Bs.card = 2 ^ 4 := by
          simp [hBs, Fintype.card_piFinset]
        rw [h1, h2, ← mul_pow, ← pow_succ, Nat.sub_add_cancel hj1, ← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
        ← Nat.cast_mul, hcard, ← mul_assoc, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have h := mul_le_mul_of_nonneg_left (S12_pinnedGrowthLattice_exp j)
        (show 0 ≤ 2 * q by positivity)
      push_cast
      linarith
    have hgeo : ∑ j ∈ Finset.Icc 1 M, (1 / 2 : ℝ) ^ j ≤ 1 := by
      have h : ∀ n, ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ j = 1 - (1 / 2) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
          ring
      rw [h]
      have : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
      linarith
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add (hbase z) ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum hlevel))).trans ?_
    rw [← Finset.sum_mul, ← add_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity),
      ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun j _ => by positivity),
      ← Finset.mul_sum]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have := mul_le_mul_of_nonneg_left hgeo (show 0 ≤ 2 * q by positivity)
    linarith
  refine (measure_mono hsubset).trans ((measure_iUnion_le _).trans ?_)
  refine (ENNReal.tsum_le_tsum hcube).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_left]

/-! ### The theorem -/

private theorem S12_pinnedGrowthLattice_pow_le (p : ℕ) (hp : 1 ≤ p) (w : ℝ≥0∞) :
    w ^ p ≤ ∑' k : ℕ, if ENNReal.ofReal (8 * k) < w then ENNReal.ofReal ((8 * (k + 1)) ^ p)
      else 0 := by
  rcases eq_or_ne w ⊤ with h | h
  · have h1 : ∀ k : ℕ, (1 : ℝ≥0∞) ≤ (if ENNReal.ofReal (8 * k) < w then
        ENNReal.ofReal ((8 * (k + 1)) ^ p) else 0) := by
      intro k
      rw [ite_eq_left (by rw [h]; exact ENNReal.ofReal_lt_top), ENNReal.one_le_ofReal]
      exact one_le_pow₀ (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    have h2 := ENNReal.tsum_le_tsum h1
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at h2
    rw [top_le_iff.1 h2]
    exact le_top
  · obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ w = ENNReal.ofReal x :=
      ⟨w.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal h).symm⟩
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0, ENNReal.ofReal_zero, zero_pow (by omega)]
      exact zero_le
    have hn : 1 ≤ ⌈x / 8⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    set k : ℕ := ⌈x / 8⌉₊ - 1 with hk
    have hk1 : (k : ℝ) = ⌈x / 8⌉₊ - 1 := by
      rw [hk, Nat.cast_sub hn, Nat.cast_one]
    have h1 : 8 * (k : ℝ) < x := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x / 8 by positivity)
      linarith
    have h2 : x ≤ 8 * ((k : ℝ) + 1) := by
      have := Nat.le_ceil (x / 8)
      linarith
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [ite_eq_left ((ENNReal.ofReal_lt_ofReal_iff h0).2 h1), ← ENNReal.ofReal_pow hx]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx h2 p)

theorem S12_pinnedGrowthLattice_holds (h1 : S06_scalebounds) : S12_pinnedGrowthLattice := by
  intro χ hχ
  obtain ⟨C0, h0⟩ := h1 χ hχ
  set C : ℝ := max C0 1 with hCdef
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h6 : ∀ t : ℝ, 1 ≤ t → ∀ x : Z4, 0 ≤ Klat χ t 0 - Klat χ t x ∧
      Klat χ t 0 - Klat χ t x ≤ C * min 1 (‖toE x‖ ^ 2 / t ^ 2) := by
    intro t ht x
    have h := (h0 t ht).2 x
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_min zero_le_one (by positivity)))⟩
  set S : ℝ≥0∞ := ∑' z : Z4, S12_pinnedGrowthLattice_wt z with hS
  have hSt : S ≠ ⊤ := S12_pinnedGrowthLattice_wt_sum
  set k0 : ℕ := ⌈Real.sqrt (160 * C)⌉₊ with hk0
  set r : ℝ := 1 / (40 * C) with hr
  have hr0 : 0 < r := by positivity
  set q : ℕ → ℝ≥0∞ := fun k => if k < k0 then 1
    else ENNReal.ofReal (4 * Real.exp (-r * k)) * S with hq
  set T : ℕ → ℝ≥0∞ := fun p => ∑' k : ℕ, ENNReal.ofReal ((8 * (k + 1)) ^ p) * q k with hT
  have hTt : ∀ p, T p ≠ ⊤ := by
    intro p
    have hs : Summable fun k : ℕ => (8 * ((k : ℝ) + 1)) ^ p * Real.exp (-r * k) := by
      have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul p hr0)
      refine (h.mul_left (8 ^ p * Real.exp r)).congr fun k => ?_
      have e : Real.exp (-r * k) = Real.exp r * Real.exp (-r * ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]
        push_cast
        ring_nf
      rw [e, mul_pow]
      push_cast
      ring
    have hle : ∀ k : ℕ, ENNReal.ofReal ((8 * (k + 1)) ^ p) * q k ≤
        (if k ∈ Finset.range k0 then ENNReal.ofReal ((8 * (k + 1)) ^ p) else 0) +
          ENNReal.ofReal ((8 * ((k : ℝ) + 1)) ^ p * Real.exp (-r * k)) *
            (ENNReal.ofReal 4 * S) := by
      intro k
      simp only [hq, Finset.mem_range]
      split_ifs
      · rw [mul_one]
        exact le_self_add
      · rw [zero_add, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num),
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ (8 * ((k : ℝ) + 1)) ^ p by positivity)]
        exact le_of_eq (by ring)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top hs.tsum_ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt)⟩
    rw [tsum_eq_sum (s := Finset.range k0) fun k hk => ite_eq_right hk]
    exact ENNReal.sum_ne_top.2 fun k _ => by
      split_ifs
      all_goals exact ENNReal.ofReal_ne_top
  refine ⟨fun p => (T p).toReal, ?_⟩
  intro N hN Ω _ P _ h Fl hL
  have hN0 : 0 < N := by linarith
  set W : Ω → ℝ≥0∞ := fun ω =>
    ⨆ x : Z4, ENNReal.ofReal (|Fl x ω| / Real.log (2 + ‖toE x‖ / N)) with hW
  have hWm : Measurable W := Measurable.iSup fun x =>
    ((hL.measurable_F x).abs.div_const _).ennreal_ofReal
  have htail : ∀ k : ℕ, P {ω | ENNReal.ofReal (8 * k) < W ω} ≤ q k := by
    intro k
    simp only [hq]
    split_ifs with hk
    · exact prob_le_one
    · have hk' : Real.sqrt (160 * C) ≤ k :=
        (Nat.le_ceil _).trans (by exact_mod_cast not_lt.1 hk)
      have hk2 : 160 * C ≤ (k : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk' 2
        rwa [Real.sq_sqrt (by positivity)] at this
      refine (S12_pinnedGrowthLattice_sup χ C hC h6 N hN Ω P h Fl hL k (Nat.cast_nonneg k)
        hk2).trans ?_
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))) le_rfl
      have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
      have e1 : -(k : ℝ) ^ 2 / (40 * C) = -(r * (k : ℝ) ^ 2) := by
        rw [hr]
        ring
      rw [e1, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hkk hr0.le)
  have hmom : ∀ p : ℕ, 1 ≤ p → ∫⁻ ω, W ω ^ p ∂P ≤ T p := by
    intro p hp
    have hset : ∀ k : ℕ, MeasurableSet {ω | ENNReal.ofReal (8 * k) < W ω} := fun k =>
      measurableSet_lt measurable_const hWm
    set g : ℕ → Ω → ℝ≥0∞ := fun k => {ω | ENNReal.ofReal (8 * k) < W ω}.indicator
      fun _ => ENNReal.ofReal ((8 * (k + 1)) ^ p) with hg
    have hle : ∀ ω, W ω ^ p ≤ ∑' k, g k ω := by
      intro ω
      refine (S12_pinnedGrowthLattice_pow_le p hp (W ω)).trans (le_of_eq (tsum_congr fun k => ?_))
      simp only [hg]
      by_cases h : ENNReal.ofReal (8 * k) < W ω
      · rw [ite_eq_left h, Set.indicator_of_mem (s := {ω | ENNReal.ofReal (8 * k) < W ω}) h]
      · rw [ite_eq_right h, Set.indicator_of_notMem (s := {ω | ENNReal.ofReal (8 * k) < W ω}) h]
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_tsum fun k => (measurable_const.indicator (hset k)).aemeasurable]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [lintegral_indicator_const (hset k)]
    exact mul_le_mul' le_rfl (htail k)
  have hfin : ∀ᵐ ω ∂P, W ω < ⊤ := by
    refine ae_lt_top hWm ?_
    exact ne_top_of_le_ne_top (hTt 1) (by simpa using hmom 1 le_rfl)
  refine ⟨fun ω => (W ω).toReal, ?_, ?_⟩
  · filter_upwards [hfin] with ω hω x
    have hL0 : 0 < Real.log (2 + ‖toE x‖ / N) := by
      have : 0 ≤ ‖toE x‖ / N := div_nonneg (norm_nonneg _) hN0.le
      exact Real.log_pos (by linarith)
    have h2 : ENNReal.ofReal (|Fl x ω| / Real.log (2 + ‖toE x‖ / N)) ≤ W ω :=
      le_iSup (fun x : Z4 => ENNReal.ofReal (|Fl x ω| / Real.log (2 + ‖toE x‖ / N))) x
    rw [ENNReal.ofReal_le_iff_le_toReal hω.ne, div_le_iff₀ hL0] at h2
    exact h2
  · intro p hp
    have hcm : Measurable fun ω => (W ω).toReal := hWm.ennreal_toReal
    have hpow : ∀ ω, ENNReal.ofReal (|(W ω).toReal| ^ p) ≤ W ω ^ p := by
      intro ω
      rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      exact pow_le_pow_left' ENNReal.ofReal_toReal_le p
    have hle : ∫⁻ ω, ENNReal.ofReal (|(W ω).toReal| ^ p) ∂P ≤ T p :=
      (lintegral_mono hpow).trans (hmom p hp)
    have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    constructor
    · change eLpNorm (fun ω => (W ω).toReal) (p : ℝ≥0∞) P < ∞
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 (ENNReal.natCast_ne_top p)]
      refine lt_of_le_of_lt ((lintegral_mono fun ω => ?_).trans hle) (lt_top_iff_ne_top.2 (hTt p))
      exact le_of_eq (by rw [ENNReal.toReal_natCast, ENNReal.rpow_natCast,
        Real.enorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg _)])
      exact hcm.aestronglyMeasurable
    · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω =>
          pow_nonneg (abs_nonneg _) _)
        (hcm.abs.pow_const p).aestronglyMeasurable]
      exact ENNReal.toReal_mono (hTt p) hle

end D4
