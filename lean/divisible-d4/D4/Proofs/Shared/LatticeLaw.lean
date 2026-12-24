-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Elementary facts on the lattice field `h` of `IsLatticeInput`, used by several
proofs: `V(t) ≥ 0`, the barrier events are measurable, and the law of `h` is
invariant under translations of the lattice (l.267-272: the covariance depends
on `x - y` only).
-/
import D4.Objects
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

theorem LatticeLaw_Vsc_nonneg {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) (t : ℝ) : 0 ≤ Vsc χ t := by
  have hm : ∀ j : ℕ, 0 ≤ moment χ j := fun j => by
    refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
    exact mul_nonneg (pow_nonneg (le_of_lt hs) _) (hχ.nonneg s)
  have h0 : toE (0 : Z4) = 0 := by
    ext i
    simp [toE]
  unfold Vsc
  refine setIntegral_nonneg measurableSet_Ioc fun q hq => div_nonneg ?_ hq.1.le
  unfold Klat
  refine mul_nonneg (inv_nonneg.2 (by positivity)) (integral_nonneg fun ξ => ?_)
  show 0 ≤ Real.cos (inner ℝ (toE (0 : Z4)) ξ) * Khat χ q ξ
  rw [h0, inner_zero_left, Real.cos_zero, one_mul]
  unfold Khat
  refine mul_nonneg (mul_nonneg (by positivity) (add_nonneg ?_ ?_))
    (tsum_nonneg fun j => hχ.nonneg _)
  · exact div_nonneg (by positivity) (hm 4)
  · exact div_nonneg (by positivity) (mul_nonneg (by norm_num) (hm 2))

/-- At `s = n` the barrier is at height `m`. -/
theorem LatticeLaw_slope_mul (n : ℝ) : slope n * n = mlat n := by
  by_cases hn : n = 0
  · simp [hn, mlat]
  · unfold slope
    field_simp

omit [MeasurableSpace Ω] in
theorem LatticeLaw_below_iff {n b : ℝ} (hn : 0 ≤ n) (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (x : Z4)
    (hc : Continuous fun s => h s x ω) :
    Below n b h ω x ↔
      ∀ q : ℚ, h (max 0 (min (q : ℝ) n)) x ω - slope n * max 0 (min (q : ℝ) n) ≤ b := by
  constructor
  · intro H q
    exact H _ ⟨le_max_left _ _, max_le hn (min_le_right _ _)⟩
  · intro H s hs
    have hcl : Continuous fun t : ℝ => max 0 (min t n) := by fun_prop
    have hset : IsClosed {t : ℝ | h (max 0 (min t n)) x ω - slope n * max 0 (min t n) ≤ b} :=
      isClosed_le ((hc.comp hcl).sub (continuous_const.mul hcl)) continuous_const
    have := Rat.denseRange_cast.induction_on
      (p := fun t : ℝ => h (max 0 (min t n)) x ω - slope n * max 0 (min t n) ≤ b) s hset H
    rwa [min_eq_left hs.2, max_eq_right hs.1] at this

theorem LatticeLaw_measurableSet_below {n b : ℝ} (hn : 0 ≤ n) {h : ℝ → Z4 → Ω → ℝ}
    (hm : ∀ s x, Measurable (h s x)) (hc : ∀ x ω, Continuous fun s => h s x ω) (x : Z4) :
    MeasurableSet {ω | Below n b h ω x} := by
  have : {ω | Below n b h ω x}
      = ⋂ q : ℚ, {ω | h (max 0 (min (q : ℝ) n)) x ω - slope n * max 0 (min (q : ℝ) n) ≤ b} := by
    ext ω
    rw [Set.mem_iInter]
    exact LatticeLaw_below_iff hn h ω x (hc x ω)
  rw [this]
  exact MeasurableSet.iInter fun q =>
    measurableSet_le ((hm _ _).sub measurable_const) measurable_const

theorem LatticeLaw_measurableSet_ev {n b L : ℝ} (hn : 0 ≤ n) {h : ℝ → Z4 → Ω → ℝ}
    (hm : ∀ s x, Measurable (h s x)) (hc : ∀ x ω, Continuous fun s => h s x ω) (x : Z4) :
    MeasurableSet {ω | Ev n b L h ω x} :=
  (LatticeLaw_measurableSet_below hn hm hc x).inter
    (measurableSet_le measurable_const (hm n x))

theorem LatticeLaw_measurable_payoff {n b : ℝ} (hn : 0 ≤ n) {h : ℝ → Z4 → Ω → ℝ}
    (hm : ∀ s x, Measurable (h s x)) (hc : ∀ x ω, Continuous fun s => h s x ω) (x : Z4)
    {d : Ω → ℝ} (hd : Measurable d) : Measurable fun ω => payoff n b (d ω) h ω x := by
  classical
  unfold payoff
  exact Measurable.ite (LatticeLaw_measurableSet_below hn hm hc x)
    ((((hm n x).sub measurable_const).add hd).max measurable_const) measurable_const

/-- The law of the whole field `h` is invariant under lattice translations. -/
theorem LatticeLaw_identDistrib {χ : ℝ → ℝ} {N : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ} (hL : IsLatticeInput χ N P h Fl)
    (hn : 0 ≤ Vsc χ N) (v : Z4) :
    IdentDistrib (fun ω (k : ℝ × Z4) => h k.1 (k.2 + v) ω)
      (fun ω (k : ℝ × Z4) => h k.1 k.2 ω) P P := by
  have hm : ∀ w : Z4, Measurable fun ω (k : ℝ × Z4) => h k.1 (k.2 + w) ω := fun w =>
    Measurable.of_eval fun k => hL.measurable_h _ _
  have hg : ∀ w : Z4, IsGaussianProcess (fun (k : ℝ × Z4) ω => h k.1 (k.2 + w) ω) P := fun w =>
    hL.gaussian.comp_right (fun k : ℝ × Z4 => (Sum.inl (k.1, k.2 + w) : (ℝ × Z4) ⊕ Z4))
  have hmem : ∀ (s : ℝ) (x : Z4), MemLp (h s x) 2 P := fun s x =>
    (hL.gaussian.hasGaussianLaw_eval (Sum.inl (s, x))).memLp_two
  have hcov : ∀ (s s' : ℝ) (x y : Z4), ∫ ω, h s x ω * h s' y ω ∂P
      = covH χ N (max 0 (min s (Vsc χ N))) (max 0 (min s' (Vsc χ N))) x y := by
    intro s s' x y
    rw [← hL.cov_h _ ⟨le_max_left _ _, max_le hn (min_le_right _ _)⟩ _
      ⟨le_max_left _ _, max_le hn (min_le_right _ _)⟩]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show h s x ω * h s' y ω = h (max 0 (min s (Vsc χ N))) x ω * h (max 0 (min s' (Vsc χ N))) y ω
    rw [← hL.clamp s x ω, ← hL.clamp s' y ω]
  have key : ∀ (w : Z4) (I : Finset (ℝ × Z4)) (L : StrongDual ℝ (I → ℝ)) (c : I → ℝ),
      (∀ y : I → ℝ, L y = ∑ k, y k * c k) →
      (∫ ω, L (I.restrict (fun k : ℝ × Z4 => h k.1 (k.2 + w) ω)) ∂P = 0) ∧
      (∫ ω, (L (I.restrict (fun k : ℝ × Z4 => h k.1 (k.2 + w) ω))) ^ 2 ∂P
        = ∑ k : I, ∑ l : I, c k * c l * covH χ N (max 0 (min k.1.1 (Vsc χ N)))
            (max 0 (min l.1.1 (Vsc χ N))) k.1.2 l.1.2) := by
    intro w I L c hLc
    have hval : ∀ ω, L (I.restrict (fun k : ℝ × Z4 => h k.1 (k.2 + w) ω))
        = ∑ k : I, h k.1.1 (k.1.2 + w) ω * c k := fun ω => hLc _
    constructor
    · simp only [hval]
      rw [integral_finsetSum _ fun k _ => ((hmem _ _).integrable one_le_two).mul_const _]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [integral_mul_const, hL.centred_h, zero_mul]
    · have hsq : ∀ ω, (L (I.restrict (fun k : ℝ × Z4 => h k.1 (k.2 + w) ω))) ^ 2
          = ∑ k : I, ∑ l : I,
            c k * c l * (h k.1.1 (k.1.2 + w) ω * h l.1.1 (l.1.2 + w) ω) := by
        intro ω
        rw [hval, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      have hint : ∀ k l : I, Integrable (fun ω =>
          c k * c l * (h k.1.1 (k.1.2 + w) ω * h l.1.1 (l.1.2 + w) ω)) P := fun k l =>
        ((hmem _ _).integrable_mul (hmem _ _)).const_mul _
      simp only [hsq]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => hint k l]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul, hcov]
      congr 1
      unfold covH
      rw [add_sub_add_right_eq_sub]
  have hm0 : Measurable fun ω (k : ℝ × Z4) => h k.1 k.2 ω :=
    Measurable.of_eval fun k => hL.measurable_h _ _
  have h0 : (fun ω (k : ℝ × Z4) => h k.1 k.2 ω) = fun ω (k : ℝ × Z4) => h k.1 (k.2 + 0) ω := by
    simp only [add_zero]
  rw [h0]
  refine (identDistrib_iff_forall_finset_identDistrib (hm v).aemeasurable
    (hm 0).aemeasurable).2 fun I => ?_
  have hmI : ∀ w : Z4, Measurable fun ω => I.restrict (fun k : ℝ × Z4 => h k.1 (k.2 + w) ω) :=
    fun w => (Finset.measurable_restrict _).comp (hm w)
  refine ⟨(hmI v).aemeasurable, (hmI 0).aemeasurable, ?_⟩
  have hG : ∀ w : Z4, IsGaussian
      (P.map fun ω => I.restrict (fun k : ℝ × Z4 => h k.1 (k.2 + w) ω)) :=
    fun w => ((hg w).hasGaussianLaw I).isGaussian_map
  have := hG v
  have := hG 0
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set c : I → ℝ := fun k => L (Pi.single k 1) with hc
  have hLc : ∀ y : I → ℝ, L y = ∑ k, y k * c k := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (Pi.single k (y k) : I → ℝ) = y k • Pi.single k 1 := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  have hmean : ∀ w : Z4,
      ∫ z, L z ∂(P.map fun ω => I.restrict (fun k : ℝ × Z4 => h k.1 (k.2 + w) ω)) = 0 := by
    intro w
    rw [integral_map (hmI w).aemeasurable L.continuous.aestronglyMeasurable]
    exact (key w I L c hLc).1
  have hvar : ∀ w : Z4,
      variance L (P.map fun ω => I.restrict (fun k : ℝ × Z4 => h k.1 (k.2 + w) ω))
        = ∑ k : I, ∑ l : I, c k * c l * covH χ N (max 0 (min k.1.1 (Vsc χ N)))
            (max 0 (min l.1.1 (Vsc χ N))) k.1.2 l.1.2 := by
    intro w
    rw [variance_map L.continuous.aemeasurable (hmI w).aemeasurable,
      variance_of_integral_eq_zero (L.continuous.measurable.comp (hmI w)).aemeasurable
        (key w I L c hLc).1]
    exact (key w I L c hLc).2
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    IsGaussian.map_eq_gaussianReal L, IsGaussian.map_eq_gaussianReal L, hmean, hmean, hvar, hvar]

/-- `P(E_x ∩ E_y) = P(E_0 ∩ E_{y-x})`. -/
theorem LatticeLaw_prob_pair {χ : ℝ → ℝ} {N : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ} (hL : IsLatticeInput χ N P h Fl)
    (hn : 0 ≤ Vsc χ N) (b L : ℝ) (x y : Z4) :
    P {ω | Ev (Vsc χ N) b L h ω x ∧ Ev (Vsc χ N) b L h ω y}
      = P {ω | Ev (Vsc χ N) b L h ω 0 ∧ Ev (Vsc χ N) b L h ω (y - x)} := by
  set n := Vsc χ N with hn'
  let G : (ℝ × Z4 → ℝ) → Z4 → Prop := fun z w =>
    (∀ q : ℚ, z (max 0 (min (q : ℝ) n), w) - slope n * max 0 (min (q : ℝ) n) ≤ b) ∧
      mlat n - L ≤ z (n, w)
  have hG : ∀ w, MeasurableSet {z | G z w} := by
    intro w
    refine MeasurableSet.inter ?_ (measurableSet_le measurable_const (measurable_pi_apply _))
    have : {z : ℝ × Z4 → ℝ |
          ∀ q : ℚ, z (max 0 (min (q : ℝ) n), w) - slope n * max 0 (min (q : ℝ) n) ≤ b}
        = ⋂ q : ℚ, {z : ℝ × Z4 → ℝ |
            z (max 0 (min (q : ℝ) n), w) - slope n * max 0 (min (q : ℝ) n) ≤ b} := by
      ext z
      rw [Set.mem_iInter]
      exact Iff.rfl
    show MeasurableSet {z : ℝ × Z4 → ℝ |
      ∀ q : ℚ, z (max 0 (min (q : ℝ) n), w) - slope n * max 0 (min (q : ℝ) n) ≤ b}
    rw [this]
    exact MeasurableSet.iInter fun q =>
      measurableSet_le ((measurable_pi_apply _).sub measurable_const) measurable_const
  have hEv : ∀ (ω : Ω) (w : Z4), Ev n b L h ω w ↔ G (fun k => h k.1 k.2 ω) w := by
    intro ω w
    exact and_congr (LatticeLaw_below_iff hn h ω w (hL.continuous w ω)) Iff.rfl
  have hEv' : ∀ (ω : Ω) (w : Z4),
      Ev n b L h ω (w + x) ↔ G (fun k => h k.1 (k.2 + x) ω) w := by
    intro ω w
    exact and_congr (LatticeLaw_below_iff hn h ω (w + x) (hL.continuous _ ω)) Iff.rfl
  have h1 : {ω | Ev n b L h ω x ∧ Ev n b L h ω y}
      = (fun ω (k : ℝ × Z4) => h k.1 (k.2 + x) ω) ⁻¹' {z | G z 0 ∧ G z (y - x)} := by
    ext ω
    have e1 := hEv' ω 0
    have e2 := hEv' ω (y - x)
    rw [zero_add] at e1
    rw [sub_add_cancel] at e2
    exact and_congr e1 e2
  have h2 : {ω | Ev n b L h ω 0 ∧ Ev n b L h ω (y - x)}
      = (fun ω (k : ℝ × Z4) => h k.1 k.2 ω) ⁻¹' {z | G z 0 ∧ G z (y - x)} := by
    ext ω
    exact and_congr (hEv ω 0) (hEv ω (y - x))
  rw [h1, h2]
  exact (LatticeLaw_identDistrib hL hn x).measure_mem_eq ((hG 0).inter (hG (y - x)))

end D4
