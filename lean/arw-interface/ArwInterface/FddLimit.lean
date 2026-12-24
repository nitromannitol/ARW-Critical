/-
Convergence of the finite dimensional distributions of `(S_n, B_n)`: at the nodes every linear
combination is a sum of independent bounded variables, one for each addition and each sign.
-/
import ArwInterface.SpatialModel
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology unitInterval RealInnerProductSpace

namespace ArwInterface

open Process

/-! ### The node left of a point -/

private noncomputable def node (n : ℕ) (x : I) : ℕ := ⌊((n : ℝ) + 1) * x⌋₊

private lemma abs_node_sub (n : ℕ) (x : I) : |((min (node n x) n : ℕ) : ℝ) - n * x| ≤ 2 := by
  have h0 := x.2.1
  have h1 := x.2.2
  have hk1 : (node n x : ℝ) ≤ ((n : ℝ) + 1) * x := Nat.floor_le (mul_nonneg (by positivity) h0)
  have hk2 : ((n : ℝ) + 1) * x < node n x + 1 := Nat.lt_floor_add_one _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnx : (n : ℝ) * x ≤ n := mul_le_of_le_one_right hn h1
  rw [abs_le]
  rcases le_total (node n x) n with h | h
  · rw [min_eq_left h]
    constructor <;> nlinarith
  · rw [min_eq_right h]
    have : (n : ℝ) ≤ node n x := by exact_mod_cast h
    constructor <;> nlinarith

private lemma tendsto_node_div (x : I) :
    Tendsto (fun n : ℕ => ((min (node n x) n : ℕ) : ℝ) / n) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, div_sub' hn0.ne', abs_div, abs_of_pos hn0]
  exact div_le_div_of_nonneg_right (abs_node_sub n x) hn0.le

/-! ### Sums -/

private lemma sum_fin_succ (F : ℕ → ℝ) (n : ℕ) :
    ∑ j : Fin n, F (j + 1) = ∑ j ∈ Finset.Icc 1 n, F j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_Icc_succ_top (by omega)]
    simp [← ih]

private lemma sum_Icc_min (g : ℕ → ℝ) (k n : ℕ) :
    ∑ j ∈ Finset.Icc 1 (min k n), g j = ∑ j ∈ Finset.Icc 1 n, if j ≤ k then g j else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

private lemma sum_indicator_Icc (k n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (if j ≤ k then (1 : ℝ) else 0) = (min k n : ℕ) := by
  rw [← sum_Icc_min, Finset.sum_const, Nat.card_Icc]
  simp

private lemma sum_mul_sub (N n : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * ((n : ℝ) + 1 - j)
      = ((n : ℝ) + 1) * N * (N + 1) / 2 - (N : ℝ) * (N + 1) * (2 * N + 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-! ### The limit of one combination -/

private noncomputable def cube (y : ℝ) : ℝ := y ^ 2 / 2 - y ^ 3 / 3

private lemma cube_mono {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) : cube y ≤ cube z := by
  have h : 0 ≤ (y + z) / 2 - (y ^ 2 + y * z + z ^ 2) / 3 := by
    have h1 : y ^ 2 ≤ y := by nlinarith
    have h2 : z ^ 2 ≤ z := by nlinarith
    have h3 : y * z ≤ y := mul_le_of_le_one_right hy hz
    nlinarith
  have e : cube z - cube y = (z - y) * ((y + z) / 2 - (y ^ 2 + y * z + z ^ 2) / 3) := by
    unfold cube
    ring
  have := mul_nonneg (sub_nonneg.2 hyz) h
  linarith

private lemma clock_min (x y : I) :
    ((min (clock x) (clock y) : ℝ≥0) : ℝ) = cube (min (x : ℝ) y) := by
  have hc : ∀ z : I, ((clock z : ℝ≥0) : ℝ) = cube z := by
    intro z
    refine Real.coe_toNNReal _ ?_
    have h := cube_mono le_rfl z.2.1 z.2.2
    have e : cube 0 = 0 := by simp [cube]
    rw [e] at h
    exact h
  rw [NNReal.coe_min, hc, hc]
  rcases le_total (x : ℝ) y with h | h
  · rw [min_eq_left h, min_eq_left (cube_mono x.2.1 h y.2.2)]
  · rw [min_eq_right h, min_eq_right (cube_mono y.2.1 h x.2.2)]

private lemma hasLaw_comb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {κ : Type*} [Fintype κ] (c : κ → ℝ)
    (s : κ → ℝ≥0) :
    0 ≤ (∑ k, ∑ k', c k * c k' * ((min (s k) (s k') : ℝ≥0) : ℝ)) ∧
      HasLaw (fun ω => ∑ k, c k * W (s k) ω)
        (gaussianReal 0 (∑ k, ∑ k', c k * c k' * ((min (s k) (s k') : ℝ≥0) : ℝ)).toNNReal) P := by
  classical
  set J : Finset ℝ≥0 := Finset.univ.image s with hJ
  have hmem : ∀ k, s k ∈ J := fun k => Finset.mem_image_of_mem s (Finset.mem_univ k)
  set L : (J → ℝ) →L[ℝ] ℝ := ∑ k, c k • ContinuousLinearMap.proj ⟨s k, hmem k⟩ with hL
  have hg : HasGaussianLaw (fun ω => ∑ k, c k * W (s k) ω) P := by
    have h := (hW.isGaussianProcess.hasGaussianLaw J).map_fun L
    have e : (fun ω => L (J.restrict (W · ω))) = fun ω => ∑ k, c k * W (s k) ω := by
      funext ω
      simp [hL, Finset.restrict]
    rwa [e] at h
  have h2 : ∀ k, MemLp (fun ω => c k * W (s k) ω) 2 P := fun k =>
    ((hW.hasLaw_eval (s k)).hasGaussianLaw.memLp_two).const_mul (c k)
  have hmean : ∫ ω, (∑ k, c k * W (s k) ω) ∂P = 0 := by
    rw [integral_finsetSum _ fun k _ => (hW.integrable_eval (s k)).const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_const_mul, hW.integral_eval, mul_zero]
  have hvar : Var[fun ω => ∑ k, c k * W (s k) ω; P]
      = ∑ k, ∑ k', c k * c k' * ((min (s k) (s k') : ℝ≥0) : ℝ) := by
    rw [variance_fun_sum h2]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hW.covariance_fun_eval]
    ring
  refine ⟨hvar ▸ variance_nonneg _ _, hg.aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, hmean, hvar]

/-- The law of a combination of `G` and the bridge. -/
private lemma law_limit (D : Driver) {r : ℕ} (x : Fin r → I) (a b : Fin r → ℝ) :
    D.P.map (fun ω => (∑ l, a l * D.gPath ω (x l)) + ∑ l, b l * D.bPath ω (x l))
      = gaussianReal 0 ((∑ l, ∑ l', a l * a l' * cube (min (x l : ℝ) (x l')))
        + ∑ l, ∑ l', b l * b l' * (min (x l : ℝ) (x l') - x l * x l')).toNNReal := by
  set c : Fin r ⊕ Unit → ℝ := Sum.elim b fun _ => -∑ l, b l * x l with hc
  set s : Fin r ⊕ Unit → ℝ≥0 := Sum.elim (fun l => (x l : ℝ).toNNReal) fun _ => 1 with hs
  obtain ⟨n1, l1⟩ := hasLaw_comb D.brownian₁.toIsPreBrownianReal a fun l => clock (x l)
  obtain ⟨n2, l2⟩ := hasLaw_comb D.brownian₂.toIsPreBrownianReal c s
  have q1 : (∑ l, ∑ l', a l * a l' * ((min (clock (x l)) (clock (x l')) : ℝ≥0) : ℝ))
      = ∑ l, ∑ l', a l * a l' * cube (min (x l : ℝ) (x l')) := by
    simp_rw [clock_min]
  have q2 : (∑ k, ∑ k', c k * c k' * ((min (s k) (s k') : ℝ≥0) : ℝ))
      = ∑ l, ∑ l', b l * b l' * (min (x l : ℝ) (x l') - x l * x l') := by
    have hx0 : ∀ l, (0 : ℝ) ≤ x l := fun l => (x l).2.1
    have hx1 : ∀ l, (x l : ℝ) ≤ 1 := fun l => (x l).2.2
    set S := ∑ l, b l * x l with hS
    have e1 : ∀ l l', ((min (x l : ℝ).toNNReal (x l' : ℝ).toNNReal : ℝ≥0) : ℝ)
        = min (x l : ℝ) (x l') := fun l l' => by
      rw [NNReal.coe_min, Real.coe_toNNReal _ (hx0 l), Real.coe_toNNReal _ (hx0 l')]
    have e2 : ∀ l, ((min (x l : ℝ).toNNReal 1 : ℝ≥0) : ℝ) = x l := fun l => by
      rw [NNReal.coe_min, Real.coe_toNNReal _ (hx0 l), NNReal.coe_one, min_eq_left (hx1 l)]
    have e3 : ∀ l, ((min 1 (x l : ℝ).toNNReal : ℝ≥0) : ℝ) = x l := fun l => by
      rw [min_comm, e2]
    have t1 : ∑ l, b l * (-S) * (x l : ℝ) = -S ^ 2 := by
      have : ∀ l, b l * (-S) * (x l : ℝ) = (b l * x l) * (-S) := fun l => by ring
      simp_rw [this]
      rw [← Finset.sum_mul, ← hS]
      ring
    have t2 : ∑ l, (-S) * b l * (x l : ℝ) = -S ^ 2 := by
      rw [← t1]
      exact Finset.sum_congr rfl fun l _ => by ring
    have t3 : ∑ l, ∑ l', b l * b l' * ((x l : ℝ) * x l') = S ^ 2 := by
      rw [sq, hS, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
    simp only [Fintype.sum_sum_type, hc, hs, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, min_self, NNReal.coe_one, e1, e2, e3, mul_one]
    rw [Finset.sum_add_distrib, t1, t2]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [t3]
    ring
  rw [q1] at n1 l1
  rw [q2] at n2 l2
  have hind : IndepFun (fun ω => ∑ l, a l * D.W₁ (clock (x l)) ω)
      (fun ω => ∑ k, c k * D.W₂ (s k) ω) D.P :=
    D.indep.comp (φ := fun w : ℝ≥0 → ℝ => ∑ l, a l * w (clock (x l)))
      (ψ := fun w : ℝ≥0 → ℝ => ∑ k, c k * w (s k)) (by fun_prop) (by fun_prop)
  have h := gaussianReal_add_gaussianReal_of_indepFun hind l1 l2
  rw [add_zero, ← Real.toNNReal_add n1 n2] at h
  rw [← h]
  congr 1
  funext ω
  have e : ∑ k, c k * D.W₂ (s k) ω = ∑ l, b l * D.bPath ω (x l) := by
    have eb : ∀ l, D.bPath ω (x l) = D.W₂ (x l : ℝ).toNNReal ω - x l * D.W₂ 1 ω := fun _ => rfl
    simp only [eb, Fintype.sum_sum_type, hc, hs, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul]
    rw [← sub_eq_add_neg]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [Pi.add_apply, e]
  rfl

/-! ### The variables -/

private lemma integral_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) (n : ℕ)
    (hr : ∀ᵐ ω ∂P, X ω ∈ Finset.Icc 1 n)
    (hu : ∀ j ∈ Finset.Icc 1 n, P {ω | X ω = j} = (n : ℝ≥0∞)⁻¹) (h : ℕ → ℝ) :
    ∫ ω, h (X ω) ∂P = (∑ j ∈ Finset.Icc 1 n, h j) / n := by
  have hm : ∀ j, MeasurableSet {ω | X ω = j} := fun j => hX (measurableSet_singleton j)
  have e : (fun ω => h (X ω)) =ᵐ[P]
      fun ω => ∑ j ∈ Finset.Icc 1 n, {ω | X ω = j}.indicator (fun _ => h j) ω := by
    filter_upwards [hr] with ω hω
    have h0 : ∀ j ∈ Finset.Icc 1 n, j ≠ X ω →
        {ω' | X ω' = j}.indicator (fun _ => h j) ω = 0 := fun j _ hj =>
      Set.indicator_of_notMem (show ω ∉ {ω' | X ω' = j} from fun c => hj c.symm) _
    rw [Finset.sum_eq_single_of_mem (X ω) hω h0]
    exact (Set.indicator_of_mem (show ω ∈ {ω' | X ω' = X ω} from rfl) (fun _ => h (X ω))).symm
  rw [integral_congr_ae e, integral_finsetSum _ fun j _ => (integrable_const (h j)).indicator (hm j),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_indicator_const _ (hm j), measureReal_def, hu j hj, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, inv_mul_eq_div]

private lemma integral_sign {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Ω → ℤ} (hs : Measurable s)
    (hr : ∀ᵐ ω ∂P, s ω = 1 ∨ s ω = -1) (h1 : P {ω | s ω = 1} = 2⁻¹)
    (h2 : P {ω | s ω = -1} = 2⁻¹) : ∫ ω, (s ω : ℝ) ∂P = 0 := by
  have hm : ∀ j : ℤ, MeasurableSet {ω | s ω = j} := fun j => hs (measurableSet_singleton j)
  have e : (fun ω => (s ω : ℝ)) =ᵐ[P] fun ω => {ω | s ω = 1}.indicator (fun _ => (1 : ℝ)) ω
      + {ω | s ω = -1}.indicator (fun _ => (-1 : ℝ)) ω := by
    filter_upwards [hr] with ω hω
    rcases hω with h | h <;> simp [h]
  rw [integral_congr_ae e, integral_add ((integrable_const _).indicator (hm 1))
    ((integrable_const _).indicator (hm (-1))), integral_indicator_const _ (hm 1),
    integral_indicator_const _ (hm (-1)), measureReal_def, measureReal_def, h1, h2]
  simp

/-- The combination of the signs at the site `j`. -/
private noncomputable def alpha {r : ℕ} (x : Fin r → I) (a : Fin r → ℝ) (n j : ℕ) : ℝ :=
  ∑ l, a l * if j ≤ node n (x l) then 1 else 0

/-- The contribution of an addition at `y`. -/
private noncomputable def fadd {r : ℕ} (x : Fin r → I) (b : Fin r → ℝ) (n : ℕ) (y : ℤ) : ℝ :=
  ∑ l, b l * ((if y ≤ (node n (x l) : ℤ) then 1 else 0) - (min (node n (x l)) n : ℕ) / (n : ℝ))

private noncomputable def gsum {r : ℕ} (x : Fin r → I) (a b : Fin r → ℝ) (n : ℕ) :
    Indep n → ℤ → ℝ
  | .inl _ => fun y => fadd x b n y / Real.sqrt n
  | .inr q => fun y => alpha x a n (q.1 + 1) * y / (n : ℝ) ^ ((3 : ℝ) / 2)

private lemma measurable_indepVar {Φ : Process} (hΦ : Basic Φ) (n : ℕ) (k : Indep n) :
    Measurable (indepVar Φ n k) := by
  rcases k with i | q
  · exact (measurable_from_top (f := fun z : ℕ => (z : ℤ))).comp ((hΦ n).2.1 i).2.1
  · exact (hΦ n).2.2.1 _ _

private lemma sum_alpha_sq {r : ℕ} (x : Fin r → I) (a : Fin r → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * ((n : ℝ) + 1 - j) * alpha x a n j ^ 2
      = ∑ l, ∑ l', a l * a l' *
        ∑ j ∈ Finset.Icc 1 (min (min (node n (x l)) n) (min (node n (x l')) n)),
          (j : ℝ) * ((n : ℝ) + 1 - j) := by
  have e : ∀ l l', ∑ j ∈ Finset.Icc 1 (min (min (node n (x l)) n) (min (node n (x l')) n)),
      (j : ℝ) * ((n : ℝ) + 1 - j)
      = ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * ((n : ℝ) + 1 - j) *
        ((if j ≤ node n (x l) then 1 else 0) * (if j ≤ node n (x l') then 1 else 0)) := by
    intro l l'
    have em : min (min (node n (x l)) n) (min (node n (x l')) n)
        = min (min (node n (x l)) (node n (x l'))) n := by omega
    rw [em, sum_Icc_min]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : j ≤ node n (x l) <;> by_cases h2 : j ≤ node n (x l') <;> simp [h1, h2]
  simp_rw [e, Finset.mul_sum]
  symm
  rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [alpha, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l' _ => by ring

private lemma sum_fadd_sq {r : ℕ} (x : Fin r → I) (b : Fin r → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Icc 1 n, fadd x b n j ^ 2) / n
      = ∑ l, ∑ l', b l * b l' *
        (min ((min (node n (x l)) n : ℕ) / (n : ℝ)) ((min (node n (x l')) n : ℕ) / (n : ℝ))
          - (min (node n (x l)) n : ℕ) / (n : ℝ) * ((min (node n (x l')) n : ℕ) / (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set p : Fin r → ℝ := fun l => (min (node n (x l)) n : ℕ) / (n : ℝ) with hp
  have key : ∀ l l', ∑ j ∈ Finset.Icc 1 n,
      ((if j ≤ node n (x l) then (1 : ℝ) else 0) - p l) *
        ((if j ≤ node n (x l') then 1 else 0) - p l')
      = n * (min (p l) (p l') - p l * p l') := by
    intro l l'
    have h1 : ∑ j ∈ Finset.Icc 1 n, (if j ≤ node n (x l) then (1 : ℝ) else 0)
        * (if j ≤ node n (x l') then 1 else 0) = n * min (p l) (p l') := by
      have e : ∀ j, (if j ≤ node n (x l) then (1 : ℝ) else 0)
          * (if j ≤ node n (x l') then 1 else 0)
          = if j ≤ min (node n (x l)) (node n (x l')) then 1 else 0 := fun j => by
        by_cases h1 : j ≤ node n (x l) <;> by_cases h2 : j ≤ node n (x l') <;> simp [h1, h2]
      simp_rw [e]
      rw [sum_indicator_Icc, hp]
      simp only
      rw [min_div_div_right (Nat.cast_nonneg n), mul_div_cancel₀ _ hn0, ← Nat.cast_min]
      congr 1
      omega
    have h2 : ∀ l, ∑ j ∈ Finset.Icc 1 n, (if j ≤ node n (x l) then (1 : ℝ) else 0) = n * p l := by
      intro l
      rw [sum_indicator_Icc, hp]
      simp only
      rw [mul_div_cancel₀ _ hn0]
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, h2, h2]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  have e : ∀ j : ℕ, fadd x b n j ^ 2 = ∑ l, ∑ l', b l * b l' *
      (((if j ≤ node n (x l) then (1 : ℝ) else 0) - p l) *
        ((if j ≤ node n (x l') then 1 else 0) - p l')) := by
    intro j
    rw [fadd, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    simp only [Nat.cast_le, hp]
    ring
  simp_rw [e]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [← Finset.mul_sum, key, mul_div_assoc, mul_div_cancel_left₀ _ hn0]

/-- The central limit theorem for one linear combination of the node values. -/
private lemma clt_comb (clt : BoundedCLT) (Φ : Process) [∀ n, IsProbabilityMeasure (Φ.P n)]
    (hΦ : Basic Φ) (hI : Independence Φ) {r : ℕ} (x : Fin r → I) (a b : Fin r → ℝ) :
    let V := (∑ l, ∑ l', a l * a l' * cube (min (x l : ℝ) (x l')))
      + ∑ l, ∑ l', b l * b l' * (min (x l : ℝ) (x l') - x l * x l')
    TendstoInDistribution (fun n ω => ∑ k, gsum x a b n k (indepVar Φ n k ω)) atTop id Φ.P
      (gaussianReal 0 V.toNNReal) := by
  intro V
  set Z : ∀ n, Indep n → Φ.Ω n → ℝ := fun n k ω => gsum x a b n k (indepVar Φ n k ω) with hZ
  set C := (∑ l, |a l|) + 2 * ∑ l, |b l| with hC
  have hZm : ∀ n k, Measurable (Z n k) := fun n k =>
    (measurable_from_top (f := gsum x a b n k)).comp (measurable_indepVar hΦ n k)
  have hZi : ∀ n, iIndepFun (Z n) (Φ.P n) := fun n =>
    (hI n).1.comp (gsum x a b n) fun _ => measurable_from_top
  -- the additions and the signs
  have hX : ∀ n (i : Fin n), ∀ᵐ ω ∂Φ.P n, Φ.X n i ω ∈ Finset.Icc 1 n := by
    intro n i
    filter_upwards [(hΦ n).2.2.2] with ω hω
    exact hω.2.2.1 i i.2
  have hsig : ∀ n (q : Σ j : Fin n, Fin (mNat n (j + 1))),
      ∀ᵐ ω ∂Φ.P n, Φ.sig n (q.1 + 1) q.2 ω = 1 ∨ Φ.sig n (q.1 + 1) q.2 ω = -1 := by
    intro n q
    filter_upwards [(hΦ n).2.2.2] with ω hω
    exact hω.2.2.2 _ (Finset.mem_Icc.2 ⟨by omega, q.1.2⟩) _
  have hadd : ∀ n (i : Fin n) (h : ℤ → ℝ),
      ∫ ω, h (Φ.X n i ω) ∂Φ.P n = (∑ j ∈ Finset.Icc 1 n, h j) / n := fun n i h =>
    integral_of_uniform ((hΦ n).2.1 i).2.1 n (hX n i) (fun j hj => (hI n).2.1 i i.2 j hj)
      fun m => h m
  have hmean : ∀ n k, ∫ ω, Z n k ω ∂Φ.P n = 0 := by
    intro n k
    rcases k with i | q
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h => by
        subst h
        exact i.elim0
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      change ∫ ω, fadd x b n (Φ.X n i ω) / Real.sqrt n ∂Φ.P n = 0
      have h0 : ∑ j ∈ Finset.Icc 1 n, fadd x b n j = 0 := by
        unfold fadd
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        simp only [Nat.cast_le, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [sum_indicator_Icc, mul_div_cancel₀ _ hn0, sub_self, mul_zero]
      rw [integral_div, hadd n i (fadd x b n), h0, zero_div, zero_div]
    · change ∫ ω, alpha x a n (q.1 + 1) * (Φ.sig n (q.1 + 1) q.2 ω : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)
        ∂Φ.P n = 0
      have hj : (q.1 : ℕ) + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, q.1.2⟩
      have hp := (hI n).2.2 _ hj q.2 q.2.2
      rw [integral_div, integral_const_mul,
        integral_sign ((hΦ n).2.2.1 _ _) (hsig n q) hp.1 hp.2, mul_zero, zero_div]
  have hbound : ∀ n k, ∀ᵐ ω ∂Φ.P n, |Z n k ω| ≤ C / Real.sqrt n := by
    intro n k
    have hA : (0 : ℝ) ≤ ∑ l, |a l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hB : (0 : ℝ) ≤ ∑ l, |b l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases k with i | q
    · refine Eventually.of_forall fun ω => ?_
      change |fadd x b n (Φ.X n i ω) / Real.sqrt n| ≤ C / Real.sqrt n
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have h : |fadd x b n (Φ.X n i ω)| ≤ 2 * ∑ l, |b l| := by
        unfold fadd
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul, mul_comm 2]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h0 : (0 : ℝ) ≤ (min (node n (x l)) n : ℕ) / (n : ℝ) := by positivity
        have h1 : ((min (node n (x l)) n : ℕ) : ℝ) / n ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast min_le_right _ _) (Nat.cast_nonneg n)
        rw [abs_le]
        split_ifs <;> constructor <;> linarith
      linarith
    · filter_upwards [hsig n q] with ω hω
      change |alpha x a n (q.1 + 1) * (Φ.sig n (q.1 + 1) q.2 ω : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)|
        ≤ C / Real.sqrt n
      have hn : 1 ≤ n := by
        have := q.1.2
        omega
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hs : |(Φ.sig n (q.1 + 1) q.2 ω : ℝ)| = 1 := by
        rcases hω with h | h <;> simp [h]
      have hα : |alpha x a n (q.1 + 1)| ≤ C := by
        have h : |alpha x a n (q.1 + 1)| ≤ ∑ l, |a l| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [abs_mul]
          refine mul_le_of_le_one_right (abs_nonneg _) ?_
          split_ifs <;> simp
        linarith
      have hr : Real.sqrt n ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
      rw [abs_div, abs_mul, hs, mul_one, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      exact div_le_div₀ (by linarith) hα hsq hr
  have hb0 : Tendsto (fun n : ℕ => C / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  -- the variance
  set p : Fin r → ℕ → ℝ := fun l n => (min (node n (x l)) n : ℕ) / (n : ℝ) with hp
  set T : ℕ → ℝ := fun n =>
    (∑ l, ∑ l', a l * a l' *
      ((1 + 1 / (n : ℝ)) * min (p l n) (p l' n) * (min (p l n) (p l' n) + 1 / n) / 2
        - min (p l n) (p l' n) * (min (p l n) (p l' n) + 1 / n)
          * (2 * min (p l n) (p l' n) + 1 / n) / 6))
    + ∑ l, ∑ l', b l * b l' * (min (p l n) (p l' n) - p l n * p l' n) with hT
  have hsum : ∀ n, 1 ≤ n → ∑ k, ∫ ω, Z n k ω ^ 2 ∂Φ.P n = T n := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h32 : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_natCast]
      norm_num
    have hinl : ∀ i : Fin n, ∫ ω, Z n (.inl i) ω ^ 2 ∂Φ.P n
        = (∑ j ∈ Finset.Icc 1 n, fadd x b n j ^ 2) / n / n := by
      intro i
      change ∫ ω, (fadd x b n (Φ.X n i ω) / Real.sqrt n) ^ 2 ∂Φ.P n = _
      simp_rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [integral_div, hadd n i fun y => fadd x b n y ^ 2]
    have hinr : ∀ q : Σ j : Fin n, Fin (mNat n (j + 1)), ∫ ω, Z n (.inr q) ω ^ 2 ∂Φ.P n
        = alpha x a n (q.1 + 1) ^ 2 / (n : ℝ) ^ 3 := by
      intro q
      have e : (fun ω => Z n (.inr q) ω ^ 2) =ᵐ[Φ.P n]
          fun _ => alpha x a n (q.1 + 1) ^ 2 / (n : ℝ) ^ 3 := by
        filter_upwards [hsig n q] with ω hω
        change (alpha x a n (q.1 + 1) * (Φ.sig n (q.1 + 1) q.2 ω : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2
          = _
        have hs : (Φ.sig n (q.1 + 1) q.2 ω : ℝ) ^ 2 = 1 := by
          rcases hω with h | h <;> simp [h]
        rw [div_pow, mul_pow, hs, mul_one, h32]
      rw [integral_congr_ae e, integral_const, probReal_univ, one_smul]
    have hsigns : ∑ q : Σ j : Fin n, Fin (mNat n (j + 1)), alpha x a n (q.1 + 1) ^ 2 / (n : ℝ) ^ 3
        = (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * ((n : ℝ) + 1 - j) * alpha x a n j ^ 2) / (n : ℝ) ^ 3 := by
      rw [Fintype.sum_sigma, Finset.sum_div, ← sum_fin_succ]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm : (mNat n (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((j + 1 : ℕ) : ℝ)) := by
        have hle : (j : ℕ) + 1 ≤ n + 1 := by
          have := j.2
          omega
        rw [mNat, Nat.cast_mul, Nat.cast_sub hle]
        push_cast
        ring
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm,
        mul_div_assoc]
    rw [Fintype.sum_sum_type]
    simp only [hinl, hinr]
    rw [hsigns, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn0, sum_fadd_sq x b hn, sum_alpha_sq, add_comm, hT]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [sum_mul_sub, mul_div_assoc]
    congr 1
    have em : min (p l n) (p l' n)
        = (min (min (node n (x l)) n) (min (node n (x l')) n) : ℕ) / (n : ℝ) := by
      rw [hp, Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]
    rw [em]
    field_simp
  have hTlim : Tendsto T atTop (𝓝 V) := by
    have hpl : ∀ l, Tendsto (p l) atTop (𝓝 (x l : ℝ)) := fun l => tendsto_node_div (x l)
    have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have hm : ∀ l l', Tendsto (fun n => min (p l n) (p l' n)) atTop (𝓝 (min (x l : ℝ) (x l'))) :=
      fun l l' => (hpl l).min (hpl l')
    refine Tendsto.add (tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun l' _ => ?_)
      (tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun l' _ =>
        ((hm l l').sub ((hpl l).mul (hpl l'))).const_mul _)
    refine Tendsto.const_mul _ ?_
    have h := ((((h1.const_add 1).mul (hm l l')).mul ((hm l l').add h1)).div_const 2).sub
      ((((hm l l').mul ((hm l l').add h1)).mul (((hm l l').const_mul 2).add h1)).div_const 6)
    have e : (1 + 0) * min (x l : ℝ) (x l') * (min (x l : ℝ) (x l') + 0) / 2
        - min (x l : ℝ) (x l') * (min (x l : ℝ) (x l') + 0) * (2 * min (x l : ℝ) (x l') + 0) / 6
        = cube (min (x l : ℝ) (x l')) := by
      unfold cube
      ring
    rwa [e] at h
  have hlim : Tendsto (fun n => ∑ k, ∫ ω, Z n k ω ^ 2 ∂Φ.P n) atTop (𝓝 V) := by
    refine hTlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hsum n hn).symm
  have hV : 0 ≤ V := ge_of_tendsto' hlim fun n =>
    Finset.sum_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _
  refine clt Φ.Ω Φ.P Indep Z (fun n => C / Real.sqrt n) V.toNNReal hZm hZi hmean hbound hb0 ?_
  rw [Real.coe_toNNReal _ hV]
  exact hlim

/-- The combination of the node values is the sum of the independent variables. -/
private lemma comb_eq {Φ : Process} {r : ℕ} (x : Fin r → I) (a b : Fin r → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (ω : Φ.Ω n) (hX : ∀ i < n, Φ.X n i ω ∈ Finset.Icc 1 n) :
    (∑ l, sStar Φ n (node n (x l)) ω * a l) + ∑ l, bNode Φ n (node n (x l)) ω * b l
      = ∑ k, gsum x a b n k (indepVar Φ n k ω) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsigns : ∑ l, sStar Φ n (node n (x l)) ω * a l
      = ∑ q : Σ j : Fin n, Fin (mNat n (j + 1)), gsum x a b n (.inr q) (indepVar Φ n (.inr q) ω) := by
    have h1 : ∑ l, sStar Φ n (node n (x l)) ω * a l
        = ∑ j ∈ Finset.Icc 1 n, alpha x a n j * (Φ.Mstar n j ω : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
      unfold sStar alpha
      simp_rw [sum_Icc_min, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [h1, ← sum_fin_succ, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = ∑ c : Fin (mNat n (j + 1)),
      alpha x a n (j + 1) * (Φ.sig n (j + 1) c ω : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)
    rw [← Finset.sum_div, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range fun c => (Φ.sig n (j + 1) c ω : ℝ), Mstar, Int.cast_sum]
  have hadds : ∑ l, bNode Φ n (node n (x l)) ω * b l
      = ∑ i : Fin n, gsum x a b n (.inl i) (indepVar Φ n (.inl i) ω) := by
    have h1 : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 (min k n), ((Φ.H n j ω : ℝ) - 1)
        = ∑ i : Fin n, ((if (Φ.X n i ω : ℤ) ≤ (k : ℤ) then (1 : ℝ) else 0)
          - (min k n : ℕ) / (n : ℝ)) := by
      intro k
      have hH : ∑ j ∈ Finset.Icc 1 (min k n), (Φ.H n j ω : ℝ)
          = ∑ i : Fin n, if (Φ.X n i ω : ℤ) ≤ (k : ℤ) then (1 : ℝ) else 0 := by
        rw [Fin.sum_univ_eq_sum_range fun i => if (Φ.X n i ω : ℤ) ≤ (k : ℤ) then (1 : ℝ) else 0]
        have e : ∀ j, (Φ.H n j ω : ℝ)
            = ∑ i ∈ Finset.range n, if Φ.X n i ω = j then (1 : ℝ) else 0 := fun j => by
          rw [H, Finset.card_filter]
          push_cast
          rfl
        simp_rw [e]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_ite_eq]
        have h := Finset.mem_Icc.1 (hX i (Finset.mem_range.1 hi))
        refine if_congr ?_ rfl rfl
        rw [Finset.mem_Icc, Nat.cast_le]
        omega
      rw [Finset.sum_sub_distrib, hH, Finset.sum_sub_distrib]
      congr 1
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [mul_div_cancel₀ _ hn0]
    change _ = ∑ i : Fin n, fadd x b n (Φ.X n i ω) / Real.sqrt n
    unfold bNode fadd
    simp_rw [h1, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [Fintype.sum_sum_type, hsigns, hadds, add_comm]

/-! ### The convergence -/

/-- The finite dimensional distributions of `(S_n, B_n)` converge to those of the two limit
processes, given the central limit theorem for bounded independent variables and Slutsky's theorem. -/
theorem fddLimit_holds : FddLimit := by
  intro clt slutsky Φ _ hΦ hI hN D r x
  -- measurability
  have hMs : ∀ n j, Measurable fun ω => (Φ.Mstar n j ω : ℝ) := fun n j => by
    have h : Measurable (Φ.Mstar n j) := Finset.measurable_sum _ fun k _ => (hΦ n).2.2.1 j k
    exact (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp h
  have hs : ∀ n i, Measurable (sStar Φ n i) := fun n i =>
    (Finset.measurable_sum _ fun j _ => hMs n j).div_const _
  have hH : ∀ n j, Measurable fun ω => (Φ.H n j ω : ℝ) := fun n j => by
    have e : Φ.H n j = fun ω => ∑ r ∈ Finset.range n, if Φ.X n r ω = j then 1 else 0 := by
      funext ω
      exact Finset.card_filter _ _
    have h : Measurable (Φ.H n j) := by
      rw [e]
      exact Finset.measurable_sum _ fun r _ => Measurable.ite
        (((hΦ n).2.1 r).2.1 (measurableSet_singleton j)) measurable_const measurable_const
    exact (measurable_from_top (f := fun z : ℕ => (z : ℝ))).comp h
  have hb : ∀ n i, Measurable (bNode Φ n i) := fun n i =>
    (Finset.measurable_sum _ fun j _ => (hH n j).sub_const _).div_const _
  have hMm : ∀ n j, Measurable fun ω => (Φ.M n j ω : ℝ) := fun n j => by
    have hF : Measurable fun q : ℕ × Φ.Ω n => ∑ k ∈ Finset.range q.1, Φ.sig n j k q.2 :=
      measurable_from_prod_countable_right fun k =>
        show Measurable fun y => ∑ l ∈ Finset.range k, Φ.sig n j l y from
          Finset.measurable_sum _ fun l _ => (hΦ n).2.2.1 j l
    have h : Measurable (Φ.M n j) := hF.comp (((hΦ n).2.1 j).1.prodMk measurable_id)
    exact (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp h
  have hsn : ∀ n i, Measurable (sNode Φ n i) := fun n i =>
    (Finset.measurable_sum _ fun j _ => hMm n j).div_const _
  have hpath : ∀ (n : ℕ) (v : ℕ → Φ.Ω n → ℝ), (∀ i, Measurable (v i)) → ∀ y : I,
      Measurable fun ω => interp n (fun i => v i ω) y := fun n v hv y => by
    simp only [interp, ContinuousMap.coe_mk]
    exact Finset.measurable_sum _ fun i _ => (hv i).mul_const _
  have hsp : ∀ n y, Measurable fun ω => sPath Φ n ω y := fun n y => hpath n _ (hsn n) y
  have hbp : ∀ n y, Measurable fun ω => bPath Φ n ω y := fun n y => hpath n _ (hb n) y
  have hg : ∀ y : I, Measurable fun ω => D.gPath ω y := fun y => D.measurable₁ (clock y)
  have hbr : ∀ y : I, Measurable fun ω => D.bPath ω y := fun y =>
    (D.measurable₂ (y : ℝ).toNNReal).sub ((D.measurable₂ 1).const_mul _)
  -- the values at the nodes
  set E := EuclideanSpace ℝ (Fin r ⊕ Fin r) with hE
  set V : ∀ n, Φ.Ω n → E := fun n ω => WithLp.toLp 2
    (Sum.elim (fun l => sStar Φ n (node n (x l)) ω) fun l => bNode Φ n (node n (x l)) ω) with hV
  set Vl : D.Ω → E := fun ω => WithLp.toLp 2
    (Sum.elim (fun l => D.gPath ω (x l)) fun l => D.bPath ω (x l)) with hVl
  have hVm : ∀ n, Measurable (V n) := fun n => by
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun k => ?_)
    rcases k with l | l
    · exact hs n _
    · exact hb n _
  have hVlm : Measurable Vl := by
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun k => ?_)
    rcases k with l | l
    · exact hg _
    · exact hbr _
  set μV : ℕ → ProbabilityMeasure E :=
    fun n => ⟨(Φ.P n).map (V n), (Measure.isProbabilityMeasure_map_iff (hVm n).aemeasurable).2 inferInstance⟩ with hμV
  set νV : ProbabilityMeasure E :=
    ⟨D.P.map Vl, (Measure.isProbabilityMeasure_map_iff hVlm.aemeasurable).2 inferInstance⟩ with hνV
  have hconv : Tendsto μV atTop (𝓝 νV) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    change Tendsto (fun n => charFun ((Φ.P n).map (V n)) t) atTop (𝓝 (charFun (D.P.map Vl) t))
    set a : Fin r → ℝ := fun l => t (Sum.inl l) with ha
    set b : Fin r → ℝ := fun l => t (Sum.inr l) with hbdef
    have h := clt_comb clt Φ hΦ hI x a b
    simp only at h
    have hlaw := law_limit D x a b
    have hchar := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 h.tendsto 1
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hchar
    have hinner : ∀ (g h : Fin r → ℝ),
        ⟪(WithLp.toLp 2 (Sum.elim g h) : E), t⟫ = (∑ l, g l * a l) + ∑ l, h l * b l := by
      intro g h
      rw [PiLp.inner_apply, Fintype.sum_sum_type]
      simp [ha, hbdef, mul_comm]
    have elim : charFun (D.P.map Vl) t = charFun (gaussianReal 0
        ((∑ l, ∑ l', a l * a l' * cube (min (x l : ℝ) (x l')))
          + ∑ l, ∑ l', b l * b l' * (min (x l : ℝ) (x l') - x l * x l')).toNNReal) 1 := by
      rw [charFun_map_eq_charFun_map_inner_one hVlm.aemeasurable, ← hlaw]
      congr 2
      funext ω
      rw [hVl]
      simp only
      rw [hinner]
      congr 1 <;> exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [elim]
    refine hchar.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [charFun_map_eq_charFun_map_inner_one (hVm n).aemeasurable]
    congr 1
    refine Measure.map_congr ?_
    filter_upwards [(hΦ n).2.2.2] with ω hω
    rw [hV]
    simp only
    rw [hinner]
    exact (comb_eq x a b hn ω hω.2.2.1).symm
  set f : E → Fin r → ℝ × ℝ := fun v l => (v (Sum.inl l), v (Sum.inr l)) with hf
  have hfc : Continuous f := continuous_pi fun l =>
    (PiLp.continuous_apply 2 _ (Sum.inl l)).prodMk (PiLp.continuous_apply 2 _ (Sum.inr l))
  have hstar : TendstoInDistribution
      (fun n ω l => (sStar Φ n (node n (x l)) ω, bNode Φ n (node n (x l)) ω)) atTop
      (fun ω l => (D.gPath ω (x l), D.bPath ω (x l))) Φ.P D.P := by
    refine ⟨fun n => (Measurable.of_eval fun l => (hs n _).prodMk (hb n _)).aemeasurable,
      (Measurable.of_eval fun l => (hg _).prodMk (hbr _)).aemeasurable, ?_⟩
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hconv hfc
    have e1 : ∀ n, ((Φ.P n).map (V n)).map f
        = (Φ.P n).map (fun ω l => (sStar Φ n (node n (x l)) ω, bNode Φ n (node n (x l)) ω)) := by
      intro n
      rw [Measure.map_map hfc.measurable (hVm n)]
      rfl
    have e2 : (D.P.map Vl).map f = D.P.map (fun ω l => (D.gPath ω (x l), D.bPath ω (x l))) := by
      rw [Measure.map_map hfc.measurable hVlm]
      rfl
    have e3 : νV.map f
        = ⟨D.P.map (fun ω l => (D.gPath ω (x l), D.bPath ω (x l))),
          (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval fun l =>
            (hg _).prodMk (hbr _)).aemeasurable).2 inferInstance⟩ := Subtype.ext e2
    rw [e3] at h
    exact h.congr fun n => Subtype.ext (e1 n)
  -- from the nodes to the points
  refine slutsky (Fin r → ℝ × ℝ) Φ.Ω Φ.P D.Ω D.P _
    (fun n ω l => (sPath Φ n ω (x l), bPath Φ n ω (x l))) _ hstar
    (fun n => (Measurable.of_eval fun l => (hsp n _).prodMk (hbp n _)).aemeasurable)
    fun ε hε => ?_
  have hsmall : ∀ (F : ∀ n, Φ.Ω n → ℝ), (∀ n, Measurable (F n)) →
      Tendsto (fun n => eLpNorm (F n) 2 (Φ.P n)) atTop (𝓝 0) →
      Tendsto (fun n => Φ.P n {ω | ε ≤ |F n ω|}) atTop (𝓝 0) := by
    intro F hF h0
    have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
    have hlim : Tendsto (fun n => (ENNReal.ofReal ε)⁻¹ ^ (2 : ℝ) * eLpNorm (F n) 2 (Φ.P n) ^ (2 : ℝ))
        atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal ε)⁻¹ ^ (2 : ℝ)) (h0.ennrpow_const 2)
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg zero_le_two (ENNReal.inv_ne_top.2 hε0)))
      rwa [ENNReal.zero_rpow_of_pos two_pos, mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_
    have h := meas_ge_le_mul_pow_eLpNorm_enorm (μ := Φ.P n) (p := 2) (f := F n) two_ne_zero
      ENNReal.ofNat_ne_top hε0 (fun h => absurd h ENNReal.ofReal_ne_top)
    rw [ENNReal.toReal_ofNat] at h
    refine le_trans (measure_mono fun ω hω => ?_) h
    change ENNReal.ofReal ε ≤ ‖F n ω‖ₑ
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hω
  have h1 : ∀ l, Tendsto (fun n => Φ.P n {ω | ε ≤ |sPath Φ n ω (x l) - sStar Φ n (node n (x l)) ω|})
      atTop (𝓝 0) := fun l => hsmall _ (fun n => (hsp n _).sub (hs n _)) (hN (x l)).1
  have h2 : ∀ l, Tendsto (fun n => Φ.P n {ω | ε ≤ |bPath Φ n ω (x l) - bNode Φ n (node n (x l)) ω|})
      atTop (𝓝 0) := fun l => hsmall _ (fun n => (hbp n _).sub (hb n _)) (hN (x l)).2
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin r)) fun l _ => (h1 l).add (h2 l)
  simp only [add_zero, Finset.sum_const_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun n => ?_
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_biUnion_finset_le Finset.univ fun l =>
    {ω | ε ≤ |sPath Φ n ω (x l) - sStar Φ n (node n (x l)) ω|}
      ∪ {ω | ε ≤ |bPath Φ n ω (x l) - bNode Φ n (node n (x l)) ω|}).trans
    (Finset.sum_le_sum fun l _ => measure_union_le _ _))
  by_contra hc
  simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or] at hc
  refine not_le.2 ((pi_norm_lt_iff hε).2 fun l => ?_) hω
  have h := hc l (Finset.mem_univ l)
  rw [Prod.norm_def]
  exact max_lt (not_le.1 h.1) (not_le.1 h.2)

end ArwInterface
