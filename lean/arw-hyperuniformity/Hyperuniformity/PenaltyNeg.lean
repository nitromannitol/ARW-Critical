/-
`eq:penneg`: the total reward of a drive is negatively correlated with every increasing function
of the bits after it. The reward is differentiated out of an exponential weight on the letters,
for which the two orders of adding particles can be compared on the chain.
-/
import Hyperuniformity.PenaltyChain
import Hyperuniformity.ForcedIdentity
import ArwStacks.ShiftsPreserve
import ArwStacks.AllMeasurable

open MeasureTheory Filter
open scoped Topology ENNReal NNReal Classical

open ArwMonotonicity ArwStacks ProbabilityTheory

namespace ArwLower
namespace Sys

variable (S : Sys)

/-! ### Differentiating an exponential weight at zero -/

/-- The sequence of steps of the difference quotients. -/
noncomputable def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma eps_pos (n : ℕ) : 0 < eps n := by
  unfold eps
  positivity

private lemma slope_exp (x : ℝ) :
    Tendsto (fun n => (1 - Real.exp (-(eps n * x))) / eps n) atTop (𝓝 x) := by
  have h : HasDerivAt (fun s => 1 - Real.exp (-(s * x))) x 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const x).neg.exp).const_sub 1
    simpa using this
  have h0 : Tendsto eps atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => (eps_pos n).ne'⟩
  refine (h.tendsto_slope_zero.comp h0).congr fun n => ?_
  simp [div_eq_inv_mul]

lemma slope_int {Ω : Type*} [MeasurableSpace Ω] (L : Measure Ω) [IsFiniteMeasure L]
    {J : Ω → ℝ} (hJ : Integrable J L) (h0 : ∀ ω, 0 ≤ J ω) (E : Set Ω) :
    Tendsto (fun n => (L.real E - ∫ ω in E, Real.exp (-(eps n * J ω)) ∂L) / eps n) atTop
      (𝓝 (∫ ω in E, J ω ∂L)) := by
  have hm : ∀ s : ℝ, AEStronglyMeasurable (fun ω => Real.exp (-(s * J ω))) L := fun s =>
    Real.continuous_exp.comp_aestronglyMeasurable (hJ.1.const_mul s).neg
  have hle : ∀ (n : ℕ) ω, Real.exp (-(eps n * J ω)) ≤ 1 := fun n ω =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (eps_pos n).le (h0 ω)))
  have hi : ∀ n, Integrable (fun ω => Real.exp (-(eps n * J ω))) L := fun n =>
    Integrable.of_bound (hm _) 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact hle n ω)
  have key : ∀ n, (L.real E - ∫ ω in E, Real.exp (-(eps n * J ω)) ∂L) / eps n
      = ∫ ω in E, (1 - Real.exp (-(eps n * J ω))) / eps n ∂L := by
    intro n
    rw [integral_div, integral_sub (integrable_const _) (hi n).integrableOn, setIntegral_const,
      smul_eq_mul, mul_one]
  simp only [key]
  refine tendsto_integral_of_dominated_convergence J
    (fun n => (Continuous.comp_aestronglyMeasurable
      (g := fun x => (1 - Real.exp (-(eps n * x))) / eps n) (by fun_prop) hJ.1).restrict)
    hJ.integrableOn
    (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => slope_exp _)
  have h1 := Real.add_one_le_exp (-(eps n * J ω))
  have h2 := hle n ω
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (eps_pos n).le),
    div_le_iff₀ (eps_pos n)]
  linarith [mul_comm (eps n) (J ω)]

/-- An integral split over the values of a finite variable. -/
lemma sum_cells {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (L : Measure Ω) {X : Ω → ι} (hX : Measurable X) {F : Ω → ℝ}
    {E : Set Ω} (hF : IntegrableOn F E L) :
    ∑ x, ∫ ω in {ω | X ω = x} ∩ E, F ω ∂L = ∫ ω in E, F ω ∂L := by
  have h := integral_iUnion_fintype (μ := L.restrict E) (f := F)
    (s := fun x => {ω | X ω = x}) (fun x => hX (measurableSet_singleton x))
    (fun a b hab => Set.disjoint_left.2 fun ω (ha : X ω = a) (hb : X ω = b) =>
      hab (ha.symm.trans hb)) (fun x => hF.integrable.integrableOn)
  have hu : (⋃ x, {ω | X ω = x}) = Set.univ :=
    Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨X ω, rfl⟩
  rw [hu, Measure.restrict_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Measure.restrict_restrict (show MeasurableSet {ω | X ω = x} from
      hX (measurableSet_singleton x))]

/-! ### The exponential weight on the letters -/

/-- The weight `e^{-s w}` on the letters. -/
noncomputable def ew (w : ∀ k, S.A k → ℝ≥0) (s : ℝ) : ∀ i, S.A i → ℝ≥0∞ :=
  fun i a => ENNReal.ofReal (Real.exp (-(s * w i a)))

lemma ew_le (w : ∀ k, S.A k → ℝ≥0) {s : ℝ} (hs : 0 ≤ s) (i : S.V) (a : S.A i) :
    S.ew w s i a ≤ 1 :=
  ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs (w i a).coe_nonneg)))

lemma ew_zero (w : ∀ k, S.A k → ℝ≥0) : S.ew w 0 = fun _ _ => 1 := by
  funext i a
  simp [ew]

/-- The total reward of the letters used in a drive. -/
noncomputable def rew (w : ∀ k, S.A k → ℝ≥0) (t : S.V → ℕ) (ω : Env S.A) : ℝ :=
  ∑ i, ∑ a, (w i a : ℝ) * ((outCount ω (S.arrivals t ω) i a).toNat : ℝ)

lemma rew_nonneg (w : ∀ k, S.A k → ℝ≥0) (t : S.V → ℕ) (ω : Env S.A) :
    0 ≤ S.rew w t ω :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (w i a).coe_nonneg (Nat.cast_nonneg _)

lemma reward_eq (w : ∀ k, S.A k → ℝ≥0) (t : S.V → ℕ) (ω : Env S.A) :
    S.reward w ω (S.arrivals t ω) = ENNReal.ofReal (S.rew w t ω) := by
  unfold reward rew
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (w i a).coe_nonneg (Nat.cast_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (w i a).coe_nonneg (Nat.cast_nonneg _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_mul (w i a).coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]

private lemma prod_ew (w : ∀ k, S.A k → ℝ≥0) (s : ℝ) (t : S.V → ℕ) (ω : Env S.A) :
    ∏ i, ∏ a, S.ew w s i a ^ (outCount ω (S.arrivals t ω) i a).toNat
      = ENNReal.ofReal (Real.exp (-(s * S.rew w t ω))) := by
  have e : -(s * S.rew w t ω)
      = ∑ i, ∑ a, ((outCount ω (S.arrivals t ω) i a).toNat : ℝ) * -(s * w i a) := by
    unfold rew
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun a _ => (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
  rfl

private lemma meas_after (hν : Stationary (iidBits S.s)) (t : S.V → ℤ) :
    Measurable (S.net.U t : Env S.A → Env S.A) := by
  have hshift : Measurable fun p : ((S.V → ℤ) × (S.V → ℤ)) × Env S.A => shift p.1.1 p.1.2 p.2 :=
    measurable_from_prod_countable_right fun p =>
      ((ShiftsPreserve_holds S.net _ hν).1 p.1 p.2).measurable
  have hdL : Measurable fun p : (S.V → ℤ) × Env S.A => dL p.2.2 p.1 :=
    measurable_from_prod_countable_right fun z => AllMeas.measurable_dL z
  have hz : Measurable fun ω => S.net.zL ω t := AllMeas.measurable_zL S.net t
  exact hshift.comp (((hdL.comp (hz.prodMk measurable_id)).prodMk hz).prodMk measurable_id)

/-- Under stationary stacks the bits after a drive have the law of the bits. -/
lemma final_law {t : S.V → ℕ} (hν : Stationary (iidBits S.s))
    (hstat : Measure.map (S.net.U (S.int t)) S.law = S.law) (y : S.V → Bool)
    (hb : Measurable (bits0 : Env S.A → S.V → Bool)) :
    S.law.real {ω | S.finalBits t ω = y} = S.law.real {ω | bits0 ω = y} := by
  have h2 : Measure.map (S.net.U (S.int t)) S.law {ω | bits0 ω = y}
      = S.law {ω | bits0 ω = y} := by rw [hstat]
  rw [Measure.map_apply (S.meas_after hν _) (show MeasurableSet {ω : Env S.A | bits0 ω = y} from
    hb (measurableSet_singleton y))] at h2
  have h3 : S.net.U (S.int t) ⁻¹' {ω | bits0 ω = y} = {ω | S.finalBits t ω = y} := by
    ext ω
    have : bits0 (S.net.U (S.int t) ω) = S.finalBits t ω := by
      funext i
      change ω.2 i (S.arrivals t ω i + 0) = ω.2 i (S.arrivals t ω i)
      rw [add_zero]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, this]
  rw [h3] at h2
  exact congrArg ENNReal.toReal h2

private lemma start_one (ξ : S.V → Bool) :
    S.start ξ 1 = S.start (fun _ => false) (1 + fun i => if ξ i then 1 else 0) := by
  funext i
  cases h : ξ i <;> simp [start, h]

private lemma start_zero (h : S.V → ℕ) :
    S.start (fun _ => false) (1 + h) = fun i => some (1 + h i) := by
  funext i
  simp [start]

private lemma start_zero_one : S.start (fun _ => false) 1 = fun _ => some 1 := by
  funext i
  simp [start]

lemma rew_integrable (sh : SharedUsed) (rs : RestUsed) (w : ∀ k, S.A k → ℝ≥0) (t : S.V → ℕ) :
    Integrable (S.rew w t) S.law := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbs, -, -⟩ := sh.1 S (iidBits S.s)
  have hstat : Stationary (iidBits S.s) := hbs.1 S.s
  obtain ⟨-, -, -, -, -, -, -, -, -, hml⟩ := rs S (iidBits S.s)
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => ?_
  have h1 : Integrable (fun ω => (outCount ω (S.arrivals t ω) i a : ℝ)) S.law :=
    (hml S.net (iidBits S.s) hstat S.transient (S.int t) i a).1
  have h2 : (fun ω => ((outCount ω (S.arrivals t ω) i a).toNat : ℝ))
      = fun ω => max (outCount ω (S.arrivals t ω) i a : ℝ) 0 := by
    funext ω
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_eq_max, Int.cast_max, Int.cast_zero]
  refine Integrable.const_mul ?_ _
  rw [h2]
  exact h1.pos_part

/-- The stacks with the weight `e^{-s w}` are the weighted chain. -/
lemma ew_stacks (lr : LabelledRealizes) (wf : WeightFacts) (w : ∀ k, S.A k → ℝ≥0) {s : ℝ}
    (hs : 0 ≤ s) (t : S.V → ℕ) (x y : S.V → Bool) (hJ : Integrable (S.rew w t) S.law) :
    ∫ ω in {ω | bits0 ω = x} ∩ {ω | S.finalBits t ω = y},
        Real.exp (-(s * S.rew w t ω)) ∂S.law
      = S.law.real {ω | bits0 ω = x}
        * stab (S.aug (S.ew w s)) S.onV (S.ind y) (S.liftC (S.start x t)) := by
  have h0 : 0 ≤ stab (S.aug (S.ew w s)) S.onV (S.ind y) (S.liftC (S.start x t)) :=
    S.pchain_nonneg _ (wf.1 S _ (S.ew_le w hs)) (S.pchain_ind_nonneg _) _
  have h1 := lr S (S.ew w s) (S.ew_le w hs) x y t
  simp only [S.prod_ew] at h1
  rw [wf.2.1 S _ (S.ew_le w hs)] at h1
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h0] at h2
  refine Eq.trans ?_ h2
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => (Real.exp_pos _).le)
    (Real.continuous_exp.comp_aestronglyMeasurable (hJ.1.const_mul s).neg).restrict

end Sys

open Sys

theorem pN2_holds : pN2 := by
  intro sh rs _ lr wf rc S w h f hf J
  -- the stationary stacks
  have sh0 := sh
  obtain ⟨hall, -⟩ := sh
  obtain ⟨hm, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbs, -, -⟩ :=
    hall S (iidBits S.s)
  have hstat : Stationary (iidBits S.s) := hbs.1 S.s
  have hprob : IsProbabilityMeasure S.law := S.law_prob
  obtain ⟨-, -, -, hap, -, -, -, -, -, -⟩ := rs S (iidBits S.s)
  have hev : Measurable fun p : (ℤ → Bool) × ℤ => p.1 p.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  have hfin : ∀ t : S.V → ℕ, Measurable (S.finalBits t) := fun t => Measurable.of_eval fun i =>
    hev.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp (hm.2.2.2.1 (S.int t))))
  have hb0 : Measurable (bits0 : Env S.A → S.V → Bool) := Measurable.of_eval fun i =>
    (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd)
  -- the reward
  have hJ : ∀ (t : S.V → ℕ), Integrable (S.rew w t) S.law := fun t =>
    S.rew_integrable sh0 rs w t
  have hJJ : J = S.rew w h := by
    funext ω
    change (S.reward w ω (S.arrivals h ω)).toReal = _
    rw [S.reward_eq, ENNReal.toReal_ofReal (S.rew_nonneg w h ω)]
  rw [hJJ]
  refine ⟨hJ h, ?_⟩
  set π : (S.V → Bool) → ℝ := fun ξ => S.law.real {ω | bits0 ω = ξ} with hπ
  set E : (S.V → ℕ) → (S.V → Bool) → (S.V → Bool) → Set (Env S.A) :=
    fun t x y => {ω | bits0 ω = x} ∩ {ω | S.finalBits t ω = y} with hE
  set W : ℝ → (S.V → ℕ) → (S.V → Bool) → (S.V → Bool) → ℝ :=
    fun s t x y => stab (S.aug (S.ew w s)) S.onV (S.ind y) (S.liftC (S.start x t)) with hW
  have hN : ∀ s : ℝ, 0 ≤ s → Admissible (S.aug (S.ew w s)) := fun s hs =>
    wf.1 S _ (S.ew_le w hs)
  have hW0 : ∀ s : ℝ, 0 ≤ s → ∀ t x y, 0 ≤ W s t x y := fun s hs t x y =>
    S.pchain_nonneg _ (hN s hs) (S.pchain_ind_nonneg _) _
  -- the stacks and the chain
  have hI : ∀ s : ℝ, 0 ≤ s → ∀ t x y,
      ∫ ω in E t x y, Real.exp (-(s * S.rew w t ω)) ∂S.law = π x * W s t x y := by
    exact fun s hs t x y => S.ew_stacks lr wf w hs t x y (hJ t)
  have hI0 : ∀ t x y, S.law.real (E t x y) = π x * W 0 t x y := by
    intro t x y
    have := hI 0 le_rfl t x y
    simpa using this
  have hmfin : ∀ t y, MeasurableSet {ω : Env S.A | S.finalBits t ω = y} := fun t y =>
    hfin t (measurableSet_singleton y)
  have hsumπ : ∑ ξ, π ξ = 1 := by
    have := sum_cells S.law hb0 (F := fun _ => (1 : ℝ)) (E := Set.univ)
      (integrable_const _).integrableOn
    simpa using this
  -- at weight one
  have hone : ∀ (ξ : S.V → Bool) (y : S.V → Bool), W 0 1 ξ y = W 0 1 (fun _ => false) y := by
    intro ξ y
    obtain ⟨κ, hκ, hp⟩ := S.pchain_prop (S.ew w 0) (hN 0 le_rfl)
      (S.pchainList fun i => if ξ i then 1 else 0)
    have h1 := hp y
    rw [hκ (fun i a => by rw [S.ew_zero]), one_mul, S.pchain_lift_one] at h1
    simp only [hW]
    rw [S.start_one ξ, S.start_zero, S.start_zero_one]
    exact h1
  have hπW : ∀ y, W 0 1 (fun _ => false) y = π y := by
    intro y
    have hstationary : S.law.real {ω | S.finalBits 1 ω = y} = π y :=
      S.final_law hstat (hap hstat S.transient (S.int 1)) y hb0
    have h4 := sum_cells S.law hb0 (F := fun _ => (1 : ℝ)) (E := {ω | S.finalBits 1 ω = y})
      (integrable_const _).integrableOn
    simp only [setIntegral_const, smul_eq_mul, mul_one] at h4
    rw [hstationary] at h4
    change ∑ ξ, S.law.real (E 1 ξ y) = π y at h4
    rw [Finset.sum_congr rfl fun ξ _ => by rw [hI0, hone ξ], ← Finset.sum_mul, hsumπ,
      one_mul] at h4
    exact h4
  have hπ0 : 0 < π fun _ => false := by
    rw [← hπW]
    simp only [hW]
    rw [S.start_zero_one, S.ew_zero]
    exact S.pchain_pos (by rw [← S.ew_zero w]; exact hN 0 le_rfl)
  -- the derivatives
  set a : ℝ → (S.V → Bool) → ℝ := fun s ξ => W s 1 (fun _ => false) ξ with ha
  set b : ℝ → (S.V → Bool) → (S.V → Bool) → ℝ := fun s ξ y => W s h ξ y with hb
  set ν : (S.V → Bool) → ℝ := S.satCol w with hν
  set β : (S.V → Bool) → (S.V → Bool) → ℝ := fun ξ y => ∫ ω in E h ξ y, S.rew w h ω ∂S.law
    with hβ
  have ha0 : ∀ ξ, a 0 ξ = π ξ := hπW
  have hab : ∀ s : ℝ, 0 ≤ s →
      ∃ κ : ℝ, ∀ y, W s (1 + h) (fun _ => false) y = κ * a s y := by
    intro s hs
    obtain ⟨κ, -, hp⟩ := S.pchain_prop (S.ew w s) (hN s hs) (S.pchainList h)
    refine ⟨κ, fun y => ?_⟩
    have h1 := hp y
    rw [S.pchain_lift_one] at h1
    simp only [ha, hW]
    rw [S.start_zero, S.start_zero_one]
    exact h1
  have hsplit : ∀ s : ℝ, 0 ≤ s → ∀ y,
      W s (1 + h) (fun _ => false) y = ∑ ξ, a s ξ * b s ξ y := by
    intro s hs y
    have h1 := S.pchain_split (S.ew w s) (hN s hs) (S.pchain_ind_vanish y) (S.pchainList h)
      (S.liftC fun _ => some 1)
    rw [S.pchain_lift_one] at h1
    simp only [ha, hb, hW]
    rw [S.start_zero, S.start_zero_one, h1]
    exact Finset.sum_congr rfl fun ξ _ => by rw [← S.pchain_lift]
  have hda : ∀ ξ, Tendsto (fun n => (a 0 ξ - a (eps n) ξ) / eps n) atTop (𝓝 (ν ξ)) := by
    intro ξ
    have h1 := (slope_int S.law (hJ 1) (S.rew_nonneg w 1) (E 1 (fun _ => false) ξ)).div_const
      (π fun _ => false)
    have e : ν ξ = (∫ ω in E 1 (fun _ => false) ξ, S.rew w 1 ω ∂S.law) / π fun _ => false := by
      rw [hν]
      unfold satCol
      congr 1
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun ω => S.rew_nonneg w 1 ω) (hJ 1).1.restrict]
      simp only [S.reward_eq]
      rfl
    rw [e]
    refine h1.congr fun n => ?_
    rw [hI0, hI (eps n) (eps_pos n).le]
    simp only [ha]
    field_simp
  have hdb : ∀ ξ y, Tendsto (fun n => π ξ * ((b 0 ξ y - b (eps n) ξ y) / eps n)) atTop
      (𝓝 (β ξ y)) := by
    intro ξ y
    refine (slope_int S.law (hJ h) (S.rew_nonneg w h) (E h ξ y)).congr fun n => ?_
    rw [hI0, hI (eps n) (eps_pos n).le]
    simp only [hb]
    ring
  -- the rows of an empty bit pattern
  have hzero : ∀ ξ, π ξ = 0 → (∀ s : ℝ, 0 ≤ s → a s ξ = 0) ∧ ν ξ = 0 ∧ ∀ y, β ξ y = 0 := by
    intro ξ h0
    have has : ∀ s : ℝ, 0 ≤ s → a s ξ = 0 := by
      intro s hs
      have h1 : π (fun _ => false) * a s ξ ≤ π (fun _ => false) * a 0 ξ := by
        have h2 := hI s hs 1 (fun _ => false) ξ
        have h3 := hI0 1 (fun _ => false) ξ
        simp only [ha]
        rw [← h2, ← h3, ← mul_one (S.law.real _), ← smul_eq_mul, ← setIntegral_const]
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => (Real.exp_pos _).le)
          (integrable_const _) (Eventually.of_forall fun ω => ?_)
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs (S.rew_nonneg w 1 ω)))
      rw [ha0 ξ, h0, mul_zero] at h1
      exact le_antisymm (le_of_mul_le_mul_left (by rwa [mul_zero]) hπ0) (hW0 s hs _ _ _)
    refine ⟨has, ?_, fun y => ?_⟩
    · refine tendsto_nhds_unique (hda ξ) (tendsto_const_nhds.congr fun n => ?_)
      rw [has 0 le_rfl, has _ (eps_pos n).le, sub_zero, zero_div]
    · have hz : S.law (E h ξ y) = 0 :=
        measure_mono_null Set.inter_subset_left ((measureReal_eq_zero_iff).1 h0)
      exact setIntegral_measure_zero _ hz
  set d : (S.V → Bool) → ℝ := fun y => ∑ ξ, (ν ξ * b 0 ξ y + β ξ y) with hd
  have hdc : ∀ y, Tendsto (fun n => (W 0 (1 + h) (fun _ => false) y
      - W (eps n) (1 + h) (fun _ => false) y) / eps n) atTop (𝓝 (d y)) := by
    intro y
    have h1 : Tendsto (fun n => ∑ ξ, ((a 0 ξ - a (eps n) ξ) / eps n * b 0 ξ y
        + a (eps n) ξ * ((b 0 ξ y - b (eps n) ξ y) / eps n))) atTop (𝓝 (d y)) := by
      refine tendsto_finsetSum _ fun ξ _ => ((hda ξ).mul_const _).add ?_
      rcases eq_or_ne (π ξ) 0 with h0 | h0
      · obtain ⟨has, -, hbz⟩ := hzero ξ h0
        rw [hbz y]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [has _ (eps_pos n).le, zero_mul]
      · have hsq : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have haa : Tendsto (fun n => a (eps n) ξ) atTop (𝓝 (π ξ)) := by
          have := (tendsto_const_nhds (x := a 0 ξ)).sub ((hda ξ).mul hsq)
          rw [mul_zero, sub_zero, ha0 ξ] at this
          refine this.congr fun n => ?_
          rw [div_mul_cancel₀ _ (eps_pos n).ne', sub_sub_cancel]
        have := (haa.div_const (π ξ)).mul (hdb ξ y)
        rw [div_self h0, one_mul] at this
        refine this.congr fun n => ?_
        field_simp
    refine h1.congr fun n => ?_
    rw [hsplit 0 le_rfl, hsplit _ (eps_pos n).le, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  -- the identity
  have hsumb : ∀ ξ, ν ξ * ∑ y, b 0 ξ y = ν ξ := by
    intro ξ
    rcases eq_or_ne (π ξ) 0 with h0 | h0
    · rw [(hzero ξ h0).2.1, zero_mul]
    · have h1 := sum_cells S.law (hfin h) (F := fun _ => (1 : ℝ)) (E := {ω | bits0 ω = ξ})
        (integrable_const _).integrableOn
      simp only [setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm] at h1
      change ∑ y, S.law.real (E h ξ y) = π ξ at h1
      simp only [hI0] at h1
      rw [← Finset.mul_sum] at h1
      have : ∑ y, b 0 ξ y = 1 := mul_left_cancel₀ h0 (by rw [mul_one]; exact h1)
      rw [this, mul_one]
  have hβsum : ∀ y, ∑ ξ, β ξ y = ∫ ω in {ω | S.finalBits h ω = y}, S.rew w h ω ∂S.law :=
    fun y => sum_cells S.law hb0 (hJ h).integrableOn
  set EJ : ℝ := ∫ ω, S.rew w h ω ∂S.law with hEJ
  have hsumd : ∑ y, d y = ∑ ξ, ν ξ + EJ := by
    simp only [hd]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsumb]
    congr 1
    rw [Finset.sum_comm]
    simp only [hβsum]
    have := sum_cells S.law (hfin h) (F := S.rew w h) (E := Set.univ) (hJ h).integrableOn
    simpa using this
  have hkey : ∀ y, d y = ν y + EJ * π y := by
    choose κ hκ using fun n => hab (eps n) (eps_pos n).le
    have hκ0 : ∀ y, W 0 (1 + h) (fun _ => false) y = a 0 y := by
      intro y
      obtain ⟨κ0, hk1, hp⟩ := S.pchain_prop (S.ew w 0) (hN 0 le_rfl) (S.pchainList h)
      have h1 := hp y
      rw [hk1 (fun i a => by rw [S.ew_zero]), one_mul, S.pchain_lift_one] at h1
      simp only [ha, hW]
      rw [S.start_zero, S.start_zero_one]
      exact h1
    have hdiff : ∀ y, Tendsto (fun n => (1 - κ n) / eps n * a (eps n) y) atTop
        (𝓝 (d y - ν y)) := by
      intro y
      refine ((hdc y).sub (hda y)).congr fun n => ?_
      rw [hκ n y, hκ0]
      ring
    have hasum : Tendsto (fun n => ∑ y, a (eps n) y) atTop (𝓝 1) := by
      have hsq : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      rw [← hsumπ]
      refine tendsto_finsetSum _ fun y _ => ?_
      have := (tendsto_const_nhds (x := a 0 y)).sub ((hda y).mul hsq)
      rw [mul_zero, sub_zero, ha0 y] at this
      refine this.congr fun n => ?_
      rw [div_mul_cancel₀ _ (eps_pos n).ne', sub_sub_cancel]
    have hK : Tendsto (fun n => (1 - κ n) / eps n) atTop (𝓝 EJ) := by
      have h1 := (tendsto_finsetSum Finset.univ fun y _ => hdiff y).div hasum one_ne_zero
      rw [div_one, Finset.sum_sub_distrib, hsumd, add_sub_cancel_left] at h1
      refine h1.congr' ?_
      filter_upwards [hasum.eventually_ne one_ne_zero] with n hn
      rw [Pi.div_apply, ← Finset.mul_sum, mul_div_cancel_right₀ _ hn]
    intro y
    have haa : Tendsto (fun n => a (eps n) y) atTop (𝓝 (π y)) := by
      have hsq : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have := (tendsto_const_nhds (x := a 0 y)).sub ((hda y).mul hsq)
      rw [mul_zero, sub_zero, ha0 y] at this
      refine this.congr fun n => ?_
      rw [div_mul_cancel₀ _ (eps_pos n).ne', sub_sub_cancel]
    have := tendsto_nhds_unique (hdiff y) (hK.mul haa)
    linarith
  -- the cone
  have hcone : ∑ y, f y * ν y ≤ ∑ ξ, ν ξ * ∑ y, f y * b 0 ξ y := by
    have h1 := S.pchain_cone wf hf (S.pchainList h) ν (rc S w)
    refine h1.trans (le_of_eq (Finset.sum_congr rfl fun ξ _ => ?_))
    simp only [hb, hW, S.ew_zero, S.pchain_lift]
  have hfinal : ∑ y, f y * (∑ ξ, β ξ y) ≤ EJ * ∑ y, f y * π y := by
    have h1 : ∑ y, f y * d y = ∑ ξ, ν ξ * ∑ y, f y * b 0 ξ y + ∑ y, f y * ∑ ξ, β ξ y := by
      simp only [hd, Finset.sum_add_distrib, mul_add]
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun y _ => by ring
    have h2 : ∑ y, f y * d y = ∑ y, f y * ν y + EJ * ∑ y, f y * π y := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by rw [hkey]; ring
    linarith
  have hJf : ∫ ω, S.rew w h ω * f (S.finalBits h ω) ∂S.law = ∑ y, f y * ∑ ξ, β ξ y := by
    have hint : Integrable (fun ω => S.rew w h ω * f (S.finalBits h ω)) S.law := by
      refine (hJ h).mul_bdd (c := ∑ y, |f y|)
        ((measurable_of_finite f).comp (hfin h)).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun y => |f y|) (fun y _ => abs_nonneg _)
        (Finset.mem_univ _)
    have h1 := sum_cells S.law (hfin h) (E := Set.univ) hint.integrableOn
    simp only [Set.inter_univ, Measure.restrict_univ] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hβsum, ← integral_const_mul]
    refine setIntegral_congr_fun (hmfin h y) fun ω (hω : S.finalBits h ω = y) => ?_
    simp only [hω]
    ring
  have hf' : ∫ ω, f (S.finalBits h ω) ∂S.law = ∑ y, f y * π y := by
    have hint : Integrable (fun ω => f (S.finalBits h ω)) S.law :=
      Integrable.of_bound ((measurable_of_finite f).comp (hfin h)).aestronglyMeasurable
        (∑ y, |f y|) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]
          exact Finset.single_le_sum (f := fun y => |f y|) (fun y _ => abs_nonneg _)
            (Finset.mem_univ _))
    have h1 := sum_cells S.law (hfin h) (E := Set.univ) hint.integrableOn
    simp only [Set.inter_univ, Measure.restrict_univ] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [setIntegral_congr_fun (hmfin h y) (g := fun _ => f y)
      fun ω (hω : S.finalBits h ω = y) => by simp only [hω], setIntegral_const, smul_eq_mul,
      mul_comm]
    congr 1
    exact S.final_law hstat (hap hstat S.transient (S.int h)) y hb0
  rw [hJf, hf']
  exact hfinal

end ArwLower
