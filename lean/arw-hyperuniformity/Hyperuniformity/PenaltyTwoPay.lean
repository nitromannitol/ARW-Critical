/-
N3, the comparison of `eq:twopay` (lower.tex, l.583-602), without a derivative.

`C_j(r)` takes the sleeper at `j`, sends it on one jump, stabilizes and discards every outcome with
a return to `j`, with the weights `r`. On the stacks it is the full addition with the sleeper kept,
with weight zero on the letters into `j`. So `C_j(1) - C_j(t)` against an increasing nonnegative
test is at most the full difference, `1 - e^{-u} ≤ u` applies, and the negative correlation of the
reward and the final bits gives the product of the means.
-/
import Hyperuniformity.PenaltyWald
import Hyperuniformity.ColumnChain
import ArwStacks.ShiftsPreserve
import ArwStacks.AllMeasurable

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

/-- The weights `e^{-t w}` on the letters. -/
noncomputable def tiltW (w : ∀ k, S.A k → ℝ≥0) (t : ℝ) : ∀ i, S.A i → ℝ≥0∞ :=
  fun i a => ENNReal.ofReal (Real.exp (-(t * w i a)))

lemma tiltW_le_one (w : ∀ k, S.A k → ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (i : S.V) (a : S.A i) :
    S.tiltW w t i a ≤ 1 :=
  ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht (w i a).coe_nonneg)))

lemma tiltW_zero (w : ∀ k, S.A k → ℝ≥0) : S.tiltW w 0 = fun _ _ => 1 := by
  funext i a
  simp [tiltW]

/-- `C_j(r)` applied to the sleeper slice of the column `μ`: the sleeper at `j` jumps once and the
other sites are stabilized, discarding every return to `j`. -/
noncomputable def sleeperColumn (r : ∀ i, S.A i → ℝ≥0∞) (j : S.V) (μ : (S.V → Bool) → ℝ)
    (y : S.V → Bool) : ℝ :=
  ∑ x, if x j = true then μ x * ∑ a, (S.net.p j a * r j a).toReal *
    S.killedTest r j y (S.liftC (S.forcedState j x a)) else 0

/-- `q_j(r) μ` is the vacant slice less `a_j C_j(r)` of the sleeper slice. -/
theorem Qop_eq_sleeperColumn (hA : AugAdmissible) (r : ∀ i, S.A i → ℝ≥0∞)
    (hr : ∀ i a, r i a ≤ 1) (j : S.V) (μ : (S.V → Bool) → ℝ) (y : S.V → Bool) :
    S.Qop r j μ y = (if y j = true then 0 else μ y)
      - (1 - S.s j) / S.s j * S.sleeperColumn r j μ y := by
  have key : ∀ x, μ x * proj (S.aug r) S.onV S.cem (some j) (S.ind y) (S.liftC (ofPattern x))
      = (if x = y then (if y j = true then 0 else μ y) else 0)
        - (1 - S.s j) / S.s j * (if x j = true then μ x * ∑ a, (S.net.p j a * r j a).toReal *
            S.killedTest r j y (S.liftC (S.forcedState j x a)) else 0) := by
    intro x
    rw [S.proj_column hA r hr j y x]
    by_cases hx : x j = true
    · have h0 : (if x = y then (if y j = true then (0 : ℝ) else μ y) else 0) = 0 := by
        split_ifs with h h'
        exacts [rfl, absurd (h ▸ hx) h', rfl]
      rw [ite_eq_left hx, ite_eq_left hx, h0]
      ring
    · rw [ite_eq_right hx, ite_eq_right hx, mul_zero, sub_zero]
      by_cases h : x = y
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hx, mul_one]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  unfold Qop colF sleeperColumn
  rw [Finset.sum_congr rfl fun x _ => key x, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

/-! ### The stacks -/

/-- The particle which the letter `a` at `j` delivers, as a drive. -/
def tailDrive (j : S.V) (a : S.A j) : S.V → ℕ :=
  fun k => if S.net.head j a = some k then 1 else 0

lemma p_eq_zero_of_head_self (j : S.V) (a : S.A j) (h : S.net.head j a = some j) :
    (S.net.p j a).toReal = 0 := by
  have h0 : (∑ b, if S.net.head j b = some j then (S.net.p j b).toReal else 0) = 0 :=
    S.zeroDiag j
  have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by
    split_ifs
    exacts [ENNReal.toReal_nonneg, le_rfl]).1 h0 a (Finset.mem_univ a)
  rwa [ite_eq_left h] at this

private lemma forced_start (x : S.V → Bool) (j : S.V) (a : S.A j) (hx : x j = true)
    (h : S.net.head j a ≠ some j) :
    S.forcedState j x a j = some 0 ∧
      Function.update (S.forcedState j x a) j none = S.start x (S.tailDrive j a) := by
  unfold forcedState tailDrive
  cases hh : S.net.head j a with
  | none =>
    refine ⟨by simp [emptyAt], funext fun k => ?_⟩
    rcases eq_or_ne k j with rfl | hk
    · simp [start, hx]
    · simp [start, emptyAt, ofPattern, Function.update_of_ne hk]
  | some l =>
    have hl : j ≠ l := fun e => h (by rw [hh, e])
    refine ⟨?_, funext fun k => ?_⟩
    · simp [addParticle, emptyAt, Function.update_of_ne hl]
    rcases eq_or_ne k j with rfl | hk
    · simp [start, hx, hl.symm]
    rcases eq_or_ne k l with rfl | hkl
    · cases hxk : x k <;>
        simp [start, addParticle, emptyAt, ofPattern, arrive, hxk, Function.update_of_ne hk]
    · simp [start, addParticle, emptyAt, ofPattern, Function.update_of_ne hk,
        Function.update_of_ne hkl, hkl.symm]

/-- One if no counted letter leads to `j`, zero otherwise. -/
private noncomputable def keepInd (j : S.V) (t : S.V → ℕ) (ω : Env S.A) : ℝ≥0∞ :=
  ∏ i, ∏ a, S.killW j i a ^ (outCount ω (S.arrivals t ω) i a).toNat

private lemma keepInd_le_one (j : S.V) (t : S.V → ℕ) (ω : Env S.A) : S.keepInd j t ω ≤ 1 :=
  Finset.prod_le_one fun i _ => Finset.prod_le_one fun a _ =>
    pow_le_one₀ zero_le (S.killW_le_one j i a)

/-- The reward of the drive `t` as a real number. -/
noncomputable def rewardR (w : ∀ k, S.A k → ℝ≥0) (t : S.V → ℕ) (ω : Env S.A) : ℝ :=
  (S.reward w ω (S.arrivals t ω)).toReal

private lemma rewardR_eq (w : ∀ k, S.A k → ℝ≥0) (t : S.V → ℕ) (ω : Env S.A) :
    S.rewardR w t ω
      = ∑ i, ∑ a, (w i a : ℝ) * ((outCount ω (S.arrivals t ω) i a).toNat : ℝ) := by
  have hfin : ∀ i a, (w i a : ℝ≥0∞) * ((outCount ω (S.arrivals t ω) i a).toNat : ℝ≥0∞) ≠ ⊤ :=
    fun i a => ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _)
  unfold rewardR reward
  rw [ENNReal.toReal_sum fun i _ => ENNReal.sum_ne_top.2 fun a _ => hfin i a]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_sum fun a _ => hfin i a]
  exact Finset.sum_congr rfl fun a _ => by
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast]

private lemma prod_weights (w : ∀ k, S.A k → ℝ≥0) (s : ℝ) (j : S.V) (t : S.V → ℕ)
    (ω : Env S.A) :
    ∏ i, ∏ a, (S.killW j i a * S.tiltW w s i a) ^ (outCount ω (S.arrivals t ω) i a).toNat
      = ENNReal.ofReal ((S.keepInd j t ω).toReal * Real.exp (-(s * S.rewardR w t ω))) := by
  have hk : S.keepInd j t ω ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (S.keepInd_le_one j t ω)
  have htilt : ∏ i, ∏ a, S.tiltW w s i a ^ (outCount ω (S.arrivals t ω) i a).toNat
      = ENNReal.ofReal (Real.exp (-(s * S.rewardR w t ω))) := by
    have e : -(s * S.rewardR w t ω)
        = ∑ i, ∑ a, ((outCount ω (S.arrivals t ω) i a).toNat : ℝ) * -(s * w i a) := by
      rw [S.rewardR_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun a _ => (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
    rfl
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hk, ← htilt]
  unfold keepInd
  simp only [mul_pow, Finset.prod_mul_distrib]

private lemma meas_final (hA : AllMeasurable S.net) (t : S.V → ℕ) :
    Measurable (S.finalBits t) := by
  have hev : Measurable fun p : (ℤ → Bool) × ℤ => p.1 p.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact Measurable.of_eval fun i =>
    hev.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp (hA.2.2.2.1 (S.int t))))

private lemma meas_bits0 : Measurable (bits0 : Env S.A → S.V → Bool) :=
  Measurable.of_eval fun i =>
    (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma law_prob (hShared : SharedUsed) : IsProbabilityMeasure S.law := by
  obtain ⟨-, -, -, -, -, -, -, -, hsel, -, -, -, -, -, -, -, -, hbs, -, -⟩ :=
    hShared.1 S (iidBits S.s)
  have hstat : Stationary (iidBits S.s) := hbs.1 S.s
  have := hstat.prob
  have : IsProbabilityMeasure S.net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (S.net.law (iidBits S.s)) := by unfold Net.law; infer_instance
  obtain ⟨hdet, -, hG⟩ := hsel hstat S.transient
  refine cond_isProbabilityMeasure ?_
  rw [hG]
  exact (ENNReal.ofReal_pos.2 hdet).ne'

/-- The bits after the drive have the law of the bits before it. -/
private lemma integral_final (hShared : SharedUsed) (hRest : RestUsed) (t : S.V → ℕ)
    (f : (S.V → Bool) → ℝ) :
    ∫ ω, f (S.finalBits t ω) ∂S.law = ∫ ω, f (bits0 ω) ∂S.law := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBit, -, -⟩ :=
    hShared.1 S (iidBits S.s)
  obtain ⟨-, -, -, hap, -⟩ := hRest S (iidBits S.s)
  have hst : Stationary (iidBits S.s) := hBit.1 S.s
  have hU : Measurable (S.net.U (S.int t) : Env S.A → Env S.A) := by
    have hshift : Measurable fun p : ((S.V → ℤ) × (S.V → ℤ)) × Env S.A =>
        shift p.1.1 p.1.2 p.2 :=
      measurable_from_prod_countable_right fun p =>
        ((ShiftsPreserve_holds S.net _ hst).1 p.1 p.2).measurable
    have hdL : Measurable fun p : (S.V → ℤ) × Env S.A => dL p.2.2 p.1 :=
      measurable_from_prod_countable_right fun z => AllMeas.measurable_dL z
    have hz : Measurable fun ω => S.net.zL ω (S.int t) := AllMeas.measurable_zL S.net _
    exact hshift.comp (((hdL.comp (hz.prodMk measurable_id)).prodMk hz).prodMk measurable_id)
  have hg : Measurable fun ω : Env S.A => f (bits0 ω) :=
    (measurable_of_countable f).comp S.meas_bits0
  have e : ∀ ω, f (S.finalBits t ω) = f (bits0 (S.net.U (S.int t) ω)) := by
    intro ω
    refine congrArg f (funext fun i => ?_)
    change ω.2 i (S.arrivals t ω i) = ω.2 i (S.arrivals t ω i + 0)
    rw [add_zero]
  have hmap : Measure.map (S.net.U (S.int t)) S.law = S.law := hap hst S.transient (S.int t)
  simp only [e]
  rw [← integral_map (f := fun ω => f (bits0 ω)) hU.aemeasurable hg.aestronglyMeasurable, hmap]

/-- The mean reward of one further particle at `k` is the mean reward of a walk from `k`. -/
theorem integral_addReward (hShared : SharedUsed) (hRest : RestUsed)
    (v : ∀ k, S.A k → ℝ≥0) (k : S.V) :
    ∫ ω, (S.addReward v k ω).toReal ∂S.law = S.walkReward v k := by
  have := S.law_prob hShared
  obtain ⟨hR, hF, -⟩ := integral_addReward_fixed hShared hRest S v k (fun _ => false)
  set g : (S.V → Bool) → ℝ := fun y => ∑ l, S.walkReward v l * Sys.num (y l) with hg
  have hgi : Integrable (fun ω => g (bits0 ω)) S.law := by
    refine (integrable_const (∑ y, |g y|)).mono'
      ((measurable_of_countable g).comp S.meas_bits0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun y => |g y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)
  have hsum : ∀ F : Env S.A → ℝ, Integrable F S.law →
      ∑ y, ∫ ω in {ω | bits0 ω = y}, F ω ∂S.law = ∫ ω, F ω ∂S.law := by
    intro F hFi
    have h := integral_iUnion_fintype (μ := S.law) (f := F)
      (s := fun y : S.V → Bool => {ω : Env S.A | bits0 ω = y})
      (fun y => S.meas_bits0 (measurableSet_singleton y))
      (fun a b hab => Set.disjoint_left.2 fun ω (ha : bits0 ω = a) (hb : bits0 ω = b) =>
        hab (ha.symm.trans hb)) (fun _ => hFi.integrableOn)
    have hu : (⋃ y : S.V → Bool, {ω : Env S.A | bits0 ω = y}) = Set.univ :=
      Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨bits0 ω, rfl⟩
    rw [hu, Measure.restrict_univ] at h
    exact h.symm
  have hy : ∀ y : S.V → Bool,
      ∫ ω in {ω | bits0 ω = y}, (S.addReward v k ω).toReal ∂S.law
        = (∫ ω in {ω | bits0 ω = y}, (S.walkReward v k + g (bits0 ω)) ∂S.law)
          - ∫ ω in {ω | bits0 ω = y}, g (S.finalBits (S.unit k) ω) ∂S.law := by
    intro y
    have hm : MeasurableSet {ω : Env S.A | bits0 ω = y} :=
      S.meas_bits0 (measurableSet_singleton y)
    rw [(integral_addReward_fixed hShared hRest S v k y).2.2]
    have e : ∫ ω in {ω | bits0 ω = y}, (S.walkReward v k + g (bits0 ω)) ∂S.law
        = ∫ ω in {ω | bits0 ω = y}, (S.walkReward v k + g y) ∂S.law :=
      setIntegral_congr_fun hm fun ω (hω : bits0 ω = y) => by simp only [hω]
    rw [e, setIntegral_const, smul_eq_mul, mul_comm]
  have hconst : Integrable (fun ω => S.walkReward v k + g (bits0 ω)) S.law :=
    (integrable_const _).add hgi
  have hFg : Integrable (fun ω => g (S.finalBits (S.unit k) ω)) S.law := hF
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun y _ => hy y
  rw [hsum _ hR, Finset.sum_sub_distrib, hsum _ hconst, hsum _ hFg,
    integral_add (integrable_const _) hgi, S.integral_final hShared hRest (S.unit k) g,
    integral_const, probReal_univ, one_smul] at h
  rw [h]
  ring

/-- One jump from `j`, then the walk from where it lands. -/
lemma walkReward_letters (w : ∀ k, S.A k → ℝ≥0) (j : S.V) :
    ∑ a, (S.net.p j a).toReal
        * ((w j a : ℝ) + (S.net.head j a).elim 0 (S.walkReward w))
      = S.walkReward w j := by
  have h1 := walkReward_step S w j
  have h2 : ∑ a, (S.net.p j a).toReal * (S.net.head j a).elim 0 (S.walkReward w)
      = ∑ l, S.net.P j l * S.walkReward w l := by
    have e : ∀ l, S.net.P j l * S.walkReward w l
        = ∑ a, if S.net.head j a = some l then (S.net.p j a).toReal * S.walkReward w l else 0 := by
      intro l
      change (∑ a, if S.net.head j a = some l then (S.net.p j a).toReal else 0) * _ = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [ite_mul, zero_mul]
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases S.net.head j a with
    | none => simp
    | some m => simp
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2]
  ring

/-- The difference `C_j(1) - C_j(t)` of the sleeper slice is nonnegative, and against an increasing
nonnegative test it is at most `t p_j` times the stationary mean of the test. -/
theorem sleeperColumn_diff (hShared : SharedUsed) (hRest : RestUsed) (hReal : LabelledRealizes)
    (hWeight : WeightFacts) (hNeg : PenaltyNeg) (w : ∀ k, S.A k → ℝ≥0) (t : ℝ≥0) (j : S.V)
    (μ : (S.V → Bool) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ : ∀ x, μ x ≤ S.law.real {ω | bits0 ω = x}) :
    (∀ y, S.sleeperColumn (S.tiltW w t) j μ y ≤ S.sleeperColumn (fun _ _ => 1) j μ y) ∧
    ∀ f : (S.V → Bool) → ℝ, Monotone f → (∀ y, 0 ≤ f y) →
      ∑ y, f y * (S.sleeperColumn (fun _ _ => 1) j μ y - S.sleeperColumn (S.tiltW w t) j μ y)
        ≤ t * S.walkReward w j * ∫ ω, f (bits0 ω) ∂S.law := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBit, -, -⟩ :=
    hShared.1 S (iidBits S.s)
  obtain ⟨-, hZ, -, -, -, -, -, -, -, hML⟩ := hRest S (iidBits S.s)
  have hst : Stationary (iidBits S.s) := hBit.1 S.s
  have := S.law_prob hShared
  have hAug : AugAdmissible := hWeight.1
  have hCem : CemeteryLaw := hWeight.2.1
  have ht : (0 : ℝ) ≤ t := t.coe_nonneg
  set π : (S.V → Bool) → ℝ := fun x => S.law.real {ω | bits0 ω = x} with hπ
  have hbm : ∀ x, MeasurableSet {ω : Env S.A | bits0 ω = x} := fun x =>
    S.meas_bits0 (measurableSet_singleton x)
  have hfm : ∀ (d : S.V → ℕ) (y : S.V → Bool),
      MeasurableSet {ω : Env S.A | S.finalBits d ω = y} := fun d y =>
    S.meas_final hA d (measurableSet_singleton y)
  -- the counts, the reward and the indicator
  have hcount : ∀ (d : S.V → ℕ) i a,
      Integrable (fun ω => (outCount ω (S.arrivals d ω) i a : ℝ)) S.law := fun d i a =>
    (hML S.net (iidBits S.s) hst S.transient (S.int d) i a).1
  have hJi : ∀ d : S.V → ℕ, Integrable (S.rewardR w d) S.law := by
    intro d
    rw [show S.rewardR w d = _ from funext fun ω => S.rewardR_eq w d ω]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => ?_
    have e : (fun ω => ((outCount ω (S.arrivals d ω) i a).toNat : ℝ))
        = fun ω => max (outCount ω (S.arrivals d ω) i a : ℝ) 0 := by
      funext ω
      rw [← Int.cast_natCast (R := ℝ), Int.toNat_eq_max, Int.cast_max, Int.cast_zero]
    refine Integrable.const_mul ?_ _
    rw [e]
    exact (hcount d i a).pos_part
  have hJ0 : ∀ d ω, 0 ≤ S.rewardR w d ω := fun d ω => ENNReal.toReal_nonneg
  set G : (S.V → ℕ) → Env S.A → ℝ := fun d ω => (S.keepInd j d ω).toReal with hGdef
  have hG0 : ∀ d ω, 0 ≤ G d ω := fun d ω => ENNReal.toReal_nonneg
  have hG1 : ∀ d ω, G d ω ≤ 1 := fun d ω => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (S.keepInd_le_one j d ω)
    rwa [ENNReal.toReal_one] at this
  have hGm : ∀ d, AEStronglyMeasurable (G d) S.law := by
    intro d
    have e : G d = fun ω => ∏ i, ∏ a, if S.net.head i a = some j then
        (if (outCount ω (S.arrivals d ω) i a : ℝ) ≤ 0 then (1 : ℝ) else 0) else 1 := by
      funext ω
      simp only [hGdef, keepInd, ENNReal.toReal_prod, ENNReal.toReal_pow]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun a _ => ?_
      unfold killW
      split_ifs with h h'
      · have : (outCount ω (S.arrivals d ω) i a).toNat = 0 :=
          Int.toNat_of_nonpos (by exact_mod_cast h')
        simp [this]
      · have : (outCount ω (S.arrivals d ω) i a).toNat ≠ 0 := fun c =>
          h' (by exact_mod_cast Int.toNat_eq_zero.1 c)
        simp [this]
      · simp
    rw [e]
    refine Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
      Finset.aestronglyMeasurable_fun_prod _ fun a _ => ?_
    split_ifs
    · exact ((Measurable.ite measurableSet_Iic measurable_const measurable_const :
        Measurable fun c : ℝ => if c ≤ 0 then (1 : ℝ) else 0).comp_aemeasurable
          (hcount d i a).aemeasurable).aestronglyMeasurable
    · exact aestronglyMeasurable_const
  set P : ℝ → (S.V → ℕ) → Env S.A → ℝ := fun s d ω =>
    G d ω * Real.exp (-(s * S.rewardR w d ω)) with hPdef
  have hPi : ∀ s : ℝ, 0 ≤ s → ∀ d, Integrable (P s d) S.law := by
    intro s hs d
    refine (integrable_const (1 : ℝ)).mono' ((hGm d).mul
      (Real.continuous_exp.comp_aestronglyMeasurable ((hJi d).1.const_mul s).neg))
      (Filter.Eventually.of_forall fun ω => ?_)
    have h1 : Real.exp (-(s * S.rewardR w d ω)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs (hJ0 d ω)))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG0 d ω) (Real.exp_pos _).le)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (hG1 d ω)).trans h1
  set E : (S.V → Bool) → S.A j → (S.V → Bool) → Set (Env S.A) := fun x a y =>
    {ω | bits0 ω = x} ∩ {ω | S.finalBits (S.tailDrive j a) ω = Function.update y j true}
    with hE
  -- the chain on the stacks
  have hkill : ∀ s : ℝ, 0 ≤ s → ∀ (x : S.V → Bool) (a : S.A j) (y : S.V → Bool),
      x j = true → y j = false → S.net.head j a ≠ some j →
      ∫ ω in E x a y, P s (S.tailDrive j a) ω ∂S.law
        = π x * S.killedTest (S.tiltW w s) j y (S.liftC (S.forcedState j x a)) := by
    intro s hs x a y hx hy ha
    have hr := S.tiltW_le_one w hs
    obtain ⟨hζ, hup⟩ := S.forced_start x j a hx ha
    have h1 := S.wlaw_column hAug hCem _ hr j y hy _ hζ
    rw [hup] at h1
    have h2 := hReal S (fun k b => S.killW j k b * S.tiltW w s k b)
      (fun k b => mul_le_one' (S.killW_le_one j k b) (hr k b)) x (Function.update y j true)
      (S.tailDrive j a)
    rw [h1] at h2
    simp only [S.prod_weights] at h2
    have h3 := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (S.killedTest_nonneg hAug _ hr j y _)] at h3
    refine Eq.trans ?_ h3
    exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => mul_nonneg (hG0 _ ω) (Real.exp_pos _).le)
      (hPi s hs _).1.restrict
  set c : (S.V → Bool) → S.A j → ℝ := fun x a => μ x / π x * (S.net.p j a).toReal with hc
  have hπ0 : ∀ x, 0 ≤ π x := fun x => measureReal_nonneg
  have hc0 : ∀ x a, 0 ≤ c x a := fun x a =>
    mul_nonneg (div_nonneg (hμ0 x) (hπ0 x)) ENNReal.toReal_nonneg
  have hcol : ∀ s : ℝ, 0 ≤ s → ∀ y : S.V → Bool, y j = false →
      S.sleeperColumn (S.tiltW w s) j μ y
        = ∑ x, if x j = true then ∑ a, c x a * (Real.exp (-(s * w j a))
            * ∫ ω in E x a y, P s (S.tailDrive j a) ω ∂S.law) else 0 := by
    intro s hs y hy
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    swap
    · rfl
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have htw : (S.net.p j a * S.tiltW w s j a).toReal
        = (S.net.p j a).toReal * Real.exp (-(s * w j a)) := by
      rw [ENNReal.toReal_mul, tiltW, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [htw]
    by_cases ha : S.net.head j a = some j
    · simp [hc, S.p_eq_zero_of_head_self j a ha]
    rw [hkill s hs x a y hx hy ha]
    have hdiv : μ x / π x * π x = μ x := div_mul_cancel_of_imp fun h =>
      le_antisymm ((hμ x).trans_eq h) (hμ0 x)
    simp only [hc]
    linear_combination (-((S.net.p j a).toReal * Real.exp (-(s * w j a))
      * S.killedTest (S.tiltW w s) j y (S.liftC (S.forcedState j x a)))) * hdiv
  have htrue : ∀ (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) → ∀ y : S.V → Bool, y j = true →
      S.sleeperColumn r j μ y = 0 := by
    intro r hr y hy
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs
    swap
    · rfl
    rw [Finset.sum_eq_zero fun a _ => by
      rw [S.killedTest_of_true hAug r hr j y hy, mul_zero], mul_zero]
  -- the difference
  set H : S.A j → Env S.A → ℝ := fun a ω => G (S.tailDrive j a) ω
    * (1 - Real.exp (-(t * ((w j a : ℝ) + S.rewardR w (S.tailDrive j a) ω)))) with hH
  have hPH : ∀ a ω, H a ω = P 0 (S.tailDrive j a) ω
      - Real.exp (-(t * w j a)) * P t (S.tailDrive j a) ω := by
    intro a ω
    have e : Real.exp (-(t * ((w j a : ℝ) + S.rewardR w (S.tailDrive j a) ω)))
        = Real.exp (-(t * w j a)) * Real.exp (-(t * S.rewardR w (S.tailDrive j a) ω)) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [hH, hPdef, e, zero_mul, neg_zero, Real.exp_zero]
    ring
  have hHi : ∀ a, Integrable (H a) S.law := fun a => by
    rw [show H a = _ from funext (hPH a)]
    exact (hPi 0 le_rfl _).sub ((hPi t ht _).const_mul _)
  have hu : ∀ a ω, 0 ≤ (t : ℝ) * ((w j a : ℝ) + S.rewardR w (S.tailDrive j a) ω) := fun a ω =>
    mul_nonneg ht (add_nonneg (w j a).coe_nonneg (hJ0 _ ω))
  have hH0 : ∀ a ω, 0 ≤ H a ω := fun a ω =>
    mul_nonneg (hG0 _ ω) (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (hu a ω))))
  have hHle : ∀ a ω, H a ω ≤ t * ((w j a : ℝ) + S.rewardR w (S.tailDrive j a) ω) := by
    intro a ω
    have h1 := Real.add_one_le_exp (-(t * ((w j a : ℝ) + S.rewardR w (S.tailDrive j a) ω)))
    have h2 : 1 - Real.exp (-(t * ((w j a : ℝ) + S.rewardR w (S.tailDrive j a) ω)))
        ≤ t * ((w j a : ℝ) + S.rewardR w (S.tailDrive j a) ω) := by linarith
    refine (mul_le_of_le_one_left ?_ (hG1 _ ω)).trans h2
    exact sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (hu a ω)))
  have hone : S.tiltW w 0 = fun _ _ => 1 := S.tiltW_zero w
  have hdiff : ∀ y : S.V → Bool, y j = false →
      S.sleeperColumn (fun _ _ => 1) j μ y - S.sleeperColumn (S.tiltW w t) j μ y
        = ∑ x, if x j = true then ∑ a, c x a * ∫ ω in E x a y, H a ω ∂S.law else 0 := by
    intro y hy
    rw [← hone, hcol 0 le_rfl y hy, hcol t ht y hy, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    swap
    · rw [sub_zero]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_sub]
    refine congrArg _ ?_
    simp only [hPH]
    rw [integral_sub (hPi 0 le_rfl _).integrableOn ((hPi t ht _).const_mul _).integrableOn,
      integral_const_mul, zero_mul, neg_zero, Real.exp_zero, one_mul]
  refine ⟨fun y => ?_, fun f hf hf0 => ?_⟩
  · cases hy : y j
    swap
    · rw [htrue _ (S.tiltW_le_one w ht) y hy, htrue _ (fun _ _ => le_rfl) y hy]
    rw [← sub_nonneg, hdiff y hy]
    refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    swap
    · exact le_rfl
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (hc0 x a) (integral_nonneg fun ω => hH0 a ω)
  set m : ℝ := ∫ ω, f (bits0 ω) ∂S.law with hm
  set g : S.A j → Env S.A → ℝ := fun a ω => f (S.finalBits (S.tailDrive j a) ω)
    * (t * ((w j a : ℝ) + S.rewardR w (S.tailDrive j a) ω)) with hg
  have hfb : ∀ d : S.V → ℕ, Integrable (fun ω => f (S.finalBits d ω)) S.law := by
    intro d
    refine (integrable_const (∑ y, f y)).mono'
      ((measurable_of_countable f).comp (S.meas_final hA d)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
    exact Finset.single_le_sum (f := f) (fun _ _ => hf0 _) (Finset.mem_univ _)
  have hfJ : ∀ d : S.V → ℕ,
      Integrable (fun ω => S.rewardR w d ω * f (S.finalBits d ω)) S.law := by
    intro d
    refine (hJi d).mul_bdd (c := ∑ y, f y) (hfb d).1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
    exact Finset.single_le_sum (f := f) (fun _ _ => hf0 _) (Finset.mem_univ _)
  have hge : ∀ a ω, g a ω = t * (w j a : ℝ) * f (S.finalBits (S.tailDrive j a) ω)
      + t * (S.rewardR w (S.tailDrive j a) ω * f (S.finalBits (S.tailDrive j a) ω)) := by
    intro a ω
    simp only [hg]
    ring
  have hgi : ∀ a, Integrable (g a) S.law := fun a => by
    rw [show g a = _ from funext (hge a)]
    exact ((hfb _).const_mul _).add ((hfJ _).const_mul _)
  have hg0 : ∀ a ω, 0 ≤ g a ω := fun a ω => mul_nonneg (hf0 _) (hu a ω)
  -- one letter from one pattern
  have hstep : ∀ (x : S.V → Bool) (a : S.A j),
      ∑ y, (if y j = false then f y * ∫ ω in E x a y, H a ω ∂S.law else 0)
        ≤ ∫ ω in {ω | bits0 ω = x}, g a ω ∂S.law := by
    intro x a
    set F : (S.V → Bool) → Env S.A → ℝ := fun y ω => if y j = false then
      {ω | S.finalBits (S.tailDrive j a) ω = Function.update y j true}.indicator
        (fun ω => f y * H a ω) ω else 0 with hF
    have hFi : ∀ y, Integrable (F y) (S.law.restrict {ω | bits0 ω = x}) := by
      intro y
      simp only [hF]
      split_ifs
      exacts [(((hHi a).const_mul _).indicator (hfm _ _)).restrict, integrable_zero _ _ _]
    have e : ∀ y, (if y j = false then f y * ∫ ω in E x a y, H a ω ∂S.law else 0)
        = ∫ ω in {ω | bits0 ω = x}, F y ω ∂S.law := by
      intro y
      simp only [hF]
      split_ifs
      · rw [setIntegral_indicator (hfm _ _), integral_const_mul]
      · rw [integral_zero]
    simp only [e]
    rw [← integral_finsetSum _ fun y _ => hFi y]
    refine integral_mono (integrable_finsetSum _ fun y _ => hFi y) (hgi a).restrict fun ω => ?_
    set z := S.finalBits (S.tailDrive j a) ω with hz
    have hbound : ∑ y, F y ω ≤ f z * H a ω := by
      set y0 := Function.update z j false with hy0
      have h0 : ∀ y, y ≠ y0 → F y ω = 0 := by
        intro y hne
        simp only [hF]
        split_ifs with h
        swap
        · rfl
        rw [Set.indicator_of_notMem]
        intro c
        change z = Function.update y j true at c
        refine hne ?_
        rw [hy0, c, Function.update_idem, ← h, Function.update_eq_self]
      rw [Finset.sum_eq_single y0 (fun y _ hne => h0 y hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      have hfz : 0 ≤ f z * H a ω := mul_nonneg (hf0 _) (hH0 a ω)
      simp only [hF]
      split_ifs
      swap
      · exact hfz
      by_cases hmem : z = Function.update y0 j true
      · rw [Set.indicator_of_mem (show ω ∈ {ω | S.finalBits (S.tailDrive j a) ω
          = Function.update y0 j true} from hmem)]
        refine mul_le_mul_of_nonneg_right (hf fun k => ?_) (hH0 a ω)
        rcases eq_or_ne k j with rfl | hk
        · simp [hy0]
        · simp [hy0, Function.update_of_ne hk]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | S.finalBits (S.tailDrive j a) ω
          = Function.update y0 j true} from hmem)]
        exact hfz
    exact hbound.trans (mul_le_mul_of_nonneg_left (hHle a ω) (hf0 _))
  -- the sum over the patterns
  have hfib : ∀ a, ∑ x, ∫ ω in {ω | bits0 ω = x}, g a ω ∂S.law = ∫ ω, g a ω ∂S.law := by
    intro a
    simp only [← fun x => integral_indicator (μ := S.law) (f := g a) (hbm x)]
    rw [← integral_finsetSum _ fun x _ => (hgi a).indicator (hbm x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp [Set.indicator_apply]
  have hmean : ∀ a, ∫ ω, g a ω ∂S.law
      ≤ t * (((w j a : ℝ) + (S.net.head j a).elim 0 (S.walkReward w)) * m) := by
    intro a
    have hJm : ∫ ω, S.rewardR w (S.tailDrive j a) ω ∂S.law
        = (S.net.head j a).elim 0 (S.walkReward w) := by
      cases hh : S.net.head j a with
      | none =>
        have hd : S.tailDrive j a = 0 := by
          funext k
          simp [tailDrive, hh]
        refine integral_eq_zero_of_ae ?_
        have hGev : ∀ᵐ ω ∂S.law, ω ∈ S.net.Gev := ae_cond_mem hA.2.1
        filter_upwards [hGev] with ω hω
        have h0 : S.arrivals (S.tailDrive j a) ω = 0 := by
          have hl : IsLeast {z | S.int (S.tailDrive j a) ≤ S.net.H ω z} 0 := by
            rw [hd]
            exact hZ ω hω
          have hex : ∃ z, IsLeast {z | S.int (S.tailDrive j a) ≤ S.net.H ω z} z := ⟨0, hl⟩
          unfold arrivals Net.zL least
          rw [dite_eq_left hex]
          exact hex.choose_spec.unique hl
        change S.rewardR w (S.tailDrive j a) ω = 0
        rw [S.rewardR_eq, h0]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => ?_
        have : outCount ω 0 i b = 0 := by
          simp [outCount, dL, ArwStacks.count]
        simp [this]
      | some k =>
        have hd : S.tailDrive j a = S.unit k := by
          funext l
          simp [tailDrive, hh, unit, Pi.single_apply, eq_comm]
        rw [hd]
        exact S.integral_addReward hShared hRest w k
    have hneg : ∫ ω, S.rewardR w (S.tailDrive j a) ω * f (S.finalBits (S.tailDrive j a) ω) ∂S.law
        ≤ (∫ ω, S.rewardR w (S.tailDrive j a) ω ∂S.law) * m := by
      have h := (hNeg S w (S.tailDrive j a) f hf).2
      rw [S.integral_final hShared hRest (S.tailDrive j a) f] at h
      exact h
    rw [hJm] at hneg
    simp only [hge]
    rw [integral_add ((hfb _).const_mul _) ((hfJ _).const_mul _), integral_const_mul,
      integral_const_mul, S.integral_final hShared hRest (S.tailDrive j a) f, ← hm]
    have := mul_le_mul_of_nonneg_left hneg ht
    linear_combination this
  have hlhs : ∑ y, f y * (S.sleeperColumn (fun _ _ => 1) j μ y
        - S.sleeperColumn (S.tiltW w t) j μ y)
      = ∑ x, if x j = true then ∑ a, c x a *
          ∑ y, (if y j = false then f y * ∫ ω in E x a y, H a ω ∂S.law else 0) else 0 := by
    have e : ∀ y, f y * (S.sleeperColumn (fun _ _ => 1) j μ y
          - S.sleeperColumn (S.tiltW w t) j μ y)
        = ∑ x, if x j = true then ∑ a, c x a *
            (if y j = false then f y * ∫ ω in E x a y, H a ω ∂S.law else 0) else 0 := by
      intro y
      cases hy : y j
      · rw [hdiff y hy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x j = true
        · rw [ite_eq_left hx, ite_eq_left hx, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [ite_eq_left rfl]; ring
        · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]
      · rw [htrue _ (S.tiltW_le_one w ht) y hy, htrue _ (fun _ _ => le_rfl) y hy, sub_self,
          mul_zero]
        simp
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    · rw [Finset.sum_const_zero]
  have hle : ∀ x : S.V → Bool, (if x j = true then ∑ a, c x a *
        ∑ y, (if y j = false then f y * ∫ ω in E x a y, H a ω ∂S.law else 0) else 0)
      ≤ ∑ a, (S.net.p j a).toReal * ∫ ω in {ω | bits0 ω = x}, g a ω ∂S.law := by
    intro x
    have h0 : ∀ a, 0 ≤ ∫ ω in {ω | bits0 ω = x}, g a ω ∂S.law := fun a =>
      integral_nonneg fun ω => hg0 a ω
    split_ifs
    swap
    · exact Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (h0 a)
    refine Finset.sum_le_sum fun a _ => ?_
    refine (mul_le_mul_of_nonneg_left (hstep x a) (hc0 x a)).trans
      (mul_le_mul_of_nonneg_right ?_ (h0 a))
    refine mul_le_of_le_one_left ENNReal.toReal_nonneg (div_le_one_of_le₀ (hμ x) (hπ0 x))
  rw [hlhs]
  refine (Finset.sum_le_sum fun x _ => hle x).trans ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hfib]
  refine (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (hmean a) ENNReal.toReal_nonneg).trans (le_of_eq ?_)
  rw [← S.walkReward_letters w j, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

end Sys
end ArwLower
