import Hyperuniformity.PenaltyTwoPay
import Hyperuniformity.MeanLower
import Hyperuniformity.ForcedIdentity

/-!
# The reward of a jump and the bound `eq:twopay`

`ℓ_j(ζ)` is the mean `v`-reward, over fresh instructions, of one particle which jumps from `j`
into the stable bits `ζ`, the first jump included. It is nonnegative and increasing in `ζ`, its
stationary mean is `q_j`, and against the sleeper part `C_j` of the projection it gives
`eq:twopay`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys)
/-- The total `v`-reward of the jumps which the drive `t` causes. -/
noncomputable def jumpReward (v : ∀ k, S.A k → ℝ≥0) (t : S.V → ℤ) (ω : Env S.A) : ℝ≥0∞ :=
  ∑ i, ∑' n : ℕ, if (n : ℝ≥0∞) < jumps S.net t i ω then (v i (ω.1 i (n + 1)) : ℝ≥0∞) else 0

lemma measurable_jumpReward (v : ∀ k, S.A k → ℝ≥0) (t : S.V → ℤ) :
    Measurable (S.jumpReward v t) := by
  refine Finset.measurable_sum _ fun i _ => Measurable.tsum fun n => ?_
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_jumps S.net t i)) ?_
    measurable_const
  exact (measurable_of_finite fun a => (v i a : ℝ≥0∞)).comp
    ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst))

private lemma jumpReward_mono (v : ∀ k, S.A k → ℝ≥0) (t : S.V → ℤ) (ω : Env S.A)
    {x y : S.V → Bool} (h : x ≤ y) :
    S.jumpReward v t (setBits x ω) ≤ S.jumpReward v t (setBits y ω) := by
  refine Finset.sum_le_sum fun i _ => ENNReal.tsum_le_tsum fun n => ?_
  by_cases hn : (n : ℝ≥0∞) < jumps S.net t i (setBits x ω)
  · rw [ite_eq_left hn, ite_eq_left (hn.trans_le (jumps_mono S.net t i ω h))]
    exact le_rfl
  · rw [ite_eq_right hn]
    exact zero_le

lemma jumpReward_future (v : ∀ k, S.A k → ℝ≥0) (t : S.V → ℤ) (x : S.V → Bool)
    (ω : Env S.A) :
    S.jumpReward v t (setBits x (unfut (Chain.fwd ω))) = S.jumpReward v t (setBits x ω) := by
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun n => ?_
  have e : (setBits x (unfut (Chain.fwd ω))).1 i (n + 1) = (setBits x ω).1 i (n + 1) := by
    change ω.1 i (((((n : ℤ) + 1).toNat - 1 : ℕ) : ℤ) + 1) = ω.1 i ((n : ℤ) + 1)
    congr 2
  rw [jumps_future, e]

private lemma sum_count {α : Type*} [Fintype α] [DecidableEq α] (s : ℤ → α) (f : α → ℝ≥0∞)
    (m : ℕ) :
    ∑ a, f a * ((ArwStacks.count s {a} (m : ℤ)).toNat : ℝ≥0∞)
      = ∑ n ∈ Finset.range m, f (s (n + 1)) := by
  have h : ∀ a, ArwStacks.count s {a} (m : ℤ)
      = ((∑ n ∈ Finset.range m, if s (n + 1) = a then 1 else 0 : ℕ) : ℤ) := by
    intro a
    induction m with
    | zero => simp [ArwStacks.count]
    | succ m ih =>
      rw [Nat.cast_add m, Nat.cast_one, CountCocycle_holds s {a} (m : ℤ) 1, ih,
        Finset.sum_range_succ, Nat.cast_add (∑ n ∈ Finset.range m, _)]
      congr 1
      unfold ArwStacks.count
      rw [show Finset.Ioc (0 : ℤ) 1 = {1} from rfl, show Finset.Ioc (1 : ℤ) 0 = ∅ from rfl,
        Finset.sum_singleton, Finset.sum_empty, sub_zero]
      by_cases hs : s ((m : ℤ) + 1) = a <;> simp [hs]
  simp only [h, Int.toNat_natCast]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

private lemma tsum_lt_natCast (f : ℕ → ℝ≥0∞) (m : ℕ) :
    ∑' n : ℕ, (if (n : ℝ≥0∞) < (m : ℝ≥0∞) then f n else 0) = ∑ n ∈ Finset.range m, f n := by
  rw [tsum_eq_sum (s := Finset.range m)]
  · refine Finset.sum_congr rfl fun n hn => ite_eq_left ?_
    exact_mod_cast Finset.mem_range.1 hn
  · intro n hn
    refine ite_eq_right fun h => hn (Finset.mem_range.2 ?_)
    exact_mod_cast h

/-- Under the law of the stacks `jumpReward` is the reward of the stabilization. -/
lemma jumpReward_ae (hShared : SharedUsed) (hRest : RestUsed)
    (v : ∀ k, S.A k → ℝ≥0) (d : S.V → ℕ) :
    ∀ᵐ ω ∂S.law, S.jumpReward v (S.int d) ω = S.reward v ω (S.arrivals d ω) := by
  obtain ⟨hA, -, -, -, hLE, -, -, -, -, -, -, -, -, -, -, -, -, hbs, -, -⟩ :=
    hShared.1 S (iidBits S.s)
  obtain ⟨-, hZ, -, -⟩ := hRest S (iidBits S.s)
  have hst : Stationary (iidBits S.s) := hbs.1 S.s
  have h1 : ∀ᵐ ω ∂S.law, ω ∈ S.net.Gev := ae_cond_mem hA.2.1
  have h2 : ∀ᵐ ω ∂S.law, ∀ t : S.V → ℤ, ∃ z, IsLeast {z | t ≤ S.net.H ω z} z :=
    cond_absolutelyContinuous.ae_le ((hLE hst S.transient).mono fun ω h t => (h t).2.2)
  have ht : (0 : S.V → ℤ) ≤ S.int d := fun i => Int.natCast_nonneg _
  filter_upwards [h1, h2] with ω hω hex
  obtain ⟨z, hz⟩ := hex (S.int d)
  have hzL : S.arrivals d ω = z := by
    have h : ∃ z, IsLeast {z | S.int d ≤ S.net.H ω z} z := ⟨z, hz⟩
    unfold Sys.arrivals Net.zL least
    rw [dite_eq_left h]
    exact h.choose_spec.unique hz
  have hz0 : 0 ≤ z := (hZ ω hω).2 (show (0 : S.V → ℤ) ≤ S.net.H ω z from ht.trans hz.1)
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj : jumps S.net (S.int d) i ω = ((dL ω.2 z i).toNat : ℝ≥0∞) := by
    refine le_antisymm ((iInf_le _ z).trans_eq (ite_eq_left ⟨hz0, hz.1⟩)) (le_iInf fun y => ?_)
    split_ifs with hy
    swap
    · exact le_top
    have h3 : dL ω.2 z i ≤ dL ω.2 y i :=
      sub_le_sub_right (Compare.dep_mono _ (hz.2 hy.2)) (dep ω.2 0) i
    exact_mod_cast Int.toNat_le_toNat h3
  have hd : 0 ≤ dL ω.2 z i := by
    have h := (hZ ω hω).2 (show (0 : S.V → ℤ) ≤ S.net.H ω z from ht.trans hz.1)
    have hm : dep ω.2 0 ≤ dep ω.2 z := Compare.dep_mono _ h
    exact sub_nonneg.2 (hm i)
  have hc : ∀ a, outCount ω (S.arrivals d ω) i a
      = ArwStacks.count (ω.1 i) {a} ((dL ω.2 z i).toNat : ℤ) := by
    intro a
    rw [hzL, Int.toNat_of_nonneg hd]
    rfl
  simp only [hj, hc, tsum_lt_natCast]
  exact (sum_count (ω.1 i) (fun a => (v i a : ℝ≥0∞)) _).symm

/-- The mean `v`-reward of one particle added at `k` to the bits `y`, over fresh instructions. -/
noncomputable def freshReward (v : ∀ k, S.A k → ℝ≥0) (k : S.V) (y : S.V → Bool) : ℝ≥0∞ :=
  ∫⁻ ω, S.jumpReward v (S.int (S.unit k)) (setBits y ω) ∂S.net.law (iidBits S.s)

theorem monotone_freshReward (v : ∀ k, S.A k → ℝ≥0) (k : S.V) :
    Monotone (S.freshReward v k) := fun _ _ h =>
  lintegral_mono fun ω => S.jumpReward_mono v _ ω h

private lemma isProb (hShared : SharedUsed) : IsProbabilityMeasure S.law := by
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

private lemma meas_unfut : Measurable (unfut (B := S.A)) := by
  refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
    (Measurable.of_eval fun i => Measurable.of_eval fun n => ?_)
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma meas_bits : Measurable (bits0 : Env S.A → S.V → Bool) :=
  Measurable.of_eval fun i =>
    (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma walkReward_nn (hShared : SharedUsed) (hRest : RestUsed)
    (v : ∀ k, S.A k → ℝ≥0) (k : S.V) : 0 ≤ S.walkReward v k := by
  rw [← S.integral_addReward hShared hRest v k]
  exact integral_nonneg fun _ => ENNReal.toReal_nonneg

private lemma letter_nn (hShared : SharedUsed) (hRest : RestUsed)
    (v : ∀ k, S.A k → ℝ≥0) (j : S.V) (a : S.A j) :
    0 ≤ (v j a : ℝ) + (S.net.head j a).elim 0 (S.walkReward v) := by
  refine add_nonneg (NNReal.coe_nonneg _) ?_
  cases S.net.head j a with
  | none => exact le_rfl
  | some k => exact S.walkReward_nn hShared hRest v k

/-- The stationary mean of the reward over fresh instructions is `q_k`. -/
lemma lintegral_freshReward (hShared : SharedUsed) (hRest : RestUsed)
    (v : ∀ k, S.A k → ℝ≥0) (k : S.V) :
    ∫⁻ ω, S.freshReward v k (bits0 ω) ∂S.law = ENNReal.ofReal (S.walkReward v k) := by
  have := S.isProb hShared
  have hF : FreshFutureIID S.net := (hRest S (iidBits S.s)).1
  set t := S.int (S.unit k) with ht
  have hΦ : Measurable fun p : (S.V → Bool) × Chain.Fwd S.A =>
      S.jumpReward v t (setBits p.1 (unfut p.2)) :=
    measurable_from_prod_countable_right
      (f := fun p : (S.V → Bool) × Chain.Fwd S.A => S.jumpReward v t (setBits p.1 (unfut p.2)))
      fun x => ((S.measurable_jumpReward v t).comp (measurable_setBits x)).comp S.meas_unfut
  have h := lintegral_fresh S hF _ hΦ
  simp only [jumpReward_future, setBits_self] at h
  change ∫⁻ ω, ∫⁻ ω', S.jumpReward v t (setBits (bits0 ω) ω') ∂S.net.law (iidBits S.s) ∂S.law = _
  rw [← h]
  have hae : ∀ᵐ ω ∂S.law, S.jumpReward v t ω
      = ENNReal.ofReal (S.addReward v k ω).toReal := by
    filter_upwards [S.jumpReward_ae hShared hRest v (S.unit k)] with ω hω
    rw [ht, hω, Sys.addReward, ENNReal.ofReal_toReal]
    exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun a _ =>
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _)
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal
      (integral_addReward_fixed hShared hRest S v k fun _ => false).1
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg),
    S.integral_addReward hShared hRest]

/-- `ℓ_j(y)`: the first jump from `j`, then the particle added where it lands. -/
noncomputable def ell (v : ∀ k, S.A k → ℝ≥0) (j : S.V) (y : S.V → Bool) : ℝ≥0∞ :=
  ∑ a, S.net.p j a * (v j a + (S.net.head j a).elim 0 fun k => S.freshReward v k y)

theorem monotone_ell (v : ∀ k, S.A k → ℝ≥0) (j : S.V) : Monotone (S.ell v j) := by
  intro x y h
  refine Finset.sum_le_sum fun a _ => mul_le_mul' le_rfl (add_le_add le_rfl ?_)
  cases S.net.head j a with
  | none => simp
  | some k => simpa only [Option.elim_some] using S.monotone_freshReward v k h

/-- The stationary mean of `ℓ_j` is `q_j`. -/
theorem lintegral_ell (hShared : SharedUsed) (hRest : RestUsed) (v : ∀ k, S.A k → ℝ≥0)
    (j : S.V) : ∫⁻ ω, S.ell v j (bits0 ω) ∂S.law = ENNReal.ofReal (S.walkReward v j) := by
  have := S.isProb hShared
  have hm : ∀ a, Measurable fun ω : Env S.A =>
      (S.net.head j a).elim 0 fun k => S.freshReward v k (bits0 ω) := fun a =>
    (measurable_of_finite fun y => (S.net.head j a).elim 0 fun k => S.freshReward v k y).comp
      S.meas_bits
  have hterm : ∀ a, ∫⁻ ω, S.net.p j a
        * (v j a + (S.net.head j a).elim 0 fun k => S.freshReward v k (bits0 ω)) ∂S.law
      = ENNReal.ofReal ((S.net.p j a).toReal
          * ((v j a : ℝ) + (S.net.head j a).elim 0 (S.walkReward v))) := by
    intro a
    rw [lintegral_const_mul _ (show Measurable fun ω : Env S.A => (v j a : ℝ≥0∞)
        + (S.net.head j a).elim 0 fun k => S.freshReward v k (bits0 ω) from
        measurable_const.add (hm a)),
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top (S.net.p j) a)]
    congr 1
    cases S.net.head j a with
    | none => simp
    | some k =>
      simp only [Option.elim_some]
      rw [S.lintegral_freshReward hShared hRest,
        ENNReal.ofReal_add (NNReal.coe_nonneg _) (S.walkReward_nn hShared hRest v k),
        ENNReal.ofReal_coe_nnreal]
  unfold ell
  rw [lintegral_finsetSum _ fun a _ =>
      (show Measurable fun ω : Env S.A => S.net.p j a
          * (v j a + (S.net.head j a).elim 0 fun k => S.freshReward v k (bits0 ω)) from
        (measurable_const.add (hm a)).const_mul _),
    Finset.sum_congr rfl fun a _ => hterm a,
    ← ENNReal.ofReal_sum_of_nonneg fun a _ =>
      mul_nonneg ENNReal.toReal_nonneg (S.letter_nn hShared hRest v j a),
    S.walkReward_letters]

/-- The column `piCol` is the law of the bits. -/
lemma law_bits_eq_piCol (hA : AugAdmissible) (x : S.V → Bool) :
    S.law {ω | bits0 ω = x} = ENNReal.ofReal (S.piCol x) := by
  rw [S.law_bits, S.piCol_eq_law hA]
  exact congrArg _ (lawFrom_eq_stab' S.chainData_admissible _ x)

private lemma sleeperColumn_nonneg (hA : AugAdmissible) (r : ∀ i, S.A i → ℝ≥0∞)
    (hr : ∀ i a, r i a ≤ 1) (j : S.V) (μ : (S.V → Bool) → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (y : S.V → Bool) : 0 ≤ S.sleeperColumn r j μ y := by
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact mul_nonneg (hμ x) (Finset.sum_nonneg fun a _ =>
      mul_nonneg ENNReal.toReal_nonneg (S.killedTest_nonneg hA r hr j y _))
  · exact le_rfl

private lemma sleeperColumn_le (hA : AugAdmissible) (r : ∀ i, S.A i → ℝ≥0∞)
    (hr : ∀ i a, r i a ≤ 1) (j : S.V) (μ ν : (S.V → Bool) → ℝ) (h : ∀ x, μ x ≤ ν x)
    (y : S.V → Bool) : S.sleeperColumn r j μ y ≤ S.sleeperColumn r j ν y := by
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_right (h x) (Finset.sum_nonneg fun a _ =>
      mul_nonneg ENNReal.toReal_nonneg (S.killedTest_nonneg hA r hr j y _))
  · exact le_rfl

/-- At a state which the stationary law does not charge the unweighted sleeper column
vanishes. -/
lemma sleeperColumn_eq_zero (hWeight : WeightFacts) (j : S.V)
    (μ : (S.V → Bool) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ : ∀ x, μ x ≤ S.piCol x)
    (y : S.V → Bool) (hy : S.piCol y = 0) : S.sleeperColumn (fun _ _ => 1) j μ y = 0 := by
  have hA : AugAdmissible := hWeight.1
  have h1 : ∀ (i : S.V) (a : S.A i), (1 : ℝ≥0∞) ≤ 1 := fun _ _ => le_rfl
  have hK : S.Kz (fun _ _ => 1) S.piCol := hWeight.2.2.2.2.1 S _ h1
  have hQ : 0 ≤ S.Qop (fun _ _ => 1) j S.piCol y := by
    refine hK.proj j (S.ind y) fun ζ _ => ?_
    unfold ind
    split_ifs <;> norm_num
  rw [S.Qop_eq_sleeperColumn hA _ h1, hy, ite_self, zero_sub, neg_nonneg] at hQ
  have hs : 0 < (1 - S.s j) / S.s j := div_pos (sub_pos.2 (S.s_lt j)) (S.s_pos j)
  exact le_antisymm ((S.sleeperColumn_le hA _ h1 j μ _ hμ y).trans
      (nonpos_of_mul_nonpos_right hQ hs))
    (S.sleeperColumn_nonneg hA _ h1 j μ hμ0 y)

private lemma tiltW_le (w : ∀ k, S.A k → ℝ≥0) (t : ℝ≥0) (i : S.V) (a : S.A i) :
    S.tiltW w t i a ≤ 1 :=
  ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

/-- The mean reward of one further particle at fixed bits `y` is `freshReward`, times the mass
of `y`. -/
theorem setLIntegral_addReward (hShared : SharedUsed) (hRest : RestUsed)
    (v : ∀ k, S.A k → ℝ≥0) (k : S.V) (y : S.V → Bool) :
    ∫⁻ ω in {ω | bits0 ω = y}, S.addReward v k ω ∂S.law
      = S.law {ω | bits0 ω = y} * S.freshReward v k y := by
  have := S.isProb hShared
  set t := S.int (S.unit k) with ht
  set g : (S.V → Bool) → ℝ≥0∞ := fun x => if x = y then 1 else 0 with hg
  have hΦ : Measurable fun p : (S.V → Bool) × Chain.Fwd S.A =>
      g p.1 * S.jumpReward v t (setBits p.1 (unfut p.2)) :=
    measurable_from_prod_countable_right
      (f := fun p : (S.V → Bool) × Chain.Fwd S.A =>
        g p.1 * S.jumpReward v t (setBits p.1 (unfut p.2)))
      fun x => (((S.measurable_jumpReward v t).comp (measurable_setBits x)).comp
        S.meas_unfut).const_mul (g x)
  have h := lintegral_fresh S (hRest S (iidBits S.s)).1 _ hΦ
  simp only [jumpReward_future, setBits_self] at h
  have hsm : MeasurableSet {ω : Env S.A | bits0 ω = y} := S.meas_bits (measurableSet_singleton y)
  have hind : ∀ (ω : Env S.A) (c : ℝ≥0∞),
      g (bits0 ω) * c = {ω : Env S.A | bits0 ω = y}.indicator (fun _ => c) ω := by
    intro ω c
    by_cases hω : bits0 ω = y <;> simp [hg, hω]
  have hR : ∀ ω : Env S.A, ∫⁻ ω', g (bits0 ω) * S.jumpReward v t (setBits (bits0 ω) ω')
        ∂S.net.law (iidBits S.s)
      = {ω : Env S.A | bits0 ω = y}.indicator (fun _ => S.freshReward v k y) ω := by
    intro ω
    by_cases hω : bits0 ω = y
    · simp [hg, hω, freshReward, ht]
    · simp [hg, hω]
  rw [lintegral_congr hR, lintegral_indicator_const hsm, mul_comm] at h
  rw [← h, ← lintegral_indicator hsm]
  refine lintegral_congr_ae ?_
  filter_upwards [S.jumpReward_ae hShared hRest v (S.unit k)] with ω hω
  by_cases hy : bits0 ω = y
  · rw [Set.indicator_of_mem (s := {ω : Env S.A | bits0 ω = y}) hy, hg]
    simp only [ite_eq_left hy, one_mul, ht, hω]
    rfl
  · rw [Set.indicator_of_notMem (s := {ω : Env S.A | bits0 ω = y}) hy, hg]
    simp only [ite_eq_right hy, zero_mul]

/-- `eq:twopay`, with `1 - e^{-u} ≤ u` used:
`⟨ℓ_j, (C_j(1) - C_j(t)) μ⟩ ≤ t p_j q_j` for every `μ` below the stationary law. -/
theorem twopay (hShared : SharedUsed) (hRest : RestUsed) (hReal : LabelledRealizes)
    (hWeight : WeightFacts) (hNeg : PenaltyNeg) (w v : ∀ k, S.A k → ℝ≥0) (t : ℝ≥0) (j : S.V)
    (μ : (S.V → Bool) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ : ∀ x, μ x ≤ S.law.real {ω | bits0 ω = x}) :
    ∑ y, (S.ell v j y).toReal
        * (S.sleeperColumn (fun _ _ => 1) j μ y - S.sleeperColumn (S.tiltW w t) j μ y)
      ≤ t * S.walkReward w j * S.walkReward v j := by
  have := S.isProb hShared
  have hA : AugAdmissible := hWeight.1
  have h1 : ∀ (i : S.V) (a : S.A i), (1 : ℝ≥0∞) ≤ 1 := fun _ _ => le_rfl
  have hK : S.Kz (fun _ _ => 1) S.piCol := hWeight.2.2.2.2.1 S _ h1
  have hπ : ∀ x, S.law.real {ω | bits0 ω = x} = S.piCol x := fun x => by
    rw [measureReal_def, S.law_bits_eq_piCol hA, ENNReal.toReal_ofReal (hK.nonneg x)]
  -- `ℓ_j` is finite where the stationary law charges; `N` bounds it there
  set N : ℝ≥0∞ := ∑ y, if S.law {ω | bits0 ω = y} = 0 then 0 else S.ell v j y with hN
  have hfin : ∀ y, S.law {ω | bits0 ω = y} ≠ 0 → S.ell v j y ≠ ⊤ := by
    intro y hy htop
    have h2 : S.ell v j y * S.law {ω | bits0 ω = y} ≤ ∫⁻ ω, S.ell v j (bits0 ω) ∂S.law := by
      rw [← setLIntegral_const]
      refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral {ω | bits0 ω = y} _)
      exact setLIntegral_congr_fun (S.meas_bits (measurableSet_singleton y))
        fun ω (h : bits0 ω = y) => by simp only [h]
    rw [htop, ENNReal.top_mul hy, S.lintegral_ell hShared hRest] at h2
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h2)
  have hNt : N ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun y _ => ?_
    split_ifs with h
    · exact ENNReal.zero_ne_top
    · exact hfin y h
  set f : (S.V → Bool) → ℝ := fun y => (min (S.ell v j y) N).toReal with hf
  have hmin : ∀ y, min (S.ell v j y) N ≠ ⊤ := fun y => ne_top_of_le_ne_top hNt (min_le_right _ _)
  have hfm : Monotone f := fun x y h =>
    ENNReal.toReal_mono (hmin y) (min_le_min (S.monotone_ell v j h) le_rfl)
  have hfe : ∀ y, S.law {ω | bits0 ω = y} ≠ 0 → f y = (S.ell v j y).toReal := by
    intro y hy
    have h : S.ell v j y ≤ N := by
      refine le_trans (le_of_eq (ite_eq_right hy).symm) (Finset.single_le_sum
        (f := fun z => if S.law {ω | bits0 ω = z} = 0 then 0 else S.ell v j z)
        (fun _ _ => zero_le) (Finset.mem_univ y))
    simp only [hf, min_eq_left h]
  obtain ⟨hle, hdiff⟩ :=
    S.sleeperColumn_diff hShared hRest hReal hWeight hNeg w t j μ hμ0 hμ
  have hmean : ∫ ω, f (bits0 ω) ∂S.law ≤ S.walkReward v j := by
    have hm : Measurable fun ω : Env S.A => min (S.ell v j (bits0 ω)) N :=
      (measurable_of_finite fun y => min (S.ell v j y) N).comp S.meas_bits
    simp only [hf]
    rw [integral_toReal hm.aemeasurable (ae_of_all _ fun ω => (hmin _).lt_top)]
    refine ENNReal.toReal_le_of_le_ofReal (S.walkReward_nn hShared hRest v j) ?_
    rw [← S.lintegral_ell hShared hRest v j]
    exact lintegral_mono fun ω => min_le_left _ _
  have hsum : ∑ y, (S.ell v j y).toReal
        * (S.sleeperColumn (fun _ _ => 1) j μ y - S.sleeperColumn (S.tiltW w t) j μ y)
      = ∑ y, f y
        * (S.sleeperColumn (fun _ _ => 1) j μ y - S.sleeperColumn (S.tiltW w t) j μ y) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : S.law {ω | bits0 ω = y} = 0
    swap
    · rw [hfe y hy]
    have hπy : S.piCol y = 0 := by
      rw [← hπ y, measureReal_def, hy, ENNReal.toReal_zero]
    have h0 := S.sleeperColumn_eq_zero hWeight j μ hμ0 (fun x => (hμ x).trans_eq (hπ x)) y hπy
    have ht0 : S.sleeperColumn (S.tiltW w t) j μ y = 0 :=
      le_antisymm ((hle y).trans_eq h0)
        (S.sleeperColumn_nonneg hA _ (S.tiltW_le w t) j μ hμ0 y)
    rw [h0, ht0, sub_zero, mul_zero, mul_zero]
  rw [hsum]
  refine (hdiff f hfm fun _ => ENNReal.toReal_nonneg).trans ?_
  exact mul_le_mul_of_nonneg_left hmean (mul_nonneg t.2 (S.walkReward_nn hShared hRest w j))

/-- `eq:twopay` in the form which the bound on `D - P D` uses: if `q_j(t) μ ≥ 0` then
`s_j ⟨ℓ_j, q_j μ⟩ ≥ -t u_j p_j q_j`. -/
theorem twopay_proj (hShared : SharedUsed) (hRest : RestUsed) (hReal : LabelledRealizes)
    (hWeight : WeightFacts) (hNeg : PenaltyNeg) (w v : ∀ k, S.A k → ℝ≥0) (t : ℝ≥0) (j : S.V)
    (μ : (S.V → Bool) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ : ∀ x, μ x ≤ S.law.real {ω | bits0 ω = x})
    (hQ : ∀ y, 0 ≤ S.Qop (S.tiltW w t) j μ y) :
    -((t : ℝ) * (1 - S.s j) * S.walkReward w j * S.walkReward v j)
      ≤ S.s j * ∑ y, (S.ell v j y).toReal * S.Qop (fun _ _ => 1) j μ y := by
  have hA : AugAdmissible := hWeight.1
  have h1 : ∀ (i : S.V) (a : S.A i), (1 : ℝ≥0∞) ≤ 1 := fun _ _ => le_rfl
  have hu : 0 ≤ 1 - S.s j := (sub_pos.2 (S.s_lt j)).le
  have hs : S.s j ≠ 0 := (S.s_pos j).ne'
  have key : ∀ y, -((1 - S.s j)
        * (S.sleeperColumn (fun _ _ => 1) j μ y - S.sleeperColumn (S.tiltW w t) j μ y))
      ≤ S.s j * S.Qop (fun _ _ => 1) j μ y := by
    intro y
    have h2 : S.s j * S.Qop (fun _ _ => 1) j μ y = S.s j * S.Qop (S.tiltW w t) j μ y
        - (1 - S.s j)
          * (S.sleeperColumn (fun _ _ => 1) j μ y - S.sleeperColumn (S.tiltW w t) j μ y) := by
      rw [S.Qop_eq_sleeperColumn hA _ h1, S.Qop_eq_sleeperColumn hA _ (S.tiltW_le w t)]
      field_simp
      ring
    rw [h2]
    linarith [mul_nonneg (S.s_pos j).le (hQ y)]
  have h3 := S.twopay hShared hRest hReal hWeight hNeg w v t j μ hμ0 hμ
  have h4 : ∑ y, -((1 - S.s j) * ((S.ell v j y).toReal
          * (S.sleeperColumn (fun _ _ => 1) j μ y - S.sleeperColumn (S.tiltW w t) j μ y)))
      ≤ ∑ y, S.s j * ((S.ell v j y).toReal * S.Qop (fun _ _ => 1) j μ y) :=
    Finset.sum_le_sum fun y _ => by
      linarith [mul_le_mul_of_nonneg_left (key y)
        (ENNReal.toReal_nonneg (a := S.ell v j y))]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h4
  rw [Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left h3 hu]

end Sys

end ArwLower
