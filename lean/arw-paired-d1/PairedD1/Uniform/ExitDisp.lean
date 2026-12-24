/-
`ExitDisp`: the number of left exits at the input `k` differs from its mean `h k` by at most a
constant times the square root of `k` in mean.

Give the site `x` the weight `(1 - x/B)_+` with `B = min (n + 1) (√k + 1)`. The weight is convex, so
along the letters used at a site it is bounded below by a slope of modulus at most `1/B` times the
simple walk of these letters. The number of used letters at a site is a stopping time for that walk:
flipping one letter keeps the conditioned law, and whether fewer than `j` letters are used does not
depend on the letter `j`. So the second moment of the stopped walk is at most the mean number of
jumps from the site, which is at most `2 k`. Only the first `B` sites have a nonzero slope.
-/
import PairedD1.Uniform.Statements
import PairedD1.Chain.LineGreen
import PairedD1.Chain.LineTransient
import ArwStacks.AllMeasurable
import ArwStacks.LeastExists
import ArwStacks.LeastMonotone
import ArwStacks.LeastSolves
import ArwStacks.RestMeanStat
import ArwStacks.RestZero
import ArwStacks.SelectionProb

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint ArwHyper Filter
open scoped Classical ENNReal Topology

namespace ArwPaired

namespace ExitDispProof

variable {n : ℕ}

/-! ### Flipping one letter -/

/-- The environment with the letter at the site `i` and the index `j` turned around. -/
def flipAt (i : Fin n) (j : ℤ) (ω : Env fun _ : Fin n => Bool) : Env fun _ : Fin n => Bool :=
  (fun i' j' => xor (ω.1 i' j') (decide (i' = i ∧ j' = j)), ω.2)

private lemma flipAt_ne (i i' : Fin n) (j k : ℤ) (ω : Env fun _ : Fin n => Bool)
    (h : i' = i → k ≠ j) : (flipAt i j ω).1 i' k = ω.1 i' k := by
  have c : ¬ (i' = i ∧ k = j) := fun c => h c.1 c.2
  change xor (ω.1 i' k) (decide (i' = i ∧ k = j)) = ω.1 i' k
  rw [decide_eq_false c, Bool.xor_false]

private lemma arr_flip (i : Fin n) (j : ℤ) (ω : Env fun _ : Fin n => Bool) (y : Fin n → ℤ)
    (hy : y i < j) (hj : 0 < j) :
    (lineZ n).arr (flipAt i j ω).1 y = (lineZ n).arr ω.1 y := by
  funext v
  unfold Net.arr
  refine Finset.sum_congr rfl fun i' _ => ?_
  unfold count
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    rw [flipAt_ne i i' j k ω fun e => by subst e; omega]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    rw [flipAt_ne i i' j k ω fun _ => by omega]

private lemma dL_mono (b : Bits (Fin n)) {z z' : Fin n → ℤ} (h : z ≤ z') (i : Fin n) :
    dL b z i ≤ dL b z' i := by
  simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply]
  rcases eq_or_lt_of_le (show z i ≤ z' i from h i) with e | e
  · rw [e]
  · have e' : z i + 1 ≤ z' i := e
    split_ifs <;> omega

private lemma dL_zero (b : Bits (Fin n)) (i : Fin n) : dL b 0 i = 0 := by
  simp [dL]

private lemma sub_dL_le (b : Bits (Fin n)) (z : Fin n → ℤ) (i : Fin n) : z i - dL b z i ≤ 1 := by
  simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply]
  split_ifs <;> omega

private lemma gev_flip (i : Fin n) (j : ℤ) (hj : 0 < j) :
    flipAt i j ⁻¹' (lineZ n).Gev = (lineZ n).Gev := by
  ext ω
  have h : ∀ w : Fin n → ℕ,
      (lineZ n).arr (flipAt i j ω).1 (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0)
        = (lineZ n).arr ω.1 (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) := fun w => by
    refine arr_flip i j ω _ ?_ hj
    have h1 := dL_mono ω.2 (z := fun i => -(w i : ℤ)) (z' := 0)
      (fun i => by simp) i
    rw [dL_zero] at h1
    exact lt_of_le_of_lt h1 hj
  have hb : (flipAt i j ω).2 = ω.2 := rfl
  simp only [Set.mem_preimage, Net.Gev, Set.mem_ofPred_eq, hb, h]

private lemma dir_flip (c : Fin n → ℤ → Bool) :
    MeasurePreserving (fun (e : Fin n → ℤ → Bool) i j => xor (e i j) (c i j))
      (lineZ n).dirLaw (lineZ n).dirLaw := by
  have hm : ∀ i : Fin n, Measurable fun (x : ℤ → Bool) j => xor (x j) (c i j) := fun i =>
    measurable_pi_iff.2 fun j =>
      (measurable_of_finite fun b : Bool => xor b (c i j)).comp (measurable_pi_apply j)
  refine ⟨measurable_pi_iff.2 fun i => (hm i).comp (measurable_pi_apply i), ?_⟩
  have h := Measure.infinitePi_map_pi
    (μ := fun _ : Fin n => Measure.infinitePi fun _ : ℤ => (coin (1 / 2)).toMeasure)
    (f := fun i (x : ℤ → Bool) j => xor (x j) (c i j)) hm
  refine h.trans (congrArg _ (funext fun i => ?_))
  have h' := Measure.infinitePi_map_pi (μ := fun _ : ℤ => (coin (1 / 2)).toMeasure)
    (f := fun j (b : Bool) => xor b (c i j)) (fun j => measurable_of_finite _)
  exact h'.trans (congrArg _ (funext fun j => BitLaws.coin_flip _))

private lemma stat_parity : Stationary (parityBits (V := Fin n)) :=
  (BitLawsStationary_holds (Fin n)).2

private lemma transient_line : (lineZ n).Transient := LineAux.transient_lineZ n

private lemma prob_pile : IsProbabilityMeasure (pileEnv n) := by
  have h := SelectionProb_holds (net := lineZ n) (ν := parityBits) stat_parity transient_line
  have : IsProbabilityMeasure (parityBits (V := Fin n)) := stat_parity.prob
  have : IsProbabilityMeasure (lineZ n).dirLaw := by
    unfold Net.dirLaw
    infer_instance
  have : IsProbabilityMeasure ((lineZ n).law parityBits) := by
    unfold Net.law
    infer_instance
  refine cond_isProbabilityMeasure ?_
  rw [h.2.2]
  exact (ENNReal.ofReal_pos.2 h.1).ne'

private lemma flip_pile (i : Fin n) (j : ℤ) (hj : 0 < j) :
    MeasurePreserving (flipAt i j) (pileEnv n) (pileEnv n) := by
  have : IsProbabilityMeasure (parityBits (V := Fin n)) := stat_parity.prob
  have : IsProbabilityMeasure (lineZ n).dirLaw := by
    unfold Net.dirLaw
    infer_instance
  have hp : MeasurePreserving (flipAt i j) ((lineZ n).law parityBits)
      ((lineZ n).law parityBits) :=
    (dir_flip fun i' j' => decide (i' = i ∧ j' = j)).prod (MeasurePreserving.id _)
  have h := (hp.restrict_preimage (AllMeasurable_holds (lineZ n)).2.1).smul_measure
    ((lineZ n).law parityBits (lineZ n).Gev)⁻¹
  rw [gev_flip i j hj] at h
  exact h

/-! ### The least solution and the numbers of used letters -/

/-- The signed number of jumps from `i` at the input `k`. -/
noncomputable def jumps (k : ℕ) (i : Fin n) (ω : Env fun _ : Fin n => Bool) : ℤ :=
  dL ω.2 ((lineZ n).zL ω (src n k)) i

/-- The event on which the least solution exists and is nonnegative. -/
def Good (k : ℕ) (ω : Env fun _ : Fin n => Bool) : Prop :=
  IsLeast {z | src n k ≤ (lineZ n).H ω z} ((lineZ n).zL ω (src n k)) ∧
    0 ≤ (lineZ n).zL ω (src n k)

private lemma ae_good (k : ℕ) : ∀ᵐ ω ∂pileEnv n, Good k ω := by
  have h1 := LeastExists_holds (net := lineZ n) (ν := parityBits) stat_parity transient_line
  have h2 : ∀ᵐ ω ∂pileEnv n, ω ∈ (lineZ n).Gev :=
    ae_cond_mem (AllMeasurable_holds (lineZ n)).2.1
  have h3 : pileEnv n ≪ (lineZ n).law parityBits := cond_absolutelyContinuous
  filter_upwards [h3.ae_le h1, h2] with ω h hG
  have hex := (h (src n k)).2.2
  have hz : IsLeast {z | src n k ≤ (lineZ n).H ω z} ((lineZ n).zL ω (src n k)) := by
    unfold Net.zL least
    split
    · rename_i h'
      exact h'.choose_spec
    · exact absurd hex ‹_›
  refine ⟨hz, ?_⟩
  have h0 := ZeroAtZero_holds (lineZ n) ω hG
  have hs : (0 : Fin n → ℤ) ≤ src n k := fun i => by
    simp only [src, Pi.zero_apply]
    split_ifs <;> omega
  exact ((LeastMonotone_holds (lineZ n)) ω 0 (src n k) 0 _ hs).2.2 h0 hz

private lemma jumps_nonneg {k : ℕ} {ω : Env fun _ : Fin n => Bool} (h : Good k ω) (i : Fin n) :
    0 ≤ jumps k i ω := by
  have := dL_mono ω.2 h.2 i
  rwa [dL_zero] at this

private lemma meas_jumps (k : ℕ) (i : Fin n) : Measurable (jumps (n := n) k i) := by
  have h1 : Measurable fun p : (Fin n → ℤ) × Env (fun _ : Fin n => Bool) => dL p.2.2 p.1 i :=
    measurable_from_prod_countable_right fun z =>
      (measurable_pi_apply i).comp (AllMeas.measurable_dL z)
  exact h1.comp (((AllMeasurable_holds (lineZ n)).2.2.2.1 (src n k)).prodMk measurable_id)

private lemma mean_jumps (hn : 1 ≤ n) (k : ℕ) (i : Fin n) :
    Integrable (fun ω => (jumps k i ω : ℝ)) (pileEnv n) ∧
      ∫ ω, (jumps k i ω : ℝ) ∂pileEnv n ≤ 2 * k := by
  obtain ⟨hi, hv⟩ := MeanJumpsStationary_holds (lineZ n) parityBits stat_parity
    transient_line (src n k) i
  refine ⟨hi, ?_⟩
  have e : ∫ ω, (jumps k i ω : ℝ) ∂pileEnv n = (lineZ n).green ⟨0, hn⟩ i * k := by
    refine hv.trans ?_
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [src]
    · intro j _ hj
      have : j.1 ≠ 0 := fun c => hj (Fin.ext c)
      simp [src, this]
    · simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg k)
  rw [(LineGreen_holds n).1]
  simp only [Nat.zero_min, Nat.zero_max, Nat.cast_zero, zero_add, mul_one]
  rw [div_le_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  linarith

/-! ### The stopped walk -/

def sg (a : Bool) : ℝ := if a then 1 else -1

/-- The simple walk of the letters at the positive indices. -/
def lwalk (s : ℤ → Bool) (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, sg (s ((j : ℤ) + 1))

private lemma walk_abs (s : ℤ → Bool) (m : ℕ) : |lwalk s m| ≤ m := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  have : ∀ a, |sg a| = 1 := fun a => by cases a <;> simp [sg]
  simp [this]

private lemma meas_walk (i : Fin n) (m : ℕ) :
    Measurable fun ω : Env (fun _ : Fin n => Bool) => lwalk (ω.1 i) m := by
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_of_finite sg).comp
    ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst))

/-- The number of used letters. -/
noncomputable def used (k : ℕ) (i : Fin n) (ω : Env fun _ : Fin n => Bool) : ℕ :=
  (jumps k i ω).toNat

private lemma meas_used (k : ℕ) (i : Fin n) : Measurable (used (n := n) k i) :=
  (measurable_of_countable Int.toNat).comp (meas_jumps k i)

private lemma used_le_iff {k m : ℕ} {i : Fin n} {ω : Env fun _ : Fin n => Bool} (h : Good k ω) :
    used k i ω ≤ m ↔
      ∃ z, src n k ≤ (lineZ n).H ω z ∧ dL ω.2 z i < (m : ℤ) + 1 := by
  have h0 := jumps_nonneg h i
  unfold used
  constructor
  · intro hm
    refine ⟨_, h.1.1, ?_⟩
    change jumps k i ω < (m : ℤ) + 1
    omega
  · rintro ⟨z, hz, hd⟩
    have h1 := dL_mono ω.2 (h.1.2 hz) i
    change jumps k i ω ≤ dL ω.2 z i at h1
    omega

private lemma used_flip {k m : ℕ} {i : Fin n} {ω : Env fun _ : Fin n => Bool} (h : Good k ω)
    (h' : Good k (flipAt i ((m : ℤ) + 1) ω)) :
    m < used k i (flipAt i ((m : ℤ) + 1) ω) ↔ m < used k i ω := by
  have key : (∃ z, src n k ≤ (lineZ n).H (flipAt i ((m : ℤ) + 1) ω) z ∧
        dL (flipAt i ((m : ℤ) + 1) ω).2 z i < (m : ℤ) + 1) ↔
      ∃ z, src n k ≤ (lineZ n).H ω z ∧ dL ω.2 z i < (m : ℤ) + 1 := by
    refine exists_congr fun z => and_congr_left fun hd => ?_
    have hb : (flipAt i ((m : ℤ) + 1) ω).2 = ω.2 := rfl
    have e : (lineZ n).H (flipAt i ((m : ℤ) + 1) ω) z = (lineZ n).H ω z := by
      unfold Net.H
      rw [hb] at hd ⊢
      rw [arr_flip i ((m : ℤ) + 1) ω (dL ω.2 z) hd (by omega)]
    rw [e]
  rw [← not_le, ← not_le, used_le_iff h', used_le_iff h, key]

/-- The increment of the square of the walk that is not the count. -/
private noncomputable def cross (k m : ℕ) (i : Fin n) (ω : Env fun _ : Fin n => Bool) : ℝ :=
  if m < used k i ω then lwalk (ω.1 i) m * sg (ω.1 i ((m : ℤ) + 1)) else 0

private noncomputable def one (k m : ℕ) (i : Fin n) (ω : Env fun _ : Fin n => Bool) : ℝ :=
  if m < used k i ω then 1 else 0

private lemma meas_cross (k m : ℕ) (i : Fin n) : Measurable (cross (n := n) k m i) := by
  refine Measurable.ite (measurableSet_lt measurable_const (meas_used k i)) ?_ measurable_const
  refine (meas_walk i m).mul ((measurable_of_finite sg).comp ?_)
  exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)

private lemma int_cross (k m : ℕ) (i : Fin n) : Integrable (cross k m i) (pileEnv n) := by
  have := prob_pile (n := n)
  refine Integrable.of_bound (meas_cross k m i).aestronglyMeasurable (m : ℝ) (ae_of_all _ ?_)
  intro ω
  unfold cross
  split_ifs
  · have : |sg (ω.1 i ((m : ℤ) + 1))| = 1 := by
      cases ω.1 i ((m : ℤ) + 1) <;> simp [sg]
    rw [Real.norm_eq_abs, abs_mul, this, mul_one]
    exact walk_abs _ _
  · simp

private lemma int_one (k m : ℕ) (i : Fin n) : Integrable (one k m i) (pileEnv n) := by
  have := prob_pile (n := n)
  refine Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const (meas_used k i))
    measurable_const measurable_const).aestronglyMeasurable (1 : ℝ) (ae_of_all _ fun ω => ?_)
  unfold one
  split_ifs <;> simp

private lemma integral_cross (k m : ℕ) (i : Fin n) : ∫ ω, cross k m i ω ∂pileEnv n = 0 := by
  have hp := flip_pile i ((m : ℤ) + 1) (by omega)
  have e : ∫ ω, cross k m i (flipAt i ((m : ℤ) + 1) ω) ∂pileEnv n
      = ∫ ω, cross k m i ω ∂pileEnv n := by
    have h := integral_map (μ := pileEnv n) hp.measurable.aemeasurable
      (f := cross k m i) (meas_cross k m i).aestronglyMeasurable
    rw [hp.map_eq] at h
    exact h.symm
  have o : ∫ ω, cross k m i (flipAt i ((m : ℤ) + 1) ω) ∂pileEnv n
      = -∫ ω, cross k m i ω ∂pileEnv n := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_good (n := n) k, hp.quasiMeasurePreserving.ae (ae_good (n := n) k)]
      with ω h h'
    have hw : lwalk ((flipAt i ((m : ℤ) + 1) ω).1 i) m = lwalk (ω.1 i) m := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [flipAt_ne i i _ _ ω fun _ => by omega]
    have hs : sg ((flipAt i ((m : ℤ) + 1) ω).1 i ((m : ℤ) + 1))
        = -sg (ω.1 i ((m : ℤ) + 1)) := by
      cases hc : ω.1 i ((m : ℤ) + 1) <;> simp [flipAt, hc, sg]
    unfold cross
    rw [hw, hs]
    simp only [used_flip h h']
    split_ifs <;> simp
  linarith

private lemma sq_min (k T : ℕ) (i : Fin n) (ω : Env fun _ : Fin n => Bool) :
    lwalk (ω.1 i) (min (used k i ω) T) ^ 2
        = ∑ m ∈ Finset.range T, (2 * cross k m i ω + one k m i ω) ∧
      ((min (used k i ω) T : ℕ) : ℝ) = ∑ m ∈ Finset.range T, one k m i ω := by
  induction T with
  | zero => simp [lwalk]
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih.1, ← ih.2]
    unfold cross one
    by_cases h : T < used k i ω
    · have e1 : min (used k i ω) (T + 1) = T + 1 := by omega
      have e2 : min (used k i ω) T = T := by omega
      have e3 : lwalk (ω.1 i) (T + 1) = lwalk (ω.1 i) T + sg (ω.1 i ((T : ℤ) + 1)) :=
        Finset.sum_range_succ _ _
      have e4 : sg (ω.1 i ((T : ℤ) + 1)) ^ 2 = 1 := by
        cases ω.1 i ((T : ℤ) + 1) <;> simp [sg]
      simp only [e1, e2, e3, h, ↓reduceIte, Nat.cast_add, Nat.cast_one, and_true]
      linear_combination e4
    · have e1 : min (used k i ω) (T + 1) = min (used k i ω) T := by omega
      simp [e1, h]

private lemma second_moment (hn : 1 ≤ n) (k : ℕ) (i : Fin n) :
    Integrable (fun ω => lwalk (ω.1 i) (used k i ω) ^ 2) (pileEnv n) ∧
      ∫ ω, lwalk (ω.1 i) (used k i ω) ^ 2 ∂pileEnv n ≤ 2 * k := by
  have := prob_pile (n := n)
  obtain ⟨hj, hjm⟩ := mean_jumps hn k i
  have hmeas : ∀ N : Env (fun _ : Fin n => Bool) → ℕ, Measurable N →
      Measurable fun ω => lwalk (ω.1 i) (N ω) ^ 2 := fun N hN => by
    have h1 : Measurable fun p : ℕ × Env (fun _ : Fin n => Bool) => lwalk (p.2.1 i) p.1 :=
      measurable_from_prod_countable_right fun m => meas_walk i m
    exact (h1.comp (hN.prodMk measurable_id)).pow_const 2
  have hT : ∀ T : ℕ, ∫⁻ ω, ENNReal.ofReal (lwalk (ω.1 i) (min (used k i ω) T) ^ 2) ∂pileEnv n
      ≤ ENNReal.ofReal (2 * k) := by
    intro T
    have hint : Integrable (fun ω => lwalk (ω.1 i) (min (used k i ω) T) ^ 2) (pileEnv n) := by
      refine (integrable_finsetSum (Finset.range T) fun m _ =>
        ((int_cross k m i).const_mul 2).add (int_one k m i)).congr (ae_of_all _ fun ω => ?_)
      exact ((sq_min k T i ω).1).symm
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∫ ω, lwalk (ω.1 i) (min (used k i ω) T) ^ 2 ∂pileEnv n
        = ∫ ω, ((min (used k i ω) T : ℕ) : ℝ) ∂pileEnv n := by
      simp only [fun ω => (sq_min k T i ω).1, fun ω => (sq_min k T i ω).2]
      rw [integral_finsetSum, integral_finsetSum]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [integral_add ((int_cross k m i).const_mul 2) (int_one k m i), integral_const_mul,
          integral_cross, mul_zero, zero_add]
      · exact fun m _ => int_one k m i
      · exact fun m _ => ((int_cross k m i).const_mul 2).add (int_one k m i)
    rw [e]
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun ω => Nat.cast_nonneg _) hj ?_) hjm
    filter_upwards [ae_good (n := n) k] with ω h
    have h0 := jumps_nonneg h i
    have h1 : ((min (used k i ω) T : ℕ) : ℤ) ≤ jumps k i ω := by
      unfold used
      omega
    exact_mod_cast h1
  have hlim : ∫⁻ ω, ENNReal.ofReal (lwalk (ω.1 i) (used k i ω) ^ 2) ∂pileEnv n
      ≤ ENNReal.ofReal (2 * k) := by
    have hl : ∀ ω : Env (fun _ : Fin n => Bool),
        liminf (fun T => ENNReal.ofReal (lwalk (ω.1 i) (min (used k i ω) T) ^ 2)) atTop
          = ENNReal.ofReal (lwalk (ω.1 i) (used k i ω) ^ 2) := by
      intro ω
      refine Tendsto.liminf_eq (tendsto_atTop_of_eventually_const (i₀ := used k i ω) fun T hT => ?_)
      rw [min_eq_left hT]
    simp only [← hl]
    refine (lintegral_liminf_le fun T => ?_).trans ?_
    · exact (hmeas _ ((meas_used k i).min measurable_const)).ennreal_ofReal
    · exact liminf_le_of_frequently_le' (Frequently.of_forall hT)
  have hm := (hmeas _ (meas_used k i)).aestronglyMeasurable (μ := pileEnv n)
  have hnn : 0 ≤ᵐ[pileEnv n] fun ω => lwalk (ω.1 i) (used k i ω) ^ 2 :=
    ae_of_all _ fun ω => sq_nonneg _
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 (hlim.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlim

private lemma first_moment (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    Integrable (fun ω => |lwalk (ω.1 i) (used k i ω)|) (pileEnv n) ∧
      ∫ ω, |lwalk (ω.1 i) (used k i ω)| ∂pileEnv n ≤ 3 / 2 * Real.sqrt k := by
  have := prob_pile (n := n)
  obtain ⟨hi, hv⟩ := second_moment hn k i
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  set c : ℝ := 3 / 2 * Real.sqrt k with hc
  have hc0 : 0 < c := by positivity
  have hle : ∀ x : ℝ, |x| ≤ x ^ 2 / (2 * c) + c / 2 := fun x => by
    have e : x ^ 2 / (2 * c) + c / 2 - |x| = (|x| - c) ^ 2 / (2 * c) := by
      rw [← sq_abs x]
      field_simp
      ring
    have : 0 ≤ (|x| - c) ^ 2 / (2 * c) := by positivity
    linarith
  have hb : Integrable (fun ω => lwalk (ω.1 i) (used k i ω) ^ 2 / (2 * c) + c / 2)
      (pileEnv n) := (hi.div_const _).add (integrable_const _)
  have hm : Measurable fun ω : Env (fun _ : Fin n => Bool) => lwalk (ω.1 i) (used k i ω) := by
    have h1 : Measurable fun p : ℕ × Env (fun _ : Fin n => Bool) => lwalk (p.2.1 i) p.1 :=
      measurable_from_prod_countable_right fun m => meas_walk i m
    exact h1.comp ((meas_used k i).prodMk measurable_id)
  have ha : Integrable (fun ω => |lwalk (ω.1 i) (used k i ω)|) (pileEnv n) := by
    refine hb.mono' hm.abs.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact hle _
  refine ⟨ha, (integral_mono ha hb fun ω => hle _).trans ?_⟩
  rw [integral_add (hi.div_const _) (integrable_const _), integral_div, integral_const,
    probReal_univ, one_smul]
  have h1 : (∫ ω, lwalk (ω.1 i) (used k i ω) ^ 2 ∂pileEnv n) / (2 * c) ≤ c / 2 := by
    rw [div_le_iff₀ (by positivity)]
    refine hv.trans ?_
    rw [hc]
    nlinarith
  linarith

/-! ### The weight identity -/

/-- The weight `(1 - x/B)_+`. -/
noncomputable def wt (B x : ℕ) : ℝ := ((B - x : ℕ) : ℝ) / B

private lemma wt_nonneg (B x : ℕ) : 0 ≤ wt B x := by
  unfold wt
  positivity

private lemma wt_le_one (B x : ℕ) : wt B x ≤ 1 := by
  unfold wt
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le B x) (Nat.cast_nonneg B)

private lemma wt_out {B x : ℕ} (h : B ≤ x) : wt B x = 0 := by
  unfold wt
  rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div]

/-- Convexity gives a lower bound for one step by the slope times the sign of the letter. -/
private lemma wt_step (B x : ℕ) (a : Bool) :
    (wt B (x + 2) - wt B x) / 2 * sg a ≤
      (if a then wt B (x + 2) else wt B x) - wt B (x + 1) := by
  have h : 2 * wt B (x + 1) ≤ wt B x + wt B (x + 2) := by
    have h' : 2 * (B - (x + 1)) ≤ (B - x) + (B - (x + 2)) := by omega
    unfold wt
    rw [← mul_div_assoc, ← add_div]
    gcongr
    exact_mod_cast h'
  cases a <;> simp [sg] <;> linarith

private lemma wt_slope (B x : ℕ) :
    |(wt B (x + 2) - wt B x) / 2| ≤ if x < B then (1 : ℝ) / B else 0 := by
  split_ifs with h
  · have h1 : (B - (x + 2)) ≤ (B - x) := by omega
    have h2 : (B - x) ≤ (B - (x + 2)) + 2 := by omega
    have h1' : wt B (x + 2) ≤ wt B x := by
      unfold wt
      gcongr
    have h2' : wt B x ≤ wt B (x + 2) + 2 / B := by
      unfold wt
      rw [← add_div]
      gcongr
      exact_mod_cast h2
    rw [abs_le]
    have e : (2 : ℝ) / B = 2 * (1 / B) := by ring
    have : (0 : ℝ) ≤ 1 / B := by positivity
    constructor <;> linarith
  · rw [wt_out (by omega : B ≤ x + 2), wt_out (by omega : B ≤ x)]
    simp

private lemma count_nat (s : ℤ → Bool) (a : Bool) (m : ℕ) :
    (count s {a} (m : ℤ) : ℤ) = ∑ j ∈ Finset.range m, if s ((j : ℤ) + 1) = a then 1 else 0 := by
  unfold count
  rw [Finset.Ioc_eq_empty (a := (m : ℤ)) (b := 0) (by omega), Finset.sum_empty, sub_zero]
  refine Finset.sum_nbij' (fun k => (k - 1).toNat) (fun j : ℕ => (j : ℤ) + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at hj ⊢
    omega
  · intro k hk
    rw [Finset.mem_Ioc] at hk
    omega
  · intro j _
    omega
  · intro k hk
    rw [Finset.mem_Ioc] at hk
    have e : (((k - 1).toNat : ℕ) : ℤ) + 1 = k := by omega
    simp only [e, Set.mem_singleton_iff]

/-- The number of arrivals by the used letters, split by the letter. -/
private lemma count_head (i j : Fin n) (s : ℤ → Bool) (m : ℕ) :
    ((count s {a | (lineZ n).head i a = some j} (m : ℤ) : ℤ) : ℝ)
      = ∑ l ∈ Finset.range m, if (lineZ n).head i (s ((l : ℤ) + 1)) = some j then 1 else 0 := by
  unfold count
  rw [Finset.Ioc_eq_empty (a := (m : ℤ)) (b := 0) (by omega), Finset.sum_empty, sub_zero]
  rw [Int.cast_sum]
  refine Finset.sum_nbij' (fun k => (k - 1).toNat) (fun j : ℕ => (j : ℤ) + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢
    omega
  · intro l hl
    simp only [Finset.mem_Ioc, Finset.mem_range] at hl ⊢
    omega
  · intro k hk
    rw [Finset.mem_Ioc] at hk
    omega
  · intro l _
    omega
  · intro k hk
    rw [Finset.mem_Ioc] at hk
    have e : (((k - 1).toNat : ℕ) : ℤ) + 1 = k := by omega
    simp only [e, Set.mem_ofPred_eq, Int.cast_ite, Int.cast_one, Int.cast_zero]

/-- The weight of the target of one letter; the exit at the left has weight `1`. -/
private lemma head_weight {B : ℕ} (hB : 1 ≤ B) (hBn : B ≤ n + 1) (i : Fin n) (a : Bool) :
    ∑ j : Fin n, wt B (j.1 + 1) * (if (lineZ n).head i a = some j then 1 else 0)
      = (if a then wt B (i.1 + 2) else wt B i.1)
        - (if i.1 = 0 then (if a = false then 1 else 0) else 0) := by
  have key : ∀ o : Option (Fin n),
      ∑ j : Fin n, wt B (j.1 + 1) * (if o = some j then 1 else 0)
        = o.elim 0 fun j => wt B (j.1 + 1) := by
    intro o
    cases o with
    | none => simp
    | some v => simp
  rw [key]
  cases a
  · have e : (lineZ n).head i false
        = if i.1 = 0 then none else some ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := rfl
    rw [e]
    by_cases h : i.1 = 0
    · have h0 : wt B 0 = 1 := by
        unfold wt
        rw [Nat.sub_zero, div_self]
        exact_mod_cast (by omega : B ≠ 0)
      simp [h, h0]
    · have h1 : i.1 - 1 + 1 = i.1 := by omega
      simp [h, h1]
  · have e : (lineZ n).head i true
        = if h : i.1 + 1 < n then some ⟨i.1 + 1, h⟩ else none := rfl
    rw [e]
    by_cases h : i.1 + 1 < n
    · simp [h]
    · have h1 : wt B (i.1 + 2) = 0 := wt_out (by have := i.2; omega)
      simp [h, h1]

private lemma exits_lower (hn : 1 ≤ n) {B k : ℕ} (hB : 1 ≤ B) (hBn : B ≤ n + 1)
    {ω : Env fun _ : Fin n => Bool} (h : Good k ω) :
    (k : ℝ) * wt B 1 - B
        - ∑ i : Fin n, (if i.1 < B then (1 : ℝ) / B else 0) * |lwalk (ω.1 i) (used k i ω)|
      ≤ (exits n ω k : ℝ) := by
  set z := (lineZ n).zL ω (src n k) with hz
  set N : Fin n → ℕ := fun i => used k i ω with hN
  have hd : dL ω.2 z = fun i => (N i : ℤ) := by
    funext i
    have := jumps_nonneg h i
    change jumps k i ω = ((jumps k i ω).toNat : ℤ)
    omega
  have hH : (lineZ n).H ω z = src n k :=
    ((LeastSolves_holds (lineZ n)) ω (src n k) z).2.2 h.1
  have hcons : ∀ j, (z j : ℝ) = (src n k j : ℝ) + ((lineZ n).arr ω.1 (dL ω.2 z) j : ℝ) := by
    intro j
    have := congrFun hH j
    simp only [Net.H, Pi.sub_apply] at this
    have e : z j = src n k j + (lineZ n).arr ω.1 (dL ω.2 z) j := by omega
    exact_mod_cast e
  -- the weighted arrivals, one used letter at a time
  set L : ℝ := ∑ i : Fin n, ∑ l ∈ Finset.range (N i),
    (if ω.1 i ((l : ℤ) + 1) then wt B (i.1 + 2) else wt B i.1) with hL
  have hex : (exits n ω k : ℝ) = ∑ i : Fin n, ∑ l ∈ Finset.range (N i),
      (if i.1 = 0 then (if ω.1 i ((l : ℤ) + 1) = false then (1 : ℝ) else 0) else 0) := by
    unfold exits
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h0
    · have e : outCount ω z i false = count (ω.1 i) {false} (N i : ℤ) := by
        unfold outCount
        rw [hd]
      rw [← hz, e, count_nat, Int.cast_sum]
      exact Finset.sum_congr rfl fun l _ => by simp
    · simp
  have harr : ∑ j : Fin n, wt B (j.1 + 1) * ((lineZ n).arr ω.1 (dL ω.2 z) j : ℝ)
      = L - (exits n ω k : ℝ) := by
    have e : ∀ j : Fin n, ((lineZ n).arr ω.1 (dL ω.2 z) j : ℝ) = ∑ i : Fin n,
        ∑ l ∈ Finset.range (N i),
          (if (lineZ n).head i (ω.1 i ((l : ℤ) + 1)) = some j then (1 : ℝ) else 0) := by
      intro j
      unfold Net.arr
      rw [Int.cast_sum, hd]
      exact Finset.sum_congr rfl fun i _ => count_head i j (ω.1 i) (N i)
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm, hL, hex, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => head_weight hB hBn i _
  have hsrc : ∑ j : Fin n, wt B (j.1 + 1) * (src n k j : ℝ) = k * wt B 1 := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [src, mul_comm]
    · intro j _ hj
      have : j.1 ≠ 0 := fun c => hj (Fin.ext c)
      simp [src, this]
    · simp
  have hz' : ∑ j : Fin n, wt B (j.1 + 1) * (z j : ℝ)
      = k * wt B 1 + (L - (exits n ω k : ℝ)) := by
    rw [← hsrc, ← harr, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hcons j, mul_add]
  have hfinal : ∑ j : Fin n, wt B (j.1 + 1) * (z j : ℝ)
      ≤ (∑ j : Fin n, (N j : ℝ) * wt B (j.1 + 1)) + B := by
    have h1 : ∀ j : Fin n, wt B (j.1 + 1) * (z j : ℝ)
        ≤ (N j : ℝ) * wt B (j.1 + 1) + (if j.1 < B then 1 else 0) := by
      intro j
      have h2 : z j - (N j : ℤ) ≤ 1 := by
        have := sub_dL_le ω.2 z j
        rwa [hd] at this
      have h3 : (z j : ℝ) - (N j : ℝ) ≤ 1 := by exact_mod_cast h2
      have h4 := mul_le_mul_of_nonneg_left h3 (wt_nonneg B (j.1 + 1))
      have h5 : wt B (j.1 + 1) ≤ if j.1 < B then (1 : ℝ) else 0 := by
        split_ifs with hj
        · exact wt_le_one _ _
        · exact (wt_out (by omega : B ≤ j.1 + 1)).le
      linarith
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    have hc : (Finset.univ.filter fun j : Fin n => j.1 < B).card ≤ B := by
      refine (Finset.card_le_card_of_injOn (fun j : Fin n => j.1) (t := Finset.range B)
        (fun j hj => ?_) Fin.val_injective.injOn).trans_eq (Finset.card_range B)
      simpa using hj
    have : (((Finset.univ.filter fun j : Fin n => j.1 < B).card : ℕ) : ℝ) ≤ B := by
      exact_mod_cast hc
    linarith
  have hLlow : (∑ j : Fin n, (N j : ℝ) * wt B (j.1 + 1))
        - ∑ i : Fin n, (if i.1 < B then (1 : ℝ) / B else 0) * |lwalk (ω.1 i) (N i)| ≤ L := by
    rw [hL, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    set σ : ℝ := (wt B (i.1 + 2) - wt B i.1) / 2 with hσ
    have h1 : σ * lwalk (ω.1 i) (N i) ≤ ∑ l ∈ Finset.range (N i),
        ((if ω.1 i ((l : ℤ) + 1) then wt B (i.1 + 2) else wt B i.1) - wt B (i.1 + 1)) := by
      unfold lwalk
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => wt_step B i.1 _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2 : |σ * lwalk (ω.1 i) (N i)|
        ≤ (if i.1 < B then (1 : ℝ) / B else 0) * |lwalk (ω.1 i) (N i)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (wt_slope B i.1) (abs_nonneg _)
    have h3 := neg_abs_le (σ * lwalk (ω.1 i) (N i))
    linarith
  change (k : ℝ) * wt B 1 - B
      - ∑ i : Fin n, (if i.1 < B then (1 : ℝ) / B else 0) * |lwalk (ω.1 i) (N i)|
    ≤ (exits n ω k : ℝ)
  linarith

end ExitDispProof

open ExitDispProof in
theorem ExitDisp_holds : ExitCounts → ExitDisp := by
  intro hE
  refine ⟨9, by norm_num, fun n k hn hk => ?_⟩
  have := prob_pile (n := n)
  obtain ⟨_, hmF, hmX, hmap, hFi, hFv⟩ := And.intro (hE n hn).1 ((hE n hn).2 k)
  have hcast : Measurable fun x : ℤ => (x : ℝ) := measurable_of_countable _
  have hXi : Integrable (fun ω => (exits n ω k : ℝ)) (pileEnv n) := by
    have h1 : Integrable (fun x : ℤ => (x : ℝ)) (Measure.map (fun ω => F n ω k) (pileEnv n)) :=
      (integrable_map_measure hcast.aestronglyMeasurable hmF.aemeasurable).2 hFi
    rw [hmap] at h1
    exact (integrable_map_measure hcast.aestronglyMeasurable hmX.aemeasurable).1 h1
  have hXv : ∫ ω, (exits n ω k : ℝ) ∂pileEnv n = (n : ℝ) / (n + 1) * k := by
    have h1 := integral_map (μ := pileEnv n) hmF.aemeasurable (f := fun x : ℤ => (x : ℝ))
      hcast.aestronglyMeasurable
    have h2 := integral_map (μ := pileEnv n) hmX.aemeasurable (f := fun x : ℤ => (x : ℝ))
      hcast.aestronglyMeasurable
    rw [hmap] at h1
    exact (h2.symm.trans h1).trans hFv
  refine ⟨hXi, ?_⟩
  set B : ℕ := min (n + 1) (Nat.sqrt k + 1) with hBdef
  have hB : 1 ≤ B := by omega
  have hBn : B ≤ n + 1 := min_le_left _ _
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hs1 : 1 ≤ Real.sqrt k := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hk
  have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (Nat.cast_nonneg k)
  have hBs : (B : ℝ) ≤ 2 * Real.sqrt k := by
    have h1 : (B : ℝ) ≤ (Nat.sqrt k : ℝ) + 1 := by exact_mod_cast min_le_right (n + 1) _
    have h2 : (Nat.sqrt k : ℝ) ≤ Real.sqrt k := Real.nat_sqrt_le_real_sqrt
    linarith
  -- the difference of the mean and the initial weight
  set d : ℝ := (n : ℝ) / (n + 1) * k - k * wt B 1 with hd
  have hw1 : wt B 1 = 1 - 1 / B := by
    unfold wt
    rw [Nat.cast_sub hB, Nat.cast_one, sub_div, div_self hBR.ne']
  have hde : d = k * (1 / (B : ℝ) - 1 / (n + 1)) := by
    rw [hd, hw1]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hd0 : 0 ≤ d := by
    rw [hde]
    refine mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.2 (one_div_le_one_div_of_le hBR ?_))
    exact_mod_cast hBn
  have hds : d ≤ Real.sqrt k := by
    rw [hde]
    rcases le_or_gt (n + 1) (Nat.sqrt k + 1) with h | h
    · have e : (B : ℝ) = (n : ℝ) + 1 := by
        have : B = n + 1 := by omega
        exact_mod_cast this
      rw [e, sub_self, mul_zero]
      positivity
    · have e : (B : ℝ) = (Nat.sqrt k : ℝ) + 1 := by
        have : B = Nat.sqrt k + 1 := by omega
        exact_mod_cast this
      have h1 : Real.sqrt k ≤ B := by
        rw [e]
        exact (Real.real_sqrt_lt_nat_sqrt_succ).le
      have h2 : (k : ℝ) * (1 / B) ≤ Real.sqrt k := by
        rw [mul_one_div, div_le_iff₀ hBR]
        have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg k)
        linarith
      have h3 : (0 : ℝ) ≤ k * (1 / (n + 1)) := by positivity
      rw [mul_sub]
      linarith
  set c : Fin n → ℝ := fun i => if i.1 < B then (1 : ℝ) / B else 0 with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    simp only [hc]
    split_ifs <;> positivity
  have hcs : ∑ i, c i ≤ 1 := by
    simp only [hc]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one_div, div_le_one hBR]
    have h1 : (Finset.univ.filter fun j : Fin n => j.1 < B).card ≤ B := by
      refine (Finset.card_le_card_of_injOn (fun j : Fin n => j.1) (t := Finset.range B)
        (fun j hj => ?_) Fin.val_injective.injOn).trans_eq (Finset.card_range B)
      simpa using hj
    exact_mod_cast h1
  set Y : Env (fun _ : Fin n => Bool) → ℝ := fun ω =>
    d + B + ∑ i, c i * |lwalk (ω.1 i) (used k i ω)| with hY
  have hsi : Integrable (fun ω => ∑ i, c i * |lwalk (ω.1 i) (used k i ω)|) (pileEnv n) :=
    integrable_finsetSum _ fun i _ => (first_moment hn hk i).1.const_mul _
  have hYi : Integrable Y (pileEnv n) := (integrable_const _).add hsi
  have hYv : ∫ ω, Y ω ∂pileEnv n ≤ 9 / 2 * Real.sqrt k := by
    have e : ∫ ω, Y ω ∂pileEnv n
        = d + B + ∑ i, c i * ∫ ω, |lwalk (ω.1 i) (used k i ω)| ∂pileEnv n := by
      simp only [hY]
      rw [integral_add (integrable_const _) hsi, integral_const, probReal_univ, one_smul,
        integral_finsetSum _ fun i _ => (first_moment hn hk i).1.const_mul _]
      simp only [integral_const_mul]
    have h1 : ∑ i, c i * ∫ ω, |lwalk (ω.1 i) (used k i ω)| ∂pileEnv n
        ≤ 3 / 2 * Real.sqrt k := by
      refine (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (first_moment hn hk i).2 (hc0 i)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) hcs
    rw [e]
    linarith
  have hpt : ∀ᵐ ω ∂pileEnv n, |(exits n ω k : ℝ) - (n : ℝ) / (n + 1) * k|
      ≤ 2 * Y ω + ((exits n ω k : ℝ) - (n : ℝ) / (n + 1) * k) := by
    filter_upwards [ae_good (n := n) k] with ω h
    have h1 := exits_lower hn hB hBn h
    have h2 : 0 ≤ Y ω := by
      have : 0 ≤ ∑ i, c i * |lwalk (ω.1 i) (used k i ω)| :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (abs_nonneg _)
      have : (0 : ℝ) ≤ B := hBR.le
      simp only [hY]
      linarith
    have h3 : (n : ℝ) / (n + 1) * k - (exits n ω k : ℝ) ≤ Y ω := by
      simp only [hY, hc]
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hDi : Integrable (fun ω => (exits n ω k : ℝ) - (n : ℝ) / (n + 1) * k) (pileEnv n) :=
    hXi.sub (integrable_const _)
  have hR : Integrable (fun ω => 2 * Y ω + ((exits n ω k : ℝ) - (n : ℝ) / (n + 1) * k))
      (pileEnv n) := (hYi.const_mul 2).add hDi
  have hXv' : ∫ ω, ((exits n ω k : ℤ) : ℝ) ∂pileEnv n = (n : ℝ) / (n + 1) * k := hXv
  refine (integral_mono_ae hDi.abs hR hpt).trans ?_
  rw [integral_add (hYi.const_mul 2) hDi, integral_const_mul,
    integral_sub hXi (integrable_const _), integral_const, probReal_univ, one_smul]
  linarith

end ArwPaired
