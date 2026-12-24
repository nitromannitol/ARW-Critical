import PairedD1.Common.ModelMeasure
import PairedD1.Maps.All

/-!
The dyadic points strictly below a real number, and measurability of the evaluation of a map and
of the joining of two maps.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ArwHyper.Maps

theorem A1_below : BelowStmt := by
  intro a
  have h2 : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => pow_pos two_pos n
  have hcast : ∀ n : ℕ, (below a n : ℝ) = ((⌈a * 2 ^ n⌉ : ℝ) - 1) / 2 ^ n := by
    intro n
    unfold below
    push_cast
    ring
  have hlt : ∀ n, (below a n : ℝ) < a := by
    intro n
    rw [hcast, div_lt_iff₀ (h2 n)]
    linarith [Int.ceil_lt_add_one (a * 2 ^ n)]
  refine ⟨hlt, ?_, ?_⟩
  · refine monotone_nat_of_le_succ fun n => ?_
    have hx : a * 2 ^ (n + 1) = 2 * (a * 2 ^ n) := by rw [pow_succ]; ring
    have h1 : 2 * (⌈a * 2 ^ n⌉ - 1) < ⌈a * 2 ^ (n + 1)⌉ := by
      rw [Int.lt_ceil, hx]
      push_cast
      linarith [Int.ceil_lt_add_one (a * 2 ^ n)]
    have h3 : 2 * (⌈a * 2 ^ n⌉ - 1) ≤ ⌈a * 2 ^ (n + 1)⌉ - 1 := by omega
    have h4 : ((2 * (⌈a * 2 ^ n⌉ - 1) : ℤ) : ℚ) ≤ ((⌈a * 2 ^ (n + 1)⌉ - 1 : ℤ) : ℚ) := by
      exact_mod_cast h3
    have h5 : below a n = ((2 * (⌈a * 2 ^ n⌉ - 1) : ℤ) : ℚ) / 2 ^ (n + 1) := by
      unfold below
      rw [Int.cast_mul, pow_succ, mul_comm ((2 : ℚ) ^ n) 2, Int.cast_ofNat,
        mul_div_mul_left _ _ (two_ne_zero' ℚ)]
    rw [h5]
    unfold below
    exact div_le_div_of_nonneg_right h4 (by positivity)
  · have hlow : Tendsto (fun n : ℕ => a - (1 / 2 : ℝ) ^ n) atTop (𝓝 a) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)
      simpa using (tendsto_const_nhds (x := a)).sub h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
      (fun n => (hlt n).le)
    change a - (1 / 2 : ℝ) ^ n ≤ (below a n : ℝ)
    rw [hcast, le_div_iff₀ (h2 n), sub_mul, div_pow, one_pow,
      one_div_mul_cancel (h2 n).ne']
    linarith [Int.le_ceil (a * 2 ^ n)]

theorem A1_below_meas (n : ℕ) : Measurable fun a : ℝ => below a n := by
  have h1 : Measurable fun z : ℤ => ((z - 1 : ℤ) : ℚ) / 2 ^ n := Measurable.of_discrete
  exact h1.comp (Int.measurable_ceil.comp (measurable_id.mul_const _))

theorem A1_ev : EvMeasurableStmt := by
  have h0 : Measurable fun q : MapData × (ℚ × ℚ) => q.1 q.2 :=
    measurable_from_prod_countable_left fun q => measurable_pi_apply q
  have hf : ∀ n : ℕ, StronglyMeasurable fun p : MapData × (ℝ × ℝ) =>
      p.1 (below p.2.1 n, below p.2.2 n) := by
    intro n
    refine Measurable.stronglyMeasurable ?_
    exact h0.comp (measurable_fst.prodMk
      (((A1_below_meas n).comp (measurable_fst.comp measurable_snd)).prodMk
        ((A1_below_meas n).comp (measurable_snd.comp measurable_snd))))
  exact (StronglyMeasurable.limUnder (l := atTop) hf).measurable

/-- The infimum of a set of rationals, read in the extended reals. It gives the value `0` of the
real infimum on the empty set and on sets unbounded below. -/
theorem A1_sInf (S : Set ℚ) [DecidablePred (· ∈ S)] :
    sInf (((↑) : ℚ → ℝ) '' S)
      = (⨅ q : ℚ, if q ∈ S then (((q : ℝ)) : EReal) else ⊤).toReal := by
  set f : ℚ → EReal := fun q => if q ∈ S then (((q : ℝ)) : EReal) else ⊤ with hf
  have hmem : ∀ q ∈ S, (⨅ q, f q) ≤ ((q : ℝ) : EReal) := fun q hq =>
    le_trans (iInf_le f q) (le_of_eq (ite_eq_left hq))
  rcases S.eq_empty_or_nonempty with hS | hS
  · have : (⨅ q, f q) = ⊤ := by
      refine iInf_eq_top.2 fun q => ?_
      exact ite_eq_right (by rw [hS]; exact Set.notMem_empty q)
    rw [this, hS, Set.image_empty, Real.sInf_empty, EReal.toReal_top]
  by_cases hb : BddBelow (((↑) : ℚ → ℝ) '' S)
  · have : (⨅ q, f q) = ((sInf (((↑) : ℚ → ℝ) '' S) : ℝ) : EReal) := by
      refine IsGLB.iInf_eq ⟨?_, ?_⟩
      · rintro _ ⟨q, rfl⟩
        by_cases hq : q ∈ S
        · simp only [hf, ite_eq_left hq]
          exact EReal.coe_le_coe_iff.2 (csInf_le hb ⟨q, hq, rfl⟩)
        · simp only [hf, ite_eq_right hq]
          exact le_top
      · intro b hb'
        have hbq : ∀ q ∈ S, b ≤ ((q : ℝ) : EReal) := fun q hq =>
          le_trans (hb' ⟨q, rfl⟩) (le_of_eq (ite_eq_left hq))
        induction b with
        | bot => exact bot_le
        | coe b =>
          refine EReal.coe_le_coe_iff.2 (le_csInf (hS.image _) ?_)
          rintro _ ⟨q, hq, rfl⟩
          exact EReal.coe_le_coe_iff.1 (hbq q hq)
        | top =>
          obtain ⟨q, hq⟩ := hS
          exact absurd (top_le_iff.1 (hbq q hq)) (EReal.coe_ne_top _)
    rw [this, EReal.toReal_coe]
  · have : (⨅ q, f q) = ⊥ := by
      refine EReal.eq_bot_iff_forall_lt _ |>.2 fun y => ?_
      obtain ⟨_, ⟨q, hq, rfl⟩, hqy⟩ := not_bddBelow_iff.1 hb y
      exact lt_of_le_of_lt (hmem q hq) (EReal.coe_lt_coe_iff.2 hqy)
    rw [this, Real.sInf_of_not_bddBelow hb, EReal.toReal_bot]

theorem A1_cutSum_meas (a c s : ℚ) :
    Measurable fun p : MapData × MapData => cutSum p.1 p.2 a c s := by
  unfold cutSum
  exact (measurable_snd.comp ((measurable_pi_apply (a, s)).comp measurable_fst)).add
    (measurable_fst.comp ((measurable_pi_apply (s, c)).comp measurable_snd))

theorem A1_crossed_meas (a c q : ℚ) :
    MeasurableSet {p : MapData × MapData | q ∈ crossedBy p.1 p.2 a c} := by
  have e : {p : MapData × MapData | q ∈ crossedBy p.1 p.2 a c}
      = ⋃ N : ℕ, ⋂ n : ℕ, ⋃ s : ℚ, ⋃ (_ : -(N : ℚ) ≤ s ∧ s ≤ q),
          {p : MapData × MapData | -(1 / ((n : ℝ) + 1)) < cutSum p.1 p.2 a c s} := by
    ext p
    simp only [crossedBy, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop,
      and_assoc]
  rw [e]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s =>
    MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt measurable_const (A1_cutSum_meas a c s)

theorem A1_cutPos_meas (a c : ℚ) :
    Measurable fun p : MapData × MapData => cutPos p.1 p.2 a c := by
  classical
  have e : (fun p : MapData × MapData => cutPos p.1 p.2 a c)
      = fun p => (⨅ q : ℚ,
          if q ∈ crossedBy p.1 p.2 a c then (((q : ℝ)) : EReal) else ⊤).toReal := by
    funext p
    exact A1_sInf _
  rw [e]
  exact measurable_ereal_toReal.comp (Measurable.iInf fun q =>
    Measurable.ite (A1_crossed_meas a c q) measurable_const measurable_const)

theorem A1_glue : GlueMeasurableStmt := by
  refine Measurable.of_eval fun q => ?_
  have hev : Measurable fun p : MapData × (ℝ × ℝ) => p.1.ev p.2.1 p.2.2 := A1_ev
  have hc := A1_cutPos_meas q.1 q.2
  have h1 : Measurable fun p : MapData × MapData => p.1.ev q.1 (cutPos p.1 p.2 q.1 q.2) :=
    hev.comp (measurable_fst.prodMk (measurable_const.prodMk hc))
  have h2 : Measurable fun p : MapData × MapData => p.2.ev (cutPos p.1 p.2 q.1 q.2) q.2 :=
    hev.comp (measurable_snd.prodMk (hc.prodMk measurable_const))
  exact (measurable_fst.comp h1).prodMk (measurable_snd.comp h2)

theorem A1_holds : A1 := ⟨A1_below, A1_ev, A1_glue⟩

end ArwHyper.Maps
