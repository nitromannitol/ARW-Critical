/-
`ColumnIsMop`. On the stacks, the column of the generating function by the final bits is the column
of the weighted chain, and `M_i(z)` applied to a column is the finite chain operator
`μ - s_i Q_i μ`. The forced experiment with `l` marked exits is the full stabilization of one
particle sent out from `i`, with no jump into `i`; it does not read the forced letter, and the sum
over `l` is `LabelledRealizes` with weight zero on the letters into `i`.
-/
import Hyperuniformity.PenaltySteps
import Hyperuniformity.ColumnChain
import Hyperuniformity.ForcedIdentity

open MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

/-! ### Marked exits -/

private lemma markW_le_one (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (hz : z ≤ 1) (i : S.V)
    (a : S.A i) : S.markW mark z i a ≤ 1 := by
  unfold markW
  split_ifs
  exacts [hz, le_rfl]

private lemma prod_markW (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (ω : Env S.A) (v : S.V → ℤ)
    (hv : 0 ≤ v) :
    ∏ k, ∏ b, S.markW mark z k b ^ (outCount ω v k b).toNat
      = z ^ (Net.marked mark ω v).toNat := by
  have h : ∀ k, ∏ b, S.markW mark z k b ^ (outCount ω v k b).toNat
      = z ^ ∑ b ∈ mark k, (outCount ω v k b).toNat := by
    intro k
    rw [← Finset.prod_pow_eq_pow_sum]
    simp only [markW, ite_pow, one_pow, Finset.prod_ite_mem, Finset.univ_inter]
  have e : ((∑ k, ∑ b ∈ mark k, (outCount ω v k b).toNat : ℕ) : ℤ) = Net.marked mark ω v := by
    unfold Net.marked
    simp only [Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
      Int.toNat_of_nonneg (S.outCount_nonneg ω hv k b)
  simp only [h]
  rw [Finset.prod_pow_eq_pow_sum, ← e, Int.toNat_natCast]

private lemma marked_nonneg (mark : ∀ i, Finset (S.A i)) (ω : Env S.A) (v : S.V → ℤ)
    (hv : 0 ≤ v) : 0 ≤ Net.marked mark ω v :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun b _ => S.outCount_nonneg ω hv k b

private lemma ae_arrivals_nonneg (t : S.V → ℕ) : ∀ᵐ ω ∂S.law, 0 ≤ S.arrivals t ω := by
  filter_upwards [S.ae_least t, ae_cond_mem (AllMeasurable_holds S.net).2.1] with ω h hG
  obtain ⟨z, hz⟩ := h
  rw [show S.arrivals t ω = z from S.least_eq hz]
  exact (LeastMonotone_holds S.net ω 0 (S.int t) 0 z fun k => Int.natCast_nonneg _).2.2
    (ZeroAtZero_holds S.net ω hG) hz

private lemma measurable_marked (mark : ∀ i, Finset (S.A i)) (t : S.V → ℕ) :
    Measurable fun ω => Net.marked mark ω (S.arrivals t ω) := by
  refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun b _ =>
    measurable_to_countable' fun c => ?_
  have e : (fun ω => outCount ω (S.arrivals t ω) k b) ⁻¹' {c}
      = ⋃ z : S.V → ℤ, ⋃ n : ℤ,
        ({ω | S.arrivals t ω = z} ∩ {ω : Env S.A | dL ω.2 z k = n}) ∩
          {ω : Env S.A | ArwStacks.count (ω.1 k) {b} n = c} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨z, n, ⟨rfl, rfl⟩, h⟩
      exact h
  rw [e]
  refine MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun n =>
    ((S.measurable_arrivals t (measurableSet_singleton z)).inter ?_).inter ?_
  · exact ((measurable_pi_apply k).comp (AllMeas.measurable_dL z)) (measurableSet_singleton n)
  · exact AllMeas.measurable_count (fun ω : Env S.A => ω.1 k) (fun m => by fun_prop) _
      (measurableSet_singleton b) n (measurableSet_singleton c)

/-! ### The column of the generating function -/

private lemma law_bits_piCol (hA : AugAdmissible) (x : S.V → Bool) :
    S.law {ω | bits0 ω = x} = ENNReal.ofReal (S.piCol x) := by
  rw [S.law_bits, S.piCol_eq_law hA]
  exact congrArg _ (lawFrom_eq_stab' S.chainData_admissible _ x)

private lemma column_vec (hA : AugAdmissible) (hL : LabelledRealizes)
    (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (hz : z ≤ 1) (h : S.V → ℕ) (ξ : S.V → Bool) :
    S.vec mark z h ξ
      = ∑ x, ENNReal.ofReal (S.piCol x) * S.wlaw (S.markW mark z) (S.start x h) ξ := by
  have hm : ∀ x : S.V → Bool, MeasurableSet {ω : Env S.A | bits0 ω = x} := fun x =>
    S.measurable_bits0 (measurableSet_singleton x)
  have hU : (⋃ x : S.V → Bool, {ω : Env S.A | bits0 ω = x}) = Set.univ :=
    Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨bits0 ω, rfl⟩
  have hd : Pairwise (Function.onFun Disjoint fun x : S.V → Bool =>
      {ω : Env S.A | bits0 ω = x}) := fun x x' hx =>
    Set.disjoint_left.2 fun ω (h1 : bits0 ω = x) (h2 : bits0 ω = x') => hx (h1.symm.trans h2)
  unfold vec
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hm hd, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.restrict_restrict (hm x), ← S.law_bits_piCol hA,
    ← hL S _ (S.markW_le_one mark z hz) x ξ h]
  refine lintegral_congr_ae (ae_restrict_of_ae ((S.ae_arrivals_nonneg h).mono fun ω h0 => ?_))
  exact (S.prod_markW mark z ω _ h0).symm

/-! ### The forced experiment with marked exits -/

private lemma forward_eq_arrivals (i : S.V) (ω : Env S.A) (a : S.A i)
    (hG : ω ∈ S.net.Gev) (hGU : restrictEnv (Finset.univ.erase i) ω
      ∈ (S.net.restrict (Finset.univ.erase i)).Gev)
    (hex : ∃ z, IsLeast {z | S.int (S.input i a) ≤ S.net.H ω z} z)
    (hexU : ∃ w, IsLeast {w | S.net.dest i a ≤ (S.net.restrict (Finset.univ.erase i)).H
      (restrictEnv (Finset.univ.erase i) ω) w} w)
    (hret : S.NoReturn i ω (S.net.forward i a ω)) :
    S.net.forward i a ω = S.arrivals (S.input i a) ω := by
  obtain ⟨z, hz⟩ := hex
  obtain ⟨w, hw⟩ := hexU
  rw [show S.arrivals (S.input i a) ω = z from S.least_eq hz]
  set W : S.V → ℤ := Net.ext0 i w with hW
  have hfwd : S.net.forward i a ω = W := by
    have h : (S.net.restrict (Finset.univ.erase i)).zL (restrictEnv (Finset.univ.erase i) ω)
        (S.net.dest i a) = w := by
      have hex' : ∃ v, IsLeast {v | S.net.dest i a ≤ (S.net.restrict (Finset.univ.erase i)).H
          (restrictEnv (Finset.univ.erase i) ω) v} v := ⟨w, hw⟩
      unfold Net.zL least
      rw [dite_eq_left hex']
      exact hex'.choose_spec.unique hw
    unfold Net.forward
    rw [h]
  rw [hfwd] at hret ⊢
  have hWi : W i = 0 := by simp [hW, Net.ext0]
  have hWk : ∀ k : ↥(Finset.univ.erase i), W k.1 = w k := fun k => by
    simp [hW, Net.ext0]
  have htU : ∀ k : ↥(Finset.univ.erase i), S.int (S.input i a) k.1 = S.net.dest i a k := by
    intro k
    simp [int, input, Net.dest, Finset.ne_of_mem_erase k.2]
  have hti : S.int (S.input i a) i = 0 := by simp [int, input]
  have hHz : S.net.H ω z = S.int (S.input i a) := (LeastSolves_holds S.net ω _ z).2.2 hz
  have hz0 : 0 ≤ z :=
    (LeastMonotone_holds S.net ω 0 (S.int (S.input i a)) 0 z
      fun k => Int.natCast_nonneg _).2.2 (ZeroAtZero_holds S.net ω hG) hz
  have hzW : z ≤ W := by
    refine hz.2 fun k => ?_
    rcases eq_or_ne k i with rfl | hk
    · have h : S.net.arr ω.1 (dL ω.2 W) k = 0 := by
        rw [S.arr_outCount]
        refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun b _ => ?_
        split_ifs with h
        exacts [hret l b h, rfl]
      change S.int (S.input k a) k ≤ W k - S.net.arr ω.1 (dL ω.2 W) k
      rw [h, hti, hWi, sub_zero]
    · have hk' : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩
      have h := hw.1 ⟨k, hk'⟩
      rw [← show (fun l : ↥(Finset.univ.erase i) => W l.1) = w from funext hWk,
        S.H_without i ω W hWi] at h
      exact (htU ⟨k, hk'⟩).le.trans h
  have hzi : z i = 0 := le_antisymm ((hzW i).trans hWi.le) (hz0 i)
  refine le_antisymm (fun k => ?_) hzW
  rcases eq_or_ne k i with rfl | hk
  · rw [hWi, hzi]
  have hk' : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩
  have hsol : w ≤ fun l => z l.1 := by
    refine hw.2 fun l => ?_
    rw [S.H_without i ω z hzi l, hHz, htU]
  exact (hWk ⟨k, hk'⟩).le.trans (hsol ⟨k, hk'⟩)

private lemma forced_marked (mark : ∀ i, Finset (S.A i)) (i : S.V) (η : S.V → Bool)
    (hη : η i = false) (l : ℤ) (ω : Env S.A) (a : S.A i)
    (hG : ω ∈ S.net.Gev) (hGU : restrictEnv (Finset.univ.erase i) ω
      ∈ (S.net.restrict (Finset.univ.erase i)).Gev)
    (hex : ∃ z, IsLeast {z | S.int (S.input i a) ≤ S.net.H ω z} z)
    (hexU : ∃ w, IsLeast {w | S.net.dest i a ≤ (S.net.restrict (Finset.univ.erase i)).H
      (restrictEnv (Finset.univ.erase i) ω) w} w)
    (h0 : ω.2 i 0 = true) (ha : ω.1 i 1 = a) :
    S.net.Forced mark i η l ω ↔
      (S.NoReturn i ω (S.arrivals (S.input i a) ω) ∧
          S.finalBits (S.input i a) ω = Function.update η i true) ∧
        (if a ∈ mark i then 1 else 0) + Net.marked mark ω (S.arrivals (S.input i a) ω) = l := by
  have e : S.net.Forced mark i η l ω ↔ S.net.Forced (fun _ => ∅) i η 0 ω ∧
      (if a ∈ mark i then 1 else 0) + Net.marked mark ω (S.net.forward i a ω) = l := by
    unfold Net.Forced
    simp only [ha, Net.marked, Finset.notMem_empty, Finset.sum_empty, Finset.sum_const_zero,
      ite_false, add_zero, and_true, and_assoc]
  have hf : S.net.Forced (fun _ => ∅) i η 0 ω →
      S.net.forward i a ω = S.arrivals (S.input i a) ω := by
    intro h
    refine S.forward_eq_arrivals i ω a hG hGU hex hexU ?_
    have h3 := h.2.2.1
    rwa [ha] at h3
  rw [e, ← S.forced_iff i η hη ω a hG hGU hex hexU h0 ha]
  exact and_congr_right fun h => by rw [hf h]

private lemma marked_resample (mark : ∀ i, Finset (S.A i)) (i : S.V) (a c : S.A i)
    (ω : Env S.A)
    (h1 : ∃ z, IsLeast {z | S.int (S.input i a) ≤ S.net.H ω z} z)
    (h2 : ∃ z, IsLeast {z | S.int (S.input i a) ≤ S.net.H (S.resample i c ω) z} z)
    (hret : S.NoReturn i ω (S.arrivals (S.input i a) ω)) :
    Net.marked mark (S.resample i c ω) (S.arrivals (S.input i a) (S.resample i c ω))
      = Net.marked mark ω (S.arrivals (S.input i a) ω) := by
  obtain ⟨z, hz⟩ := h1
  obtain ⟨z', hz'⟩ := h2
  have harr : S.arrivals (S.input i a) ω = z := S.least_eq hz
  have hHz : S.net.H ω z = S.int (S.input i a) := (LeastSolves_holds S.net ω _ z).2.2 hz
  rw [harr] at hret
  have hzi : z i = 0 := by
    have h : S.net.arr ω.1 (dL ω.2 z) i = 0 := by
      rw [S.arr_outCount]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with h
      exacts [hret l b h, rfl]
    have h' := congrFun hHz i
    change z i - S.net.arr ω.1 (dL ω.2 z) i = _ at h'
    rw [h, sub_zero] at h'
    simpa [int, input] using h'
  have hH : ∀ v : S.V → ℤ, v i ≤ 0 → S.net.H (S.resample i c ω) v = S.net.H ω v := by
    intro v hv
    unfold Net.H
    change v - S.net.arr (S.resample i c ω).1 (dL ω.2 v) = _
    rw [S.arr_resample i c ω _ (S.dL_nonpos _ _ _ hv)]
  have hle : z' ≤ z := by
    refine hz'.2 ?_
    change S.int (S.input i a) ≤ S.net.H (S.resample i c ω) z
    rw [hH z hzi.le, hHz]
  have heq : z' = z := by
    refine le_antisymm hle (hz.2 ?_)
    change S.int (S.input i a) ≤ S.net.H ω z'
    rw [← hH z' ((hle i).trans hzi.le)]
    exact hz'.1
  rw [harr, show S.arrivals (S.input i a) (S.resample i c ω) = z from (S.least_eq hz').trans heq]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  rcases eq_or_ne k i with rfl | hk
  · rw [S.outCount_at_zero _ _ _ _ hzi, S.outCount_at_zero _ _ _ _ hzi]
  unfold outCount
  change ArwStacks.count (Function.update ω.1 i (Function.update (ω.1 i) 1 c) k) _ _ = _
  rw [Function.update_of_ne hk]
  rfl

private lemma lintegral_pow_nat {α : Type*} [MeasurableSpace α] (μ : Measure α) (z : ℝ≥0∞)
    (f : α → ℕ) (hf : Measurable f) (T : Set α) :
    ∫⁻ ω in T, z ^ f ω ∂μ = ∑' n, z ^ n * μ (T ∩ {ω | f ω = n}) := by
  rw [← lintegral_map (measurable_of_countable fun n : ℕ => z ^ n) hf, lintegral_countable']
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply hf (measurableSet_singleton n),
    Measure.restrict_apply (hf (measurableSet_singleton n)), Set.inter_comm]
  rfl

/-- The forced letter is independent of the event and of the number of marked exits. -/
private lemma integral_letter (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (i : S.V) (a : S.A i)
    (x y : S.V → Bool) :
    ∫⁻ ω in S.Event i a x y ∩ {ω | ω.1 i 1 = a},
        z ^ (Net.marked mark ω (S.arrivals (S.input i a) ω)).toNat ∂S.law
      = S.net.p i a * ∫⁻ ω in S.Event i a x y,
        z ^ (Net.marked mark ω (S.arrivals (S.input i a) ω)).toNat ∂S.law := by
  have := S.law_prob
  set m : Env S.A → ℕ := fun ω => (Net.marked mark ω (S.arrivals (S.input i a) ω)).toNat with hm
  have hmm : Measurable m :=
    (measurable_of_countable Int.toNat).comp (S.measurable_marked mark (S.input i a))
  rw [lintegral_pow_nat S.law z m hmm, lintegral_pow_nat S.law z m hmm,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  set E : Set (Env S.A) := S.Event i a x y ∩ {ω | m ω = n} with hE
  have step : ∀ (c : S.A i) (ω : Env S.A),
      (∃ z, IsLeast {z | S.int (S.input i a) ≤ S.net.H ω z} z) →
      (∃ z, IsLeast {z | S.int (S.input i a) ≤ S.net.H (S.resample i c ω) z} z) →
      ω ∈ E → S.resample i c ω ∈ E := by
    rintro c ω h1 h2 ⟨he, hn⟩
    refine ⟨S.Event_resample i a x y c ω h1 h2 he, ?_⟩
    change (Net.marked mark (S.resample i c ω)
      (S.arrivals (S.input i a) (S.resample i c ω))).toNat = n
    rw [S.marked_resample mark i a c ω h1 h2 he.2]
    exact hn
  have h1 : ∀ᵐ q ∂(S.net.p i).toMeasure.prod S.law,
      ∃ z, IsLeast {z | S.int (S.input i a) ≤ S.net.H q.2 z} z :=
    Measure.quasiMeasurePreserving_snd.ae (S.ae_least _)
  have h2 : ∀ᵐ q ∂(S.net.p i).toMeasure.prod S.law,
      ∃ z, IsLeast {z | S.int (S.input i a) ≤ S.net.H (S.resample i q.1 q.2) z} z :=
    (S.resample_preserving i).quasiMeasurePreserving.ae (S.ae_least _)
  have hletter : S.law (E ∩ {ω | ω.1 i 1 = a}) = S.net.p i a * S.law E := by
    refine S.law_letter i a E
      ((S.measurableSet_Event i a x y).inter (hmm (measurableSet_singleton n))) ?_
    filter_upwards [h1, h2] with q q1 q2
    have back : S.resample i (q.2.1 i 1) (S.resample i q.1 q.2) = q.2 := by
      simp [resample]
    refine ⟨fun h => ?_, step q.1 q.2 q1 q2⟩
    have := step (q.2.1 i 1) _ q2 (by rwa [back]) h
    rwa [back] at this
  rw [Set.inter_right_comm, ← hE, hletter]
  ring

private lemma prod_killW (i : S.V) (ω : Env S.A) (v : S.V → ℤ) (hv : 0 ≤ v) :
    ∏ k, ∏ b, S.killW i k b ^ (outCount ω v k b).toNat
      = if S.NoReturn i ω v then 1 else 0 := by
  split_ifs with hr
  · refine Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun b _ => ?_
    unfold killW
    split_ifs with hk
    · rw [hr k b hk, Int.toNat_zero, pow_zero]
    · rw [one_pow]
  · unfold NoReturn at hr
    push Not at hr
    obtain ⟨k, b, hk, hne⟩ := hr
    refine Finset.prod_eq_zero (Finset.mem_univ k)
      (Finset.prod_eq_zero (Finset.mem_univ b) ?_)
    unfold killW
    rw [ite_eq_left hk, zero_pow]
    have := S.outCount_nonneg ω hv k b
    omega

/-- `LabelledRealizes` with weight zero on the letters into `i` and `z` on the other marks. -/
private lemma integral_Event_marked (hL : LabelledRealizes) (mark : ∀ i, Finset (S.A i))
    (z : ℝ≥0∞) (hz : z ≤ 1) (i : S.V) (a : S.A i) (x y : S.V → Bool) :
    ∫⁻ ω in S.Event i a x y, z ^ (Net.marked mark ω (S.arrivals (S.input i a) ω)).toNat ∂S.law
      = S.law {ω | bits0 ω = x}
        * S.wlaw (fun k b => S.killW i k b * S.markW mark z k b) (S.start x (S.input i a)) y := by
  have hN := S.measurableSet_noReturn i (S.input i a)
  rw [← hL S _ (fun k b => mul_le_one' (S.killW_le_one i k b) (S.markW_le_one mark z hz k b))
    x y (S.input i a)]
  have e : ∀ᵐ ω ∂S.law.restrict {ω | bits0 ω = x ∧ S.finalBits (S.input i a) ω = y},
      (∏ k, ∏ b, (S.killW i k b * S.markW mark z k b)
          ^ (outCount ω (S.arrivals (S.input i a) ω) k b).toNat)
        = {ω | S.NoReturn i ω (S.arrivals (S.input i a) ω)}.indicator
          (fun ω => z ^ (Net.marked mark ω (S.arrivals (S.input i a) ω)).toNat) ω := by
    refine ae_restrict_of_ae ((S.ae_arrivals_nonneg (S.input i a)).mono fun ω h => ?_)
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [S.prod_killW i ω _ h, S.prod_markW mark z ω _ h, Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, ite_mul, one_mul, zero_mul]
  rw [lintegral_congr_ae e, lintegral_indicator hN, Measure.restrict_restrict hN, Set.inter_comm]
  rfl

/-- The sum over `l` of the forced experiment with `l` marked exits. -/
private lemma tsum_forced (hA : AugAdmissible) (hL : LabelledRealizes) (hC : CemeteryLaw)
    (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (hz : z ≤ 1) (i : S.V) (η : S.V → Bool)
    (hη : η i = false) (x : S.V → Bool) (hx : x i = true) :
    ∑' l : ℕ, S.law {ω | bits0 ω = x ∧ S.net.Forced mark i η l ω} * z ^ l
      = S.law {ω | bits0 ω = x} * ENNReal.ofReal
        (∑ a, (S.net.p i a * S.markW mark z i a).toReal *
          S.killedTest (S.markW mark z) i η (S.liftC (S.forcedState i x a))) := by
  have hr := S.markW_le_one mark z hz
  set y := Function.update η i true with hy
  set c : S.A i → ℕ := fun a => if a ∈ mark i then 1 else 0 with hc
  set m : S.A i → Env S.A → ℕ :=
    fun a ω => (Net.marked mark ω (S.arrivals (S.input i a) ω)).toNat with hm
  set E : S.A i → Set (Env S.A) := fun a => S.Event i a x y ∩ {ω | ω.1 i 1 = a} with hE
  have hmm : ∀ a, Measurable (m a) := fun a =>
    (measurable_of_countable Int.toNat).comp (S.measurable_marked mark (S.input i a))
  have hU : ∀ a : S.A i, ∀ᵐ ω ∂S.law, ∃ w, IsLeast {w | S.net.dest i a ≤
      (S.net.restrict (Finset.univ.erase i)).H (restrictEnv (Finset.univ.erase i) ω) w} w := by
    intro a
    have hstat := S.iidStationary
    have hR := RestrictLaw_holds (V := S.V) (A := S.A) S.net (iidBits S.s) hstat
      (Finset.univ.erase i)
    have h := LeastExists_holds (S.net.restrict (Finset.univ.erase i))
      (restrictBits (Finset.univ.erase i) (iidBits S.s))
      (RestrictStationary_holds _ hstat _) (RestrictTransient_holds S.net S.transient _)
    exact cond_absolutelyContinuous.ae_le
      ((hR.quasiMeasurePreserving.ae h).mono fun _ h => (h (S.net.dest i a)).2.2)
  have hslice : ∀ l : ℕ, S.law {ω | bits0 ω = x ∧ S.net.Forced mark i η l ω}
      = ∑ a, S.law (E a ∩ {ω | c a + m a ω = l}) := by
    intro l
    set F : Set (Env S.A) := {ω | bits0 ω = x ∧ S.net.Forced mark i η l ω} with hF
    have hf : Measurable fun ω : Env S.A => ω.1 i 1 := by fun_prop
    have h := sum_measure_preimage_singleton (μ := S.law.restrict F)
      (Finset.univ : Finset (S.A i)) (f := fun ω => ω.1 i 1)
      fun a _ => hf (measurableSet_singleton a)
    rw [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at h
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Measure.restrict_apply (hf (measurableSet_singleton a))]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [S.ae_least (S.input i a), hU a, S.ae_arrivals_nonneg (S.input i a),
      ae_cond_mem (AllMeasurable_holds S.net).2.1] with ω h1 h2 h3 hG
    change (ω.1 i 1 = a ∧ bits0 ω = x ∧ S.net.Forced mark i η l ω) ↔
      (((bits0 ω = x ∧ S.finalBits (S.input i a) ω = y) ∧
        S.NoReturn i ω (S.arrivals (S.input i a) ω)) ∧ ω.1 i 1 = a) ∧ c a + m a ω = l
    have hcount : (if a ∈ mark i then 1 else 0)
          + Net.marked mark ω (S.arrivals (S.input i a) ω) = (l : ℤ) ↔ c a + m a ω = l := by
      have h4 := S.marked_nonneg mark ω _ h3
      simp only [hc, hm]
      split_ifs <;> omega
    have key : bits0 ω = x → ω.1 i 1 = a → (S.net.Forced mark i η l ω ↔
        (S.NoReturn i ω (S.arrivals (S.input i a) ω) ∧ S.finalBits (S.input i a) ω = y) ∧
          c a + m a ω = l) := by
      intro hb ha
      rw [← hcount]
      exact S.forced_marked mark i η hη l ω a hG (Heredity_holds (net := S.net) _ ω hG) h1 h2
        (by rw [← hx, ← hb]; rfl) ha
    constructor
    · rintro ⟨ha, hb, hf⟩
      obtain ⟨⟨hr', hfin⟩, hn⟩ := (key hb ha).1 hf
      exact ⟨⟨⟨⟨hb, hfin⟩, hr'⟩, ha⟩, hn⟩
    · rintro ⟨⟨⟨⟨hb, hfin⟩, hr'⟩, ha⟩, hn⟩
      exact ⟨ha, hb, (key hb ha).2 ⟨⟨hr', hfin⟩, hn⟩⟩
  have hterm : ∀ a, ∑' l : ℕ, z ^ l * S.law (E a ∩ {ω | c a + m a ω = l})
      = S.law {ω | bits0 ω = x} * ENNReal.ofReal
        ((S.net.p i a * S.markW mark z i a).toReal *
          S.killedTest (S.markW mark z) i η (S.liftC (S.forcedState i x a))) := by
    intro a
    have hfin : S.net.p i a * S.markW mark z i a ≠ ∞ :=
      ENNReal.mul_ne_top ((S.net.p i).apply_ne_top a) (ne_top_of_le_ne_top ENNReal.one_ne_top
        (hr i a))
    have hcz : z ^ c a = S.markW mark z i a := by
      simp only [hc, markW]
      split_ifs <;> simp
    have h1 : ∑' l : ℕ, z ^ l * S.law (E a ∩ {ω | c a + m a ω = l})
        = S.markW mark z i a * (S.net.p i a * ∫⁻ ω in S.Event i a x y, z ^ m a ω ∂S.law) := by
      rw [← lintegral_pow_nat S.law z (fun ω => c a + m a ω) ((hmm a).const_add (c a)) (E a)]
      simp only [pow_add]
      rw [lintegral_const_mul (z ^ c a)
        (show Measurable fun ω => z ^ m a ω from
          (measurable_of_countable fun n : ℕ => z ^ n).comp (hmm a)), hcz]
      exact congrArg _ (S.integral_letter mark z i a x y)
    rw [h1, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    by_cases ha : S.net.head i a = some i
    · have h0 : S.net.p i a = 0 := by
        have h := S.zeroDiag i
        unfold Net.P at h
        rw [Matrix.of_apply, Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ => by split_ifs <;> simp)] at h
        have := h a (Finset.mem_univ a)
        rw [ite_eq_left ha, ENNReal.toReal_eq_zero_iff] at this
        exact this.resolve_right ((S.net.p i).apply_ne_top a)
      simp [h0]
    have hs := S.start_forced i x hx a ha
    rw [S.integral_Event_marked hL mark z hz,
      show S.input i a = fun k => if k ≠ i ∧ S.net.head i a = some k then 1 else 0 from rfl,
      hs.1, S.wlaw_column hA hC _ hr i η hη _ hs.2]
    ring
  calc ∑' l : ℕ, S.law {ω | bits0 ω = x ∧ S.net.Forced mark i η l ω} * z ^ l
      = ∑' l : ℕ, ∑ a, z ^ l * S.law (E a ∩ {ω | c a + m a ω = l}) :=
        tsum_congr fun l => by rw [hslice, mul_comm, Finset.mul_sum]
    _ = ∑ a, ∑' l : ℕ, z ^ l * S.law (E a ∩ {ω | c a + m a ω = l}) :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
          (S.killedTest_nonneg hA _ hr i η _), Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => hterm a

/-! ### `M_i(z)` on a column -/

private lemma column_Mop (hA : AugAdmissible) (hL : LabelledRealizes) (hC : CemeteryLaw)
    (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (hz : z ≤ 1) (μ : (S.V → Bool) → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (i : S.V) (η : S.V → Bool) :
    S.Mop mark z i (fun x => ENNReal.ofReal (μ x)) η
      = ENNReal.ofReal (S.Mz (S.markW mark z) i μ η) := by
  have hr := S.markW_le_one mark z hz
  have hs := S.s_pos i
  have hs1 : 0 ≤ 1 - S.s i := (sub_pos.2 (S.s_lt i)).le
  set G : (S.V → Bool) → ℝ := fun x => ∑ a, (S.net.p i a * S.markW mark z i a).toReal *
    S.killedTest (S.markW mark z) i η (S.liftC (S.forcedState i x a)) with hG
  have hG0 : ∀ x, 0 ≤ G x := fun x => Finset.sum_nonneg fun a _ =>
    mul_nonneg ENNReal.toReal_nonneg (S.killedTest_nonneg hA _ hr i η _)
  have hGt : η i = true → ∀ x, G x = 0 := fun h x => Finset.sum_eq_zero fun a _ => by
    rw [S.killedTest_of_true hA _ hr i η h, mul_zero]
  set D : (S.V → Bool) → ℝ := fun x =>
    (if x = η then (if η i = true then 1 else 1 - S.s i) else 0)
      + (if x i = true then (1 - S.s i) * G x else 0) with hD
  have hD0 : ∀ x, 0 ≤ D x := by
    intro x
    refine add_nonneg ?_ ?_
    · split_ifs
      exacts [zero_le_one, hs1, le_rfl]
    · split_ifs
      exacts [mul_nonneg hs1 (hG0 x), le_rfl]
  -- the finite chain side
  have hterm : ∀ x, D x * μ x = (if x = η then μ x else 0) - S.s i * (μ x *
      proj (S.aug (S.markW mark z)) S.onV S.cem (some i) (S.ind η) (S.liftC (ofPattern x))) := by
    intro x
    rw [S.proj_column hA _ hr i η x]
    simp only [hD]
    cases h : x i
    · simp only [Bool.false_eq_true, ite_false, add_zero]
      by_cases e : x = η
      · have h' : η i = false := e ▸ h
        simp only [e, h', Bool.false_eq_true, ite_false, ite_true]
        ring
      · simp [e]
    · simp only [ite_true]
      change _ = _ - S.s i * (μ x * (-((1 - S.s i) / S.s i) * G x))
      by_cases e : x = η
      · have h' : η i = true := e ▸ h
        simp [e, h', hGt h']
      · simp only [e, ite_false, zero_add, zero_sub]
        field_simp
  have hMz : S.Mz (S.markW mark z) i μ η = ∑ x, D x * μ x := by
    unfold Mz Qop colF
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ η μ, ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum]
  -- the stack side
  have hrow : ∀ ξ, ∑' l : ℕ, S.net.weight S.s mark i ξ (l : ℤ) η * z ^ l
      = ENNReal.ofReal (D ξ) := by
    intro ξ
    have hempty : η i = true → ∀ l : ℤ,
        S.law {ω | bits0 ω = ξ ∧ S.net.Forced mark i η l ω} = 0 := by
      intro h l
      rw [← measure_empty (μ := S.law)]
      refine congrArg _ (Set.eq_empty_of_forall_notMem fun ω hω => ?_)
      have h' : η i = false := hω.2.2.1
      rw [h] at h'
      exact Bool.noConfusion h'
    have hw : ∀ l : ℕ, S.net.weight S.s mark i ξ (l : ℤ) η
        = if η = ξ ∧ (l : ℤ) = 0 then (if ξ i = true then 1 else ENNReal.ofReal (1 - S.s i))
          else if ξ i = true then ENNReal.ofReal (1 - S.s i) *
            (S.law {ω | bits0 ω = ξ ∧ S.net.Forced mark i η l ω} / S.law {ω | bits0 ω = ξ})
          else 0 := fun _ => rfl
    by_cases e : ξ = η
    · subst e
      rw [tsum_eq_single 0]
      · rw [hw, pow_zero, mul_one, ite_eq_left ⟨rfl, Nat.cast_zero⟩]
        cases h : ξ i
        · simp [hD, h]
        · simp [hD, h, hGt h]
      · intro l hl
        have hl' : (l : ℤ) ≠ 0 := by exact_mod_cast hl
        rw [hw, ite_eq_right fun c => hl' c.2]
        cases h : ξ i
        · simp
        · simp [hempty h]
    have e' : η ≠ ξ := Ne.symm e
    simp only [hw, e', false_and, ite_false]
    have hDξ : D ξ = if ξ i = true then (1 - S.s i) * G ξ else 0 := by
      simp only [hD, e, ite_false, zero_add]
    cases h : ξ i
    · simp [hDξ, h]
    simp only [ite_true]
    cases h' : η i
    swap
    · simp [hempty h', hDξ, h, hGt h']
    have hB : S.law {ω | bits0 ω = ξ} = ENNReal.ofReal (S.piCol ξ) := S.law_bits_piCol hA ξ
    have hB0 : S.law {ω | bits0 ω = ξ} ≠ 0 := by
      rw [hB, S.piCol_eq_law hA]
      exact (ENNReal.ofReal_pos.2 (S.chain_law_pos ξ)).ne'
    have hBt : S.law {ω | bits0 ω = ξ} ≠ ∞ := by
      rw [hB]
      exact ENNReal.ofReal_ne_top
    have hsum := S.tsum_forced hA hL hC mark z hz i η h' ξ h
    change _ = _ * ENNReal.ofReal (G ξ) at hsum
    have hl : ∀ l : ℕ, ENNReal.ofReal (1 - S.s i) *
          (S.law {ω | bits0 ω = ξ ∧ S.net.Forced mark i η l ω} / S.law {ω | bits0 ω = ξ}) * z ^ l
        = ENNReal.ofReal (1 - S.s i) * (S.law {ω | bits0 ω = ξ})⁻¹ *
          (S.law {ω | bits0 ω = ξ ∧ S.net.Forced mark i η l ω} * z ^ l) := fun l => by
      rw [div_eq_mul_inv]
      ring
    rw [tsum_congr hl, ENNReal.tsum_mul_left, hsum, mul_assoc,
      ← mul_assoc (S.law {ω | bits0 ω = ξ})⁻¹, ENNReal.inv_mul_cancel hB0 hBt, one_mul, hDξ,
      ite_eq_left h, ENNReal.ofReal_mul hs1]
  unfold Mop
  rw [hMz, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hD0 x) (hμ x)]
  exact Finset.sum_congr rfl fun ξ _ => by rw [hrow, ENNReal.ofReal_mul (hD0 ξ)]

end Sys

open Sys

theorem pI4_holds : pI4 := by
  intro _ _ _ hL hA hC S mark _ z _ hz h
  exact ⟨fun ξ => S.column_vec hA hL mark z hz h ξ,
    fun μ hμ i η => S.column_Mop hA hL hC mark z hz μ hμ i η⟩

end ArwLower
