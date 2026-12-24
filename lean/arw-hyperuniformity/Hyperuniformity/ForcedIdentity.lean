/-
The identity `π^0 = a_i B(1) π^1` on the stacks. The chain with weight zero on the letters into `i`
gives the probability that the stabilization of one particle sent out from `i` has no jump into
`i`. Path by path this is the forced experiment, which is run in the network without `i`, and it
does not read the letter used for the forced jump.
-/
import Hyperuniformity.ForcedChain
import ArwStacks.AllMeasurable
import ArwStacks.ShiftBijection
import ArwStacks.ShiftsPreserve
import ArwStacks.CountCocycle
import ArwStacks.BitLawsStationary
import ArwStacks.LeastExists
import ArwStacks.LeastSolves
import ArwStacks.LeastMonotone
import ArwStacks.RestZero
import ArwStacks.RestrictStationary
import ArwStacks.RestrictTransient
import ArwStacks.RestrictLaw
import ArwStacks.Heredity
import ArwStacks.ChainLaw
import ArwStacks.PopCompare
import ArwStacks.TerminalLawARW

open MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

/-! ### The law of the current bits -/

lemma iidStationary : Stationary (iidBits S.s) :=
  (BitLawsStationary_holds S.V).1 S.s

lemma law_prob : IsProbabilityMeasure S.law := by
  have hstat := S.iidStationary
  have : IsProbabilityMeasure (iidBits S.s) := hstat.prob
  have : IsProbabilityMeasure S.net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (S.net.law (iidBits S.s)) := by unfold Net.law; infer_instance
  obtain ⟨hdet, -, hG⟩ := (SelectionProb_holds : SelectionProb S.net (iidBits S.s)) hstat
    S.transient
  refine cond_isProbabilityMeasure ?_
  rw [hG]
  exact (ENNReal.ofReal_pos.2 hdet).ne'

lemma measurable_bits0 : Measurable (bits0 : Env S.A → S.V → Bool) :=
  show Measurable fun (ω : Env S.A) i => ω.2 i 0 by fun_prop

/-- The current bits have the law of the finite chain started with every site active. -/
lemma law_bits (x : S.V → Bool) :
    S.law {ω | bits0 ω = x}
      = ENNReal.ofReal (ArwMonotonicity.law S.chainData (fun _ => 1) x) := by
  have hstat := S.iidStationary
  have hmeas : AllMeasurable S.net := AllMeasurable_holds S.net
  have hsp : ShiftsPreserve S.net (iidBits S.s) := ShiftsPreserve_holds S.net (iidBits S.s)
  have hPhi : Measurable (S.net.Phi 0) :=
    (Bij.measure_inter_preimage_Phi (net := S.net) (ν := iidBits S.s) CountCocycle_holds hsp
      hmeas hstat S.transient 0).1
  have hmap : Measure.map (S.net.Phi 0) (S.net.lawF (iidBits S.s)) = S.law :=
    ShiftBijection_holds (net := S.net) (ν := iidBits S.s) CountCocycle_holds hsp hmeas hstat
      S.transient 0
  have hs : (fun i => S.chainData.lam i / (1 + S.chainData.lam i)) = S.s :=
    funext fun i => S.chainData_sleepProb i
  have h := TerminalLawARW_holds S.net S.chainData S.chainData_admissible rfl 0 x
  rw [hs] at h
  have hX : MeasurableSet {ω : Env S.A | bits0 ω = x} :=
    S.measurable_bits0 (measurableSet_singleton x)
  rw [← h, ← hmap, Measure.map_apply hPhi hX]
  refine congrArg _ (Set.ext fun ω => ?_)
  have e : bits0 (S.net.Phi 0 ω) = S.net.eta ω 0 := by
    funext i
    change ω.2 i (S.net.zsol ω 0 i + 0) = ω.2 i (S.net.zsol ω 0 i)
    rw [add_zero]
  change bits0 (S.net.Phi 0 ω) = x ↔ S.net.eta ω 0 = x
  rw [e]

/-! ### Counts -/

private lemma count_letters {α : Type*} [Fintype α] (s : ℤ → α) (T : Set α) (l : ℤ) :
    ArwStacks.count s T l = ∑ b, T.indicator (fun b => ArwStacks.count s {b} l) b := by
  have h : ∀ k : ℤ, (if s k ∈ T then (1 : ℤ) else 0)
      = ∑ b, if b ∈ T then (if s k ∈ ({b} : Set α) then (1 : ℤ) else 0) else 0 := by
    intro k
    rw [Finset.sum_eq_single (s k)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have e : ∀ I : Finset ℤ, (∑ k ∈ I, if s k ∈ T then (1 : ℤ) else 0)
      = ∑ b, if b ∈ T then (∑ k ∈ I, if s k ∈ ({b} : Set α) then (1 : ℤ) else 0) else 0 := by
    intro I
    rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  unfold ArwStacks.count
  rw [e, e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b ∈ T
  · rw [Set.indicator_of_mem hb, ite_eq_left hb, ite_eq_left hb]
    rfl
  · rw [Set.indicator_of_notMem hb, ite_eq_right hb, ite_eq_right hb, sub_zero]

lemma arr_outCount (ω : Env S.A) (v : S.V → ℤ) (j : S.V) :
    S.net.arr ω.1 (dL ω.2 v) j
      = ∑ k, ∑ b, if S.net.head k b = some j then outCount ω v k b else 0 := by
  unfold Net.arr outCount
  refine Finset.sum_congr rfl fun k _ => (count_letters _ _ _).trans
    (Finset.sum_congr rfl fun b _ => ?_)
  by_cases h : S.net.head k b = some j
  · rw [ite_eq_left h]
    exact Set.indicator_of_mem (show b ∈ {a | S.net.head k a = some j} from h) _
  · rw [ite_eq_right h]
    exact Set.indicator_of_notMem (show b ∉ {a | S.net.head k a = some j} from h) _

private lemma dL_zero_at (b : Bits S.V) (v : S.V → ℤ) (k : S.V) (h : v k = 0) :
    dL b v k = 0 := by
  simp [dL, dep, bit, h]

lemma dL_nonpos (b : Bits S.V) (v : S.V → ℤ) (k : S.V) (h : v k ≤ 0) :
    dL b v k ≤ 0 := by
  rcases eq_or_lt_of_le h with h0 | h0
  · exact (S.dL_zero_at b v k h0).le
  · simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply]
    split_ifs <;> omega

private lemma dL_le (b : Bits S.V) {v w : S.V → ℤ} (h : v ≤ w) : dL b v ≤ dL b w :=
  sub_le_sub_right (Compare.dep_mono b h) _

private lemma outCount_le (ω : Env S.A) {v w : S.V → ℤ} (h : v ≤ w) (k : S.V) (b : S.A k) :
    outCount ω v k b ≤ outCount ω w k b :=
  Least.count_mono _ _ (S.dL_le ω.2 h k)

lemma outCount_at_zero (ω : Env S.A) (v : S.V → ℤ) (k : S.V) (b : S.A k) (h : v k = 0) :
    outCount ω v k b = 0 := by
  unfold outCount
  rw [S.dL_zero_at _ _ _ h, Compare.count_zero]

lemma outCount_nonneg (ω : Env S.A) {v : S.V → ℤ} (h : 0 ≤ v) (k : S.V) (b : S.A k) :
    0 ≤ outCount ω v k b := by
  refine le_trans ?_ (S.outCount_le ω h k b)
  rw [S.outCount_at_zero ω 0 k b rfl]

lemma least_eq {T : Set (S.V → ℤ)} {z : S.V → ℤ} (h : IsLeast T z) : least T = z := by
  have hex : ∃ w, IsLeast T w := ⟨z, h⟩
  unfold least
  rw [dite_eq_left hex]
  exact hex.choose_spec.unique h

/-! ### The forced experiment and the full stabilization -/

/-- One arrival at the site to which the letter `a` leads from `i`, none at `i`. -/
def input (i : S.V) (a : S.A i) : S.V → ℕ :=
  fun k => if k ≠ i ∧ S.net.head i a = some k then 1 else 0

/-- No jump into `i` among those counted by `z`. -/
def NoReturn (i : S.V) (ω : Env S.A) (z : S.V → ℤ) : Prop :=
  ∀ k b, S.net.head k b = some i → outCount ω z k b = 0

lemma H_without (i : S.V) (ω : Env S.A) (v : S.V → ℤ) (hv : v i = 0)
    (k : ↥(Finset.univ.erase i)) :
    (S.net.restrict (Finset.univ.erase i)).H (restrictEnv (Finset.univ.erase i) ω)
      (fun k => v k.1) k = S.net.H ω v k.1 := by
  have hhead : ∀ j : ↥(Finset.univ.erase i),
      {b | (S.net.restrict (Finset.univ.erase i)).head j b = some k}
        = {b | S.net.head j.1 b = some k.1} := by
    intro j
    ext b
    change (S.net.head j.1 b).bind
      (fun l => if h : l ∈ Finset.univ.erase i then some ⟨l, h⟩ else none) = some k ↔ _
    change _ ↔ S.net.head j.1 b = some k.1
    cases S.net.head j.1 b with
    | none => simp
    | some l =>
      rw [Option.bind_some, Option.some_inj]
      split_ifs with hl
      · rw [Option.some_inj, Subtype.ext_iff]
      · exact ⟨fun h => by simp at h, fun h => absurd (h ▸ k.2) hl⟩
  unfold Net.H Net.arr
  change v k.1 - ∑ j : ↥(Finset.univ.erase i), ArwStacks.count (ω.1 j.1)
      {b | (S.net.restrict (Finset.univ.erase i)).head j b = some k} (dL ω.2 v j.1)
    = v k.1 - ∑ j, ArwStacks.count (ω.1 j) {b | S.net.head j b = some k.1} (dL ω.2 v j)
  simp only [hhead]
  refine congrArg _ ?_
  rw [Finset.sum_coe_sort (Finset.univ.erase i)
    (fun j => ArwStacks.count (ω.1 j) {b | S.net.head j b = some k.1} (dL ω.2 v j))]
  refine Finset.sum_erase _ ?_
  rw [S.dL_zero_at _ _ _ hv, Compare.count_zero]

lemma forced_iff (i : S.V) (η : S.V → Bool) (hη : η i = false) (ω : Env S.A) (a : S.A i)
    (hG : ω ∈ S.net.Gev) (hGU : restrictEnv (Finset.univ.erase i) ω
      ∈ (S.net.restrict (Finset.univ.erase i)).Gev)
    (hex : ∃ z, IsLeast {z | S.int (S.input i a) ≤ S.net.H ω z} z)
    (hexU : ∃ w, IsLeast {w | S.net.dest i a ≤ (S.net.restrict (Finset.univ.erase i)).H
      (restrictEnv (Finset.univ.erase i) ω) w} w)
    (h0 : ω.2 i 0 = true) (ha : ω.1 i 1 = a) :
    S.net.Forced (fun _ => ∅) i η 0 ω ↔
      S.NoReturn i ω (S.arrivals (S.input i a) ω) ∧
        S.finalBits (S.input i a) ω = Function.update η i true := by
  obtain ⟨z, hz⟩ := hex
  obtain ⟨w, hw⟩ := hexU
  have harr : S.arrivals (S.input i a) ω = z := S.least_eq hz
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
  have hWi : W i = 0 := by simp [hW, Net.ext0]
  have hWk : ∀ k : ↥(Finset.univ.erase i), W k.1 = w k := fun k => by
    simp [hW, Net.ext0]
  have hWU : (fun k : ↥(Finset.univ.erase i) => W k.1) = w := funext hWk
  have htU : ∀ k : ↥(Finset.univ.erase i), S.int (S.input i a) k.1 = S.net.dest i a k := by
    intro k
    simp [int, input, Net.dest, Finset.ne_of_mem_erase k.2]
  have hti : S.int (S.input i a) i = 0 := by simp [int, input]
  have hHz : S.net.H ω z = S.int (S.input i a) := (LeastSolves_holds S.net ω _ z).2.2 hz
  have hz0 : 0 ≤ z := by
    refine (LeastMonotone_holds S.net ω 0 (S.int (S.input i a)) 0 z fun k => ?_).2.2
      (ZeroAtZero_holds S.net ω hG) hz
    exact Int.natCast_nonneg _
  have hw0 : 0 ≤ w := by
    refine (LeastMonotone_holds (S.net.restrict (Finset.univ.erase i))
      (restrictEnv (Finset.univ.erase i) ω) 0 (S.net.dest i a) 0 w fun k => ?_).2.2
      (ZeroAtZero_holds _ _ hGU) hw
    unfold Net.dest
    rw [Pi.zero_apply]
    split_ifs <;> norm_num
  have hW0 : 0 ≤ W := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · exact hWi.ge
    · have hk' : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩
      exact (hw0 ⟨k, hk'⟩).trans (hWk ⟨k, hk'⟩).ge
  -- if `z` does not move `i` then `W ≤ z`
  have hWz : z i = 0 → W ≤ z := by
    intro hzi k
    rcases eq_or_ne k i with rfl | hk
    · rw [hWi, hzi]
    have hk' : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩
    have hsol : w ≤ fun l => z l.1 := by
      refine hw.2 fun l => ?_
      rw [S.H_without i ω z hzi l, hHz, htU]
    exact (hWk ⟨k, hk'⟩).le.trans (hsol ⟨k, hk'⟩)
  -- if `W` does not return to `i` then `z ≤ W`
  have hzW : S.NoReturn i ω W → z ≤ W := by
    intro hret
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
      rw [← hWU, S.H_without i ω W hWi] at h
      exact (htU ⟨k, hk'⟩).le.trans h
  have hbits : ∀ v : S.V → ℤ, v i = 0 →
      ((fun k => ω.2 k (v k)) = Function.update η i true ↔ ∀ k, k ≠ i → ω.2 k (v k) = η k) := by
    intro v hv
    constructor
    · intro h k hk
      have := congrFun h k
      rwa [Function.update_of_ne hk] at this
    · intro h
      funext k
      rcases eq_or_ne k i with rfl | hk
      · rw [Function.update_self, hv, h0]
      · rw [Function.update_of_ne hk, h k hk]
  have hforced : S.net.Forced (fun _ => ∅) i η 0 ω ↔
      (∀ k, k ≠ i → ω.2 k (W k) = η k) ∧ S.NoReturn i ω W := by
    unfold Net.Forced
    rw [ha]
    simp only [hfwd, hη, Net.marked, Finset.notMem_empty, Finset.sum_empty,
      Finset.sum_const_zero, ite_false, add_zero, true_and, and_true]
    rfl
  rw [hforced, harr]
  change _ ↔ S.NoReturn i ω z ∧ (fun k => ω.2 k (S.arrivals (S.input i a) ω k)) = _
  rw [harr]
  constructor
  · rintro ⟨hb, hret⟩
    have hle := hzW hret
    have hzi : z i = 0 := le_antisymm ((hle i).trans hWi.le) (hz0 i)
    have he : z = W := le_antisymm hle (hWz hzi)
    rw [he]
    exact ⟨hret, (hbits W hWi).2 hb⟩
  · rintro ⟨hret, hb⟩
    have hzi : z i = 0 := by
      have h : S.net.arr ω.1 (dL ω.2 z) i = 0 := by
        rw [S.arr_outCount]
        refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun b _ => ?_
        split_ifs with h
        exacts [hret l b h, rfl]
      have h' := congrFun hHz i
      change z i - S.net.arr ω.1 (dL ω.2 z) i = _ at h'
      rwa [h, hti, sub_zero] at h'
    have hle := hWz hzi
    have hretW : S.NoReturn i ω W := fun k b h =>
      le_antisymm ((S.outCount_le ω hle k b).trans (hret k b h).le)
        (S.outCount_nonneg ω hW0 k b)
    have he : z = W := le_antisymm (hzW hretW) hle
    rw [he] at hb
    exact ⟨(hbits W hWi).1 hb, hretW⟩

/-! ### The forced letter is not read -/

/-- Replace the first unread letter at `i`. -/
def resample (i : S.V) (c : S.A i) (ω : Env S.A) : Env S.A :=
  (Function.update ω.1 i (Function.update (ω.1 i) 1 c), ω.2)

private lemma letter_preserving {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun q : α × (ℤ → α) => Function.update q.2 1 q.1)
      (μ.prod (Measure.infinitePi fun _ : ℤ => μ)) (Measure.infinitePi fun _ : ℤ => μ) := by
  have hm : Measurable fun q : α × (ℤ → α) => Function.update q.2 1 q.1 := by
    refine Measurable.of_eval fun k => ?_
    rcases eq_or_ne k 1 with rfl | hk
    · simp only [Function.update_self]
      exact measurable_fst
    · simp only [Function.update_of_ne hk]
      exact (measurable_pi_apply k).comp measurable_snd
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun k _ => ht k)]
  have h1 : (fun q : α × (ℤ → α) => Function.update q.2 1 q.1) ⁻¹' Set.pi s t
      = (if 1 ∈ s then t 1 else Set.univ) ×ˢ Set.pi (s.erase 1 : Finset ℤ) t := by
    ext ⟨c, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, fun k hk => by simpa [Function.update_of_ne hk.1] using h k hk.2⟩
      split_ifs with h0
      exacts [by simpa using h 1 h0, Set.mem_univ c]
    · rintro ⟨h0, h2⟩ k hk
      rcases eq_or_ne k 1 with rfl | hk1
      · rw [ite_eq_left hk] at h0
        simpa using h0
      · simpa [Function.update_of_ne hk1] using h2 k ⟨hk1, hk⟩
  rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ (fun k _ => ht k)]
  split_ifs with h0
  · exact Finset.mul_prod_erase s (fun k => μ (t k)) h0
  · rw [Finset.erase_eq_of_notMem h0, measure_univ, one_mul]

lemma arr_resample (i : S.V) (c : S.A i) (ω : Env S.A) (y : S.V → ℤ) (hy : y i ≤ 0) :
    S.net.arr (S.resample i c ω).1 y = S.net.arr ω.1 y := by
  funext j
  unfold Net.arr
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases eq_or_ne k i with rfl | hk
  · change ArwStacks.count (Function.update ω.1 k (Function.update (ω.1 k) 1 c) k) _ _ = _
    rw [Function.update_self]
    unfold ArwStacks.count
    rw [Finset.Ioc_eq_empty (not_lt.2 hy)]
    simp only [Finset.sum_empty]
    refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
    have : l ≠ 1 := by
      have := (Finset.mem_Ioc.1 hl).2
      omega
    rw [Function.update_of_ne this]
  · change ArwStacks.count (Function.update ω.1 i (Function.update (ω.1 i) 1 c) k) _ _ = _
    rw [Function.update_of_ne hk]

private lemma Gev_resample (i : S.V) (c : S.A i) (ω : Env S.A) :
    S.resample i c ω ∈ S.net.Gev ↔ ω ∈ S.net.Gev := by
  refine forall_congr' fun w => imp_congr_right fun _ => exists_congr fun j => ?_
  have h := S.arr_resample i c ω (dL ω.2 (fun k => -(w k : ℤ)))
    (S.dL_nonpos _ _ _ (neg_nonpos.2 (Int.natCast_nonneg _)))
  change -S.net.arr (S.resample i c ω).1 (dL ω.2 fun k => -(w k : ℤ)) j < _ ↔
    -S.net.arr ω.1 (dL ω.2 fun k => -(w k : ℤ)) j < _
  rw [h]

lemma resample_preserving (i : S.V) :
    MeasurePreserving (fun q : S.A i × Env S.A => S.resample i q.1 q.2)
      ((S.net.p i).toMeasure.prod S.law) S.law := by
  have : IsProbabilityMeasure (iidBits S.s) := S.iidStationary.prob
  have : IsProbabilityMeasure S.net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (S.net.law (iidBits S.s)) := by unfold Net.law; infer_instance
  set κ := (S.net.p i).toMeasure
  have hdir : MeasurePreserving
      (fun q : S.A i × Dirs S.A => Function.update q.2 i (Function.update (q.2 i) 1 q.1))
      (κ.prod S.net.dirLaw) S.net.dirLaw :=
    Chain.site_preserving (fun j => Measure.infinitePi fun _ : ℤ => (S.net.p j).toMeasure)
      κ i _ (letter_preserving κ)
  have h : MeasurePreserving (fun q : S.A i × Env S.A => S.resample i q.1 q.2)
      (κ.prod (S.net.law (iidBits S.s))) (S.net.law (iidBits S.s)) :=
    (hdir.prod (MeasurePreserving.id (iidBits S.s))).comp
      ((measurePreserving_prodAssoc κ S.net.dirLaw (iidBits S.s)).symm _)
  have hGm : MeasurableSet S.net.Gev := (AllMeasurable_holds S.net).2.1
  have hpre : (fun q : S.A i × Env S.A => S.resample i q.1 q.2) ⁻¹' S.net.Gev
      = Set.univ ×ˢ S.net.Gev := by
    ext q
    simp [S.Gev_resample]
  have h' := h.restrict_preimage hGm
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ] at h'
  have h'' := h'.smul_measure (S.net.law (iidBits S.s) S.net.Gev)⁻¹
  rw [← Measure.prod_smul_right] at h''
  exact h''

lemma law_letter (i : S.V) (a : S.A i) (E : Set (Env S.A)) (hE : MeasurableSet E)
    (hinv : ∀ᵐ q ∂(S.net.p i).toMeasure.prod S.law, S.resample i q.1 q.2 ∈ E ↔ q.2 ∈ E) :
    S.law (E ∩ {ω | ω.1 i 1 = a}) = S.net.p i a * S.law E := by
  have := S.law_prob
  have h := S.resample_preserving i
  have ha : MeasurableSet {ω : Env S.A | ω.1 i 1 = a} :=
    (show Measurable fun ω : Env S.A => ω.1 i 1 by fun_prop) (measurableSet_singleton a)
  rw [← h.measure_preimage (hE.inter ha).nullMeasurableSet,
    ← (S.net.p i).toMeasure_apply_singleton a (measurableSet_singleton a), ← Measure.prod_prod]
  refine measure_congr (Filter.eventuallyEqSet_iff.2 (hinv.mono fun q hq => ?_))
  have e : (S.resample i q.1 q.2).1 i 1 = q.1 := by simp [resample]
  change (S.resample i q.1 q.2 ∈ E ∧ (S.resample i q.1 q.2).1 i 1 = a) ↔ q.1 = a ∧ q.2 ∈ E
  rw [e, hq, and_comm]

/-- The full stabilization of the input of the letter `a`, from the bits `x`, with no jump into
`i` and final bits `y`. -/
def Event (i : S.V) (a : S.A i) (x y : S.V → Bool) : Set (Env S.A) :=
  {ω | bits0 ω = x ∧ S.finalBits (S.input i a) ω = y} ∩
    {ω | S.NoReturn i ω (S.arrivals (S.input i a) ω)}

lemma measurable_arrivals (t : S.V → ℕ) : Measurable (S.arrivals t) :=
  (AllMeasurable_holds S.net).2.2.2.1 (S.int t)

lemma measurable_finalBits (t : S.V → ℕ) : Measurable (S.finalBits t) := by
  have hev : Measurable fun p : (ℤ → Bool) × ℤ => p.1 p.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact Measurable.of_eval fun i =>
    hev.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp (S.measurable_arrivals t)))

private lemma measurableSet_outCount (t : S.V → ℕ) (k : S.V) (b : S.A k) :
    MeasurableSet {ω | outCount ω (S.arrivals t ω) k b = 0} := by
  have e : {ω | outCount ω (S.arrivals t ω) k b = 0}
      = ⋃ z : S.V → ℤ, ⋃ n : ℤ,
        ({ω | S.arrivals t ω = z} ∩ {ω : Env S.A | dL ω.2 z k = n}) ∩
          {ω : Env S.A | ArwStacks.count (ω.1 k) {b} n = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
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
      (measurableSet_singleton b) n (measurableSet_singleton 0)

lemma measurableSet_noReturn (i : S.V) (t : S.V → ℕ) :
    MeasurableSet {ω | S.NoReturn i ω (S.arrivals t ω)} := by
  unfold NoReturn
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
    S.measurableSet_outCount t k b

lemma measurableSet_Event (i : S.V) (a : S.A i) (x y : S.V → Bool) :
    MeasurableSet (S.Event i a x y) :=
  ((S.measurable_bits0 (measurableSet_singleton x)).inter
    (S.measurable_finalBits _ (measurableSet_singleton y))).inter (S.measurableSet_noReturn i _)

lemma ae_least (t : S.V → ℕ) :
    ∀ᵐ ω ∂S.law, ∃ z, IsLeast {z | S.int t ≤ S.net.H ω z} z :=
  cond_absolutelyContinuous.ae_le
    ((LeastExists_holds S.net (iidBits S.s) S.iidStationary S.transient).mono
      fun _ h => (h (S.int t)).2.2)

lemma Event_resample (i : S.V) (a : S.A i) (x y : S.V → Bool) (c : S.A i) (ω : Env S.A)
    (h1 : ∃ z, IsLeast {z | S.int (S.input i a) ≤ S.net.H ω z} z)
    (h2 : ∃ z, IsLeast {z | S.int (S.input i a) ≤ S.net.H (S.resample i c ω) z} z)
    (h : ω ∈ S.Event i a x y) : S.resample i c ω ∈ S.Event i a x y := by
  obtain ⟨⟨hx, hy⟩, hret⟩ := h
  obtain ⟨z, hz⟩ := h1
  obtain ⟨z', hz'⟩ := h2
  have harr : S.arrivals (S.input i a) ω = z := S.least_eq hz
  have hHz : S.net.H ω z = S.int (S.input i a) := (LeastSolves_holds S.net ω _ z).2.2 hz
  change S.NoReturn i ω (S.arrivals (S.input i a) ω) at hret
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
  have harr' : S.arrivals (S.input i a) (S.resample i c ω) = z :=
    (S.least_eq hz').trans heq
  refine ⟨⟨hx, ?_⟩, ?_⟩
  · have e : S.finalBits (S.input i a) (S.resample i c ω) = S.finalBits (S.input i a) ω := by
      unfold finalBits
      rw [harr, harr']
      rfl
    exact e.trans hy
  change S.NoReturn i _ (S.arrivals (S.input i a) (S.resample i c ω))
  rw [harr']
  intro k b hkb
  rcases eq_or_ne k i with rfl | hk
  · exact S.outCount_at_zero _ _ _ _ hzi
  · have e : outCount (S.resample i c ω) z k b = outCount ω z k b := by
      unfold outCount
      change ArwStacks.count (Function.update ω.1 i (Function.update (ω.1 i) 1 c) k) _ _ = _
      rw [Function.update_of_ne hk]
      rfl
    rw [e]
    exact hret k b hkb

private lemma law_Event_letter (i : S.V) (a : S.A i) (x y : S.V → Bool) :
    S.law (S.Event i a x y ∩ {ω | ω.1 i 1 = a}) = S.net.p i a * S.law (S.Event i a x y) := by
  have := S.law_prob
  refine S.law_letter i a _ (S.measurableSet_Event i a x y) ?_
  have h1 : ∀ᵐ q ∂(S.net.p i).toMeasure.prod S.law,
      ∃ z, IsLeast {z | S.int (S.input i a) ≤ S.net.H q.2 z} z :=
    Measure.quasiMeasurePreserving_snd.ae (S.ae_least _)
  have h2 : ∀ᵐ q ∂(S.net.p i).toMeasure.prod S.law,
      ∃ z, IsLeast {z | S.int (S.input i a) ≤ S.net.H (S.resample i q.1 q.2) z} z :=
    (S.resample_preserving i).quasiMeasurePreserving.ae (S.ae_least _)
  filter_upwards [h1, h2] with q q1 q2
  have back : S.resample i (q.2.1 i 1) (S.resample i q.1 q.2) = q.2 := by
    simp [resample]
  refine ⟨fun h => ?_, S.Event_resample i a x y q.1 q.2 q1 q2⟩
  have := S.Event_resample i a x y (q.2.1 i 1) _ q2 (by rwa [back]) h
  rwa [back] at this

/-- The integral of `LabelledRealizes` with weight zero on the letters into `i` is the
probability of the event. -/
private lemma integral_Event (i : S.V) (a : S.A i) (x y : S.V → Bool) :
    ∫⁻ ω in {ω | bits0 ω = x ∧ S.finalBits (S.input i a) ω = y},
        ∏ k, ∏ b, S.killW i k b ^ (outCount ω (S.arrivals (S.input i a) ω) k b).toNat ∂S.law
      = S.law (S.Event i a x y) := by
  have hY : MeasurableSet {ω | bits0 ω = x ∧ S.finalBits (S.input i a) ω = y} :=
    (S.measurable_bits0 (measurableSet_singleton x)).inter
      (S.measurable_finalBits _ (measurableSet_singleton y))
  have hN := S.measurableSet_noReturn i (S.input i a)
  have h0 : ∀ᵐ ω ∂S.law, 0 ≤ S.arrivals (S.input i a) ω := by
    filter_upwards [S.ae_least (S.input i a),
      ae_cond_mem (AllMeasurable_holds S.net).2.1] with ω h hG
    obtain ⟨z, hz⟩ := h
    have harr : S.arrivals (S.input i a) ω = z := S.least_eq hz
    rw [harr]
    exact (LeastMonotone_holds S.net ω 0 (S.int (S.input i a)) 0 z
      fun k => Int.natCast_nonneg _).2.2 (ZeroAtZero_holds S.net ω hG) hz
  have e : ∀ᵐ ω ∂S.law.restrict {ω | bits0 ω = x ∧ S.finalBits (S.input i a) ω = y},
      (∏ k, ∏ b, S.killW i k b ^ (outCount ω (S.arrivals (S.input i a) ω) k b).toNat)
        = {ω | S.NoReturn i ω (S.arrivals (S.input i a) ω)}.indicator 1 ω := by
    refine ae_restrict_of_ae (h0.mono fun ω h => ?_)
    by_cases hr : S.NoReturn i ω (S.arrivals (S.input i a) ω)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | S.NoReturn i ω (S.arrivals (S.input i a) ω)}
        from hr)]
      refine Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun b _ => ?_
      unfold killW
      split_ifs with hk
      · rw [hr k b hk, Int.toNat_zero, pow_zero]
      · rw [one_pow]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | S.NoReturn i ω (S.arrivals (S.input i a) ω)}
        from hr)]
      unfold NoReturn at hr
      push Not at hr
      obtain ⟨k, b, hk, hne⟩ := hr
      refine Finset.prod_eq_zero (Finset.mem_univ k)
        (Finset.prod_eq_zero (Finset.mem_univ b) ?_)
      unfold killW
      rw [ite_eq_left hk, zero_pow]
      have := S.outCount_nonneg ω h k b
      omega
  rw [lintegral_congr_ae e, lintegral_indicator_one hN, Measure.restrict_apply hN, Set.inter_comm]
  rfl

end Sys

open Sys

theorem PieceForced_holds : PieceForced := by
  intro _ _ hlab S i η hη
  have := S.law_prob
  have hGm : MeasurableSet S.net.Gev := (AllMeasurable_holds S.net).2.1
  set π : (S.V → Bool) → ℝ := ArwMonotonicity.law S.chainData (fun _ => 1) with hπ
  set V : (S.V → Bool) → S.A i → ℝ := fun x a =>
    avoid S.chainData (Finset.univ.erase i) {i} (atPat η) (S.forcedState i x a) with hV
  set F : Set (Env S.A) := {ω | ω.2 i 0 = true ∧ S.net.Forced (fun _ => ∅) i η 0 ω} with hF
  have hbits : ∀ x, S.law {ω | bits0 ω = x} = ENNReal.ofReal (π x) := S.law_bits
  have hπ0 : ∀ x, 0 ≤ π x := by
    intro x
    have h : π x = stab S.chainData Finset.univ (atPat x) (fun _ => some 1) :=
      lawFrom_eq_stab' S.chainData_admissible _ x
    rw [h]
    exact stab_nonneg S.chainData_admissible (fun ζ _ => by unfold atPat; split_ifs <;> norm_num) _
  have hV0 : ∀ x a, 0 ≤ V x a := by
    intro x a
    refine stab_nonneg S.chainData_admissible (fun ζ _ => ?_) _
    unfold atPat
    split_ifs <;> norm_num
  have hE : ∀ x a, x i = true → S.net.head i a ≠ some i →
      S.law (S.Event i a x (Function.update η i true))
        = ENNReal.ofReal (π x) * ENNReal.ofReal (V x a) := by
    intro x a hx ha
    have h := hlab S (S.killW i) (S.killW_le_one i) x (Function.update η i true) (S.input i a)
    rw [S.integral_Event, hbits] at h
    have hs := S.start_forced i x hx a ha
    rw [h, show S.input i a = fun k => if k ≠ i ∧ S.net.head i a = some k then 1 else 0 from rfl,
      hs.1, S.wlaw_killed i η hη _ hs.2]
  -- the forced event, split by the current bits and the forced letter
  have hslice : ∀ x a, S.law (F ∩ {ω | bits0 ω = x} ∩ {ω | ω.1 i 1 = a})
      = if x i = true then ENNReal.ofReal (π x) *
          ENNReal.ofReal ((S.net.p i a).toReal * V x a) else 0 := by
    intro x a
    split_ifs with hx
    swap
    · rw [← measure_empty (μ := S.law)]
      refine congrArg _ (Set.eq_empty_of_forall_notMem fun ω h => hx ?_)
      obtain ⟨⟨hF1, hF2⟩, -⟩ := h
      change bits0 ω = x at hF2
      rw [← hF2]
      exact hF1.1
    have hae : (F ∩ {ω | bits0 ω = x} ∩ {ω | ω.1 i 1 = a} : Set (Env S.A))
        =ᵐ[S.law] (S.Event i a x (Function.update η i true) ∩ {ω | ω.1 i 1 = a} :
          Set (Env S.A)) := by
      have hU : ∀ᵐ ω ∂S.law, ∃ w, IsLeast {w | S.net.dest i a ≤
          (S.net.restrict (Finset.univ.erase i)).H (restrictEnv (Finset.univ.erase i) ω) w} w := by
        have hstat := S.iidStationary
        have hR := RestrictLaw_holds (V := S.V) (A := S.A) S.net (iidBits S.s) hstat
          (Finset.univ.erase i)
        have h := LeastExists_holds (S.net.restrict (Finset.univ.erase i))
          (restrictBits (Finset.univ.erase i) (iidBits S.s))
          (RestrictStationary_holds _ hstat _) (RestrictTransient_holds S.net S.transient _)
        exact cond_absolutelyContinuous.ae_le
          ((hR.quasiMeasurePreserving.ae h).mono fun _ h => (h (S.net.dest i a)).2.2)
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [S.ae_least (S.input i a), hU, ae_cond_mem hGm] with ω h1 h2 hG
      change (((ω.2 i 0 = true ∧ S.net.Forced (fun _ => ∅) i η 0 ω) ∧ bits0 ω = x) ∧
          ω.1 i 1 = a) ↔
        ((bits0 ω = x ∧ S.finalBits (S.input i a) ω = Function.update η i true) ∧
          S.NoReturn i ω (S.arrivals (S.input i a) ω)) ∧ ω.1 i 1 = a
      refine and_congr_left fun ha => ?_
      have key : bits0 ω = x → (S.net.Forced (fun _ => ∅) i η 0 ω ↔
          S.NoReturn i ω (S.arrivals (S.input i a) ω) ∧
            S.finalBits (S.input i a) ω = Function.update η i true) := fun hb =>
        S.forced_iff i η hη ω a hG (Heredity_holds (net := S.net) _ ω hG) h1 h2
          (by rw [← hx, ← hb]; rfl) ha
      constructor
      · rintro ⟨⟨-, hf⟩, hb⟩
        obtain ⟨hr, hfin⟩ := (key hb).1 hf
        exact ⟨⟨hb, hfin⟩, hr⟩
      · rintro ⟨⟨hb, hfin⟩, hr⟩
        refine ⟨⟨?_, (key hb).2 ⟨hr, hfin⟩⟩, hb⟩
        rw [← hx, ← hb]
        rfl
    rw [measure_congr hae, S.law_Event_letter]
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
    rw [hE x a hx ha, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((S.net.p i).apply_ne_top a)]
    ring
  have hFsum : S.law F = ∑ x, ∑ a, if x i = true then ENNReal.ofReal (π x) *
      ENNReal.ofReal ((S.net.p i a).toReal * V x a) else 0 := by
    have hsplit : ∀ {β : Type} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
        (f : Env S.A → β), Measurable f → ∀ T : Set (Env S.A),
        S.law T = ∑ b, S.law (T ∩ {ω | f ω = b}) := by
      intro β _ _ _ f hf T
      have h := sum_measure_preimage_singleton (μ := S.law.restrict T) (Finset.univ : Finset β)
        (f := f) fun b _ => hf (measurableSet_singleton b)
      rw [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at h
      rw [← h]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Measure.restrict_apply (hf (measurableSet_singleton b)), Set.inter_comm]
      rfl
    have hA : ∀ T : Set (Env S.A), S.law T = ∑ a, S.law (T ∩ {ω | ω.1 i 1 = a}) := by
      intro T
      have hf : Measurable fun ω : Env S.A => ω.1 i 1 := by fun_prop
      have h := sum_measure_preimage_singleton (μ := S.law.restrict T)
        (Finset.univ : Finset (S.A i)) (f := fun ω => ω.1 i 1)
        fun a _ => hf (measurableSet_singleton a)
      rw [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Measure.restrict_apply (hf (measurableSet_singleton a)), Set.inter_comm]
      rfl
    have hB : S.law F = ∑ x, S.law (F ∩ {ω | bits0 ω = x}) := by
      have h := sum_measure_preimage_singleton (μ := S.law.restrict F)
        (Finset.univ : Finset (S.V → Bool)) (f := bits0)
        fun x _ => S.measurable_bits0 (measurableSet_singleton x)
      rw [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at h
      rw [← h]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Measure.restrict_apply (S.measurable_bits0 (measurableSet_singleton x)),
        Set.inter_comm]
      rfl
    rw [hB]
    exact Finset.sum_congr rfl fun x _ => (hA _).trans
      (Finset.sum_congr rfl fun a _ => hslice x a)
  -- assemble with the identity of the finite chain
  have hid := forced_chain_identity S i η hη
  change π η = (1 - S.s i) / S.s i * ∑ x, (if x i = true then
    π x * ∑ a, (S.net.p i a).toReal * V x a else 0) at hid
  have ha0 : 0 ≤ (1 - S.s i) / S.s i :=
    div_nonneg (sub_nonneg.2 (S.s_lt i).le) (S.s_pos i).le
  have hterm : ∀ x, 0 ≤ if x i = true then π x * ∑ a, (S.net.p i a).toReal * V x a else 0 := by
    intro x
    split_ifs
    exacts [mul_nonneg (hπ0 x) (Finset.sum_nonneg fun a _ =>
      mul_nonneg ENNReal.toReal_nonneg (hV0 x a)), le_rfl]
  rw [hbits, hFsum, hid, ENNReal.ofReal_mul ha0, ENNReal.ofReal_sum_of_nonneg fun x _ => hterm x]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  split_ifs
  · rw [ENNReal.ofReal_mul (hπ0 x), ENNReal.ofReal_sum_of_nonneg fun a _ =>
      mul_nonneg ENNReal.toReal_nonneg (hV0 x a), Finset.mul_sum]
  · simp

end ArwLower
