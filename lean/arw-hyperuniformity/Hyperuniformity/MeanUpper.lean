/-
The mean of the odometer of one forced move (lower.tex, l.476-503): it is at most the Green
function, and it gives the mean change of the bits.

The forced move is dominated by the ordinary addition of one particle at `i`: every
supersolution of the forced equation is nonnegative, and the least solution of the ordinary
addition is one of them. For the mean of the jumps through one letter, the event that at least
`n + 1` jumps are made from `l` does not read the letter with index `n + 1` at `l`, so that
letter may be drawn again. No independence of the past and the future is used.
-/
import Hyperuniformity.PenaltySteps
import ArwStacks.ChainLaw
import ArwStacks.PopCompare
import ArwStacks.LeastSolves

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

open ArwStacks

namespace ArwLower

section Network

variable {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

private lemma count_congr {α : Type*} (s t : ℤ → α) (S : Set α) (y : ℤ)
    (h : ∀ k, (0 < k ∧ k ≤ y) ∨ (y < k ∧ k ≤ 0) → s k = t k) :
    ArwStacks.count s S y = ArwStacks.count t S y := by
  unfold ArwStacks.count
  congr 1
  · exact Finset.sum_congr rfl fun k hk => by rw [h k (Or.inl (Finset.mem_Ioc.1 hk))]
  · exact Finset.sum_congr rfl fun k hk => by rw [h k (Or.inr (Finset.mem_Ioc.1 hk))]

private lemma count_natCast {α : Type*} (s : ℤ → α) (S : Set α) (N : ℕ) :
    ArwStacks.count s S N = ∑ n ∈ Finset.range N, if s ((n : ℤ) + 1) ∈ S then 1 else 0 := by
  induction N with
  | zero => simp [ArwStacks.count]
  | succ N ih => rw [Nat.cast_succ, Compare.count_succ, ih, Finset.sum_range_succ]

/-- The directions seen after one letter at `i` has been used. -/
private def fdirs (i : V) (e : Dirs A) : Dirs A := fun j n => e j ((Pi.single i 1 : V → ℤ) j + n)

/-- The particle sent by the letter with index one at `i`. -/
private noncomputable def sent (i : V) (e : Dirs A) : V → ℤ :=
  fun k => if net.head i (e i 1) = some k then 1 else 0

omit [Fintype V] [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma flip_self (i : V) (ω : Env A) (k : ℤ) :
    (flipBit i ω).2 i k = if k = 0 then !(ω.2 i 0) else ω.2 i k := by
  simp [flipBit, Function.update_apply]

omit [Fintype V] [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma flip_ne (i j : V) (h : j ≠ i) (ω : Env A) : (flipBit i ω).2 j = ω.2 j := by
  simp [flipBit, Function.update_of_ne h]

omit [Fintype V] [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma dL_flip_zero (i : V) (ω : Env A) (z : V → ℤ) (hz : z i = 0) :
    dL (flipBit i ω).2 z = dL ω.2 z := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [dL, dep, bit, hz]
  · simp [dL, dep, bit, flip_ne i j hj]

omit [Fintype V] [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma dL_flip (i : V) (ω : Env A) (hbit : ω.2 i 0 = true) (z : V → ℤ) (hz : z i ≠ 0) :
    dL (flipBit i ω).2 z = dL ω.2 z - Pi.single i 1 := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [dL, dep, bit, flip_self, hz, hbit]
  · simp [dL, dep, bit, flip_ne i j hj, Pi.single_eq_of_ne hj]

omit [Fintype V] [DecidableEq V] in
private lemma dL_nonneg (b : Bits V) (z : V → ℤ) (hz : 0 ≤ z) : 0 ≤ dL b z :=
  sub_nonneg.2 (Compare.dep_mono b hz)

omit [DecidableEq V] [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma arr_zero (e : Dirs A) : net.arr e 0 = 0 := by
  funext k
  simp [Net.arr, ArwStacks.count]

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] in
private lemma arr_shift (hC : CountCocycle.{0}) (i : V) (e : Dirs A) (y : V → ℤ) (k : V) :
    net.arr e y k = net.arr (fdirs i e) (y - Pi.single i 1) k + sent net i e k := by
  have h : ∀ j, ArwStacks.count (e j) {a | net.head j a = some k} (y j)
      = ArwStacks.count (fdirs i e j) {a | net.head j a = some k} ((y - Pi.single i 1 : V → ℤ) j)
        + if j = i then sent net i e k else 0 := by
    intro j
    have h1 := hC (e j) {a | net.head j a = some k} ((Pi.single i 1 : V → ℤ) j)
      (y j - (Pi.single i 1 : V → ℤ) j)
    rw [add_sub_cancel] at h1
    rw [h1, add_comm]
    congr 1
    rcases eq_or_ne j i with rfl | hj
    · have h2 := count_natCast (e j) {a | net.head j a = some k} 1
      simp only [Finset.sum_range_one, Nat.cast_one, Nat.cast_zero, zero_add] at h2
      rw [Pi.single_eq_same, h2, ite_eq_left rfl]
      rfl
    · simp [ArwStacks.count, hj]
  unfold Net.arr
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] in
private lemma H_flip (hC : CountCocycle.{0}) (i : V) (ω : Env A) (hbit : ω.2 i 0 = true)
    (z : V → ℤ) (hz : z i ≠ 0) :
    net.H (fdirs i ω.1, (flipBit i ω).2) z = net.H ω z + sent net i ω.1 := by
  funext k
  simp only [Net.H, Pi.sub_apply, Pi.add_apply, dL_flip i ω hbit z hz]
  have := arr_shift net hC i ω.1 (dL ω.2 z) k
  omega

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] in
private lemma H_flip_zero (i : V) (ω : Env A) (z : V → ℤ) (hz : z i = 0) :
    net.H (fdirs i ω.1, (flipBit i ω).2) z = net.H ω z := by
  have hy : dL ω.2 z i = 0 := by simp [dL, dep, bit, hz]
  have h : net.arr (fdirs i ω.1) (dL ω.2 z) = net.arr ω.1 (dL ω.2 z) := by
    funext k
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp [hy, ArwStacks.count]
    · exact count_congr _ _ _ _ fun n _ => by simp [fdirs, Pi.single_eq_of_ne hj]
  unfold Net.H
  rw [dL_flip_zero i ω z hz]
  exact congrArg (z - ·) h

omit [DecidableEq V] [∀ i, Fintype (A i)]
    [∀ i, MeasurableSingletonClass (A i)] in
private lemma meet (ω : Env A) (t a b : V → ℤ) (ha : t ≤ net.H ω a) (hb : t ≤ net.H ω b) :
    t ≤ net.H ω (a ⊓ b) := by
  intro j
  have h1 := Least.arr_mono net ω.1
    (sub_le_sub_right (Compare.dep_mono ω.2 (inf_le_left : a ⊓ b ≤ a)) (dep ω.2 0)) j
  have h2 := Least.arr_mono net ω.1
    (sub_le_sub_right (Compare.dep_mono ω.2 (inf_le_right : a ⊓ b ≤ b)) (dep ω.2 0)) j
  have h3 := ha j
  have h4 := hb j
  simp only [Net.H, Pi.sub_apply] at h3 h4 ⊢
  change net.arr ω.1 (dL ω.2 (a ⊓ b)) j ≤ net.arr ω.1 (dL ω.2 a) j at h1
  change net.arr ω.1 (dL ω.2 (a ⊓ b)) j ≤ net.arr ω.1 (dL ω.2 b) j at h2
  have : (a ⊓ b) j = min (a j) (b j) := rfl
  omega

omit [DecidableEq V] in
private lemma exists_least [Nonempty V] (F : Set (V → ℤ)) (hne : F.Nonempty)
    (h0 : ∀ z ∈ F, 0 ≤ z) (hinf : ∀ a ∈ F, ∀ b ∈ F, a ⊓ b ∈ F) : ∃ z, IsLeast F z := by
  have h : ∀ j : V, ∃ w ∈ F, ∀ w' ∈ F, w j ≤ w' j := by
    intro j
    obtain ⟨w0, hw0⟩ := hne
    obtain ⟨n, ⟨w, hw, hwj⟩, hmin⟩ :=
      Int.exists_least_of_bdd (P := fun n => ∃ w ∈ F, w j = n)
        ⟨0, fun n ⟨w, hw, hwj⟩ => hwj ▸ h0 w hw j⟩ ⟨w0 j, w0, hw0, rfl⟩
    exact ⟨w, hw, fun w' hw' => hwj ▸ hmin _ ⟨w', hw', rfl⟩⟩
  choose w hw hmin using h
  refine ⟨Finset.univ.inf' Finset.univ_nonempty w, ?_, fun w' hw' j => ?_⟩
  · exact Finset.inf'_induction _ _ (p := (· ∈ F)) (fun a ha b hb => hinf a ha b hb)
      fun j _ => hw j
  · exact (Finset.inf'_le w (Finset.mem_univ j) j).trans (hmin j w' hw')

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
/-- The forced equation has a least solution, below that of one ordinary addition. -/
private lemma forced_least (hC : CountCocycle.{0}) (hZ : ZeroAtZero net) (hL : LeastSolves net)
    (i : V) (ω : Env A) (hω : ω ∈ net.Gev) (z : V → ℤ)
    (hz : IsLeast {z | Pi.single i 1 ≤ net.H ω z} z) (hbit : ω.2 i 0 = true) :
    ∃ z', IsLeast {x | sent net i ω.1 ≤ net.H (fdirs i ω.1, (flipBit i ω).2) x} z' ∧ 0 ≤ z' ∧
      net.H (fdirs i ω.1, (flipBit i ω).2) z' = sent net i ω.1 ∧
      dL (flipBit i ω).2 z' ≤ dL ω.2 z - Pi.single i 1 := by
  have : Nonempty V := ⟨i⟩
  have hsent : 0 ≤ sent net i ω.1 := fun k => by
    change (0 : ℤ) ≤ ite _ 1 0
    split_ifs <;> omega
  have hsingle : (0 : V → ℤ) ≤ Pi.single i 1 := Pi.single_nonneg.2 zero_le_one
  have hHz : net.H ω z = Pi.single i 1 := (hL ω _ z).2.2 hz
  have hz0 : 0 ≤ z := (hZ ω hω).2 (show (0 : V → ℤ) ≤ net.H ω z from hHz ▸ hsingle)
  have hzi : z i ≠ 0 := by
    have h1 := congrFun hHz i
    have h2 := Least.arr_mono net ω.1 (dL_nonneg ω.2 z hz0) i
    rw [arr_zero] at h2
    simp only [Net.H, Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply] at h1 h2
    omega
  have hzmem : sent net i ω.1 ≤ net.H (fdirs i ω.1, (flipBit i ω).2) z := by
    rw [H_flip net hC i ω hbit z hzi, hHz]
    exact le_add_of_nonneg_left hsingle
  have hnn : ∀ x, sent net i ω.1 ≤ net.H (fdirs i ω.1, (flipBit i ω).2) x → 0 ≤ x := by
    intro x hx
    refine (hZ ω hω).2 (show (0 : V → ℤ) ≤ net.H ω x from ?_)
    by_cases hxi : x i = 0
    · rw [H_flip_zero net i ω x hxi] at hx
      exact hsent.trans hx
    · rw [H_flip net hC i ω hbit x hxi] at hx
      exact le_of_add_le_add_right (a := sent net i ω.1) (by rwa [zero_add])
  obtain ⟨z', hz'⟩ := exists_least
    {x | sent net i ω.1 ≤ net.H (fdirs i ω.1, (flipBit i ω).2) x} ⟨z, hzmem⟩ hnn
    fun a ha b hb => meet net _ _ a b ha hb
  refine ⟨z', hz', hnn z' hz'.1, (hL _ _ z').2.2 hz', ?_⟩
  rw [← dL_flip i ω hbit z hzi]
  exact sub_le_sub_right (Compare.dep_mono _ (hz'.2 hzmem)) _

private lemma update_preserving {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (m : ℤ) :
    MeasurePreserving (fun q : α × (ℤ → α) => Function.update q.2 m q.1)
      (μ.prod (Measure.infinitePi fun _ : ℤ => μ)) (Measure.infinitePi fun _ : ℤ => μ) := by
  have hm : Measurable fun q : α × (ℤ → α) => Function.update q.2 m q.1 := by
    refine Measurable.of_eval fun k => ?_
    rcases eq_or_ne k m with rfl | hk
    · simp only [Function.update_self]
      exact measurable_fst
    · simp only [Function.update_of_ne hk]
      exact (measurable_pi_apply k).comp measurable_snd
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun k _ => ht k)]
  have h1 : (fun q : α × (ℤ → α) => Function.update q.2 m q.1) ⁻¹' Set.pi s t
      = (if m ∈ s then t m else Set.univ) ×ˢ Set.pi (s.erase m) t := by
    ext ⟨a, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, fun k hk => by simpa [Function.update_of_ne hk.1] using h k hk.2⟩
      split_ifs with h0
      exacts [by simpa using h m h0, Set.mem_univ a]
    · rintro ⟨h0, h2⟩ k hk
      rcases eq_or_ne k m with rfl | hkm
      · simpa [ite_eq_left hk] using h0
      · simpa [Function.update_of_ne hkm] using h2 k ⟨hkm, hk⟩
  rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ (fun k _ => ht k)]
  split_ifs with h
  · exact Finset.mul_prod_erase s (fun k => μ (t k)) h
  · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem h]

/-- The environment with the letter of index `m` at `l` replaced. -/
def redrawLetter (l : V) (m : ℤ) (q : A l × Env A) : Env A :=
  (Function.update q.2.1 l (Function.update (q.2.1 l) m q.1), q.2.2)

omit [Fintype V] [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma redraw_count (l : V) (m : ℤ) (a : A l) (ω : Env A) (j : V) (d y : ℤ)
    (S : Set (A j)) (h : j = l → ∀ k, (0 < k ∧ k ≤ y) ∨ (y < k ∧ k ≤ 0) → d + k ≠ m) :
    ArwStacks.count (fun k => (redrawLetter l m (a, ω)).1 j (d + k)) S y
      = ArwStacks.count (fun k => ω.1 j (d + k)) S y := by
  refine count_congr _ _ _ _ fun k hk => ?_
  rcases eq_or_ne j l with rfl | hj
  · simp [redrawLetter, Function.update_of_ne (h rfl k hk)]
  · simp [redrawLetter, Function.update_of_ne hj]

omit [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
/-- Arrivals through letters of nonpositive index do not read a letter of positive index. -/
lemma arr_redraw_nonpos (l : V) (m : ℤ) (hm : 0 < m) (a : A l) (ω : Env A) (y : V → ℤ)
    (hy : y ≤ 0) : net.arr (redrawLetter l m (a, ω)).1 y = net.arr ω.1 y := by
  funext k
  refine Finset.sum_congr rfl fun j _ => ?_
  have := redraw_count l m a ω j 0 (y j) {b | net.head j b = some k} fun _ n hn => by
    have : y j ≤ 0 := hy j
    omega
  simpa only [zero_add] using this

omit [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma redraw_Gev (l : V) (m : ℤ) (hm : 0 < m) (a : A l) (ω : Env A) :
    redrawLetter l m (a, ω) ∈ net.Gev ↔ ω ∈ net.Gev := by
  refine forall_congr' fun w => imp_congr_right fun _ => ?_
  have hy : dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0 ≤ 0 :=
    sub_nonpos.2 (Compare.dep_mono _ fun i => by simp)
  change (∃ j, -net.arr (redrawLetter l m (a, ω)).1
    (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) j < (w j : ℤ)) ↔ _
  rw [arr_redraw_nonpos net l m hm a ω _ hy]

omit [∀ i, MeasurableSingletonClass (A i)] in
lemma redrawLetter_preserving (ν : Measure (Bits V)) [IsProbabilityMeasure ν] (l : V) (m : ℤ) :
    MeasurePreserving (redrawLetter l m) ((net.p l).toMeasure.prod (net.law ν)) (net.law ν) := by
  have h := Chain.site_preserving (fun j => Measure.infinitePi fun _ : ℤ => (net.p j).toMeasure)
    (net.p l).toMeasure l _ (update_preserving (net.p l).toMeasure m)
  exact (h.prod (MeasurePreserving.id ν)).comp ((measurePreserving_prodAssoc _ _ _).symm _)

omit [∀ i, MeasurableSingletonClass (A i)] in
lemma redraw_preserving_cond (ν : Measure (Bits V)) [IsProbabilityMeasure ν]
    (hG : MeasurableSet net.Gev) (l : V) (m : ℤ) (hm : 0 < m) :
    MeasurePreserving (redrawLetter l m) ((net.p l).toMeasure.prod (net.lawG ν)) (net.lawG ν) := by
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law ν) := by unfold Net.law; infer_instance
  have h := (redrawLetter_preserving net ν l m).restrict_preimage hG
  have hpre : redrawLetter l m ⁻¹' net.Gev = Set.univ ×ˢ net.Gev := by
    ext ⟨a, ω⟩
    simp [redraw_Gev net l m hm a ω]
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ] at h
  unfold Net.lawG ProbabilityTheory.cond
  rw [Measure.prod_smul_right]
  exact h.smul_measure _

end Network

private noncomputable def level (S : Sys) (i l : S.V) (n : ℕ) : Set (Env S.A) :=
  {ω | ω.2 i 0 = true ∧ ¬ ∃ z : S.V → ℤ, 0 ≤ z ∧
    sent S.net i ω.1 ≤ S.net.H (fdirs i ω.1, (flipBit i ω).2) z ∧
      dL (flipBit i ω).2 z l < (n : ℤ) + 1 - (if l = i then 1 else 0)}

private lemma forcedEnv_eq (S : Sys) (i : S.V) (ω : Env S.A) :
    S.forcedEnv i ω = (fdirs i ω.1, (flipBit i ω).2) := by
  refine Prod.ext rfl ?_
  funext j k
  simp [Sys.forcedEnv, ArwStacks.shift, shiftBits]

private lemma redraw_level (S : Sys) (i l : S.V) (n : ℕ) (a : S.A l) (ω : Env S.A) :
    redrawLetter l ((n : ℤ) + 1) (a, ω) ∈ level S i l n ↔ ω ∈ level S i l n := by
  refine and_congr_right fun _ => not_congr (exists_congr fun z => and_congr_right fun hz => ?_)
  refine and_congr_left fun hlt => ?_
  change dL (flipBit i ω).2 z l < _ at hlt
  have h0 : 0 ≤ dL (flipBit i ω).2 z l := dL_nonneg _ z hz l
  have hsent : sent S.net i (redrawLetter l ((n : ℤ) + 1) (a, ω)).1 = sent S.net i ω.1 := by
    have : (redrawLetter l ((n : ℤ) + 1) (a, ω)).1 i 1 = ω.1 i 1 := by
      rcases eq_or_ne i l with rfl | h
      · rw [ite_eq_left rfl] at hlt
        have : (1 : ℤ) ≠ (n : ℤ) + 1 := by omega
        simp [redrawLetter, Function.update_of_ne this]
      · simp [redrawLetter, Function.update_of_ne h]
    funext k
    unfold sent
    rw [this]
  have hH : S.net.H (fdirs i (redrawLetter l ((n : ℤ) + 1) (a, ω)).1, (flipBit i ω).2) z
      = S.net.H (fdirs i ω.1, (flipBit i ω).2) z := by
    unfold Net.H
    refine congrArg (z - ·) (funext fun k => Finset.sum_congr rfl fun j _ => ?_)
    refine redraw_count l _ a ω j _ _ _ fun hj m hm => ?_
    subst hj
    change (0 < m ∧ m ≤ dL (flipBit i ω).2 z j) ∨ (dL (flipBit i ω).2 z j < m ∧ m ≤ 0) at hm
    rcases eq_or_ne j i with rfl | h
    · rw [ite_eq_left rfl] at hlt
      rw [Pi.single_eq_same]
      omega
    · rw [ite_eq_right h] at hlt
      rw [Pi.single_eq_of_ne h]
      omega
  change (sent S.net i (redrawLetter l _ (a, ω)).1
    ≤ S.net.H (fdirs i (redrawLetter l _ (a, ω)).1, (flipBit i ω).2) z) ↔ _
  rw [hsent, hH]

/-- What holds for a single environment at which the ordinary addition is possible. -/
private lemma pointwise (S : Sys) (hC : CountCocycle.{0}) (hZ : ZeroAtZero S.net)
    (hL : LeastSolves S.net) (i : S.V) (ω : Env S.A) (hω : ω ∈ S.net.Gev)
    (hex : ∃ z, IsLeast {z | Pi.single i 1 ≤ S.net.H ω z} z) :
    (∀ j, 0 ≤ S.W i j ω ∧ S.W i j ω ≤ dL ω.2 (S.net.zL ω (Pi.single i 1)) j) ∧
    (∀ k, Sys.num (bits0 ω k) - Sys.num (S.forcedBits i ω k)
      = (S.W i k ω : ℝ) - (S.net.arr ω.1 (fun l => S.W i l ω) k : ℝ)) ∧
    (∀ (l : S.V) (n : ℕ), ω ∈ level S i l n ↔ (n : ℤ) + 1 ≤ S.W i l ω) ∧
    (ω.2 i 0 = true → 0 ≤ S.forcedZ i ω ∧
      IsLeast {z | S.delivered i ω ≤ S.net.H (S.forcedEnv i ω) z} (S.forcedZ i ω)) := by
  obtain ⟨z, hz⟩ := hex
  have hzL : S.net.zL ω (Pi.single i 1) = z := by
    have h : ∃ z, IsLeast {z | Pi.single i 1 ≤ S.net.H ω z} z := ⟨z, hz⟩
    unfold Net.zL least
    rw [dite_eq_left h]
    exact h.choose_spec.unique hz
  have hz0 : 0 ≤ z := by
    refine (hZ ω hω).2 (show (0 : S.V → ℤ) ≤ S.net.H ω z from ?_)
    exact (Pi.single_nonneg.2 zero_le_one : (0 : S.V → ℤ) ≤ Pi.single i 1).trans hz.1
  rw [hzL]
  by_cases hbit : ω.2 i 0 = true
  swap
  · have hW : ∀ l, S.W i l ω = 0 := fun l => by rw [Sys.W, ite_eq_right hbit]
    refine ⟨fun j => ?_, fun k => ?_, fun l n => ?_, fun h => absurd h hbit⟩
    · rw [hW]
      exact ⟨le_rfl, dL_nonneg _ z hz0 j⟩
    · rw [Sys.forcedBits, ite_eq_right hbit, funext hW]
      have : S.net.arr ω.1 (fun _ => 0) = 0 := arr_zero S.net ω.1
      simp [this, hW]
    · rw [hW]
      exact ⟨fun h => absurd h.1 hbit, fun h => by omega⟩
  obtain ⟨z', hz', hz'0, hH, hle⟩ := forced_least S.net hC hZ hL i ω hω z hz hbit
  have hZ' : S.forcedZ i ω = z' := by
    have h : ∃ x, IsLeast {x | sent S.net i ω.1
        ≤ S.net.H (fdirs i ω.1, (flipBit i ω).2) x} x := ⟨z', hz'⟩
    have e : S.delivered i ω = sent S.net i ω.1 := rfl
    unfold Sys.forcedZ Net.zL least
    rw [forcedEnv_eq, e, dite_eq_left h]
    exact h.choose_spec.unique hz'
  have hW : (fun l => S.W i l ω) = Pi.single i 1 + dL (flipBit i ω).2 z' := by
    funext l
    rw [Sys.W, ite_eq_left hbit, hZ', forcedEnv_eq, Pi.add_apply, Pi.single_apply]
  have hWl : ∀ l, S.W i l ω = (Pi.single i 1 : S.V → ℤ) l + dL (flipBit i ω).2 z' l :=
    fun l => congrFun hW l
  have harr : ∀ k, S.net.arr ω.1 (fun l => S.W i l ω) k = z' k := by
    intro k
    rw [hW, arr_shift S.net hC i ω.1, add_sub_cancel_left]
    have h1 := congrFun hH k
    simp only [Net.H, Pi.sub_apply] at h1
    omega
  have hleast : IsLeast {z | S.delivered i ω ≤ S.net.H (S.forcedEnv i ω) z} (S.forcedZ i ω) := by
    rw [forcedEnv_eq, hZ']
    exact hz'
  refine ⟨fun j => ?_, fun k => ?_, fun l n => ?_, fun _ => ⟨hZ'.symm ▸ hz'0, hleast⟩⟩
  · have h1 := dL_nonneg (flipBit i ω).2 z' hz'0 j
    have h2 := hle j
    have h3 : (0 : ℤ) ≤ (Pi.single i 1 : S.V → ℤ) j :=
      (Pi.single_nonneg.2 zero_le_one : (0 : S.V → ℤ) ≤ Pi.single i 1) j
    simp only [Pi.zero_apply, Pi.sub_apply] at h1 h2
    rw [hWl]
    omega
  · have hf : S.forcedBits i ω k = (flipBit i ω).2 k (z' k) := by
      rw [Sys.forcedBits, ite_eq_left hbit, hZ', forcedEnv_eq]
    have key : (if ω.2 k 0 then (1 : ℤ) else 0) - (if (flipBit i ω).2 k (z' k) then 1 else 0)
        = S.W i k ω - z' k := by
      have h0 : (if ω.2 k 0 then (1 : ℤ) else 0) - (if (flipBit i ω).2 k 0 then 1 else 0)
          = (Pi.single i 1 : S.V → ℤ) k := by
        rcases eq_or_ne k i with rfl | hk
        · simp [flip_self, hbit]
        · simp [flip_ne i k hk, Pi.single_eq_of_ne hk]
      have h1 : dL (flipBit i ω).2 z' k = z' k - (if (flipBit i ω).2 k (z' k) then 1 else 0)
          - (0 - if (flipBit i ω).2 k 0 then 1 else 0) := rfl
      rw [hWl, h1, ← h0]
      ring
    have key' := congrArg (fun m : ℤ => (m : ℝ)) key
    rw [harr, hf]
    push_cast at key'
    exact key'
  · rw [hWl]
    constructor
    · rintro ⟨-, h⟩
      by_contra hc
      refine h ⟨z', hz'0, hz'.1, ?_⟩
      rw [Pi.single_apply] at hc
      omega
    · refine fun h => ⟨hbit, fun ⟨x, _, hx, hlt⟩ => ?_⟩
      have h1 : dL (flipBit i ω).2 z' l ≤ dL (flipBit i ω).2 x l :=
        sub_le_sub_right (Compare.dep_mono _ (hz'.2 hx)) (dep (flipBit i ω).2 0) l
      rw [Pi.single_apply] at h
      omega

private lemma measurable_dL_pair {V : Type} [Fintype V] [DecidableEq V] (j : V) :
    Measurable fun p : Bits V × (V → ℤ) => dL p.1 p.2 j := by
  refine measurable_from_prod_countable_left fun z => ?_
  have h : ∀ k : ℤ, Measurable fun b : Bits V => if b j k then (1 : ℤ) else 0 := fun k =>
    (measurable_of_countable fun x : Bool => if x then (1 : ℤ) else 0).comp
      ((measurable_pi_apply k).comp (measurable_pi_apply j))
  exact (measurable_const.sub (h (z j))).sub (measurable_const.sub (h 0))

private lemma measurable_W (S : Sys) (hA : AllMeasurable S.net)
    (hSh : ShiftsPreserve S.net (iidBits S.s)) (hst : Stationary (iidBits S.s)) (i j : S.V) :
    Measurable (S.W i j) := by
  have hflip : Measurable (flipBit (A := S.A) i) := by
    refine measurable_fst.prodMk (Measurable.of_eval fun k => ?_)
    rcases eq_or_ne k i with rfl | hk
    · simp only [Function.update_self]
      refine Measurable.of_eval fun n => ?_
      have h0 : Measurable fun ω : Env S.A => ω.2 k 0 :=
        (measurable_pi_apply 0).comp ((measurable_pi_apply k).comp measurable_snd)
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [Function.update_self]
        exact (measurable_of_countable fun x : Bool => !x).comp h0
      · simp only [Function.update_of_ne hn]
        exact (measurable_pi_apply n).comp ((measurable_pi_apply k).comp measurable_snd)
    · simp only [Function.update_of_ne hk]
      exact (measurable_pi_apply k).comp measurable_snd
  have hF : Measurable (S.forcedEnv i) :=
    (((hSh hst).1 (Pi.single i 1) 0).measurable).comp hflip
  have h1 : Measurable fun ω : Env S.A => ω.1 i 1 :=
    (measurable_pi_apply 1).comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : ∀ a : S.A i, Measurable fun ω : Env S.A =>
      S.net.zL ω fun k => if S.net.head i a = some k then 1 else 0 := fun a => hA.2.2.2.1 _
  have h3 : Measurable fun p : Env S.A × S.A i =>
      S.net.zL p.1 fun k => if S.net.head i p.2 = some k then 1 else 0 :=
    measurable_from_prod_countable_left
      (f := fun p : Env S.A × S.A i =>
        S.net.zL p.1 fun k => if S.net.head i p.2 = some k then 1 else 0) h2
  have hZ : Measurable (S.forcedZ i) := by
    have e : S.forcedZ i = (fun p : Env S.A × S.A i =>
        S.net.zL p.1 fun k => if S.net.head i p.2 = some k then 1 else 0) ∘
        fun ω => (S.forcedEnv i ω, ω.1 i 1) := rfl
    rw [e]
    exact h3.comp (hF.prodMk h1)
  have hbit : MeasurableSet {ω : Env S.A | ω.2 i 0 = true} :=
    (measurableSet_singleton true).preimage
      ((measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd))
  refine Measurable.ite hbit (measurable_const.add ?_) measurable_const
  exact (measurable_dL_pair j).comp ((measurable_snd.comp hF).prodMk hZ)

private lemma measurable_count {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] (T : Set α) (y : ℤ) : Measurable fun s : ℤ → α => ArwStacks.count s T y := by
  have h : ∀ y : ℤ, Measurable fun s : ℤ → α => ArwStacks.count s T y := by
    intro y
    have h1 : ∀ k : ℤ, Measurable fun s : ℤ → α => if s k ∈ T then (1 : ℤ) else 0 := fun k =>
      (measurable_of_finite fun a : α => if a ∈ T then (1 : ℤ) else 0).comp
        (measurable_pi_apply k)
    induction y using Int.induction_on with
    | zero =>
      have e : (fun s : ℤ → α => ArwStacks.count s T 0) = fun _ => 0 := by
        funext s
        simp [ArwStacks.count]
      rw [e]
      exact measurable_const
    | succ n ih =>
      have e : (fun s : ℤ → α => ArwStacks.count s T ((n : ℤ) + 1))
          = fun s => ArwStacks.count s T n + if s ((n : ℤ) + 1) ∈ T then 1 else 0 :=
        funext fun s => Compare.count_succ s T n
      rw [e]
      exact ih.add (h1 _)
    | pred n ih =>
      have e : (fun s : ℤ → α => ArwStacks.count s T (-(n : ℤ) - 1))
          = fun s => ArwStacks.count s T (-(n : ℤ)) - if s (-(n : ℤ)) ∈ T then 1 else 0 := by
        funext s
        have h2 := Compare.count_succ s T (-(n : ℤ) - 1)
        rw [sub_add_cancel] at h2
        rw [h2, add_sub_cancel_right]
      rw [e]
      exact ih.sub (h1 _)
  exact h y

/-- On almost every environment the ordinary addition at a site is possible. -/
private lemma ae_addition (hShared : SharedUsed) (S : Sys) (i : S.V) :
    ∀ᵐ ω ∂S.law, ω ∈ S.net.Gev ∧ ∃ z, IsLeast {z | Pi.single i 1 ≤ S.net.H ω z} z := by
  obtain ⟨hA, -, -, -, hLE, -, -, -, -, -, -, -, -, -, -, -, -, hBit, -, -⟩ :=
    hShared.1 S (iidBits S.s)
  have hst : Stationary (iidBits S.s) := hBit.1 S.s
  have h1 : ∀ᵐ ω ∂S.law, ω ∈ S.net.Gev := ae_cond_mem hA.2.1
  have h2 : ∀ᵐ ω ∂S.law, ∀ t : S.V → ℤ, ∃ z, IsLeast {z | t ≤ S.net.H ω z} z :=
    cond_absolutelyContinuous.ae_le
      ((hLE hst S.transient).mono fun ω h t => (h t).2.2)
  filter_upwards [h1, h2] with ω a b using ⟨a, b _⟩

/-- The jumps of the forced operation lie between `0` and those of the ordinary addition, the bits
change by the forced jumps minus their arrivals, and at a site with the bit one the forced equation
has a least solution, which is nonnegative. -/
lemma ae_forced_addition (hShared : SharedUsed) (hRest : RestUsed) (S : Sys) (i : S.V) :
    ∀ᵐ ω ∂S.law,
      (∀ j, 0 ≤ S.W i j ω ∧ S.W i j ω ≤ dL ω.2 (S.net.zL ω (Pi.single i 1)) j) ∧
      (∀ k, Sys.num (bits0 ω k) - Sys.num (S.forcedBits i ω k)
        = (S.W i k ω : ℝ) - (S.net.arr ω.1 (fun l => S.W i l ω) k : ℝ)) ∧
      (ω.2 i 0 = true → 0 ≤ S.forcedZ i ω ∧
        IsLeast {z | S.delivered i ω ≤ S.net.H (S.forcedEnv i ω) z} (S.forcedZ i ω)) := by
  obtain ⟨-, hC, -, -, -, hLS, -⟩ := hShared.1 S (iidBits S.s)
  obtain ⟨-, hZ, -⟩ := hRest S (iidBits S.s)
  filter_upwards [ae_addition hShared S i] with ω hω
  have h := pointwise S hC hZ hLS i ω hω.1 hω.2
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- The mean number of jumps of the forced operation is finite and at most the Green function. -/
lemma mean_W (hShared : SharedUsed) (hRest : RestUsed) (S : Sys) (i j : S.V) :
    Integrable (fun ω => (S.W i j ω : ℝ)) S.law ∧
      ∫ ω, (S.W i j ω : ℝ) ∂S.law ≤ S.net.green i j := by
  obtain ⟨hA, -, hSh, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBit, -, -⟩ :=
    hShared.1 S (iidBits S.s)
  obtain ⟨-, -, hMJ, -⟩ := hRest S (iidBits S.s)
  have hst : Stationary (iidBits S.s) := hBit.1 S.s
  have hWm := measurable_W S hA hSh hst
  obtain ⟨hint, heq⟩ := hMJ hst S.transient (Pi.single i 1) j
  change Integrable _ S.law at hint
  change ∫ ω, _ ∂S.law = _ at heq
  have hb : ∀ᵐ ω ∂S.law, 0 ≤ (S.W i j ω : ℝ) ∧
      (S.W i j ω : ℝ) ≤ (dL ω.2 (S.net.zL ω (Pi.single i 1)) j : ℝ) := by
    filter_upwards [ae_forced_addition hShared hRest S i] with ω hω
    exact ⟨by exact_mod_cast (hω.1 j).1, by exact_mod_cast (hω.1 j).2⟩
  have hW : Integrable (fun ω => (S.W i j ω : ℝ)) S.law := by
    refine hint.mono' ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (hWm i j)).aestronglyMeasurable ?_
    filter_upwards [hb] with ω h
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  refine ⟨hW, (integral_mono_ae hW hint (hb.mono fun ω h => h.2)).trans_eq ?_⟩
  rw [heq, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

/-- On a set of environments that does not read the letters of positive index at `l`, the jumps of
the forced operation through the letters that lead from `l` to `k` have mean `P l k` times the mean
number of forced jumps at `l`. -/
lemma integral_forced_through_on (hShared : SharedUsed) (hRest : RestUsed) (S : Sys)
    (i l k : S.V) (E : Set (Env S.A)) (hEm : MeasurableSet E)
    (hE : ∀ m : ℤ, 0 < m → ∀ᵐ q ∂(S.net.p l).toMeasure.prod S.law,
      (redrawLetter l m q ∈ E ↔ q.2 ∈ E)) :
    IntegrableOn (fun ω => (ArwStacks.count (ω.1 l) {a | S.net.head l a = some k}
        (S.W i l ω) : ℝ)) E S.law ∧
      ∫ ω in E, (ArwStacks.count (ω.1 l) {a | S.net.head l a = some k} (S.W i l ω) : ℝ) ∂S.law
        = S.net.P l k * ∫ ω in E, (S.W i l ω : ℝ) ∂S.law := by
  obtain ⟨hA, hC, hSh, -, -, hLS, -, -, -, -, -, -, -, -, -, -, -, hBit, -, -⟩ :=
    hShared.1 S (iidBits S.s)
  obtain ⟨-, hZ, -⟩ := hRest S (iidBits S.s)
  have hst : Stationary (iidBits S.s) := hBit.1 S.s
  have := hst.prob
  have : IsZeroOrProbabilityMeasure S.law := by unfold Sys.law Net.lawG; infer_instance
  have hae := ae_addition hShared S
  have hWm := measurable_W S hA hSh hst
  set T : Set (S.A l) := {a | S.net.head l a = some k} with hT
  set X : Env S.A → ℤ := S.W i l with hX
  set C : Env S.A → ℤ := fun ω => ArwStacks.count (ω.1 l) T (X ω) with hCdef
  have hXm : Measurable X := hWm i l
  have hCm : Measurable C := by
    have h : Measurable fun p : Env S.A × ℤ => ArwStacks.count (p.1.1 l) T p.2 :=
      measurable_from_prod_countable_left
        (f := fun p : Env S.A × ℤ => ArwStacks.count (p.1.1 l) T p.2) fun y =>
        (measurable_count T y).comp ((measurable_pi_apply l).comp measurable_fst)
    have e : C = (fun p : Env S.A × ℤ => ArwStacks.count (p.1.1 l) T p.2) ∘
        fun ω => (ω, X ω) := rfl
    rw [e]
    exact h.comp (measurable_id.prodMk hXm)
  have hX0 : ∀ᵐ ω ∂S.law, 0 ≤ X ω := by
    filter_upwards [hae i] with ω hω
    exact ((pointwise S hC hZ hLS i ω hω.1 hω.2).1 l).1
  have hsum : ∀ ω, 0 ≤ X ω → C ω = ∑ n ∈ Finset.range (X ω).toNat,
      if ω.1 l ((n : ℤ) + 1) ∈ T then 1 else 0 := by
    intro ω h
    have e := count_natCast (ω.1 l) T (X ω).toNat
    rw [Int.toNat_of_nonneg h] at e
    convert e
  have hC0 : ∀ᵐ ω ∂S.law, 0 ≤ C ω ∧ C ω ≤ X ω := by
    filter_upwards [hX0] with ω h
    rw [hsum ω h]
    refine ⟨Finset.sum_nonneg fun n _ => by split_ifs <;> omega, ?_⟩
    refine (Finset.sum_le_card_nsmul _ _ 1 fun n _ => by split_ifs <;> omega).trans ?_
    simp [Int.toNat_of_nonneg h]
  have hXi : Integrable (fun ω => (X ω : ℝ)) S.law := (mean_W hShared hRest S i l).1
  have hCi : Integrable (fun ω => (C ω : ℝ)) S.law := by
    refine hXi.mono' ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      hCm).aestronglyMeasurable ?_
    filter_upwards [hC0] with ω h
    rw [Real.norm_of_nonneg (by exact_mod_cast h.1)]
    exact_mod_cast h.2
  refine ⟨hCi.restrict, ?_⟩
  set U : ℕ → Set (Env S.A) := fun n => {ω | n < (X ω).toNat} with hU
  set M : ℕ → Set (Env S.A) := fun n => {ω | ω.1 l ((n : ℤ) + 1) ∈ T} with hM
  have hUm : ∀ n, MeasurableSet (U n) := fun n =>
    (Set.to_countable {m : ℤ | n < m.toNat}).measurableSet.preimage hXm
  have hMm : ∀ n, MeasurableSet (M n) := fun n => (Set.toFinite T).measurableSet.preimage
    ((measurable_pi_apply _).comp ((measurable_pi_apply l).comp measurable_fst))
  have hind : ∀ n, S.law.restrict E (U n ∩ M n)
      = (S.net.p l).toMeasure T * S.law.restrict E (U n) := by
    intro n
    rw [Measure.restrict_apply ((hUm n).inter (hMm n)), Measure.restrict_apply (hUm n)]
    have hR : MeasurePreserving (redrawLetter l ((n : ℤ) + 1))
        ((S.net.p l).toMeasure.prod S.law) S.law :=
      redraw_preserving_cond S.net (iidBits S.s) hA.2.1 l _ (by omega)
    have hUE : U n =ᵐ[S.law] level S i l n := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [hae i] with ω hω
      rw [(pointwise S hC hZ hLS i ω hω.1 hω.2).2.2.1 l n]
      change n < (S.W i l ω).toNat ↔ _
      omega
    have hF : NullMeasurableSet (level S i l n ∩ E) S.law :=
      ((hUm n).nullMeasurableSet.congr hUE).inter hEm.nullMeasurableSet
    have hFM : NullMeasurableSet (level S i l n ∩ E ∩ M n) S.law :=
      hF.inter (hMm n).nullMeasurableSet
    have hpre : redrawLetter l ((n : ℤ) + 1) ⁻¹' (level S i l n ∩ E ∩ M n)
        =ᵐ[(S.net.p l).toMeasure.prod S.law] T ×ˢ (level S i l n ∩ E) := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [hE ((n : ℤ) + 1) (by omega)] with q hq
      obtain ⟨a, ω⟩ := q
      have hr : (redrawLetter l ((n : ℤ) + 1) (a, ω)).1 l ((n : ℤ) + 1) = a := by
        simp [redrawLetter]
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, redraw_level, hM,
        Set.mem_ofPred_eq, hr, hq]
      exact and_comm
    have h1 : S.law (U n ∩ M n ∩ E) = S.law (level S i l n ∩ E ∩ M n) := by
      rw [Set.inter_right_comm]
      exact measure_congr ((hUE.inter (ae_eq_refl E)).inter (ae_eq_refl (M n)))
    have h2 : S.law (U n ∩ E) = S.law (level S i l n ∩ E) :=
      measure_congr (hUE.inter (ae_eq_refl E))
    rw [h1, h2, ← hR.measure_preimage hFM, measure_congr hpre, Measure.prod_prod]
  have hXl : ∫⁻ ω in E, ENNReal.ofReal (X ω) ∂S.law = ∑' n, S.law.restrict E (U n) := by
    simp_rw [← lintegral_indicator_one (hUm _)]
    rw [← lintegral_tsum fun n => (measurable_one.indicator (hUm n)).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hX0] with ω h
    rw [tsum_eq_sum (s := Finset.range (X ω).toNat) fun n hn =>
      Set.indicator_of_notMem (show ω ∉ U n by simpa [hU] using hn) _]
    rw [Finset.sum_congr rfl fun n hn => Set.indicator_of_mem
      (show ω ∈ U n from Finset.mem_range.1 hn) _]
    have : ENNReal.ofReal (X ω : ℝ) = ((X ω).toNat : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg h).symm
    simp [this]
  have hCl : ∫⁻ ω in E, ENNReal.ofReal (C ω) ∂S.law = ∑' n, S.law.restrict E (U n ∩ M n) := by
    simp_rw [← lintegral_indicator_one ((hUm _).inter (hMm _))]
    rw [← lintegral_tsum fun n =>
      (measurable_one.indicator ((hUm n).inter (hMm n))).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hX0] with ω h
    rw [tsum_eq_sum (s := Finset.range (X ω).toNat) fun n hn =>
      Set.indicator_of_notMem (show ω ∉ U n ∩ M n from fun c =>
        hn (Finset.mem_range.2 c.1)) _]
    have : ∀ n ∈ Finset.range (X ω).toNat, (U n ∩ M n).indicator (1 : Env S.A → ℝ≥0∞) ω
        = ENNReal.ofReal ((if ω.1 l ((n : ℤ) + 1) ∈ T then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      intro n hn
      by_cases hm : ω.1 l ((n : ℤ) + 1) ∈ T
      · rw [Set.indicator_of_mem (show ω ∈ U n ∩ M n from ⟨Finset.mem_range.1 hn, hm⟩),
          ite_eq_left hm]
        simp
      · rw [Set.indicator_of_notMem (show ω ∉ U n ∩ M n from fun c => hm c.2),
          ite_eq_right hm]
        simp
    rw [Finset.sum_congr rfl this, hsum ω h, Int.cast_sum, ENNReal.ofReal_sum_of_nonneg]
    intro n _
    split_ifs <;> simp
  have hpT : ((S.net.p l).toMeasure T).toReal = S.net.P l k := by
    rw [PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum fun a _ => by
        rw [Set.indicator_apply]
        split_ifs
        exacts [PMF.apply_ne_top _ _, ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Set.indicator_apply]
    by_cases h : S.net.head l a = some k
    · rw [ite_eq_left (show a ∈ T from h), ite_eq_left h]
    · rw [ite_eq_right (show a ∉ T from h), ite_eq_right h, ENNReal.toReal_zero]
  change ∫ ω in E, (C ω : ℝ) ∂S.law = _ * ∫ ω in E, (X ω : ℝ) ∂S.law
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae
      (hC0.mono fun ω h => show (0 : ℝ) ≤ (C ω : ℝ) by exact_mod_cast h.1))
      hCi.aestronglyMeasurable.restrict,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae
      (hX0.mono fun ω h => show (0 : ℝ) ≤ (X ω : ℝ) by exact_mod_cast h))
      hXi.aestronglyMeasurable.restrict,
    hCl, hXl, tsum_congr hind, ENNReal.tsum_mul_left, ENNReal.toReal_mul, hpT]

/-- The jumps of the forced operation through the letters that lead from `l` to `k` have mean
`P l k` times the mean number of forced jumps at `l`. -/
lemma integral_forced_through (hShared : SharedUsed) (hRest : RestUsed) (S : Sys)
    (i l k : S.V) :
    Integrable (fun ω => (ArwStacks.count (ω.1 l) {a | S.net.head l a = some k}
        (S.W i l ω) : ℝ)) S.law ∧
      ∫ ω, (ArwStacks.count (ω.1 l) {a | S.net.head l a = some k} (S.W i l ω) : ℝ) ∂S.law
        = S.net.P l k * ∫ ω, (S.W i l ω : ℝ) ∂S.law := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    integral_forced_through_on hShared hRest S i l k Set.univ MeasurableSet.univ
      fun _ _ => by simp

/-- The mean change of the bits by the forced operation on a set of environments that does not read
the letters of positive index. -/
lemma integral_forced_reward_on (hShared : SharedUsed) (hRest : RestUsed) (S : Sys) (i : S.V)
    (v : S.V → ℝ) (E : Set (Env S.A)) (hEm : MeasurableSet E)
    (hE : ∀ (l : S.V) (m : ℤ), 0 < m → ∀ᵐ q ∂(S.net.p l).toMeasure.prod S.law,
      (redrawLetter l m q ∈ E ↔ q.2 ∈ E)) :
    IntegrableOn (fun ω => (∑ j, v j * Sys.num (bits0 ω j))
        - (∑ j, v j * Sys.num (S.forcedBits i ω j))) E S.law ∧
      ∫ ω in E, (∑ j, v j * Sys.num (bits0 ω j)) - (∑ j, v j * Sys.num (S.forcedBits i ω j)) ∂S.law
        = ∑ j, (∫ ω in E, (S.W i j ω : ℝ) ∂S.law) * (v j - ∑ k, S.net.P j k * v k) := by
  have hwald := fun l k => integral_forced_through_on hShared hRest S i l k E hEm (hE l)
  have hWi : ∀ k, Integrable (fun ω => (S.W i k ω : ℝ)) (S.law.restrict E) := fun k =>
    (mean_W hShared hRest S i k).1.restrict
  have hterm : ∀ k, Integrable (fun ω => v k * ((S.W i k ω : ℝ) - ∑ l,
      (ArwStacks.count (ω.1 l) {a | S.net.head l a = some k} (S.W i l ω) : ℝ)))
      (S.law.restrict E) :=
    fun k => ((hWi k).sub (integrable_finsetSum _ fun l _ => (hwald l k).1)).const_mul _
  have hae' : (fun ω => (∑ k, v k * Sys.num (bits0 ω k)) - ∑ k, v k * Sys.num (S.forcedBits i ω k))
      =ᵐ[S.law.restrict E] fun ω => ∑ k, v k * ((S.W i k ω : ℝ) - ∑ l,
        (ArwStacks.count (ω.1 l) {a | S.net.head l a = some k} (S.W i l ω) : ℝ)) := by
    filter_upwards [ae_restrict_of_ae (ae_forced_addition hShared hRest S i)] with ω hω
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, hω.2.1 k, Net.arr, Int.cast_sum]
  have hval : ∀ k, ∫ ω in E, v k * ((S.W i k ω : ℝ) - ∑ l,
      (ArwStacks.count (ω.1 l) {a | S.net.head l a = some k} (S.W i l ω) : ℝ)) ∂S.law
      = v k * (∫ ω in E, (S.W i k ω : ℝ) ∂S.law)
        - ∑ l, (∫ ω in E, (S.W i l ω : ℝ) ∂S.law) * (S.net.P l k * v k) := by
    intro k
    rw [integral_const_mul,
      integral_sub (hWi k) (integrable_finsetSum _ fun l _ => (hwald l k).1),
      integral_finsetSum _ fun l _ => (hwald l k).1, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hwald l k).2]
    ring
  refine ⟨(integrable_finsetSum _ fun k _ => hterm k).congr hae'.symm, ?_⟩
  rw [integral_congr_ae hae', integral_finsetSum _ fun k _ => hterm k,
    Finset.sum_congr rfl fun k _ => hval k, Finset.sum_sub_distrib, Finset.sum_comm,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  ring

theorem pM1_holds : pM1 := by
  intro hShared hRest _ S
  refine ⟨mean_W hShared hRest S, fun i v => ?_⟩
  simpa only [Measure.restrict_univ] using
    (integral_forced_reward_on hShared hRest S i v Set.univ MeasurableSet.univ
      fun _ _ _ => by simp).2

end ArwLower
