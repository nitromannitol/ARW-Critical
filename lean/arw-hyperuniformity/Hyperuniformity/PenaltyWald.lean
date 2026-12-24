/-
The mean reward of one further particle at fixed bits (lower.tex, l.603-606). For every pattern
`y` of the bits at index zero, the reward of an addition at `x` has, on the event that the bits are
`y`, the integral of `q x + f y - f (final bits)`, where `q` is the mean reward of a walk and `f`
is the sum of `q` over the sleepers.

The event that at least `n + 1` jumps are made from `j` does not read the letter with index
`n + 1` at `j`, and drawing that letter again does not change the bits. So the identity for the
jumps through one letter holds on each event of fixed bits.
-/
import Hyperuniformity.PenaltySteps
import Hyperuniformity.MeanUpper
import ArwStacks.PopStops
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

private lemma count_eq_of_agree {α : Type*} (s t : ℤ → α) (S : Set α) (y : ℤ)
    (h : ∀ k, (0 < k ∧ k ≤ y) ∨ (y < k ∧ k ≤ 0) → s k = t k) :
    ArwStacks.count s S y = ArwStacks.count t S y := by
  unfold ArwStacks.count
  congr 1
  · exact Finset.sum_congr rfl fun k hk => by rw [h k (Or.inl (Finset.mem_Ioc.1 hk))]
  · exact Finset.sum_congr rfl fun k hk => by rw [h k (Or.inr (Finset.mem_Ioc.1 hk))]

private lemma count_range {α : Type*} (s : ℤ → α) (S : Set α) (N : ℕ) :
    ArwStacks.count s S N = ∑ n ∈ Finset.range N, if s ((n : ℤ) + 1) ∈ S then 1 else 0 := by
  induction N with
  | zero => simp [ArwStacks.count]
  | succ N ih => rw [Nat.cast_succ, Compare.count_succ, ih, Finset.sum_range_succ]

private lemma count_by_letter {α : Type*} [Fintype α] (s : ℤ → α) (T : Set α) (y : ℤ) :
    ArwStacks.count s T y = ∑ a, if a ∈ T then ArwStacks.count s {a} y else 0 := by
  have h : ∀ I : Finset ℤ, (∑ k ∈ I, if s k ∈ T then (1 : ℤ) else 0)
      = ∑ a, if a ∈ T then (∑ k ∈ I, if s k ∈ ({a} : Set α) then (1 : ℤ) else 0) else 0 := by
    intro I
    have e : ∀ a, (if a ∈ T then (∑ k ∈ I, if s k ∈ ({a} : Set α) then (1 : ℤ) else 0) else 0)
        = ∑ k ∈ I, if s k = a then (if s k ∈ T then (1 : ℤ) else 0) else 0 := by
      intro a
      split_ifs with ha
      · refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : s k = a
        · simp [hk, ha]
        · simp [hk]
      · refine (Finset.sum_eq_zero fun k _ => ?_).symm
        by_cases hk : s k = a
        · simp [hk, ha]
        · simp [hk]
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  unfold ArwStacks.count
  rw [h, h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

private lemma count_nonneg_of_nonneg {α : Type*} (s : ℤ → α) (T : Set α) (y : ℤ) (hy : 0 ≤ y) :
    0 ≤ ArwStacks.count s T y := by
  unfold ArwStacks.count
  rw [Finset.Ioc_eq_empty (not_lt.2 hy), Finset.sum_empty, sub_zero]
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> omega

omit [Fintype V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
private lemma letter_count (l : V) (m : ℤ) (a : A l) (ω : Env A) (j : V) (y : ℤ)
    (S : Set (A j)) (h : j = l → ∀ k, (0 < k ∧ k ≤ y) ∨ (y < k ∧ k ≤ 0) → k ≠ m) :
    ArwStacks.count ((redrawLetter l m (a, ω)).1 j) S y = ArwStacks.count (ω.1 j) S y := by
  refine count_eq_of_agree _ _ _ _ fun k hk => ?_
  rcases eq_or_ne j l with rfl | hj
  · simp [redrawLetter, Function.update_of_ne (h rfl k hk)]
  · simp [redrawLetter, Function.update_of_ne hj]

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma letter_Gev (l : V) (m : ℤ) (hm : 0 < m) (a : A l) (ω : Env A) :
    redrawLetter l m (a, ω) ∈ net.Gev ↔ ω ∈ net.Gev := by
  have h : ∀ y : V → ℤ, y ≤ 0 → net.arr (redrawLetter l m (a, ω)).1 y = net.arr ω.1 y := by
    intro y hy
    funext k
    refine Finset.sum_congr rfl fun j _ => ?_
    refine letter_count l m a ω j (y j) {b | net.head j b = some k} fun _ n hn => ?_
    have : y j ≤ 0 := hy j
    omega
  refine forall_congr' fun w => imp_congr_right fun _ => ?_
  have hy : dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0 ≤ 0 :=
    sub_nonpos.2 (Compare.dep_mono _ fun i => by simp)
  change (∃ j, -net.arr (redrawLetter l m (a, ω)).1
    (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) j < (w j : ℤ)) ↔ _
  rw [h _ hy]

omit [∀ i, MeasurableSingletonClass (A i)] in
private lemma letter_preserving (ν : Measure (Bits V)) [IsProbabilityMeasure ν]
    (hG : MeasurableSet net.Gev) (l : V) (m : ℤ) (hm : 0 < m) :
    MeasurePreserving (redrawLetter l m) ((net.p l).toMeasure.prod (net.lawG ν)) (net.lawG ν) := by
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law ν) := by unfold Net.law; infer_instance
  have h := (redrawLetter_preserving net ν l m).restrict_preimage hG
  have hpre : redrawLetter l m ⁻¹' net.Gev = Set.univ ×ˢ net.Gev := by
    ext ⟨a, ω⟩
    simp [letter_Gev net l m hm a ω]
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ] at h
  unfold Net.lawG ProbabilityTheory.cond
  rw [Measure.prod_smul_right]
  exact h.smul_measure _

end Network

/-- On almost every environment the addition of `t ≥ 0` has a least solution, which is
nonnegative and solves the equation. -/
lemma penalty_ae_solution (hShared : SharedUsed) (hRest : RestUsed) (S : Sys) (t : S.V → ℤ)
    (ht : 0 ≤ t) :
    ∀ᵐ ω ∂S.law, IsLeast {z | t ≤ S.net.H ω z} (S.net.zL ω t) ∧ 0 ≤ S.net.zL ω t ∧
      S.net.H ω (S.net.zL ω t) = t := by
  obtain ⟨hA, -, -, -, hLE, hLS, -, -, -, -, -, -, -, -, -, -, -, hBit, -, -⟩ :=
    hShared.1 S (iidBits S.s)
  obtain ⟨-, hZ, -⟩ := hRest S (iidBits S.s)
  have hst : Stationary (iidBits S.s) := hBit.1 S.s
  have h1 : ∀ᵐ ω ∂S.law, ω ∈ S.net.Gev := ae_cond_mem hA.2.1
  have h2 : ∀ᵐ ω ∂S.law, ∀ t : S.V → ℤ, ∃ z, IsLeast {z | t ≤ S.net.H ω z} z :=
    cond_absolutelyContinuous.ae_le ((hLE hst S.transient).mono fun ω h t => (h t).2.2)
  filter_upwards [h1, h2] with ω hω hex
  have hz : IsLeast {z | t ≤ S.net.H ω z} (S.net.zL ω t) := by
    unfold Net.zL least
    rw [dite_eq_left (hex t)]
    exact (hex t).choose_spec
  exact ⟨hz, (hZ ω hω).2 (show (0 : S.V → ℤ) ≤ S.net.H ω _ from ht.trans hz.1),
    (hLS ω t _).2.2 hz⟩

/-- The jumps through one letter, on an event of fixed bits. -/
private lemma integral_letter_fixed (hShared : SharedUsed) (hRest : RestUsed) (S : Sys)
    (t : S.V → ℤ) (ht : 0 ≤ t) (y : S.V → Bool) (j : S.V) (a : S.A j) :
    ∫ ω in {ω | bits0 ω = y}, (outCount ω (S.net.zL ω t) j a : ℝ) ∂S.law
      = (S.net.p j a).toReal
        * ∫ ω in {ω | bits0 ω = y}, (dL ω.2 (S.net.zL ω t) j : ℝ) ∂S.law := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBit, -, -⟩ :=
    hShared.1 S (iidBits S.s)
  obtain ⟨-, -, hMJ, -, -, -, -, -, -, hML⟩ := hRest S (iidBits S.s)
  have hst : Stationary (iidBits S.s) := hBit.1 S.s
  have := hst.prob
  set X : Env S.A → ℤ := fun ω => dL ω.2 (S.net.zL ω t) j with hX
  set N : Env S.A → ℤ := fun ω => outCount ω (S.net.zL ω t) j a with hN
  set B : Set (Env S.A) := {ω | bits0 ω = y} with hB
  have hXi : Integrable (fun ω => (X ω : ℝ)) S.law := (hMJ hst S.transient t j).1
  have hNi : Integrable (fun ω => (N ω : ℝ)) S.law :=
    (hML S.net (iidBits S.s) hst S.transient t j a).1
  have hsol := penalty_ae_solution hShared hRest S t ht
  have hX0 : ∀ᵐ ω ∂S.law, 0 ≤ X ω := by
    filter_upwards [hsol] with ω h
    exact sub_nonneg.2 (Compare.dep_mono _ h.2.1) j
  have hsum : ∀ ω, 0 ≤ X ω → N ω = ∑ n ∈ Finset.range (X ω).toNat,
      if ω.1 j ((n : ℤ) + 1) = a then 1 else 0 := by
    intro ω h
    have e := count_range (ω.1 j) {a} (X ω).toNat
    rw [Int.toNat_of_nonneg h] at e
    change ArwStacks.count (ω.1 j) {a} (X ω) = _
    rw [e]
    exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp_all
  have hN0 : ∀ᵐ ω ∂S.law, 0 ≤ N ω := by
    filter_upwards [hX0] with ω h
    exact count_nonneg_of_nonneg _ _ _ h
  set U : ℕ → Set (Env S.A) := fun n => {ω | n < (X ω).toNat} with hU
  set M : ℕ → Set (Env S.A) := fun n => {ω | ω.1 j ((n : ℤ) + 1) = a} with hM
  set L : ℕ → Set (Env S.A) := fun n => {ω | ¬ ∃ z : S.V → ℤ, 0 ≤ z ∧
    t ≤ S.net.H ω z ∧ dL ω.2 z j < (n : ℤ) + 1} with hL
  have hUm : ∀ n, NullMeasurableSet (U n) S.law := by
    intro n
    have e : U n = {ω | (n : ℝ) < (X ω : ℝ)} := by
      ext ω
      simp only [hU, Set.mem_ofPred_eq, Int.lt_toNat]
      exact_mod_cast Iff.rfl
    rw [e]
    exact nullMeasurableSet_lt aemeasurable_const hXi.aemeasurable
  have hMm : ∀ n, MeasurableSet (M n) := fun n => (measurableSet_singleton a).preimage
    ((measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst))
  have hBm : MeasurableSet B := (measurableSet_singleton y).preimage
    (Measurable.of_eval fun i =>
      (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd))
  have hUL : ∀ n, U n =ᵐ[S.law] L n := by
    intro n
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hsol] with ω h
    change n < (X ω).toNat ↔ ¬ ∃ z : S.V → ℤ, 0 ≤ z ∧ t ≤ S.net.H ω z ∧
      dL ω.2 z j < (n : ℤ) + 1
    constructor
    · rintro hn ⟨z, -, hz, hlt⟩
      have : X ω ≤ dL ω.2 z j :=
        sub_le_sub_right (Compare.dep_mono _ (h.1.2 hz)) (dep ω.2 0) j
      omega
    · intro hn
      by_contra hc
      exact hn ⟨_, h.2.1, h.1.1, show X ω < (n : ℤ) + 1 by omega⟩
  have hred : ∀ n b ω, redrawLetter j ((n : ℤ) + 1) (b, ω) ∈ L n ↔ ω ∈ L n := by
    intro n b ω
    refine not_congr (exists_congr fun z => and_congr_right fun hz => and_congr_left fun hlt => ?_)
    change dL ω.2 z j < _ at hlt
    have hH : S.net.H (redrawLetter j ((n : ℤ) + 1) (b, ω)) z = S.net.H ω z := by
      refine congrArg (z - ·) (funext fun k => Finset.sum_congr rfl fun i _ => ?_)
      refine letter_count j _ b ω i _ _ fun hi m hm => ?_
      subst hi
      change (0 < m ∧ m ≤ dL ω.2 z i) ∨ (dL ω.2 z i < m ∧ m ≤ 0) at hm
      omega
    rw [hH]
  have hind : ∀ n, S.law (U n ∩ M n ∩ B) = S.net.p j a * S.law (U n ∩ B) := by
    intro n
    have hR : MeasurePreserving (redrawLetter j ((n : ℤ) + 1))
        ((S.net.p j).toMeasure.prod S.law) S.law :=
      letter_preserving S.net (iidBits S.s) hA.2.1 j _ (by omega)
    have hE : NullMeasurableSet (L n ∩ M n ∩ B) S.law :=
      (((hUm n).congr (hUL n)).inter (hMm n).nullMeasurableSet).inter hBm.nullMeasurableSet
    have hpre : redrawLetter j ((n : ℤ) + 1) ⁻¹' (L n ∩ M n ∩ B) = {a} ×ˢ (L n ∩ B) := by
      ext ⟨b, ω⟩
      have hr : (redrawLetter j ((n : ℤ) + 1) (b, ω)).1 j ((n : ℤ) + 1) = b := by
        simp [redrawLetter]
      have hb : redrawLetter j ((n : ℤ) + 1) (b, ω) ∈ B ↔ ω ∈ B := Iff.rfl
      have hm : redrawLetter j ((n : ℤ) + 1) (b, ω) ∈ M n ↔ b = a := by
        change (redrawLetter j ((n : ℤ) + 1) (b, ω)).1 j ((n : ℤ) + 1) = a ↔ _
        rw [hr]
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff,
        hred, hb, hm]
      tauto
    have h1 : S.law (U n ∩ M n ∩ B) = S.law (L n ∩ M n ∩ B) :=
      measure_congr (((hUL n).inter (ae_eq_refl (M n))).inter (ae_eq_refl B))
    have h2 : S.law (U n ∩ B) = S.law (L n ∩ B) :=
      measure_congr ((hUL n).inter (ae_eq_refl B))
    have : IsProbabilityMeasure S.net.dirLaw := by unfold Net.dirLaw; infer_instance
    have : IsProbabilityMeasure (S.net.law (iidBits S.s)) := by unfold Net.law; infer_instance
    have : IsZeroOrProbabilityMeasure S.law := by unfold Sys.law Net.lawG; infer_instance
    rw [h1, h2, ← hR.measure_preimage hE, hpre, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  have hac : S.law.restrict B ≪ S.law :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hcount : ∀ W : ℕ → Set (Env S.A), (∀ n, NullMeasurableSet (W n) S.law) →
      ∫⁻ ω in B, ∑' n, (W n).indicator 1 ω ∂S.law = ∑' n, S.law (W n ∩ B) := by
    intro W hW
    refine (lintegral_tsum fun n => aemeasurable_one.indicator₀ ((hW n).mono_ac hac)).trans ?_
    refine tsum_congr fun n => ?_
    exact (lintegral_indicator_one₀ ((hW n).mono_ac hac)).trans
      (Measure.restrict_apply₀ ((hW n).mono_ac hac))
  have hXl : ∫⁻ ω in B, ENNReal.ofReal (X ω) ∂S.law = ∑' n, S.law (U n ∩ B) := by
    rw [← hcount U hUm]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hX0] with ω h
    rw [tsum_eq_sum (s := Finset.range (X ω).toNat) fun n hn =>
      Set.indicator_of_notMem (show ω ∉ U n by simpa [hU] using hn) _]
    rw [Finset.sum_congr rfl fun n hn => Set.indicator_of_mem
      (show ω ∈ U n from Finset.mem_range.1 hn) _]
    have : ENNReal.ofReal (X ω : ℝ) = ((X ω).toNat : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg h).symm
    simp [this]
  have hNl : ∫⁻ ω in B, ENNReal.ofReal (N ω) ∂S.law = ∑' n, S.law (U n ∩ M n ∩ B) := by
    rw [← hcount (fun n => U n ∩ M n) fun n => (hUm n).inter (hMm n).nullMeasurableSet]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hX0] with ω h
    rw [tsum_eq_sum (s := Finset.range (X ω).toNat) fun n hn =>
      Set.indicator_of_notMem (show ω ∉ U n ∩ M n from fun c =>
        hn (Finset.mem_range.2 c.1)) _]
    have : ∀ n ∈ Finset.range (X ω).toNat, (U n ∩ M n).indicator (1 : Env S.A → ℝ≥0∞) ω
        = ENNReal.ofReal ((if ω.1 j ((n : ℤ) + 1) = a then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      intro n hn
      by_cases hm : ω.1 j ((n : ℤ) + 1) = a
      · rw [Set.indicator_of_mem (show ω ∈ U n ∩ M n from ⟨Finset.mem_range.1 hn, hm⟩),
          ite_eq_left hm]
        simp
      · rw [Set.indicator_of_notMem (show ω ∉ U n ∩ M n from fun c => hm c.2),
          ite_eq_right hm]
        simp
    rw [Finset.sum_congr rfl this, hsum ω h, Int.cast_sum, ENNReal.ofReal_sum_of_nonneg]
    intro n _
    split_ifs <;> simp
  change ∫ ω in B, (N ω : ℝ) ∂S.law = _ * ∫ ω in B, (X ω : ℝ) ∂S.law
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_ae (hN0.mono fun ω h => show (0 : ℝ) ≤ (N ω : ℝ) by exact_mod_cast h))
      hNi.aestronglyMeasurable.restrict,
    integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_ae (hX0.mono fun ω h => show (0 : ℝ) ≤ (X ω : ℝ) by exact_mod_cast h))
      hXi.aestronglyMeasurable.restrict,
    hNl, hXl, tsum_congr hind, ENNReal.tsum_mul_left, ENNReal.toReal_mul]

/-- The mean reward of a walk solves `(1 - P) q = c`, where `c` is the mean reward of one jump. -/
lemma walkReward_step (S : Sys) (v : ∀ k, S.A k → ℝ≥0) (j : S.V) :
    ∑ a, (S.net.p j a).toReal * (v j a : ℝ)
      = S.walkReward v j - ∑ l, S.net.P j l * S.walkReward v l := by
  set c : S.V → ℝ := fun k => ∑ a, (S.net.p k a).toReal * (v k a : ℝ) with hc
  have hq : S.walkReward v = S.net.green.mulVec c := rfl
  have h1 : (1 - S.net.P) * S.net.green = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (Stops.det_ne_zero S.net S.transient))
  have h2 : (1 - S.net.P).mulVec (S.walkReward v) = c := by
    rw [hq, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h2
  exact (congrFun h2 j).symm

/-- N3, step d: the mean reward of one further particle at `x` on each event of fixed bits. -/
theorem integral_addReward_fixed (hShared : SharedUsed) (hRest : RestUsed) (S : Sys)
    (v : ∀ k, S.A k → ℝ≥0) (x : S.V) (y : S.V → Bool) :
    Integrable (fun ω => (S.addReward v x ω).toReal) S.law ∧
    Integrable (fun ω =>
      ∑ l, S.walkReward v l * Sys.num (S.finalBits (S.unit x) ω l)) S.law ∧
    ∫ ω in {ω | bits0 ω = y}, (S.addReward v x ω).toReal ∂S.law
      = (S.walkReward v x + ∑ l, S.walkReward v l * Sys.num (y l))
          * S.law.real {ω | bits0 ω = y}
        - ∫ ω in {ω | bits0 ω = y},
            ∑ l, S.walkReward v l * Sys.num (S.finalBits (S.unit x) ω l) ∂S.law := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBit, -, -⟩ :=
    hShared.1 S (iidBits S.s)
  obtain ⟨-, -, hMJ, -, -, -, -, -, -, hML⟩ := hRest S (iidBits S.s)
  have hst : Stationary (iidBits S.s) := hBit.1 S.s
  have := hst.prob
  have : IsProbabilityMeasure S.net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (S.net.law (iidBits S.s)) := by unfold Net.law; infer_instance
  have : IsZeroOrProbabilityMeasure S.law := by unfold Sys.law Net.lawG; infer_instance
  set t : S.V → ℤ := S.int (S.unit x) with htdef
  have ht : (0 : S.V → ℤ) ≤ t := fun k => Int.natCast_nonneg _
  set B : Set (Env S.A) := {ω | bits0 ω = y} with hB
  have hBm : MeasurableSet B := (measurableSet_singleton y).preimage
    (Measurable.of_eval fun i =>
      (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd))
  set X : S.V → Env S.A → ℝ := fun j ω => (dL ω.2 (S.net.zL ω t) j : ℝ) with hX
  set N : ∀ j, S.A j → Env S.A → ℝ := fun j a ω => (outCount ω (S.net.zL ω t) j a : ℝ) with hN
  have hXi : ∀ j, Integrable (X j) S.law := fun j => (hMJ hst S.transient t j).1
  have hNi : ∀ j a, Integrable (N j a) S.law := fun j a =>
    (hML S.net (iidBits S.s) hst S.transient t j a).1
  have hsol := penalty_ae_solution hShared hRest S t ht
  have hR : ∀ᵐ ω ∂S.law, (S.addReward v x ω).toReal = ∑ j, ∑ a, (v j a : ℝ) * N j a ω := by
    filter_upwards [hsol] with ω h
    have h0 : ∀ j a, 0 ≤ outCount ω (S.net.zL ω t) j a := fun j a =>
      count_nonneg_of_nonneg _ _ _ (sub_nonneg.2 (Compare.dep_mono _ h.2.1) j)
    change (∑ j, ∑ a, (v j a : ℝ≥0∞) * ((outCount ω (S.net.zL ω t) j a).toNat : ℝ≥0∞)).toReal = _
    have hfin : ∀ j a, (v j a : ℝ≥0∞) * ((outCount ω (S.net.zL ω t) j a).toNat : ℝ≥0∞) ≠ ⊤ :=
      fun j a => ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _)
    rw [ENNReal.toReal_sum fun j _ => ENNReal.sum_ne_top.2 fun a _ => hfin j a]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_sum fun a _ => hfin j a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast]
    congr 1
    change _ = ((outCount ω (S.net.zL ω t) j a : ℤ) : ℝ)
    exact_mod_cast Int.toNat_of_nonneg (h0 j a)
  have hF : ∀ᵐ ω ∂S.law, ∀ l, Sys.num (S.finalBits (S.unit x) ω l)
      = Sys.num (bits0 ω l) + (t l : ℝ)
        + (∑ j, ∑ a, if S.net.head j a = some l then N j a ω else 0) - X l ω := by
    filter_upwards [hsol] with ω h l
    set z := S.net.zL ω t with hz
    have h1 : z l - S.net.arr ω.1 (dL ω.2 z) l = t l := congrFun h.2.2 l
    have h2 : dL ω.2 z l = z l - (if ω.2 l (z l) then 1 else 0)
        - (0 - if ω.2 l 0 then 1 else 0) := rfl
    have h3 : S.net.arr ω.1 (dL ω.2 z) l
        = ∑ j, ∑ a, if S.net.head j a = some l then outCount ω z j a else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [count_by_letter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : S.net.head j a = some l
      · rw [ite_eq_left (show a ∈ {b | S.net.head j b = some l} from ha), ite_eq_left ha]
        rfl
      · rw [ite_eq_right (show a ∉ {b | S.net.head j b = some l} from ha), ite_eq_right ha]
    have h4 : (if ω.2 l (z l) then (1 : ℤ) else 0)
        = (if ω.2 l 0 then 1 else 0) + t l
          + (∑ j, ∑ a, if S.net.head j a = some l then outCount ω z j a else 0)
          - dL ω.2 z l := by
      omega
    have h5 := congrArg (Int.cast : ℤ → ℝ) h4
    push_cast [Int.cast_ite] at h5
    exact h5
  have hIa : ∀ j (l : S.V) (a : S.A j), Integrable
      (fun ω => if S.net.head j a = some l then N j a ω else 0) S.law := by
    intro j l a
    split_ifs
    exacts [hNi j a, integrable_zero _ _ _]
  have hIs : ∀ l, Integrable
      (fun ω => ∑ j, ∑ a, if S.net.head j a = some l then N j a ω else 0) S.law := fun l =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => hIa j l a
  have hbit : ∀ l, Integrable (fun ω : Env S.A => Sys.num (bits0 ω l)) S.law := by
    intro l
    have hm : Measurable fun ω : Env S.A => Sys.num (bits0 ω l) :=
      (measurable_of_countable Sys.num).comp
        ((measurable_pi_apply 0).comp ((measurable_pi_apply l).comp measurable_snd))
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall
      fun ω => ?_)
    unfold Sys.num
    split_ifs <;> simp
  have hFi : ∀ l, Integrable (fun ω => Sys.num (S.finalBits (S.unit x) ω l)) S.law := fun l =>
    ((((hbit l).add (integrable_const (t l : ℝ))).add (hIs l)).sub (hXi l)).congr
      (hF.mono fun ω h => (h l).symm)
  have hRi : Integrable (fun ω => ∑ j, ∑ a, (v j a : ℝ) * N j a ω) S.law :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => (hNi j a).const_mul _
  refine ⟨hRi.congr (hR.mono fun ω h => h.symm),
    integrable_finsetSum _ fun l _ => (hFi l).const_mul _, ?_⟩
  set m : ℝ := S.law.real B with hm
  set D : S.V → ℝ := fun j => ∫ ω in B, X j ω ∂S.law with hD
  set c : S.V → ℝ := fun j => ∑ a, (S.net.p j a).toReal * (v j a : ℝ) with hc
  set q : S.V → ℝ := S.walkReward v with hq
  have hNB : ∀ j a, ∫ ω in B, N j a ω ∂S.law = (S.net.p j a).toReal * D j := fun j a =>
    integral_letter_fixed hShared hRest S t ht y j a
  have hRB : ∫ ω in B, (S.addReward v x ω).toReal ∂S.law = ∑ j, c j * D j := by
    rw [integral_congr_ae (ae_restrict_of_ae hR),
      integral_finsetSum _ fun j _ => (integrable_finsetSum _ fun a _ =>
        (hNi j a).const_mul _).restrict]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun a _ => ((hNi j a).const_mul _).restrict, hc,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, hNB]
    ring
  have hFB : ∀ l, ∫ ω in B, Sys.num (S.finalBits (S.unit x) ω l) ∂S.law
      = (Sys.num (y l) + (t l : ℝ)) * m + (∑ j, S.net.P j l * D j) - D l := by
    intro l
    have e : ∀ᵐ ω ∂S.law.restrict B, Sys.num (S.finalBits (S.unit x) ω l)
        = (Sys.num (y l) + (t l : ℝ))
          + (∑ j, ∑ a, if S.net.head j a = some l then N j a ω else 0) - X l ω := by
      filter_upwards [ae_restrict_of_ae hF, ae_restrict_mem hBm] with ω h hω
      rw [h l, show bits0 ω = y from hω]
    have i1 : Integrable (fun _ : Env S.A => Sys.num (y l) + (t l : ℝ)) (S.law.restrict B) :=
      integrable_const _
    have i2 : Integrable (fun ω => (Sys.num (y l) + (t l : ℝ))
        + ∑ j, ∑ a, if S.net.head j a = some l then N j a ω else 0) (S.law.restrict B) :=
      i1.add (hIs l).restrict
    rw [integral_congr_ae e, integral_sub i2 (hXi l).restrict, integral_add i1 (hIs l).restrict,
      integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm,
      integral_finsetSum _ fun j _ =>
        (integrable_finsetSum _ fun a _ => hIa j l a).restrict]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun a _ => (hIa j l a).restrict]
    change _ = (∑ a, if S.net.head j a = some l then (S.net.p j a).toReal else 0) * D j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    exacts [hNB j a, by rw [integral_zero, zero_mul]]
  have hQB : ∫ ω in B, ∑ l, q l * Sys.num (S.finalBits (S.unit x) ω l) ∂S.law
      = ∑ l, q l * ((Sys.num (y l) + (t l : ℝ)) * m + (∑ j, S.net.P j l * D j) - D l) := by
    rw [integral_finsetSum _ fun l _ => ((hFi l).const_mul _).restrict]
    exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul, hFB]
  have htx : ∑ l, q l * (t l : ℝ) = q x := by
    have e : ∀ l, (t l : ℝ) = if l = x then 1 else 0 := by
      intro l
      simp [htdef, Sys.int, Sys.unit, Pi.single_apply]
    simp [e]
  have hswap : ∑ l, q l * ∑ j, S.net.P j l * D j = ∑ j, D j * (q j - c j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : q j - c j = ∑ l, S.net.P j l * q l := by
      have := walkReward_step S v j
      change c j = q j - _ at this
      rw [this]
      ring
    rw [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hRB, hQB]
  have hsplit : ∑ l, q l * ((Sys.num (y l) + (t l : ℝ)) * m + (∑ j, S.net.P j l * D j) - D l)
      = (∑ l, q l * Sys.num (y l)) * m + (∑ l, q l * (t l : ℝ)) * m
        + (∑ l, q l * ∑ j, S.net.P j l * D j) - ∑ l, q l * D l := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hcd : ∑ j, D j * (q j - c j) = (∑ j, q j * D j) - ∑ j, c j * D j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, htx, hswap, hcd]
  ring

end ArwLower
