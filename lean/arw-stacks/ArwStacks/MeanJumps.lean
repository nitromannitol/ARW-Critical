/-
The mean number of jumps under the law conditioned on no cycle.

For a nonnegative source the zero-bit equation is solved by routing along the arrows with positive
index, whose expectation is the Green matrix applied to the source.
-/
import ArwStacks.LeastSolves
import ArwStacks.InverseEquation
import ArwStacks.TerminalLawSourceFree
import ArwStacks.FreshDirections
import ArwStacks.SelectionProb
import ArwStacks.OrdinaryTranslate
import ArwStacks.OrdinaryAction

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal Topology

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

namespace Mean

variable (net : Net V A)

/-- Iterates of the zero-bit equation, starting from nothing. -/
noncomputable def iter (e : Dirs A) (s : V → ℤ) : ℕ → V → ℤ
  | 0 => 0
  | n + 1 => fun j => s j + net.arr e (iter e s n) j

/-- At most `k - 1` jumps at the site `i`. -/
def cap (i : V) (k : ℤ) (x : V → ℤ) : V → ℤ := Function.update x i (min (x i) (k - 1))

noncomputable def iterC (i : V) (k : ℤ) (e : Dirs A) (s : V → ℤ) : ℕ → V → ℤ
  | 0 => 0
  | n + 1 => fun j => s j + net.arr e (cap i k (iterC i k e s n)) j

omit [DecidableEq V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma arr_zero (e : Dirs A) : net.arr e 0 = 0 := by
  funext j
  simp [Net.arr, count]

lemma arr_nonneg (e : Dirs A) {x : V → ℤ} (hx : 0 ≤ x) : 0 ≤ net.arr e x :=
  (arr_zero net e).symm.le.trans (Least.arr_mono net e hx)

lemma iter_mono (e : Dirs A) {s : V → ℤ} (hs : 0 ≤ s) : Monotone (iter net e s) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact fun j => add_nonneg (hs j) (arr_nonneg net e le_rfl j)
  | succ n ih => exact fun j => add_le_add le_rfl (Least.arr_mono net e ih j)

lemma iter_nonneg (e : Dirs A) {s : V → ℤ} (hs : 0 ≤ s) (n : ℕ) : 0 ≤ iter net e s n :=
  iter_mono net e hs (Nat.zero_le n)

omit [Fintype V] in
lemma cap_mono (i : V) (k : ℤ) : Monotone (cap i k) := by
  intro x y h j
  unfold cap
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact min_le_min (h _) le_rfl
  · simp only [Function.update_of_ne hj]
    exact h j

lemma iterC_mono (i : V) {k : ℤ} (hk : 1 ≤ k) (e : Dirs A) {s : V → ℤ} (hs : 0 ≤ s) :
    Monotone (iterC net i k e s) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero =>
    refine fun j => add_nonneg (hs j) (arr_nonneg net e ?_ j)
    intro l
    unfold cap iterC
    by_cases hl : l = i
    · subst hl
      simp only [Function.update_self, Pi.zero_apply]
      exact le_min le_rfl (by omega)
    · simp [Function.update_of_ne hl]
  | succ n ih => exact fun j => add_le_add le_rfl (Least.arr_mono net e (cap_mono i k ih) j)

/-- Capping the site `i` does not change whether it jumps at least `k` times. -/
lemma le_iterC_iff (i : V) {k : ℤ} (hk : 1 ≤ k) (e : Dirs A) {s : V → ℤ} (hs : 0 ≤ s) (n : ℕ) :
    k ≤ iterC net i k e s n i ↔ k ≤ iter net e s n i := by
  have hle : ∀ m, iterC net i k e s m ≤ iter net e s m := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      refine fun j => add_le_add le_rfl (Least.arr_mono net e (fun l => ?_) j)
      refine le_trans ?_ (ih l)
      unfold cap
      by_cases hl : l = i
      · subst hl
        simp
      · simp [Function.update_of_ne hl]
  have heq : ∀ m, iterC net i k e s m i < k → iter net e s m = iterC net i k e s m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro h
      have h1 : iterC net i k e s m i < k :=
        lt_of_le_of_lt (iterC_mono net i hk e hs (Nat.le_succ m) i) h
      have h2 : cap i k (iterC net i k e s m) = iterC net i k e s m := by
        unfold cap
        rw [min_eq_left (by omega), Function.update_eq_self]
      funext j
      simp only [iter, iterC, h2, ih h1]
  refine ⟨fun h => h.trans (hle n i), fun h => ?_⟩
  by_contra hc
  rw [heq n (not_le.1 hc)] at h
  exact hc h

/-- A deterministic bound for the iterates. -/
def bd (s : V → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => (∑ j, s j) + Fintype.card V * bd s n

lemma count_le {α : Type*} (w : ℤ → α) (S : Set α) {ℓ : ℤ} (hℓ : 0 ≤ ℓ) : count w S ℓ ≤ ℓ := by
  unfold count
  rw [Finset.Ioc_eq_empty (a := ℓ) (b := 0) (by omega), Finset.sum_empty, sub_zero]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun x _ => by split_ifs <;> norm_num).trans ?_
  simp [hℓ]

lemma iter_le_bd (e : Dirs A) {s : V → ℤ} (hs : 0 ≤ s) (n : ℕ) (j : V) :
    iter net e s n j ≤ bd s n := by
  induction n generalizing j with
  | zero => exact le_rfl
  | succ n ih =>
    refine add_le_add (Finset.single_le_sum (fun l _ => hs l) (Finset.mem_univ j)) ?_
    refine (Finset.sum_le_sum (g := fun _ => bd s n) fun i _ => ?_).trans ?_
    · exact (count_le _ _ (iter_nonneg net e hs n i)).trans (ih i)
    · simp

/-! ### Measurability -/

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma meas_letter (i : V) (k : ℤ) : Measurable fun e : Dirs A => e i k :=
  (measurable_pi_apply (X := fun _ : ℤ => A i) k).comp
    (measurable_pi_apply (X := fun i => ℤ → A i) i)

omit [DecidableEq V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma meas_arr {m : MeasurableSpace (Dirs A)} (f : Dirs A → V → ℤ) (hf : Measurable[m] f)
    (j : V) (P : V → ℤ → Prop) (hP : ∀ e i, P i (f e i))
    (hc : ∀ i (t : ℤ), P i t → Measurable[m] fun e : Dirs A => count (e i) {a | net.head i a = some j} t) :
    Measurable[m] fun e => net.arr e (f e) j := by
  refine Finset.measurable_sum _ fun i _ => ?_
  refine measurable_to_countable' fun z => ?_
  have h : (fun e : Dirs A => count (e i) {a | net.head i a = some j} (f e i)) ⁻¹' {z}
      = ⋃ t : {t : ℤ // P i t}, ((fun e => f e i) ⁻¹' {t.1})
          ∩ ((fun e : Dirs A => count (e i) {a | net.head i a = some j} t.1) ⁻¹' {z}) := by
    ext e
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · exact fun h => ⟨⟨f e i, hP e i⟩, rfl, h⟩
    · rintro ⟨t, h1, h2⟩
      rw [h1]
      exact h2
  rw [h]
  exact MeasurableSet.iUnion fun t =>
    ((measurable_pi_apply i).comp hf (measurableSet_singleton _)).inter
      (hc i t.1 t.2 (measurableSet_singleton _))

omit [Fintype V] [DecidableEq V] in
lemma meas_count {m : MeasurableSpace (Dirs A)} (i j : V) (t : ℤ)
    (h : ∀ x : ℤ, (x ∈ Finset.Ioc 0 t ∨ x ∈ Finset.Ioc t 0) → Measurable[m] fun e : Dirs A => e i x) :
    Measurable[m] fun e : Dirs A => count (e i) {a | net.head i a = some j} t := by
  have hS : MeasurableSet {a : A i | net.head i a = some j} := MeasurableSet.of_discrete
  unfold count
  refine Measurable.sub (Finset.measurable_sum _ fun x hx => ?_)
    (Finset.measurable_sum _ fun x hx => ?_)
  · exact Measurable.ite (h x (Or.inl hx) hS) measurable_const measurable_const
  · exact Measurable.ite (h x (Or.inr hx) hS) measurable_const measurable_const

lemma meas_iter (s : V → ℤ) (n : ℕ) : Measurable fun e : Dirs A => iter net e s n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine Measurable.of_eval fun j => measurable_const.add ?_
    refine meas_arr net _ ih j (fun _ _ => True) (fun _ _ => trivial) fun i t _ => ?_
    exact meas_count net i j t fun x _ => (measurable_pi_apply x).comp (measurable_pi_apply i)

/-- The capped iterates do not look at the letter with index `k` at the site `i`. -/
lemma meas_iterC (i : V) {k : ℤ} (hk : 1 ≤ k) {s : V → ℤ} (_ : 0 ≤ s) (n : ℕ) :
    Measurable[⨆ q ∈ ({(i, k)}ᶜ : Set (V × ℤ)),
      MeasurableSpace.comap (fun e : Dirs A => e q.1 q.2) inferInstance]
      (fun e : Dirs A => iterC net i k e s n) := by
  set m : MeasurableSpace (Dirs A) := ⨆ q ∈ ({(i, k)}ᶜ : Set (V × ℤ)),
    MeasurableSpace.comap (fun e : Dirs A => e q.1 q.2) inferInstance with hm
  have hcoord : ∀ (h : V) (x : ℤ), (h, x) ≠ (i, k) → Measurable[m] fun e : Dirs A => e h x := by
    intro h x hne
    refine Measurable.of_comap_le ?_
    exact le_iSup₂_of_le (f := fun q (_ : q ∈ ({(i, k)}ᶜ : Set (V × ℤ))) =>
      MeasurableSpace.comap (fun e : Dirs A => e q.1 q.2) inferInstance) (h, x) hne le_rfl
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine Measurable.of_eval fun j => measurable_const.add ?_
    have hc : Measurable[m] fun e : Dirs A => cap i k (iterC net i k e s n) :=
      (measurable_of_countable (cap i k)).comp ih
    refine meas_arr net _ hc j (fun h t => h = i → t ≤ k - 1) ?_ fun h t ht => ?_
    · intro e h hh
      subst hh
      simp [cap]
    · refine meas_count net h j t fun x hx => hcoord h x fun hq => ?_
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      have := ht rfl
      simp only [Finset.mem_Ioc] at hx
      omega

/-! ### Expectations -/

/-- Wald's identity for one letter. -/
lemma law_letter (i j : V) {k : ℤ} (hk : 1 ≤ k) {s : V → ℤ} (hs : 0 ≤ s) (n : ℕ) :
    net.dirLaw.real ({e | k ≤ iter net e s n i} ∩ {e | net.head i (e i k) = some j})
      = net.dirLaw.real {e | k ≤ iter net e s n i} * net.P i j := by
  have hindep : iIndepFun (fun (q : V × ℤ) (d : Dirs A) => d q.1 q.2) net.dirLaw := by
    have h : iIndepFun (fun (q : (_ : V) × ℤ) (d : Dirs A) => d q.1 q.2) net.dirLaw :=
      iIndepFun_uncurry_infinitePi (X := fun _ _ x => x) (fun i _ => (net.p i).toMeasure)
        (fun _ _ => measurable_id)
    exact h.precomp (g := fun q : V × ℤ => (⟨q.1, q.2⟩ : (_ : V) × ℤ))
      (fun a b hab => by
        obtain ⟨h1, h2⟩ := Sigma.mk.inj hab
        exact Prod.ext h1 (eq_of_heq h2))
  have hle : ∀ q : V × ℤ, MeasurableSpace.comap (fun e : Dirs A => e q.1 q.2) inferInstance
      ≤ (inferInstance : MeasurableSpace (Dirs A)) := fun q => (meas_letter q.1 q.2).comap_le
  rw [iIndepFun_iff_iIndep] at hindep
  have h2 := indep_iSup_of_disjoint hle hindep
    (S := ({(i, k)}ᶜ : Set (V × ℤ))) (T := {(i, k)}) disjoint_compl_left
  have hE : {e : Dirs A | k ≤ iter net e s n i} = {e | k ≤ iterC net i k e s n i} := by
    ext e
    exact (le_iterC_iff net i hk e hs n).symm
  have h3 := (Indep_iff _ _ _).1 h2 {e : Dirs A | k ≤ iterC net i k e s n i}
    {e : Dirs A | net.head i (e i k) = some j}
    ((measurable_pi_apply i).comp (meas_iterC net i hk hs n) (MeasurableSet.of_discrete
      (s := {t : ℤ | k ≤ t})))
    (by
      refine le_iSup₂_of_le (f := fun q (_ : q ∈ ({(i, k)} : Set (V × ℤ))) =>
        MeasurableSpace.comap (fun e : Dirs A => e q.1 q.2) inferInstance) (i, k) rfl le_rfl _ ?_
      exact ⟨{a : A i | net.head i a = some j}, MeasurableSet.of_discrete, rfl⟩)
  have h4 : net.dirLaw {e : Dirs A | net.head i (e i k) = some j}
      = (net.p i).toMeasure {a | net.head i a = some j} := by
    have hmp : MeasurePreserving (fun e : Dirs A => e i k) net.dirLaw (net.p i).toMeasure :=
      (measurePreserving_eval_infinitePi (fun _ : ℤ => (net.p i).toMeasure) k).comp
        (measurePreserving_eval_infinitePi
          (fun i => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure) i)
    exact hmp.measure_preimage (MeasurableSet.of_discrete (s := {a : A i | net.head i a = some j})).nullMeasurableSet
  have h5 : ((net.p i).toMeasure {a | net.head i a = some j}).toReal = net.P i j := by
    rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
    · simp only [Net.P, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : net.head i a = some j <;> simp [h]
    · intro a _
      by_cases h : net.head i a = some j <;> simp [h, PMF.apply_ne_top]
  rw [hE, measureReal_def, measureReal_def, h3, ENNReal.toReal_mul, h4, h5]

lemma sum_Ioc_ite {x M : ℤ} (_ : 0 ≤ x) (hxM : x ≤ M) (p : ℤ → Prop) [DecidablePred p] :
    ∑ k ∈ Finset.Ioc 0 M, (if k ≤ x ∧ p k then (1 : ℝ) else 0)
      = ∑ k ∈ Finset.Ioc 0 x, if p k then 1 else 0 := by
  simp only [ite_and]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  omega

lemma int_iter_succ {s : V → ℤ} (hs : 0 ≤ s) (n : ℕ) (j : V) :
    ∫ e, (iter net e s (n + 1) j : ℝ) ∂net.dirLaw
      = s j + ∑ i, net.P i j * ∫ e, (iter net e s n i : ℝ) ∂net.dirLaw := by
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  set M := bd s n with hM
  have hxm : ∀ i, Measurable fun e : Dirs A => iter net e s n i := fun i =>
    (measurable_pi_apply i).comp (meas_iter net s n)
  have hEm : ∀ (i : V) (k : ℤ), MeasurableSet {e : Dirs A | k ≤ iter net e s n i} := fun i k =>
    hxm i (MeasurableSet.of_discrete (s := {t : ℤ | k ≤ t}))
  have hHm : ∀ (i : V) (k : ℤ), MeasurableSet {e : Dirs A | net.head i (e i k) = some j} :=
    fun i k => meas_letter i k (MeasurableSet.of_discrete (s := {a : A i | net.head i a = some j}))
  have hint : ∀ t : Set (Dirs A), MeasurableSet t →
      Integrable (t.indicator fun _ => (1 : ℝ)) net.dirLaw := fun t ht =>
    (integrable_const 1).indicator ht
  have hb : ∀ (e : Dirs A) i, 0 ≤ iter net e s n i ∧ iter net e s n i ≤ M := fun e i =>
    ⟨iter_nonneg net e hs n i, iter_le_bd net e hs n i⟩
  have hx : ∀ i, (fun e : Dirs A => (iter net e s n i : ℝ)) = fun e => ∑ k ∈ Finset.Ioc 0 M,
      {e : Dirs A | k ≤ iter net e s n i}.indicator (fun _ => (1 : ℝ)) e := by
    intro i
    funext e
    have h := sum_Ioc_ite (hb e i).1 (hb e i).2 (fun _ => True)
    simp only [and_true, ite_true, Finset.sum_const, Int.card_Ioc, sub_zero, nsmul_eq_mul,
      mul_one] at h
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [h]
    exact_mod_cast (Int.toNat_of_nonneg (hb e i).1).symm
  have hc : ∀ i, (fun e : Dirs A => (count (e i) {a | net.head i a = some j} (iter net e s n i) : ℝ))
      = fun e => ∑ k ∈ Finset.Ioc 0 M, ({e : Dirs A | k ≤ iter net e s n i}
          ∩ {e | net.head i (e i k) = some j}).indicator (fun _ => (1 : ℝ)) e := by
    intro i
    funext e
    have h := sum_Ioc_ite (hb e i).1 (hb e i).2 (fun k => net.head i (e i k) = some j)
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [h]
    unfold count
    rw [Finset.Ioc_eq_empty (a := iter net e s n i) (b := 0) (by have := (hb e i).1; omega),
      Finset.sum_empty, sub_zero]
    push_cast
    rfl
  have hci : ∀ i, Integrable
      (fun e : Dirs A => (count (e i) {a | net.head i a = some j} (iter net e s n i) : ℝ))
      net.dirLaw := by
    intro i
    rw [hc i]
    exact integrable_finsetSum _ fun k _ => hint _ ((hEm i k).inter (hHm i k))
  have hcv : ∀ i, ∫ e, (count (e i) {a | net.head i a = some j} (iter net e s n i) : ℝ) ∂net.dirLaw
      = net.P i j * ∫ e, (iter net e s n i : ℝ) ∂net.dirLaw := by
    intro i
    rw [hc i, hx i, integral_finsetSum _ fun k _ => hint _ ((hEm i k).inter (hHm i k)),
      integral_finsetSum _ fun k _ => hint _ (hEm i k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_indicator_const _ ((hEm i k).inter (hHm i k)),
      integral_indicator_const _ (hEm i k), smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_comm]
    exact law_letter net i j (by have := (Finset.mem_Ioc.1 hk).1; omega) hs n
  have h : (fun e : Dirs A => (iter net e s (n + 1) j : ℝ)) = fun e => (s j : ℝ)
      + ∑ i, (count (e i) {a | net.head i a = some j} (iter net e s n i) : ℝ) := by
    funext e
    simp only [iter, Net.arr]
    push_cast
    rfl
  rw [h, integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hci i),
    integral_finsetSum _ fun i _ => hci i, integral_const, probReal_univ, one_smul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => hcv i)

lemma int_iter {s : V → ℤ} (hs : 0 ≤ s) (n : ℕ) (j : V) :
    ∫ e, (iter net e s n j : ℝ) ∂net.dirLaw
      = ∑ m ∈ Finset.range n, ∑ i, (net.P ^ m) i j * s i := by
  have h : ∀ n, (fun j => ∫ e, (iter net e s n j : ℝ) ∂net.dirLaw)
      = ∑ m ∈ Finset.range n, (fun i => (s i : ℝ)) ᵥ* net.P ^ m := by
    intro n
    induction n with
    | zero =>
      funext j
      simp [iter]
    | succ n ih =>
      funext j
      rw [int_iter_succ net hs n j, Finset.sum_range_succ']
      have h1 : ∑ m ∈ Finset.range n, (fun i => (s i : ℝ)) ᵥ* net.P ^ (m + 1)
          = (∑ m ∈ Finset.range n, (fun i => (s i : ℝ)) ᵥ* net.P ^ m) ᵥ* net.P := by
        rw [Matrix.sum_vecMul]
        exact Finset.sum_congr rfl fun m _ => by rw [pow_succ, Matrix.vecMul_vecMul]
      rw [h1, ← ih, pow_zero, Matrix.vecMul_one, Pi.add_apply, add_comm]
      simp only [Matrix.vecMul, dotProduct, mul_comm]
  rw [congrFun (h n) j, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.vecMul, dotProduct, mul_comm]

lemma tendsto_int_iter (htr : net.Transient) {s : V → ℤ} (hs : 0 ≤ s) (j : V) :
    Tendsto (fun n => ∫ e, (iter net e s n j : ℝ) ∂net.dirLaw) atTop
      (𝓝 (∑ i, net.green i j * s i)) := by
  have hinv : (1 - net.P) * net.green = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (Stops.det_ne_zero net htr))
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, net.P ^ k = (1 - net.P ^ n) * net.green := by
    intro n
    rw [← geom_sum_mul_neg, Matrix.mul_assoc, hinv, Matrix.mul_one]
  have hlim : ∀ i, Tendsto (fun n : ℕ => ((1 - net.P ^ n) * net.green) i j) atTop
      (𝓝 (net.green i j)) := by
    intro i
    have hc : Continuous fun M : Matrix V V ℝ => ((1 - M) * net.green) i j :=
      ((continuous_const.sub continuous_id).matrix_mul continuous_const).matrix_elem i j
    have := (hc.tendsto 0).comp htr
    simpa [Function.comp_def] using this
  have h : (fun n => ∫ e, (iter net e s n j : ℝ) ∂net.dirLaw)
      = fun n : ℕ => ∑ i, ((1 - net.P ^ n) * net.green) i j * (s i : ℝ) := by
    funext n
    rw [int_iter net hs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsum, Matrix.sum_apply, Finset.sum_mul]
  rw [h]
  exact tendsto_finsetSum _ fun i _ => (hlim i).mul_const _

/-- The iterates reach every nonnegative least solution. -/
lemma eventually_iter_eq (e : Dirs A) {s q : V → ℤ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hl : IsLeast {x | net.Super0 e s x} q) : ∀ᶠ n in atTop, iter net e s n = q := by
  have hle : ∀ n, iter net e s n ≤ q := by
    intro n
    induction n with
    | zero => exact hq
    | succ n ih => exact fun j => (add_le_add le_rfl (Least.arr_mono net e ih j)).trans (hl.1 j)
  have hstab : ∀ j, ∃ N, ∀ n, N ≤ n → iter net e s n j = iter net e s N j := by
    intro j
    have hfin : (Set.range fun n => iter net e s n j).Finite := by
      refine (Set.finite_Icc 0 (q j)).subset ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨iter_nonneg net e hs n j, hle n j⟩
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := Set.exists_max_image _ id hfin (Set.range_nonempty _)
    exact ⟨N, fun n hn => le_antisymm (hN _ ⟨n, rfl⟩) (iter_mono net e hs hn j)⟩
  choose N hN using hstab
  set M := Finset.univ.sup N with hM
  have hNM : ∀ j, N j ≤ M := fun j => Finset.le_sup (Finset.mem_univ j)
  have hfix : iter net e s (M + 1) = iter net e s M := by
    funext j
    rw [hN j (M + 1) ((hNM j).trans (Nat.le_succ M)), hN j M (hNM j)]
  have hsuper : net.Super0 e s (iter net e s M) := fun j => (congrFun hfix j).le
  have heq : iter net e s M = q := le_antisymm (hle M) (hl.2 hsuper)
  filter_upwards [eventually_ge_atTop M] with n hn
  exact le_antisymm (hle n) (heq ▸ iter_mono net e hs hn)

/-- The expectation of a least solution whose source is independent of the positive directions. -/
lemma integral_sol {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (htr : net.Transient) (μ : Measure (Env A)) [IsProbabilityMeasure μ]
    (src : S → V → ℤ) (hsrc : ∀ τ, 0 ≤ src τ) (σ : Env A → S) (q : Env A → V → ℤ)
    (hσ : Measurable σ)
    (hind : IndepFun (fun (ω : Env A) i (k : ℕ) => ω.1 i (k + 1)) σ μ)
    (hmap : Measure.map (fun (ω : Env A) i (k : ℕ) => ω.1 i (k + 1)) μ
      = Measure.map (fun (e : Dirs A) i (k : ℕ) => e i (k + 1)) net.dirLaw)
    (hq : ∀ᵐ ω ∂μ, 0 ≤ q ω ∧
      IsLeast {x | net.Super0 ω.1 (src (σ ω)) x} (q ω)) (i : V) :
    Integrable (fun ω => (q ω i : ℝ)) μ ∧
      ∫ ω, (q ω i : ℝ) ∂μ = ∑ τ, μ.real {ω | σ ω = τ} * ∑ j, net.green j i * src τ j := by
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  -- the iterates as functions of the positive directions alone
  let fill : (∀ i, ℕ → A i) → Dirs A := fun f i x =>
    f i (x - 1).toNat
  let fut : Env A → ∀ i, ℕ → A i := fun ω i k => ω.1 i (k + 1)
  let futd : Dirs A → ∀ i, ℕ → A i := fun e i k => e i (k + 1)
  have hfut : Measurable fut := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  have hfutd : Measurable futd := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hfill : Measurable fill := Measurable.of_eval fun i => Measurable.of_eval fun x =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hcount : ∀ (e e' : Dirs A), (∀ i (x : ℤ), 1 ≤ x → e i x = e' i x) → ∀ s : V → ℤ, 0 ≤ s →
      ∀ n, iter net e s n = iter net e' s n := by
    intro e e' h s hs n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext j
      simp only [iter, Net.arr, ← ih]
      refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
      have h0 : 0 ≤ iter net e s n l := iter_nonneg net e hs n l
      unfold count
      rw [Finset.Ioc_eq_empty (a := iter net e s n l) (b := 0) (by omega), Finset.sum_empty,
        Finset.sum_empty]
      refine congrArg (· - 0) (Finset.sum_congr rfl fun x hx => ?_)
      rw [h l x (by have := (Finset.mem_Ioc.1 hx).1; omega)]
  have hfe : ∀ (e : Dirs A) (s : V → ℤ), 0 ≤ s → ∀ n, iter net (fill (futd e)) s n = iter net e s n := by
    intro e s hs n
    refine hcount _ _ (fun l x hx => ?_) s hs n
    have h : (((x - 1).toNat : ℕ) : ℤ) + 1 = x := by omega
    simp only [fill, futd, h]
  let F : S → ℕ → (∀ i, ℕ → A i) → ℝ := fun τ n f => (iter net (fill f) (src τ) n i : ℝ)
  have hF : ∀ τ n, Measurable (F τ n) := fun τ n =>
    (measurable_of_countable (fun t : ℤ => (t : ℝ))).comp
      ((measurable_pi_apply i).comp ((meas_iter net (src τ) n).comp hfill))
  have hFb : ∀ τ n f, ‖F τ n f‖ ≤ (bd (src τ) n : ℝ) := by
    intro τ n f
    have h0 : 0 ≤ iter net (fill f) (src τ) n i := iter_nonneg net _ (hsrc τ) n i
    have h1 : iter net (fill f) (src τ) n i ≤ bd (src τ) n := iter_le_bd net _ (hsrc τ) n i
    simp only [F]
    rw [Real.norm_of_nonneg (by exact_mod_cast h0)]
    exact_mod_cast h1
  have hFi : ∀ τ n, Integrable (fun ω => F τ n (fut ω)) μ := fun τ n =>
    Integrable.of_bound ((hF τ n).comp hfut).aestronglyMeasurable _
      (ae_of_all _ fun ω => hFb τ n _)
  have hSm : ∀ τ, MeasurableSet {ω | σ ω = τ} := fun τ => hσ (measurableSet_singleton τ)
  have hsplit : ∀ (G : S → Env A → ℝ), (fun ω => G (σ ω) ω)
      = fun ω => ∑ τ, {ω | σ ω = τ}.indicator (G τ) ω := by
    intro G
    funext ω
    rw [Finset.sum_eq_single (σ ω)]
    · rw [Set.indicator_of_mem (show ω ∈ {x | σ x = σ ω} from rfl)]
    · exact fun τ _ h => Set.indicator_of_notMem (fun h' => h h'.symm) _
    · exact fun h => absurd (Finset.mem_univ _) h
  -- the integral of one iterate
  have hn : ∀ n, Integrable (fun ω => F (σ ω) n (fut ω)) μ ∧
      ∫ ω, F (σ ω) n (fut ω) ∂μ
        = ∑ τ, μ.real {ω | σ ω = τ} * ∫ e, (iter net e (src τ) n i : ℝ) ∂net.dirLaw := by
    intro n
    rw [hsplit fun τ ω => F τ n (fut ω)]
    refine ⟨integrable_finsetSum _ fun τ _ => (hFi τ n).indicator (hSm τ), ?_⟩
    rw [integral_finsetSum _ fun τ _ => (hFi τ n).indicator (hSm τ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h1 : {ω | σ ω = τ}.indicator (fun ω => F τ n (fut ω))
        = fun ω => F τ n (fut ω) * ({τ} : Set S).indicator (fun _ => (1 : ℝ)) (σ ω) := by
      funext ω
      by_cases h : σ ω = τ <;> simp [h]
    have h2 : IndepFun (fun ω => F τ n (fut ω))
        (fun ω => ({τ} : Set S).indicator (fun _ => (1 : ℝ)) (σ ω)) μ :=
      hind.comp (hF τ n) (measurable_of_finite (({τ} : Set S).indicator fun _ => (1 : ℝ)))
    have h3 : (fun ω => ({τ} : Set S).indicator (fun _ => (1 : ℝ)) (σ ω))
        = {ω | σ ω = τ}.indicator fun _ => (1 : ℝ) := by
      funext ω
      by_cases h : σ ω = τ <;> simp [h]
    have h4 : ∫ ω, F τ n (fut ω) ∂μ = ∫ e, (iter net e (src τ) n i : ℝ) ∂net.dirLaw := by
      rw [← integral_map hfut.aemeasurable (hF τ n).aestronglyMeasurable, hmap,
        integral_map hfutd.aemeasurable (hF τ n).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun e => ?_)
      simp only [F, hfe e (src τ) (hsrc τ) n]
    rw [h1, h2.integral_fun_mul_eq_mul_integral (hFi τ n).aestronglyMeasurable
      (by rw [h3]; exact ((integrable_const 1).indicator (hSm τ)).aestronglyMeasurable), h3,
      integral_indicator_const _ (hSm τ), smul_eq_mul, mul_one, h4, mul_comm]
  -- the limit
  have hev : ∀ᵐ ω ∂μ, (∀ᶠ n in atTop, F (σ ω) n (fut ω) = (q ω i : ℝ)) ∧
      ∀ n, F (σ ω) n (fut ω) ≤ (q ω i : ℝ) := by
    filter_upwards [hq] with ω h
    have he : ∀ n, F (σ ω) n (fut ω) = (iter net ω.1 (src (σ ω)) n i : ℝ) := by
      intro n
      simp only [F]
      exact congrArg (fun x : V → ℤ => (x i : ℝ)) (hfe ω.1 (src (σ ω)) (hsrc _) n)
    have hE := eventually_iter_eq net ω.1 (hsrc (σ ω)) h.1 h.2
    refine ⟨hE.mono fun n hn => by rw [he, hn], fun n => ?_⟩
    rw [he]
    obtain ⟨m, hm, hnm⟩ := (hE.and (eventually_ge_atTop n)).exists
    have h1 : iter net ω.1 (src (σ ω)) n i ≤ q ω i :=
      (iter_mono net ω.1 (hsrc (σ ω)) hnm i).trans_eq (congrFun hm i)
    exact_mod_cast h1
  have hmono : ∀ᵐ ω ∂μ, Monotone fun n => F (σ ω) n (fut ω) := ae_of_all _ fun ω a b hab => by
    have h1 : iter net (fill (fut ω)) (src (σ ω)) a i ≤ iter net (fill (fut ω)) (src (σ ω)) b i :=
      iter_mono net _ (hsrc _) hab i
    change F (σ ω) a (fut ω) ≤ F (σ ω) b (fut ω)
    simp only [F]
    exact_mod_cast h1
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => F (σ ω) n (fut ω)) atTop (𝓝 (q ω i : ℝ)) := by
    filter_upwards [hev] with ω h
    exact tendsto_const_nhds.congr' (h.1.mono fun n hn => hn.symm)
  have hL : Tendsto (fun n => ∫ ω, F (σ ω) n (fut ω) ∂μ) atTop
      (𝓝 (∑ τ, μ.real {ω | σ ω = τ} * ∑ j, net.green j i * src τ j)) := by
    simp only [fun n => (hn n).2]
    exact tendsto_finsetSum _ fun τ _ => (tendsto_int_iter net htr (hsrc τ) i).const_mul _
  have hqm : AEStronglyMeasurable (fun ω => (q ω i : ℝ)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hn n).1.aestronglyMeasurable) hlim
  have hqi : Integrable (fun ω => (q ω i : ℝ)) μ := by
    refine ⟨hqm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    swap
    · filter_upwards [hq] with ω h
      have h1 : 0 ≤ q ω i := h.1 i
      change (0 : ℝ) ≤ (q ω i : ℝ)
      exact_mod_cast h1
    have hmct : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (F (σ ω) n (fut ω)) ∂μ) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (q ω i : ℝ) ∂μ)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun n => (hn n).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal) ?_ ?_
      · filter_upwards [hmono] with ω h a b hab
        exact ENNReal.ofReal_le_ofReal (h hab)
      · filter_upwards [hlim] with ω h
        exact ENNReal.tendsto_ofReal h
    have h2 : ∀ n, ∫⁻ ω, ENNReal.ofReal (F (σ ω) n (fut ω)) ∂μ
        = ENNReal.ofReal (∫ ω, F (σ ω) n (fut ω) ∂μ) := fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hn n).1 (ae_of_all _ fun ω => by
        have h1 : 0 ≤ iter net (fill (fut ω)) (src (σ ω)) n i := iter_nonneg net _ (hsrc _) n i
        change (0 : ℝ) ≤ F (σ ω) n (fut ω)
        simp only [F]
        exact_mod_cast h1)).symm
    simp only [h2] at hmct
    rw [tendsto_nhds_unique hmct (ENNReal.tendsto_ofReal hL)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hqi, ?_⟩
  have h1 := integral_tendsto_of_tendsto_of_monotone (fun n => (hn n).1) hqi hmono hlim
  exact tendsto_nhds_unique h1 hL

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
/-- The mean over the values of a vector of bits, one bit at a time. -/
lemma sum_bits (μ : Measure (Env A)) [IsProbabilityMeasure μ] (σ : Env A → V → Bool)
    (hσ : Measurable σ) (j : V) :
    ∑ τ : V → Bool, μ.real {ω | σ ω = τ} * ((if τ j then 1 else 0 : ℤ) : ℝ)
      = μ.real {ω | σ ω j = true} := by
  have hm : ∀ x : V → Bool, MeasurableSet {ω | σ ω = x} := fun x =>
    hσ (measurableSet_singleton x)
  have h := sum_measureReal_preimage_singleton (μ := μ) (f := σ)
    (Finset.univ.filter fun τ : V → Bool => τ j = true) (fun τ _ => hm τ)
  have h' : σ ⁻¹' (Finset.univ.filter fun τ : V → Bool => τ j = true : Set (V → Bool))
      = {ω | σ ω j = true} := by
    ext ω
    simp
  rw [h', Finset.sum_filter] at h
  rw [← h]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hτ : τ j = true <;> simp [hτ, Set.preimage]

end Mean

open Mean in
theorem MeanJumps_holds {net : Net V A} {ν : Measure (Bits V)} : MeanJumps net ν := by
  intro hstat htr t i
  have := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law ν) := by unfold Net.law; infer_instance
  have hmeas : AllMeasurable net := AllMeasurable_holds net
  obtain ⟨hFm, hGm, hzm, -, hqm, -⟩ := id hmeas
  have hsel : SelectionProb net ν := SelectionProb_holds
  obtain ⟨hdet, hFv⟩ := hsel hstat htr
  have hF0 : net.law ν net.Fev ≠ 0 := by
    rw [hFv.1]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have hPhi := Bij.measure_inter_preimage_Phi (net := net) (ν := ν) CountCocycle_holds
    (ShiftsPreserve_holds (net := net) (ν := ν)) hmeas hstat htr 0
  have hFG : net.law ν net.Fev = net.law ν net.Gev := hFv.1.trans hFv.2.symm
  have hG0 : net.law ν net.Gev ≠ 0 := hFG ▸ hF0
  have hPF : IsProbabilityMeasure (net.lawF ν) := cond_isProbabilityMeasure hF0
  have hPG : IsProbabilityMeasure (net.lawG ν) := cond_isProbabilityMeasure hG0
  have hmap : Measure.map (net.Phi 0) (net.lawF ν) = net.lawG ν := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply hPhi.1 hB]
    unfold Net.lawF Net.lawG
    rw [cond_apply hFm, cond_apply hGm, hPhi.2 B hB, hFG]
  have hfresh := FreshDirections_holds (net := net) (ν := ν) hsel hmeas hstat htr
  have hdir : Measure.map (fun (ω : Env A) i (k : ℕ) => ω.1 i (k + 1)) (net.law ν)
      = Measure.map (fun (e : Dirs A) i (k : ℕ) => e i (k + 1)) net.dirLaw := by
    have hfutd : Measurable fun (e : Dirs A) i (k : ℕ) => e i (k + 1) :=
      Measurable.of_eval fun i => Measurable.of_eval fun k =>
        (measurable_pi_apply _).comp (measurable_pi_apply i)
    have h : (fun (ω : Env A) i (k : ℕ) => ω.1 i (k + 1))
        = (fun (e : Dirs A) i (k : ℕ) => e i (k + 1)) ∘ Prod.fst := rfl
    rw [h, ← Measure.map_map hfutd measurable_fst]
    unfold Net.law
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  -- the jumps at source zero
  have hinv := InverseEquation_holds (net := net) (ν := ν) hstat htr
  have hyneg : ∀ᵐ ω ∂net.lawF ν, ∀ j, net.ysol ω 0 j ≤ 0 := by
    have hex : ∀ᵐ ω ∂net.lawF ν, ∃ z, IsLeast {z | net.Super ω 0 z} z := by
      refine (cond_absolutelyContinuous).ae_le ?_
      filter_upwards [LeastExists_holds net ν hstat htr] with ω h
      exact (h 0).1
    filter_upwards [hex] with ω ⟨z, hz⟩ j
    have hsup : net.Super ω 0 0 := by
      intro l
      have h : dep ω.2 0 ≤ 0 := fun m => by
        simp only [dep, bit, Pi.sub_apply, Pi.zero_apply]
        split_ifs <;> norm_num
      have := (Least.arr_mono net ω.1 h l).trans_eq (congrFun (arr_zero net ω.1) l)
      simpa using this
    have hz0 : net.zsol ω 0 = z := by
      have hex' : ∃ x, IsLeast {x | net.Super ω 0 x} x := ⟨z, hz⟩
      unfold Net.zsol least
      rw [dite_eq_left hex']
      exact hex'.choose_spec.unique hz
    have h1 : z j ≤ 0 := hz.2 hsup j
    simp only [Net.ysol, hz0, dep, bit, Pi.sub_apply]
    split_ifs <;> omega
  let H : Env A → V → ℤ := fun ω => net.qsol ω.1 (fun j => if ω.2 j 0 then 1 else 0)
  have hHm : Measurable H := by
    have h1 : Measurable fun p : (V → ℤ) × Env A => net.qsol p.2.1 p.1 :=
      measurable_from_prod_countable_right fun s => (hqm s).comp measurable_fst
    have h2 : Measurable fun ω : Env A => fun j => if ω.2 j 0 then (1 : ℤ) else 0 := by
      refine Measurable.of_eval fun j => ?_
      exact (measurable_of_finite fun b : Bool => if b then (1 : ℤ) else 0).comp
        ((measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply j).comp measurable_snd))
    exact h1.comp (h2.prodMk measurable_id)
  have hbit : ∀ ω : Env A, (fun j => if (net.Phi 0 ω).2 j 0 then (1 : ℤ) else 0)
      = bit ω.2 (net.zsol ω 0) - 0 := by
    intro ω
    funext j
    simp [Net.Phi, shift, shiftBits, bit]
  have hHF : ∀ᵐ ω ∂net.lawF ν, H (net.Phi 0 ω) = -(net.ysol ω 0) ∧
      0 ≤ -(net.ysol ω 0) ∧ IsLeast {x | net.Super0 (net.Phi 0 ω).1
        (fun j => if (net.Phi 0 ω).2 j 0 then 1 else 0) x} (-(net.ysol ω 0)) := by
    filter_upwards [hinv, hyneg] with ω h hneg
    have hl := h 0
    rw [← hbit ω] at hl
    refine ⟨Ord.qsol_eq net hl, fun j => ?_, hl⟩
    simp only [Pi.zero_apply, Pi.neg_apply]
    have := hneg j
    omega
  have hHG : ∀ᵐ ω ∂net.lawG ν, 0 ≤ H ω ∧
      IsLeast {x | net.Super0 ω.1 (fun j => if ω.2 j 0 then 1 else 0) x} (H ω) := by
    have h1 : ∀ᵐ ω ∂net.lawG ν,
        ∃ q, IsLeast {x | net.Super0 ω.1 (fun j => if ω.2 j 0 then 1 else 0) x} q := by
      refine cond_absolutelyContinuous.ae_le ?_
      filter_upwards [LeastExists_holds net ν hstat htr] with ω h
      exact (h _).2.1
    have h2 : ∀ᵐ ω ∂net.lawG ν, 0 ≤ H ω := by
      rw [← hmap]
      refine (ae_map_iff hPhi.1.aemeasurable
        (hHm (MeasurableSet.of_discrete (s := {x : V → ℤ | 0 ≤ x})))).2 ?_
      filter_upwards [hHF] with ω h
      rw [h.1]
      exact h.2.1
    filter_upwards [h1, h2] with ω ⟨q, hq⟩ h
    have hH : H ω = q := Ord.qsol_eq net hq
    exact ⟨h, by rwa [hH]⟩
  have hind : IndepFun (fun (ω : Env A) i (k : ℕ) => ω.1 i (k + 1)) (fun ω j => ω.2 j 0)
      (net.lawG ν) := by
    have h := (hfresh net.Gev (by simp)).1
    have hg : Measurable fun p : (∀ i, ℕ → A i) × Bits V => fun j => p.2 j 0 :=
      Measurable.of_eval fun j => (measurable_pi_apply (0 : ℤ)).comp
        ((measurable_pi_apply j).comp measurable_snd)
    exact h.comp measurable_id hg
  have hσm : Measurable fun (ω : Env A) j => ω.2 j 0 :=
    Measurable.of_eval fun j => (measurable_pi_apply (0 : ℤ)).comp
      ((measurable_pi_apply j).comp measurable_snd)
  have hG : ∀ i, Integrable (fun ω => (H ω i : ℝ)) (net.lawG ν) ∧
      ∫ ω, (H ω i : ℝ) ∂net.lawG ν
        = ∑ j, net.green j i * (net.lawG ν).real {ω | ω.2 j 0 = true} := by
    intro i
    have h := integral_sol net htr (net.lawG ν) (fun (τ : V → Bool) j => if τ j then 1 else 0)
      (fun τ j => by
        simp only [Pi.zero_apply]
        split_ifs <;> norm_num)
      (fun ω j => ω.2 j 0) H hσm hind (((hfresh net.Gev (by simp)).2).trans hdir) hHG i
    refine ⟨h.1, h.2.trans ?_⟩
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sum_bits (net.lawG ν) (fun ω j => ω.2 j 0) hσm j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  have hstatj : ∀ j, (net.lawG ν).real {ω | ω.2 j 0 = true}
      = (net.stat ν {x | x j = true}).toReal := by
    intro j
    have hbm : MeasurableSet {ω : Env A | ω.2 j 0 = true} :=
      ((measurable_pi_apply j).comp hσm) (measurableSet_singleton true)
    have hem : Measurable fun ω => net.eta ω 0 := by
      have h : Measurable fun p : (V → ℤ) × Env A => fun l => p.2.2 l (p.1 l) := by
        refine measurable_from_prod_countable_right fun z => Measurable.of_eval fun l => ?_
        exact (measurable_pi_apply (z l)).comp ((measurable_pi_apply l).comp measurable_snd)
      exact h.comp ((hzm 0).prodMk measurable_id)
    have h1 : Measure.map (fun ω => net.eta ω 0) (net.lawF ν) = net.stat ν :=
      TerminalLawSourceFree_holds (net := net) (ν := ν) (ShiftBijection_holds (net := net) (ν := ν) CountCocycle_holds
        (ShiftsPreserve_holds (net := net) (ν := ν)) hmeas) hmeas hstat htr 0
    have h2 : net.Phi 0 ⁻¹' {ω : Env A | ω.2 j 0 = true}
        = (fun ω => net.eta ω 0) ⁻¹' {x | x j = true} := by
      ext ω
      simp [Net.Phi, Net.eta, shift, shiftBits]
    rw [measureReal_def, ← hmap, Measure.map_apply hPhi.1 hbm, h2, ← h1,
      Measure.map_apply hem (MeasurableSet.of_discrete)]
  have h0 : ∀ i, Integrable (fun ω => (net.ysol ω 0 i : ℝ)) (net.lawF ν) ∧
      ∫ ω, (net.ysol ω 0 i : ℝ) ∂net.lawF ν
        = -∑ j, net.green j i * (net.stat ν {x | x j = true}).toReal := by
    intro i
    have hcm : Measurable fun x : V → ℤ => (x i : ℝ) := measurable_of_countable _
    have hae : (fun ω => (net.ysol ω 0 i : ℝ)) =ᵐ[net.lawF ν]
        fun ω => -(H (net.Phi 0 ω) i : ℝ) := by
      filter_upwards [hHF] with ω h
      rw [h.1]
      simp
    have hHi : Integrable (fun ω => (H (net.Phi 0 ω) i : ℝ)) (net.lawF ν) := by
      have h := (hG i).1
      rw [← hmap] at h
      exact h.comp_measurable hPhi.1
    refine ⟨hHi.neg.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_neg]
    have h1 : ∫ ω, (H (net.Phi 0 ω) i : ℝ) ∂net.lawF ν = ∫ ω, (H ω i : ℝ) ∂net.lawG ν := by
      rw [← hmap, integral_map (f := fun ω => (H ω i : ℝ)) hPhi.1.aemeasurable
        (hcm.comp hHm).aestronglyMeasurable]
    rw [h1, (hG i).2]
    simp only [hstatj]
  -- adding ordinary particles
  have hstep : ∀ (s v : V → ℤ), 0 ≤ v →
      (Integrable (fun ω => (net.ysol ω (s + v) i : ℝ)) (net.lawF ν)
        ↔ Integrable (fun ω => (net.ysol ω s i : ℝ)) (net.lawF ν)) ∧
      (Integrable (fun ω => (net.ysol ω s i : ℝ)) (net.lawF ν) →
        ∫ ω, (net.ysol ω (s + v) i : ℝ) ∂net.lawF ν
          = ∑ j, net.green j i * (v j : ℝ) + ∫ ω, (net.ysol ω s i : ℝ) ∂net.lawF ν) := by
    intro s v hv
    have hex : ∀ᵐ ω ∂net.law ν, ∀ t : V → ℤ, (∃ z, IsLeast {z | net.Super ω t z} z) ∧
        (∃ q, IsLeast {q | net.Super0 ω.1 t q} q) := by
      filter_upwards [LeastExists_holds net ν hstat htr] with ω h t
      exact ⟨(h t).1, (h t).2.1⟩
    have hexF : ∀ᵐ ω ∂net.lawF ν, ∀ t : V → ℤ, (∃ z, IsLeast {z | net.Super ω t z} z) ∧
        (∃ q, IsLeast {q | net.Super0 ω.1 t q} q) := cond_absolutelyContinuous.ae_le hex
    have hact := OrdinaryAction_holds (net := net) (ν := ν) hstat htr v
    set R : Env A → Env A := fun ω => shift (net.qsol ω.1 v) (net.qsol ω.1 v) ω with hRdef
    have hR : Measurable R := by
      have h1 : Measurable fun p : (V → ℤ) × Env A => shift p.1 p.1 p.2 :=
        measurable_from_prod_countable_right fun q =>
          ((ShiftsPreserve_holds net ν hstat).1 q q).measurable
      exact h1.comp (((hqm v).comp measurable_fst).prodMk measurable_id)
    have hRp : MeasurePreserving R (net.lawF ν) (net.lawF ν) := ⟨hR, hact⟩
    have hRex : ∀ᵐ ω ∂net.lawF ν, ∃ z, IsLeast {z | net.Super (R ω) s z} z := by
      have h : ∀ᵐ ω ∂net.lawF ν, ∀ t : V → ℤ, (∃ z, IsLeast {z | net.Super ω t z} z) ∧
          (∃ q, IsLeast {q | net.Super0 ω.1 t q} q) := hexF
      filter_upwards [hRp.quasiMeasurePreserving.ae h] with ω hω
      exact (hω s).1
    have ha : ∀ᵐ ω ∂net.lawF ν, 0 ≤ net.qsol ω.1 v ∧
        IsLeast {x | net.Super0 ω.1 v x} (net.qsol ω.1 v) := by
      filter_upwards [hexF, ae_cond_mem hFm] with ω h hF
      obtain ⟨q, hq⟩ := (h v).2
      have hq' := Ord.qsol_eq net hq
      rw [hq']
      refine ⟨?_, hq⟩
      have h00 : IsLeast {x | net.Super0 ω.1 0 x} 0 := by
        refine (ZeroBitTest_holds net ω.1 0 0 fun j => ?_).2 hF
        rw [arr_zero]
        simp
      refine h00.2 fun j => ?_
      have h1 := hq.1 j
      have h2 := hv j
      simp only [Pi.zero_apply] at h2 ⊢
      omega
    have hsum : ∀ᵐ ω ∂net.lawF ν, (net.ysol ω (s + v) i : ℝ)
        = (net.qsol ω.1 v i : ℝ) + (net.ysol (R ω) s i : ℝ) := by
      filter_upwards [ha, hRex] with ω h ⟨z, hz⟩
      have := (OrdinaryTranslate_holds (net := net) ω v s _ z h.2 hz).2
      rw [this]
      simp [Net.R, hRdef]
    have haG : Integrable (fun ω => (net.qsol ω.1 v i : ℝ)) (net.lawF ν) ∧
        ∫ ω, (net.qsol ω.1 v i : ℝ) ∂net.lawF ν = ∑ j, net.green j i * (v j : ℝ) := by
      have h := integral_sol net htr (net.lawF ν) (fun _ : Unit => v) (fun _ => hv)
        (fun _ => ()) (fun ω => net.qsol ω.1 v) measurable_const (indepFun_const_right _ _)
        (((hfresh net.Fev (by simp)).2).trans hdir) ha i
      refine ⟨h.1, h.2.trans ?_⟩
      simp
    have hcomp : Integrable (fun ω => (net.ysol (R ω) s i : ℝ)) (net.lawF ν)
        ↔ Integrable (fun ω => (net.ysol ω s i : ℝ)) (net.lawF ν) := by
      have hys : AEStronglyMeasurable (fun ω => (net.ysol ω s i : ℝ)) (net.lawF ν) := by
        have h : Measurable fun p : (V → ℤ) × Env A => (dep p.2.2 p.1 i : ℝ) := by
          refine measurable_from_prod_countable_right fun z => ?_
          have hb : Measurable fun ω : Env A => ω.2 i (z i) :=
            (measurable_pi_apply (z i)).comp ((measurable_pi_apply i).comp measurable_snd)
          exact (measurable_of_finite fun b : Bool => (((z i - if b then 1 else 0 : ℤ)) : ℝ)).comp hb
        exact (h.comp ((hzm s).prodMk measurable_id)).aestronglyMeasurable
      exact hRp.integrable_comp hys
    refine ⟨?_, fun h => ?_⟩
    · rw [integrable_congr hsum, ← hcomp]
      exact ⟨fun h => (h.sub haG.1).congr (ae_of_all _ fun ω => by simp),
        fun h => haG.1.add h⟩
    · have h' := hcomp.2 h
      rw [integral_congr_ae hsum, integral_add haG.1 h', haG.2]
      congr 1
      have hys := h.aestronglyMeasurable
      rw [← hRp.map_eq] at hys
      conv_rhs => rw [← hRp.map_eq]
      exact (integral_map hR.aemeasurable hys).symm
  set v1 : V → ℤ := fun j => ((-t j).toNat : ℤ) with hv1
  set v2 : V → ℤ := fun j => ((t j).toNat : ℤ) with hv2
  have hv10 : 0 ≤ v1 := fun j => Int.natCast_nonneg _
  have hv20 : 0 ≤ v2 := fun j => Int.natCast_nonneg _
  have ht : t + v1 = 0 + v2 := by
    funext j
    simp only [hv1, hv2, Pi.add_apply, Pi.zero_apply]
    omega
  have h2i : Integrable (fun ω => (net.ysol ω (0 + v2) i : ℝ)) (net.lawF ν) :=
    (hstep 0 v2 hv20).1.2 (h0 i).1
  have hti : Integrable (fun ω => (net.ysol ω t i : ℝ)) (net.lawF ν) :=
    (hstep t v1 hv10).1.1 (ht ▸ h2i)
  refine ⟨hti, ?_⟩
  have e1 := (hstep t v1 hv10).2 hti
  have e2 := (hstep 0 v2 hv20).2 (h0 i).1
  rw [ht, e2, (h0 i).2] at e1
  have h3 : ∑ j, net.green j i * ((t j : ℝ) - (net.stat ν {x | x j = true}).toReal)
      = ∑ j, net.green j i * (v2 j : ℝ) - ∑ j, net.green j i * (v1 j : ℝ)
        - ∑ j, net.green j i * (net.stat ν {x | x j = true}).toReal := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (t j : ℝ) = (v2 j : ℝ) - (v1 j : ℝ) := by
      have h : t j = v2 j - v1 j := by
        simp only [hv1, hv2]
        omega
      exact_mod_cast h
    rw [this]
    ring
  rw [h3]
  linarith

end ArwStacks
