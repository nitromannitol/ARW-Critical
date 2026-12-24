/-
The reverse steps of `le:undo` and the final reverse addition read the past of the stacks only
(lower.tex, l.445, l.480-491). Almost surely all of them are well defined along a whole list.
-/
import Hyperuniformity.PenaltySteps
import Hyperuniformity.PushInverse
import ArwStacks.LeastExists
import ArwStacks.CountCocycle
import ArwStacks.RestGreatest

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower

section Generic

variable {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  {net : Net V A} {ω ω' : Env A}

/-! ### Environments with the same past -/

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma past_eq_dirs (h : past ω = past ω') (j : V) {t : ℤ} (ht : t ≤ 0) : ω.1 j t = ω'.1 j t := by
  have h1 : ω.1 j (-(((-t).toNat : ℕ) : ℤ)) = ω'.1 j (-(((-t).toNat : ℕ) : ℤ)) :=
    congrFun (congrFun (congrArg Prod.fst h) j) (-t).toNat
  rwa [show -(((-t).toNat : ℕ) : ℤ) = t by omega] at h1

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma past_eq_bits (h : past ω = past ω') (j : V) {t : ℤ} (ht : t ≤ 0) : ω.2 j t = ω'.2 j t := by
  have h1 : ω.2 j (-(((-t).toNat : ℕ) : ℤ)) = ω'.2 j (-(((-t).toNat : ℕ) : ℤ)) :=
    congrFun (congrFun (congrArg Prod.snd h) j) (-t).toNat
  rwa [show -(((-t).toNat : ℕ) : ℤ) = t by omega] at h1

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma past_eq_mk (h1 : ∀ j t, t ≤ 0 → ω.1 j t = ω'.1 j t)
    (h2 : ∀ j t, t ≤ 0 → ω.2 j t = ω'.2 j t) : past ω = past ω' :=
  Prod.ext (funext fun j => funext fun _ => h1 j _ (by omega))
    (funext fun j => funext fun _ => h2 j _ (by omega))

/-- An environment with the given past: the values at positive indices are those at zero. -/
def extEnv (p : (∀ i, ℕ → A i) × (V → ℕ → Bool)) : Env A :=
  (fun i k => p.1 i (-k).toNat, fun i k => p.2 i (-k).toNat)

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma past_extEnv (ω : Env A) : past (extEnv (past ω)) = past ω := by
  refine past_eq_mk (fun j t ht => ?_) fun j t ht => ?_
  · show ω.1 j (-(((-t).toNat : ℕ) : ℤ)) = ω.1 j t
    rw [show -(((-t).toNat : ℕ) : ℤ) = t by omega]
  · show ω.2 j (-(((-t).toNat : ℕ) : ℤ)) = ω.2 j t
    rw [show -(((-t).toNat : ℕ) : ℤ) = t by omega]

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
lemma measurable_extEnv :
    Measurable (extEnv : (∀ i, ℕ → A i) × (V → ℕ → Bool) → Env A) :=
  Measurable.prodMk
    (Measurable.of_eval fun i => Measurable.of_eval fun _ =>
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst))
    (Measurable.of_eval fun i => Measurable.of_eval fun _ =>
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd))

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
lemma measurable_past :
    Measurable (past : Env A → (∀ i, ℕ → A i) × (V → ℕ → Bool)) :=
  Measurable.prodMk
    (Measurable.of_eval fun i => Measurable.of_eval fun _ =>
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst))
    (Measurable.of_eval fun i => Measurable.of_eval fun _ =>
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd))

/-! ### Counts and the least solution at nonpositive arguments -/

lemma count_past {α : Type*} {s s' : ℤ → α} (B : Set α) {l : ℤ} (hl : l ≤ 0)
    (h : ∀ t ≤ 0, s t = s' t) : ArwStacks.count s B l = ArwStacks.count s' B l := by
  unfold ArwStacks.count
  rw [Finset.Ioc_eq_empty (by omega : ¬ (0 : ℤ) < l)]
  simp only [Finset.sum_empty, zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finset.mem_Ioc.1 hk).2]

lemma count_le_zero {α : Type*} (s : ℤ → α) (B : Set α) {l : ℤ} (hl : l ≤ 0) :
    ArwStacks.count s B l ≤ 0 := by
  unfold ArwStacks.count
  rw [Finset.Ioc_eq_empty (by omega : ¬ (0 : ℤ) < l)]
  simp only [Finset.sum_empty, zero_sub, neg_nonpos]
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma count_le_count {α : Type} (s : ℤ → α) (B : Set α) {l l' : ℤ} (h : l ≤ l') :
    ArwStacks.count s B l ≤ ArwStacks.count s B l' := by
  have h1 := CountCocycle_holds s B l (l' - l)
  rw [show l + (l' - l) = l' by ring] at h1
  have h2 : 0 ≤ ArwStacks.count (fun k => s (l + k)) B (l' - l) := by
    unfold ArwStacks.count
    rw [Finset.Ioc_eq_empty (by omega : ¬ l' - l < 0)]
    simp only [Finset.sum_empty, sub_zero]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  omega

omit [Fintype V] [DecidableEq V] in
lemma dL_le_dL (b : Bits V) {z z' : V → ℤ} (j : V) (h : z j ≤ z' j) : dL b z j ≤ dL b z' j := by
  rcases h.eq_or_lt with h | h
  · simp only [dL, dep, bit, Pi.sub_apply, h, le_refl]
  · simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply]
    split_ifs <;> omega

omit [Fintype V] [DecidableEq V] in
lemma dL_le_zero (b : Bits V) {z : V → ℤ} {j : V} (h : z j ≤ 0) : dL b z j ≤ 0 := by
  have h1 := dL_le_dL b (z' := 0) j h
  have h0 : dL b 0 j = 0 := by simp [dL]
  omega

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma dL_past (h : past ω = past ω') {z : V → ℤ} {j : V} (hz : z j ≤ 0) :
    dL ω.2 z j = dL ω'.2 z j := by
  simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply, past_eq_bits h j hz,
    past_eq_bits h j le_rfl]

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma outCount_past (h : past ω = past ω') {z : V → ℤ} (hz : z ≤ 0) (k : V) (a : A k) :
    outCount ω z k a = outCount ω' z k a := by
  unfold outCount
  rw [← dL_past h (hz k)]
  exact count_past _ (dL_le_zero _ (hz k)) fun t ht => past_eq_dirs h k ht

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma outCount_le_zero (ω : Env A) {z : V → ℤ} (hz : z ≤ 0) (k : V) (a : A k) :
    outCount ω z k a ≤ 0 :=
  count_le_zero _ _ (dL_le_zero _ (hz k))

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma H_past (h : past ω = past ω') {z : V → ℤ} (hz : z ≤ 0) : net.H ω z = net.H ω' z := by
  funext j
  unfold Net.H Net.arr
  simp only [Pi.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← dL_past h (hz k)]
  exact count_past _ (dL_le_zero _ (hz k)) fun t ht => past_eq_dirs h k ht

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma le_H_inf {t z z' : V → ℤ} (h : t ≤ net.H ω z) (h' : t ≤ net.H ω z') :
    t ≤ net.H ω (z ⊓ z') := by
  have key : ∀ y y' : V → ℤ, t ≤ net.H ω y → ∀ j, y j ≤ y' j →
      t j ≤ net.H ω (y ⊓ y') j := by
    intro y y' hy j hj
    have h1 : net.arr ω.1 (dL ω.2 (y ⊓ y')) j ≤ net.arr ω.1 (dL ω.2 y) j :=
      Finset.sum_le_sum fun k _ => count_le_count _ _ (dL_le_dL _ k (min_le_left _ _))
    have h2 := hy j
    have h3 : (y ⊓ y') j = y j := min_eq_left hj
    simp only [Net.H, Pi.sub_apply, h3] at h2 ⊢
    omega
  intro j
  rcases le_total (z j) (z' j) with hj | hj
  · exact key z z' h j hj
  · rw [inf_comm]
    exact key z' z h' j hj

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
/-- A least solution `≤ 0` depends on the past only. -/
lemma isLeast_past (h : past ω = past ω') {t x : V → ℤ}
    (hx : IsLeast {z | t ≤ net.H ω z} x) (h0 : x ≤ 0) : IsLeast {z | t ≤ net.H ω' z} x := by
  have hx' : t ≤ net.H ω' x := by
    rw [← H_past h h0]
    exact hx.1
  refine ⟨hx', fun z hz => ?_⟩
  have hm : t ≤ net.H ω' (z ⊓ x) := le_H_inf hz hx'
  rw [← H_past h (inf_le_right.trans h0)] at hm
  exact (hx.2 hm).trans inf_le_left

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma zL_eq_of_isLeast {t x : V → ℤ} (h : IsLeast {z | t ≤ net.H ω z} x) : net.zL ω t = x := by
  unfold Net.zL least
  rw [dite_eq_left ⟨x, h⟩]
  exact (Exists.choose_spec (⟨x, h⟩ : ∃ z, IsLeast {z | t ≤ net.H ω z} z)).unique h

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma act_dirs (i : V) (ω : Env A) (j : V) (t : ℤ) :
    (net.act i ω).1 j t
      = ω.1 j (dL ω.2 (net.backward i ω) j + (-(Pi.single i 1 : V → ℤ) j + t)) := rfl

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma act_bits (i : V) (ω : Env A) (j : V) (t : ℤ) :
    (net.act i ω).2 j t = if j = i ∧ t = 0 then !(ω.2 i (net.backward i ω i))
      else ω.2 j (net.backward i ω j + t) := by
  by_cases hj : j = i
  · subst hj
    by_cases ht : t = 0
    · subst ht
      simp [Net.act, flipBit, shift, T, shiftBits]
    · simp [Net.act, flipBit, shift, T, shiftBits, ht]
  · simp [Net.act, flipBit, shift, T, shiftBits, hj]

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
lemma backward_self (i : V) (ω : Env A) : net.backward i ω i = 0 := by
  simp [Net.backward, Net.ext0]

/-! ### Measurability -/

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
lemma measurable_dirs_at {f : Env A → ℤ} (hf : Measurable f) (j : V) :
    Measurable fun ω : Env A => ω.1 j (f ω) := by
  have h : Measurable fun p : ℤ × Env A => p.2.1 j p.1 :=
    measurable_from_prod_countable_right fun k =>
      (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_fst)
  exact h.comp (hf.prodMk measurable_id)

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
lemma measurable_bits_at {f : Env A → ℤ} (hf : Measurable f) (j : V) :
    Measurable fun ω : Env A => ω.2 j (f ω) := by
  have h : Measurable fun p : ℤ × Env A => p.2.2 j p.1 :=
    measurable_from_prod_countable_right fun k =>
      (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_snd)
  exact h.comp (hf.prodMk measurable_id)

omit [DecidableEq V] in
lemma measurable_dL_at {g : Env A → V → ℤ} (hg : Measurable g) :
    Measurable fun ω : Env A => dL ω.2 (g ω) := by
  have h : Measurable fun p : (V → ℤ) × Env A => dL p.2.2 p.1 :=
    measurable_from_prod_countable_right fun z => AllMeas.measurable_dL z
  exact h.comp (hg.prodMk measurable_id)

omit [Fintype V] [DecidableEq V] in
lemma measurable_count_at {g : Env A → ℤ} (hg : Measurable g) (k : V) (B : Set (A k)) :
    Measurable fun ω : Env A => ArwStacks.count (ω.1 k) B (g ω) := by
  have hB : MeasurableSet B := (Set.toFinite B).measurableSet
  have hs : ∀ n : ℤ, Measurable fun ω : Env A => ω.1 k n := fun n =>
    (measurable_pi_apply n).comp ((measurable_pi_apply k).comp measurable_fst)
  have h : Measurable fun p : ℤ × Env A => ArwStacks.count (p.2.1 k) B p.1 :=
    measurable_from_prod_countable_right fun l => by
      exact AllMeas.measurable_count (α := Env A) (β := A k) (fun ω => ω.1 k) hs B hB l
  exact Measurable.comp (g := fun p : ℤ × Env A => ArwStacks.count (p.2.1 k) B p.1)
    (f := fun ω : Env A => (g ω, ω)) h (hg.prodMk measurable_id)

omit [DecidableEq V] in
lemma measurable_outCount_at {g : Env A → V → ℤ} (hg : Measurable g) (k : V) (a : A k) :
    Measurable fun ω : Env A => outCount ω (g ω) k a :=
  measurable_count_at ((measurable_pi_apply k).comp (measurable_dL_at hg)) k {a}

omit [DecidableEq V] in
lemma measurable_marked_at (mark : ∀ i, Finset (A i)) {g : Env A → V → ℤ} (hg : Measurable g) :
    Measurable fun ω : Env A => Net.marked mark ω (g ω) :=
  Finset.measurable_sum _ fun k _ =>
    Finset.measurable_sum _ fun a _ => measurable_outCount_at hg k a

omit [DecidableEq V] in
lemma measurableSet_le_H (t z : V → ℤ) : MeasurableSet {ω : Env A | t ≤ net.H ω z} := by
  simp only [Pi.le_def, Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => measurableSet_le measurable_const ?_
  have h : Measurable fun ω : Env A => net.arr ω.1 (dL ω.2 z) j :=
    Finset.measurable_sum _ fun k _ =>
      measurable_count_at ((measurable_pi_apply k).comp (AllMeas.measurable_dL z)) k _
  exact measurable_const.sub h

omit [DecidableEq V] in
lemma measurableSet_least_nonpos (t : V → ℤ) :
    MeasurableSet {ω : Env A | ∃ x, IsLeast {z | t ≤ net.H ω z} x ∧ x ≤ 0} := by
  have h : {ω : Env A | ∃ x, IsLeast {z | t ≤ net.H ω z} x ∧ x ≤ 0}
      = ⋃ x : V → ℤ, ⋃ _ : x ≤ 0, {ω | t ≤ net.H ω x}
          ∩ ⋂ z : V → ℤ, ({ω | t ≤ net.H ω z}ᶜ ∪ {_ω | x ≤ z}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union, Set.mem_compl_iff, exists_prop]
    refine exists_congr fun x => ⟨fun h => ⟨h.2, h.1.1, fun z => ?_⟩,
      fun h => ⟨⟨h.2.1, fun z hz => ?_⟩, h.1⟩⟩
    · exact (em (t ≤ net.H ω z)).elim (fun hz => Or.inr (h.1.2 hz)) Or.inl
    · exact (h.2.2 z).resolve_left (not_not_intro hz)
  rw [h]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ =>
    (measurableSet_le_H t x).inter <| MeasurableSet.iInter fun z =>
      (measurableSet_le_H t z).compl.union (MeasurableSet.const _)

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
lemma measurable_restrictEnv (U : Finset V) : Measurable (restrictEnv (A := A) U) :=
  Measurable.prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i.1).comp measurable_fst)
    (Measurable.of_eval fun i => (measurable_pi_apply i.1).comp measurable_snd)

private lemma measurable_backward (i : V) : Measurable fun ω : Env A => net.backward i ω := by
  have h : Measurable fun p : A i × Env A =>
      (net.restrict (Finset.univ.erase i)).zL (restrictEnv (Finset.univ.erase i) p.2)
        (-(net.dest i p.1)) :=
    measurable_from_prod_countable_right fun a => by
      exact (AllMeas.measurable_zL (net.restrict (Finset.univ.erase i))
        (-(net.dest i a))).comp (measurable_restrictEnv (Finset.univ.erase i))
  have h1 : Measurable fun ω : Env A => ω.1 i 0 :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 := h.comp (h1.prodMk measurable_id)
  exact (measurable_of_countable (Net.ext0 i)).comp h2

lemma measurable_undo (i : V) (b : Bool) : Measurable fun ω : Env A => net.undo i (ω, b) := by
  have hw : Measurable fun ω : Env A => net.backward i ω := measurable_backward i
  have hact : Measurable fun ω : Env A => net.act i ω := by
    refine Measurable.prodMk (Measurable.of_eval fun j => Measurable.of_eval fun t => ?_)
      (Measurable.of_eval fun j => Measurable.of_eval fun t => ?_)
    · exact measurable_dirs_at
        (((measurable_pi_apply j).comp (measurable_dL_at hw)).add_const _) j
    · change Measurable fun ω : Env A => (net.act i ω).2 j t
      simp only [act_bits]
      by_cases h : j = i ∧ t = 0
      · simp only [h, and_self, ite_true]
        exact (measurable_of_countable Bool.not).comp
          (measurable_bits_at ((measurable_pi_apply i).comp hw) i)
      · simp only [h, ite_false]
        exact measurable_bits_at (((measurable_pi_apply j).comp hw).add_const t) j
  have h0 : Measurable fun ω : Env A => ω.2 i 0 :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd)
  exact Measurable.ite ((h0 (measurableSet_singleton false)).inter (MeasurableSet.const (b = false)))
    hact measurable_id

lemma measurable_undoCount (mark : ∀ i, Finset (A i)) (i : V) (b : Bool) :
    Measurable fun ω : Env A => net.undoCount mark i (ω, b) := by
  have h0 : Measurable fun ω : Env A => ω.2 i 0 :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd)
  have h1 : Measurable fun ω : Env A => ω.1 i 0 :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_fst)
  refine Measurable.ite ((h0 (measurableSet_singleton false)).inter (MeasurableSet.const (b = false)))
    ?_ measurable_const
  exact ((measurable_of_countable fun a : A i => if a ∈ mark i then (1 : ℤ) else 0).comp h1).sub
    (measurable_marked_at mark (measurable_backward i))

end Generic

/-! ### Good environments -/

variable (S : Sys)

/-- At `i`: the reverse response is a least solution `≤ 0`, and nothing returns to `i`. -/
def GoodAt (i : S.V) (ω : Env S.A) : Prop :=
  (∃ w, IsLeast {z | -(S.net.dest i (ω.1 i 0))
      ≤ (S.net.restrict (Finset.univ.erase i)).H (restrictEnv (Finset.univ.erase i) ω) z} w
    ∧ w ≤ 0) ∧
  (ω.2 i 0 = false → ∀ k a, S.net.head k a = some i → outCount ω (S.net.backward i ω) k a = 0)

/-- The reverse addition of `h` is a least solution `≤ 0`. -/
def GoodEnd (h : S.V → ℕ) (ω : Env S.A) : Prop :=
  ∃ y, IsLeast {z | -(S.int h) ≤ S.net.H ω z} y ∧ y ≤ 0

/-- The reverse steps along the list, the head first, and then the reverse addition of `h` are
well defined for all coins. -/
def Good (h : S.V → ℕ) : List S.V → Env S.A → Prop
  | [], ω => GoodEnd S h ω
  | i :: l, ω => GoodAt S i ω ∧ ∀ b, Good h l (S.net.undo i (ω, b))

variable {S} {i : S.V} {ω ω' : Env S.A} {h : S.V → ℕ}

lemma GoodAt.backward_le (hg : GoodAt S i ω) : S.net.backward i ω ≤ 0 := by
  obtain ⟨w, hw, hw0⟩ := hg.1
  intro k
  change Net.ext0 i ((S.net.restrict (Finset.univ.erase i)).zL _ _) k ≤ 0
  rw [zL_eq_of_isLeast hw]
  unfold Net.ext0
  split_ifs
  · exact hw0 _
  · exact le_rfl

lemma GoodAt.of_past (hg : GoodAt S i ω) (hp : past ω = past ω') :
    GoodAt S i ω' ∧ S.net.backward i ω' = S.net.backward i ω := by
  have hb := hg.backward_le
  obtain ⟨⟨w, hw, hw0⟩, hr⟩ := hg
  have hpU : past (restrictEnv (Finset.univ.erase i) ω)
      = past (restrictEnv (Finset.univ.erase i) ω') :=
    past_eq_mk (fun j t ht => past_eq_dirs hp j.1 ht) fun j t ht => past_eq_bits hp j.1 ht
  have ha : ω.1 i 0 = ω'.1 i 0 := past_eq_dirs hp i le_rfl
  have hw' := isLeast_past hpU hw hw0
  have hbw : S.net.backward i ω' = S.net.backward i ω := by
    unfold Net.backward
    rw [← ha, zL_eq_of_isLeast hw, zL_eq_of_isLeast hw']
  refine ⟨⟨⟨w, ?_, hw0⟩, fun h0 k a hk => ?_⟩, hbw⟩
  · rw [← ha]
    exact hw'
  · rw [hbw, ← outCount_past hp hb]
    exact hr (by rw [past_eq_bits hp i le_rfl, h0]) k a hk

lemma GoodAt.undo_past (hg : GoodAt S i ω) (hp : past ω = past ω') (b : Bool) :
    past (S.net.undo i (ω, b)) = past (S.net.undo i (ω', b)) := by
  have hbw := (hg.of_past hp).2
  have hb := hg.backward_le
  have h0 : ω.2 i 0 = ω'.2 i 0 := past_eq_bits hp i le_rfl
  have hact : past (S.net.act i ω) = past (S.net.act i ω') := by
    refine past_eq_mk (fun j t ht => ?_) fun j t ht => ?_
    · rw [act_dirs, act_dirs, hbw, ← dL_past hp (hb j)]
      refine past_eq_dirs hp j ?_
      have h1 := dL_le_zero ω.2 (hb j)
      have h2 : (0 : ℤ) ≤ (Pi.single i 1 : S.V → ℤ) j := by
        rw [Pi.single_apply]
        split_ifs <;> norm_num
      omega
    · have h1 : S.net.backward i ω j ≤ 0 := hb j
      have h2 : S.net.backward i ω i ≤ 0 := hb i
      rw [act_bits, act_bits, hbw, past_eq_bits hp i h2, past_eq_bits hp j (by omega)]
  unfold Net.undo
  simp only [← h0]
  split_ifs
  · exact hact
  · exact hp

lemma GoodAt.undoCount_past (hg : GoodAt S i ω) (hp : past ω = past ω') (b : Bool)
    (mark : ∀ i, Finset (S.A i)) :
    S.net.undoCount mark i (ω, b) = S.net.undoCount mark i (ω', b) := by
  have hbw := (hg.of_past hp).2
  have hb := hg.backward_le
  unfold Net.undoCount Net.marked
  simp only [← past_eq_bits hp i le_rfl, ← past_eq_dirs hp i le_rfl, hbw,
    ← outCount_past hp hb]

lemma GoodAt.undoCount_nonneg (hg : GoodAt S i ω) (b : Bool) (mark : ∀ i, Finset (S.A i)) :
    0 ≤ S.net.undoCount mark i (ω, b) := by
  have h1 : Net.marked mark ω (S.net.backward i ω) ≤ 0 :=
    Finset.sum_nonpos fun k _ => Finset.sum_nonpos fun a _ =>
      outCount_le_zero ω hg.backward_le k a
  have h2 : (0 : ℤ) ≤ if ω.1 i 0 ∈ mark i then 1 else 0 := by split_ifs <;> norm_num
  unfold Net.undoCount
  dsimp only
  split_ifs at h2 ⊢ <;> omega

lemma GoodEnd.of_past (hg : GoodEnd S h ω) (hp : past ω = past ω')
    (mark : ∀ i, Finset (S.A i)) :
    GoodEnd S h ω' ∧ S.backExits mark h ω' = S.backExits mark h ω := by
  obtain ⟨y, hy, hy0⟩ := hg
  have hy' := isLeast_past hp hy hy0
  refine ⟨⟨y, hy', hy0⟩, ?_⟩
  unfold Sys.backExits Net.marked
  rw [zL_eq_of_isLeast hy, zL_eq_of_isLeast hy']
  simp only [← outCount_past hp hy0]

lemma GoodEnd.backExits_nonneg (hg : GoodEnd S h ω) (mark : ∀ i, Finset (S.A i)) :
    0 ≤ S.backExits mark h ω := by
  obtain ⟨y, hy, hy0⟩ := hg
  unfold Sys.backExits Net.marked
  rw [zL_eq_of_isLeast hy, Left.nonneg_neg_iff]
  exact Finset.sum_nonpos fun k _ => Finset.sum_nonpos fun a _ => outCount_le_zero ω hy0 k a

lemma Good.of_past {l : List S.V} : ∀ {ω ω' : Env S.A}, Good S h l ω → past ω = past ω' →
    Good S h l ω' := by
  induction l with
  | nil => exact fun hg hp => (GoodEnd.of_past hg hp fun _ => ∅).1
  | cons i l ih =>
    exact fun hg hp => ⟨(hg.1.of_past hp).1, fun b => ih (hg.2 b) (hg.1.undo_past hp b)⟩

/-- The environment after the first part of a good list is good for the rest, and the count is
nonnegative. -/
lemma Good.run (mark : ∀ i, Finset (S.A i)) (B : List S.V) :
    ∀ (C : List S.V) (bs : List Bool) (ω : Env S.A), Good S h (C ++ B) ω → bs.length = C.length →
      Good S h B (S.revRun mark C bs ω).1 ∧ 0 ≤ (S.revRun mark C bs ω).2 := by
  intro C
  induction C with
  | nil =>
    intro bs ω hg hl
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 hl
    exact ⟨hg, le_refl _⟩
  | cons i C ih =>
    intro bs ω hg hl
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have h1 := ih bs _ (hg.2 b) (by simpa using hl)
      exact ⟨h1.1, add_nonneg (hg.1.undoCount_nonneg b mark) h1.2⟩

lemma measurableSet_goodAt (i : S.V) : MeasurableSet {ω : Env S.A | GoodAt S i ω} := by
  have h1 : MeasurableSet {ω : Env S.A | ∃ w, IsLeast {z | -(S.net.dest i (ω.1 i 0))
      ≤ (S.net.restrict (Finset.univ.erase i)).H (restrictEnv (Finset.univ.erase i) ω) z} w
        ∧ w ≤ 0} := by
    have e : {ω : Env S.A | ∃ w, IsLeast {z | -(S.net.dest i (ω.1 i 0))
          ≤ (S.net.restrict (Finset.univ.erase i)).H (restrictEnv (Finset.univ.erase i) ω) z} w
            ∧ w ≤ 0}
        = ⋃ a : S.A i, {ω | ω.1 i 0 = a} ∩ restrictEnv (Finset.univ.erase i) ⁻¹'
            {η | ∃ w, IsLeast {z | -(S.net.dest i a)
              ≤ (S.net.restrict (Finset.univ.erase i)).H η z} w ∧ w ≤ 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨a, ha, h⟩ => ha ▸ h⟩
    rw [e]
    refine MeasurableSet.iUnion fun a => ?_
    have h0 : Measurable fun ω : Env S.A => ω.1 i 0 :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_fst)
    exact (h0 (measurableSet_singleton a)).inter
      (measurable_restrictEnv _ (measurableSet_least_nonpos _))
  have h2 : MeasurableSet {ω : Env S.A | ω.2 i 0 = false → ∀ k a, S.net.head k a = some i →
      outCount ω (S.net.backward i ω) k a = 0} := by
    have h0 : Measurable fun ω : Env S.A => ω.2 i 0 :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd)
    have e : {ω : Env S.A | ω.2 i 0 = false → ∀ k a, S.net.head k a = some i →
          outCount ω (S.net.backward i ω) k a = 0}
        = {ω | ω.2 i 0 = false}ᶜ ∪ ⋂ k, ⋂ a, ⋂ (_ : S.net.head k a = some i),
            {ω | outCount ω (S.net.backward i ω) k a = 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_iInter,
        imp_iff_not_or]
    rw [e]
    exact (h0 (measurableSet_singleton false)).compl.union
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
        measurable_outCount_at (measurable_backward i) k a (measurableSet_singleton 0))
  exact h1.inter h2

lemma measurableSet_good (l : List S.V) : MeasurableSet {ω : Env S.A | Good S h l ω} := by
  induction l with
  | nil => exact measurableSet_least_nonpos _
  | cons i l ih =>
    have e : {ω : Env S.A | Good S h (i :: l) ω}
        = {ω | GoodAt S i ω} ∩ ⋂ b : Bool, (fun ω => S.net.undo i (ω, b)) ⁻¹' {ω | Good S h l ω} := by
      ext ω
      simp [Good]
    rw [e]
    exact (measurableSet_goodAt i).inter
      (MeasurableSet.iInter fun b => measurable_undo i b ih)

/-! ### The good environments are almost all -/

lemma ae_goodEnd (h : S.V → ℕ) : ∀ᵐ ω ∂S.law, GoodEnd S h ω := by
  have hν : Stationary (iidBits S.s) := (BitLawsStationary_holds S.V).1 S.s
  have h1 : ∀ᵐ ω ∂S.law, ∀ t : S.V → ℤ, ∃ z, IsLeast {z | t ≤ S.net.H ω z} z :=
    cond_absolutelyContinuous.ae_le <| by
      filter_upwards [LeastExists_holds S.net _ hν S.transient] with ω hω t
      exact (hω t).2.2
  have h2 := GreatestBackward_holds S.net _ hν S.transient
  filter_upwards [h1, show ∀ᵐ ω ∂S.law, _ from h2] with ω hω hg
  obtain ⟨y, hy⟩ := hω (-(S.int h))
  have h3 : S.net.zL ω (-(S.int h)) ≤ 0 := (hg h).1
  rw [zL_eq_of_isLeast hy] at h3
  exact ⟨y, hy, h3⟩

lemma ae_goodAt (un : UndoAll) (i : S.V) : ∀ᵐ ω ∂S.law, GoodAt S i ω := by
  have hν : Stationary (iidBits S.s) := (BitLawsStationary_holds S.V).1 S.s
  have htr : (S.net.restrict (Finset.univ.erase i)).Transient :=
    RestrictTransient_holds S.net S.transient _
  have hνU := RestrictStationary_holds _ hν (Finset.univ.erase i)
  have h1 := ae_restrictEnv S.net _ hν (Finset.univ.erase i)
    (cond_absolutelyContinuous.ae_le
      (LeastExists_holds (S.net.restrict (Finset.univ.erase i))
        (restrictBits (Finset.univ.erase i) (iidBits S.s)) hνU htr) :
      ∀ᵐ η ∂(S.net.restrict (Finset.univ.erase i)).lawG
        (restrictBits (Finset.univ.erase i) (iidBits S.s)), _)
  have h2 := ae_restrictEnv S.net _ hν (Finset.univ.erase i)
    (GreatestBackward_holds (S.net.restrict (Finset.univ.erase i))
      (restrictBits (Finset.univ.erase i) (iidBits S.s)) hνU htr)
  have h3 := (un S.V S.A S.net S.transient S.zeroDiag S.s (fun i => ⟨S.s_pos i, S.s_lt i⟩)
    (fun _ => ∅) (by simp) i).1
  filter_upwards [show ∀ᵐ ω ∂S.law, _ from h1, show ∀ᵐ ω ∂S.law, _ from h2,
    show ∀ᵐ ω ∂S.law, _ from h3] with ω h1 h2 h3
  refine ⟨?_, h3⟩
  obtain ⟨w, hw⟩ := (h1 (-(S.net.dest i (ω.1 i 0)))).2.2
  refine ⟨w, hw, ?_⟩
  have e : -(S.net.dest i (ω.1 i 0))
      = fun k => -(((S.net.dest i (ω.1 i 0) k).toNat : ℕ) : ℤ) := by
    funext k
    have : 0 ≤ S.net.dest i (ω.1 i 0) k := by
      unfold Net.dest
      split_ifs <;> norm_num
    rw [Pi.neg_apply]
    omega
  have h4 := (h2 fun k => (S.net.dest i (ω.1 i 0) k).toNat).1
  rw [← e, zL_eq_of_isLeast hw] at h4
  exact h4

/-- A set which depends on the past only and has full measure is reached almost surely by the
reverse step, for both values of the coin. -/
lemma ae_undo (un : UndoAll) (i : S.V) {W : Set (Env S.A)} (hW : MeasurableSet W)
    (hsat : ∀ ω ω', past ω = past ω' → ω ∈ W → ω' ∈ W) (hae : ∀ᵐ ω ∂S.law, ω ∈ W) :
    ∀ᵐ ω ∂S.law, ∀ b, S.net.undo i (ω, b) ∈ W := by
  set E : Set ((∀ i, ℕ → S.A i) × (S.V → ℕ → Bool)) := extEnv ⁻¹' Wᶜ with hE
  have hEm : MeasurableSet E := measurable_extEnv hW.compl
  have hstep := (un S.V S.A S.net S.transient S.zeroDiag S.s (fun i => ⟨S.s_pos i, S.s_lt i⟩)
    (fun _ => ∅) (by simp) i).2 E hEm
  have hnull : ∀ ξ : S.V → Bool,
      S.net.lawG (iidBits S.s) {ω | past ω ∈ E ∧ bits0 ω = ξ} = 0 := by
    intro ξ
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae)
    exact fun hc => hω.1 (hsat _ _ (past_extEnv ω).symm hc)
  have hprod : ∀ᵐ x ∂(S.law.prod (coin (1 - S.s i)).toMeasure), S.net.undo i x ∈ W := by
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ ξ : S.V → Bool, ⋃ η : S.V → Bool, ⋃ l : ℤ,
      {x | past (S.net.undo i x) ∈ E ∧ bits0 (S.net.undo i x) = ξ ∧ bits0 x.1 = η ∧
        S.net.undoCount (fun _ => ∅) i x = l}) (fun x hx => ?_) ?_
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨_, _, _, fun hc => hx (hsat _ _ (past_extEnv _) hc), rfl, rfl, rfl⟩
    · refine measure_iUnion_null fun ξ => measure_iUnion_null fun η =>
        measure_iUnion_null fun l => ?_
      refine (hstep ξ η l).trans ?_
      rw [hnull, zero_mul]
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with ω hω b
  refine ae_iff_of_countable.1 hω b ?_
  have h0 : (0 : ℝ) < 1 - S.s i := by linarith [S.s_lt i]
  have h1 : ENNReal.ofReal (1 - S.s i) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    linarith [S.s_pos i]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  cases b
  · change 1 - min (ENNReal.ofReal (1 - S.s i)) 1 ≠ 0
    rw [min_eq_left h1.le]
    exact (tsub_pos_of_lt h1).ne'
  · change min (ENNReal.ofReal (1 - S.s i)) 1 ≠ 0
    rw [min_eq_left h1.le]
    exact (ENNReal.ofReal_pos.2 h0).ne'

lemma ae_good (un : UndoAll) (h : S.V → ℕ) (l : List S.V) : ∀ᵐ ω ∂S.law, Good S h l ω := by
  induction l with
  | nil => exact ae_goodEnd h
  | cons i l ih =>
    filter_upwards [ae_goodAt un i, ae_undo un i (measurableSet_good l)
      (fun ω ω' hp hω => Good.of_past hω hp) ih] with ω h1 h2
    exact ⟨h1, h2⟩

end ArwLower
