/-
The expected number of vertices of the tree, summed depth by depth: `meanSize = ∑ m, depthMean m`
at retention `p = 1` (lines 103-105).
-/
import LongRange.MarkLaws
import LongRange.StepLaw
import LongRange.Tree

open MeasureTheory ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange.TreeCrit

variable {d h : ℕ}

/-- The state of the exploration after `n` steps. -/
def st (h : ℕ) (ω : List (Fin 2) → Mark d) (n : ℕ) : Exploration d :=
  (explore h ω)^[n] ([], [([], 0)])

lemma st_succ (ω : List (Fin 2) → Mark d) (n : ℕ) : st h ω (n + 1) = explore h ω (st h ω n) :=
  Function.iterate_succ_apply' _ _ _

/-- The bit which the vertex `w` at the site `x` reads. -/
def oldBit (h : ℕ) (ω : List (Fin 2) → Mark d) (done : List (Visit d)) (w : List (Fin 2))
    (x : Site d) : Bool :=
  match done.find? fun v => decide (v.pos = x ∧ w.take (w.length - h) <+: v.addr) with
  | some v => v.bit
  | none => (ω w).1

/-- The children which the vertex `w` at the site `x` adds to the queue. -/
def kidsL (h : ℕ) (ω : List (Fin 2) → Mark d) (done : List (Visit d)) (w : List (Fin 2))
    (x : Site d) : List (List (Fin 2) × Site d) :=
  (List.range (1 + (oldBit h ω done w x).toNat - (ω w).2.1.toNat)).map fun i =>
    (w ++ [Fin.ofNat 2 i], x + (ω (w ++ [Fin.ofNat 2 i])).2.2)

lemma explore_nil (ω : List (Fin 2) → Mark d) (done : List (Visit d)) :
    explore h ω (done, []) = (done, []) := rfl

lemma explore_cons (ω : List (Fin 2) → Mark d) (done : List (Visit d)) (w : List (Fin 2))
    (x : Site d) (rest : List (List (Fin 2) × Site d)) :
    explore h ω (done, (w, x) :: rest)
      = (⟨w, x, (ω w).2.1⟩ :: done, rest ++ kidsL h ω done w x) := rfl

/-- The addresses in the queue after `n` steps have length at most `n`. -/
lemma length_queue (ω : List (Fin 2) → Mark d) (n : ℕ) :
    ∀ a ∈ (st h ω n).2, a.1.length ≤ n := by
  induction n with
  | zero =>
    intro a ha
    simp only [st, Function.iterate_zero, id_eq, List.mem_singleton] at ha
    simp [ha]
  | succ n ih =>
    rw [st_succ]
    rcases e : st h ω n with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · simp [explore_nil]
    · rw [e] at ih
      rw [explore_cons]
      intro a ha
      rcases List.mem_append.1 ha with h1 | h1
      · exact (ih a (List.mem_cons_of_mem _ h1)).trans (Nat.le_succ n)
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h1
        have := ih (w, x) List.mem_cons_self
        simpa using this

/-- The state after `n` steps reads the marks only at addresses of length at most `n`. -/
lemma st_congr {ω ω' : List (Fin 2) → Mark d} (n : ℕ)
    (e : ∀ w : List (Fin 2), w.length ≤ n → ω w = ω' w) : st h ω n = st h ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [st_succ, st_succ, ← ih fun w hw => e w (hw.trans (Nat.le_succ n))]
    have hq := length_queue (h := h) ω n
    rcases e' : st h ω n with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · rfl
    · rw [e'] at hq
      have hw : w.length ≤ n := hq (w, x) List.mem_cons_self
      have h1 : ω w = ω' w := e w (hw.trans (Nat.le_succ n))
      have h2 : ∀ c, ω (w ++ [c]) = ω' (w ++ [c]) := fun c => e _ (by simpa using hw)
      rw [explore_cons, explore_cons]
      have hk : kidsL h ω done w x = kidsL h ω' done w x := by
        simp only [kidsL, oldBit, h1, h2]
      rw [hk, h1]

/-! ## The processed vertices -/

/-- The addresses processed and waiting. -/
def addrs (s : Exploration d) : List (List (Fin 2)) := s.1.map Visit.addr ++ s.2.map Prod.fst

lemma inv (ω : List (Fin 2) → Mark d) (n : ℕ) :
    (addrs (st h ω n)).Nodup ∧
      ∀ a ∈ addrs (st h ω n), a ≠ [] → a.dropLast ∈ (st h ω n).1.map Visit.addr := by
  induction n with
  | zero => simp [st, addrs]
  | succ n ih =>
    rw [st_succ]
    rcases e : st h ω n with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · rw [e] at ih
      exact ih
    rw [e] at ih
    obtain ⟨hnd, hpar⟩ := ih
    rw [explore_cons]
    set K := (kidsL h ω done w x).map Prod.fst with hK
    have hkid : ∀ a ∈ K, ∃ c, a = w ++ [c] := by
      intro a ha
      simp only [hK, kidsL, List.map_map, List.mem_map] at ha
      obtain ⟨i, _, rfl⟩ := ha
      exact ⟨_, rfl⟩
    have hperm : (addrs (⟨w, x, (ω w).2.1⟩ :: done, rest ++ kidsL h ω done w x)).Perm
        (addrs (done, (w, x) :: rest) ++ K) := by
      simp only [addrs, List.map_cons, List.map_append, List.cons_append, List.append_assoc,
        ← hK]
      exact List.perm_middle.symm
    have hKnd : K.Nodup := by
      have h2 : 1 + (oldBit h ω done w x).toNat - (ω w).2.1.toNat ≤ 2 := by
        have := Bool.toNat_le (oldBit h ω done w x)
        omega
      simp only [hK, kidsL, List.map_map]
      refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
      rw [List.mem_range] at hi hj
      have e' := congrArg Fin.val (List.singleton_injective (List.append_cancel_left e))
      simp only [Fin.val_ofNat] at e'
      omega
    have hw : w ∉ done.map Visit.addr := by
      intro hc
      exact (List.nodup_append.1 hnd).2.2 w hc w List.mem_cons_self rfl
    refine ⟨hperm.nodup_iff.2 (List.nodup_append.2 ⟨hnd, hKnd, ?_⟩), fun a ha hne => ?_⟩
    · intro a ha b hb e
      subst e
      obtain ⟨c, rfl⟩ := hkid a hb
      have := hpar _ ha (by simp)
      rw [List.dropLast_concat] at this
      exact hw this
    · rcases List.mem_append.1 (hperm.mem_iff.1 ha) with h1 | h1
      · exact List.mem_cons_of_mem _ (hpar a h1 hne)
      · obtain ⟨c, rfl⟩ := hkid a h1
        rw [List.dropLast_concat]
        exact List.mem_cons_self

lemma done_length (ω : List (Fin 2) → Mark d) (N : ℕ) :
    (st h ω N).1.length = ∑ n ∈ Finset.range N, if (st h ω n).2 ≠ [] then 1 else 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, st_succ]
    rcases e : st h ω N with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · simp [explore_nil]
    · simp [explore_cons]

lemma done_mono (ω : List (Fin 2) → Mark d) {n N : ℕ} (hn : n ≤ N) :
    (st h ω n).1 ⊆ (st h ω N).1 := by
  induction N, hn using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ N _ ih =>
    have key : (st h ω N).1 ⊆ (st h ω (N + 1)).1 := by
      rw [st_succ]
      rcases e : st h ω N with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
      · exact List.Subset.refl _
      · rw [explore_cons]
        exact List.subset_cons_self _ _
    exact fun a ha => key (ih ha)

/-- The number of steps at which there is something to process is the number of vertices. -/
lemma tsum_steps (ω : List (Fin 2) → Mark d) [∀ w, Decidable (Visited h ω w)] :
    (∑' n : ℕ, if (st h ω n).2 ≠ [] then (1 : ℝ≥0∞) else 0)
      = ∑' w : List (Fin 2), if Visited h ω w then (1 : ℝ≥0∞) else 0 := by
  have hcard : ∀ N, ((st h ω N).1.map Visit.addr).toFinset.card = (st h ω N).1.length := by
    intro N
    rw [List.toFinset_card_of_nodup (List.nodup_append.1 (inv ω N).1).1, List.length_map]
  have hsum : ∀ N, (∑ n ∈ Finset.range N, if (st h ω n).2 ≠ [] then (1 : ℝ≥0∞) else 0)
      = (((st h ω N).1.map Visit.addr).toFinset.card : ℝ≥0∞) := by
    intro N
    rw [hcard, done_length, Nat.cast_sum]
    exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_sum]
  refine le_antisymm (iSup_le fun N => ?_) (iSup_le fun F => ?_)
  · rw [hsum]
    refine le_iSup_of_le ((st h ω N).1.map Visit.addr).toFinset (le_of_eq ?_)
    rw [Finset.sum_boole, Finset.filter_true_of_mem]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
    exact ⟨N, v, hv, rfl⟩
  · have hF : ∀ w ∈ F.filter (Visited h ω), ∃ n, ∃ v ∈ (st h ω n).1, v.addr = w :=
      fun w hw => (Finset.mem_filter.1 hw).2
    choose! f hf using hF
    refine le_iSup_of_le ((F.filter (Visited h ω)).sup f) ?_
    rw [hsum, Finset.sum_boole, Nat.cast_le]
    refine Finset.card_le_card fun w hw => ?_
    obtain ⟨v, hv, e⟩ := hf w hw
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨v, done_mono ω (Finset.le_sup hw) hv, e⟩)

/-! ## The mean number -/

/-- An event which reads the marks only at short addresses is measurable. -/
lemma measurableSet_of_dep (Q : (List (Fin 2) → Mark d) → Prop) (n : ℕ)
    (hQ : ∀ ω ω', (∀ w : List (Fin 2), w.length ≤ n → ω w = ω' w) → (Q ω ↔ Q ω')) :
    MeasurableSet {ω | Q ω} := by
  classical
  have : Finite {w : List (Fin 2) | w.length ≤ n} := (List.finite_length_le _ n).to_subtype
  let R : (List (Fin 2) → Mark d) → ({w : List (Fin 2) | w.length ≤ n} → Mark d) :=
    fun ω w => ω w
  let E : ({w : List (Fin 2) | w.length ≤ n} → Mark d) → (List (Fin 2) → Mark d) :=
    fun g w => if hw : w.length ≤ n then g ⟨w, hw⟩ else (false, false, 0)
  have hR : Measurable R := measurable_pi_iff.2 fun w => measurable_pi_apply (w : List (Fin 2))
  have e : {ω | Q ω} = R ⁻¹' {g | Q (E g)} := by
    ext ω
    refine hQ _ _ fun w hw => ?_
    simp only [E, R, dite_eq_left hw]
  rw [e]
  exact hR (Set.to_countable _).measurableSet

lemma meanSize_eq_tsum (lam α r : ℝ) [∀ ω w, Decidable (Visited (d := d) h ω w)] :
    meanSize d lam α h r = ∑' w : List (Fin 2), markLaw d lam α r {ω | Visited h ω w} := by
  have hn : ∀ n, MeasurableSet {ω : List (Fin 2) → Mark d | (st h ω n).2 ≠ []} := fun n =>
    measurableSet_of_dep _ n fun ω ω' e => by rw [st_congr n e]
  have hw : ∀ w, MeasurableSet {ω : List (Fin 2) → Mark d | Visited h ω w} := by
    intro w
    have e : {ω : List (Fin 2) → Mark d | Visited h ω w}
        = ⋃ n, {ω | ∃ v ∈ (st h ω n).1, v.addr = w} := by
      ext ω
      rw [Set.mem_iUnion]
      rfl
    rw [e]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_of_dep _ n fun ω ω' e => by rw [st_congr n e]
  change (∑' n : ℕ, markLaw d lam α r {ω | (st h ω n).2 ≠ []}) = _
  simp_rw [← lintegral_indicator_one (hn _), ← lintegral_indicator_one (hw _)]
  rw [← lintegral_tsum fun n => (measurable_one.indicator (hn n)).aemeasurable,
    ← lintegral_tsum fun w => (measurable_one.indicator (hw w)).aemeasurable]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  exact tsum_steps ω

/-- **`meanSize` is the sum of `depthMean` over the depths.** -/
theorem meanSize_eq (hT : TreeMarkPiece) (hh : 1 ≤ h) {lam α r δ : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hP : IsStepLaw (fun x : Site d => stepP α x) δ) :
    meanSize d lam α h r
        = ∑' m, ENNReal.ofReal (depthMean (fun x : Site d => stepP α x) (sOf lam) r 1 h m) ∧
      ∀ m, 0 ≤ depthMean (fun x : Site d => stepP α x) (sOf lam) r 1 h m := by
  classical
  have := Short.MarkLaws.coin_prob hr.1 hr.2
  have := Short.MarkLaws.coin_prob (p := sOf lam) (div_nonneg hlam.le (by linarith))
    ((div_le_one (by linarith)).2 (by linarith))
  have := Short.StepLawFacts.prob (d := d) α hP.1 hP.2.1
  have : IsProbabilityMeasure (markLaw d lam α r) := by
    unfold markLaw
    infer_instance
  have hm := hT d h hh lam α r δ hlam hr hP
  refine ⟨?_, fun m => ?_⟩
  swap
  · rw [hm m]
    exact Finset.sum_nonneg fun _ _ => measureReal_nonneg
  rw [meanSize_eq_tsum, ← List.equivSigmaTuple.symm.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun m => ?_
  rw [tsum_fintype, hm m, ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
  exact Finset.sum_congr rfl fun w _ => (ofReal_measureReal).symm

end ArwLongrange.TreeCrit
