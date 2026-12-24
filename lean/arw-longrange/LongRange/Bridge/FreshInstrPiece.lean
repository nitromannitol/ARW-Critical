/-
Whether instruction `j` of `x` is used does not depend on that instruction. A legal list which
topples `x` more than `j` times has a prefix which reads the instructions of `x` before `j` only and
then topples `x` once more, so the event is unchanged when instruction `j` of `x` is replaced.
Replacing one coordinate of a product by an independent copy keeps its law.
-/
import LongRange.StageBBridgeParts

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB

section Run

variable {V : Type} [DecidableEq V]

lemma fresh_snoc (s : MStacks V) (η : Conf V) (l : List V) (a : V) :
    mrun s η (l ++ [a]) = (move a (s a ((mrun s η l).2 a)) (mrun s η l).1,
      Function.update (mrun s η l).2 a ((mrun s η l).2 a + 1)) := by
  simp [mrun, List.foldl_append]

/-- Two stacks which agree except at `(x, j)` give the same run while `x` is toppled at most `j`
times. -/
lemma fresh_run {s s' : MStacks V} {x : V} {j : ℕ} (h : ∀ y i, (y, i) ≠ (x, j) → s' y i = s y i)
    (η : Conf V) (l : List V) (hl : l.count x ≤ j) :
    mrun s' η l = mrun s η l ∧ ∀ y, (mrun s η l).2 y = l.count y := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, fun y => rfl⟩
  | append_singleton l a ih =>
    rw [List.count_append] at hl
    obtain ⟨he, hc⟩ := ih (by omega)
    have hne : (a, l.count a) ≠ (x, j) := by
      intro e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [List.count_singleton_self] at hl
      omega
    refine ⟨?_, fun y => ?_⟩
    · rw [fresh_snoc, fresh_snoc, he, hc a, h _ _ hne]
    · rw [fresh_snoc, List.count_append]
      change Function.update (mrun s η l).2 a ((mrun s η l).2 a + 1) y = _
      by_cases hy : y = a
      · subst hy
        rw [Function.update_self, hc, List.count_singleton_self]
      · rw [Function.update_of_ne hy, hc, List.count_singleton, ite_eq_right (by simpa using Ne.symm hy),
          add_zero]

lemma fresh_prefix {θ : V → ℕ∞} {s : MStacks V} {η : Conf V} {l : List V} {a : V}
    (h : TLegal θ s η (l ++ [a])) : TLegal θ s η l := by
  intro k hk
  have := h k (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this

/-- A legal list with more than `j` topplings of `x` has a legal prefix which ends with toppling
number `j` of `x`, counted from zero. -/
lemma fresh_first {θ : V → ℕ∞} {s : MStacks V} {η : Conf V} {x : V} {j : ℕ} (l : List V)
    (hl : TLegal θ s η l) (hj : j < l.count x) :
    ∃ l', TLegal θ s η (l' ++ [x]) ∧ l'.count x = j := by
  induction l using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton l a ih =>
    by_cases h : j < l.count x
    · exact ih (fresh_prefix hl) h
    rw [List.count_append, List.count_singleton] at hj
    split_ifs at hj with ha
    · obtain rfl : a = x := by simpa using ha
      exact ⟨l, hl, by omega⟩
    · omega

/-- The event that `x` is toppled more than `j` times does not see instruction `j` of `x`. -/
lemma fresh_event {θ : V → ℕ∞} {s s' : MStacks V} {x : V} {j : ℕ}
    (h : ∀ y i, (y, i) ≠ (x, j) → s' y i = s y i) (η : Conf V)
    (hs : (j : ℕ∞) < odometer θ s η x) : (j : ℕ∞) < odometer θ s' η x := by
  unfold odometer at hs ⊢
  obtain ⟨l, hl⟩ := lt_iSup_iff.1 hs
  obtain ⟨hleg, hj⟩ := lt_iSup_iff.1 hl
  obtain ⟨l', h', hc⟩ := fresh_first l hleg (by exact_mod_cast hj)
  have hleg' : TLegal θ s' η (l' ++ [x]) := by
    intro k hk
    have hk' : k ≤ l'.length := by
      rw [List.length_append, List.length_singleton] at hk
      omega
    have hcount : ((l' ++ [x]).take k).count x ≤ j := by
      rw [List.take_append_of_le_length hk', ← hc]
      exact (List.take_sublist _ _).count_le _
    rw [(fresh_run h η _ hcount).1]
    exact h' k hk
  refine lt_of_lt_of_le ?_ (le_iSup₂ (l' ++ [x]) hleg')
  rw [List.count_append, List.count_singleton_self, hc]
  exact_mod_cast Nat.lt_succ_self j

end Run

/-- Replacing one coordinate of a product law by an independent copy keeps the law. -/
lemma fresh_resample {ι X : Type*} [DecidableEq ι] [MeasurableSpace X] (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (y : ι) :
    ((Measure.infinitePi μ).prod (μ y)).map (fun q => Function.update q.1 y q.2)
      = Measure.infinitePi μ := by
  have hm : Measurable fun q : (ι → X) × X => Function.update q.1 y q.2 := measurable_update'
  refine Measure.eq_infinitePi (μ := μ) fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun q : (ι → X) × X => Function.update q.1 y q.2) ⁻¹' Set.pi s t
      = Set.pi (s.erase y : Finset ι) t ×ˢ (if y ∈ s then t y else Set.univ) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · simpa [Function.update_of_ne hi.1] using h i hi.2
      · split_ifs with hy
        · simpa using h y hy
        · trivial
    · rintro ⟨h1, h2⟩ i hi
      by_cases hiy : i = y
      · subst hiy
        rw [Function.update_self]
        rwa [ite_eq_left hi] at h2
      · rw [Function.update_of_ne hiy]
        exact h1 i ⟨hiy, hi⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i]
  split_ifs with hy
  · exact Finset.prod_erase_mul s (fun i => μ i (t i)) hy
  · rw [measure_univ, mul_one, Finset.erase_eq_of_notMem hy]

theorem FreshInstrPiece_holds : FreshInstrPiece := by
  intro V _ _ N hN η x j M
  have : ∀ i, IsProbabilityMeasure (moveLaw N i) := fun i => (moveLawSpec_holds _ _ hN i).1
  set A : Set (MStacks V) := {s | (j : ℕ∞) < odometer (fun _ => 1) s η x} with hA
  have hAm : MeasurableSet A := by
    have h := ((MeasurablePiece_holds.1 V (MStacks V) (fun s => s) (fun _ => η)
      (fun y i m => by
        have h : Measurable fun s : MStacks V => s y i :=
          (measurable_pi_apply i).comp (measurable_pi_apply y)
        exact h (show MeasurableSet ({m} : Set (Move V)) from trivial))
      (fun _ _ => MeasurableSet.const _) (fun _ => 1)).1 x).1
    exact h (Set.to_countable (Set.Ioi (j : ℕ∞))).measurableSet
  refine ⟨hAm, ?_⟩
  -- the stacks as one product over the pairs of a site and a number
  set P := Measure.infinitePi fun p : V × ℕ => moveLaw N p.1 with hP
  set c : (V × ℕ → Move V) → MStacks V := ⇑(MeasurableEquiv.curry V ℕ (Move V)) with hc
  have hcm : Measurable c := (MeasurableEquiv.curry V ℕ (Move V)).measurable
  have hμ : moveMeasure N = P.map c := by
    rw [hP, hc]
    exact (Measure.infinitePi_map_curry fun (i : V) (_ : ℕ) => moveLaw N i).symm
  have hMm : MeasurableSet M := M.to_countable.measurableSet
  have hBm : MeasurableSet {s : MStacks V | s x j ∈ M} :=
    ((measurable_pi_apply j).comp (measurable_pi_apply x)) hMm
  change moveMeasure N (A ∩ {s | s x j ∈ M}) = moveMeasure N A * moveLaw N x M
  rw [hμ, Measure.map_apply hcm (hAm.inter hBm), Measure.map_apply hcm hAm]
  have hu : Measurable fun q : (V × ℕ → Move V) × Move V => Function.update q.1 (x, j) q.2 :=
    measurable_update'
  have hres : (P.prod (moveLaw N x)).map (fun q => Function.update q.1 (x, j) q.2) = P :=
    fresh_resample (fun p : V × ℕ => moveLaw N p.1) (x, j)
  conv_lhs => rw [← hres]
  rw [Measure.map_apply hu (hcm (hAm.inter hBm)), ← Measure.prod_prod]
  congr 1
  ext ⟨t, m⟩
  have hag : ∀ y i, (y, i) ≠ (x, j) → c (Function.update t (x, j) m) y i = c t y i :=
    fun y i h => Function.update_of_ne h _ _
  have hval : c (Function.update t (x, j) m) x j = m := Function.update_self _ _ _
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, hval, hA]
  exact and_congr_left' ⟨fresh_event (fun y i h => (hag y i h).symm) η, fresh_event hag η⟩

end StageB
end ArwLongrange
