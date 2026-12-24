/-
Steps which nothing else reads (line 144). If a measurable set of marks does not depend on the marks
at `l` distinct addresses, then on this set the sum of the `l` steps there has the law of the `l`-th
convolution power of the step law.
-/
import LongRange.Model.WalkConv
import LongRange.Tree.TreeMarkPiece

open MeasureTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace Coinc

variable {d : ℕ}

/-! ## Functions of finitely many marks -/

/-- The addresses of length at most `j`. -/
def words (j : ℕ) : Finset (List (Fin 2)) :=
  (Finset.range (j + 1)).biUnion fun l => (Finset.univ : Finset (Fin l → Fin 2)).image List.ofFn

lemma mem_words {j : ℕ} {w : List (Fin 2)} : w ∈ words j ↔ w.length ≤ j := by
  simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨l, hl, f, rfl⟩
    rw [List.length_ofFn]; omega
  · exact fun h => ⟨w.length, by omega, fun i => w[i], by simp⟩

lemma card_words (j : ℕ) : (words j).card ≤ 2 ^ (j + 1) := by
  have h : ∀ n : ℕ, ∑ l ∈ Finset.range n, 2 ^ l ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  refine (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ => ?_)).trans (h _)
  exact Finset.card_image_le.trans_eq (by simp)

/-- A function of finitely many marks is measurable. -/
lemma measurable_of_marks {β : Type*} [MeasurableSpace β] (F : Finset (List (Fin 2)))
    (f : (List (Fin 2) → Mark d) → β) (hf : ∀ ω ω', (∀ c ∈ F, ω c = ω' c) → f ω = f ω') :
    Measurable f := by
  let ext : (F → Mark d) → List (Fin 2) → Mark d := fun v c =>
    if h : c ∈ F then v ⟨c, h⟩ else (false, false, 0)
  have e : f = (f ∘ ext) ∘ fun ω (c : F) => ω c.1 := by
    funext ω
    exact hf _ _ fun c hc => by simp [ext, hc]
  rw [e]
  exact (measurable_of_countable _).comp
    (measurable_pi_iff.2 fun c => measurable_pi_apply c.1)

/-! ## The steps at unread addresses -/

variable (ν : Measure (Mark d)) [IsProbabilityMeasure ν] (p : Site d → ℝ≥0∞)
  (hp : ∀ z, ν {m | m.2.2 = z} = p z)

include hp

lemma one_step (c : List (Fin 2)) (A : Set (List (Fin 2) → Mark d)) (hA : MeasurableSet A)
    (hinv : ∀ ω m, Function.update ω c m ∈ A ↔ ω ∈ A) (z : Site d) :
    Measure.infinitePi (fun _ : List (Fin 2) => ν) (A ∩ {ω | (ω c).2.2 = z})
      = Measure.infinitePi (fun _ : List (Fin 2) => ν) A * p z := by
  have hB : MeasurableSet {m : Mark d | m.2.2 = z} :=
    (measurable_snd.comp measurable_snd) (measurableSet_singleton z)
  have hmp := TreeMark.measurePreserving_update_infinitePi (fun _ : List (Fin 2) => ν) c
  have hm : MeasurableSet (A ∩ {ω : List (Fin 2) → Mark d | (ω c).2.2 = z}) :=
    hA.inter (hB.preimage (measurable_pi_apply c))
  have e : (fun q : (List (Fin 2) → Mark d) × Mark d => Function.update q.1 c q.2) ⁻¹'
      (A ∩ {ω | (ω c).2.2 = z}) = A ×ˢ {m | m.2.2 = z} := by
    ext ⟨ω, m⟩
    simp [hinv]
  rw [← hmp.measure_preimage hm.nullMeasurableSet, e, Measure.prod_prod, hp]

lemma fresh_steps (C : List (List (Fin 2))) (hC : C.Nodup) :
    ∀ A : Set (List (Fin 2) → Mark d), MeasurableSet A →
      (∀ c ∈ C, ∀ ω m, Function.update ω c m ∈ A ↔ ω ∈ A) → ∀ y : Site d,
      Measure.infinitePi (fun _ : List (Fin 2) => ν)
          (A ∩ {ω | (C.map fun c => (ω c).2.2).sum = y})
        = WalkConv.E p C.length y * Measure.infinitePi (fun _ : List (Fin 2) => ν) A := by
  induction C with
  | nil =>
    intro A _ _ y
    by_cases hy : y = 0
    · simp [WalkConv.E, hy]
    · simp [WalkConv.E, hy, Ne.symm hy]
  | cons c C ih =>
    intro A hA hinv y
    rw [List.nodup_cons] at hC
    set μ := Measure.infinitePi (fun _ : List (Fin 2) => ν) with hμ
    set Az : Site d → Set (List (Fin 2) → Mark d) := fun z => A ∩ {ω | (ω c).2.2 = z} with hAz
    have hstep : ∀ c' : List (Fin 2), Measurable fun ω : List (Fin 2) → Mark d => (ω c').2.2 :=
      fun c' => measurable_snd.comp (measurable_snd.comp (measurable_pi_apply c'))
    have hsum : Measurable fun ω : List (Fin 2) → Mark d => (C.map fun c => (ω c).2.2).sum := by
      clear ih hC hinv
      induction C with
      | nil => simp
      | cons a C ih => simp only [List.map_cons, List.sum_cons]; exact (hstep a).add ih
    have hAzm : ∀ z, MeasurableSet (Az z) := fun z =>
      hA.inter ((hstep c) (measurableSet_singleton z))
    have hsplit : A ∩ {ω | ((c :: C).map fun c => (ω c).2.2).sum = y}
        = ⋃ z, Az z ∩ {ω | (C.map fun c => (ω c).2.2).sum = y - z} := by
      ext ω
      simp only [List.map_cons, List.sum_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iUnion, hAz]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(ω c).2.2, ⟨h1, rfl⟩, eq_sub_of_add_eq' h2⟩
      · rintro ⟨z, ⟨h1, h2⟩, h3⟩
        exact ⟨h1, by rw [h2, h3, add_sub_cancel]⟩
    rw [hsplit, measure_iUnion]
    rotate_left
    · intro z z' hzz
      refine Set.disjoint_left.2 fun ω h h' => hzz ?_
      exact h.1.2.symm.trans h'.1.2
    · exact fun z => (hAzm z).inter (hsum (measurableSet_singleton _))
    have each : ∀ z, μ (Az z ∩ {ω | (C.map fun c => (ω c).2.2).sum = y - z})
        = p z * WalkConv.E p C.length (y - z) * μ A := by
      intro z
      rw [ih hC.2 (Az z) (hAzm z) (fun c' hc' ω m => ?_) (y - z)]
      · rw [hAz, one_step ν p hp c A hA (hinv c (List.mem_cons_self ..)) z]
        ring
      · have hne : c ≠ c' := fun h => hC.1 (h ▸ hc')
        simp only [hAz, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.update_of_ne hne,
          hinv c' (List.mem_cons_of_mem _ hc')]
    simp only [each]
    rw [ENNReal.tsum_mul_right]
    rfl

/-- The sum over the values of the data `x`, which decide which addresses are unread. -/
lemma fresh_le {X : Type*} [Countable X] (g : (List (Fin 2) → Mark d) → Option X)
    (hg : ∀ x, MeasurableSet {ω | g ω = some x}) (C : X → List (List (Fin 2)))
    (Y : X → (List (Fin 2) → Mark d) → Site d) (hY : ∀ x, Measurable (Y x)) (l : ℕ)
    (B : ℝ≥0∞) (hB : ∀ y, WalkConv.E p l y ≤ B)
    (hC : ∀ x ω, g ω = some x → (C x).Nodup ∧ (C x).length = l)
    (hinv : ∀ x ω, g ω = some x → ∀ c ∈ C x, ∀ ω' m,
      (g (Function.update ω' c m) = some x ↔ g ω' = some x) ∧
        Y x (Function.update ω' c m) = Y x ω') :
    Measure.infinitePi (fun _ : List (Fin 2) => ν)
      {ω | ∃ x, g ω = some x ∧ ((C x).map fun c => (ω c).2.2).sum = Y x ω} ≤ B := by
  set μ := Measure.infinitePi (fun _ : List (Fin 2) => ν) with hμ
  set F : X → Set (List (Fin 2) → Mark d) := fun x => {ω | g ω = some x} with hF
  set S : X → Set (List (Fin 2) → Mark d) :=
    fun x => F x ∩ {ω | ((C x).map fun c => (ω c).2.2).sum = Y x ω} with hS
  have each : ∀ x, μ (S x) ≤ B * μ (F x) := by
    intro x
    rcases Set.eq_empty_or_nonempty (F x) with h0 | ⟨ω₀, h0⟩
    · have : S x = ∅ := by rw [hS]; simp only [h0, Set.empty_inter]
      rw [this, measure_empty]
      exact zero_le
    obtain ⟨hnd, hlen⟩ := hC x ω₀ h0
    have hsub : S x ⊆ ⋃ y, (F x ∩ {ω | Y x ω = y}) ∩ {ω | ((C x).map fun c => (ω c).2.2).sum = y} :=
      fun ω h => Set.mem_iUnion.2 ⟨Y x ω, ⟨h.1, rfl⟩, h.2⟩
    have hYm : ∀ y, MeasurableSet (F x ∩ {ω | Y x ω = y}) := fun y =>
      (hg x).inter (hY x (measurableSet_singleton y))
    have hdisj : Pairwise (Function.onFun Disjoint fun y => F x ∩ {ω | Y x ω = y}) :=
      fun y y' hyy => Set.disjoint_left.2 fun ω h h' => hyy (h.2.symm.trans h'.2)
    calc μ (S x) ≤ ∑' y, μ ((F x ∩ {ω | Y x ω = y})
          ∩ {ω | ((C x).map fun c => (ω c).2.2).sum = y}) :=
          (measure_mono hsub).trans (measure_iUnion_le _)
      _ ≤ ∑' y, B * μ (F x ∩ {ω | Y x ω = y}) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          rw [fresh_steps ν p hp (C x) hnd _ (hYm y) (fun c hc ω' m => ?_) y, hlen]
          · exact mul_le_mul_left (hB y) _
          · obtain ⟨h1, h2⟩ := hinv x ω₀ h0 c hc ω' m
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hF, h1, h2]
      _ ≤ B * μ (F x) := by
          rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj hYm]
          exact mul_le_mul_right (measure_mono (Set.iUnion_subset fun y => Set.inter_subset_left)) _
  have hsub : {ω | ∃ x, g ω = some x ∧ ((C x).map fun c => (ω c).2.2).sum = Y x ω} ⊆ ⋃ x, S x :=
    fun ω ⟨x, h⟩ => Set.mem_iUnion.2 ⟨x, h⟩
  have hdisj : Pairwise (Function.onFun Disjoint F) := fun x x' hxx =>
    Set.disjoint_left.2 fun ω h h' => hxx (Option.some_injective _ (h.symm.trans h'))
  calc μ {ω | ∃ x, g ω = some x ∧ ((C x).map fun c => (ω c).2.2).sum = Y x ω}
      ≤ ∑' x, μ (S x) := (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' x, B * μ (F x) := ENNReal.tsum_le_tsum each
    _ ≤ B := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj hg]
        exact (mul_le_mul_right prob_le_one B).trans_eq (mul_one B)

end Coinc
end StageB
end ArwLongrange
