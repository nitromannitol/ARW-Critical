/-
Adaptive reading of independent coordinates: if a state reads each coordinate at most once and a
potential does not increase on the average at any read, then the mean of the potential after any
number of reads is at most its value at the start.
-/
import LongRange.ShortPieces
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace PotentialPiece

variable {ι S : Type} {X : ι → Type}

/-- One step of the run: a state which reads coordinate `i` moves according to that coordinate,
a state which reads nothing stays. -/
def readStep (next : S → Option ι) (f : S → ∀ i, X i → S) (ω : ∀ i, X i) (s : S) : S :=
  (next s).elim s fun i => f s i (ω i)

/-- The event that the run from `s` is at `u` after `T` steps is measurable. -/
lemma measurableSet_iterate [Countable S] [∀ i, MeasurableSpace (X i)] {next : S → Option ι}
    {f : S → ∀ i, X i → S}
    (hfib : ∀ s i, next s = some i → ∀ t, MeasurableSet {x | f s i x = t}) (T : ℕ) (s u : S) :
    MeasurableSet {ω : ∀ i, X i | (readStep next f ω)^[T] s = u} := by
  induction T generalizing s with
  | zero => simp only [Function.iterate_zero, id]; exact MeasurableSet.const _
  | succ T ih =>
    have e : {ω : ∀ i, X i | (readStep next f ω)^[T + 1] s = u}
        = ⋃ t, {ω | readStep next f ω s = t} ∩ {ω | (readStep next f ω)^[T] t = u} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Function.iterate_succ_apply, exists_eq_left']
    rw [e]
    refine MeasurableSet.iUnion fun t => MeasurableSet.inter ?_ (ih t)
    cases hs : next s with
    | none => simp only [readStep, hs, Option.elim]; exact MeasurableSet.const _
    | some i =>
      simp only [readStep, hs, Option.elim]
      exact measurable_pi_apply i (hfib s i hs t)

/-- A run from a state which has seen coordinate `i` does not depend on that coordinate. -/
lemma iterate_update [DecidableEq ι] {next : S → Option ι} {f : S → ∀ i, X i → S}
    {seen : S → Finset ι}
    (hnext : ∀ s i, next s = some i → i ∉ seen s ∧ ∀ x, insert i (seen s) ⊆ seen (f s i x))
    (T : ℕ) (s : S) (i : ι) (hi : i ∈ seen s) (ω : ∀ i, X i) (c : X i) :
    (readStep next f (Function.update ω i c))^[T] s = (readStep next f ω)^[T] s := by
  induction T generalizing s with
  | zero => rfl
  | succ T ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    cases hs : next s with
    | none =>
      have e : ∀ ω' : ∀ i, X i, readStep next f ω' s = s := fun ω' => by simp [readStep, hs]
      rw [e, e]
      exact ih s hi
    | some j =>
      have hj : j ≠ i := fun h => (hnext s j hs).1 (by subst h; exact hi)
      have e1 : readStep next f (Function.update ω i c) s = f s j (ω j) := by
        simp [readStep, hs, Function.update_of_ne hj]
      have e2 : readStep next f ω s = f s j (ω j) := by simp [readStep, hs]
      rw [e1, e2]
      exact ih _ ((hnext s j hs).2 _ (Finset.mem_insert_of_mem hi))

/-- Under the product measure, a function of coordinate `i` and a function which does not depend
on coordinate `i` are independent, so the mean of their product is the product of the means. -/
lemma lintegral_coord_mul [DecidableEq ι] [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) (g : X i → ℝ≥0∞) (hg : Measurable g)
    (k : (∀ j, X j) → ℝ≥0∞) (hk : Measurable k)
    (hloc : ∀ ω c, k (Function.update ω i c) = k ω) :
    ∫⁻ ω, g (ω i) * k ω ∂Measure.infinitePi μ
      = (∫⁻ x, g x ∂μ i) * ∫⁻ ω, k ω ∂Measure.infinitePi μ := by
  obtain ⟨c⟩ := nonempty_of_isProbabilityMeasure (μ i)
  set m : ι → MeasurableSpace (∀ j, X j) := fun j =>
    MeasurableSpace.comap (fun a => a j) inferInstance
  have hle : ∀ j, m j ≤ MeasurableSpace.pi := fun j => (measurable_pi_apply j).comap_le
  have hind : iIndep m (Measure.infinitePi μ) :=
    (iIndepFun_iff_iIndep _ _ _).1
      (iIndepFun_infinitePi (P := μ) (X := fun _ => id) fun _ => measurable_id)
  have key := indep_iSup_of_disjoint hle hind (disjoint_compl_right (a := ({i} : Set ι)))
  have hem : Measurable[⨆ j ∈ ({i} : Set ι)ᶜ, m j]
      fun a : ∀ j, X j => Function.update a i c := by
    refine @Measurable.of_eval _ _ _ (⨆ j ∈ ({i} : Set ι)ᶜ, m j) _ _ fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact measurable_const
    · simp only [Function.update_of_ne hj]
      exact Measurable.of_comap_le
        (le_iSup₂ (f := fun k (_ : k ∈ ({i} : Set ι)ᶜ) => m k) j hj)
  have hk' : Measurable[⨆ j ∈ ({i} : Set ι)ᶜ, m j] k := by
    have e : k = k ∘ fun a => Function.update a i c := funext fun a => (hloc a c).symm
    rw [e]
    exact hk.comp hem
  have hgi : Measurable[m i] fun ω : ∀ j, X j => g (ω i) := fun s hs => ⟨g ⁻¹' s, hg hs, rfl⟩
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (f := fun ω => g (ω i)) (g := k) (hle i) (iSup₂_le fun j _ => hle j)
    (indep_of_indep_of_le_left key (le_iSup₂ (f := fun k (_ : k ∈ ({i} : Set ι)) => m k) i rfl))
    hgi hk']
  congr 1
  exact (measurePreserving_eval_infinitePi μ i).lintegral_comp hg

/-- A function of `g y` is the sum over the values `t` of the indicator of `g y = t` times its
value at `t`. -/
lemma eq_tsum_fiber {Y : Type} (g : Y → S) (k : Y → S → ℝ≥0∞) (y : Y) :
    k y (g y) = ∑' t, ({t} : Set S).indicator 1 (g y) * k y t := by
  rw [tsum_eq_single (g y) fun t ht => by simp [Ne.symm ht]]
  simp

end PotentialPiece

open PotentialPiece in
/-- Adaptive reading: when each coordinate is read at most once and the potential does not
increase on the average at any read, its mean after `T` steps is at most its starting value. -/
theorem PotentialPiece_holds : PotentialPiece := by
  intro ι S _ _ _ X _ μ _ next f seen Φ h s₀ T
  let _ : MeasurableSpace S := ⊤
  change ∫⁻ ω, Φ ((readStep next f ω)^[T] s₀) ∂Measure.infinitePi μ ≤ Φ s₀
  induction T generalizing s₀ with
  | zero => simp
  | succ T ih =>
    simp only [Function.iterate_succ_apply]
    cases hs : next s₀ with
    | none =>
      have e : ∀ ω : ∀ i, X i, readStep next f ω s₀ = s₀ := fun ω => by simp [readStep, hs]
      simp only [e]
      exact ih s₀
    | some i =>
      obtain ⟨_, _, hfib, hmean⟩ := h s₀ i hs
      have e : ∀ ω : ∀ i, X i, readStep next f ω s₀ = f s₀ i (ω i) := fun ω => by
        simp [readStep, hs]
      simp only [e]
      have hR : ∀ t, Measurable fun ω : ∀ i, X i => Φ ((readStep next f ω)^[T] t) := fun t =>
        (measurable_from_top (f := Φ)).comp (measurable_to_countable' fun u =>
          measurableSet_iterate (fun s i hs => (h s i hs).2.2.1) T t u)
      have hf : Measurable (f s₀ i) := measurable_to_countable' fun u => hfib u
      let a : S → X i → ℝ≥0∞ := fun t x => ({t} : Set S).indicator 1 (f s₀ i x)
      have hma : ∀ t, Measurable (a t) := fun t =>
        (measurable_from_top (f := ({t} : Set S).indicator (1 : S → ℝ≥0∞))).comp hf
      have hterm : ∀ t, ∫⁻ ω, a t (ω i) * Φ ((readStep next f ω)^[T] t) ∂Measure.infinitePi μ
          ≤ (∫⁻ x, a t x ∂μ i) * Φ t := by
        intro t
        by_cases ht : i ∈ seen t
        · rw [lintegral_coord_mul μ i (a t) (hma t) _ (hR t) fun ω c => congrArg Φ
            (iterate_update (fun s i hs => ⟨(h s i hs).1, (h s i hs).2.1⟩) T t i ht ω c)]
          gcongr
          exact ih t
        · have h0 : ∀ x, a t x = 0 := fun x => Set.indicator_of_notMem (fun hx => ht (by
            rw [← Set.mem_singleton_iff.1 hx]
            exact (h s₀ i hs).2.1 x (Finset.mem_insert_self i _))) _
          simp [h0]
      calc ∫⁻ ω, Φ ((readStep next f ω)^[T] (f s₀ i (ω i))) ∂Measure.infinitePi μ
          = ∫⁻ ω, ∑' t, a t (ω i) * Φ ((readStep next f ω)^[T] t) ∂Measure.infinitePi μ :=
            lintegral_congr fun ω => eq_tsum_fiber (fun ω : ∀ i, X i => f s₀ i (ω i))
              (fun ω t => Φ ((readStep next f ω)^[T] t)) ω
        _ = ∑' t, ∫⁻ ω, a t (ω i) * Φ ((readStep next f ω)^[T] t) ∂Measure.infinitePi μ :=
            lintegral_tsum fun t =>
              (((hma t).comp (measurable_pi_apply i)).mul (hR t)).aemeasurable
        _ ≤ ∑' t, (∫⁻ x, a t x ∂μ i) * Φ t := ENNReal.tsum_le_tsum hterm
        _ = ∫⁻ x, ∑' t, a t x * Φ t ∂μ i := by
            rw [lintegral_tsum fun t => ((hma t).mul_const _).aemeasurable]
            exact tsum_congr fun t => (lintegral_mul_const _ (hma t)).symm
        _ = ∫⁻ x, Φ (f s₀ i x) ∂μ i :=
            lintegral_congr fun x => (eq_tsum_fiber (f s₀ i) (fun _ t => Φ t) x).symm
        _ ≤ Φ s₀ := hmean

end Short
end ArwLongrange
