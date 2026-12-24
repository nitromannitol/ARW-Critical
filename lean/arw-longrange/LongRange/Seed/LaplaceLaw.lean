/-
`1 - exp (-z J)` of the particle system against that of the tree with lookback `h`: both are cut at
a level `N`; the cut variable of the particle system has the law of the size of the exploration with
full lookback, which the coupling compares with the lookback `h`.

Text: line 159.
-/
import LongRange.Seed.LaplaceCut
import LongRange.Model.MeasurablePiece

open MeasureTheory ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange.StageB.Laplace

variable {d : ℕ} {lam α r : ℝ}

/-! ## Measurability on the side of the tree -/

lemma measurable_size (K : Set (Site d)) (h n : ℕ) :
    Measurable fun ω : List (Fin 2) → Mark d => sizeAfter K h n (rootZero ω) :=
  measurable_to_countable' fun k => measurable_rootZero
    (measurableSet_after K h n {e | e.1.length + e.2.length = k})

/-- The number of jumps of the tree with lookback which grows with the number of steps. -/
noncomputable def fullJ (ω : List (Fin 2) → Mark d) : ℕ∞ :=
  ⨆ m : ℕ, ((sizeAfter Set.univ m m ω - 1 : ℕ) : ℕ∞)

lemma measurable_fullJ : Measurable fun ω : List (Fin 2) → Mark d => fullJ (rootZero ω) :=
  measurable_sup _ fun m => (Measurable.of_discrete (f := fun k : ℕ => k - 1)).comp
    (measurable_size _ m m)

lemma measurable_treeJ (K : Set (Site d)) (h : ℕ) :
    Measurable fun ω : List (Fin 2) → Mark d => treeJ K h (rootZero ω) :=
  measurable_sup _ fun m => (Measurable.of_discrete (f := fun k : ℕ => k - 1)).comp
    (measurable_size K h m)

lemma cut_fullJ (N : ℕ) (ω : List (Fin 2) → Mark d) :
    cut N (fullJ ω) = min (sizeAfter Set.univ (N + 1) (N + 1) ω - 1) N := by
  rw [cut, fullJ, min_sup Set.univ (N + 1) N (fun m => m) ω
    fun m n h1 h2 => after_lookback _ _ h1 h2, ENat.toNat_natCast]

lemma cut_treeJ (h N : ℕ) (ω : List (Fin 2) → Mark d) :
    cut N (treeJ Set.univ h ω) = min (sizeAfter Set.univ h (N + 1) ω - 1) N := by
  rw [cut, treeJ, min_sup Set.univ h N (fun _ => h) ω fun _ _ _ _ => rfl, ENat.toNat_natCast]

/-- The number of jumps of the particle system has the tails of the tree with full lookback. -/
lemma tail_eq (hA : ActualPiece) (hd : 1 ≤ d) (hlam : 0 < lam) (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    (law d lam α r).real {η | ((i + 1 : ℕ) : ℕ∞) ≤ J η}
      = (markLaw d lam α r).real {ω | ((i + 1 : ℕ) : ℕ∞) ≤ fullJ (rootZero ω)} := by
  have h := hA d hd lam hlam α hα r hr (i + 1) 0
  have e1 : {η : Env d | ((i + 1 : ℕ) : ℕ∞) ≤ J η ∧ ((0 : ℕ) : ℕ∞) ≤ R η}
      = {η | ((i + 1 : ℕ) : ℕ∞) ≤ J η} := by
    ext η
    simp
  have e2 : {ω : List (Fin 2) → Mark d |
        (∃ m, i + 1 + 1 ≤ sizeAfter Set.univ m m (rootZero ω)) ∧
        ∃ m, 0 ≤ sitesAfter Set.univ m m (rootZero ω)}
      = {ω | ((i + 1 : ℕ) : ℕ∞) ≤ fullJ (rootZero ω)} := by
    ext ω
    have key : ((i + 1 : ℕ) : ℕ∞) ≤ fullJ (rootZero ω)
        ↔ ∃ m, i + 1 + 1 ≤ sizeAfter Set.univ m m (rootZero ω) := by
      rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top _), fullJ, lt_iSup_iff]
      refine exists_congr fun m => ?_
      rw [Nat.cast_lt]
      omega
    change _ ∧ _ ↔ ((i + 1 : ℕ) : ℕ∞) ≤ fullJ (rootZero ω)
    rw [key]
    exact and_iff_left ⟨0, Nat.zero_le _⟩
  rwa [e1, e2] at h

/-- **The particle system against the tree with lookback `h`**, both after cutting at `N`. -/
lemma compare (hA : ActualPiece) (hd : 1 ≤ d) (hlam : 0 < lam) (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hr : r ∈ Set.Icc (0 : ℝ) 1) [IsProbabilityMeasure (stepLaw d α)] (h N : ℕ) {z : ℝ}
    (hz : 0 ≤ z) :
    |(∫ η, (1 - lapl z (J η)) ∂law d lam α r)
        - ∫ ω, (1 - lapl z (treeJ Set.univ h (rootZero ω))) ∂markLaw d lam α r|
      ≤ 2 * Real.exp (-(z * N))
        + (markLaw d lam α r).real {ω | after Set.univ h (N + 1) (rootZero ω)
            ≠ after Set.univ (N + 1) (N + 1) (rootZero ω)} := by
  have := law_prob (d := d) (α := α) hlam hr
  have := mark_prob (d := d) (α := α) hlam hr
  have hJ : Measurable (J (d := d)) := (ArwLongrange.MeasurablePiece_holds.2.2 d).1
  -- cutting
  have cutting : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℕ∞), Measurable X →
      |(∫ ω, (1 - lapl z (X ω)) ∂μ) - ∫ ω, gain z (cut N (X ω)) ∂μ| ≤ Real.exp (-(z * N)) := by
    intro Ω _ μ _ X hX
    have m1 : Measurable fun ω => 1 - lapl z (X ω) :=
      (Measurable.of_discrete (f := fun x : ℕ∞ => 1 - lapl z x)).comp hX
    have m2 : Measurable fun ω => gain z (cut N (X ω)) :=
      (Measurable.of_discrete (f := fun x : ℕ∞ => gain z (cut N x))).comp hX
    have i2 : Integrable (fun ω => gain z (cut N (X ω))) μ :=
      Integrable.of_bound m2.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        have := gain_mem hz (cut N (X ω))
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]
        exact this.2)
    have i1 : Integrable (fun ω => 1 - lapl z (X ω)) μ := by
      refine Integrable.of_bound m1.aestronglyMeasurable 2 (ae_of_all _ fun ω => ?_)
      have h1 := abs_sub_gain hz N (X ω)
      have h2 := gain_mem hz (cut N (X ω))
      have h3 : Real.exp (-(z * N)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hz (Nat.cast_nonneg _)))
      rw [abs_le] at h1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h2.1, h2.2, h1.1, h1.2]
    rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := Real.exp (-(z * N)))
      (ae_of_all _ fun ω => ?_)).trans (by rw [probReal_univ, mul_one])
    rw [Real.norm_eq_abs]
    exact abs_sub_gain hz N (X ω)
  have c1 := cutting (law d lam α r) J hJ
  have c2 := cutting (markLaw d lam α r) (fun ω => treeJ Set.univ h (rootZero ω))
    (measurable_treeJ _ h)
  -- the law of the cut variable
  have hlaw : ∫ η, gain z (cut N (J η)) ∂law d lam α r
      = ∫ ω, gain z (cut N (fullJ (rootZero ω))) ∂markLaw d lam α r := by
    rw [integral_cut (law d lam α r) J N (gain z) fun i =>
        hJ (MeasurableSet.of_discrete (s := Set.Ici (i : ℕ∞))),
      integral_cut (markLaw d lam α r) (fun ω => fullJ (rootZero ω)) N (gain z) fun i =>
        measurable_fullJ (MeasurableSet.of_discrete (s := Set.Ici (i : ℕ∞)))]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [tail_eq hA hd hlam hα hr]
  -- the two lookbacks
  set D : Set (List (Fin 2) → Mark d) := {ω | after Set.univ h (N + 1) (rootZero ω)
    ≠ after Set.univ (N + 1) (N + 1) (rootZero ω)} with hD
  have hDm : MeasurableSet D := by
    have e : D = (⋃ e : Exploration d, {ω | after Set.univ h (N + 1) (rootZero ω) = e}
        ∩ {ω | after Set.univ (N + 1) (N + 1) (rootZero ω) = e})ᶜ := by
      ext ω
      simp [hD, eq_comm]
    rw [e]
    exact (MeasurableSet.iUnion fun e =>
      (measurable_rootZero (measurableSet_after _ _ _ {e})).inter
        (measurable_rootZero (measurableSet_after _ _ _ {e}))).compl
  have c3 : |(∫ ω, gain z (cut N (fullJ (rootZero ω))) ∂markLaw d lam α r)
      - ∫ ω, gain z (cut N (treeJ Set.univ h (rootZero ω))) ∂markLaw d lam α r|
      ≤ (markLaw d lam α r).real D := by
    have hi : ∀ X : (List (Fin 2) → Mark d) → ℕ∞, Measurable X →
        Integrable (fun ω => gain z (cut N (X ω))) (markLaw d lam α r) := fun X hX =>
      Integrable.of_bound
        ((Measurable.of_discrete (f := fun x : ℕ∞ => gain z (cut N x))).comp
          hX).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
            have := gain_mem hz (cut N (X ω))
            rw [Real.norm_eq_abs, abs_of_nonneg this.1]
            exact this.2)
    rw [← integral_sub (hi _ measurable_fullJ) (hi _ (measurable_treeJ _ h)), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := D.indicator fun _ => (1 : ℝ))
      ((integrable_const _).indicator hDm) (ae_of_all _ fun ω => ?_)).trans_eq ?_
    · by_cases hω : ω ∈ D
      · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_le]
        have a := gain_mem hz (cut N (fullJ (rootZero ω)))
        have b := gain_mem hz (cut N (treeJ Set.univ h (rootZero ω)))
        constructor <;> linarith [a.1, a.2, b.1, b.2]
      · have e := not_not.1 hω
        have : cut N (fullJ (rootZero ω)) = cut N (treeJ Set.univ h (rootZero ω)) := by
          rw [cut_fullJ, cut_treeJ, sizeAfter, sizeAfter, e]
        rw [this, sub_self, norm_zero, Set.indicator_of_notMem hω]
    · rw [integral_indicator_const _ hDm, smul_eq_mul, mul_one]
  rw [hlaw] at c1
  have h1 := abs_le.1 c1
  have h2 := abs_le.1 c2
  have h3 := abs_le.1 c3
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end ArwLongrange.StageB.Laplace
