/-
Diagonal extraction: if the probabilities of the events `E R` do not decay exponentially in `R`,
there is a sequence of sample points in `E (R k)` which avoids every exponentially small family
from some index on.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
/-- A finite sum of exponentially small families is exponentially small. -/
private lemma expSmall_sum (T : ℕ → ℕ → Set Ω) (hT : ∀ i, ExpSmall P (T i)) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 1 ≤ R →
      ∑ i ∈ Finset.range k, P (T i R) ≤ ENNReal.ofReal (C * Real.exp (-c * R)) := by
  induction k with
  | zero => exact ⟨1, one_pos, 0, le_rfl, fun R _ => by simp⟩
  | succ k ih =>
    obtain ⟨c, hc, C, hC, h⟩ := ih
    obtain ⟨c', hc', C', h'⟩ := hT k
    refine ⟨min c c', lt_min hc hc', C + max C' 0, add_nonneg hC (le_max_right _ _), fun R hR => ?_⟩
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have e1 : C * Real.exp (-c * R) ≤ C * Real.exp (-(min c c') * R) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hR0
    have e2 : C' * Real.exp (-c' * R) ≤ max C' 0 * Real.exp (-(min c c') * R) := by
      refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hR0
    rw [Finset.sum_range_succ, add_mul,
      ENNReal.ofReal_add (mul_nonneg hC (Real.exp_pos _).le)
        (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
    exact add_le_add ((h R hR).trans (ENNReal.ofReal_le_ofReal e1))
      ((h' R hR).trans (ENNReal.ofReal_le_ofReal e2))

/-- If `E` is not exponentially small, then beyond every `N` some `E R` is more likely than the
union of finitely many exponentially small events. -/
private lemma exists_large (E : ℕ → Set Ω) (T : ℕ → ℕ → Set Ω) (hT : ∀ i, ExpSmall P (T i))
    (hE : ¬ ExpSmall P E) (k N : ℕ) :
    ∃ R : ℕ, N ≤ R ∧ 1 ≤ R ∧ ∑ i ∈ Finset.range k, P (T i R) < P (E R) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc, C, hC, h⟩ := expSmall_sum P T hT k
  refine hE ⟨c, hc, C + (P Set.univ).toReal * Real.exp (c * N), fun R hR => ?_⟩
  have hb : 0 ≤ (P Set.univ).toReal * Real.exp (c * N) :=
    mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  by_cases hN : N ≤ R
  · refine (hcon R hN hR).trans ((h R hR).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (Real.exp_pos _).le
  · have hRN : (R : ℝ) ≤ N := by exact_mod_cast (not_le.1 hN).le
    have h1 : (1 : ℝ) ≤ Real.exp (c * N) * Real.exp (-c * R) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left hRN hc.le
      linarith
    have h2 : (P Set.univ).toReal
        ≤ (C + (P Set.univ).toReal * Real.exp (c * N)) * Real.exp (-c * R) := by
      have h3 := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := P Set.univ))
      have h4 : 0 ≤ C * Real.exp (-c * R) := mul_nonneg hC (Real.exp_pos _).le
      nlinarith
    calc P (E R) ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal (P Set.univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h2

theorem DiagExtract_holds : DiagExtract := by
  intro Ω _ P _ E T hT hE
  have h := exists_large P E T hT hE
  let R : ℕ → ℕ := fun k =>
    Nat.rec (h 1 0).choose (fun k r => (h (k + 2) (r + 1)).choose) k
  have hR : ∀ k, 1 ≤ R k ∧ ∑ i ∈ Finset.range (k + 1), P (T i (R k)) < P (E (R k)) := by
    intro k
    cases k with
    | zero => exact (h 1 0).choose_spec.2
    | succ k => exact (h (k + 2) (R k + 1)).choose_spec.2
  have hmono : StrictMono R :=
    strictMono_nat_of_lt_succ fun k => (h (k + 2) (R k + 1)).choose_spec.1
  have hω : ∀ k, ∃ ω, ω ∈ E (R k) ∧ ∀ i ∈ Finset.range (k + 1), ω ∉ T i (R k) := by
    intro k
    by_contra hcon
    push Not at hcon
    have hsub : E (R k) ⊆ ⋃ i ∈ Finset.range (k + 1), T i (R k) := by
      intro ω hω
      obtain ⟨i, hi, hiT⟩ := hcon ω hω
      exact Set.mem_biUnion hi hiT
    exact ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).not_gt (hR k).2
  choose ω hω1 hω2 using hω
  refine ⟨R, hmono, fun k => (hR k).1, ω, hω1, fun i => ?_⟩
  filter_upwards [eventually_ge_atTop i] with k hk
  exact hω2 k i (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

end ArwPoint
