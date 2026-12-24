/-
The split of the step law (line 165). The inequality of measures is checked point by point: a short
step is reached by no long jump from the box, and any other point by at most one long jump with a
central offset, whose mass the long-jump component bounds.
-/
import LongRange.StageBBox
import LongRange.StepLaw
import LongRange.WalkMassPiece

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB

variable {d : ℕ}

private lemma le_of_points {μ ν : Measure (Site d)} (h : ∀ y, μ {y} ≤ ν {y}) : μ ≤ ν := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [← Measure.tsum_indicator_apply_singleton μ s hs,
    ← Measure.tsum_indicator_apply_singleton ν s hs]
  exact ENNReal.tsum_le_tsum fun y => Set.indicator_le_indicator (h y)

private lemma mem_central {M : ℕ} {b : Site d} :
    b ∈ central d M ↔ ∀ i, |b i| ≤ ((M / 8 : ℕ) : ℤ) := by
  simp only [central, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

private lemma card_central (M : ℕ) : (central d M).card = (2 * (M / 8) + 1) ^ d := by
  unfold central
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

/-- Two long jumps with central offsets which end at the same point are the same. -/
private lemma jump_unique {M : ℕ} (hM : 0 < M) {j j' b b' : Site d} (hb : b ∈ central d M)
    (hb' : b' ∈ central d M) (e : (M : ℤ) • j + b = (M : ℤ) • j' + b') : j = j' ∧ b = b' := by
  have hj : j = j' := by
    funext i
    have h1 := abs_le.1 (mem_central.1 hb i)
    have h2 := abs_le.1 (mem_central.1 hb' i)
    have e' : (M : ℤ) * j i + b i = (M : ℤ) * j' i + b' i := by
      simpa using congrFun e i
    by_contra hne
    have h3 : (M : ℤ) ≤ |(M : ℤ) * (j i - j' i)| := by
      rw [abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs (sub_ne_zero.2 hne))
    have h4 : (M : ℤ) * (j i - j' i) = b' i - b i := by rw [mul_sub]; omega
    have h5 : |b' i - b i| < (M : ℤ) := abs_lt.2 (by omega)
    rw [h4] at h3
    omega
  subst hj
  exact ⟨rfl, add_left_cancel e⟩

/-- A long jump from a point of the box is not a short step. -/
private lemma not_short {M L : ℕ} (hM : 8 ≤ M) (hL : 1 ≤ L) {a b j : Site d}
    (ha : ∀ i, 2 * |a i| ≤ (M : ℤ)) (hb : b ∈ central d M) (hj : j ≠ 0) :
    ¬ euclNorm ((M : ℤ) • j + b - a) ≤ (M : ℝ) / (100 * (L : ℝ)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hj
  set y : Site d := (M : ℤ) • j + b - a with hy
  have h1 : (M : ℤ) ≤ |(M : ℤ) * j i| := by
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hi)
  have h2 := mem_central.1 hb i
  have h3 := ha i
  have h4 : y i = (M : ℤ) * j i + b i - a i := by simp [hy]
  have h5 : 3 * (M : ℤ) ≤ 8 * |y i| := by
    have h6 : (M : ℤ) * j i = y i - b i + a i := by omega
    have h7 : |(M : ℤ) * j i| ≤ |y i| + |b i| + |a i| := by
      rw [h6]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    omega
  have h8 : |(y i : ℝ)| ≤ euclNorm y := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun i _ => sq_nonneg (y i : ℝ)) (Finset.mem_univ i))
  have h9 : 3 * (M : ℝ) ≤ 8 * |(y i : ℝ)| := by exact_mod_cast h5
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h10 : (M : ℝ) / (100 * (L : ℝ)) ≤ (M : ℝ) / 100 := by
    refine div_le_div_of_nonneg_left hM0.le (by norm_num) ?_
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  intro h
  linarith

theorem SplitStepPiece_holds : SplitStepPiece := by
  intro hC d hd
  obtain ⟨c₁, α₁, hc₁, hα₁, hcomp⟩ := hC d hd
  obtain ⟨-, c₀, C₀, hc₀, hcC, hmass⟩ := WalkMassPiece_holds d hd
  have hC₀ : 0 < C₀ := hc₀.trans_le hcC
  refine ⟨c₁, hc₁, fun c hc lam _ k _ => ?_⟩
  refine ⟨min α₁ (min (1 / 4) (1 / (16 * C₀))),
    lt_min hα₁ (lt_min (by norm_num) (by positivity)), fun α hα r _ a ha => ?_⟩
  have hα1 : α ≤ α₁ := hα.2.trans (min_le_left _ _)
  have hα4 : α ≤ 1 / 4 := hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα16 : α ≤ 1 / (16 * C₀) := hα.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hlo, hhi, hP, hsum⟩ := hmass α ⟨hα.1, hα4⟩
  have hε : 0 < eps d α := (mul_pos hc₀ hα.1).trans_le hlo
  have hε16 : eps d α ≤ 1 / 16 := by
    refine hhi.trans ?_
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * C₀)).1 hα16
    linarith
  set M := boxSide d k α with hMdef
  have hM : 8 ≤ M := by
    have h16 : (16 : ℝ) ≤ eps d α ^ (-(((4 * k + 10 : ℕ) : ℝ) / α)) := by
      rw [Real.rpow_neg hε.le, ← Real.inv_rpow hε.le]
      have h1 : (16 : ℝ) ≤ (eps d α)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hε]; simpa using hε16
      have h2 : (1 : ℝ) ≤ ((4 * k + 10 : ℕ) : ℝ) / α := by
        rw [one_le_div hα.1]
        have : (10 : ℝ) ≤ ((4 * k + 10 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 10 (4 * k)
        linarith
      calc (16 : ℝ) ≤ (eps d α)⁻¹ := h1
        _ = (eps d α)⁻¹ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) h1) h2
    have h8 : 8 ≤ ⌊eps d α ^ (-(((4 * k + 10 : ℕ) : ℝ) / α)) / 2⌋₊ :=
      Nat.le_floor (by push_cast at h16 ⊢; linarith)
    rw [hMdef, boxSide]
    omega
  have hL : 1 ≤ seedL d k α := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [seedL, Nat.ceil_eq_zero] at h
    exact absurd h (not_le.2 (pow_pos (inv_pos.2 hε) _))
  have hodd : Odd M := ⟨_, rfl⟩
  have := Short.StepLawFacts.prob α (fun x => (hP x).1) hsum
  set P := stepLaw d α with hPdef
  set U : Measure (Site d) :=
    ((central d M).card : ℝ≥0∞)⁻¹ • Measure.count.restrict (↑(central d M) : Set (Site d))
    with hU
  have hcard0 : ((central d M).card : ℝ≥0∞) ≠ 0 := by
    rw [card_central]; positivity
  have hUu : IsProbabilityMeasure U := by
    refine ⟨?_⟩
    rw [hU, Measure.smul_apply, Measure.restrict_apply_univ, Measure.count_apply_finset,
      smul_eq_mul, ENNReal.inv_mul_cancel hcard0 (ENNReal.natCast_ne_top _)]
  have hUc : U (↑(central d M) : Set (Site d))ᶜ = 0 := by
    rw [hU, Measure.smul_apply, Measure.restrict_apply .of_discrete, Set.compl_inter_self,
      measure_empty, smul_zero]
  have hU1 : ∀ b, U {b} ≤ ((central d M).card : ℝ≥0∞)⁻¹ := by
    intro b
    rw [hU, Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_right (zero_le)
      ((Measure.restrict_apply_le _ _).trans_eq (Measure.count_singleton b))
  set f : Site d × Site d → Site d := fun p => (M : ℤ) • p.1 + p.2 - a with hf
  have hlong : longLaw d α M a = (P.prod U).map f := rfl
  have hfm : Measurable f := Measurable.of_discrete
  have hsplit : ∀ y, longLaw d α M a {y}
      ≤ (P.prod U) (f ⁻¹' {y} ∩ Set.univ ×ˢ (↑(central d M) : Set (Site d))) := by
    intro y
    rw [hlong, Measure.map_apply hfm .of_discrete]
    have hsub : f ⁻¹' {y} ⊆ (f ⁻¹' {y} ∩ Set.univ ×ˢ (↑(central d M) : Set (Site d)))
        ∪ Set.univ ×ˢ (↑(central d M) : Set (Site d))ᶜ := by
      intro p hp
      by_cases h : p.2 ∈ central d M
      · exact Or.inl ⟨hp, Set.mem_univ _, h⟩
      · exact Or.inr ⟨Set.mem_univ _, h⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
    rw [Measure.prod_prod, hUc, mul_zero, add_zero]
  have hpoint : ∀ y, (P.restrict (shortSteps d k α)) {y}
      + ENNReal.ofReal (c * (M : ℝ) ^ (-α)) * longLaw d α M a {y} ≤ P {y} := by
    intro y
    set S := f ⁻¹' {y} ∩ Set.univ ×ˢ (↑(central d M) : Set (Site d)) with hS
    rcases Set.eq_empty_or_nonempty S with h0 | ⟨⟨j, b⟩, hjb, -, hb⟩
    · have : longLaw d α M a {y} = 0 :=
        le_antisymm ((hsplit y).trans_eq (by rw [← hS, h0, measure_empty])) zero_le
      rw [this, mul_zero, add_zero]
      exact Measure.restrict_apply_le _ _
    have hy : (M : ℤ) • j + b - a = y := hjb
    have hb' : b ∈ central d M := hb
    have hS1 : S ⊆ {j} ×ˢ {b} := by
      rintro ⟨j', b'⟩ ⟨h1, -, h2⟩
      have h3 : (M : ℤ) • j' + b' - a = y := h1
      obtain ⟨r1, r2⟩ := jump_unique (by omega) (show b' ∈ central d M from h2) hb'
        (sub_left_inj.1 (h3.trans hy.symm))
      exact ⟨r1, r2⟩
    have hmass' : longLaw d α M a {y} ≤ P {j} * ((central d M).card : ℝ≥0∞)⁻¹ := by
      refine (hsplit y).trans ((measure_mono hS1).trans ?_)
      rw [Measure.prod_prod]
      exact mul_le_mul_right (hU1 b) _
    by_cases hj : j = 0
    · have : longLaw d α M a {y} = 0 :=
        le_antisymm (hmass'.trans_eq
          (by rw [hj, hPdef, Short.StepLawFacts.zero, zero_mul])) zero_le
      rw [this, mul_zero, add_zero]
      exact Measure.restrict_apply_le _ _
    have hns : y ∉ shortSteps d k α := hy ▸ not_short hM hL ha hb' hj
    have hr0 : (P.restrict (shortSteps d k α)) {y} = 0 := by
      rw [Measure.restrict_apply .of_discrete, Set.singleton_inter_eq_empty.2 hns, measure_empty]
    rw [hr0, zero_add]
    refine (mul_le_mul_right hmass' _).trans ?_
    have hbM : ∀ i, 8 * |b i| ≤ (M : ℤ) := fun i => by
      have := mem_central.1 hb' i
      omega
    have key := hcomp α ⟨hα.1, hα1⟩ M hodd hM j hj a b ha hbM
    rw [hy] at key
    have hcardR : (((central d M).card : ℕ) : ℝ) = ((2 * (M / 8) + 1 : ℕ) : ℝ) ^ d := by
      rw [card_central, Nat.cast_pow]
    have hcpos : (0 : ℝ) < (central d M).card := by
      rw [card_central]; positivity
    rw [hPdef, Short.StepLawFacts.single, Short.StepLawFacts.single,
      ← ENNReal.ofReal_natCast (central d M).card, ← ENNReal.ofReal_inv_of_pos hcpos,
      ← ENNReal.ofReal_mul (hP j).1,
      ← ENNReal.ofReal_mul (mul_nonneg hc.1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ key)
    rw [hcardR, ← mul_assoc, ← div_eq_mul_inv]
    have := hc.2
    have := (hP j).1
    gcongr
  have hle : P.restrict (shortSteps d k α)
      + ENNReal.ofReal (c * (M : ℝ) ^ (-α)) • longLaw d α M a ≤ P :=
    le_of_points fun y => by
      rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact hpoint y
  refine ⟨?_, hle⟩
  have h1 := hle Set.univ
  have hu : longLaw d α M a Set.univ = 1 := by
    rw [hlong, Measure.map_apply hfm .univ, Set.preimage_univ, measure_univ]
  rw [Measure.add_apply, Measure.smul_apply, Measure.restrict_apply_univ, hu, smul_eq_mul,
    mul_one, measure_univ] at h1
  have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
  rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hc.1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
    ENNReal.toReal_one] at h2

end StageB
end ArwLongrange
