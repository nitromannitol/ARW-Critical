/-
Symmetry in final rotors: the measure of the bad scales (the good periods lemma, bad scales).
Four statements and the composition.
`badScaleWitness` turns a bad scale into `Witnessed`; this file bounds the area where many scales
are witnessed.
-/
import FinalRotors.Ready

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex MeasureTheory
open scoped ENNReal

/-- The unit torus as the half-open square; the probability of the text is `volume` on it. -/
def usq : Set ℂ := {lam : ℂ | 0 ≤ lam.re ∧ lam.re < 1 ∧ 0 ≤ lam.im ∧ lam.im < 1}

/-- The dyadic square of side `2^{-n}` that holds `lam`, by its integer corner. -/
noncomputable def dyadOf (n : ℕ) (lam : ℂ) : Z2 := ![⌊(2 : ℝ) ^ n * lam.re⌋, ⌊(2 : ℝ) ^ n * lam.im⌋]

/-- The dyadic square of side `2^{-n}` with corner `a`. -/
def dyad (n : ℕ) (a : Z2) : Set ℂ := {lam | dyadOf n lam = a}

/-- The union of the dyadic squares of side `2^{-n}` that meet `E`. -/
def enl (n : ℕ) (E : Set ℂ) : Set ℂ := {lam | ∃ z ∈ E, dyadOf n z = dyadOf n lam}

/-- The short vector condition. -/
def shortEv (i l : ℕ) (lam : ℂ) : Prop :=
  ∃ s : Z2, (2 : ℝ) ^ ((i : ℤ) - 1) < ‖toC s‖ ∧ ‖toC s‖ ≤ 2 ^ i ∧
    distZi (lam * (starRingEnd ℂ) (toC s)) ≤ (2 : ℝ) ^ (-(l : ℤ))

/-- The scale `j` lies in a fixed-factor enlargement of an interval `[i, l]` with the short vector condition: the
conclusion of `badScaleWitness`. -/
def Witnessed (D j : ℕ) (lam : ℂ) : Prop :=
  ∃ i l : ℕ, i < l ∧ D - 4 ≤ l - i ∧ l ≤ j ∧ j ≤ l + (l - i) ∧ shortEv i l lam

/-- The intervals of the family are apart from each other. -/
def Apart (F : Finset (ℕ × ℕ)) : Prop := ∀ p ∈ F, ∀ p' ∈ F, p ≠ p' → p.2 < p'.1 ∨ p'.2 < p.1

/-- With the constant named: the bound on one dyadic square of side `2^{-2i}`. -/
def CondBound (C : ℝ) : Prop :=
  ∀ i l : ℕ, i < l → ∀ a : Z2,
    volume (dyad (2 * i) a ∩ enl (2 * l) {lam | shortEv i l lam})
      ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(2 * ((l - i : ℕ) : ℤ)))) * volume (dyad (2 * i) a)

/-- Disks of radius `C 2^{-i-l}` about fractions with denominator of length at most
`2^i`, their centres `2^{-2i}` apart by cross multiplication. -/
def condProb : Prop := ∃ C : ℝ, 1 ≤ C ∧ CondBound C

/-- The bounds multiply when the intervals are disjoint and ordered. -/
def prodProb : Prop :=
  ∀ C : ℝ, 1 ≤ C → CondBound C → ∀ F : Finset (ℕ × ℕ), (∀ p ∈ F, p.1 < p.2) → Apart F →
    volume (usq ∩ {lam | ∀ p ∈ F, shortEv p.1 p.2 lam})
      ≤ ENNReal.ofReal (∏ p ∈ F, C * (2 : ℝ) ^ (-(2 * ((p.2 - p.1 : ℕ) : ℤ))))

/-- Greedy selection in decreasing order of length. -/
def greedy : Prop :=
  ∀ (B : Finset ℕ) (iv : ℕ → ℕ × ℕ),
    (∀ j ∈ B, (iv j).1 < (iv j).2 ∧ (iv j).2 ≤ j ∧ j ≤ (iv j).2 + ((iv j).2 - (iv j).1)) →
    ∃ T : Finset ℕ, T ⊆ B ∧
      (∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → (iv j).2 < (iv j').1 ∨ (iv j').2 < (iv j).1) ∧
      B.card ≤ 4 * ∑ j ∈ T, ((iv j).2 - (iv j).1)

open Classical in
/-- The lists of intervals: of length at least `D - 4`, apart, with ends at most `N` and total
length at least `m / 400`. -/
noncomputable def lists (D N m : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).powerset.filter fun F =>
    (∀ p ∈ F, p.1 < p.2 ∧ D - 4 ≤ p.2 - p.1) ∧ Apart F ∧ m ≤ 400 * ∑ p ∈ F, (p.2 - p.1)

/-- The union bound over the lists. The ends are bounded by `N ≤ 4m`. -/
def listSum : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ D0 : ℕ, ∀ D : ℕ, D0 ≤ D → ∀ m N : ℕ, 1 ≤ m → N ≤ 4 * m →
    ∑ F ∈ lists D N m, ∏ p ∈ F, C * (2 : ℝ) ^ (-(2 * ((p.2 - p.1 : ℕ) : ℤ)))
      ≤ (2 : ℝ) ^ (-((m : ℝ) / 800))

open Classical in
/-- Fewer than `m / 100` of `m` consecutive scales are witnessed, except on a set of area
exponentially small in `m`. -/
def badMeasure : Prop :=
  ∃ D0 : ℕ, 8 ≤ D0 ∧ ∀ D : ℕ, D0 ≤ D → ∀ j0 m : ℕ, 1 ≤ m → j0 + m ≤ 4 * m →
    volume {lam ∈ usq | m ≤ 100 * ((Finset.Ico j0 (j0 + m)).filter fun j => Witnessed D j lam).card}
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((m : ℝ) / 800)))

theorem badMeasure_of (h1 : condProb) (h2 : prodProb) (h3 : greedy) (h4 : listSum) : badMeasure := by
  classical
  obtain ⟨C, hC, hcond⟩ := h1
  obtain ⟨D0, hD0⟩ := h4 C hC
  refine ⟨max D0 8, le_max_right _ _, fun D hD j0 m hm hjm => ?_⟩
  set N := j0 + m with hN
  have hsub : {lam ∈ usq | m ≤ 100 * ((Finset.Ico j0 (j0 + m)).filter fun j => Witnessed D j lam).card}
      ⊆ ⋃ F ∈ lists D N m, (usq ∩ {lam | ∀ p ∈ F, shortEv p.1 p.2 lam}) := by
    rintro lam ⟨hu, hcard⟩
    set B := (Finset.Ico j0 (j0 + m)).filter fun j => Witnessed D j lam with hB
    have hw : ∀ j ∈ B, ∃ p : ℕ × ℕ, p.1 < p.2 ∧ D - 4 ≤ p.2 - p.1 ∧ p.2 ≤ j ∧ j ≤ p.2 + (p.2 - p.1)
        ∧ shortEv p.1 p.2 lam := by
      intro j hj
      obtain ⟨i, l, h⟩ := (Finset.mem_filter.1 hj).2
      exact ⟨(i, l), h⟩
    choose! iv hiv using hw
    obtain ⟨T, hT, hap, hlen⟩ := h3 B iv fun j hj => ⟨(hiv j hj).1, (hiv j hj).2.2.1, (hiv j hj).2.2.2.1⟩
    have hinj : Set.InjOn iv T := by
      intro j hj j' hj' he
      by_contra hne
      have h := hap j hj j' hj' hne
      rw [he] at h
      have := (hiv j' (hT hj')).1
      omega
    have hmem : T.image iv ∈ lists D N m := by
      rw [lists, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
        have h := hiv j (hT hj)
        have hjN := (Finset.mem_Ico.1 (Finset.mem_filter.1 (hT hj)).1).2
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        obtain ⟨h1', _, h3', _⟩ := h
        omega
      · intro p hp
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
        exact ⟨(hiv j (hT hj)).1, (hiv j (hT hj)).2.1⟩
      · intro p hp p' hp' hne
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hp'
        exact hap j hj j' hj' fun h => hne (by rw [h])
      · rw [Finset.sum_image hinj]
        omega
    refine Set.mem_biUnion hmem ⟨hu, fun p hp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    exact (hiv j (hT hj)).2.2.2.2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hbound : ∀ F ∈ lists D N m, volume (usq ∩ {lam | ∀ p ∈ F, shortEv p.1 p.2 lam})
      ≤ ENNReal.ofReal (∏ p ∈ F, C * (2 : ℝ) ^ (-(2 * ((p.2 - p.1 : ℕ) : ℤ)))) := by
    intro F hF
    rw [lists, Finset.mem_filter] at hF
    exact h2 C hC hcond F (fun p hp => (hF.2.1 p hp).1) hF.2.2.1
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun F _ => Finset.prod_nonneg fun p _ =>
    mul_nonneg (le_trans zero_le_one hC) (zpow_nonneg zero_le_two _)]
  exact ENNReal.ofReal_le_ofReal (hD0 D ((le_max_left _ _).trans hD) m N hm hjm)

end FinalRotors
