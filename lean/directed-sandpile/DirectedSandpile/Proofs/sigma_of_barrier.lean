-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma one-event, part (iii) (l. 1073, 1091–1096).

-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- Lemma one-event (iii) (l. 1073, 1091–1096): a supersolution with quadratic growth puts
`(M, h)` into `Σ̄`. -/
theorem sigma_of_barrier (_hd : 1 ≤ d) (P : Measure (Config d)) (η : Config d)
    (hO : OneEvent P η) (M : SymMat d) (h : ℝ) (p : Rd d) (f : Pt d → ℤ)
    (hf : ∀ z : Pt d, 0 < z.1 → T f z + η z ≤ 2 * (d : ℤ))
    (hb : ∃ K : ℝ, ∀ z : Pt d, 0 ≤ z.1 →
      |(f z : ℝ) - quadQ M h z - inner ℝ p (toRd z.2)| ≤ K) : (M, h) ∈ SigmaBar P := by
  obtain ⟨K, hK⟩ := hb
  change Fbar P M h ≤ 0
  by_contra hc
  rw [not_le] at hc
  set s : ℝ := Fbar P M h / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hlow := hO.lower M h s (by rw [hs]; linarith) (boxW0 d) (s / 4) (by positivity)
  have hbig : ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ (8 * K + 4 * s) / s < R :=
    (eventually_ge_atTop 1).and (eventually_gt_atTop _)
  obtain ⟨R, hR, hR1, hR2⟩ := (hlow.and hbig).exists
  set n : ℤ := ⌊R ^ 2⌋ with hn
  have hn1 : 1 ≤ n := Int.le_floor.2 (by push_cast; nlinarith)
  have hnle : (n : ℝ) ≤ R ^ 2 := Int.floor_le _
  have hnge : R ^ 2 - 1 ≤ (n : ℝ) := (Int.sub_one_lt_floor _).le
  have hmem : ∀ z : Pt d, z ∈ (boxW0 d).lattice R ↔
      (0 < z.1 ∧ z.1 ≤ n) ∧ ∀ i, ⌊-R⌋ < z.2 i ∧ z.2 i ≤ ⌊R⌋ := by
    intro z
    simp [Box.lattice, boxW0, Finset.mem_product, Fintype.mem_piFinset, hn]
  have hsup : Supersol ((boxW0 d).lattice R) η f := fun z hz => hf z ((hmem z).1 hz).1.1
  have hzR : ((n, 0) : Pt d) ∈ (boxW0 d).lattice R := by
    refine (hmem _).2 ⟨⟨show 0 < n by omega, le_rfl⟩, fun i => ⟨?_, ?_⟩⟩
    · change ⌊-R⌋ < 0
      exact Int.floor_lt.2 (by push_cast; linarith)
    · change 0 ≤ ⌊R⌋
      exact Int.floor_nonneg.2 (by linarith)
  obtain ⟨z', hz', hle⟩ := hR f hsup (-p) 0 _ (Finset.mem_union_left _ hzR)
  rw [pbdry, Finset.mem_sdiff, clos, Finset.mem_union] at hz'
  obtain ⟨hz'c, hz'A⟩ := hz'
  obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.1 (hz'c.resolve_left hz'A)
  have htime : z'.1 = a.1 - 1 := by
    simp only [parents, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hpa
    rcases hpa with rfl | ⟨i, rfl | rfl⟩ <;> rfl
  have ha' := ((hmem a).1 ha).1
  have h0 : 0 ≤ z'.1 := by omega
  have hzn : z'.1 ≤ n := by omega
  have hP' : -(R ^ 2 / 2) ≤ quadP z' := by
    unfold quadP
    have hsum : 0 ≤ ∑ i, (z'.2 i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases h0.lt_or_eq with hpos | hzero
    · have hex : ∃ i, ¬(⌊-R⌋ < z'.2 i ∧ z'.2 i ≤ ⌊R⌋) := by
        by_contra hall
        rw [not_exists] at hall
        exact hz'A ((hmem z').2 ⟨⟨hpos, hzn⟩, fun i => not_not.1 (hall i)⟩)
      obtain ⟨i, hi⟩ := hex
      have hbig' : R ^ 2 ≤ (z'.2 i : ℝ) ^ 2 := by
        rcases not_and_or.1 hi with hi | hi
        · have h1 : (z'.2 i : ℝ) ≤ -R :=
            (Int.cast_le.2 (not_lt.1 hi)).trans (Int.floor_le _)
          nlinarith
        · have h1 : R < (z'.2 i : ℝ) := Int.floor_lt.1 (not_le.1 hi)
          nlinarith
      have hone : (z'.2 i : ℝ) ^ 2 ≤ ∑ j, (z'.2 j : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun j => (z'.2 j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      have htR : (z'.1 : ℝ) ≤ R ^ 2 := (Int.cast_le.2 hzn).trans hnle
      linarith
    · rw [← hzero, Int.cast_zero]
      nlinarith
  have hPz : quadP ((n, 0) : Pt d) = -(n : ℝ) := by
    simp [quadP]
  have hzero : toRd (0 : Site d) = 0 := by
    ext i
    simp [toRd]
  have h1 := (abs_le.1 (hK (n, 0) (show 0 ≤ n by omega))).2
  have h2 := (abs_le.1 (hK z' h0)).1
  rw [show ((n, (0 : Site d)) : Pt d).2 = 0 from rfl, hzero, inner_zero_right, sub_zero] at h1
  unfold uf at hle
  rw [inner_neg_left, inner_neg_left, show ((n, (0 : Site d)) : Pt d).2 = 0 from rfl, hzero,
    inner_zero_right, hPz, neg_zero, zero_add, add_zero] at hle
  have h3 := mul_le_mul_of_nonneg_left hP' hs0.le
  have h4 := mul_le_mul_of_nonneg_left hnge hs0.le
  have h5 : 8 * K + 4 * s < R * s := (div_lt_iff₀ hs0).1 hR2
  have h6 : R * s ≤ R ^ 2 * s := by
    refine mul_le_mul_of_nonneg_right ?_ hs0.le
    nlinarith
  linarith

end DirectedSandpile
