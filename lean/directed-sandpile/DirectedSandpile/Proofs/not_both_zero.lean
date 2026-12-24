-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma threshold, the part which uses the maximum principle (l. 1009–1024).
-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs
import DirectedSandpile.Proofs.Comparison
import DirectedSandpile.Proofs.ergodic
import DirectedSandpile.Proofs.flat_of_tendsto_zero

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- eq. P-boundary (l. 994–997): `P ≥ -R²/2` on the parabolic boundary of `W₀^R`. -/
private lemma not_both_zero_quadP {R : ℝ} (hR : 1 ≤ R) (w : Pt d)
    (hw : w ∈ pbdry ((boxW0 d).lattice R)) : -(R ^ 2 / 2) ≤ quadP w := by
  obtain ⟨hc, hn⟩ := Finset.mem_sdiff.1 hw
  rcases Finset.mem_union.1 hc with h | h
  · exact absurd h hn
  obtain ⟨z, hz, hwz⟩ := Finset.mem_biUnion.1 h
  simp only [Box.lattice, boxW0, Finset.mem_product, Finset.mem_Ioc, mul_zero, mul_one,
    Int.floor_zero] at hz
  have hw1 : w.1 = z.1 - 1 := by
    simp only [parents, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hwz
    rcases hwz with h | ⟨i, h | h⟩ <;> rw [h]
  have hsq : (0 : ℝ) ≤ ∑ i : Fin d, (w.2 i : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hz1 := hz.1
  have hfl : ((⌊R ^ 2⌋ : ℤ) : ℝ) ≤ R ^ 2 := Int.floor_le _
  have hwR : (w.1 : ℝ) ≤ R ^ 2 := by
    refine le_trans ?_ hfl
    exact_mod_cast (show w.1 ≤ ⌊R ^ 2⌋ by omega)
  unfold quadP
  rcases eq_or_lt_of_le (show 0 ≤ w.1 by omega) with h0 | h0
  · have : (w.1 : ℝ) = 0 := by exact_mod_cast h0.symm
    nlinarith [sq_nonneg R]
  · have hex : ∃ i : Fin d, ¬ (⌊R * -1⌋ < w.2 i ∧ w.2 i ≤ ⌊R⌋) := by
      by_contra hcon
      push Not at hcon
      refine hn ?_
      simp only [Box.lattice, boxW0, Finset.mem_product, Finset.mem_Ioc, mul_zero, mul_one,
        Int.floor_zero, Fintype.mem_piFinset]
      exact ⟨⟨h0, by omega⟩, hcon⟩
    obtain ⟨i, hi⟩ := hex
    have hbig : R ^ 2 ≤ (w.2 i : ℝ) ^ 2 := by
      rcases not_and_or.1 hi with h | h
      · have h1 : (w.2 i : ℝ) ≤ R * -1 := Int.le_floor.1 (not_lt.1 h)
        nlinarith
      · have h1 : R < (w.2 i : ℝ) := Int.floor_lt.1 (not_le.1 h)
        nlinarith
    have hsum : (w.2 i : ℝ) ^ 2 ≤ ∑ j : Fin d, (w.2 j : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun j => (w.2 j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    linarith

theorem not_both_zero (hd : 1 ≤ d) (P : Measure (Config d)) (ηmin ηmax : ℤ)
    (hP : Hyp P ηmin ηmax) (M : SymMat d) (h s0 s1 : ℝ) (hs : s0 < s1)
    (h0 : muBar P M h s0 = 0) (h1 : muStarBar P M h s1 = 0) : False := by
  have := hP.prob
  obtain ⟨η, hη0, hη1⟩ := ((ergodicAt_ae hd P ηmin ηmax hP M h s0).1.and
    (ergodicAt_ae hd P ηmin ηmax hP M h s1).1).exists
  have t0 := (hη0 (boxW0 d)).1
  have t1 := (hη1 (boxW0 d)).2
  rw [h0] at t0
  rw [h1] at t1
  have hε : 0 < (s1 - s0) / 8 := by linarith
  have U := (flat_of_tendsto_zero η M h s0 (boxW0 d)).1 t0 _ hε
  have L := (flat_of_tendsto_zero η M h s1 (boxW0 d)).2 t1 _ hε
  obtain ⟨R, ⟨hU, hL⟩, hR1, hRbig⟩ := ((U.and L).and
    ((eventually_ge_atTop (1 : ℝ)).and
      (eventually_gt_atTop (4 * (1 + (s1 - s0)) / (s1 - s0))))).exists
  have hbig : 4 * (1 + (s1 - s0)) < R * (s1 - s0) :=
    (div_lt_iff₀ (by linarith)).1 hRbig
  obtain ⟨f, hfg, hsub, hsup⟩ := dirichlet ((boxW0 d).lattice R) η
    (fun z => ⌊quadQ M h z - s1 * quadP z⌋)
  let zR : Pt d := (⌊R ^ 2⌋, 0)
  have hR2 : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ hR1
  have hzR : zR ∈ (boxW0 d).lattice R := by
    simp only [zR, Box.lattice, boxW0, Finset.mem_product, Finset.mem_Ioc, mul_zero, mul_one,
      Int.floor_zero, Fintype.mem_piFinset, Pi.zero_apply]
    refine ⟨⟨Int.floor_pos.2 hR2, le_rfl⟩, fun _ => ⟨?_, Int.floor_nonneg.2 (by linarith)⟩⟩
    exact Int.floor_lt.2 (by push_cast; linarith)
  have hzc : zR ∈ clos ((boxW0 d).lattice R) := Finset.mem_union_left _ hzR
  have hPzR : quadP zR ≤ -(R ^ 2) + 1 := by
    have := (Int.sub_one_lt_floor (R ^ 2)).le
    simp only [quadP, zR, Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, zero_sub]
    linarith
  have huf : ∀ (s : ℝ) (z : Pt d),
      uf f M h s 0 0 z = (f z : ℝ) - quadQ M h z + s * quadP z := fun s z => by
    simp [uf]
  have hbd : ∀ w ∈ pbdry ((boxW0 d).lattice R),
      -1 ≤ uf f M h s1 0 0 w ∧ uf f M h s0 0 0 w ≤ (s1 - s0) * (R ^ 2 / 2) := by
    intro w hw
    have hfw : f w = ⌊quadQ M h w - s1 * quadP w⌋ := hfg w (Finset.mem_sdiff.1 hw).2
    have hle := Int.floor_le (quadQ M h w - s1 * quadP w)
    have hlt := Int.sub_one_lt_floor (quadQ M h w - s1 * quadP w)
    rw [huf, huf, hfw]
    refine ⟨by linarith, ?_⟩
    have := mul_le_mul_of_nonneg_left (not_both_zero_quadP hR1 w hw) (sub_nonneg.2 hs.le)
    linarith
  obtain ⟨z0, hz0, H0⟩ := hU f hsub 0 0 zR hzc
  obtain ⟨z1, hz1, H1⟩ := hL f hsup 0 0 zR hzc
  have B0 := (hbd z0 hz0).2
  have B1 := (hbd z1 hz1).1
  have hdiff : uf f M h s1 0 0 zR - uf f M h s0 0 0 zR = (s1 - s0) * quadP zR := by
    rw [huf, huf]; ring
  have hPm := mul_le_mul_of_nonneg_left hPzR (sub_nonneg.2 hs.le)
  have hRR : R * (s1 - s0) ≤ R ^ 2 * (s1 - s0) :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hR1 two_ne_zero) (sub_nonneg.2 hs.le)
  nlinarith

end DirectedSandpile
