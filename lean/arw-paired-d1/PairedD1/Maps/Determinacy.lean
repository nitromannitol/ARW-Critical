import PairedD1.Common.ModelMeasure
import PairedD1.Maps.All

/-!
The data of a map determine it (l.889, l.924), and the value computed from the rational inputs
alone is the first crossing at the common end (l.893, l.895). Upper semicontinuity shows that no
rational below the crossing is crossed, and continuity from below on the two lines through the
common end shows that every rational from the crossing on is crossed.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ArwHyper.Maps

/-- A function which is upper semicontinuous and whose sum along a sequence in a compact interval
comes arbitrarily close to being nonnegative is nonnegative somewhere in that interval. -/
private theorem A3_nonneg_of_approx {g h : ℝ → ℝ} {lo hi : ℝ} {x : ℕ → ℝ}
    (hg : ∀ s y, g s < y → ∀ᶠ t in 𝓝 s, g t < y)
    (hh : ∀ s y, h s < y → ∀ᶠ t in 𝓝 s, h t < y)
    (hx : ∀ n, x n ∈ Set.Icc lo hi) (happ : ∀ n : ℕ, -(1 / ((n : ℝ) + 1)) < g (x n) + h (x n)) :
    ∃ s ∈ Set.Icc lo hi, 0 ≤ g s + h s := by
  obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hx
  refine ⟨s, hs, ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  set δ := -(g s + h s) / 3 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have h1 := hlim.eventually (hg s (g s + δ) (by linarith))
  have h2 := hlim.eventually (hh s (h s + δ) (by linarith))
  have h3 : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < δ :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).eventually_lt_const
      hδ0
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := ((h1.and h2).and h3).exists
  have h4 := happ (φ k)
  simp only [Function.comp_apply] at hk1 hk2
  linarith

/-- The first crossing computed from the rational values: `r` is the greatest lower bound of the
set on which the sum is nonnegative, the sum vanishes at `r` and tends to zero from the left. -/
private theorem A3_cutPos_eq {d e : MapData} {a c : ℚ} {g h : ℝ → ℝ} {r : ℝ}
    (hcut : ∀ s : ℚ, cutSum d e a c s = g s + h s)
    (hg : ∀ s y, g s < y → ∀ᶠ t in 𝓝 s, g t < y)
    (hh : ∀ s y, h s < y → ∀ᶠ t in 𝓝 s, h t < y)
    (hglb : IsGLB {s : ℝ | 0 ≤ g s + h s} r)
    (hleft : Tendsto (fun s => g s + h s) (𝓝[<] r) (𝓝 0)) :
    cutPos d e a c = r := by
  have hlow : ∀ q ∈ crossedBy d e a c, r ≤ (q : ℝ) := by
    rintro q ⟨N, hN⟩
    choose x hx1 hx2 hx3 using hN
    obtain ⟨s, hs, h0⟩ := A3_nonneg_of_approx (g := g) (h := h) (lo := -(N : ℝ)) (hi := (q : ℝ))
      (x := fun n => (x n : ℝ)) hg hh
      (fun n => ⟨by exact_mod_cast hx1 n, by exact_mod_cast hx2 n⟩)
      (fun n => by rw [← hcut]; exact hx3 n)
    exact (hglb.1 h0).trans hs.2
  have hmem : ∀ q : ℚ, r ≤ (q : ℝ) → q ∈ crossedBy d e a c := by
    intro q hq
    obtain ⟨N, hN⟩ := exists_nat_ge (|r| + 1)
    refine ⟨N, fun n => ?_⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hev : ∀ᶠ s in 𝓝[<] r, -(1 / ((n : ℝ) + 1)) < g s + h s :=
      hleft.eventually_const_lt (by linarith)
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (max_lt (Set.mem_Iio.1 hl) (sub_one_lt r))
    refine ⟨s, ?_, ?_, ?_⟩
    · have h1 : -(N : ℝ) ≤ (s : ℝ) := by
        have h2 := (le_max_right l (r - 1)).trans_lt hs1
        have h3 := neg_abs_le r
        linarith
      exact_mod_cast h1
    · exact_mod_cast (hs2.le.trans hq)
    · rw [hcut]
      exact hsub ⟨(le_max_left l (r - 1)).trans_lt hs1, hs2⟩
  have h : IsGLB (((↑) : ℚ → ℝ) '' crossedBy d e a c) r := by
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hlow q hq
    · by_contra hrb
      rw [not_le] at hrb
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hrb
      exact (hb ⟨q, hmem q hq1.le, rfl⟩).not_gt hq2
  obtain ⟨q, hq⟩ := exists_rat_gt r
  exact h.csInf_eq ⟨(q : ℝ), q, hmem q hq.le, rfl⟩

private theorem A3_data (hB : BelowStmt) : DataStmt := by
  intro Ω _ P _ F G hF x y hxy
  refine ⟨?_, ?_⟩
  · refine Measurable.of_eval fun p => ?_
    have hm : Measurable fun ω : Ω => ((((p.1 : ℝ), (p.2 : ℝ)), ω) : (ℝ × ℝ) × Ω) :=
      measurable_const.prodMk measurable_id
    exact ((hF.measF x y hxy).comp hm).prodMk ((hF.measG x y hxy).comp hm)
  · filter_upwards [hF.fromBelow x y hxy] with ω hω a c
    have hlim : Tendsto (fun n => ((below a n : ℝ), (below c n : ℝ))) atTop
        (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hB a).2.2.prodMk_nhds (hB c).2.2,
        Eventually.of_forall fun n => ⟨(hB a).1 n, (hB c).1 n⟩⟩
    exact ((hω a c).comp hlim).limUnder_eq

private theorem A3_cut : CutPosStmt := by
  intro Ω _ P _ F G hF x w y hxw hwy a c
  filter_upwards [hF.usc x w hxw, hF.usc w y hwy, hF.lineLeft x w hxw a, hF.lineRight w y hwy c,
    hF.cutAt x w y hxw hwy a c] with ω husc1 husc2 hleft hright hcut
  obtain ⟨r, hglb, hzero, -, -⟩ := hcut
  have hg : ∀ s z, G x w a s ω < z → ∀ᶠ t in 𝓝 s, G x w a t ω < z := by
    intro s z hs
    have hc : Tendsto (fun t : ℝ => (((a : ℝ), t) : ℝ × ℝ)) (𝓝 s) (𝓝 ((a : ℝ), s)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact hc.eventually (husc1.2 ((a : ℝ), s) z hs)
  have hh : ∀ s z, F w y s c ω < z → ∀ᶠ t in 𝓝 s, F w y t c ω < z := by
    intro s z hs
    have hc : Tendsto (fun t : ℝ => ((t, (c : ℝ)) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, (c : ℝ))) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact hc.eventually (husc2.1 (s, (c : ℝ)) z hs)
  have hlim : Tendsto (fun s => G x w a s ω + F w y s c ω) (𝓝[<] r) (𝓝 0) := by
    rw [← hzero]
    exact (hleft r).snd_nhds.add (hright r).fst_nhds
  have h := A3_cutPos_eq (d := dataOf F G x w ω) (e := dataOf F G w y ω) (a := a) (c := c)
    (g := fun s => G x w a s ω) (h := fun s => F w y s c ω) (fun s => rfl) hg hh hglb hlim
  rw [h]
  exact hglb

/-- **A3** (l.889-895, l.924). -/
theorem A3_holds : A3 := fun hB => ⟨A3_data hB, A3_cut⟩

end ArwHyper.Maps
