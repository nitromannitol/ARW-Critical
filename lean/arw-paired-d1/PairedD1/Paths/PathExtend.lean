/-
Paths at all real inputs.

The inputs `a`, `c` are approximated from strictly below by rational ones. The velocities of the
rational paths are bounded and uniformly Hölder, so a subsequence converges uniformly; the paths
converge with it. The values of the responses at `a`, `c` are limits from below, and the four
inequalities of a path pass to the limit by upper semicontinuity and by the uniform smallness of
positive increases.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

/-- A bound by an upper semicontinuous function passes to the limit. -/
private lemma PathExtendPiece_usc {α : Type*} [TopologicalSpace α] {H : α → ℝ}
    (hH : UpperSemicontinuous H) {w : ℕ → α} {w0 : α} {r : ℕ → ℝ} {r0 : ℝ}
    (hw : Tendsto w atTop (𝓝 w0)) (hr : Tendsto r atTop (𝓝 r0)) (h : ∀ n, r n ≤ H (w n)) :
    r0 ≤ H w0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine le_of_tendsto hr ?_
  filter_upwards [hw.eventually (hH w0 (H w0 + ε) (by linarith))] with n hn
  exact (h n).trans hn.le

/-- A bound strictly above the points `u n` passes to the limit point. -/
private lemma PathExtendPiece_above {H : ℝ → ℝ → ℝ}
    (hrise : ∀ M ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ v w : ℝ × ℝ, |v.1| ≤ M → |v.2| ≤ M → |w.1| ≤ M → |w.2| ≤ M → v ≤ w →
        w.1 - v.1 ≤ δ → w.2 - v.2 ≤ δ → H w.1 w.2 - H v.1 v.2 ≤ ε)
    {u : ℕ → ℝ × ℝ} {u0 : ℝ × ℝ} (hu : Tendsto u atTop (𝓝 u0)) {r : ℕ → ℝ} {r0 : ℝ}
    (hr : Tendsto r atTop (𝓝 r0))
    (h : ∀ n, ∀ ε > (0 : ℝ), ∀ᶠ v in 𝓝[Ioi (u n).1 ×ˢ Ioi (u n).2] (u n), H v.1 v.2 ≤ r n + ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝[Ioi u0.1 ×ˢ Ioi u0.2] u0, H w.1 w.2 ≤ r0 + ε := by
  obtain ⟨δ, hδ, hd⟩ := hrise (|u0.1| + |u0.2| + 2) (ε / 3) (by linarith)
  set δ' : ℝ := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hn1 : Ioo (u0.1 - δ' / 2) (u0.1 + δ' / 2) ×ˢ Ioo (u0.2 - δ' / 2) (u0.2 + δ' / 2)
      ∈ 𝓝 u0 :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
      (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn1, self_mem_nhdsWithin] with w hw hw'
  obtain ⟨⟨_, hw1⟩, ⟨_, hw2⟩⟩ := hw
  obtain ⟨hg1, hg2⟩ := hw'
  rw [mem_Ioi] at hg1 hg2
  have e1 : ∀ᶠ n in atTop, u0.1 - δ' / 2 < (u n).1 :=
    hu.fst_nhds.eventually (lt_mem_nhds (by linarith))
  have e2 : ∀ᶠ n in atTop, (u n).1 < w.1 := hu.fst_nhds.eventually (gt_mem_nhds hg1)
  have e3 : ∀ᶠ n in atTop, u0.2 - δ' / 2 < (u n).2 :=
    hu.snd_nhds.eventually (lt_mem_nhds (by linarith))
  have e4 : ∀ᶠ n in atTop, (u n).2 < w.2 := hu.snd_nhds.eventually (gt_mem_nhds hg2)
  have e5 : ∀ᶠ n in atTop, r n < r0 + ε / 3 := hr.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ((((e1.and e2).and e3).and e4).and e5).exists
  have hne : (𝓝[Ioi (u n).1 ×ˢ Ioi (u n).2] (u n)).NeBot := by
    have : u n = ((u n).1, (u n).2) := rfl
    rw [this, nhdsWithin_prod_eq]
    infer_instance
  have hlt : ∀ᶠ v in 𝓝[Ioi (u n).1 ×ˢ Ioi (u n).2] (u n), v ∈ Iio w.1 ×ˢ Iio w.2 :=
    mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (Iio_mem_nhds h2) (Iio_mem_nhds h4))
  obtain ⟨v, ⟨hv, hv'⟩, hv''⟩ :=
    (((h n (ε / 3) (by linarith)).and hlt).and self_mem_nhdsWithin).exists
  obtain ⟨hv1, hv2⟩ := hv'
  obtain ⟨hv3, hv4⟩ := hv''
  rw [mem_Iio] at hv1 hv2
  rw [mem_Ioi] at hv3 hv4
  have a1 := neg_abs_le u0.1
  have a2 := le_abs_self u0.1
  have a3 := neg_abs_le u0.2
  have a4 := le_abs_self u0.2
  have a5 := abs_nonneg u0.1
  have a6 := abs_nonneg u0.2
  have := hd v w (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (Prod.le_def.2 ⟨hv1.le, hv2.le⟩) (by linarith) (by linarith)
  linarith

/-- Real inputs from rational ones strictly below, by compactness in `C¹`. -/
theorem PathExtendPiece_holds : PathExtendPiece := by
  intro Ω _ P _ F G q κ hB hR
  have hall : ∀ᵐ ω ∂P, ∀ x y : ℚ, x < y →
      (∀ a c : ℝ, Tendsto (fun p : ℝ × ℝ => (F x y p.1 p.2 ω, G x y p.1 p.2 ω))
        (𝓝[Iio a ×ˢ Iio c] (a, c)) (𝓝 (F x y a c ω, G x y a c ω))) ∧
      (UpperSemicontinuous (fun p : ℝ × ℝ => F x y p.1 p.2 ω) ∧
        UpperSemicontinuous (fun p : ℝ × ℝ => G x y p.1 p.2 ω)) ∧
      (∀ M ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ w w' : ℝ × ℝ, |w.1| ≤ M → |w.2| ≤ M → |w'.1| ≤ M → |w'.2| ≤ M → w ≤ w' →
          w'.1 - w.1 ≤ δ → w'.2 - w.2 ≤ δ →
          F x y w'.1 w'.2 ω - F x y w.1 w.2 ω ≤ ε ∧
          G x y w'.1 w'.2 ω - G x y w.1 w.2 ω ≤ ε) := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun y => ?_
    by_cases h : x < y
    · filter_upwards [hB.fromBelow x y h, hB.usc x y h, hB.smallRise x y h] with ω h1 h2 h3 _
      exact ⟨h1, h2, h3⟩
    · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [hR, hall] with ω hRω hω
  intro x y hxy a c
  have hxyr : (x : ℝ) ≤ y := by exact_mod_cast hxy.le
  set M : ℝ := max |a| |c| + 1 with hM
  obtain ⟨pr, pr', K, h1, h2⟩ := hRω x y hxy M
  have hex : ∀ (z : ℝ) (n : ℕ), ∃ t : ℚ, z - 1 / ((n : ℝ) + 1) < t ∧ (t : ℝ) < z := by
    intro z n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_rat_btwn (by linarith)
  choose an han1 han2 using hex a
  choose cn hcn1 hcn2 using hex c
  have hbox : ∀ (z : ℝ) (t : ℕ → ℚ), |z| + 1 ≤ M →
      (∀ n : ℕ, z - 1 / ((n : ℝ) + 1) < t n) → (∀ n, (t n : ℝ) < z) → ∀ n, |(t n : ℝ)| ≤ M := by
    intro z t hz h3 h4 n
    have h5 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h6 := h3 n
    have h7 := h4 n
    have h8 := neg_abs_le z
    have h9 := le_abs_self z
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have han3 := hbox a an (by have := le_max_left |a| |c|; linarith) han1 han2
  have hcn3 := hbox c cn (by have := le_max_right |a| |c|; linarith) hcn1 hcn2
  have hlim : ∀ (z : ℝ) (t : ℕ → ℚ), (∀ n : ℕ, z - 1 / ((n : ℝ) + 1) < t n) →
      (∀ n, (t n : ℝ) < z) → Tendsto (fun n => (t n : ℝ)) atTop (𝓝 z) := by
    intro z t h3 h4
    have h0 : Tendsto (fun n : ℕ => z - 1 / ((n : ℝ) + 1)) atTop (𝓝 z) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
      (fun n => (h3 n).le) fun n => (h4 n).le
  have han := hlim a an han1 han2
  have hcn := hlim c cn hcn1 hcn2
  have hP : ∀ n, IsPath F G ω x y (an n) (cn n) (pr (an n) (cn n)) (pr' (an n) (cn n)) ∧
      ∀ u ∈ Icc (x : ℝ) y, |pr' (an n) (cn n) u| ≤ K :=
    fun n => h1 (an n) (cn n) (han3 n) (hcn3 n)
  obtain ⟨e, C, he, hq⟩ := hB.q_small
  have hβ0 : (e / 2).toNNReal < e.toNNReal :=
    (Real.toNNReal_lt_toNNReal_iff he).2 (by linarith)
  obtain ⟨C0, hC0⟩ := h2 (e / 2).toNNReal e.toNNReal hβ0
    ⟨C, fun r hr hr1 => by rw [Real.coe_toNNReal e he.le]; exact hq r hr hr1⟩
  have he2 : (((e / 2).toNNReal : ℝ≥0) : ℝ) = e / 2 := Real.coe_toNNReal _ (by linarith)
  -- compactness of the velocities
  let g : ℕ → BoundedContinuousFunction (Icc (x : ℝ) y) ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun u => pr' (an n) (cn n) u.1, (hP n).1.cont.domRestrict⟩
  have hg : ∀ n (u : Icc (x : ℝ) y), g n u = pr' (an n) (cn n) u.1 := fun _ _ => rfl
  have hcomp : IsCompact (closure (range g)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-K) K) isCompact_Icc (range g) ?_ ?_
    · rintro f u ⟨n, rfl⟩
      exact abs_le.1 ((hP n).2 u.1 u.2)
    · refine Metric.equicontinuous_of_continuity_modulus
        (fun d => (C0 : ℝ) * d ^ (e / 2)) ?_ _ ?_
      · have h0 : Tendsto (fun d : ℝ => d ^ (e / 2)) (𝓝 0) (𝓝 0) := by
          have := (Real.continuousAt_rpow_const 0 (e / 2) (Or.inr (by linarith))).tendsto
          rwa [Real.zero_rpow (by linarith : e / 2 ≠ 0)] at this
        simpa using h0.const_mul (C0 : ℝ)
      · rintro u v ⟨f, n, rfl⟩
        have := (hC0 (an n) (cn n) (han3 n) (hcn3 n)).dist_le u.2 v.2
        rw [he2] at this
        exact this
  obtain ⟨g0, _, φ, hφ, hconv⟩ :=
    hcomp.tendsto_subseq (x := g) fun n => subset_closure (mem_range_self n)
  set p' : ℝ → ℝ := IccExtend hxyr g0 with hp'
  have hp'c : Continuous p' := g0.continuous.Icc_extend'
  set p : ℝ → ℝ := fun u => a + ∫ s in (x : ℝ)..u, p' s with hp
  have hpd : ∀ u, HasDerivAt p (p' u) u := fun u =>
    ((hp'c.integral_hasStrictDerivAt (x : ℝ) u).hasDerivAt).const_add a
  have hdist : Tendsto (fun n => dist (g (φ n)) g0) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hconv
  have hclose : ∀ n, ∀ u ∈ Icc (x : ℝ) y,
      |pr' (an (φ n)) (cn (φ n)) u - p' u| ≤ dist (g (φ n)) g0 := by
    intro n u hu
    have := BoundedContinuousFunction.dist_coe_le_dist (f := g (φ n)) (g := g0) ⟨u, hu⟩
    rw [Real.dist_eq, hg] at this
    rw [hp', IccExtend_of_mem hxyr g0 hu]
    exact this
  have hc' : ∀ u ∈ Icc (x : ℝ) y,
      Tendsto (fun n => pr' (an (φ n)) (cn (φ n)) u) atTop (𝓝 (p' u)) := by
    intro u hu
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hdist
    rw [Real.dist_eq]
    exact hclose n u hu
  have han' : Tendsto (fun n => (an (φ n) : ℝ)) atTop (𝓝 a) := han.comp hφ.tendsto_atTop
  have hcn' : Tendsto (fun n => (cn (φ n) : ℝ)) atTop (𝓝 c) := hcn.comp hφ.tendsto_atTop
  have hc : ∀ u ∈ Icc (x : ℝ) y,
      Tendsto (fun n => pr (an (φ n)) (cn (φ n)) u) atTop (𝓝 (p u)) := by
    intro u hu
    rw [tendsto_iff_dist_tendsto_zero]
    have hz : Tendsto (fun n => |(an (φ n) : ℝ) - a| + dist (g (φ n)) g0 * |u - x|) atTop
        (𝓝 0) := by
      have h3 := tendsto_iff_dist_tendsto_zero.1 han'
      simp only [Real.dist_eq] at h3
      simpa using h3.add (hdist.mul_const |u - x|)
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hz
    have hsub : Icc (x : ℝ) u ⊆ Icc (x : ℝ) y := Icc_subset_Icc le_rfl hu.2
    have hI := (hP (φ n)).1
    have hint : IntervalIntegrable (pr' (an (φ n)) (cn (φ n))) volume x u :=
      (hI.cont.mono hsub).intervalIntegrable_of_Icc hu.1
    have hftc : ∫ s in (x : ℝ)..u, pr' (an (φ n)) (cn (φ n)) s
        = pr (an (φ n)) (cn (φ n)) u - pr (an (φ n)) (cn (φ n)) x := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 ?_ ?_ hint
      · exact fun s hs => ((hI.deriv s (hsub hs)).continuousWithinAt).mono hsub
      · intro s hs
        exact (hI.deriv s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le hu.2))
    have hdiff : pr (an (φ n)) (cn (φ n)) u - p u = ((an (φ n) : ℝ) - a)
        + ∫ s in (x : ℝ)..u, (pr' (an (φ n)) (cn (φ n)) s - p' s) := by
      rw [intervalIntegral.integral_sub hint (hp'c.intervalIntegrable _ _), hftc, hI.left, hp]
      ring
    rw [Real.dist_eq, hdiff]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le hu.1] at hs
    rw [Real.norm_eq_abs]
    exact hclose n s ⟨hs.1.le, hs.2.trans hu.2⟩
  have hx : (x : ℝ) ∈ Icc (x : ℝ) y := left_mem_Icc.2 hxyr
  have hy : (y : ℝ) ∈ Icc (x : ℝ) y := right_mem_Icc.2 hxyr
  have hpx : p x = a := by simp [hp]
  have hpy : p y = c := by
    refine tendsto_nhds_unique (hc y hy) (hcn'.congr fun n => ?_)
    exact ((hP (φ n)).1.right).symm
  have hbel : Tendsto (fun n => ((an (φ n) : ℝ), (cn (φ n) : ℝ))) atTop
      (𝓝[Iio a ×ˢ Iio c] (a, c)) :=
    tendsto_nhdsWithin_iff.2
      ⟨han'.prodMk_nhds hcn', Eventually.of_forall fun n => ⟨han2 _, hcn2 _⟩⟩
  have hFG := ((hω x y hxy).1 a c).comp hbel
  have hmem : ∀ s t : ℚ, x ≤ s → s < t → t ≤ y →
      (s : ℝ) ∈ Icc (x : ℝ) y ∧ (t : ℝ) ∈ Icc (x : ℝ) y := by
    intro s t h3 h4 h5
    exact ⟨⟨by exact_mod_cast h3, by exact_mod_cast h4.le.trans h5⟩,
      ⟨by exact_mod_cast h3.trans h4.le, by exact_mod_cast h5⟩⟩
  have hpair : ∀ s t : ℚ, x ≤ s → s < t → t ≤ y → Tendsto (fun n =>
      (pr (an (φ n)) (cn (φ n)) s, pr (an (φ n)) (cn (φ n)) t)) atTop (𝓝 (p s, p t)) :=
    fun s t h3 h4 h5 => (hc _ (hmem s t h3 h4 h5).1).prodMk_nhds (hc _ (hmem s t h3 h4 h5).2)
  refine ⟨p, p', ⟨fun u _ => (hpd u).hasDerivWithinAt, hp'c.continuousOn, hpx, hpy,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine tendsto_nhds_unique (hc' x hx) (hFG.fst_nhds.neg.congr fun n => ?_)
    exact ((hP (φ n)).1.derivLeft).symm
  · refine tendsto_nhds_unique (hc' y hy) (hFG.snd_nhds.congr fun n => ?_)
    exact ((hP (φ n)).1.derivRight).symm
  · intro s t h3 h4 h5
    have := PathExtendPiece_usc (hω s t h4).2.1.1 (hpair s t h3 h4 h5)
      (hc' _ (hmem s t h3 h4 h5).1).neg fun n => by
        have := (hP (φ n)).1.lowF s t h3 h4 h5
        linarith
    linarith
  · intro s t h3 h4 h5 ε hε
    refine PathExtendPiece_above (H := fun a c => F s t a c ω) (fun M' ε' hε' => ?_)
      (hpair s t h3 h4 h5) (hc' _ (hmem s t h3 h4 h5).1).neg
      (fun n => (hP (φ n)).1.highF s t h3 h4 h5) hε
    obtain ⟨δ, hδ, hd⟩ := (hω s t h4).2.2 M' ε' hε'
    exact ⟨δ, hδ, fun v w a1 a2 a3 a4 a5 a6 a7 => (hd v w a1 a2 a3 a4 a5 a6 a7).1⟩
  · intro s t h3 h4 h5 ε hε
    refine PathExtendPiece_above (H := fun a c => G s t a c ω) (fun M' ε' hε' => ?_)
      (hpair s t h3 h4 h5) (hc' _ (hmem s t h3 h4 h5).2)
      (fun n => (hP (φ n)).1.lowG s t h3 h4 h5) hε
    obtain ⟨δ, hδ, hd⟩ := (hω s t h4).2.2 M' ε' hε'
    exact ⟨δ, hδ, fun v w a1 a2 a3 a4 a5 a6 a7 => (hd v w a1 a2 a3 a4 a5 a6 a7).2⟩
  · intro s t h3 h4 h5
    exact PathExtendPiece_usc (hω s t h4).2.1.2 (hpair s t h3 h4 h5)
      (hc' _ (hmem s t h3 h4 h5).2) fun n => (hP (φ n)).1.highG s t h3 h4 h5
  · intro β e' hβ hq'
    obtain ⟨C', hC'⟩ := h2 β e' hβ hq'
    refine ⟨C', fun u hu v hv => ?_⟩
    refine le_of_tendsto' ((hc' u hu).edist (hc' v hv)) fun n => ?_
    exact hC' (an (φ n)) (cn (φ n)) (han3 _) (hcn3 _) u hu v hv

end ArwHyper.Paths
