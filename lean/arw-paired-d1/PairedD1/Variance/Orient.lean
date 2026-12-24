/-
`OrientPiece`: the variance of `Y` is not zero in one of the two orientations.

Route for `OrientPiece` (l.1594-1599), with no L² argument.
1. `random` (since `κ = 1 > 0`) gives `x < y`, `a`, `c` with `(F,G)` not a.e. constant.
2. `inputShift`, evaluated at the point `(0,0)` of the residual field, moves the inputs to zero.
3. `law` (translation) moves the interval to `(0,T]`, `T = y - x`, through `dataOf`, `DataStmt` and
   `EvMeasurableStmt`. So `F(0,0)` or `G(0,0)` on `(0,T]` is not a.e. constant.
4. `OrientPiece_var`: if every `Y_δ`, `δ = 1/(n+1)`, has variance zero, then `Y_δ = v n` a.e.; by
   `contAt` at `(0,0)` the averages over `[0,δ]²` tend to `G(0,0)` a.s., so `G(0,0)` is a.e.
   constant. Only continuity at the point and measurability are used.
5. If instead `G(0,0)` is a.e. constant, then `F(0,0)` is not: apply step 4 to the reflected family
   (`Paths.ReflectStmt`), whose `G` on `(0,T]` is `F` on `(-T,0]`; `law` moves it to `(0,T]`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Statements

open MeasureTheory ProbabilityTheory Filter Topology

namespace ArwHyper.Variance

/-- Two measurable maps with one law: if one is a.e. constant, so is the other. -/
theorem OrientPiece_transfer {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} {f g : Ω → β} (hf : Measurable f)
    (hg : Measurable g) (h : P.map f = P.map g) (v : β) (hv : ∀ᵐ ω ∂P, g ω = v) :
    ∀ᵐ ω ∂P, f ω = v := by
  have h1 : ∀ᵐ b ∂(P.map g), b = v :=
    (ae_map_iff hg.aemeasurable (measurableSet_singleton v)).2 hv
  rw [← h] at h1
  exact (ae_map_iff hf.aemeasurable (measurableSet_singleton v)).1 h1

/-- One family: if `G` at input zero on `(0,T]` is not a.e. constant, the variance is not zero. -/
theorem OrientPiece_var (hev : EvMeasurableStmt) (hdata : DataStmt) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (hM : MapFamily P F G) (T : ℚ) (hT : 0 < T)
    (hc : ∀ᵐ ω ∂P, ContinuousAt (fun w : ℝ × ℝ => (F 0 T w.1 w.2 ω, G 0 T w.1 w.2 ω)) (0, 0))
    (hne : ¬ ∃ v : ℝ, ∀ᵐ ω ∂P, G 0 T 0 0 ω = v) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ evariance (Yof δ) (mapLaw P F G T) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hmd, haed⟩ := hdata Ω P F G hM 0 T hT
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => by rw [hδ]; positivity
  have hδle : ∀ n, δ n ≤ 1 := fun n => by
    rw [hδ]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (div_le_one (by positivity)).2 (by linarith)
  have hY : ∀ d : ℝ, Measurable (Yof d) := by
    intro d
    have h0 : Measurable fun q : (MapData × ℝ) × ℝ => (q.1.1.ev q.1.2 q.2).2 := by
      have hm : Measurable fun q : (MapData × ℝ) × ℝ => (q.1.1, (q.1.2, q.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      exact (Measurable.comp hev hm).snd
    have h1 : StronglyMeasurable fun p : MapData × ℝ => ∫ c in Set.Icc 0 d, (p.1.ev p.2 c).2 :=
      StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Icc 0 d))
        h0.stronglyMeasurable
    have h2 : StronglyMeasurable fun m : MapData =>
        ∫ a in Set.Icc 0 d, ∫ c in Set.Icc 0 d, (m.ev a c).2 :=
      StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Icc 0 d)) h1
    exact h2.measurable.const_mul _
  have hconst : ∀ n, ∃ v : ℝ, ∀ᵐ ω ∂P, Yof (δ n) (dataOf F G 0 T ω) = v := by
    intro n
    have h0 := hcon (δ n) (hδpos n) (hδle n)
    rw [evariance_eq_zero_iff (hY _).aemeasurable] at h0
    exact ⟨_, ae_of_ae_map hmd.aemeasurable h0⟩
  choose v hv using hconst
  have hlim : ∀ᵐ ω ∂P, Tendsto v atTop (𝓝 (G 0 T 0 0 ω)) := by
    filter_upwards [haed, hc, ae_all_iff.2 hv] with ω h1 h2 h3
    set g : ℝ × ℝ → ℝ := fun w => G 0 T w.1 w.2 ω with hg
    have hgm : Measurable g :=
      (hM.measG 0 T hT).comp (measurable_prodMk_right (y := ω))
    have hgc : ContinuousAt g (0, 0) := h2.snd
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hgc (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun n hn => ?_⟩
    have hdn : δ n < r := by
      refine lt_of_le_of_lt ?_ hN
      rw [hδ]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    set d := δ n with hd
    have hd0 : 0 < d := hδpos n
    set g0 := g (0, 0) with hg0
    have hvol : volume (Set.Icc (0 : ℝ) d) < ⊤ := measure_Icc_lt_top
    have hreal : volume.real (Set.Icc (0 : ℝ) d) = d := by
      rw [Real.volume_real_Icc_of_le hd0.le, sub_zero]
    have hclose : ∀ a ∈ Set.Icc (0 : ℝ) d, ∀ c ∈ Set.Icc (0 : ℝ) d, ‖g (a, c) - g0‖ ≤ ε / 2 := by
      intro a ha c hc'
      have hdist : dist ((a, c) : ℝ × ℝ) (0, 0) < r := by
        rw [Prod.dist_eq]
        simp only [Real.dist_eq, sub_zero]
        rw [abs_of_nonneg ha.1, abs_of_nonneg hc'.1]
        exact max_lt (lt_of_le_of_lt ha.2 hdn) (lt_of_le_of_lt hc'.2 hdn)
      have := hball hdist
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      exact this.le
    set I : ℝ → ℝ := fun a => ∫ c in Set.Icc 0 d, g (a, c) with hI
    have hIclose : ∀ a ∈ Set.Icc (0 : ℝ) d, ‖I a - g0 * d‖ ≤ ε / 2 * d := by
      intro a ha
      have hint : IntegrableOn (fun c => g (a, c)) (Set.Icc 0 d) volume := by
        refine IntegrableOn.of_bound hvol
          (hgm.comp measurable_prodMk_left).aestronglyMeasurable (‖g0‖ + ε / 2) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc'
        calc ‖g (a, c)‖ = ‖g0 + (g (a, c) - g0)‖ := by rw [add_sub_cancel]
          _ ≤ ‖g0‖ + ‖g (a, c) - g0‖ := norm_add_le _ _
          _ ≤ ‖g0‖ + ε / 2 := by have := hclose a ha c hc'; linarith
      have e : I a - g0 * d = ∫ c in Set.Icc 0 d, (g (a, c) - g0) := by
        rw [integral_sub hint (integrableOn_const hvol.ne), setIntegral_const, hreal,
          smul_eq_mul, mul_comm d]
      rw [e]
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) hvol
        (f := fun c => g (a, c) - g0) (C := ε / 2) (fun c hc' => hclose a ha c hc')
      rwa [hreal] at this
    have hIm : StronglyMeasurable I :=
      StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Icc 0 d))
        hgm.stronglyMeasurable
    have hIint : IntegrableOn I (Set.Icc 0 d) volume := by
      refine IntegrableOn.of_bound hvol hIm.aestronglyMeasurable (‖g0 * d‖ + ε / 2 * d) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
      calc ‖I a‖ = ‖g0 * d + (I a - g0 * d)‖ := by rw [add_sub_cancel]
        _ ≤ ‖g0 * d‖ + ‖I a - g0 * d‖ := norm_add_le _ _
        _ ≤ ‖g0 * d‖ + ε / 2 * d := by have := hIclose a ha; linarith
    have hJ : ‖(∫ a in Set.Icc 0 d, I a) - g0 * d * d‖ ≤ ε / 2 * d * d := by
      have e : (∫ a in Set.Icc 0 d, I a) - g0 * d * d = ∫ a in Set.Icc 0 d, (I a - g0 * d) := by
        rw [integral_sub hIint (integrableOn_const hvol.ne), setIntegral_const, hreal,
          smul_eq_mul]
        ring
      rw [e]
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) hvol
        (f := fun a => I a - g0 * d) (C := ε / 2 * d) hIclose
      rwa [hreal] at this
    have hYv : Yof d (dataOf F G 0 T ω) = (d ^ 2)⁻¹ * ∫ a in Set.Icc 0 d, I a := by
      unfold Yof
      simp only [h1, hI, hg]
    have hvn : v n = (d ^ 2)⁻¹ * ∫ a in Set.Icc 0 d, I a := by rw [← hYv]; exact (h3 n).symm
    have hd2 : (0 : ℝ) < d ^ 2 := by positivity
    have e : v n - g0 = (d ^ 2)⁻¹ * ((∫ a in Set.Icc 0 d, I a) - g0 * d * d) := by
      rw [hvn]; field_simp
    have hfin : ‖v n - g0‖ ≤ ε / 2 := by
      rw [e, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hd2.le)]
      calc (d ^ 2)⁻¹ * ‖(∫ a in Set.Icc 0 d, I a) - g0 * d * d‖
          ≤ (d ^ 2)⁻¹ * (ε / 2 * d * d) := mul_le_mul_of_nonneg_left hJ (inv_nonneg.2 hd2.le)
        _ = ε / 2 := by field_simp
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hfin (by linarith)
  obtain ⟨ω₀, hω₀⟩ := hlim.exists
  refine hne ⟨G 0 T 0 0 ω₀, ?_⟩
  filter_upwards [hlim] with ω h
  exact tendsto_nhds_unique h hω₀

theorem OrientPiece_holds (𝓜 : Set Model) : OrientPiece 𝓜 := by
  intro hev hdata hrefl hneed lam ε S hS φ hφ Ω _ P _ F G R hL
  have hfam := hneed lam ε S hS φ hφ Ω P F G R hL
  have hM : MapFamily P F G := hfam.toRowPaths.toRowBase.toMapFamily
  obtain ⟨x, y, a, c, hxy, hnc⟩ := hfam.random one_pos
  set T : ℚ := y - x with hTd
  have hT : 0 < T := sub_pos.2 hxy
  have hm : ∀ (u w : ℚ), u < w → ∀ a c : ℝ,
      Measurable fun ω => (F u w a c ω, G u w a c ω) := fun u w huw a c =>
    ((hM.measF u w huw).comp (measurable_prodMk_left (x := (a, c)))).prodMk
      ((hM.measG u w huw).comp (measurable_prodMk_left (x := (a, c))))
  -- move the inputs to zero
  have h00 : ¬ ∃ v : ℝ × ℝ, ∀ᵐ ω ∂P, (F x y 0 0 ω, G x y 0 0 ω) = v := by
    rintro ⟨v, hv⟩
    have hr : ∀ α γ : ℝ, Measurable fun ω (w : ℝ × ℝ) => resid F G x y (w.1 + α) (w.2 + γ) ω := by
      intro α γ
      refine measurable_pi_iff.2 fun w => ?_
      exact ((hm x y hxy _ _).fst.sub_const _).prodMk ((hm x y hxy _ _).snd.sub_const _)
    have hlaw : P.map (fun ω => resid F G x y a c ω) = P.map (fun ω => resid F G x y 0 0 ω) := by
      have h := congrArg (Measure.map fun f : ℝ × ℝ → ℝ × ℝ => f (0, 0))
        (hfam.inputShift x y hxy a c)
      rw [Measure.map_map (measurable_pi_apply _) (hr a c)] at h
      have h0 : Measurable fun ω (w : ℝ × ℝ) => resid F G x y w.1 w.2 ω := by
        simpa using hr 0 0
      rw [Measure.map_map (measurable_pi_apply _) h0] at h
      simpa [Function.comp_def] using h
    have hmr : ∀ a c : ℝ, Measurable fun ω => resid F G x y a c ω := fun a c =>
      ((hm x y hxy a c).fst.sub_const _).prodMk ((hm x y hxy a c).snd.sub_const _)
    have hv0 : ∀ᵐ ω ∂P, resid F G x y 0 0 ω = v := by
      filter_upwards [hv] with ω h
      simp only [resid, sub_zero, zero_div]
      exact h
    have ha := OrientPiece_transfer (hmr a c) (hmr 0 0) hlaw v hv0
    refine hnc ⟨(v.1 + (a - c) / ((y : ℝ) - x), v.2 + (c - a) / ((y : ℝ) - x)), ?_⟩
    filter_upwards [ha] with ω h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [resid] at h1 h2
    exact Prod.ext (by simp only; linarith) (by simp only; linarith)
  -- translate an interval of length `T`
  have hev0 : Measurable fun d : MapData => d.ev 0 0 := by
    have h : Measurable fun p : MapData × (ℝ × ℝ) => p.1.ev p.2.1 p.2.2 := hev
    exact h.comp (measurable_prodMk_right (y := ((0 : ℝ), (0 : ℝ))))
  have hmove : ∀ u w : ℚ, u < w → w - u = T → ∀ v : ℝ × ℝ,
      (∀ᵐ ω ∂P, (F u w 0 0 ω, G u w 0 0 ω) = v) →
      ∀ u' w' : ℚ, u' < w' → w' - u' = T → ∀ᵐ ω ∂P, (F u' w' 0 0 ω, G u' w' 0 0 ω) = v := by
    intro u w huw hl v hv u' w' huw' hl'
    obtain ⟨hmd, haed⟩ := hdata Ω P F G hM u w huw
    obtain ⟨hmd', haed'⟩ := hdata Ω P F G hM u' w' huw'
    have hw : w' = w + (u' - u) := by linarith
    have hlaw := hM.law u w (u' - u) huw
    rw [add_sub_cancel, ← hw] at hlaw
    have h1 : ∀ᵐ ω ∂P, (dataOf F G u w ω).ev 0 0 = v := by
      filter_upwards [haed, hv] with ω h h'
      rw [h 0 0]; exact h'
    have hlaw' : P.map (fun ω => (dataOf F G u' w' ω).ev 0 0)
        = P.map (fun ω => (dataOf F G u w ω).ev 0 0) := by
      have h := congrArg (Measure.map fun d : MapData => d.ev 0 0) hlaw
      rwa [Measure.map_map hev0 hmd', Measure.map_map hev0 hmd] at h
    have h2 := OrientPiece_transfer (f := fun ω => (dataOf F G u' w' ω).ev 0 0)
      (hev0.comp hmd') (hev0.comp hmd) hlaw' v h1
    filter_upwards [h2, haed'] with ω h h'
    rw [← h' 0 0]; exact h
  have h0T : ¬ ∃ v : ℝ × ℝ, ∀ᵐ ω ∂P, (F 0 T 0 0 ω, G 0 T 0 0 ω) = v := by
    rintro ⟨v, hv⟩
    exact h00 ⟨v, hmove 0 T hT (sub_zero T) v hv x y hxy hTd.symm⟩
  refine ⟨T, hT, ?_⟩
  by_cases hG : ∃ v : ℝ, ∀ᵐ ω ∂P, G 0 T 0 0 ω = v
  · have hF : ¬ ∃ v : ℝ, ∀ᵐ ω ∂P, F 0 T 0 0 ω = v := by
      rintro ⟨v, hv⟩
      obtain ⟨w, hw⟩ := hG
      refine h0T ⟨(v, w), ?_⟩
      filter_upwards [hv, hw] with ω h h'
      rw [h, h']
    have hfam' := hrefl Ω P F G Real.sqrt 1 hfam
    have hM' : MapFamily P (reflect G) (reflect F) := hfam'.toRowPaths.toRowBase.toMapFamily
    have hne' : ¬ ∃ v : ℝ, ∀ᵐ ω ∂P, reflect F 0 T 0 0 ω = v := by
      rintro ⟨v, hv⟩
      have hTn : -T < -(0 : ℚ) := by simpa using hT
      have hv' : ∀ᵐ ω ∂P, F (-T) (-0) 0 0 ω = v := hv
      rw [neg_zero] at hv' hTn
      obtain ⟨hmd, haed⟩ := hdata Ω P F G hM (-T) 0 hTn
      obtain ⟨hmd', haed'⟩ := hdata Ω P F G hM 0 T hT
      have hlaw := hM.law (-T) 0 T hTn
      rw [neg_add_cancel, zero_add] at hlaw
      have hev1 : Measurable fun d : MapData => (d.ev 0 0).1 := hev0.fst
      have h1 : ∀ᵐ ω ∂P, ((dataOf F G (-T) 0 ω).ev 0 0).1 = v := by
        filter_upwards [haed, hv'] with ω h h'
        rw [h 0 0]; exact h'
      have hlaw' : P.map (fun ω => ((dataOf F G 0 T ω).ev 0 0).1)
          = P.map (fun ω => ((dataOf F G (-T) 0 ω).ev 0 0).1) := by
        have h := congrArg (Measure.map fun d : MapData => (d.ev 0 0).1) hlaw
        rwa [Measure.map_map hev1 hmd', Measure.map_map hev1 hmd] at h
      have h2 := OrientPiece_transfer (f := fun ω => ((dataOf F G 0 T ω).ev 0 0).1)
        (hev1.comp hmd') (hev1.comp hmd) hlaw' v h1
      refine hF ⟨v, ?_⟩
      filter_upwards [h2, haed'] with ω h h'
      rw [h' 0 0] at h; exact h
    obtain ⟨δ, h1, h2, h3⟩ := OrientPiece_var hev hdata P (reflect G) (reflect F) hM' T hT
      (hfam'.contAt 0 T hT 0 0) hne'
    exact ⟨δ, h1, h2, Or.inr h3⟩
  · obtain ⟨δ, h1, h2, h3⟩ := OrientPiece_var hev hdata P F G hM T hT (hfam.contAt 0 T hT 0 0) hG
    exact ⟨δ, h1, h2, Or.inl h3⟩

#print axioms OrientPiece_holds

end ArwHyper.Variance
