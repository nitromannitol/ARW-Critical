/-
`LossStmt`: without a pulse the mass `U + V = F + G` is nowhere positive, and, since the family is
not deterministic, it is at most `-τ` on a whole box of inputs with a probability that does not
depend on the box.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Order.Archimedean

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ}
  {q : ℝ → ℝ} {κ : ℝ}

private theorem loss_meas (h : MapFamily P F G) {x y : ℚ} (hxy : x < y) (a c : ℝ) :
    Measurable (fun ω => F x y a c ω) ∧ Measurable (fun ω => G x y a c ω) :=
  ⟨(h.measF x y hxy).comp (measurable_prodMk_left (x := (a, c))),
    (h.measG x y hxy).comp (measurable_prodMk_left (x := (a, c)))⟩

private theorem loss_meas_resid (h : MapFamily P F G) {x y : ℚ} (hxy : x < y) (a c : ℝ) :
    Measurable fun ω => resid F G x y a c ω :=
  ((loss_meas h hxy a c).1.sub_const _).prodMk ((loss_meas h hxy a c).2.sub_const _)

omit [MeasurableSpace Ω] in
private theorem loss_sum (x y : ℚ) (a c : ℝ) (ω : Ω) :
    (resid F G x y a c ω).1 + (resid F G x y a c ω).2 = F x y a c ω + G x y a c ω := by
  simp only [resid]
  ring

/-- The residuals at countably many inputs have the same law on all intervals of one length,
around any centre. -/
private theorem loss_trans (h : RowPaths P F G q κ) (x l : ℚ) (hl : 0 < l) (α γ : ℝ)
    (S : Set (ℚ × ℚ → ℝ × ℝ)) (hS : MeasurableSet S) :
    P {ω | (fun p : ℚ × ℚ => resid F G x (x + l) (α + p.1) (γ + p.2) ω) ∈ S}
      = P {ω | (fun p : ℚ × ℚ => resid F G 0 l p.1 p.2 ω) ∈ S} := by
  have hxl : x < x + l := lt_add_of_pos_right x hl
  have hfam : MapFamily P F G := h.toMapFamily
  set Φ : (ℝ × ℝ → ℝ × ℝ) → (ℚ × ℚ → ℝ × ℝ) := fun f p => f ((p.1 : ℝ), (p.2 : ℝ)) with hΦ
  have hΦm : Measurable Φ := Measurable.of_eval fun p => measurable_pi_apply _
  have h1 : P {ω | (fun p : ℚ × ℚ => resid F G x (x + l) (α + p.1) (γ + p.2) ω) ∈ S}
      = P {ω | (fun p : ℚ × ℚ => resid F G x (x + l) p.1 p.2 ω) ∈ S} := by
    have hm1 : Measurable fun ω (w : ℝ × ℝ) => resid F G x (x + l) (w.1 + α) (w.2 + γ) ω :=
      Measurable.of_eval fun w => loss_meas_resid hfam hxl _ _
    have hm2 : Measurable fun ω (w : ℝ × ℝ) => resid F G x (x + l) w.1 w.2 ω :=
      Measurable.of_eval fun w => loss_meas_resid hfam hxl _ _
    have hA := congrArg (fun μ : Measure (ℝ × ℝ → ℝ × ℝ) => μ (Φ ⁻¹' S))
      (h.inputShift x (x + l) hxl α γ)
    simp only [Measure.map_apply hm1 (hΦm hS), Measure.map_apply hm2 (hΦm hS)] at hA
    simp only [add_comm α, add_comm γ]
    exact hA
  set ψ : MapData → (ℚ × ℚ → ℝ × ℝ) := fun d p =>
    ((d p).1 - ((p.1 : ℝ) - p.2) / l, (d p).2 - ((p.2 : ℝ) - p.1) / l) with hψ
  have hψm : Measurable ψ := Measurable.of_eval fun p =>
    ((measurable_pi_apply p).fst.sub_const _).prodMk ((measurable_pi_apply p).snd.sub_const _)
  have hd : ∀ y z : ℚ, y < z → Measurable (dataOf F G y z) := fun y z hyz =>
    Measurable.of_eval fun p => (loss_meas hfam hyz _ _).1.prodMk (loss_meas hfam hyz _ _).2
  have e1 : ∀ ω, (fun p : ℚ × ℚ => resid F G x (x + l) p.1 p.2 ω)
      = ψ (dataOf F G x (x + l) ω) := by
    intro ω
    funext p
    simp only [resid, hψ, dataOf, Rat.cast_add, add_sub_cancel_left]
  have e2 : ∀ ω, (fun p : ℚ × ℚ => resid F G 0 l p.1 p.2 ω) = ψ (dataOf F G 0 l ω) := by
    intro ω
    funext p
    simp only [resid, hψ, dataOf, Rat.cast_zero, sub_zero]
  have hlaw : P.map (dataOf F G x (x + l)) = P.map (dataOf F G 0 l) := by
    have h0 := hfam.law 0 l x hl
    rwa [zero_add, add_comm l x] at h0
  have hB := congrArg (fun μ : Measure MapData => μ (ψ ⁻¹' S)) hlaw
  simp only [Measure.map_apply (hd _ _ hxl) (hψm hS),
    Measure.map_apply (hd _ _ hl) (hψm hS)] at hB
  rw [h1]
  simp only [e1, e2]
  exact hB

private theorem loss_seq (a : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ s : ℕ → ℚ,
    (∀ n, (s n : ℝ) < a) ∧ (∀ n, a - δ < (s n : ℝ)) ∧
      Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a) := by
  have h : ∀ n : ℕ, ∃ s : ℚ, a - δ / (n + 1) < (s : ℝ) ∧ (s : ℝ) < a := fun n =>
    exists_rat_btwn (sub_lt_self a (by positivity))
  choose s h1 h2 using h
  refine ⟨s, h2, fun n => lt_of_le_of_lt ?_ (h1 n), ?_⟩
  · have : δ / ((n : ℝ) + 1) ≤ δ :=
      div_le_self hδ.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    linarith
  · have h0 : Tendsto (fun n : ℕ => a - δ / ((n : ℝ) + 1)) atTop (𝓝 a) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ).const_sub a
      simpa [div_eq_mul_inv, one_mul] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
      (fun n => (h1 n).le) fun n => (h2 n).le

omit [MeasurableSpace Ω] in
/-- The mass along inputs that increase to `(a, c)`. -/
private theorem loss_lim {x y : ℚ} {ω : Ω} {a c : ℝ}
    (hfb : Tendsto (fun p : ℝ × ℝ => (F x y p.1 p.2 ω, G x y p.1 p.2 ω))
      (𝓝[Iio a ×ˢ Iio c] (a, c)) (𝓝 (F x y a c ω, G x y a c ω)))
    (u v : ℕ → ℝ) (hu : ∀ n, u n < a) (hv : ∀ n, v n < c) (hul : Tendsto u atTop (𝓝 a))
    (hvl : Tendsto v atTop (𝓝 c)) :
    Tendsto (fun n => F x y (u n) (v n) ω + G x y (u n) (v n) ω) atTop
      (𝓝 (F x y a c ω + G x y a c ω)) := by
  have h : Tendsto (fun n => (u n, v n)) atTop (𝓝[Iio a ×ˢ Iio c] (a, c)) :=
    tendsto_nhdsWithin_iff.2
      ⟨hul.prodMk_nhds hvl, Eventually.of_forall fun n => ⟨hu n, hv n⟩⟩
  have h' := hfb.comp h
  exact h'.fst_nhds.add h'.snd_nhds

omit [MeasurableSpace Ω] in
/-- If the mass vanishes on all subintervals at all inputs, the paths are straight lines. -/
private theorem loss_affine {x y : ℚ} (hxy : x < y) {a c : ℝ} {ω : Ω} {p p' : ℝ → ℝ}
    (h0 : ∀ s t : ℚ, s < t → ∀ a c : ℝ, F s t a c ω + G s t a c ω = 0)
    (hP : IsPath F G ω x y a c p p') :
    F x y a c ω = (a - c) / (y - x) ∧ G x y a c ω = (c - a) / (y - x) := by
  have hxy' : (x : ℝ) < y := by exact_mod_cast hxy
  have hmono : ∀ s t : ℚ, x ≤ s → s < t → t ≤ y → p' t ≤ p' s := by
    intro s t h1 h2 h3
    have e := h0 s t h2 (p s) (p t)
    linarith [hP.lowF s t h1 h2 h3, hP.highG s t h1 h2 h3]
  have hend : p' y = p' x := by
    rw [hP.derivRight, hP.derivLeft]
    linarith [h0 x y hxy a c]
  have hrat : EqOn p' (fun _ => p' x) (Ioo (x : ℝ) y ∩ range (Rat.cast : ℚ → ℝ)) := by
    rintro u ⟨hu, s, rfl⟩
    have h1 : x < s := by exact_mod_cast hu.1
    have h2 : s < y := by exact_mod_cast hu.2
    have h3 := hmono x s le_rfl h1 h2.le
    have h4 := hmono s y h1.le h2 le_rfl
    rw [hend] at h4
    exact le_antisymm h3 h4
  have hall : EqOn p' (fun _ => p' x) (Ioo (x : ℝ) y) :=
    hrat.of_subset_closure (hP.cont.mono Ioo_subset_Icc_self) continuousOn_const
      inter_subset_left (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope p p' hxy'
    (fun u hu => (hP.deriv u hu).continuousWithinAt)
    (fun u hu => (hP.deriv u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
  rw [hall hu, hP.right, hP.left, hP.derivLeft] at he
  have e : (a - c) / ((y : ℝ) - x) = -((c - a) / ((y : ℝ) - x)) := by ring
  have e' : F x y a c ω = (a - c) / (y - x) := by linarith
  refine ⟨e', ?_⟩
  have := h0 x y hxy a c
  linarith

end

theorem LossStmt_holds : LossStmt := by
  intro Ω _ P _ F G q κ h hκ hno
  have hfam : MapFamily P F G := h.toMapFamily
  -- no interval has positive mass at zero input
  have hpos : ∀ l : ℚ, 0 < l →
      P {ω | 0 < (resid F G 0 l 0 0 ω).1 + (resid F G 0 l 0 0 ω).2} = 0 := by
    intro l hl
    have hcover : {ω | 0 < (resid F G 0 l 0 0 ω).1 + (resid F G 0 l 0 0 ω).2}
        ⊆ ⋃ (r : ℚ × ℚ) (_ : (0 : ℝ) < r.1 + r.2),
          {ω | (r.1 : ℝ) ≤ (resid F G 0 l 0 0 ω).1 ∧ (r.2 : ℝ) ≤ (resid F G 0 l 0 0 ω).2} := by
      intro ω hω
      have hω' : 0 < (resid F G 0 l 0 0 ω).1 + (resid F G 0 l 0 0 ω).2 := hω
      obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn
        (show -(resid F G 0 l 0 0 ω).2 < (resid F G 0 l 0 0 ω).1 by linarith)
      obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn
        (show -(u : ℝ) < (resid F G 0 l 0 0 ω).2 by linarith)
      have huv : (0 : ℝ) < u + v := by linarith
      exact mem_iUnion₂.2 ⟨(u, v), huv, hu2.le, hv2.le⟩
    refine measure_mono_null hcover
      (measure_iUnion_null fun r => measure_iUnion_null fun hr => ?_)
    by_contra hne
    refine hno l r.1 r.2 (P {ω | (r.1 : ℝ) ≤ (resid F G 0 l 0 0 ω).1 ∧
      (r.2 : ℝ) ≤ (resid F G 0 l 0 0 ω).2}).toReal hl hr
      (ENNReal.toReal_pos hne (measure_ne_top _ _)) fun x a c => ?_
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hm : Measurable fun f : ℚ × ℚ → ℝ × ℝ => f 0 := measurable_pi_apply 0
    have hB : MeasurableSet {f : ℚ × ℚ → ℝ × ℝ | (r.1 : ℝ) ≤ (f 0).1 ∧ (r.2 : ℝ) ≤ (f 0).2} :=
      (measurableSet_le measurable_const hm.fst).inter
        (measurableSet_le measurable_const hm.snd)
    have ht := loss_trans h x l hl a c _ hB
    simp only [mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, Rat.cast_zero, add_zero] at ht
    exact ht.ge
  have hrat : ∀ᵐ ω ∂P, ∀ x y : ℚ, x < y → ∀ s t : ℚ, F x y s t ω + G x y s t ω ≤ 0 := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun y => ?_
    refine eventually_imp_distrib_left.2 fun hxy => ae_all_iff.2 fun s =>
      ae_all_iff.2 fun t => ?_
    have hl : 0 < y - x := sub_pos.2 hxy
    have hB : MeasurableSet {f : ℚ × ℚ → ℝ × ℝ | 0 < (f 0).1 + (f 0).2} :=
      measurableSet_lt measurable_const
        ((measurable_pi_apply (0 : ℚ × ℚ)).fst.add (measurable_pi_apply (0 : ℚ × ℚ)).snd)
    have ht := loss_trans h x (y - x) hl s t _ hB
    simp only [mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, Rat.cast_zero, add_zero,
      add_sub_cancel] at ht
    rw [hpos _ hl] at ht
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) ht
    change 0 < (resid F G x y s t ω).1 + (resid F G x y s t ω).2
    rw [loss_sum]
    exact not_le.1 hω
  have hfb : ∀ᵐ ω ∂P, ∀ x y : ℚ, x < y → ∀ a c : ℝ,
      Tendsto (fun p : ℝ × ℝ => (F x y p.1 p.2 ω, G x y p.1 p.2 ω))
        (𝓝[Iio a ×ˢ Iio c] (a, c)) (𝓝 (F x y a c ω, G x y a c ω)) :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
      eventually_imp_distrib_left.2 fun hxy => hfam.fromBelow x y hxy
  have hnp : MassNonpos P F G := by
    filter_upwards [hrat, hfb] with ω h1 h2 x y hxy a c
    obtain ⟨s, hs, -, hsl⟩ := loss_seq a one_pos
    obtain ⟨t, ht, -, htl⟩ := loss_seq c one_pos
    exact le_of_tendsto' (loss_lim (h2 x y hxy a c) _ _ hs ht hsl htl)
      fun n => h1 x y hxy _ _
  -- the mass is not zero
  have hneg : ∃ x y : ℚ, x < y ∧ ∃ s t : ℚ, P {ω | F x y s t ω + G x y s t ω < 0} ≠ 0 := by
    by_contra hcon
    have h0 : ∀ᵐ ω ∂P, ∀ x y : ℚ, x < y → ∀ s t : ℚ, ¬ F x y s t ω + G x y s t ω < 0 := by
      refine ae_all_iff.2 fun x => ae_all_iff.2 fun y => ?_
      refine eventually_imp_distrib_left.2 fun hxy => ae_all_iff.2 fun s =>
        ae_all_iff.2 fun t => ?_
      rw [ae_iff]
      simp only [not_not]
      by_contra hne
      exact hcon ⟨x, y, hxy, s, t, hne⟩
    have haff : ∀ᵐ ω ∂P, ∀ x y : ℚ, x < y → ∀ a c : ℝ,
        F x y a c ω = (a - c) / (y - x) ∧ G x y a c ω = (c - a) / (y - x) := by
      filter_upwards [h0, hrat, hfb, h.path] with ω h1 h2 h3 h4
      have hz : ∀ s t : ℚ, s < t → ∀ a c : ℝ, F s t a c ω + G s t a c ω = 0 := by
        intro x y hxy a c
        obtain ⟨s, hs, -, hsl⟩ := loss_seq a one_pos
        obtain ⟨t, ht, -, htl⟩ := loss_seq c one_pos
        refine tendsto_nhds_unique (loss_lim (h3 x y hxy a c) _ _ hs ht hsl htl)
          (tendsto_const_nhds.congr fun n => ?_)
        exact (le_antisymm (h2 x y hxy _ _) (not_lt.1 (h1 x y hxy _ _))).symm
      intro x y hxy a c
      obtain ⟨p, p', hP, -⟩ := h4 x y hxy a c
      exact loss_affine hxy hz hP
    obtain ⟨x, y, a, c, hxy, hr⟩ := h.random hκ
    refine hr ⟨((a - c) / (y - x), (c - a) / (y - x)), ?_⟩
    filter_upwards [haff] with ω hω
    rw [(hω x y hxy a c).1, (hω x y hxy a c).2]
  obtain ⟨x0, y0, hxy0, s0, t0, hne⟩ := hneg
  obtain ⟨l, hl, rfl⟩ : ∃ l : ℚ, 0 < l ∧ y0 = x0 + l :=
    ⟨y0 - x0, sub_pos.2 hxy0, (add_sub_cancel x0 y0).symm⟩
  have h0neg : P {ω | (resid F G 0 l 0 0 ω).1 + (resid F G 0 l 0 0 ω).2 < 0} ≠ 0 := by
    have hB : MeasurableSet {f : ℚ × ℚ → ℝ × ℝ | (f 0).1 + (f 0).2 < 0} :=
      measurableSet_lt
        ((measurable_pi_apply (0 : ℚ × ℚ)).fst.add (measurable_pi_apply (0 : ℚ × ℚ)).snd)
        measurable_const
    have ht := loss_trans h x0 l hl s0 t0 _ hB
    simp only [mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, Rat.cast_zero, add_zero,
      loss_sum x0] at ht
    rwa [ht] at hne
  set B : ℕ → Set (ℚ × ℚ → ℝ × ℝ) := fun n => {f | ∀ s t : ℚ, |(s : ℝ)| ≤ 1 / (n + 1) →
    |(t : ℝ)| ≤ 1 / (n + 1) → (f (s, t)).1 + (f (s, t)).2 ≤ -(1 / (n + 1))} with hBdef
  have hBm : ∀ n, MeasurableSet (B n) := by
    intro n
    simp only [hBdef, ofPred_forall]
    exact .iInter fun s => .iInter fun t => .iInter fun _ => .iInter fun _ =>
      measurableSet_le
        ((measurable_pi_apply (s, t)).fst.add (measurable_pi_apply (s, t)).snd)
        measurable_const
  have hex : ∃ n : ℕ, P {ω | (fun p : ℚ × ℚ => resid F G 0 l p.1 p.2 ω) ∈ B n} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine h0neg (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hcon n),
      hfam.usc 0 l hl] with ω hω husc hlt
    have hlt' : F 0 l 0 0 ω + G 0 l 0 0 ω < 0 := by
      rw [← loss_sum]
      exact hlt
    set M := F 0 l 0 0 ω + G 0 l 0 0 ω with hM
    have hev : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), F 0 l z.1 z.2 ω + G 0 l z.1 z.2 ω < M / 2 :=
      (husc.1.add husc.2) (0, 0) (M / 2) (show M < M / 2 by linarith)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ (show 0 < -M / 2 by linarith))
    refine hω n fun s t hs ht => ?_
    have hd : dist ((s : ℝ), (t : ℝ)) (0, 0) < δ := by
      rw [Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs]
      exact max_lt (hs.trans_lt (hn.trans_le (min_le_left _ _)))
        (ht.trans_lt (hn.trans_le (min_le_left _ _)))
    have h1 := hball hd
    have h2 := hn.trans_le (min_le_right _ _)
    rw [loss_sum]
    linarith
  obtain ⟨n, hn⟩ := hex
  set τ : ℝ := 1 / (n + 1) with hτdef
  have hτ : 0 < τ := by positivity
  refine ⟨hnp, l, τ / 2, τ, (P {ω | (fun p : ℚ × ℚ => resid F G 0 l p.1 p.2 ω) ∈ B n}).toReal,
    hl, half_pos hτ, hτ, ENNReal.toReal_pos hn (measure_ne_top _ _), fun x a c => ?_⟩
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _), ← loss_trans h x l hl a c _ (hBm n)]
  have hxl : x < x + l := lt_add_of_pos_right x hl
  refine measure_mono_ae ?_
  filter_upwards [hfam.fromBelow x (x + l) hxl] with ω hω hE
  intro a' c' ha' hc'
  obtain ⟨s, hs1, hs2, hsl⟩ := loss_seq (a' - a) (half_pos hτ)
  obtain ⟨t, ht1, ht2, htl⟩ := loss_seq (c' - c) (half_pos hτ)
  have hsl' : Tendsto (fun m => a + (s m : ℝ)) atTop (𝓝 a') := by
    have := hsl.const_add a
    rwa [add_sub_cancel] at this
  have htl' : Tendsto (fun m => c + (t m : ℝ)) atTop (𝓝 c') := by
    have := htl.const_add c
    rwa [add_sub_cancel] at this
  refine le_of_tendsto' (loss_lim (hω a' c') (fun m => a + (s m : ℝ)) (fun m => c + (t m : ℝ))
    (fun m => by linarith [hs1 m]) (fun m => by linarith [ht1 m]) hsl' htl') fun m => ?_
  have hbs : |(s m : ℝ)| ≤ τ := by
    obtain ⟨h1, h2⟩ := abs_le.1 ha'
    exact abs_le.2 ⟨by linarith [hs2 m], by linarith [hs1 m]⟩
  have hbt : |(t m : ℝ)| ≤ τ := by
    obtain ⟨h1, h2⟩ := abs_le.1 hc'
    exact abs_le.2 ⟨by linarith [ht2 m], by linarith [ht1 m]⟩
  have h3 := hE (s m) (t m) hbs hbt
  rwa [loss_sum] at h3

end ArwHyper.Paths
