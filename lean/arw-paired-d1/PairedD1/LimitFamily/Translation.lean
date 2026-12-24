/-
Line 931: a deterministic translation of the inputs does not change the law of the
residual field. The change of origins moves the input pair by integers, and the oscillation bound
replaces the random right input by its target.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.Basics
import PairedD1.LimitFamily.DiscreteMeasurable
import PairedD1.LimitFamily.ScaleFacts

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- Concentration of a random displacement around `γ` times the input unit. -/
private lemma L7b_conc (C γ h : ℝ) (m : ℕ → ℕ) (D : ℕ → ℝ) (d J : ℕ → ℤ)
    (Δ : ℕ → LineEnv → ℤ) (lam : Model) (hD : ∀ᶠ j in atTop, 0 < D j)
    (htail : ∀ᶠ j in atTop, ∀ t : ℝ, 1 ≤ t →
      lawLeft lam {ω | C * (Real.sqrt (m j * t * (|(d j : ℝ)| + m j * |(J j : ℝ)|)) + m j * t)
        < |(Δ j ω : ℝ) - d j - m j * J j|} ≤ ENNReal.ofReal (2 * Real.exp (-t)))
    (hm : Tendsto (fun j => (m j : ℝ) / D j) atTop (𝓝 0))
    (hb : Tendsto (fun j => (|(d j : ℝ)| + m j * |(J j : ℝ)|) / D j) atTop (𝓝 h))
    (hlim : Tendsto (fun j => ((d j : ℝ) + m j * J j) / D j) atTop (𝓝 γ)) (δ : ℝ)
    (hδ : 0 < δ) :
    Tendsto (fun j => lawLeft lam {ω | δ * D j < |(Δ j ω : ℝ) - γ * D j|}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨ρ, hρ0, hρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
  have hρpos : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  set t : ℝ := max 1 (Real.log (2 / ρ)) with htdef
  have ht : 1 ≤ t := le_max_left _ _
  have hexp : 2 * Real.exp (-t) ≤ ρ := by
    have h1 : Real.log (2 / ρ) ≤ t := le_max_right _ _
    have h2 : Real.exp (-t) ≤ ρ / 2 := by
      calc Real.exp (-t) ≤ Real.exp (Real.log (ρ / 2)) := by
            refine Real.exp_le_exp.2 ?_
            rw [Real.log_div hρpos.ne' two_ne_zero]
            rw [Real.log_div two_ne_zero hρpos.ne'] at h1
            linarith
        _ = ρ / 2 := Real.exp_log (half_pos hρpos)
    linarith
  have hg : Tendsto (fun j => C * (Real.sqrt ((m j : ℝ) / D j * t
      * ((|(d j : ℝ)| + m j * |(J j : ℝ)|) / D j)) + (m j : ℝ) / D j * t)) atTop (𝓝 0) := by
    have h1 := ((hm.mul_const t).mul hb).sqrt
    have h2 := (h1.add (hm.mul_const t)).const_mul C
    simpa using h2
  filter_upwards [hD, htail, hg.eventually (gt_mem_nhds (half_pos hδ)),
    (Metric.tendsto_nhds.1 hlim) (δ / 2) (half_pos hδ)] with j hDj ht' hgj hlj
  refine le_trans (measure_mono ?_) ((ht' t ht).trans
    ((ENNReal.ofReal_le_ofReal hexp).trans ?_))
  swap
  · rw [ENNReal.ofReal_coe_nnreal]
    exact hρ.le
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  have e : Real.sqrt (m j * t * (|(d j : ℝ)| + m j * |(J j : ℝ)|))
      = Real.sqrt ((m j : ℝ) / D j * t * ((|(d j : ℝ)| + m j * |(J j : ℝ)|) / D j)) * D j := by
    conv_rhs => rw [← Real.sqrt_sq hDj.le]
    rw [← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hDj.le]
    congr 1
    field_simp
  have h1 : C * (Real.sqrt (m j * t * (|(d j : ℝ)| + m j * |(J j : ℝ)|)) + m j * t)
      < δ / 2 * D j := by
    have h2 := mul_lt_mul_of_pos_right hgj hDj
    refine lt_of_eq_of_lt ?_ h2
    rw [e]
    field_simp
  have h3 : |(d j : ℝ) + m j * J j - γ * D j| < δ / 2 * D j := by
    rw [Real.dist_eq] at hlj
    have h4 := mul_lt_mul_of_pos_right hlj hDj
    refine lt_of_eq_of_lt ?_ h4
    rw [show (d j : ℝ) + m j * J j - γ * D j = (((d j : ℝ) + m j * J j) / D j - γ) * D j by
      field_simp, abs_mul, abs_of_pos hDj]
  refine h1.trans ?_
  have h5 := abs_sub_le (Δ j ω : ℝ) ((d j : ℝ) + m j * J j) (γ * D j)
  rw [show (Δ j ω : ℝ) - d j - m j * J j = (Δ j ω : ℝ) - ((d j : ℝ) + m j * J j) by ring]
  linarith

/-- The affine part of the responses at the input pair `p`. -/
private noncomputable def L7b_aff (l : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - p.2) / l, (p.2 - p.1) / l)

/-- Normalized responses of the sites `1, ..., m` at finitely many integer inputs, centered. -/
private noncomputable def L7b_X {ι : Type} (lam : Model) (θ U : ℝ) (m : ℕ) (a c : ι → ℤ) (g : ι → ℝ × ℝ)
    (ω : LineEnv) : ι → ℝ × ℝ :=
  fun i => U⁻¹ • resp lam θ ω 0 m (a i) (c i) - g i

private lemma L7b_X_meas (𝓜 : Set Model) {ι : Type} (sh : LineShiftStmt 𝓜) {lam : Model} (hlam : lam ∈ 𝓜) (θ U : ℝ)
    (m : ℕ) (a c : ι → ℤ) (g : ι → ℝ × ℝ) : Measurable (L7b_X lam θ U m a c g) :=
  Measurable.of_eval fun i =>
    (((sh lam hlam).1 θ 0 m (a i) (c i)).const_smul U⁻¹).sub_const (g i)

private lemma L7b_measF {lam : Model} {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ) (x y : ℚ)
    (u v : ℝ) : Measurable fun ω => limF r x y u v ω :=
  Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limF r x y z.1.1 z.1.2 z.2)
    (f := fun ω => ((u, v), ω)) (measurable_limF r x y) measurable_prodMk_left

private lemma L7b_measG {lam : Model} {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ) (x y : ℚ)
    (u v : ℝ) : Measurable fun ω => limG r x y u v ω :=
  Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limG r x y z.1.1 z.1.2 z.2)
    (f := fun ω => ((u, v), ω)) (measurable_limG r x y) measurable_prodMk_left

/-- Centered responses at integer inputs converge in distribution to the residual of the limit. -/
private lemma L7b_limit (𝓜 : Set Model) {ι : Type} [Fintype ι] (sh : LineShiftStmt 𝓜) (pts : PointsStmt 𝓜)
    {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (r : Rep lam S φ) (x y : ℚ) (hxy : x < y) (p g : ι → ℝ × ℝ)
    (a c : ι → ℕ → ℤ)
    (ha : ∀ i, Tendsto (fun j => (a i j : ℝ) / S.inUnit (φ j)) atTop (𝓝 (p i).1))
    (hc : ∀ i, Tendsto (fun j => (c i j : ℝ) / S.inUnit (φ j)) atTop (𝓝 (p i).2)) :
    TendstoInDistribution
      (fun j => L7b_X lam (S.θ (φ j) + (⌊(S.n (φ j) : ℚ) * x⌋ : ℤ) * lam.rho)
        (S.unit (φ j)) (Scale_m S (φ j) x y) (fun i => a i j) (fun i => c i j) g)
      atTop
      (fun ω i => (limF r x y (p i).1 (p i).2 ω, limG r x y (p i).1 (p i).2 ω) - g i)
      (fun _ => lawLeft lam) r.P := by
  obtain ⟨-, -, hntop, hutop, -, -⟩ := Scale_scales 𝓜 hS φ hφ x y hxy
  have hZ : Measurable fun ω i => (limF r x y (p i).1 (p i).2 ω,
      limG r x y (p i).1 (p i).2 ω) - g i := by
    refine Measurable.of_eval fun i => (Measurable.prodMk ?_ ?_).sub_const _
    · exact L7b_measF r x y _ _
    · exact L7b_measG r x y _ _
  let V : ℕ → r.Ω → ι → ℝ × ℝ := fun j ω i => ydisc r j x y (a i j) (c i j) ω - g i
  have hV : ∀ j, Measurable (V j) := fun j => Measurable.of_eval fun i =>
    (((measurable_pi_apply _).comp (r.meas_d j)).prodMk
      ((measurable_pi_apply _).comp (r.meas_d j))).sub_const _
  have hVZ : TendstoInMeasure r.P V atTop (fun ω i => (limF r x y (p i).1 (p i).2 ω,
      limG r x y (p i).1 (p i).2 ω) - g i) := by
    refine tendstoInMeasure_iff_norm.2 fun ε hε => ?_
    have h1 : ∀ i, Tendsto (fun j => r.P {ω | ε / 2 < bigger (ydisc r j x y (a i j) (c i j) ω
        - (limF r x y (p i).1 (p i).2 ω, limG r x y (p i).1 (p i).2 ω))}) atTop (𝓝 0) :=
      fun i => (pts lam b B κ q S hS φ hφ r x y hxy (p i).1 (p i).2).2 (a i) (c i) (ha i) (hc i)
        _ (half_pos hε)
    have h2 := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Finset.sum_const_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun j => ?_
    refine (measure_mono ?_).trans (measure_biUnion_finset_le Finset.univ _)
    intro ω hω
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq]
    by_contra hcon
    push Not at hcon
    rw [Set.mem_ofPred_eq] at hω
    refine absurd hω (not_le.2 ?_)
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hε).le).2 fun i => ?_)
      (half_lt_self hε)
    have e : V j ω i - ((limF r x y (p i).1 (p i).2 ω, limG r x y (p i).1 (p i).2 ω) - g i)
        = ydisc r j x y (a i j) (c i j) ω
          - (limF r x y (p i).1 (p i).2 ω, limG r x y (p i).1 (p i).2 ω) :=
      sub_sub_sub_cancel_right _ _ _
    rw [Pi.sub_apply, e]
    exact hcon i
  have hdist := hVZ.tendstoInDistribution fun j => (hV j).aemeasurable
  refine ⟨fun j => (L7b_X_meas 𝓜 sh hS.lam_mem _ _ _ _ _ _).aemeasurable, hZ.aemeasurable, ?_⟩
  refine hdist.tendsto.congr' ?_
  filter_upwards [hntop.eventually_gt_atTop 0, hutop.eventually_gt_atTop 0] with j hnj huj
  apply Subtype.ext
  change r.P.map (V j) = (lawLeft lam).map _
  have hD : 0 < S.inUnit (φ j) := mul_pos hnj huj
  have hrat : ∀ z : ℤ, ⌊S.inUnit (φ j) * (ratIn (S.inUnit (φ j)) z : ℝ)⌋ = z := by
    intro z
    have hex : ∃ a' : ℚ, ⌊S.inUnit (φ j) * a'⌋ = z := by
      obtain ⟨w, hw1, hw2⟩ := exists_rat_btwn (show (z : ℝ) / S.inUnit (φ j)
          < ((z : ℝ) + 1) / S.inUnit (φ j) by
        exact div_lt_div_of_pos_right (lt_add_one _) hD)
      refine ⟨w, Int.floor_eq_iff.2 ⟨?_, ?_⟩⟩
      · rw [div_lt_iff₀ hD, mul_comm] at hw1
        exact hw1.le
      · rwa [lt_div_iff₀ hD, mul_comm] at hw2
    unfold ratIn
    rw [dite_eq_left hex]
    exact hex.choose_spec
  let h : (Coord → ℝ) → ι → ℝ × ℝ := fun Y i =>
    (Y (vc x y (ratIn (S.inUnit (φ j)) (a i j)) (ratIn (S.inUnit (φ j)) (c i j)) false),
      Y (vc x y (ratIn (S.inUnit (φ j)) (a i j)) (ratIn (S.inUnit (φ j)) (c i j)) true)) - g i
  have hh : Measurable h := Measurable.of_eval fun i =>
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _)).sub_const _
  have hcoord : AEMeasurable (fun ω => coord lam S (φ j) ω) (lawLeft lam) := by
    exact (L5a_holds 𝓜 sh lam S hS.lam_mem (φ j)).aemeasurable
  have e1 : r.P.map (V j) = (r.P.map (r.Yd j)).map h :=
    (Measure.map_map hh (r.meas_d j)).symm
  rw [e1, r.law j, AEMeasurable.map_map_of_aemeasurable hh.aemeasurable hcoord]
  set u : ℤ := ⌊(S.n (φ j) : ℚ) * x⌋ with hudef
  set X : LineEnv → ι → ℝ × ℝ := L7b_X lam (S.θ (φ j) + u * lam.rho) (S.unit (φ j))
    (Scale_m S (φ j) x y) (fun i => a i j) (fun i => c i j) g with hXdef
  have hX : Measurable X := L7b_X_meas 𝓜 sh hS.lam_mem _ _ _ _ _ _
  have e2 : (h ∘ fun ω => coord lam S (φ j) ω) = X ∘ trans u := by
    funext ω i
    have hd : ∀ (s : Bool) (z w : ℤ), coord lam S (φ j) ω
          (vc x y (ratIn (S.inUnit (φ j)) z) (ratIn (S.inUnit (φ j)) w) s)
        = pick s (discAt lam (S.θ (φ j)) S (φ j) x y z w ω) := by
      intro s z w
      change (if x < y then _ else _) = _
      rw [ite_eq_left hxy, hrat, hrat]
    have hs := (sh lam hS.lam_mem).2.2 (S.θ (φ j)) ω u (Scale_m S (φ j) x y) (a i j) (c i j)
    have hd2 : discAt lam (S.θ (φ j)) S (φ j) x y (a i j) (c i j) ω
        = (S.unit (φ j))⁻¹ • resp lam (S.θ (φ j)) ω u (Scale_m S (φ j) x y) (a i j) (c i j) := by
      refine Prod.ext ?_ ?_
      · exact div_eq_inv_mul _ _
      · exact div_eq_inv_mul _ _
    change (coord lam S (φ j) ω _, coord lam S (φ j) ω _) - g i = _
    rw [hd, hd]
    change discAt lam (S.θ (φ j)) S (φ j) x y (a i j) (c i j) ω - g i = _
    rw [hd2, hs]
    rfl
  rw [e2, ← Measure.map_map hX ((sh lam hS.lam_mem).2.1 u).measurable,
    ((sh lam hS.lam_mem).2.1 u).map_eq]

theorem L7b_holds (𝓜 : Set Model) : L7b 𝓜 := by
  intro co sh osc pts lam b B κ q S hS φ hφ r x y hxy α γ
  have hlam := hS.lam_mem
  obtain ⟨hmn, hmtop, hntop, hutop, hq, hQu⟩ := Scale_scales 𝓜 hS φ hφ x y hxy
  have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  set l : ℝ := (y : ℝ) - x with hldef
  let m : ℕ → ℕ := fun j => Scale_m S (φ j) x y
  let U : ℕ → ℝ := fun j => S.unit (φ j)
  let D : ℕ → ℝ := fun j => S.inUnit (φ j)
  let θ : ℕ → ℝ := fun j => S.θ (φ j) + (⌊(S.n (φ j) : ℚ) * x⌋ : ℤ) * lam.rho
  have hDtop : Tendsto D atTop atTop := hntop.atTop_mul_atTop₀ hutop
  -- the finite dimensional laws
  have key : ∀ (ι : Type) [Fintype ι] (p : ι → ℝ × ℝ),
      r.P.map (fun ω i => resid (limF r) (limG r) x y ((p i).1 + α) ((p i).2 + γ) ω)
        = r.P.map (fun ω i => resid (limF r) (limG r) x y (p i).1 (p i).2 ω) := by
    intro ι _ p
    obtain ⟨C, -, hco⟩ := co lam hlam
    let A : ℕ → ℤ := fun j => ⌊D j * α⌋
    let J : ℕ → ℤ := fun j => ⌊U j * ((γ - α) / l)⌋
    have hco' : ∀ j, ∃ (T : LineEnv → LineEnv) (Δ : LineEnv → ℤ),
        MeasurePreserving T (lawLeft lam) (lawLeft lam) ∧ (1 ≤ m j →
          (∀ᵐ ω ∂lawLeft lam, ∀ a c : ℤ,
            resp lam (θ j) ω 0 (m j) (a + (A j + J j) - J j) (c + Δ ω)
              = resp lam (θ j) (T ω) 0 (m j) a c + (-(J j : ℝ), (J j : ℝ))) ∧
          ∀ t : ℝ, 1 ≤ t →
            lawLeft lam {ω | C * (Real.sqrt (m j * t
                  * (|((A j + J j : ℤ) : ℝ)| + m j * |(J j : ℝ)|)) + m j * t)
                < |(Δ ω : ℝ) - ((A j + J j : ℤ) : ℝ) - m j * J j|}
              ≤ ENNReal.ofReal (2 * Real.exp (-t))) := by
      intro j
      by_cases hm : 1 ≤ m j
      · obtain ⟨T, Δ, hT, -, h1, h2⟩ := hco (m j) hm (θ j) (A j + J j) (J j)
        exact ⟨T, Δ, hT, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨id, fun _ => 0, MeasurePreserving.id _, fun h => absurd h hm⟩
    choose T Δ hT hΔ using hco'
    let a : ι → ℕ → ℤ := fun i j => ⌊D j * (p i).1⌋
    let c : ι → ℕ → ℤ := fun i j => ⌊D j * (p i).2⌋
    let a' : ι → ℕ → ℤ := fun i j => a i j + A j
    let c' : ι → ℕ → ℤ := fun i j => ⌊D j * ((p i).2 + γ)⌋
    have haD : ∀ i, Tendsto (fun j => (a i j : ℝ) / D j) atTop (𝓝 (p i).1) := fun i =>
      Scale_floor D hDtop _
    have hcD : ∀ i, Tendsto (fun j => (c i j : ℝ) / D j) atTop (𝓝 (p i).2) := fun i =>
      Scale_floor D hDtop _
    have hAD : Tendsto (fun j => (A j : ℝ) / D j) atTop (𝓝 α) := Scale_floor D hDtop _
    have ha'D : ∀ i, Tendsto (fun j => (a' i j : ℝ) / D j) atTop (𝓝 ((p i).1 + α)) := by
      intro i
      refine ((haD i).add hAD).congr fun j => ?_
      simp only [a', Int.cast_add, add_div]
    have hc'D : ∀ i, Tendsto (fun j => (c' i j : ℝ) / D j) atTop (𝓝 ((p i).2 + γ)) := fun i =>
      Scale_floor D hDtop _
    have hJU : Tendsto (fun j => (J j : ℝ) / U j) atTop (𝓝 ((γ - α) / l)) :=
      Scale_floor U hutop _
    set g : ι → ℝ × ℝ := fun i => L7b_aff l (p i) with hgdef
    set g' : ι → ℝ × ℝ := fun i => L7b_aff l ((p i).1 + α, (p i).2 + γ) with hg'def
    set X : ℕ → LineEnv → ι → ℝ × ℝ := fun j =>
      L7b_X lam (θ j) (U j) (m j) (fun i => a i j) (fun i => c i j) g with hXdef
    set X' : ℕ → LineEnv → ι → ℝ × ℝ := fun j =>
      L7b_X lam (θ j) (U j) (m j) (fun i => a' i j) (fun i => c' i j) g' with hX'def
    have hX := L7b_limit 𝓜 sh pts hS φ hφ r x y hxy p g a c haD hcD
    have hX' := L7b_limit 𝓜 sh pts hS φ hφ r x y hxy
      (fun i => ((p i).1 + α, (p i).2 + γ)) g' a' c' ha'D hc'D
    have hXm : ∀ j, Measurable (X j) := fun j => L7b_X_meas 𝓜 sh hlam _ _ _ _ _ _
    have hX'm : ∀ j, Measurable (X' j) := fun j => L7b_X_meas 𝓜 sh hlam _ _ _ _ _ _
    have hW : TendstoInDistribution (fun j => X j ∘ T j) atTop
        (fun ω i => (limF r x y (p i).1 (p i).2 ω, limG r x y (p i).1 (p i).2 ω) - g i)
        (fun _ => lawLeft lam) r.P := by
      refine ⟨fun j => ((hXm j).comp (hT j).measurable).aemeasurable, hX.aemeasurable_limit, ?_⟩
      refine hX.tendsto.congr fun j => Subtype.ext ?_
      change (lawLeft lam).map (X j) = (lawLeft lam).map (X j ∘ T j)
      rw [← Measure.map_map (hXm j) (hT j).measurable, (hT j).map_eq]
    have hsub : TendstoInMeasure (lawLeft lam) (X' - fun j => X j ∘ T j) atTop 0 := by
      refine tendstoInMeasure_iff_norm.2 fun ε hε => ?_
      have h1 : ∀ i, Tendsto (fun j => lawLeft lam {ω | ε ≤ ‖X' j ω i - X j (T j ω) i‖}) atTop
          (𝓝 0) := by
        intro i
        refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
        obtain ⟨ρ, hρ0, hρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
        have hρpos : (0 : ℝ) < ρ := by exact_mod_cast hρ0
        set α₀ : ℝ := ((p i).1 + α) / (l * q l) with hα₀
        set γ₀ : ℝ := ((p i).2 + γ) / (l * q l) with hγ₀
        have hlq : 0 < l * q l := mul_pos hl hq
        set ε₀ : ℝ := min ((ρ : ℝ) / 2) (ε / (4 * (q l + 1))) with hε₀def
        have hε₀ : 0 < ε₀ := lt_min (half_pos hρpos) (div_pos hε (by linarith))
        obtain ⟨δ, Q₀, m₀, hδ, hosc⟩ :=
          osc lam b B ⟨hlam, hS.b_pos, hS.b_le, hS.B_lt⟩ α₀ γ₀ ε₀ hε₀
        let BD : ℕ → ℝ := fun j => bigD (S.Q (φ j)) (m j)
        have hBD : Tendsto (fun j => BD j / D j) atTop (𝓝 (l * q l)) := by
          have h0 : Tendsto (fun j => ((S.n (φ j) : ℝ))⁻¹) atTop (𝓝 0) := hntop.inv_tendsto_atTop
          have h1 := (hmn.add h0).mul hQu
          rw [add_zero] at h1
          refine h1.congr fun j => ?_
          change _ = ((m j : ℝ) + 1) * S.Q (φ j) (m j) / ((S.n (φ j) : ℝ) * U j)
          rw [mul_div_mul_comm, add_div, one_div]
        have hBDpos : ∀ᶠ j in atTop, 0 < BD j := by
          filter_upwards [hBD.eventually (lt_mem_nhds hlq), hDtop.eventually_gt_atTop 0]
            with j h1 h2
          exact (div_pos_iff_of_pos_right h2).1 h1
        have hnear : ∀ (z : ℕ → ℝ) (w : ℝ), Tendsto (fun j => z j / D j) atTop (𝓝 w) →
            ∀ η' : ℝ, 0 < η' → ∀ᶠ j in atTop, |z j - w / (l * q l) * BD j| ≤ η' * BD j := by
          intro z w hz η' hη'
          have h1 : Tendsto (fun j => z j / BD j) atTop (𝓝 (w / (l * q l))) := by
            refine (hz.div hBD hlq.ne').congr' ?_
            filter_upwards [hDtop.eventually_gt_atTop 0] with j hj
            exact div_div_div_cancel_right₀ hj.ne' _ _
          filter_upwards [(Metric.tendsto_nhds.1 h1) η' hη', hBDpos] with j hj hpos
          rw [Real.dist_eq] at hj
          have h2 := mul_le_mul_of_nonneg_right hj.le hpos.le
          refine le_of_eq_of_le ?_ h2
          rw [show z j - w / (l * q l) * BD j = (z j / BD j - w / (l * q l)) * BD j by
            rw [sub_mul (z j / BD j), div_mul_cancel₀ _ hpos.ne'], abs_mul, abs_of_pos hpos]
        have hbad : Tendsto (fun j => lawLeft lam
            {ω | δ * (l * q l) / 4 * D j < |(Δ j ω : ℝ) - γ * D j|}) atTop (𝓝 0) := by
          have hJD : Tendsto (fun j => (J j : ℝ) / D j) atTop (𝓝 0) := by
            have h1 := hJU.mul hntop.inv_tendsto_atTop
            rw [mul_zero] at h1
            refine h1.congr fun j => ?_
            change (J j : ℝ) / U j * ((S.n (φ j) : ℝ))⁻¹ = (J j : ℝ) / ((S.n (φ j) : ℝ) * U j)
            rw [← div_eq_mul_inv, div_div, mul_comm]
          have hmJ : ∀ w : ℕ → ℝ, ∀ᶠ j in atTop,
              (m j : ℝ) / S.n (φ j) * (w j / U j) = (m j : ℝ) * w j / D j := by
            intro w
            filter_upwards [hntop.eventually_gt_atTop 0] with j hj
            change _ = (m j : ℝ) * w j / ((S.n (φ j) : ℝ) * U j)
            rw [div_mul_div_comm]
          have hdD : Tendsto (fun j => ((A j + J j : ℤ) : ℝ) / D j) atTop (𝓝 α) := by
            have h1 := hAD.add hJD
            rw [add_zero] at h1
            refine h1.congr fun j => ?_
            rw [Int.cast_add, add_div]
          refine L7b_conc C γ (|α| + l * |(γ - α) / l|) m D (fun j => A j + J j) J Δ
            lam (hDtop.eventually_gt_atTop 0) ?_ ?_ ?_ ?_ _
            (by have := mul_pos hδ hlq; linarith)
          · filter_upwards [hmtop.eventually_ge_atTop 1] with j hj
            exact (hΔ j hj).2
          · have h1 := hmn.mul hutop.inv_tendsto_atTop
            rw [mul_zero] at h1
            refine h1.congr' ?_
            filter_upwards [hntop.eventually_gt_atTop 0] with j hj
            change (m j : ℝ) / (S.n (φ j) : ℝ) * (U j)⁻¹ = (m j : ℝ) / ((S.n (φ j) : ℝ) * U j)
            rw [← div_eq_mul_inv, div_div]
          · refine (hdD.abs.add (hmn.mul hJU.abs)).congr' ?_
            filter_upwards [hmJ fun j => |(J j : ℝ)|, hDtop.eventually_gt_atTop 0,
              hutop.eventually_gt_atTop 0] with j h1 h2 h3
            change |((A j + J j : ℤ) : ℝ) / D j|
              + (m j : ℝ) / S.n (φ j) * |(J j : ℝ) / U j|
              = (|((A j + J j : ℤ) : ℝ)| + (m j : ℝ) * |(J j : ℝ)|) / D j
            have h3' : 0 < U j := h3
            rw [abs_div, abs_div, abs_of_pos h2, abs_of_pos h3', h1, ← add_div]
          · have h1 := hdD.add (hmn.mul hJU)
            rw [mul_div_cancel₀ _ hl.ne', add_sub_cancel] at h1
            refine h1.congr' ?_
            filter_upwards [hmJ fun j => (J j : ℝ)] with j h2
            rw [h2, ← add_div]
        have hQsmall : ∀ᶠ j in atTop, S.Q (φ j) (m j) / U j < q l + 1 :=
          hQu.eventually (gt_mem_nhds (lt_add_one _))
        have hJe : ∀ᶠ j in atTop, |(J j : ℝ) / U j - (γ - α) / l| < ε / 2 := by
          filter_upwards [(Metric.tendsto_nhds.1 hJU) (ε / 2) (half_pos hε)] with j hj
          rwa [Real.dist_eq] at hj
        filter_upwards [hbad.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal (ρ / 2) by
            exact ENNReal.ofReal_pos.2 (half_pos hρpos))), hQsmall, hJe,
          (hS.low_top.comp hφ.tendsto_atTop).eventually_ge_atTop Q₀,
          hmtop.eventually_ge_atTop (max m₀ 1), hutop.eventually_gt_atTop 0,
          hDtop.eventually_gt_atTop 0, hBDpos,
          hnear (fun j => a' i j) _ (ha'D i) δ hδ, hnear (fun j => c' i j) _ (hc'D i) δ hδ,
          hnear (fun j => (c i j : ℝ) + γ * D j) ((p i).2 + γ) (by
            refine ((hcD i).add_const γ).congr' ?_
            filter_upwards [hDtop.eventually_gt_atTop 0] with j hj
            rw [add_div, mul_div_cancel_right₀ _ hj.ne']) (δ / 2) (half_pos hδ),
          hBD.eventually (lt_mem_nhds (half_lt_self hlq))]
          with j hbadj hQj hJj hQ0j hmj huj hDj hBDj haj hcj hcgj hBDD
        have hm1 : 1 ≤ m j := (le_max_right _ _).trans hmj
        have hsc : ScalesUpTo lam b B (S.Q (φ j)) (m j) :=
          ⟨fun k hk _ => hS.pos _ k hk, fun k k' h1 h2 _ => hS.ratio _ k k' h1 h2,
            fun k hk _ θ => hS.moment _ k hk θ⟩
        have hQpos : 0 < S.Q (φ j) (m j) := hS.pos _ _ hm1
        have hO := hosc (m j) (S.Q (φ j)) hsc hQ0j (m j) ((le_max_left _ _).trans hmj) hm1 le_rfl
          (θ j)
        obtain ⟨hid, -⟩ := hΔ j hm1
        set N : Set LineEnv := {ω | ¬ ∀ a c : ℤ,
          resp lam (θ j) ω 0 (m j) (a + (A j + J j) - J j) (c + Δ j ω)
            = resp lam (θ j) (T j ω) 0 (m j) a c + (-(J j : ℝ), (J j : ℝ))} with hNdef
        have hN : lawLeft lam N = 0 := ae_iff.1 hid
        have hsub : {ω | ε ≤ ‖X' j ω i - X j (T j ω) i‖} ⊆ N ∪
            ({ω | ∃ a c a' c' : ℤ,
              |(a : ℝ) - α₀ * BD j| ≤ δ * BD j ∧ |(c : ℝ) - γ₀ * BD j| ≤ δ * BD j ∧
              |(a' : ℝ) - α₀ * BD j| ≤ δ * BD j ∧ |(c' : ℝ) - γ₀ * BD j| ≤ δ * BD j ∧
              ε₀ * S.Q (φ j) (m j)
                < bigger (resp lam (θ j) ω 0 (m j) a c - resp lam (θ j) ω 0 (m j) a' c')} ∪
            {ω | δ * (l * q l) / 4 * D j < |(Δ j ω : ℝ) - γ * D j|}) := by
          intro ω hω
          rcases Classical.em (ω ∈ N) with hn | hn
          · exact Or.inl hn
          refine Or.inr ?_
          by_cases hb : δ * (l * q l) / 4 * D j < |(Δ j ω : ℝ) - γ * D j|
          · exact Or.inr hb
          refine Or.inl ⟨a' i j, c' i j, a' i j, c i j + Δ j ω, haj, hcj, haj, ?_, ?_⟩
          · have h1 : δ * (l * q l) / 4 * D j ≤ δ / 2 * BD j := by
              rw [lt_div_iff₀ hDj] at hBDD
              have := mul_le_mul_of_nonneg_left hBDD.le (half_pos hδ).le
              linarith
            have h2 := abs_add_le ((c i j : ℝ) + γ * D j - γ₀ * BD j) ((Δ j ω : ℝ) - γ * D j)
            have e : (c i j : ℝ) + γ * D j - γ₀ * BD j + ((Δ j ω : ℝ) - γ * D j)
                = ((c i j + Δ j ω : ℤ) : ℝ) - γ₀ * BD j := by
              push_cast; ring
            rw [e] at h2
            have h3 := (not_lt.1 hb).trans h1
            linarith
          · have hid' := not_not.1 hn (a i j) (c i j)
            have ha' : a i j + (A j + J j) - J j = a' i j := by
              simp only [a']; ring
            rw [ha'] at hid'
            have hT' : resp lam (θ j) (T j ω) 0 (m j) (a i j) (c i j)
                = resp lam (θ j) ω 0 (m j) (a' i j) (c i j + Δ j ω)
                  - (-(J j : ℝ), (J j : ℝ)) := eq_sub_of_add_eq hid'.symm
            set P := resp lam (θ j) ω 0 (m j) (a' i j) (c' i j) with hP
            set R := resp lam (θ j) ω 0 (m j) (a' i j) (c i j + Δ j ω) with hR
            set e : ℝ := (J j : ℝ) / U j - (γ - α) / l with he
            have hdiff : X' j ω i - X j (T j ω) i = (U j)⁻¹ • (P - R) + (-e, e) := by
              change (U j)⁻¹ • P - g' i
                - ((U j)⁻¹ • resp lam (θ j) (T j ω) 0 (m j) (a i j) (c i j) - g i) = _
              rw [hT']
              refine Prod.ext ?_ ?_
              · simp only [hg'def, hgdef, L7b_aff, he, Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
                  smul_eq_mul]
                ring
              · simp only [hg'def, hgdef, L7b_aff, he, Prod.snd_sub, Prod.snd_add, Prod.smul_snd,
                  smul_eq_mul]
                ring
            have h1 : ε ≤ ‖(U j)⁻¹ • (P - R)‖ + ‖((-e, e) : ℝ × ℝ)‖ := by
              refine le_trans ?_ (norm_add_le _ _)
              rw [← hdiff]
              exact hω
            have h2 : ‖((-e, e) : ℝ × ℝ)‖ = |e| := by
              simp [Prod.norm_def]
            have h3 : ‖(U j)⁻¹ • (P - R)‖ = bigger (P - R) / U j := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 huj), inv_mul_eq_div]
              rfl
            rw [h2, h3] at h1
            have h4 : ε / 2 ≤ bigger (P - R) / U j := by linarith
            rw [le_div_iff₀ huj] at h4
            refine lt_of_lt_of_le ?_ h4
            have h5 : ε₀ * S.Q (φ j) (m j) ≤ ε / (4 * (q l + 1)) * ((q l + 1) * U j) := by
              refine mul_le_mul (min_le_right _ _) ?_ hQpos.le
                (div_nonneg hε.le (by linarith))
              exact ((div_lt_iff₀ huj).1 hQj).le
            have h6 : ε / (4 * (q l + 1)) * ((q l + 1) * U j) = ε / 4 * U j := by
              have : q l + 1 ≠ 0 := by linarith
              field_simp
            have h7 : ε / 4 * U j < ε / 2 * U j :=
              mul_lt_mul_of_pos_right (by linarith) huj
            linarith
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        rw [hN, zero_add]
        refine (measure_union_le _ _).trans ?_
        refine (add_le_add (hO.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) hbadj.le).trans ?_
        rw [← ENNReal.ofReal_add (half_pos hρpos).le (half_pos hρpos).le, add_halves,
          ENNReal.ofReal_coe_nnreal]
        exact hρ.le
      have h2 := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => h1 i
      rw [Finset.sum_const_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
        fun j => ?_
      refine (measure_mono ?_).trans (measure_biUnion_finset_le Finset.univ _)
      intro ω hω
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq]
      by_contra hcon
      push Not at hcon
      rw [Set.mem_ofPred_eq] at hω
      refine absurd hω (not_le.2 ?_)
      rw [Pi.zero_apply, sub_zero, pi_norm_lt_iff hε]
      exact hcon
    have hfin := tendstoInDistribution_of_tendstoInMeasure_sub X' _ hW hsub
      fun j => (hX'm j).aemeasurable
    exact tendstoInDistribution_unique X' hX' hfin
  -- from finitely many points to the field
  have hmeas : ∀ u v : ℝ, Measurable fun ω => resid (limF r) (limG r) x y u v ω := by
    intro u v
    refine (Measurable.sub_const ?_ _).prodMk (Measurable.sub_const ?_ _)
    · exact L7b_measF r x y u v
    · exact L7b_measG r x y u v
  have h1 : Measurable fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) x y (p.1 + α) (p.2 + γ) ω :=
    Measurable.of_eval fun p => hmeas _ _
  have h2 : Measurable fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) x y p.1 p.2 ω :=
    Measurable.of_eval fun p => hmeas _ _
  refine IsProjectiveLimit.unique (P := fun I : Finset (ℝ × ℝ) =>
    (r.P.map fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) x y p.1 p.2 ω).map I.restrict)
    (fun I => ?_) (fun I => rfl)
  dsimp only
  rw [Measure.map_map (Finset.measurable_restrict I) h1,
    Measure.map_map (Finset.measurable_restrict I) h2]
  exact key I fun i => (i : ℝ × ℝ)

#print axioms L7b_holds

end ArwHyper
