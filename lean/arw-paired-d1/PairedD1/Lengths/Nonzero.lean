/-
`lengths:le:nonzero`: compactness, `paths:th:positive` in the limit, and transfer back.

The pulse is transferred by weak convergence on open sets. For the variance, `arctan` of a
response is a bounded continuous function that does not increase distances, so its variance
passes to the limit and bounds the variance of the response from below. The premises
`UpgradeStmt` and `NewScalesStmt` are not used.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Lengths.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace ArwHyper.Lengths

private lemma NonzeroPiece_qpos (dz : ℝ → ℝ) (h0 : ∀ r : ℝ, 0 < r → 0 ≤ dz r) (h1 : dz 1 = 1)
    (hs : ∀ r : ℝ, 0 < r → dz r ≤ Real.sqrt r) (s : ℝ) (hs0 : 0 < s) : 0 < qOf dz s := by
  have hbdd : BddAbove ((fun r => Pfun s r * dz r) '' Ioi 0) := by
    refine ⟨Real.sqrt s, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hr0 : 0 < r := hr
    have hx : 0 < s / r := div_pos hs0 hr0
    have hP : Pfun s r ≤ Real.sqrt (s / r) := by
      rw [Real.sqrt_eq_rpow]
      unfold Pfun
      rcases le_or_gt (s / r) 1 with h | h
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge hx h (by norm_num))
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le h.le (by norm_num))
    calc Pfun s r * dz r ≤ Real.sqrt (s / r) * Real.sqrt r :=
          mul_le_mul hP (hs r hr0) (h0 r hr0) (Real.sqrt_nonneg _)
      _ = Real.sqrt s := by
          rw [← Real.sqrt_mul hx.le, div_mul_cancel₀ _ hr0.ne']
  have h2 : 0 < Pfun s 1 * dz 1 := by
    rw [h1, mul_one]
    unfold Pfun
    rw [div_one]
    exact lt_min (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos hs0 _)
  exact lt_of_lt_of_le h2 (le_csSup hbdd ⟨1, mem_Ioi.2 one_pos, rfl⟩)

/-- The law of the residual pair does not depend on the position or on the inputs. -/
private lemma NonzeroPiece_law {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ)
    (hm : ∀ x y : ℚ, x < y → ∀ a c : ℝ, Measurable fun ω => (F x y a c ω, G x y a c ω))
    (hsh : ∀ x r : ℚ, 0 < r → ∀ a c : ℝ,
      P.map (fun ω => (F (0 + x) (r + x) a c ω, G (0 + x) (r + x) a c ω))
        = P.map (fun ω => (F 0 r a c ω, G 0 r a c ω)))
    (hin : ∀ x y : ℚ, x < y → ∀ α γ : ℝ,
      P.map (fun ω (p : ℝ × ℝ) => resid F G x y (p.1 + α) (p.2 + γ) ω)
        = P.map (fun ω (p : ℝ × ℝ) => resid F G x y p.1 p.2 ω))
    (x r : ℚ) (hr : 0 < r) (a c : ℝ) :
    P.map (fun ω => resid F G x (x + r) a c ω) = P.map (fun ω => resid F G 0 r 0 0 ω) := by
  have hres : ∀ u v : ℚ, u < v → ∀ a c : ℝ, Measurable fun ω => resid F G u v a c ω := by
    intro u v huv a c
    exact ((hm u v huv a c).fst.sub_const _).prodMk ((hm u v huv a c).snd.sub_const _)
  have h1 : P.map (fun ω => resid F G x (x + r) a c ω)
      = P.map (fun ω => resid F G 0 r a c ω) := by
    let d : ℝ × ℝ → ℝ × ℝ := fun w => (w.1 - (a - c) / r, w.2 - (c - a) / r)
    have hd : Measurable d :=
      (measurable_fst.sub_const _).prodMk (measurable_snd.sub_const _)
    have e1 : (fun ω => resid F G x (x + r) a c ω)
        = d ∘ fun ω => (F (0 + x) (r + x) a c ω, G (0 + x) (r + x) a c ω) := by
      funext ω
      simp only [resid, d, Function.comp_apply, zero_add, add_comm r x, Rat.cast_add,
        add_sub_cancel_left]
    have e2 : (fun ω => resid F G 0 r a c ω)
        = d ∘ fun ω => (F 0 r a c ω, G 0 r a c ω) := by
      funext ω
      simp only [resid, d, Function.comp_apply, Rat.cast_zero, sub_zero]
    have hxr : (0 : ℚ) + x < r + x := by linarith
    rw [e1, e2, ← Measure.map_map hd (hm _ _ hxr a c), ← Measure.map_map hd (hm 0 r hr a c),
      hsh x r hr a c]
  have h2 : P.map (fun ω => resid F G 0 r a c ω) = P.map (fun ω => resid F G 0 r 0 0 ω) := by
    have h := congrArg (Measure.map fun f : ℝ × ℝ → ℝ × ℝ => f (0, 0)) (hin 0 r hr a c)
    rw [Measure.map_map (measurable_pi_apply _)
        (Measurable.of_eval fun p => hres 0 r hr _ _),
      Measure.map_map (measurable_pi_apply _)
        (Measurable.of_eval fun p => hres 0 r hr _ _)] at h
    simpa only [Function.comp_def, zero_add] using h
  exact h1.trans h2

private lemma NonzeroPiece_lip (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have h : LipschitzWith 1 Real.arctan := by
    refine lipschitzWith_of_nnnorm_deriv_le Real.differentiable_arctan fun x => ?_
    rw [Real.deriv_arctan, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_le_one (by positivity)]
    nlinarith [sq_nonneg x]
  have := h.dist_le_mul a b
  simpa [Real.dist_eq] using this

/-- `arctan` does not increase the variance. -/
private lemma NonzeroPiece_var {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X) (h2 : MemLp X 2 P) :
    variance (fun ω => Real.arctan (X ω)) P ≤ variance X P := by
  set m : ℝ := ∫ ω, X ω ∂P with hmdef
  have hA : Measurable fun ω => Real.arctan (X ω) := Real.measurable_arctan.comp hX
  rw [← variance_sub_const hA.aestronglyMeasurable (Real.arctan m),
    variance_eq_integral hX.aemeasurable]
  refine (variance_le_expectation_sq (hA.sub_const _).aestronglyMeasurable).trans ?_
  have hint : Integrable (fun ω => (X ω - m) ^ 2) P :=
    (h2.sub (memLp_const m)).integrable_sq
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) hint
    (Eventually.of_forall fun ω => ?_)
  exact sq_le_sq.2 (NonzeroPiece_lip _ _)

/-- A response at zero has a second moment. -/
private lemma NonzeroPiece_mem {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X B : Ω → ℝ)
    (hX : Measurable X) (σ : ℝ) (hσ : 0 < σ) (hXB : ∀ ω, |X ω| ≤ B ω)
    (hmom : ∫⁻ ω, ENNReal.ofReal (Real.exp (B ω / σ)) ∂P ≤ 2) : MemLp X 2 P := by
  refine (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2
    ⟨(hX.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
  have hpt : ∀ ω, ENNReal.ofReal (X ω ^ 2)
      ≤ ENNReal.ofReal (2 * σ ^ 2) * ENNReal.ofReal (Real.exp (B ω / σ)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hB : 0 ≤ B ω := (abs_nonneg _).trans (hXB ω)
    have h1 := Real.quadratic_le_exp_of_nonneg (div_nonneg hB hσ.le)
    have h3 : X ω ^ 2 ≤ B ω ^ 2 := sq_le_sq.2 ((hXB ω).trans (le_abs_self _))
    have h4 : 0 ≤ B ω / σ := div_nonneg hB hσ.le
    have h5 : B ω ^ 2 = 2 * σ ^ 2 * ((B ω / σ) ^ 2 / 2) := by
      have := hσ.ne'
      field_simp
    calc X ω ^ 2 ≤ B ω ^ 2 := h3
      _ = 2 * σ ^ 2 * ((B ω / σ) ^ 2 / 2) := h5
      _ ≤ 2 * σ ^ 2 * Real.exp (B ω / σ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hmom (by norm_num))

theorem NonzeroPiece_holds (𝓜 : Set Model) : NonzeroPiece 𝓜 := by
  intro rescaleLim _ _ positive lam ε S hrec φ hφ Ω _ P _ F G R hfam dz hdz
  have hqpos : ∀ s : ℝ, 0 < s → 0 < qOf dz s := fun s hs =>
    NonzeroPiece_qpos dz hdz.nonneg hdz.one hdz.le_sqrt s hs
  by_contra hcon
  have hex : ∀ n : ℕ, ∃ s : ℚ, 0 < s ∧ qOf dz s / 2 ≤ dz s ∧
      ¬ ((∃ (r : ℚ) (u v : ℝ), (s : ℝ) / ((n : ℝ) + 1) ≤ r ∧ (r : ℝ) ≤ ((n : ℝ) + 1) * s ∧
            1 / ((n : ℝ) + 1) ≤ u + v ∧ |u| + |v| ≤ (n : ℝ) + 1 ∧
            Paths.Pulse P F G r (u * qOf dz r) (v * qOf dz r) (1 / ((n : ℝ) + 1))) ∧
          ∃ r : ℚ, (s : ℝ) / ((n : ℝ) + 1) ≤ r ∧ (r : ℝ) ≤ ((n : ℝ) + 1) * s ∧
            VarAt P F G (qOf dz) (1 / ((n : ℝ) + 1)) r) := by
    intro n
    by_contra h
    refine hcon ⟨(n : ℝ) + 1, 1 / ((n : ℝ) + 1), ?_, by positivity, fun s hs hsd => ?_⟩
    · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · by_contra hg
      exact h ⟨s, hs, hsd, hg⟩
  choose s hs0 hsd hbad using hex
  obtain ⟨ψ, hψ, q₀, κ, Ω', _, P', hP', F', G', hrow, hκ, hq0, hratio, hconv⟩ :=
    rescaleLim lam ε S hrec φ hφ Ω P F G R hfam dz hdz s hs0 hsd
  -- the record family
  have hm : ∀ x y : ℚ, x < y → ∀ a c : ℝ, Measurable fun ω => (F x y a c ω, G x y a c ω) :=
    fun x y h a c => ((hfam.measF x y h).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((a, c), ω))).prodMk
      ((hfam.measG x y h).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => ((a, c), ω)))
  have hlaw := NonzeroPiece_law P F G hm
    (fun x r hr a c => by
      have h := congrArg (Measure.map fun f : Fin 1 → ℝ × ℝ => f 0)
        (hfam.shift x 1 fun _ => ⟨0, r, hr, a, c⟩)
      have hmv : ∀ u v : ℚ, u < v → Measurable fun ω (_ : Fin 1) =>
          (F u v a c ω, G u v a c ω) := fun u v huv =>
        Measurable.of_eval fun _ => hm u v huv a c
      have hxr : (0 : ℚ) + x < r + x := by linarith
      rw [Measure.map_map (measurable_pi_apply _) (by exact hmv _ _ hxr),
        Measure.map_map (measurable_pi_apply _) (by exact hmv 0 r hr)] at h
      exact h)
    hfam.inputShift
  -- the limit family
  have hm' : ∀ x y : ℚ, x < y → ∀ a c : ℝ,
      Measurable fun ω => (F' x y a c ω, G' x y a c ω) :=
    fun x y h a c => ((hrow.measF x y h).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω' => ((a, c), ω))).prodMk
      ((hrow.measG x y h).comp
      (measurable_const.prodMk measurable_id : Measurable fun ω : Ω' => ((a, c), ω)))
  have hlaw' := NonzeroPiece_law P' F' G' hm'
    (fun x r hr a c => by
      have h := congrArg (Measure.map fun f : Fin 1 → ℝ × ℝ => f 0)
        (hrow.shift x 1 (fun _ => 0) (fun _ => r) (fun _ => hr) (fun _ => a) (fun _ => c))
      have hmv : ∀ u v : ℚ, u < v → Measurable fun ω (_ : Fin 1) =>
          (F' u v a c ω, G' u v a c ω) := fun u v huv =>
        Measurable.of_eval fun _ => hm' u v huv a c
      have hxr : (0 : ℚ) + x < r + x := by linarith
      rw [Measure.map_map (measurable_pi_apply _) (by exact hmv _ _ hxr),
        Measure.map_map (measurable_pi_apply _) (by exact hmv 0 r hr)] at h
      exact h)
    hrow.inputShift
  have hu : ∀ j, 0 < qOf dz (s (ψ j)) := fun j => hqpos _ (by exact_mod_cast hs0 (ψ j))
  have hC : Tendsto (fun j => (ψ j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop)
  have hc : Tendsto (fun j => 1 / ((ψ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
  -- responses at zero in the new units converge in law
  let Z : ℚ → ℕ → Ω → ℝ × ℝ := fun l j ω =>
    (F 0 (s (ψ j) * l) 0 0 ω / qOf dz (s (ψ j)), G 0 (s (ψ j) * l) 0 0 ω / qOf dz (s (ψ j)))
  let Z' : ℚ → Ω' → ℝ × ℝ := fun l ω => (F' 0 l 0 0 ω, G' 0 l 0 0 ω)
  have hZm : ∀ l : ℚ, 0 < l → ∀ j, Measurable (Z l j) := fun l hl j =>
    ((hm 0 _ (mul_pos (hs0 (ψ j)) hl) 0 0).fst.div_const _).prodMk
      ((hm 0 _ (mul_pos (hs0 (ψ j)) hl) 0 0).snd.div_const _)
  have hZm' : ∀ l : ℚ, 0 < l → Measurable (Z' l) := fun l hl => hm' 0 l hl 0 0
  have hweak : ∀ l : ℚ, 0 < l → ∀ f : (ℝ × ℝ) →ᵇ ℝ,
      Tendsto (fun j => ∫ ω, f (Z l j ω) ∂P) atTop (𝓝 (∫ ω, f (Z' l ω) ∂P')) := by
    intro l hl f
    have h := hconv 1 (fun _ => ⟨0, l, hl, 0, 0⟩)
      (f.compContinuous ⟨fun w : Fin 1 → ℝ × ℝ => w 0, continuous_apply 0⟩)
    simpa [val, rescale, Z, Z'] using h
  have hrat : ∀ l : ℚ, 0 < l → 0 < q₀ l ∧
      Tendsto (fun j => qOf dz ((s (ψ j) * l : ℚ) : ℝ) / qOf dz (s (ψ j))) atTop (𝓝 (q₀ l)) := by
    intro l hl
    refine ⟨hrow.q_pos _ (by exact_mod_cast hl), ?_⟩
    simpa only [Rat.cast_mul] using hratio l hl
  have hrange : ∀ l : ℚ, 0 < l → ∀ᶠ j in atTop,
      (s (ψ j) : ℝ) / ((ψ j : ℝ) + 1) ≤ ((s (ψ j) * l : ℚ) : ℝ) ∧
        ((s (ψ j) * l : ℚ) : ℝ) ≤ ((ψ j : ℝ) + 1) * s (ψ j) := by
    intro l hl
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    filter_upwards [hC.eventually_ge_atTop ((l : ℝ) + 1 / l)] with j hj
    have hsj : (0 : ℝ) < s (ψ j) := by exact_mod_cast hs0 (ψ j)
    have hC0 : (0 : ℝ) < (ψ j : ℝ) + 1 := by positivity
    have h1 : 1 / (l : ℝ) ≤ (ψ j : ℝ) + 1 := by linarith
    have h2 : (l : ℝ) ≤ (ψ j : ℝ) + 1 := by
      have : 0 ≤ 1 / (l : ℝ) := by positivity
      linarith
    rw [Rat.cast_mul]
    constructor
    · rw [div_le_iff₀ hC0]
      have h3 := (div_le_iff₀ hl0).1 h1
      have := mul_le_mul_of_nonneg_left h3 hsj.le
      nlinarith [this]
    · rw [mul_comm ((ψ j : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left h2 hsj.le
  -- part 1: the pulse
  have part1 : ∀ᶠ j in atTop, ∃ (r : ℚ) (u v : ℝ),
      (s (ψ j) : ℝ) / ((ψ j : ℝ) + 1) ≤ r ∧ (r : ℝ) ≤ ((ψ j : ℝ) + 1) * s (ψ j) ∧
      1 / ((ψ j : ℝ) + 1) ≤ u + v ∧ |u| + |v| ≤ (ψ j : ℝ) + 1 ∧
      Paths.Pulse P F G r (u * qOf dz r) (v * qOf dz r) (1 / ((ψ j : ℝ) + 1)) := by
    obtain ⟨l, u, v, p₀, hl, huv, hp₀, hpulse⟩ := positive Ω' P' F' G' q₀ κ hrow
      (by linarith) ⟨11 / 20, 1, by norm_num, fun r hr => by rw [one_mul]; exact hq0 r hr⟩
    obtain ⟨hq0l, hr⟩ := hrat l hl
    set u' : ℝ := u - (u + v) / 4 with hu'
    set v' : ℝ := v - (u + v) / 4 with hv'
    have huv' : 0 < u' + v' := by
      rw [hu', hv']
      linarith
    set O : Set (ℝ × ℝ) := {w | u' < w.1 ∧ v' < w.2} with hO
    have hOo : IsOpen O :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const continuous_snd)
    have hlim : ENNReal.ofReal (p₀ / 2) < (P'.map (Z' l)) O := by
      have h := hpulse 0 0 0
      rw [zero_add] at h
      rw [Measure.map_apply (hZm' l hl) hOo.measurableSet]
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hp₀).2 (by linarith))
        (h.trans (measure_mono fun ω hω => ?_))
      have h1 : u ≤ F' 0 l 0 0 ω := by simpa [resid] using hω.1
      have h2 : v ≤ G' 0 l 0 0 ω := by simpa [resid] using hω.2
      refine ⟨?_, ?_⟩
      · change u' < F' 0 l 0 0 ω
        rw [hu']
        linarith
      · change v' < G' 0 l 0 0 ω
        rw [hv']
        linarith
    have hprob : ∀ j, IsProbabilityMeasure (P.map (Z l j)) := fun j =>
      (Measure.isProbabilityMeasure_map_iff (hZm l hl j).aemeasurable).2 inferInstance
    have hprob' : IsProbabilityMeasure (P'.map (Z' l)) :=
      (Measure.isProbabilityMeasure_map_iff (hZm' l hl).aemeasurable).2 inferInstance
    let ν : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun j => ⟨P.map (Z l j), hprob j⟩
    let ν' : ProbabilityMeasure (ℝ × ℝ) := ⟨P'.map (Z' l), hprob'⟩
    have hν : Tendsto ν atTop (𝓝 ν') := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have h1 : ∀ j, ∫ w, f w ∂(P.map (Z l j)) = ∫ ω, f (Z l j ω) ∂P := fun j =>
        integral_map (hZm l hl j).aemeasurable f.continuous.aestronglyMeasurable
      have h2 : ∫ w, f w ∂(P'.map (Z' l)) = ∫ ω, f (Z' l ω) ∂P' :=
        integral_map (hZm' l hl).aemeasurable f.continuous.aestronglyMeasurable
      change Tendsto (fun j => ∫ w, f w ∂(P.map (Z l j))) atTop (𝓝 (∫ w, f w ∂(P'.map (Z' l))))
      simp only [h1, h2]
      exact hweak l hl f
    have hev : ∀ᶠ j in atTop, ENNReal.ofReal (p₀ / 2) < (P.map (Z l j)) O :=
      eventually_lt_of_lt_liminf
        (lt_of_lt_of_le hlim (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hOo))
    have hinv := hr.inv₀ hq0l.ne'
    have hsum := (hinv.const_mul (u' + v')).eventually_const_le
      (show (u' + v') / (2 * q₀ l) < (u' + v') * (q₀ l)⁻¹ by
        rw [← div_eq_mul_inv]
        exact div_lt_div_of_pos_left huv' hq0l (by linarith))
    have habs := (hinv.const_mul (|u'| + |v'|)).eventually_le_const
      (lt_add_one ((|u'| + |v'|) * (q₀ l)⁻¹))
    filter_upwards [hev, hrange l hl, hsum, habs, hc.eventually_le_const
      (show (0 : ℝ) < p₀ / 2 by linarith), hc.eventually_le_const
      (show (0 : ℝ) < (u' + v') / (2 * q₀ l) from div_pos huv' (by linarith)),
      hC.eventually_ge_atTop ((|u'| + |v'|) * (q₀ l)⁻¹ + 1)] with j hjO hjr hjsum hjabs hjp hjc hjC
    set r : ℚ := s (ψ j) * l with hrdef
    have hr0 : 0 < r := mul_pos (hs0 (ψ j)) hl
    have hqr : 0 < qOf dz r := hqpos _ (by exact_mod_cast hr0)
    set t : ℝ := (qOf dz r / qOf dz (s (ψ j)))⁻¹ with ht
    have ht0 : 0 ≤ t := inv_nonneg.2 (div_nonneg hqr.le (hu j).le)
    have htq : t * qOf dz r = qOf dz (s (ψ j)) := by
      have := hqr.ne'
      have := (hu j).ne'
      rw [ht, inv_div]
      field_simp
    refine ⟨r, u' * t, v' * t, hjr.1, hjr.2, ?_, ?_, ?_⟩
    · rw [← add_mul]
      exact hjc.trans hjsum
    · rw [abs_mul, abs_mul, abs_of_nonneg ht0, ← add_mul]
      exact hjabs.trans hjC
    · intro x a c
      have hset : MeasurableSet {w : ℝ × ℝ |
          u' * qOf dz (s (ψ j)) ≤ w.1 ∧ v' * qOf dz (s (ψ j)) ≤ w.2} :=
        (measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_le measurable_const measurable_snd)
      have hres : ∀ x y : ℚ, x < y → ∀ a c : ℝ, Measurable fun ω => resid F G x y a c ω :=
        fun x y h a c => ((hm x y h a c).fst.sub_const _).prodMk ((hm x y h a c).snd.sub_const _)
      have e := congrArg (fun μ : Measure (ℝ × ℝ) => μ {w |
          u' * qOf dz (s (ψ j)) ≤ w.1 ∧ v' * qOf dz (s (ψ j)) ≤ w.2}) (hlaw x r hr0 a c)
      rw [Measure.map_apply (hres _ _ (lt_add_of_pos_right x hr0) a c) hset,
        Measure.map_apply (hres 0 r hr0 0 0) hset] at e
      rw [mul_assoc u', mul_assoc v', htq]
      refine (ENNReal.ofReal_le_ofReal hjp).trans (le_trans ?_ (le_of_eq e.symm))
      refine hjO.le.trans ?_
      rw [Measure.map_apply (hZm l hl j) hOo.measurableSet]
      refine measure_mono fun ω hω => ?_
      have h1 : u' * qOf dz (s (ψ j)) ≤ F 0 r 0 0 ω := ((lt_div_iff₀ (hu j)).1 hω.1).le
      have h2 : v' * qOf dz (s (ψ j)) ≤ G 0 r 0 0 ω := ((lt_div_iff₀ (hu j)).1 hω.2).le
      refine ⟨?_, ?_⟩
      · simpa [resid] using h1
      · simpa [resid] using h2
  -- part 2: the variance
  have part2 : ∀ᶠ j in atTop, ∃ r : ℚ, (s (ψ j) : ℝ) / ((ψ j : ℝ) + 1) ≤ r ∧
      (r : ℝ) ≤ ((ψ j : ℝ) + 1) * s (ψ j) ∧ VarAt P F G (qOf dz) (1 / ((ψ j : ℝ) + 1)) r := by
    obtain ⟨x, y, a, c, hxy, hnc⟩ := hrow.random (by linarith)
    set l : ℚ := y - x with hldef
    have hl : 0 < l := sub_pos.2 hxy
    have hy : x + l = y := by rw [hldef]; ring
    have hres : ∀ x y : ℚ, x < y → ∀ a c : ℝ, Measurable fun ω => resid F' G' x y a c ω :=
      fun x y h a c => ((hm' x y h a c).fst.sub_const _).prodMk ((hm' x y h a c).snd.sub_const _)
    have hZc : ¬ ∃ v : ℝ × ℝ, ∀ᵐ ω ∂P', Z' l ω = v := by
      rintro ⟨v, hv⟩
      have h0 : ∀ᵐ ω ∂P', resid F' G' 0 l 0 0 ω = v := hv.mono fun ω h => by
        have : resid F' G' 0 l 0 0 ω = Z' l ω := by simp [resid, Z']
        rw [this, h]
      have h1 : ∀ᵐ w ∂(P'.map fun ω => resid F' G' 0 l 0 0 ω), w = v :=
        (ae_map_iff (hres 0 l hl 0 0).aemeasurable (measurableSet_singleton v)).2 h0
      rw [← hlaw' x l hl a c, hy] at h1
      have h2 := (ae_map_iff (hres x y hxy a c).aemeasurable (measurableSet_singleton v)).1 h1
      refine hnc ⟨(v.1 + (a - c) / (y - x), v.2 + (c - a) / (y - x)), h2.mono fun ω h => ?_⟩
      rw [← h]
      simp [resid]
    have hcomp : ∃ π : ℝ × ℝ → ℝ, (π = Prod.fst ∨ π = Prod.snd) ∧
        ¬ ∃ v : ℝ, ∀ᵐ ω ∂P', π (Z' l ω) = v := by
      by_cases h1 : ∃ v : ℝ, ∀ᵐ ω ∂P', (Z' l ω).1 = v
      · refine ⟨Prod.snd, Or.inr rfl, fun h2 => ?_⟩
        obtain ⟨v1, h1⟩ := h1
        obtain ⟨v2, h2⟩ := h2
        exact hZc ⟨(v1, v2), by
          filter_upwards [h1, h2] with ω e1 e2
          exact Prod.ext e1 e2⟩
      · exact ⟨Prod.fst, Or.inl rfl, h1⟩
    obtain ⟨π, hπ, hnπ⟩ := hcomp
    have hπc : Continuous π := by
      rcases hπ with rfl | rfl
      · exact continuous_fst
      · exact continuous_snd
    let g : (ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun w => Real.arctan (π w)) (Real.continuous_arctan.comp hπc) (Real.pi / 2)
      (fun w => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
    have hgm : ∀ {Θ : Type} [MeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ]
        (W : Θ → ℝ × ℝ), Measurable W → MemLp (fun ω => g (W ω)) 2 μ := by
      intro Θ _ μ _ W hW
      exact MemLp.of_bound (g.continuous.measurable.comp hW).aestronglyMeasurable ‖g‖
        (Eventually.of_forall fun ω => g.norm_coe_le_norm _)
    set V0 : ℝ := variance (fun ω => g (Z' l ω)) P' with hV0def
    have hV0 : 0 < V0 := by
      refine lt_of_le_of_ne (variance_nonneg _ _) fun h => hnπ ?_
      have hL := hgm P' (Z' l) (hZm' l hl)
      have h0 : evariance (fun ω => g (Z' l ω)) P' = 0 := by
        rw [← hL.ofReal_variance_eq, ← hV0def, ← h, ENNReal.ofReal_zero]
      have h1 := (evariance_eq_zero_iff hL.aemeasurable).1 h0
      refine ⟨Real.tan (∫ ω, g (Z' l ω) ∂P'), h1.mono fun ω h => ?_⟩
      exact (Real.tan_arctan (π (Z' l ω))).symm.trans (congrArg Real.tan h)
    have hvar : Tendsto (fun j => variance (fun ω => g (Z l j ω)) P) atTop (𝓝 V0) := by
      have e : ∀ {Θ : Type} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
          (W : Θ → ℝ × ℝ), Measurable W → variance (fun ω => g (W ω)) μ
            = (∫ ω, (g * g) (W ω) ∂μ) - (∫ ω, g (W ω) ∂μ) ^ 2 := by
        intro Θ _ μ _ W hW
        rw [variance_eq_sub (hgm μ W hW)]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp [sq]
      rw [hV0def, e P' _ (hZm' l hl)]
      simp only [fun j => e P _ (hZm l hl j)]
      exact (hweak l hl (g * g)).sub ((hweak l hl g).pow 2)
    obtain ⟨hq0l, hr⟩ := hrat l hl
    filter_upwards [hvar.eventually_const_le (show V0 / 2 < V0 by linarith), hrange l hl,
      hr.eventually_le_const (show q₀ l < 2 * q₀ l by linarith),
      hc.eventually_le_const (show (0 : ℝ) < V0 / (8 * q₀ l ^ 2) by positivity)]
      with j hjV hjr hjq hjc
    set r : ℚ := s (ψ j) * l with hrdef
    have hr0 : 0 < r := mul_pos (hs0 (ψ j)) hl
    have hqr : 0 < qOf dz r := hqpos _ (by exact_mod_cast hr0)
    refine ⟨r, hjr.1, hjr.2, ?_⟩
    set U : ℝ := qOf dz (s (ψ j)) with hUdef
    have hU0 : 0 < U := hu j
    set X : Ω → ℝ := fun ω => π (F 0 r 0 0 ω, G 0 r 0 0 ω) with hXdef
    have hXm : Measurable X := hπc.measurable.comp (hm 0 r hr0 0 0)
    have hXL : MemLp X 2 P := by
      refine NonzeroPiece_mem P X (fun ω => bigger (resid F G 0 r 0 0 ω)) hXm
        (Real.sqrt (((r : ℝ)) - ((0 : ℚ) : ℝ))) ?_ (fun ω => ?_) ?_
      · rw [Rat.cast_zero, sub_zero]
        exact Real.sqrt_pos.2 (by exact_mod_cast hr0)
      · have e : resid F G 0 r 0 0 ω = (F 0 r 0 0 ω, G 0 r 0 0 ω) := by simp [resid]
        rw [e, hXdef]
        rcases hπ with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      · have h := hfam.moment 0 r hr0 0 0
        simpa using h
    have hXU : MemLp (fun ω => X ω / U) 2 P := by
      simpa only [div_eq_inv_mul] using hXL.const_mul U⁻¹
    have h1 : V0 / 2 ≤ variance (fun ω => X ω / U) P := by
      refine hjV.trans ?_
      have e : (fun ω => g (Z l j ω)) = fun ω => Real.arctan (X ω / U) := by
        funext ω
        change Real.arctan (π (Z l j ω)) = Real.arctan (X ω / U)
        congr 1
        rcases hπ with rfl | rfl <;> rfl
      rw [e]
      exact NonzeroPiece_var P _ (hXm.div_const _) hXU
    have h2 : variance X P = U ^ 2 * variance (fun ω => X ω / U) P := by
      rw [← variance_const_mul]
      congr 1
      funext ω
      rw [mul_div_cancel₀ _ hU0.ne']
    have h3 : qOf dz r ≤ 2 * q₀ l * U := (div_le_iff₀ hU0).1 hjq
    have h4 : 1 / ((ψ j : ℝ) + 1) * qOf dz r ^ 2 ≤ variance X P := by
      have h5 : qOf dz r ^ 2 ≤ (2 * q₀ l * U) ^ 2 := pow_le_pow_left₀ hqr.le h3 2
      have h6 : V0 / (8 * q₀ l ^ 2) * (2 * q₀ l * U) ^ 2 = U ^ 2 * (V0 / 2) := by
        have := hq0l.ne'
        field_simp
        ring
      calc 1 / ((ψ j : ℝ) + 1) * qOf dz r ^ 2
          ≤ V0 / (8 * q₀ l ^ 2) * (2 * q₀ l * U) ^ 2 :=
            mul_le_mul hjc h5 (sq_nonneg _) (by positivity)
        _ = U ^ 2 * (V0 / 2) := h6
        _ ≤ U ^ 2 * variance (fun ω => X ω / U) P := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = variance X P := h2.symm
    unfold VarAt
    rcases hπ with rfl | rfl
    · exact Or.inl h4
    · exact Or.inr h4
  obtain ⟨j, h1, h2⟩ := (part1.and part2).exists
  exact hbad (ψ j) ⟨h1, h2⟩

end ArwHyper.Lengths
