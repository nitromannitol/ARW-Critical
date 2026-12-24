/-
Continuity of the discrete maps at a deterministic point, in probability.

The interval of the sites in `(x, y]` has about `(y - x) n` sites, and its own units are a fixed
positive multiple of the units of the level. The oscillation estimate at the rescaled centre, for
the length of the interval, gives the claim after the sites are moved to the origin, which changes
the phase.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics
import PairedD1.LimitFamily.ScaleFacts

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The limit of the ratio of the input units of the level and of the interval. -/
private lemma L6d_scales (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S)
    (x y : ℚ) (hxy : x < y) :
    Tendsto (fun j => Scale_m S j x y) atTop atTop ∧ Tendsto (fun j => S.inUnit j) atTop atTop ∧
    0 < q ((y : ℝ) - x) ∧
    Tendsto (fun j => S.Q j (Scale_m S j x y) / S.unit j) atTop (𝓝 (q ((y : ℝ) - x))) ∧
    Tendsto (fun j => S.inUnit j / bigD (S.Q j) (Scale_m S j x y)) atTop
      (𝓝 (((y : ℝ) - x) * q ((y : ℝ) - x))⁻¹) := by
  obtain ⟨hratio, hm, hn, hu, hq, hconv⟩ := Scale_scales 𝓜 hS id strictMono_id x y hxy
  simp only [id_eq] at hratio hm hn hu hconv
  have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  refine ⟨hm, hn.atTop_mul_atTop₀ hu, hq, hconv, ?_⟩
  have h0 : Tendsto (fun j => ((S.n j : ℝ))⁻¹) atTop (𝓝 0) := hn.inv_tendsto_atTop
  have hlq : ((y : ℝ) - x) * q ((y : ℝ) - x) ≠ 0 := (mul_pos hl hq).ne'
  refine (((hratio.add h0).mul hconv).inv₀ (by rwa [add_zero])).congr' ?_ |>.trans_eq
    (by rw [add_zero])
  filter_upwards [hn.eventually_ge_atTop 1] with j hj
  have hpos : (0 : ℝ) < S.n j := one_pos.trans_le hj
  have hQn : S.unit j ≠ 0 :=
    (hS.pos j (S.n j) (by exact_mod_cast hj)).ne'
  unfold Scales.inUnit bigD
  field_simp

theorem L6d_holds (𝓜 : Set Model) : L6d 𝓜 := by
  intro hShift hOsc lam b B κ q S hS x y hxy α γ a c ha hc θ ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨r, hr, hrη⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ η := by
    by_cases h : η = ⊤
    · exact ⟨1, one_pos, h ▸ le_top⟩
    · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' h, ENNReal.ofReal_toReal_le⟩
  obtain ⟨hm, hD, hq, hconv, hρ⟩ := L6d_scales 𝓜 hS x y hxy
  set l : ℝ := (y : ℝ) - x with hldef
  set ρ : ℝ := (l * q l)⁻¹ with hρdef
  set ε' : ℝ := min r (ε / (2 * q l)) with hε'def
  have hε' : 0 < ε' := lt_min hr (div_pos hε (by positivity))
  obtain ⟨δ, Q0, m0, hδ, hosc⟩ := hOsc lam b B ⟨hS.lam_mem, hS.b_pos, hS.b_le, hS.B_lt⟩
    (α * ρ) (γ * ρ) ε' hε'
  -- the inputs in the units of the interval are near the rescaled centre
  have hnear : ∀ (z : ℕ → ℤ) (w : ℝ), Tendsto (fun j => (z j : ℝ) / S.inUnit j) atTop (𝓝 w) →
      ∀ᶠ j in atTop, |(z j : ℝ) - w * ρ * bigD (S.Q j) (Scale_m S j x y)|
        ≤ δ * bigD (S.Q j) (Scale_m S j x y) := by
    intro z w hz
    have h1 : Tendsto (fun j => (z j : ℝ) / bigD (S.Q j) (Scale_m S j x y)) atTop (𝓝 (w * ρ)) := by
      refine (hz.mul hρ).congr' ?_
      filter_upwards [hD.eventually_gt_atTop 0] with j hj
      rw [div_mul_div_cancel₀ hj.ne']
    filter_upwards [Metric.tendsto_nhds.1 h1 δ hδ, hm.eventually_ge_atTop 1] with j hj hm1
    have hβ : 0 < bigD (S.Q j) (Scale_m S j x y) :=
      mul_pos (by positivity) (hS.pos j _ hm1)
    rw [Real.dist_eq, div_sub' hβ.ne', abs_div, abs_of_pos hβ, div_lt_iff₀ hβ, mul_comm] at hj
    rw [mul_comm (w * ρ)]
    exact (mul_comm (bigD (S.Q j) (Scale_m S j x y)) (w * ρ) ▸ hj).le
  have hDz : ∀ w : ℝ, Tendsto (fun j => (⌊S.inUnit j * w⌋ : ℝ) / S.inUnit j) atTop (𝓝 w) :=
    fun w => Scale_floor _ hD w
  filter_upwards [hm.eventually_ge_atTop (max m0 1), hS.low_top.eventually_ge_atTop Q0,
    hnear a α ha, hnear c γ hc, hnear _ α (hDz α), hnear _ γ (hDz γ),
    hconv.eventually (gt_mem_nhds (show q l < 2 * q l by linarith)),
    hS.n_top.eventually_ge_atTop 1] with j hmj hQ0 h1 h2 h3 h4 hQm hnj
  set m : ℕ := Scale_m S j x y with hmdef
  have hm0 : m0 ≤ m := (le_max_left _ _).trans hmj
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hmj
  have hScales : ScalesUpTo lam b B (S.Q j) m :=
    ⟨fun i hi _ => hS.pos j i hi, fun i i' hi hii _ => hS.ratio j i i' hi hii,
      fun i hi _ => hS.moment j i hi⟩
  set u : ℤ := ⌊(S.n j : ℚ) * x⌋ with hu
  set θ' : ℝ := θ j + u * lam.rho with hθ'
  have h5 := hosc m (S.Q j) hScales hQ0 m hm0 hm1 le_rfl θ'
  set E : Set LineEnv := {ω | ∃ a c a' c' : ℤ,
    |(a : ℝ) - α * ρ * bigD (S.Q j) m| ≤ δ * bigD (S.Q j) m ∧
    |(c : ℝ) - γ * ρ * bigD (S.Q j) m| ≤ δ * bigD (S.Q j) m ∧
    |(a' : ℝ) - α * ρ * bigD (S.Q j) m| ≤ δ * bigD (S.Q j) m ∧
    |(c' : ℝ) - γ * ρ * bigD (S.Q j) m| ≤ δ * bigD (S.Q j) m ∧
    ε' * S.Q j m < bigger (resp lam θ' ω 0 m a c - resp lam θ' ω 0 m a' c')} with hE
  have hmp := (hShift lam hS.lam_mem).2.1 u
  have hsub : {ω | ε < bigger (discAt lam (θ j) S j x y (a j) (c j) ω
      - discAt lam (θ j) S j x y ⌊S.inUnit j * α⌋ ⌊S.inUnit j * γ⌋ ω)} ⊆ trans u ⁻¹' E := by
    intro ω hω
    refine ⟨a j, c j, ⌊S.inUnit j * α⌋, ⌊S.inUnit j * γ⌋, h1, h2, h3, h4, ?_⟩
    have hQn : 0 < S.unit j := hS.pos j _ hnj
    have hdisc : ∀ a' c' : ℤ, discAt lam (θ j) S j x y a' c' ω
        = ((resp lam θ' (trans u ω) 0 m a' c').1 / S.unit j,
          (resp lam θ' (trans u ω) 0 m a' c').2 / S.unit j) := by
      intro a' c'
      rw [hθ', ← (hShift lam hS.lam_mem).2.2 (θ j) ω u m a' c']
      rfl
    rw [Set.mem_ofPred_eq, hdisc, hdisc] at hω
    have hbig : ∀ p p' : ℝ × ℝ, bigger ((p.1 / S.unit j, p.2 / S.unit j)
        - (p'.1 / S.unit j, p'.2 / S.unit j)) = bigger (p - p') / S.unit j := by
      intro p p'
      unfold bigger
      simp only [Prod.fst_sub, Prod.snd_sub, div_sub_div_same, abs_div, abs_of_pos hQn]
      exact max_div_div_right hQn.le _ _
    rw [hbig, lt_div_iff₀ hQn] at hω
    refine lt_of_le_of_lt ?_ hω
    have h6 : S.Q j m ≤ 2 * q l * S.unit j := ((div_lt_iff₀ hQn).1 hQm).le
    calc ε' * S.Q j m ≤ ε / (2 * q l) * (2 * q l * S.unit j) :=
          mul_le_mul (min_le_right _ _) h6 (hS.pos j _ hm1).le (div_pos hε (by positivity)).le
      _ = ε * S.unit j := by field_simp
  calc lawLeft lam {ω | ε < bigger (discAt lam (θ j) S j x y (a j) (c j) ω
        - discAt lam (θ j) S j x y ⌊S.inUnit j * α⌋ ⌊S.inUnit j * γ⌋ ω)}
      ≤ lawLeft lam (trans u ⁻¹' E) := measure_mono hsub
    _ ≤ lawLeft lam E := by
        refine (Measure.le_map_apply hmp.measurable.aemeasurable _).trans_eq ?_
        rw [hmp.map_eq]
    _ ≤ ENNReal.ofReal ε' := h5
    _ ≤ η := (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hrη

end ArwHyper
