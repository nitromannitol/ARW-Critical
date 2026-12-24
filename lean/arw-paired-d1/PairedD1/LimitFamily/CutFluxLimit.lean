/-
Lines 948-950: with the cut input converging to the first crossing, the flux
through the cut converges to the limiting flux there. Along a subsequence on which the input
converges almost surely, both sides of the flux identity are bounded by the limiting fluxes,
and these cancel at the first crossing.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.CutCommon

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

open ArwHyper.CutCommon

theorem L10c1b_holds (𝓜 : Set Model) : L10c1b 𝓜 := by
  intro lineCut lineShift cutT ext rises _ boxT tails cutIn lam b
    B κ q S hS φ hφ r x w y hxw hwy α γ a c ha hc ε hε
  have hin := fun δ (hδ : 0 < δ) =>
    cutIn lam b B κ q S hS φ hφ r x w y hxw hwy α γ a c ha hc δ hδ
  set Z : r.Ω → ℝ := fun ω => limR r x w y α γ ω with hZ
  set G : r.Ω → ℝ := fun ω => limG r x w α (Z ω) ω with hG
  set s : ℕ → r.Ω → ℝ := fun j ω => (ycut r j x w y (a j) (c j) ω).1 with hs
  set h : ℕ → r.Ω → ℝ := fun j ω => (ycut r j x w y (a j) (c j) ω).2 with hh
  have hsm : ∀ j, Measurable (s j) := fun j => measurable_Yd r _ _
  have hhm : ∀ j, Measurable (h j) := fun j => measurable_Yd r _ _
  have hZm : Measurable Z := measurable_limR r x w y α γ
  have hGm : Measurable G :=
    Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limG r x w z.1.1 z.1.2 z.2)
      (f := fun ω => ((α, Z ω), ω)) (measurable_limG r x w)
      ((measurable_const.prodMk hZm).prodMk measurable_id)
  have hmeasure : TendstoInMeasure r.P s atTop Z := by
    refine tendstoInMeasure_iff_norm.2 fun δ hδ => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hin (δ / 2) (by positivity))
      (fun _ => zero_le) fun j => measure_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
    exact show δ / 2 < |s j ω - Z ω| by linarith
  refine tendsto_zero_of_ofReal _ fun η hη => ?_
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨K, hK⟩ := tight (𝓜 := 𝓜) r cutT lineShift hS hφ x w y hxw hwy α γ a c ha hc (η / 3) hη3
  have hbounded : Tendsto (fun j => r.P {ω | |s j ω| ≤ K ∧ |h j ω| ≤ K ∧ ε < |h j ω - G ω|})
      atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ψ, -, hψ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨ms, hms, hae⟩ :=
      (show TendstoInMeasure r.P (fun n => s (ns (ψ n))) atTop Z from
        fun δ hδ => (hmeasure δ hδ).comp hψ.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨fun n => ψ (ms n), ?_⟩
    have hmono : StrictMono fun n => ns (ψ (ms n)) := hψ.comp hms
    refine tendsto_of_ae_eventually_notMem r.P _ (fun n => ?_) ?_
    · exact (measurableSet_le (hsm _).abs measurable_const).inter
        ((measurableSet_le (hhm _).abs measurable_const).inter
          (measurableSet_lt measurable_const ((hhm _).sub hGm).abs))
    filter_upwards [hae, ae_uscAlong (𝓜 := 𝓜) r lineCut lineShift rises hS hφ x w y hxw hwy α γ a c ha hc,
      ae_crossFacts (𝓜 := 𝓜) r ext rises boxT tails hS hφ x w y hxw hwy α γ] with ω hsω husc hcf
    by_contra hfreq
    rw [not_eventually] at hfreq
    simp only [not_not] at hfreq
    obtain ⟨χ, hχ, hP⟩ := extraction_of_frequently_atTop hfreq
    have hb := husc (fun n => ns (ψ (ms (χ n)))) (hmono.comp hχ) (Z ω) K
      (hsω.comp hχ.tendsto_atTop) (fun n => (hP n).2.1)
    have hT0 : 0 ≤ crossSum r x w y α γ ω (Z ω) := by
      change 0 ≤ G ω + limF r w y (Z ω) γ ω
      refine le_of_forall_pos_le_add fun d hd => ?_
      obtain ⟨n, h1, h2⟩ := (hb (d / 2) (by positivity)).exists
      linarith
    have hT1 : G ω + limF r w y (Z ω) γ ω ≤ 0 := hcf.nonpos
    change 0 ≤ G ω + limF r w y (Z ω) γ ω at hT0
    obtain ⟨n, h1, h2⟩ := (hb (ε / 2) (by positivity)).exists
    refine absurd (hP n).2.2 (not_lt.2 (abs_le.2 ?_))
    change h (ns (ψ (ms (χ n)))) ω ≤ G ω + ε / 2 at h1
    change -h (ns (ψ (ms (χ n)))) ω ≤ limF r w y (Z ω) γ ω + ε / 2 at h2
    constructor <;> linarith
  filter_upwards [hK, eventually_le_of_tendsto_zero (hin ε hε) _ hη3,
    eventually_le_of_tendsto_zero hbounded _ hη3] with j h1 h2 h3
  have e : ENNReal.ofReal η
      = ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := by
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [e]
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3))
  change ε < max |s j ω - Z ω| |h j ω - G ω| at hω
  by_cases h4 : ε < |s j ω - Z ω|
  · exact Or.inl (Or.inr h4)
  have h5 : ε < |h j ω - G ω| := (lt_max_iff.1 hω).resolve_left h4
  by_cases h6 : K < |(ycut r j x w y (a j) (c j) ω).1| ∨ K < |(ycut r j x w y (a j) (c j) ω).2|
  · exact Or.inl (Or.inl h6)
  · rw [not_or, not_lt, not_lt] at h6
    exact Or.inr ⟨h6.1, h6.2, h5⟩

end ArwHyper

#print axioms ArwHyper.L10c1b_holds
