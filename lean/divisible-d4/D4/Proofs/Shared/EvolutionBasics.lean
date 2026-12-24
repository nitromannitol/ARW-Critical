-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Facts used twice in the proof of prop:evolution (l.1306-1335): the bounds on the payoff, on
the source measure and on the heat of a measure.
-/
import D4.Pieces.Evolution
import D4.Pieces.Heat

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The bounds on the payoff and on `ρ_j`, at the level `L`. -/
lemma EvolutionBasics_pay (h1 : E01_duhamel) {Ω : Type} (n b A Cf L : ℝ) (hn : 0 ≤ n)
    (hb : 0 ≤ b) (hL0 : 0 ≤ L) (hL : A + Cf ≤ L) (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (f : Z4 → ℝ)
    (hf : ∀ x, |f x| ≤ Cf) :
    let H : Z4 → ℝ := fun x => payoff n b (A + f x) h ω x
    let w : Z4 → ℝ := fun x => (b + L) * payoff n b (L + 1) h ω x
    (∀ x, 0 ≤ H x ∧ H x ≤ b + L) ∧ (∀ j x, 0 ≤ rho H j x ∧ rho H j x ≤ w x) ∧
      (∀ x, Antitone fun j => rho H j x) ∧ ∀ j x, ¬ Ev n b L h ω x → rho H j x = 0 := by
  intro H w
  have hsl : slope n * n = mlat n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [mlat]
    · rw [slope, div_mul_cancel₀ _ hn0]
  have hH : ∀ x, 0 ≤ H x ∧ H x ≤ b + L := by
    intro x
    change 0 ≤ payoff n b (A + f x) h ω x ∧ payoff n b (A + f x) h ω x ≤ b + L
    unfold payoff
    split_ifs with hB
    · refine ⟨le_max_right _ _, max_le ?_ (by linarith)⟩
      have h1' := hB n ⟨hn, le_rfl⟩
      rw [hsl] at h1'
      have h2 := (le_abs_self _).trans (hf x)
      linarith
    · exact ⟨le_rfl, by linarith⟩
  obtain ⟨-, hE, -, -⟩ := h1 H (b + L) hH
  have hanti : ∀ x, Antitone fun j => rho H j x := fun x =>
    antitone_nat_of_succ_le fun j => (hE j x).2
  have hle : ∀ j x, rho H j x ≤ H x := fun j x => hanti x (Nat.zero_le j)
  have hsupp : ∀ x, ¬ Ev n b L h ω x → H x = 0 := by
    intro x hx
    change payoff n b (A + f x) h ω x = 0
    unfold payoff
    split_ifs with hB
    · have h2 : ¬ mlat n - L ≤ h n x ω := fun h' => hx ⟨hB, h'⟩
      have h3 := (le_abs_self _).trans (hf x)
      exact max_eq_right (by linarith [not_le.1 h2])
    · rfl
  have hrho0 : ∀ j x, ¬ Ev n b L h ω x → rho H j x = 0 := fun j x hx =>
    le_antisymm ((hle j x).trans_eq (hsupp x hx)) (hE j x).1
  refine ⟨hH, fun j x => ⟨(hE j x).1, ?_⟩, hanti, hrho0⟩
  have hw0 : 0 ≤ w x := by
    change 0 ≤ (b + L) * payoff n b (L + 1) h ω x
    refine mul_nonneg (by linarith) ?_
    unfold payoff
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  by_cases hx : Ev n b L h ω x
  · have h1' : 1 ≤ payoff n b (L + 1) h ω x := by
      unfold payoff
      rw [ite_eq_left hx.1]
      exact le_max_of_le_left (by linarith [hx.2])
    exact (hle j x).trans ((hH x).2.trans (le_mul_of_one_le_right (by linarith) h1'))
  · rw [hrho0 j x hx]
    exact hw0

lemma EvolutionBasics_good_smul (μ : Measure E4) (hμ : GoodMeasure μ) (c : ℝ≥0) :
    GoodMeasure (c • μ) := by
  obtain ⟨hlf, ⟨C, k, hC⟩, hI⟩ := hμ
  have := hlf
  refine ⟨inferInstance, ⟨(c : ℝ) * C, k, fun R hR => ?_⟩, fun R => ?_⟩
  · rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_assoc,
      ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right (hC R hR) _
  · simp only [Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (hI R))

lemma EvolutionBasics_kernel (t : ℝ) (z : E4) :
    Measurable fun q : ℝ × E4 => heatKernelBM 4 (t - q.1) z q.2 := by
  unfold heatKernelBM
  fun_prop

/-- `B_δ ↑ heat γ` where the latter is finite. -/
lemma EvolutionBasics_heat_finite (hH : H01_finitePoints) (μ : Measure E4)
    (hμ : GoodMeasure μ) (γ : Measure (ℝ × E4)) (T : ℝ) (c : ℝ≥0)
    (hdom : γ.restrict (Set.Icc 0 T ×ˢ Set.univ) ≤
      c • (timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ)) :
    ∀ᵐ q ∂(timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ), heatOf γ q.1 q.2 ≠ ∞ := by
  have := hμ.1
  set S : Set (ℝ × E4) := Set.Icc 0 T ×ˢ Set.univ with hSdef
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hae : ∀ᵐ q ∂(timeSpace μ), FinitePot μ q.2 := by
    rw [timeSpace]
    exact Measure.quasiMeasurePreserving_snd.ae (hH μ hμ).2
  refine (ae_restrict_iff' hSm).2 (hae.mono fun q hq hqS => ?_)
  obtain ⟨t, z⟩ := q
  have ht0 : 0 ≤ t := hqS.1.1
  have htT : t ≤ T := hqS.1.2
  change heatOf γ t z ≠ ∞
  set F : ℝ × E4 → ℝ≥0∞ := fun p => ENNReal.ofReal (heatKernelBM 4 (t - p.1) z p.2) with hFdef
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (EvolutionBasics_kernel t z)
  set A : Set (ℝ × E4) := Set.Ico 0 t ×ˢ Set.univ with hAdef
  have hAm : MeasurableSet A := measurableSet_Ico.prod MeasurableSet.univ
  have hA : {p : ℝ × E4 | 0 ≤ p.1 ∧ p.1 < t} = A := by
    ext p
    simp [hAdef]
  have hAS : A ⊆ S := Set.prod_mono (fun s hs => ⟨hs.1, by linarith [hs.2]⟩) subset_rfl
  have hle : γ.restrict A ≤ c • (timeSpace μ).restrict A := by
    have h1 := Measure.restrict_mono (subset_refl A) hdom
    rwa [Measure.restrict_smul, Measure.restrict_restrict_of_subset hAS,
      Measure.restrict_restrict_of_subset hAS] at h1
  have hprod : (timeSpace μ).restrict A = (volume.restrict (Set.Ico 0 t)).prod μ := by
    rw [timeSpace, hAdef, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict_of_subset Set.Ico_subset_Ici_self]
  set G : ℝ → ℝ≥0∞ := fun r => ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 r z y) ∂μ with hGdef
  have hG : Measurable G := by
    refine Measurable.lintegral_prod_right'
      (f := fun p : ℝ × E4 => ENNReal.ofReal (heatKernelBM 4 p.1 z p.2)) ?_
    refine ENNReal.measurable_ofReal.comp ?_
    unfold heatKernelBM
    fun_prop
  have hflip : ∫⁻ s in Set.Ico 0 t, G (t - s) = ∫⁻ r in Set.Ioc 0 t, G r := by
    have h1 : (fun s => t - s) ⁻¹' Set.Ioc 0 t = Set.Ico 0 t := by
      rw [Set.preimage_const_sub_Ioc, sub_self, sub_zero]
    rw [← h1]
    exact (Measure.measurePreserving_sub_left volume t).setLIntegral_comp_preimage
      measurableSet_Ioc hG
  have hfin : ∫⁻ r in Set.Ioo 0 (T + 1), G r < ∞ := by
    have := hq (T + 1) (by linarith) 0
    simpa [hGdef] using this
  have hbound : heatOf γ t z ≤ (c : ℝ≥0∞) * ∫⁻ r in Set.Ioo 0 (T + 1), G r := by
    calc heatOf γ t z = ∫⁻ p, F p ∂γ.restrict A := by rw [heatOf, hA]
      _ ≤ ∫⁻ p, F p ∂(c • (timeSpace μ).restrict A) := lintegral_mono' hle le_rfl
      _ = (c : ℝ≥0∞) * ∫⁻ s in Set.Ico 0 t, G (t - s) := by
          rw [lintegral_smul_measure, hprod, lintegral_prod F hF.aemeasurable]
          rfl
      _ ≤ _ := by
          rw [hflip]
          have hsub : Set.Ioc 0 t ⊆ Set.Ioo 0 (T + 1) := fun r hr =>
            ⟨hr.1, by linarith [hr.2]⟩
          exact mul_le_mul_right (lintegral_mono_set hsub) _
  exact (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)).ne

lemma EvolutionBasics_heat_measurable (γ : Measure (ℝ × E4)) [SFinite γ] :
    Measurable fun q : ℝ × E4 => heatOf γ q.1 q.2 := by
  set B : Set ((ℝ × E4) × (ℝ × E4)) := {p | 0 ≤ p.2.1 ∧ p.2.1 < p.1.1} with hBdef
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd)
        (measurable_fst.comp measurable_fst))
  set F : (ℝ × E4) × (ℝ × E4) → ℝ≥0∞ :=
    B.indicator fun p => ENNReal.ofReal (heatKernelBM 4 (p.1.1 - p.2.1) p.1.2 p.2.2) with hFdef
  have hF : Measurable F := by
    refine Measurable.indicator (ENNReal.measurable_ofReal.comp ?_) hB
    unfold heatKernelBM
    fun_prop
  have e : (fun q : ℝ × E4 => heatOf γ q.1 q.2) = fun q => ∫⁻ p, F (q, p) ∂γ := by
    funext q
    have hm : MeasurableSet {p : ℝ × E4 | 0 ≤ p.1 ∧ p.1 < q.1} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
    rw [heatOf, ← lintegral_indicator hm]
    rfl
  rw [e]
  exact hF.lintegral_prod_right'

lemma EvolutionBasics_J_le (J : ℕ → ℝ → ℝ) (Jlim : ℝ → ℝ) (χ : ℝ → ℝ)
    (hJ : IsCoeff χ J Jlim) (z : ℝ) : ∀ k : ℕ, J (2 ^ k) z ≤ J 1 z
  | 0 => le_of_eq (by rw [pow_zero])
  | k + 1 => by
      rw [pow_succ']
      exact (hJ.double _ Nat.one_le_two_pow z).trans (EvolutionBasics_J_le J Jlim χ hJ z k)

lemma EvolutionBasics_Jlim_bounds (J : ℕ → ℝ → ℝ) (Jlim : ℝ → ℝ) (χ : ℝ → ℝ)
    (hJ : IsCoeff χ J Jlim) (z : ℝ) : 0 ≤ Jlim z ∧ Jlim z ≤ J 1 z := by
  have ht : Tendsto (fun k => J (2 ^ k) z) atTop (𝓝 (Jlim z)) :=
    (hJ.lim_uniform |z|).tendsto_at ⟨neg_abs_le z, le_abs_self z⟩
  exact ⟨ge_of_tendsto' ht fun k => hJ.nonneg _ Nat.one_le_two_pow z,
    le_of_tendsto' ht fun k => EvolutionBasics_J_le J Jlim χ hJ z k⟩

end D4
