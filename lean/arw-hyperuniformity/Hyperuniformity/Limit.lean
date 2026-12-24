/-
A test with finitely many sites passes to the infinite-volume limit: its variance under the law on
`V` is a polynomial in the probabilities of the patterns on a fixed box, and these converge.
-/
import Hyperuniformity.Inner
import ArwStacks.TerminalLawARW
import ArwStacks.BNet
import ArwStacks.AllMeasurable

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

private lemma testWeight_eq_zero (d K L : ℕ) (j : Site d) (hj : j ∉ box d ((K + 1) * L)) :
    testWeight d K L j = 0 := by
  unfold testWeight
  rw [Finset.sum_eq_zero, zero_div]
  intro y hy
  have h : j - y ∉ box d (K * L) := by
    intro h
    apply hj
    simp only [box, cube, Fintype.mem_piFinset, Finset.mem_Icc,
      Pi.sub_apply] at h hy ⊢
    intro i
    have h1 := h i
    have h2 : (1 : ℤ) ≤ y i ∧ y i ≤ (L : ℤ) := ⟨hy.1 i, hy.2 i⟩
    push_cast at h1 ⊢
    rw [add_one_mul]
    constructor <;> omega
  unfold phi
  rw [Finset.sum_eq_zero, zero_div]
  intro z _
  unfold greenAt
  rw [dite_eq_right (fun H => h H.1)]

/-- The masses of the law on `V` are those of the wired law. -/
private lemma stat_real_eq (d : ℕ) [NeZero d] (hd : 1 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (V : Finset (Site d)) :
    IsProbabilityMeasure ((gridNet d V).stat (iidBits fun _ => sleep lam)) ∧
      ∀ x, ((gridNet d V).stat (iidBits fun _ => sleep lam)).real {x} = wired d lam V x := by
  have hN := gridAdmissible d hd lam hlam V
  have hP : (gridNet d V).P = (grid d lam V).P := GridNetWalk_holds d V
  have hm : Measurable fun ω : Env fun _ : V => Fin d × Bool => (gridNet d V).eta ω 1 := by
    have hz := (AllMeasurable_holds (gridNet d V)).2.2.1 1
    refine Measurable.of_eval fun i => ?_
    have hbits : Measurable fun p : ℤ × Env (fun _ : V => Fin d × Bool) => p.2.2 i p.1 :=
      measurable_from_prod_countable_right fun n =>
        (measurable_pi_apply n).comp ((measurable_pi_apply i).comp measurable_snd)
    exact hbits.comp (((measurable_pi_apply i).comp hz).prodMk measurable_id)
  have h : ∀ x, (gridNet d V).stat (iidBits fun _ => sleep lam) {x}
      = ENNReal.ofReal (wired d lam V x) := by
    intro x
    rw [Net.stat, Measure.map_apply hm (measurableSet_singleton x)]
    exact TerminalLawARW_holds (gridNet d V) (grid d lam V) hN hP 1 x
  have h0 : ∀ x, 0 ≤ wired d lam V x := fun x => lawFrom_nonneg hN _ x
  refine ⟨⟨?_⟩, fun x => ?_⟩
  · rw [← Finset.coe_univ, ← sum_measure_singleton]
    simp only [h]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => h0 x, ← ENNReal.ofReal_one]
    exact congrArg _ (sum_lawFrom hN _)
  · rw [measureReal_def, h, ENNReal.toReal_ofReal (h0 x)]

/-- The masses of the restriction to `W ⊆ V` are the cylinder probabilities. -/
private lemma map_stat_real_eq (d : ℕ) [NeZero d] (hd : 1 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (V W : Finset (Site d)) (hVW : W ⊆ V) (σ : W → Bool) :
    (Measure.map (fun (η : V → Bool) (j : W) => η ⟨j, hVW j.2⟩)
        ((gridNet d V).stat (iidBits fun _ => sleep lam))).real {σ}
      = cylP d V W (wired d lam V) σ := by
  obtain ⟨hprob, hmass⟩ := stat_real_eq d hd lam hlam V
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton σ)]
  unfold cylP
  have h : (fun (η : V → Bool) (j : W) => η ⟨j, hVW j.2⟩) ⁻¹' {σ}
      = ↑(Finset.univ.filter fun x : V → Bool =>
          ∀ w : W, (if h : (w : Site d) ∈ V then x ⟨w, h⟩ else false) = σ w) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq, funext_iff]
    exact forall_congr' fun w => by rw [dite_eq_left (hVW w.2)]
  rw [h, ← sum_measureReal_singleton]
  exact Finset.sum_congr rfl fun x _ => hmass x

private lemma variance_eq_sum_masses {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (m : Measure α) [IsProbabilityMeasure m] (g : α → ℝ) :
    variance g m = (∑ a, m.real {a} * g a ^ 2) - (∑ a, m.real {a} * g a) ^ 2 := by
  rw [variance_eq_sub MemLp.of_discrete, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  simp [smul_eq_mul]

theorem pieceLimit : PieceLimit := by
  intro _ _ d _ hd lam hlam μ hμ K L _
  obtain ⟨hprob, -, hcyl⟩ := hμ
  set W := box d ((K + 1) * L) with hW
  set g : (W → Bool) → ℝ := fun σ => ∑ j : W, testWeight d K L j * Sys.num (σ j) with hg
  set r : (Site d → Bool) → (W → Bool) := fun ω j => ω j with hr
  have hrm : Measurable r := Measurable.of_eval fun j => measurable_pi_apply _
  have hT : variance (fTest d K L) μ = variance g (Measure.map r μ) := by
    rw [variance_map (measurable_of_countable g).aemeasurable hrm.aemeasurable]
    congr 1
    funext ω
    exact (Finset.sum_coe_sort W fun j => testWeight d K L j * Sys.num (ω j)).symm
  have hcylT : ∀ σ : W → Bool, Tendsto (fun V => cylP d V W (wired d lam V) σ) atTop
      (𝓝 ((Measure.map r μ).real {σ})) := by
    intro σ
    have e : (Measure.map r μ).real {σ} = μ.real {ω | ∀ w : W, ω w = σ w} := by
      rw [map_measureReal_apply hrm (measurableSet_singleton σ)]
      congr 1
      ext ω
      exact funext_iff
    rw [e]
    exact hcyl W σ
  have hlim : Tendsto (fun V => (∑ σ, cylP d V W (wired d lam V) σ * g σ ^ 2)
      - (∑ σ, cylP d V W (wired d lam V) σ * g σ) ^ 2) atTop
      (𝓝 (variance g (Measure.map r μ))) := by
    rw [variance_eq_sum_masses]
    exact (tendsto_finsetSum _ fun σ _ => (hcylT σ).mul_const _).sub
      ((tendsto_finsetSum _ fun σ _ => (hcylT σ).mul_const _).pow 2)
  rw [hT]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop W] with V hVW
  obtain ⟨hpV, -⟩ := stat_real_eq d hd lam hlam V
  set q : (V → Bool) → (W → Bool) := fun η j => η ⟨j, hVW j.2⟩ with hq
  have hV : fV d K L V = g ∘ q := by
    funext η
    set f : Site d → ℝ := fun j =>
      testWeight d K L j * Sys.num (if h : j ∈ V then η ⟨j, h⟩ else false) with hf
    have h1 : fV d K L V η = ∑ j ∈ V, f j := by
      rw [← Finset.sum_coe_sort V f]
      exact Finset.sum_congr rfl fun j _ => by simp [hf]
    have h2 : g (q η) = ∑ j ∈ W, f j := by
      rw [← Finset.sum_coe_sort W f]
      exact Finset.sum_congr rfl fun j _ => by simp [hf, hq, hVW j.2]
    rw [Function.comp_apply, h1, h2]
    refine (Finset.sum_subset hVW fun j _ hj => ?_).symm
    simp only [hf]
    rw [testWeight_eq_zero d K L j hj, zero_mul]
  rw [hV, ← variance_map (measurable_of_countable g).aemeasurable
    (measurable_of_countable q).aemeasurable, variance_eq_sum_masses]
  simp only [hq, map_stat_real_eq d hd lam hlam V W hVW]

end ArwLower
