/-
`FiniteStmt`: the depth `b` of the release reads the data at the addresses of length at most `b`
only, and their joint law is the product law on a finite set. So an integral against the tree law
is a finite sum.
-/
import HighDimSeeded.Lower.Proofs.Shared.ReleaseTree

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

private lemma prob_oneLaw {d : ℕ} {lam p : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    IsProbabilityMeasure (oneLaw d lam p) := by
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    unfold sOf
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  have hcoin : ∀ x ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (coin x) := by
    intro x hx
    have h : coin01 x = coin x := by
      unfold coin01
      rw [min_eq_left hx.2, max_eq_right hx.1]
    exact h ▸ inferInstance
  have := hcoin _ hs
  have : IsProbabilityMeasure
      (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e) := by
    constructor
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [mul_comm d 2]
    refine ENNReal.inv_mul_cancel ?_ (ENNReal.natCast_ne_top _)
    exact_mod_cast (by omega : 2 * d ≠ 0)
  unfold oneLaw
  infer_instance

theorem FiniteStmt_holds : FiniteStmt := by
  classical
  intro d n lam p hd hlam _ st j b t₀ F x
  have := prob_oneLaw (p := p) hd hlam
  set r : (List (Fin 2) → TreeDatum d) → (Addr b → TreeDatum d) := fun t v => t v.1 with hr
  have hrm : Measurable r := measurable_pi_iff.2 fun v => measurable_pi_apply v.1
  set g : (Addr b → TreeDatum d) → ℝ := fun σ =>
    if endConf (extT t₀ σ) st j b j = x then
      F (endConf (extT t₀ σ) st j b) (endPend (extT t₀ σ) st j b)
    else 0 with hg
  have hlev : ∀ t, treeLevels t st j b = treeLevels (extT t₀ (r t)) st j b := fun t =>
    treeLevels_congr st j b (fun v hv => by simp [extT, hr, hv]) b le_rfl
  have hset : MeasurableSet {t | endConf t st j b j = x} := by
    have h : {t | endConf t st j b j = x}
        = r ⁻¹' {σ | endConf (extT t₀ σ) st j b j = x} := by
      ext t
      simp only [Set.preimage_ofPred_eq, Set.mem_ofPred_eq, endConf, ← hlev]
    rw [h]
    exact hrm (Set.toFinite _).measurableSet
  have hind : ∀ t, Set.indicator {t | endConf t st j b j = x}
      (fun t => F (endConf t st j b) (endPend t st j b)) t = g (r t) := by
    intro t
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hg, endConf, endPend, ← hlev]
  have hsingle : ∀ σ : Addr b → TreeDatum d,
      (Measure.map r (treeLaw d lam p)).real {σ} = wtT lam p σ := by
    intro σ
    have hpre : r ⁻¹' {σ} = Set.pi (Finset.univ.image (Subtype.val : Addr b → List (Fin 2)))
        fun v => if h : v.length ≤ b then {σ ⟨v, h⟩} else Set.univ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_image,
        Finset.coe_univ, Set.image_univ, Set.mem_range]
      constructor
      · rintro rfl v ⟨a, rfl⟩
        rw [dite_eq_left a.2]
        rfl
      · intro h
        funext a
        have := h a.1 ⟨a, rfl⟩
        rwa [dite_eq_left a.2] at this
    unfold Measure.real wtT
    rw [Measure.map_apply hrm (MeasurableSet.singleton σ), hpre]
    change (Measure.infinitePi (fun _ : List (Fin 2) => oneLaw d lam p) _).toReal = _
    rw [Measure.infinitePi_pi, Finset.prod_image Subtype.val_injective.injOn,
      ENNReal.toReal_prod]
    · exact Finset.prod_congr rfl fun a _ => by rw [dite_eq_left a.2]; rfl
    · intro v _
      split
      · exact MeasurableSet.singleton _
      · exact MeasurableSet.univ
  have : IsProbabilityMeasure (treeLaw d lam p) := by
    change IsProbabilityMeasure (Measure.infinitePi fun _ : List (Fin 2) => oneLaw d lam p)
    infer_instance
  rw [← integral_indicator hset]
  simp only [hind]
  rw [← integral_map hrm.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hsingle]
  simp only [hg, smul_eq_mul, mul_ite, mul_zero]

end ArwHighDim.Seeded.Lower.LowerCut
