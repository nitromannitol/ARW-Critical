/-
A first visit of a site does not read the initial bit of that site. Hence the mean number of
visited initial sleepers is `ρ` times the mean number of visited sites other than the origin.
-/
import Threshold.SleeperVisit
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

namespace SleeperMean

variable {d : ℕ}

/-! ## Independence of the bit -/

lemma isProbabilityMeasure_coin (ρ : ℝ) (h : ρ ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (coin ρ) := by
  constructor
  simp only [coin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h.1 (by linarith [h.2])]
  simp

/-- Replacing one coordinate of a product by an independent copy keeps the product measure. -/
lemma map_update_pi {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (j : ι) :
    ((Measure.infinitePi μ).prod (μ j)).map (fun p => Function.update p.1 j p.2)
      = Measure.infinitePi μ := by
  have hm : Measurable fun p : (ι → α) × α => Function.update p.1 j p.2 := measurable_update'
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun p : (ι → α) × α => Function.update p.1 j p.2) ⁻¹' Set.pi s t
      = (Set.pi (s.erase j : Set ι) t) ×ˢ (if j ∈ s then t j else Set.univ) := by
    ext ⟨w, a⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · simpa [Function.update_of_ne hi.1] using h i hi.2
      · split_ifs with hj
        · simpa using h j hj
        · trivial
    · rintro ⟨h1, h2⟩ i hi
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left hi] at h2
        simpa using h2
      · rw [Function.update_of_ne hij]
        exact h1 i ⟨hij, hi⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi μ fun i _ => ht i]
  split_ifs with hj
  · exact Finset.prod_erase_mul s (fun i => μ i (t i)) hj
  · rw [Finset.erase_eq_of_notMem hj, measure_univ, mul_one]

lemma coins_inter (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x : Site d)
    (A : Set (Site d → Bool)) (hA : MeasurableSet A)
    (hinv : ∀ a b, Function.update a x b ∈ A ↔ a ∈ A) :
    (Measure.infinitePi fun _ : Site d => coin ρ) (A ∩ {a | a x = true})
      = ENNReal.ofReal ρ * (Measure.infinitePi fun _ : Site d => coin ρ) A := by
  classical
  have := isProbabilityMeasure_coin ρ hρ
  have hm : Measurable fun p : (Site d → Bool) × Bool => Function.update p.1 x p.2 :=
    measurable_update'
  have hS : MeasurableSet {a : Site d → Bool | a x = true} :=
    measurableSet_eq_fun (measurable_pi_apply x) measurable_const
  have h1 : coin ρ {true} = ENNReal.ofReal ρ := by simp [coin]
  calc (Measure.infinitePi fun _ : Site d => coin ρ) (A ∩ {a | a x = true})
      = (((Measure.infinitePi fun _ : Site d => coin ρ).prod (coin ρ)).map
          fun p => Function.update p.1 x p.2) (A ∩ {a | a x = true}) := by
        rw [map_update_pi (fun _ : Site d => coin ρ) x]
    _ = ((Measure.infinitePi fun _ : Site d => coin ρ).prod (coin ρ)) (A ×ˢ {true}) := by
        rw [Measure.map_apply hm (hA.inter hS)]
        congr 1
        ext ⟨a, b⟩
        simp [hinv]
    _ = ENNReal.ofReal ρ * (Measure.infinitePi fun _ : Site d => coin ρ) A := by
        rw [Measure.prod_prod, h1, mul_comm]

lemma law_inter (lam ρ : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (x : Site d) (E : Set (Env d)) (hE : MeasurableSet E)
    (hinv : ∀ (ω : Env d) b, (Function.update ω.1 x b, ω.2) ∈ E ↔ ω ∈ E) :
    law d lam ρ (E ∩ {ω | ω.1 x = true}) = ENNReal.ofReal ρ * law d lam ρ E := by
  have := isProbabilityMeasure_coin ρ hρ
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hS : MeasurableSet {ω : Env d | ω.1 x = true} :=
    measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_fst) measurable_const
  unfold law
  rw [Measure.prod_apply_symm (hE.inter hS), Measure.prod_apply_symm hE,
    ← lintegral_const_mul _ (measurable_measure_prodMk_right hE)]
  refine lintegral_congr fun s => ?_
  exact coins_inter ρ hρ x ((fun a => (a, s)) ⁻¹' E) (measurable_prodMk_right hE)
    fun a b => hinv (a, s) b

end SleeperMean

open SleeperMean in
theorem SleeperMeanPiece_holds : SleeperMeanPiece := by
  classical
  intro hM d lam ρ hd hlam hρ K h0
  obtain ⟨hprob, -, -, hrun, -⟩ := hM d lam ρ hd hlam hρ
  set E : Site d → Set (Env d) := fun x => {ω | x ∈ visK K ω} with hEdef
  set S : Site d → Set (Env d) := fun x => {ω | ω.1 x = true} with hSdef
  have hE : ∀ x, MeasurableSet (E x) := fun x => measurableSet_visK hrun K x
  have hS : ∀ x, MeasurableSet (S x) := fun x =>
    measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_fst) measurable_const
  have hsum : ∀ (s : Finset (Site d)) (F : Site d → Set (Env d)), (∀ x, MeasurableSet (F x)) →
      ∫ ω, ∑ x ∈ s, (F x).indicator (1 : Env d → ℝ) ω ∂law d lam ρ
        = ∑ x ∈ s, (law d lam ρ).real (F x) := by
    intro s F hF
    refine (integral_finsetSum s fun x _ => ?_).trans
      (Finset.sum_congr rfl fun x _ => integral_indicator_one (hF x))
    exact (integrable_const (1 : ℝ)).indicator (hF x)
  have hall : ∀ ω, ((visK K ω).card : ℝ) = ∑ x ∈ K, (E x).indicator (1 : Env d → ℝ) ω := by
    intro ω
    have e : visK K ω = K.filter fun x => x ∈ visK K ω := by
      ext x
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨(Finset.mem_filter.1 h).1, h⟩, fun h => h.2⟩
    conv_lhs => rw [e, Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun x _ => by simp [hEdef, Set.indicator_apply]
  have hsl : ∀ ω, (((visK K ω).filter fun x => x ≠ 0 ∧ ω.1 x = true).card : ℝ)
      = ∑ x ∈ K.erase 0, (E x ∩ S x).indicator (1 : Env d → ℝ) ω := by
    intro ω
    have e : ((visK K ω).filter fun x => x ≠ 0 ∧ ω.1 x = true)
        = (K.erase 0).filter fun x => x ∈ visK K ω ∧ ω.1 x = true := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨⟨h.2.1, (Finset.mem_filter.1 h.1).1⟩, h.1, h.2.2⟩,
        fun h => ⟨h.2.1, h.1.1, h.2.2⟩⟩
    rw [e, Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun x _ => by simp [hEdef, hSdef, Set.indicator_apply]
  have hbit : ∀ x ∈ K.erase 0,
      (law d lam ρ).real (E x ∩ S x) = ρ * (law d lam ρ).real (E x) := by
    intro x hx
    have h := law_inter lam ρ hd hlam hρ x (E x) (hE x)
      fun ω b => mem_visK_update K ω x (Finset.ne_of_mem_erase hx) b
    simp only [measureReal_def]
    rw [show S x = {ω : Env d | ω.1 x = true} from rfl, h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hρ.1]
  have h1 : (law d lam ρ).real (E 0) = 1 := by
    have e : E 0 = Set.univ := Set.eq_univ_of_forall fun ω => zero_mem_visK K h0 ω
    rw [e, probReal_univ]
  simp only [hsl, hall]
  rw [hsum (K.erase 0) (fun x => E x ∩ S x) fun x => (hE x).inter (hS x), hsum K E hE,
    Finset.sum_congr rfl hbit, ← Finset.mul_sum, ← Finset.add_sum_erase K _ h0, h1,
    add_sub_cancel_left]

end ArwThreshold
