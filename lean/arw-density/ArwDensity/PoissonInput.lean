import ArwDensity.Defs
/-
The Poisson input and the laws `muAdd`: short facts which several later steps use.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

lemma input_isProbability {V : Type} [Fintype V] (r : ℝ≥0) :
    IsProbabilityMeasure (input r : Measure (V → ℕ)) := by
  unfold input
  infer_instance

lemma integrable_input {V : Type} [Fintype V] (r : ℝ≥0) (F : (V → ℕ) → ℝ) (C : ℝ)
    (hF : ∀ ξ, |F ξ| ≤ C) : Integrable F (input r) := by
  have := input_isProbability (V := V) r
  refine Integrable.of_bound (measurable_of_countable F).aestronglyMeasurable C
    (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_eq_abs]
  exact hF ξ

/-- The input seen on a part of the sites is the input on that part. -/
lemma input_restrict {V U : Type} [Fintype V] [Fintype U] (r : ℝ≥0) (ι : U → V)
    (hι : Function.Injective ι) :
    (input r : Measure (V → ℕ)).map (fun ξ u => ξ (ι u)) = input r := by
  unfold input
  refine (Measure.pi_eq (μ := fun _ : U => ProbabilityTheory.poissonMeasure r) fun s _ => ?_).symm
  set t : V → Set ℕ := fun v => ⋂ u, ⋂ _ : ι u = v, s u with ht
  have hpre : (fun (ξ : V → ℕ) u => ξ (ι u)) ⁻¹' Set.pi Set.univ s = Set.pi Set.univ t := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_univ_pi, ht, Set.mem_iInter]
    constructor
    · intro h v u hu
      exact hu ▸ h u
    · intro h u
      exact h (ι u) u rfl
  rw [Measure.map_apply (measurable_of_countable _)
    (MeasurableSet.univ_pi fun _ => MeasurableSet.of_discrete), hpre, Measure.pi_pi]
  refine (Fintype.prod_of_injective ι hι _ _ (fun v hv => ?_) (fun u => ?_)).symm
  · have : t v = Set.univ := by
      refine Set.eq_univ_of_forall fun k => Set.mem_iInter₂.mpr fun u hu => ?_
      exact absurd ⟨u, hu⟩ hv
    rw [this, measure_univ]
  · have : t (ι u) = s u := by
      ext k
      simp [ht, hι.eq_iff]
    rw [this]

lemma law_abs_le (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (h : V → ℕ)
    (y : V → Bool) : |law (grid d lam V) h y| ≤ 1 := by
  have hp := lawIsProbability _ (grid d lam V) (gridAdmissible d hd lam hlam V) h
  rw [abs_of_nonneg (hp.1 y), ← hp.2]
  exact Finset.single_le_sum (fun z _ => hp.1 z) (Finset.mem_univ y)

/-- A mean under `muAdd` is the mean over the input of a stabilization of all of `V`. -/
lemma sum_mul_muAdd (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (r : ℝ≥0) (a : V → ℕ)
    (f : (V → Bool) → ℝ) :
    ∑ y, f y * muAdd d lam V r a y
      = ∫ ξ, stab (grid d lam V) Finset.univ (fun ζ => f (pattern ζ))
          (fun v => some (ξ v + a v)) ∂input r := by
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  have hint : ∀ y : V → Bool,
      Integrable (fun ξ => f y * law (grid d lam V) (ξ + a) y) (input r) := fun y =>
    (integrable_input r (fun ξ => law (grid d lam V) (ξ + a) y) 1
      (fun ξ => law_abs_le hd hlam V _ y)).const_mul (f y)
  have he : (fun ξ : V → ℕ => stab (grid d lam V) Finset.univ (fun ζ => f (pattern ζ))
      (fun v => some (ξ v + a v))) = fun ξ => ∑ y, f y * law (grid d lam V) (ξ + a) y :=
    funext fun ξ => stab_pattern hN f _
  rw [he, integral_finsetSum _ (fun y _ => hint y)]
  exact Finset.sum_congr rfl fun y _ => (integral_const_mul _ _).symm

lemma muAdd_nonneg (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (r : ℝ≥0) (a : V → ℕ)
    (y : V → Bool) : 0 ≤ muAdd d lam V r a y :=
  integral_nonneg fun ξ =>
    (lawIsProbability _ (grid d lam V) (gridAdmissible d hd lam hlam V) (ξ + a)).1 y

lemma sum_muAdd (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (r : ℝ≥0) (a : V → ℕ) :
    ∑ y, muAdd d lam V r a y = 1 := by
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  have := input_isProbability (V := V) r
  have h := sum_mul_muAdd hd hlam V r a (fun _ => 1)
  simpa only [one_mul, stab_const hN, integral_const, probReal_univ, smul_eq_mul] using h

end ArwDensity

#print axioms ArwDensity.input_isProbability
#print axioms ArwDensity.integrable_input
#print axioms ArwDensity.input_restrict
#print axioms ArwDensity.sum_mul_muAdd
#print axioms ArwDensity.muAdd_nonneg
#print axioms ArwDensity.sum_muAdd
