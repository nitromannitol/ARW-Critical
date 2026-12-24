/-
Fresh steps: under the law of the marks, an event which depends only on the marks of the vertices
up to a generation `g` is independent of the steps of finitely many distinct vertices beyond that
generation, and these steps are independent uniform nearest-neighbour steps.
-/
import HighDimSeeded.UpperTrials
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

/-- The steps of distinct vertices beyond the generation `g` are independent of everything up to
the generation `g`, and they are independent uniform steps. -/
theorem FreshStepStmt_holds : FreshStepStmt := by
  intro d _ lam r p g ℓ f hf hgen A hA hinv T
  -- The finite set of the vertices up to the generation `g`.
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, ∀ k, k ∈ I ↔ gen k ≤ g := by
    refine ⟨(Finset.range (2 ^ (g + 1))).filter (fun k => gen k ≤ g), fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hk
    have h1 : 2 ^ gen k ≤ k + 1 ∧ k + 1 < 2 ^ (gen k + 1) :=
      (Nat.log2_eq_iff (Nat.succ_ne_zero k)).1 rfl
    have h2 : 2 ^ (gen k + 1) ≤ 2 ^ (g + 1) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  -- The vertices whose steps are considered; none of them lies in `I`.
  set J : Finset ℕ := Finset.univ.image f
  have hJ : ∀ i, f i ∈ J := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hdisj : Disjoint I J := by
    refine Finset.disjoint_left.2 fun k hkI hkJ => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hkJ
    exact absurd (hgen i) (not_lt.2 ((hI _).1 hkI))
  -- The event `A` is read from the marks of the vertices in `I`: fill the other coordinates
  -- with a fixed mark.
  obtain ⟨A', hA'm, hA'eq⟩ : ∃ A' : Set (I → Mark d), MeasurableSet A' ∧
      (fun (ω : Marks d) (i : I) => ω i) ⁻¹' A' = A := by
    refine ⟨(fun (x : I → Mark d) (k : ℕ) =>
      if h : k ∈ I then x ⟨k, h⟩ else ((0 : Site d), false, false, false)) ⁻¹' A, ?_, ?_⟩
    · refine hA.preimage (Measurable.of_eval fun k => ?_)
      by_cases h : k ∈ I
      · simp only [dite_eq_left h]
        exact measurable_pi_apply _
      · simp only [dite_eq_right h]
        exact measurable_const
    · ext ω
      rw [Set.mem_preimage, Set.mem_preimage]
      exact (hinv ω _ fun k hk => by simp [(hI k).2 hk]).symm
  -- The coordinates of the product measure are independent.
  have hind : ProbabilityTheory.iIndepFun (fun (k : ℕ) (ω : Marks d) => ω k)
      (Measure.infinitePi fun _ : ℕ => markLaw d lam r p) :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => markLaw d lam r p)
      (X := fun _ (x : Mark d) => x) fun _ => measurable_id
  have hpair := hind.indepFun_finset I J hdisj fun k => measurable_pi_apply k
  have hT : MeasurableSet T := T.to_countable.measurableSet
  have hS : MeasurableSet ((fun (y : J → Mark d) (i : Fin ℓ) => (y ⟨f i, hJ i⟩).1) ⁻¹' T) :=
    hT.preimage (by fun_prop)
  have hmul := hpair.measure_inter_preimage_eq_mul _ _ hA'm hS
  -- The law of the steps at the vertices `f i`.
  have hlaw : (Measure.infinitePi fun _ : ℕ => markLaw d lam r p).map
      (fun (ω : Marks d) (i : Fin ℓ) => (ω (f i)).1)
        = Measure.pi fun _ : Fin ℓ => stepLaw d := by
    have hfst : (markLaw d lam r p).map Prod.fst = stepLaw d := by
      rw [markLaw, Measure.map_fst_prod, measure_univ, one_smul]
    have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => markLaw d lam r p) hf
    have h2 := Measure.infinitePi_map_pi (fun _ : Fin ℓ => markLaw d lam r p)
      (f := fun _ (y : Mark d) => y.1) (fun _ => measurable_fst)
    rw [← Measure.infinitePi_eq_pi]
    change Measure.map ((fun (x : Fin ℓ → Mark d) (i : Fin ℓ) => (x i).1) ∘
      (fun (ω : Marks d) (i : Fin ℓ) => ω (f i))) _ = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), h1]
    exact h2.trans (congrArg Measure.infinitePi (funext fun _ => hfst))
  have hB : Measure.infinitePi (fun _ : ℕ => markLaw d lam r p)
      ((fun (ω : Marks d) (i : Fin ℓ) => (ω (f i)).1) ⁻¹' T)
        = Measure.pi (fun _ : Fin ℓ => stepLaw d) T := by
    rw [← Measure.map_apply (by fun_prop) hT, hlaw]
  rw [← hB, ← hA'eq]
  exact hmul

end ArwHighDim.Seeded
