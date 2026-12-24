import HyperuniformD1.FirstBound.Steps
import ArwDensity.DensityConjectureFinal

open Filter MeasureTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology

namespace ArwHyper

/-- Two infinite-volume limits of the wired laws give the same cylinder probabilities. -/
lemma P1_Density_unique {lam : ℝ} {μ ν : Measure (Site 1 → Bool)} (hμ : IsWiredLimit 1 lam μ)
    (hν : IsWiredLimit 1 lam ν) (W : Finset (Site 1)) (σ : W → Bool) :
    μ.real {ω | ∀ w : W, ω w = σ w} = ν.real {ω | ∀ w : W, ω w = σ w} :=
  tendsto_nhds_unique (hμ.2.2 W σ) (hν.2.2 W σ)

/-- Every site is occupied with the critical density. -/
lemma P1_Density_site {lam : ℝ} (hlam : 0 < lam) {μ : Measure (Site 1 → Bool)}
    (hμ : IsWiredLimit 1 lam μ) (z : Site 1) :
    μ.real {ω | ω z = true} = (rhoC 1 lam : ℝ) := by
  obtain ⟨_, _, _, ν, hν, hd⟩ := density_conjecture_holds 1 lam le_rfl hlam
  have key : {ω : Site 1 → Bool | ∀ w : ({0} : Finset (Site 1)), ω w = true}
      = {ω | ω 0 = true} := by
    ext ω
    simp
  have h0 : μ.real {ω | ω 0 = true} = (rhoC 1 lam : ℝ) := by
    have h := P1_Density_unique hμ hν {0} (fun _ => true)
    rw [key] at h
    rw [h, ← hd]
    rfl
  have hm : Measurable (fun (ω : Site 1 → Bool) y => ω (y + z)) :=
    Measurable.of_eval fun y => measurable_pi_apply (y + z)
  have hs : MeasurableSet {ω : Site 1 → Bool | ω 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply (0 : Site 1))
  have ht : μ.real {ω | ω z = true} = μ.real {ω | ω 0 = true} := by
    conv_rhs => rw [← hμ.2.1 z]
    rw [map_measureReal_apply hm hs]
    congr 1
    ext ω
    simp
  rw [ht, h0]

theorem P1_Density_holds : P1_Density := by
  intro lam hlam μ hμ x n
  have := hμ.1
  have hs : ∀ z : Site 1, MeasurableSet {ω : Site 1 → Bool | ω z = true} := fun z =>
    (measurableSet_singleton true).preimage (measurable_pi_apply z)
  have hf : (fun ω : Site 1 → Bool => (countZ (seg x n) ω : ℝ))
      = fun ω => ∑ z ∈ seg x n,
          Set.indicator {ω : Site 1 → Bool | ω z = true} (fun _ => (1 : ℝ)) ω := by
    funext ω
    unfold countZ
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : ω z = true <;> simp [h]
  have hcard : (seg x n).card = n := by
    unfold seg
    rw [Finset.card_map, Int.card_Ico]
    simp
  rw [hf, integral_finsetSum]
  · have : ∀ z ∈ seg x n,
        ∫ ω, Set.indicator {ω : Site 1 → Bool | ω z = true} (fun _ => (1 : ℝ)) ω ∂μ
          = (rhoC 1 lam : ℝ) := fun z _ => by
      rw [integral_indicator_const _ (hs z), P1_Density_site hlam hμ z, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
  · exact fun z _ => (integrable_const (1 : ℝ)).indicator (hs z)

end ArwHyper
