/-
`e:recursive` of `localization.tex` (l.490-494): adding one particle at `i`, followed by one
step of the walk.
-/
import Localization.Pieces
import ArwMonotonicity.ConeIncrease
import ArwMonotonicity.GainProj
import ArwMonotonicity.Grid

open ArwMonotonicity ArwDensity
open scoped NNReal Classical

namespace ArwLocalization

variable {d : ℕ} {lam : ℝ} {V : Finset (Site d)}

/-- A measure in the cone only reads the stable states. -/
lemma cone_mono {μ : Fn d V} (hμ : InCone (net d lam V) Finset.univ μ) {f g : Conf V → ℝ}
    (h : ∀ η, StableOn Finset.univ η → f η ≤ g η) : μ f ≤ μ g := by
  have h1 : 0 ≤ μ (g - f) := hμ.nonneg _ fun η hs => by
    simpa using h η hs
  have h2 := (IsLinearMap.mk' μ hμ.lin).map_sub g f
  simp only [IsLinearMap.mk'_apply] at h2
  linarith

lemma cone_congr {μ : Fn d V} (hμ : InCone (net d lam V) Finset.univ μ) {f g : Conf V → ℝ}
    (h : ∀ η, StableOn Finset.univ η → f η = g η) : μ f = μ g :=
  le_antisymm (cone_mono hμ fun η hs => (h η hs).le) (cone_mono hμ fun η hs => (h η hs).ge)

/-- `e:recursive`. -/
theorem Recursion_holds : Recursion := by
  intro d lam hd hlam V μ hμ i g
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  have hM : InCone (net d lam V) Finset.univ (mOp d lam V i μ) :=
    (keepInCone _ (net d lam V) hN Finset.univ μ hμ i (Finset.mem_univ _)).1
  -- `G j` is `A_j - id` on the test `g`
  set G : V → Conf V → ℝ := fun j η => stab (net d lam V) Finset.univ g (addParticle η j) - g η
    with hG
  have diff : ∀ (ν : Fn d V), InCone (net d lam V) Finset.univ ν → ∀ j,
      addOp d lam V j ν g - ν g = ν (G j) := by
    intro ν hν j
    exact ((IsLinearMap.mk' ν hν.lin).map_sub
      (fun η => stab (net d lam V) Finset.univ g (addParticle η j)) g).symm
  set g' : Conf V → ℝ := fun η => g (Function.update η i none) - g η with hg'
  set H : Conf V → ℝ := fun η => ∑ k, (net d lam V).P i k * G k η with hH
  have hs_eq : sleepProb (net d lam V) i = sP lam := rfl
  have point : ∀ η, StableOn Finset.univ η → G i η =
      sP lam * proj (net d lam V) Finset.univ ∅ i g' η + H η -
        sP lam * proj (net d lam V) Finset.univ ∅ i H η := by
    intro η hs
    have Heq : ∀ ζ, StableOn Finset.univ ζ →
        H ζ = sendOut (net d lam V) i (stab (net d lam V) Finset.univ g) ζ - g ζ := by
      intro ζ hz
      simp only [hH, hG, sendOut, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        stab_of_stable hz]
      ring
    have gainEq : ∀ ζ, StableOn Finset.univ ζ →
        gain (net d lam V) Finset.univ i g ζ = G i ζ - H ζ := by
      intro ζ hz
      rw [Heq ζ hz]
      simp only [gain, hG]
      ring
    have onEmpty : ∀ ζ, StableOn Finset.univ ζ → ζ i = some 0 →
        gain (net d lam V) Finset.univ i g ζ = sP lam * g' ζ + (-sP lam) * H ζ := by
      intro ζ hz h0
      rw [Heq ζ hz]
      simp only [gain, hg']
      rw [stab_addParticle_empty hN (Finset.mem_univ i) g hz h0, hs_eq]
      ring
    have key : gain (net d lam V) Finset.univ i g η =
        sP lam * proj (net d lam V) Finset.univ ∅ i g' η +
          (-sP lam) * proj (net d lam V) Finset.univ ∅ i H η := by
      rw [gainProj _ (net d lam V) hN Finset.univ i (Finset.mem_univ _) g η hs,
        proj_congr (g' := fun ζ => sP lam * g' ζ + (-sP lam) * H ζ) (Finset.mem_univ i) onEmpty]
      have := proj_sum (R := Finset.univ) hN i (Finset.univ : Finset Bool)
        (fun b => if b then sP lam else -sP lam) (fun b => if b then g' else H) η
      simpa using this
    rw [gainEq η hs] at key
    linarith
  set L : (Conf V → ℝ) →ₗ[ℝ] ℝ := IsLinearMap.mk' μ hμ.lin with hL
  have e : μ (G i) = L (sP lam • proj (net d lam V) Finset.univ ∅ i g' + H -
      sP lam • proj (net d lam V) Finset.univ ∅ i H) := by
    refine cone_congr hμ fun η hs => ?_
    simpa using point η hs
  have eH : H = ∑ k, (net d lam V).P i k • G k := by
    funext η; simp [hH]
  have eP : proj (net d lam V) Finset.univ ∅ i H
      = ∑ k, (net d lam V).P i k • proj (net d lam V) Finset.univ ∅ i (G k) := by
    funext η
    rw [hH, proj_sum hN]
    simp
  have ek : ∀ k, mOp d lam V i μ (G k)
      = L (G k) - sP lam * L (proj (net d lam V) Finset.univ ∅ i (G k)) := fun k => rfl
  rw [diff μ hμ i]
  simp only [diff _ hM]
  rw [e, map_sub, map_add, map_smul, map_smul, eP, eH]
  simp only [map_sum, map_smul, smul_eq_mul, ek, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  change sP lam * L (proj (net d lam V) Finset.univ ∅ i g') + _ - _
    = sP lam * L (proj (net d lam V) Finset.univ ∅ i g') + _
  rw [add_sub_assoc]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

end ArwLocalization
