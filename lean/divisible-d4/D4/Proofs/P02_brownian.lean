-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
P02 (l.269): `h_·(x)` has the covariance of standard Brownian motion:
`∫_{τ(n - min s s')}^N K_t(0) dt/t = n - (n - min s s')`.
-/
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem P02_brownian_holds (h08 : S08_variance) : P02_brownian := by
  intro χ hχ N hN x s hs s' hs'
  obtain ⟨-, -, -, -, hint, htau, -⟩ := h08 χ hχ
  have hm0 : 0 ≤ min s s' := le_min hs.1 hs'.1
  have hmn : min s s' ≤ Vsc χ N := le_trans (min_le_left _ _) hs.2
  obtain ⟨ht0, htV⟩ := htau (Vsc χ N - min s s') (by linarith)
  have htN : tau χ (Vsc χ N - min s s') ≤ N := by
    refine csInf_le ⟨0, fun t ht => ht.1⟩ ⟨by linarith, by linarith⟩
  have hN0 : 0 < N := by linarith
  have hsplit := setIntegral_union (μ := volume) (f := fun q => Klat χ q 0 / q)
    (Set.Ioc_disjoint_Ioc_of_le (le_refl (tau χ (Vsc χ N - min s s')))) measurableSet_Ioc
    ((hint N hN0).mono_set (Set.Ioc_subset_Ioc_right htN))
    ((hint N hN0).mono_set (Set.Ioc_subset_Ioc_left ht0))
  rw [Set.Ioc_union_Ioc_eq_Ioc ht0 htN] at hsplit
  have hV : ∀ t : ℝ, Vsc χ t = ∫ q in Set.Ioc 0 t, Klat χ q 0 / q := fun _ => rfl
  rw [← hV, ← hV, htV] at hsplit
  simp only [covH, sub_self]
  linarith

end D4
