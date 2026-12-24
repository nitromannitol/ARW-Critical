import DirectedSandpile.Defs
import Mathlib

/-! A distribution determines the integrals of a bounded function over the half space. -/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

private theorem solves_unique_integrable (s : ℝ × Rd d → ℝ) (C : ℝ) (hm : Measurable s)
    (hb : ∀ z, |s z| ≤ C) (g : ℝ × Rd d → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun z => s z * g z) :=
  (hg.integrable_of_hasCompactSupport hc).bdd_mul hm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)

/-- A distribution determines the integrals of a bounded function over the half space. -/
theorem solves_unique (s1 s2 w : ℝ × Rd d → ℝ) (a C : ℝ) (hm1 : Measurable s1)
    (hm2 : Measurable s2) (hb1 : ∀ z, |s1 z| ≤ C) (hb2 : ∀ z, |s2 z| ≤ C)
    (h1 : SolvesDistribution s1 w a) (h2 : SolvesDistribution s2 w a) :
    ∀ f : ℝ × Rd d → ℝ, IntegrableOn f (Half d) →
      ∫ z in Half d, s1 z * f z = ∫ z in Half d, s2 z * f z := by
  intro f _
  have hopen : IsOpen (Half d) := isOpen_lt continuous_const continuous_fst
  have hloc : LocallyIntegrableOn (fun z => s1 z - s2 z) (Half d) volume := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    refine (locallyIntegrable_const (2 * C)).mono (hm1.sub hm2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h3 := abs_sub (s1 z) (s2 z)
    have h4 := le_abs_self (2 * C)
    linarith [hb1 z, hb2 z]
  have hzero := hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro g hg hc hsupp
    have e : (fun z => g z • (s1 z - s2 z)) = fun z => s1 z * g z - s2 z * g z := by
      funext z
      rw [smul_eq_mul]
      ring
    rw [e, integral_sub (solves_unique_integrable s1 C hm1 hb1 g hg.continuous hc)
      (solves_unique_integrable s2 C hm2 hb2 g hg.continuous hc), h1 g hg hc hsupp,
      h2 g hg hc hsupp, sub_self])
  refine setIntegral_congr_ae hopen.measurableSet ?_
  filter_upwards [hzero] with z hz hmem
  rw [sub_eq_zero.mp (hz hmem)]

end DirectedSandpile
