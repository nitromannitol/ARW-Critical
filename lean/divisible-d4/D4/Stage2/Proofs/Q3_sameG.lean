import D4.Stage2.Large

/-! Second half of eq:sameG (l.1791-1794): the difference of the two representatives is
`ν/ν_*` times `W(T)` minus its weighted average. -/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem Q3_sameG_holds (q3 : Q3_mean) : Q3_sameG := by
  intro χ hχ Ω _ P _ X F hin Xlim D v W hc ν _ T hT U _ w hw φ hφ
  obtain ⟨Wbar, hWbar⟩ := q3 χ hχ Ω P X F hin Xlim D v W hc T hT
  set c : ℝ := ∫ y in U, φ y with hcdef
  set K : Set E4 := tsupport φ ∪ tsupport w with hKdef
  have hK : IsCompact K := hφ.2.1.union hw.1.2.1
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨wA, hlim, -⟩ := hc.limits T hT
  have hW : Integrable (fun q : Ω × E4 => W T q.1 q.2) (P.prod (volume.restrict K)) :=
    memLp_one_iff_integrable.1 (hlim K hK).2.2.1
  have hφK : ∀ x, x ∉ K → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (Or.inl h)
  have hwK : ∀ x, x ∉ K → w x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (Or.inr h)
  have hφi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hwi : Integrable w := hw.1.1.continuous.integrable_of_hasCompactSupport hw.1.2.1
  have hφU : c = ∫ x, φ x := setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h)
  have hwU : ∫ y in U, w y = 1 := hw.2.2
  have hw1 : ∫ x, w x = 1 := by
    rw [← hwU]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hw.1.2.2 h)).symm
  filter_upwards [hW.prod_right_ae] with ω hω
  have hmul : ∀ g : E4 → ℝ, Continuous g → HasCompactSupport g → (∀ x, x ∉ K → g x = 0) →
      Integrable (fun x => W T ω x * g x) := by
    intro g hg hgc hgK
    obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
    have h1 : IntegrableOn (fun x => W T ω x * g x) K :=
      hω.mul_bdd (c := C) hg.aestronglyMeasurable (ae_of_all _ hC)
    exact h1.integrable_of_forall_notMem_eq_zero fun x hx => by rw [hgK x hx, mul_zero]
  have hWφ := hmul φ hφ.1.continuous hφ.2.1 hφK
  have hWw := hmul w hw.1.1.continuous hw.1.2.1 hwK
  set ψ : E4 → ℝ := fun x => φ x - w x * c with hψ
  have hψi : Integrable ψ := hφi.sub (hwi.mul_const c)
  have hψ0 : ∫ x, ψ x = 0 := by
    rw [hψ, integral_sub hφi (hwi.mul_const c), integral_mul_const, hw1, ← hφU]
    ring
  have hWψ : Integrable (fun x => W T ω x * ψ x) := by
    have : (fun x => W T ω x * ψ x) = fun x => W T ω x * φ x - W T ω x * w x * c := by
      funext x
      simp only [hψ]
      ring
    rw [this]
    exact hWφ.sub (hWw.mul_const c)
  -- the centred pairing is the pairing
  have h1 : ∫ x, (W T ω x - ∫ ω', W T ω' x ∂P) * ψ x = ∫ x, W T ω x * ψ x := by
    have h2 : (fun x => (W T ω x - ∫ ω', W T ω' x ∂P) * ψ x) =ᵐ[volume]
        fun x => W T ω x * ψ x - Wbar * ψ x := by
      filter_upwards [hWbar] with x hx
      rw [hx, sub_mul]
    rw [integral_congr_ae h2, integral_sub hWψ (hψi.const_mul _), integral_const_mul, hψ0,
      mul_zero, sub_zero]
  have h3 : ∫ x, W T ω x * ψ x
      = ∫ x, (W T ω x - ∫ y in U, W T ω y * w y) * φ x := by
    have hwW : ∫ y in U, W T ω y * w y = ∫ x, W T ω x * w x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hw.1.2.2 h), mul_zero]
    have e1 : (fun x => W T ω x * ψ x) = fun x => W T ω x * φ x - W T ω x * w x * c := by
      funext x
      simp only [hψ]
      ring
    have e2 : (fun x => (W T ω x - ∫ y in U, W T ω y * w y) * φ x)
        = fun x => W T ω x * φ x - (∫ y in U, W T ω y * w y) * φ x := by
      funext x
      ring
    rw [e1, e2, integral_sub hWφ (hWw.mul_const c), integral_sub hWφ (hφi.const_mul _),
      integral_mul_const, integral_const_mul, hwW, hφU]
  unfold omegaRep limitField membraneField limitPairing
  rw [← hcdef]
  change ν / nuStar * ((∫ x, (W T ω x - ∫ ω', W T ω' x ∂P) * ψ x) - Xlim ψ ω -
      ∫ x, F x ω * ψ x) - -(ν / nuStar) * (Xlim ψ ω + ∫ x, F x ω * ψ x) = _
  rw [h1, h3]
  ring

end D4

#print axioms D4.Q3_sameG_holds
