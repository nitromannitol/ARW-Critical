import HyperuniformD1.LimitFamily.Steps
import ArwStacks.AllMeasurable
import HyperuniformD1.Common.Responses

/-! Measurability of the responses, the shift of origin and the phase that goes with it. -/

open MeasureTheory ProbabilityTheory ArwStacks

namespace ArwHyper

namespace L1bAux

/-- A product of one law over `ℤ` does not see a translation. -/
lemma shift_preserving {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (u : ℤ) : MeasurePreserving (fun (x : ℤ → X) i => x (i + u))
      (Measure.infinitePi fun _ => μ) (Measure.infinitePi fun _ => μ) := by
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℤ => μ) (Equiv.addRight (-u))
  have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ => X) (Equiv.addRight (-u)))
      = fun (x : ℤ → X) i => x (i + u) := by
    funext x i
    obtain ⟨j, rfl⟩ := (Equiv.addRight (-u)).surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp
  rw [e] at h
  exact ⟨measurable_pi_iff.2 fun i => measurable_pi_apply _, h⟩

lemma trans_preserving (lam : ℝ) (u : ℤ) :
    MeasurePreserving (trans u) (lawLeft lam) (lawLeft lam) := by
  have h1 := shift_preserving
    (Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure) u
  have h2 := shift_preserving
    (Measure.infinitePi fun _ : ℤ => (coin (lam / (1 + lam))).toMeasure) u
  exact h1.prod h2

lemma restr_trans (u : ℤ) (m : ℕ) (ω : LineEnv) : restr 0 m (trans u ω) = restr u m ω := by
  refine Prod.ext ?_ ?_ <;> funext i <;>
    · simp only [restr, trans]
      rw [show (0 : ℤ) + 1 + (i.1 : ℤ) + u = u + 1 + i.1 by ring]

lemma balanced_shift (ρ θ : ℝ) (u i : ℤ) :
    balanced ρ (θ + u * ρ) (0 + 1 + i) = balanced ρ θ (u + 1 + i) := by
  unfold balanced
  congr 2 <;> push_cast <;> ring

lemma resp_shift (lam θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    resp lam θ ω u m a c = resp lam (θ + u * (ArwDensity.rhoC 1 lam : ℝ)) (trans u ω) 0 m a c := by
  unfold resp
  by_cases h : 0 < m
  · have hs : sol lam (θ + u * (ArwDensity.rhoC 1 lam : ℝ)) (trans u ω) 0 m a c = sol lam θ ω u m a
      c := by
      unfold sol
      rw [restr_trans]
      congr 1
      funext i
      rw [balanced_shift]
    have h1 : (trans u ω).1 (0 + 1) = ω.1 (u + 1) := by
      change ω.1 (0 + 1 + u) = _
      rw [show (0 : ℤ) + 1 + u = u + 1 by ring]
    have h2 : (trans u ω).1 (0 + m) = ω.1 (u + m) := by
      change ω.1 (0 + (m : ℤ) + u) = _
      rw [show (0 : ℤ) + m + u = u + m by ring]
    simp only [dite_eq_left h, hs, h1, h2]
  · simp only [dite_eq_right h]

end L1bAux

open L1bAux in
theorem L1b_holds : L1b := fun _ lam _ =>
  ⟨fun θ u m a c => measurable_resp lam θ u m a c, fun u => trans_preserving lam u,
    fun θ ω u m a c => resp_shift lam θ ω u m a c⟩

end ArwHyper
