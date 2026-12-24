/-
The box bound of line 778 for any stretch of sites `v+1, ..., v+ℓ` with `ℓ` up to the length of the
scales: the shift of the sites (`LineShiftStmt`) moves the event of `BoxBound` to `v`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The box bound for the sites `v+1, ..., v+ℓ`, at any length up to that of the scales. -/
lemma Lib_BoxShift_bound (𝓜 : Set Model) (box : BoxBound 𝓜) (shift : LineShiftStmt 𝓜) {lam : Model} {b B : ℝ}
    (h : Consts 𝓜 lam b B) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H → ∃ Q0 : ℝ, ∀ (n : ℕ) (Q : ℕ → ℝ),
      ScalesUpTo lam b B Q n → Q0 ≤ Q 1 → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → ∀ (θ : ℝ) (v : ℤ)
        (t p₁ p₂ : ℝ), 1 ≤ t → |p₁| ≤ H * t * bigD Q ℓ → |p₂| ≤ H * t * bigD Q ℓ →
        lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ H * t * bigD Q ℓ ∧
            |(c : ℝ) - p₂| ≤ H * t * bigD Q ℓ ∧
            C * (t + Real.log (2 + H)) * Q ℓ < resAt lam θ ω v ℓ a c}
          ≤ ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨hlam, hb, hbB, hB⟩ := h
  obtain ⟨C, hC, hbox⟩ := box lam b B hlam hb hbB hB
  refine ⟨C, hC, fun H hH => ?_⟩
  obtain ⟨Q0, hQ0⟩ := hbox H hH
  refine ⟨Q0, fun n Q hS hQ ℓ hℓ hℓn θ v t p₁ p₂ ht h1 h2 => ?_⟩
  have hSℓ : ScalesUpTo lam b B Q ℓ :=
    ⟨fun m hm hm' => hS.pos m hm (hm'.trans hℓn),
      fun k m hk hkm hm => hS.ratio k m hk hkm (hm.trans hℓn),
      fun m hm hm' => hS.moment m hm (hm'.trans hℓn)⟩
  have key := hQ0 ℓ Q hℓ hSℓ hQ (θ + v * lam.rho) t p₁ p₂ ht h1 h2
  obtain ⟨_, hmp, hsh⟩ := shift lam hlam
  have hres : ∀ (ω : LineEnv) (a c : ℤ), resAt lam θ ω v ℓ a c
      = resAt lam (θ + v * lam.rho) (trans v ω) 0 ℓ a c := by
    intro ω a c
    unfold resAt
    rw [hsh θ ω v ℓ a c]
  simp only [hres]
  refine le_trans (Measure.le_map_apply (hmp v).measurable.aemeasurable
    {ω | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ H * t * bigD Q ℓ ∧
      |(c : ℝ) - p₂| ≤ H * t * bigD Q ℓ ∧
      C * (t + Real.log (2 + H)) * Q ℓ
        < resAt lam (θ + v * lam.rho) ω 0 ℓ a c}) ?_
  rw [(hmp v).map_eq]
  exact key

end ArwHyper
