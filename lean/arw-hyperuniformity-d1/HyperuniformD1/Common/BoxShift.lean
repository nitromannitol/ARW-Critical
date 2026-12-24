import HyperuniformD1.LimitFamily.Steps

/-!
The box bound for any stretch of sites `v+1, ..., v+ℓ` with `ℓ` up to the length of the scales: the
shift of the sites (`LineShiftStmt`) moves the event of `BoxBound` to `v`.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The box bound for the sites `v+1, ..., v+ℓ`, at any length up to that of the scales. -/
lemma boxBound_shifted (box : BoxBound) (shift : LineShiftStmt) {lam b B : ℝ}
    (h : Consts lam b B) :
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
  have key := hQ0 ℓ Q hℓ hSℓ hQ (θ + v * (rhoC 1 lam : ℝ)) t p₁ p₂ ht h1 h2
  obtain ⟨_, hmp, hsh⟩ := shift lam hlam
  have hres : ∀ (ω : LineEnv) (a c : ℤ), resAt lam θ ω v ℓ a c
      = resAt lam (θ + v * (rhoC 1 lam : ℝ)) (trans v ω) 0 ℓ a c := by
    intro ω a c
    unfold resAt
    rw [hsh θ ω v ℓ a c]
  simp only [hres]
  refine le_trans (Measure.le_map_apply (hmp v).measurable.aemeasurable
    {ω | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ H * t * bigD Q ℓ ∧
      |(c : ℝ) - p₂| ≤ H * t * bigD Q ℓ ∧
      C * (t + Real.log (2 + H)) * Q ℓ
        < resAt lam (θ + v * (rhoC 1 lam : ℝ)) ω 0 ℓ a c}) ?_
  rw [(hmp v).map_eq]
  exact key

end ArwHyper
