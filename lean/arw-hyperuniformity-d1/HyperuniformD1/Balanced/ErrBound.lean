import HyperuniformD1.Balanced.Statements
import ArwDensity.DensityConjectureFinal
import HyperuniformD1.Common.Responses

/-!
The residual at zero input is at most `n`: the balanced source is removed by the walk map of
`NeedSourceChange`, and `P^L` is absolutely continuous to the tree law.
-/

open MeasureTheory ArwStacks ArwDensity
open scoped ENNReal

namespace ArwHyper

/-- A balanced source of density at most one has values `0`, `1`. -/
theorem ErrBoundStmt_balanced {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (θ : ℝ) (i : ℤ) :
    0 ≤ balanced ρ θ i ∧ balanced ρ θ i ≤ 1 := by
  unfold balanced
  have e : (i : ℝ) * ρ + θ = ((i : ℝ) - 1) * ρ + θ + ρ := by ring
  have hle : ⌊((i : ℝ) - 1) * ρ + θ⌋ ≤ ⌊(i : ℝ) * ρ + θ⌋ :=
    Int.floor_le_floor (by linarith)
  have hge : ⌊(i : ℝ) * ρ + θ⌋ ≤ ⌊((i : ℝ) - 1) * ρ + θ⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_le_floor (by linarith)
  omega

theorem ErrBoundStmt_holds : ErrBoundStmt := by
  intro hsc hzb htp lam hlam n hn θ
  have hρ1 : (rhoC 1 lam : ℝ) ≤ 1 := by
    exact_mod_cast (density_conjecture_holds 1 lam le_rfl hlam).2.1
  obtain ⟨R, W, hR, -, hresp, hW, -⟩ := hsc lam hlam n hn (balanced (rhoC 1 lam) θ)
    (ErrBoundStmt_balanced (rhoC 1 lam).coe_nonneg hρ1 θ)
  have hzero := hR.quasiMeasurePreserving.ae (hzb lam hlam n hn)
  have htree : ∀ᵐ ω ∂lawTree lam n, errZero lam θ ω n ≤ n := by
    filter_upwards [hresp, hW, hzero] with ω h1 h2 h3
    obtain ⟨hF, hG, hFG⟩ := h3
    obtain ⟨hW1, hW2, hW12⟩ := h2
    have e : resp lam θ ω 0 n 0 0
        = respS 0 (R ω) 0 n 0 0 - (((W ω).1 : ℝ), ((W ω).2 : ℝ)) := by
      rw [resp_eq_respS_balanced]; exact h1 0 0
    have w1 : (0 : ℝ) ≤ (W ω).1 := by exact_mod_cast hW1
    have w2 : (0 : ℝ) ≤ (W ω).2 := by exact_mod_cast hW2
    have w12 : ((W ω).1 : ℝ) + (W ω).2 ≤ n := by exact_mod_cast hW12
    unfold errZero bigger
    rw [e]
    simp only [Prod.fst_sub, Prod.snd_sub]
    refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;> linarith
  rw [ae_iff] at htree ⊢
  exact le_antisymm (((htp lam hlam n).2 _).trans (by rw [htree, mul_zero])) zero_le

end ArwHyper
