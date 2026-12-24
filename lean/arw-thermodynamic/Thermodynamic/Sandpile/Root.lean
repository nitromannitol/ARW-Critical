/-
The density theorem for the stochastic sandpile from two statements: the law of the terminal pattern of
the stacks is a stationary law of the driven chain, and the driven chain has at most one stationary
law. The concentration of that law is proved for the stacks.
-/
import Thermodynamic.Sandpile.Statements
import ArwStacks.SharedAll
import ArwStacks.ThermoARWProof

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology ENNReal Classical

namespace ArwThermodynamic.Sandpile

/-- The law of the terminal pattern of the stacks with alternating bits. -/
noncomputable def statVec (d : ℕ) [NeZero d] (V : Finset (Site d)) : (V → Bool) → ℝ :=
  fun x => (((gridNet d V).stat parityBits) {x}).toReal

/-- The terminal law of the stacks is a stationary law of the driven chain. -/
def StatInvariant : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), V.Nonempty →
    IsProbabilityMeasure ((gridNet d V).stat parityBits) ∧ IsStationary (statVec d V)

/-- The driven chain has at most one stationary law. -/
def StationaryUnique : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (p q : (V → Bool) → ℝ),
    IsStationary p → IsStationary q → p = q

theorem sandpileDensityTheorem_of_pieces (inv : StatInvariant) (uni : StationaryUnique) :
    SandpileDensityTheorem := by
  intro d _ hd
  obtain ⟨ρ, hρ, r, hr, h⟩ := FirstSSM_proved d hd
  have hne : ∀ n : ℕ, 1 ≤ n → (cube d n).Nonempty := fun n hn =>
    ⟨0, Fintype.mem_piFinset.2 fun _ => Finset.mem_Ico.2 ⟨le_rfl, show (0 : ℤ) < (n : ℤ) by omega⟩⟩
  refine ⟨ρ, hρ, fun n hn => ?_, fun δ hδ => ?_⟩
  · exact ⟨statVec d (cube d n), (inv d _ (hne n hn)).2,
      fun p hp => uni d _ p _ hp (inv d _ (hne n hn)).2⟩
  obtain ⟨c, hc, n0, hn0⟩ := ThermoSSM_holds d hd ρ hρ r hr h δ hδ
  refine ⟨c, hc, max n0 1, le_max_right _ _, fun n hn p hp => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hprob, hs⟩ := inv d _ (hne n hn1)
  rw [uni d _ p _ hp hs]
  have := hn0 n (le_trans (le_max_left _ _) hn)
  beta_reduce at this
  have hset : {η : cube d n → Bool | δ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|}
      = ↑(Finset.univ.filter
          (fun x : cube d n → Bool => δ < |(occ x : ℝ) / (n : ℝ) ^ d - ρ|)) := by
    ext x
    have e : (∑ i, bitReal (x i)) = (occ x : ℝ) := by simp [bitReal, occ, Finset.sum_boole]
    rw [Finset.mem_coe, Finset.mem_filter, and_iff_right (Finset.mem_univ x)]
    change δ < |(∑ i, bitReal (x i)) / (n : ℝ) ^ d - ρ| ↔ _
    rw [e]
  rw [hset, ← sum_measure_singleton] at this
  have h2 := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le this
  rw [ENNReal.toReal_sum fun x _ => measure_ne_top _ _] at h2
  exact h2

/-- Dimension one: under the terminal law of the stacks with alternating bits, the density of an
interval concentrates at one number. -/
theorem sandpile_line_concentrates : ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      (gridNet 1 (cube 1 n)).stat parityBits
          {η | δ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ 1 - ρ|}
        ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 1)) := by
  obtain ⟨ρ, hρ, r, hr, h⟩ := FirstSSM_proved 1 le_rfl
  exact ⟨ρ, hρ, ThermoSSM_holds 1 le_rfl ρ hρ r hr h⟩

end ArwThermodynamic.Sandpile
