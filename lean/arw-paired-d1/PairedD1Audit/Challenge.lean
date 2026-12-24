import PairedD1Audit.Vocabulary

/-!
# Fluctuations of the particle number in the one-dimensional stochastic sandpile
(statements over Mathlib only)

Each proof is the one intentional `sorry` of the challenge; `Solution.lean` is to prove the same
theorems from the library. Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace PairedD1Audit

/-- On every interval the driven chain has exactly one stationary law. -/
theorem exists_unique_stationary :
    ∀ n : ℕ, 1 ≤ n → ∃! p : (Fin n → Bool) → ℝ, IsStationary p := by
  sorry

/-- The number of particles on the whole interval is within `t * n ^ β` of `rho * n`, up to an
exponentially small probability in `t`, for some `β < 1 / 2`. -/
theorem full_interval :
    ∃ β c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ p : (Fin n → Bool) → ℝ, IsStationary p → ∀ t : ℝ, 1 ≤ t →
        prob p {y | t * (n : ℝ) ^ β < |count 0 n y - rho * n|} ≤ C * Real.exp (-(c * t)) := by
  sorry

/-- The density of particles is close to `rho`, up to a probability exponentially small in `n`. -/
theorem density :
    ∀ δ : ℝ, 0 < δ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ p : (Fin n → Bool) → ℝ, IsStationary p →
        prob p {y | δ < |count 0 n y / n - rho|} ≤ C * Real.exp (-(c * n)) := by
  sorry

/-- The same fluctuation bound for an interval of length `m` whose distance from the nearer
endpoint is at most `m ^ K`. -/
theorem near_endpoint :
    ∀ K : ℝ, ∃ β c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
      ∀ n m a : ℕ, 1 ≤ m → a + m ≤ n → ((min a (n - (a + m)) : ℕ) : ℝ) ≤ (m : ℝ) ^ K →
        ∀ p : (Fin n → Bool) → ℝ, IsStationary p → ∀ t : ℝ, 1 ≤ t →
          prob p {y | t * (m : ℝ) ^ β < |count a m y - rho * m|} ≤ C * Real.exp (-(c * t)) := by
  sorry

/-- A particle added at the site `1` reaches the site `j + 1` with probability at most a constant
times a negative power of `j + 1`, uniformly in the length of the interval. -/
theorem avalanche_reach :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧
      ∀ (n : ℕ) (j : Fin n), 1 ≤ (j : ℕ) → ∀ p : (Fin n → Bool) → ℝ, IsStationary p →
        reach p ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j ≤ C * ((j : ℝ) + 1) ^ (-γ) := by
  sorry

/-- The probability of an event on an interval of length `m` inside a longer one is controlled by
its probability for the interval of length `m` alone. -/
theorem window_le :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ (n m a : ℕ), 1 ≤ m → ∀ h : a + m ≤ n,
        ∀ (p : (Fin n → Bool) → ℝ) (q : (Fin m → Bool) → ℝ), IsStationary p → IsStationary q →
          ∀ E : Set (Fin m → Bool), prob p {y | window a h y ∈ E} ≤ C * m * prob q E ^ α := by
  sorry

/-- Every interval of length `m`, wherever it lies, has fluctuations of order at most `m ^ β` with
exponential tails, and variance at most of order `m ^ (2 * β)`, for some `β < 1 / 2`. -/
theorem every_interval :
    ∃ β c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
      ∀ n m a : ℕ, 1 ≤ m → a + m ≤ n → ∀ p : (Fin n → Bool) → ℝ, IsStationary p →
        (∀ t : ℝ, 1 ≤ t →
          prob p {y | t * (m : ℝ) ^ β < |count a m y - rho * m|} ≤ C * Real.exp (-(c * t))) ∧
        var p (count a m) ≤ C * (m : ℝ) ^ (2 * β) := by
  sorry

end PairedD1Audit
