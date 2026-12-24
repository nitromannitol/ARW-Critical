import StoredChips.Defs

/-!
Quadratic approximation of the potential at one of boundedly many scales, and the net of potentials.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (Relabels relabel)
open StoredChips (Rule State Heights run ends IsStationary)

namespace HeightStacks

/-- The quadratic approximation at one of boundedly many dyadic scales. -/
def GoodScale (Ht : Type) [Alphabet Ht] : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ τ : ℝ, 0 < τ → ∃ J N0 : ℕ, 1 ≤ J ∧
    ∀ n : ℕ, N0 ≤ 2 ^ n → ∀ η : cube d (2 ^ n) → Ht,
      ∃ j < J, j ≤ n ∧ ∃ K ⊆ cube d (2 ^ j), (2 ^ j) ^ d ≤ 2 * K.card ∧
        ∀ k ∈ K, ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ 2 ∧
          ∀ x ∈ ArwStacks.innerCube (fun i => ((2 ^ (n - j) : ℕ) : ℤ) * k i) (2 ^ (n - j)) 1,
            |ArwStacks.ext0 (cube d (2 ^ n))
                  (ArwStacks.pot d (cube d (2 ^ n)) fun y => bitReal (η y)) x
                - MvPolynomial.eval (fun i => (x i : ℝ)) p| ≤ τ * ((2 ^ (n - j) : ℕ) : ℝ) ^ 2

/-- The net of potentials in the supremum norm. -/
def PotentialNet (Ht : Type) [Alphabet Ht] : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ r0 : ℕ, 1 ≤ r0 ∧
    ∀ r N : ℕ, r0 ≤ r → r ≤ N → ∀ z : Site d,
      ∃ Xi : Finset (ArwDensity.shift d z (cube d N) → Ht),
        Real.log (Xi.card : ℝ) ≤ C * ((N : ℝ) / r) ^ d ∧
        ∀ η : ArwDensity.shift d z (cube d N) → Ht, ∃ ξ ∈ Xi, ∀ x,
          |ArwStacks.pot d (ArwDensity.shift d z (cube d N))
            (fun y => bitReal (η y) - bitReal (ξ y)) x| ≤ ε * (r : ℝ) ^ 2

/-- The two statements together. -/
def SC1 : Prop :=
  ∀ (Ht : Type) [Alphabet Ht], 1 ≤ topHgt Ht → GoodScale Ht ∧ PotentialNet Ht

end HeightStacks
