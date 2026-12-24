/-
The theorem in one place: both halves, and the expansion of the survival threshold with the
coefficients of the expansion of `r_h`.

Module `HighDimSeeded.Lower.Main`.
-/
import HighDimSeeded.Lower.SeededClosed

open ArwThreshold

namespace ArwHighDim.Seeded.Lower

/-- `t:main` (o.58-66). One sequence `c`, which depends on `lam` alone, gives the expansion of `r_h`
to order `q` for every lookback depth `h ≥ 2q`, and the expansion of `ρ_⋆` to every order; and `ρ_⋆`
is within `C D^{-q}` of `r_h`. In this sense the expansion of `ρ_⋆` agrees with that of `r_h`.
Both are asymptotic expansions along `τ = 1/(2d)`; that `r_h` is analytic is not claimed. -/
def SameExpansionStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c : ℕ → ℝ, c 0 = sOf lam ∧ c 1 = sOf lam * uOf lam ∧
    c 2 = sOf lam * uOf lam * (2 + uOf lam - 2 * sOf lam * uOf lam) ∧
    (∀ q h : ℕ, 1 ≤ q → 4 ≤ h → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rh d lam h - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j| ≤ C * tauOf d ^ (q + 1)) ∧
    (∀ q h : ℕ, 4 ≤ q → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rhoStar d lam - rh d lam h| ≤ C * tauOf d ^ q) ∧
    ∀ q : ℕ, ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rhoStar d lam - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j| ≤ C * tauOf d ^ (q + 1)

theorem sameExpansion_holds : SameExpansionStatement := by
  intro lam hlam
  obtain ⟨c, h0, h1, h2, hc⟩ := upper_holds.1 lam hlam
  exact ⟨c, h0, h1, h2, hc, seeded_holds.1 lam hlam, expansion_of_rh seeded_holds.1 hlam hc⟩

/-- The main theorems of the texts (o.58-86, p.71-81, g.84-92): the susceptibility bound and the
lower bound, the results at the true threshold, and the common expansion. -/
theorem main_holds : LowerStatement ∧ SeededStatement ∧ SameExpansionStatement :=
  ⟨lower_holds, seeded_holds, sameExpansion_holds⟩

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.sameExpansion_holds
#print axioms ArwHighDim.Seeded.Lower.main_holds
