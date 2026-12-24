import HyperuniformD1.FirstBound.Statements
import HyperuniformD1.Balanced.Statements
import HyperuniformD1.Balanced.Scales

/-!
Activated random walk with a wired boundary: the infinite-volume limit in every dimension and the
fluctuations of the number of sleepers in dimension one.

Definitions and statements. The finite law `wired` and its monotonicity are those of the library
`ArwMonotonicity`, the limit `IsWiredLimit` and the density `dens` those of `ArwDensity`.
-/

open Filter MeasureTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology

namespace ArwHyper.Wired

/-! ## Theorems 1.1 and 1.2 -/

/-- A sequence of finite sets exhausts `ℤ^d`: every site is in all but finitely many of them.
Increasing sequences with union `ℤ^d` have this property; monotonicity is not asked. -/
def Exhausts {d : ℕ} (V : ℕ → Finset (Site d)) : Prop := ∀ x : Site d, ∀ᶠ k in atTop, x ∈ V k

/-- The laws `π_{V k}` converge to `μ` on every pattern of every finite set of sites. -/
def LocalLimitAlong (d : ℕ) (lam : ℝ) (V : ℕ → Finset (Site d)) (μ : Measure (Site d → Bool)) :
    Prop :=
  ∀ (W : Finset (Site d)) (σ : W → Bool),
    Tendsto (fun k => cylP d (V k) W (wired d lam (V k)) σ) atTop
      (𝓝 (μ.real {ω | ∀ w : W, ω w = σ w}))

/--
Theorem 1.2. One translation-invariant probability measure is the local limit along every
exhaustion, and no other probability measure is the limit along any exhaustion. It is the limit
`IsWiredLimit` that the statements in dimension one speak about.
-/
def LimitTheorem : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam →
    ∃ μ : Measure (Site d → Bool), IsProbabilityMeasure μ ∧
      (∀ z : Site d, μ.map (fun ω y => ω (y + z)) = μ) ∧ IsWiredLimit d lam μ ∧
      (∀ V : ℕ → Finset (Site d), Exhausts V → LocalLimitAlong d lam V μ) ∧
      ∀ ν : Measure (Site d → Bool), IsProbabilityMeasure ν →
        ∀ V : ℕ → Finset (Site d), Exhausts V → LocalLimitAlong d lam V ν → ν = μ

/--
Theorem 1.1, with `ρ = μ (η_0 = 1)`. The interval `{x, ..., x + n - 1}` is `seg x n`; `V` is any
finite set that contains it. One constant serves the tail and the variance.
-/
def FluctTheorem : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ β c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
    ∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ →
      (∀ (V : Finset (Site 1)) (x : ℤ) (n : ℕ), 1 ≤ n → seg x n ⊆ V →
        (∀ t : ℝ, 1 ≤ t →
          tailV lam V (seg x n) (dens 1 μ * n) (t * (n : ℝ) ^ β) ≤ C * Real.exp (-(c * t))) ∧
        varV lam V (seg x n) ≤ C * (n : ℝ) ^ (2 * β)) ∧
      ∀ (x : ℤ) (n : ℕ), 1 ≤ n →
        (∀ t : ℝ, 1 ≤ t →
          tailZ μ (seg x n) (dens 1 μ * n) (t * (n : ℝ) ^ β) ≤ C * Real.exp (-(c * t))) ∧
        varZ μ (seg x n) ≤ C * (n : ℝ) ^ (2 * β)

/-! ## The theorems of the sections, for every finite domain -/

/--
The critical theorem, part 2: a bound at one exponent below one half gives the tail at every larger
one, on every finite domain and in the limit, and the variance in the limit.
-/
def CritTwoAll : Prop :=
  ∀ lam β β' : ℝ, 0 < lam → β < 1 / 2 → HasBound lam β → max β 0 < β' → β' < 1 / 2 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ TailAt lam β' c C ∧
      ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ →
        ∀ (x : ℤ) (n : ℕ), 1 ≤ n → varZ μ (seg x n) ≤ K * (n : ℝ) ^ (2 * β')

/-- For every sleep rate some exponent below one half bounds the error norms. -/
def SmallBound : Prop := ∀ lam : ℝ, 0 < lam → ∃ β : ℝ, β < 1 / 2 ∧ HasBound lam β

/-! ## The steps -/

/-- Two limits of the wired laws agree, because they agree on every cylinder. -/
def UniqueStmt : Prop :=
  ∀ (d : ℕ) (lam : ℝ) (μ ν : Measure (Site d → Bool)),
    IsWiredLimit d lam μ → IsWiredLimit d lam ν → μ = ν

/-- Theorem 1.2 from the limit along all finite sets. -/
def LimitStmt : Prop := WiredLimit → LimitTheorem

/-- On the interval itself, before the passage to larger domains. -/
def CritTwoLine : Prop :=
  ∀ lam β β' : ℝ, 0 < lam → β < 1 / 2 → HasBound lam β → max β 0 < β' → β' < 1 / 2 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
      tailV lam (seg 1 n) (seg 1 n) ((rhoC 1 lam : ℝ) * n) (t * (n : ℝ) ^ β')
        ≤ C * Real.exp (-(c * t))

def CritTwoLineStmt : Prop := ZeroCount → NeedReturn → CritTwoLine

/--
The restriction to a finite domain, for the count: the event that the count is large is increasing,
so the limit dominates; the event that it is small is decreasing, so the law on the interval itself
dominates. The threshold `a` may be any real number.
-/
def AllDomains : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ →
    ∀ (V : Finset (Site 1)) (x : ℤ) (n : ℕ), seg x n ⊆ V → ∀ m a : ℝ,
      tailV lam V (seg x n) m a
        ≤ tailZ μ (seg x n) m a + tailV lam (seg 1 n) (seg 1 n) m a

/-- The variance from the tail, under every law and at every exponent. -/
def VarStmt : Prop :=
  ∀ lam β c C : ℝ, 0 < lam → 0 < c → 0 < C → TailAt lam β c C → ∃ K : ℝ, 0 < K ∧
    (∀ (V : Finset (Site 1)) (x : ℤ) (n : ℕ), 1 ≤ n → seg x n ⊆ V →
      varV lam V (seg x n) ≤ K * (n : ℝ) ^ (2 * β)) ∧
    ∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ → ∀ (x : ℤ) (n : ℕ), 1 ≤ n →
      varZ μ (seg x n) ≤ K * (n : ℝ) ^ (2 * β)

end ArwHyper.Wired
