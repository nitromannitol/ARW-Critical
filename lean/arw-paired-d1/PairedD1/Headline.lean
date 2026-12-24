/-
The one-dimensional stochastic sandpile: fluctuations of the number of particles under the
stationary law of the driven chain. The theorems of `paired.tex` other than `th:q`. Line numbers "l." are those of `paired.tex`.

* `π_n` is not a chosen measure: every statement speaks about every stationary law `p` of the driven
  chain on `{1, ..., n}`, and `PileChain` says that there is exactly one.
* `ρ` is `ArwPoint.rhoCS 1`, the supremum of the Poisson means at which the odometer of `ℤ` is finite
  at the origin. That this is fixation of the system in continuous time is not formalised, and
  `0 < ρ < 1`, which the text cites, is not claimed.
-/
import PairedD1.Common.Main
import ArwPoint.PointStatements
import Thermodynamic.Sandpile.Statements

open ArwMonotonicity ArwDensity ArwPoint ArwThermodynamic.Sandpile
open scoped Classical

namespace ArwPaired

/-- The probability under `p` that the count in `I` differs from `m` by more than `a`. -/
noncomputable def tailP (n : ℕ) (p : (ArwHyper.seg 1 n → Bool) → ℝ) (I : Finset (Site 1))
    (m a : ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.filter
    (fun y : ArwHyper.seg 1 n → Bool => a < |(ArwHyper.countIn (ArwHyper.seg 1 n) I y : ℝ) - m|), p y

/-- The mean of the count in `I`. -/
noncomputable def meanP (n : ℕ) (p : (ArwHyper.seg 1 n → Bool) → ℝ) (I : Finset (Site 1)) : ℝ :=
  ∑ y, p y * ArwHyper.countIn (ArwHyper.seg 1 n) I y

/-- The variance of the count in `I`. -/
noncomputable def varP (n : ℕ) (p : (ArwHyper.seg 1 n → Bool) → ℝ) (I : Finset (Site 1)) : ℝ :=
  ∑ y, p y * ((ArwHyper.countIn (ArwHyper.seg 1 n) I y : ℝ) - meanP n p I) ^ 2

/-- The pattern on the sites `x, ..., x + m - 1`. A site outside `{1, ..., n}` is read as empty; the
statements only use intervals inside. -/
noncomputable def window (n : ℕ) (x : ℤ) (m : ℕ) (y : ArwHyper.seg 1 n → Bool) : Fin m → Bool :=
  fun i => if h : (fun _ => x + (i.1 : ℤ)) ∈ ArwHyper.seg 1 n then y ⟨_, h⟩ else false

/-- The probability under `p` of an event on the pattern of `x, ..., x + m - 1`. -/
noncomputable def probP (n : ℕ) (p : (ArwHyper.seg 1 n → Bool) → ℝ) (x : ℤ) (m : ℕ)
    (E : Set (Fin m → Bool)) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : ArwHyper.seg 1 n → Bool => window n x m y ∈ E), p y

/-- Line 73: the driven chain has exactly one stationary law. -/
def PileChain : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃! p : (ArwHyper.seg 1 n → Bool) → ℝ, IsStationary p

/-- `th:full`, lines 79-84. -/
def FullTheorem : Prop :=
  ∃ β c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ p : (ArwHyper.seg 1 n → Bool) → ℝ, IsStationary p → ∀ t : ℝ, 1 ≤ t →
      tailP n p (ArwHyper.seg 1 n) ((rhoCS 1 : ℝ) * n) (t * (n : ℝ) ^ β) ≤ C * Real.exp (-(c * t))

/-- `t:dens`, lines 270-272. -/
def DensTheorem : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ p : (ArwHyper.seg 1 n → Bool) → ℝ, IsStationary p →
      tailP n p (ArwHyper.seg 1 n) ((rhoCS 1 : ℝ) * n) (δ * n) ≤ C * Real.exp (-(c * n))

/-- `co:poly`, lines 1791-1796: an interval whose distance from the nearer endpoint is at most a
power of its length. -/
def PolyTheorem : Prop :=
  ∀ K : ℝ, ∃ β c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
    ∀ (n m : ℕ) (x : ℤ), 1 ≤ m → 1 ≤ x → x + m ≤ n + 1 →
      min ((x : ℝ) - 1) ((n : ℝ) + 1 - (x + m)) ≤ (m : ℝ) ^ K →
      ∀ p : (ArwHyper.seg 1 n → Bool) → ℝ, IsStationary p → ∀ t : ℝ, 1 ≤ t →
        tailP n p (ArwHyper.seg x m) ((rhoCS 1 : ℝ) * m) (t * (m : ℝ) ^ β)
          ≤ C * Real.exp (-(c * t))

/-- `th:unif`, first display: every event on an interval, against the interval on its own. -/
def UnifTheorem : Prop :=
  ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
    ∀ (n m : ℕ) (x : ℤ), 1 ≤ m → 1 ≤ x → x + m ≤ n + 1 →
      ∀ (p : (ArwHyper.seg 1 n → Bool) → ℝ) (q : (ArwHyper.seg 1 m → Bool) → ℝ),
        IsStationary p → IsStationary q → ∀ E : Set (Fin m → Bool),
          probP n p x m E ≤ C * m * probP m q 1 m E ^ α

/-- `th:unif`, second display: every interval, with constants that do not depend on its place. -/
def EveryInterval : Prop :=
  ∃ β c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
    ∀ (n m : ℕ) (x : ℤ), 1 ≤ m → 1 ≤ x → x + m ≤ n + 1 →
      ∀ p : (ArwHyper.seg 1 n → Bool) → ℝ, IsStationary p →
        (∀ t : ℝ, 1 ≤ t → tailP n p (ArwHyper.seg x m) ((rhoCS 1 : ℝ) * m) (t * (m : ℝ) ^ β)
          ≤ C * Real.exp (-(c * t))) ∧
        varP n p (ArwHyper.seg x m) ≤ C * (m : ℝ) ^ (2 * β)

end ArwPaired
