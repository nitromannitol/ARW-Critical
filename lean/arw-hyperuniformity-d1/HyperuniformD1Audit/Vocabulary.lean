import Mathlib

/-!
The definitions of the challenge: activated random walk on an interval of `ℤ` with one active
particle at every site, and limits of the final pattern as the interval grows. Only Mathlib is
used.
-/

open Filter MeasureTheory
open scoped Topology

namespace HyperuniformD1Audit

/-- State on an interval of `n` sites: at a site, `some k` is `k` active particles (`some 0` is an
empty site) and `none` is one sleeping particle. -/
abbrev Conf (n : ℕ) := Fin n → Option ℕ

/-- Number of active particles. -/
def actives (o : Option ℕ) : ℕ := o.getD 0

/-- One more particle arrives at a site; it wakes a sleeping particle. -/
def arrive : Option ℕ → Option ℕ
  | none => some 2
  | some k => some (k + 1)

/-- A sleep attempt succeeds only for a particle which is alone. -/
def sleepTry (o : Option ℕ) : Option ℕ := if o = some 1 then none else o

/-- One active particle leaves site `i` and arrives at position `j`. It is lost if `j` is not a
site of the interval. -/
def move {n : ℕ} (η : Conf n) (i : Fin n) (j : ℤ) : Conf n :=
  fun k =>
    if (k : ℤ) = j then arrive (Function.update η i (some (actives (η i) - 1)) k)
    else Function.update η i (some (actives (η i) - 1)) k

/-- One step of the jump chain, acting on functions of the state. Each active particle rings at
rate `1 + lam`; it then tries to sleep with probability `lam / (1 + lam)` and otherwise jumps to
the left or to the right. A state without active particles does not change. -/
noncomputable def step {n : ℕ} (lam : ℝ) (f : Conf n → ℝ) (η : Conf n) : ℝ :=
  if ∀ i, actives (η i) = 0 then f η else
    ∑ i, (actives (η i) : ℝ) / (∑ k, (actives (η k) : ℝ)) *
      (lam / (1 + lam) * f (Function.update η i (sleepTry (η i)))
        + 1 / (1 + lam) * ((f (move η i ((i : ℤ) - 1)) + f (move η i ((i : ℤ) + 1))) / 2))

/-- The probability that, from one active particle at every site, the chain ends with sleeping
particles exactly where `y` is `true`. -/
noncomputable def law (lam : ℝ) (n : ℕ) (y : Fin n → Bool) : ℝ :=
  ⨆ t : ℕ, (step lam)^[t]
    (fun η => if ∀ i, η i = (if y i then none else some 0) then 1 else 0) (fun _ => some 1)

/-- The probability, on the interval `{-N, ..., N}`, that the pattern read at
`x, x + 1, ..., x + k - 1` is `σ`. The site number `j` of the interval is `j - N`. -/
noncomputable def windowProb (lam : ℝ) (N : ℕ) (x : ℤ) {k : ℕ} (σ : Fin k → Bool) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin (2 * N + 1) → Bool =>
      ∀ (i : Fin k) (j : Fin (2 * N + 1)), (j : ℤ) - N = x + i → y j = σ i),
    law lam (2 * N + 1) y

/-- `μ` is the limit of the final patterns on the intervals `{-N, ..., N}`: every finite window
has the limiting probability. -/
def IsWiredLimit (lam : ℝ) (μ : Measure (ℤ → Bool)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (x : ℤ) (k : ℕ) (σ : Fin k → Bool),
    Tendsto (fun N : ℕ => windowProb lam N x σ) atTop
      (𝓝 (μ.real {ω | ∀ i : Fin k, ω (x + i) = σ i}))

/-- The number of particles of the pattern `ω` in `{1, ..., n}`. -/
def count (n : ℕ) (ω : ℤ → Bool) : ℝ :=
  ((Finset.Icc (1 : ℤ) n).filter fun z => ω z = true).card

end HyperuniformD1Audit
