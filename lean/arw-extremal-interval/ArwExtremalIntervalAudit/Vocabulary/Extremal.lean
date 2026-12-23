/-
The definitions of this library that the statements of the challenge use, restated under their library names. The code
is copied from `ExtremalInterval/Statements.lean`, and the comparator rejects the solution if a definition used by a
statement differs. Line numbers are those of `supplementary/stationary-state/extremal-interval.tex`.
-/
import ArwExtremalIntervalAudit.Vocabulary.Density

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace ArwExtremal

open ArwDensity ArwMonotonicity

/-! ### Common stacks (l.44-52) -/

/-- The instruction stack of every site of `ℤ`. -/
abbrev Instrs := Site 1 → ℕ → Instr 1

/-- Independent instructions: sleep with probability `lam / (1 + lam)`, else a uniform neighbour. -/
noncomputable def instrMeasure (lam : ℝ) : Measure Instrs :=
  Measure.infinitePi fun _ : Site 1 => Measure.infinitePi fun _ : ℕ => instrLaw 1 lam

/-- The site of `ℤ` with coordinate `i`. -/
def site (i : ℤ) : Site 1 := fun _ => i

/-! ### Inputs, visits, `X_n` and `Y_n` (l.53-68)

The interval `[1, n]` of the text is `cube 1 n`, the coordinates `0, ..., n - 1`. An input is a
function `z` which vanishes off the interval. It is run on the stacks `I` from their tops; particles
on sites outside the interval are never toppled, which is the killing of the text. -/

/-- The input puts particles on sites of `V` only. -/
def Supported (V : Finset (Site 1)) (z : Site 1 → ℕ) : Prop := ∀ x, x ∉ V → z x = 0

/-- The number of particles of the input. -/
def mass (V : Finset (Site 1)) (z : Site 1 → ℕ) : ℕ := ∑ x ∈ V, z x

/-- `x` has an active particle at some time of some legal run in `V`: an initial particle (the empty
run) or an arrival. -/
def Visits (V : Finset (Site 1)) (I : Instrs) (z : Site 1 → ℕ) (x : Site 1) : Prop :=
  ∃ l : List (Site 1), Legal 1 V (z, I) l ∧ 0 < actives ((runList 1 (z, I) l).1 x)

/-- Every site of `V` is visited. -/
def Covers (V : Finset (Site 1)) (I : Instrs) (z : Site 1 → ℕ) : Prop := ∀ x ∈ V, Visits V I z x

/-- `X_n`: the least mass of an input which visits every site. The set is never empty (one particle
on every site), so the infimum is attained. -/
noncomputable def Xn (n : ℕ) (I : Instrs) : ℕ :=
  sInf {k | ∃ z, Supported (cube 1 n) z ∧ mass (cube 1 n) z = k ∧ Covers (cube 1 n) I z}

/-- Neither endpoint of `[0, n - 1]` is visited. -/
def Avoids (n : ℕ) (I : Instrs) (z : Site 1 → ℕ) : Prop :=
  ¬ Visits (cube 1 n) I z (site 0) ∧ ¬ Visits (cube 1 n) I z (site (n - 1))

/-- `Y_n`: the greatest mass of an input which visits neither endpoint. The empty input qualifies.
In Lean the supremum of an unbounded set of naturals is `0`; almost surely the set is bounded. -/
noncomputable def Yn (n : ℕ) (I : Instrs) : ℕ :=
  sSup {k | ∃ z, Supported (cube 1 n) z ∧ mass (cube 1 n) z = k ∧ Avoids n I z}

/-! ### The density (l.67-68) -/

/-- The density `ρ`. The text defines it through the driven-dissipative chain; the library theorem
`density_of_stationary` says that the stationary densities of that chain tend to `rhoC 1 lam`. -/
noncomputable def rho (lam : ℝ) : ℝ := (rhoC 1 lam : ℝ)

/-! ### The result (l.69-82) -/

/-- `x` and `y` are the almost sure limits of `X_n / n` and `Y_n / n`. -/
def IsLimits (lam x y : ℝ) : Prop :=
  (∀ᵐ I ∂instrMeasure lam, Tendsto (fun n : ℕ => (Xn n I : ℝ) / n) atTop (𝓝 x)) ∧
  (∀ᵐ I ∂instrMeasure lam, Tendsto (fun n : ℕ => (Yn n I : ℝ) / n) atTop (𝓝 y))

/-- The answer "no" to the question whether both limits are the density (l.79-82), for sleep rates at
least `1/2`, with no input from the literature: the two limits exist, the second is `1` and the first
is smaller. So they are not both equal to the density, whatever its value. -/
def AnswerNoAtRateHalf : Prop :=
  ∀ lam : ℝ, 1 / 2 ≤ lam → ∃ x y : ℝ, IsLimits lam x y ∧ x < 1 ∧ y = 1 ∧
    ¬ (x = rho lam ∧ y = rho lam)

end ArwExtremal
