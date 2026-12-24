/-
The two longer statements of `PartBRest`, each in steps.

`ForwardRealizes`: the finite chain run on the stacks from a general state (`PieceRunStep`,
`PieceRunEnd`), then the law (`PieceRunLaw`).
`MeanLetterJumps`: the mean under the first conditioned law (`PieceLetterF`), then the passage to
the second (`PieceLetterG`).

Only definitions. Every premise of a step is one of its hypotheses.
-/
import ArwStacks.Statements
import ArwStacks.ChainRun

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

namespace Rest

universe u v

section Run

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- The state of the finite chain with `t` active particles added on the bits `x`. -/
def initConf {V : Type u} (x : V → Bool) (t : V → ℕ) : Conf V :=
  fun i => if t i = 0 then (if x i then none else some 0) else some (t i + if x i then 1 else 0)

/-- The unread letters and bits after `t` arrivals and no jump. -/
def fwdAt {V : Type u} {A : V → Type v} (t : V → ℕ) (ω : Env A) : Chain.Fwd A :=
  (fun i k => ω.1 i (k + 1), fun i k => ω.2 i (t i + k))

/-- The state after `n` instructions from the addition of `t` to the current bits. -/
noncomputable def runAt (net : Net V A) (t : V → ℕ) (ω : Env A) (n : ℕ) : Conf V :=
  ((Chain.next net)^[n] (initConf (fun i => ω.2 i 0) t, fwdAt t ω)).1

/-- `c` is reached from `ω` by `y` jumps out of the sites, none beyond those of `Z`. The number of
arrivals is `t + arr y`. -/
def InvAt (net : Net V A) (ω : Env A) (t : V → ℕ) (Z : V → ℤ) (c : Conf V × Chain.Fwd A)
    (y : V → ℤ) : Prop :=
  0 ≤ y ∧ y ≤ dL ω.2 Z ∧
  (∀ i (k : ℕ), c.2.1 i k = ω.1 i (y i + k + 1)) ∧
  (∀ i (k : ℕ), c.2.2 i k = ω.2 i (t i + net.arr ω.1 y i + k)) ∧
  ∀ i, (c.1 i = none →
      t i + bit ω.2 0 i + net.arr ω.1 y i - y i = 1 ∧ ω.2 i (t i + net.arr ω.1 y i) = true) ∧
    ∀ k : ℕ, c.1 i = some k →
      (k : ℤ) = t i + bit ω.2 0 i + net.arr ω.1 y i - y i ∧
        (k = 0 → ω.2 i (t i + net.arr ω.1 y i) = false)

/-- Twice the jumps still allowed, plus the number of sites which are not asleep. -/
noncomputable def potAt (ω : Env A) (Z : V → ℤ) (η : Conf V) (y : V → ℤ) : ℤ :=
  2 * ∑ i, (dL ω.2 Z i - y i) + ∑ i, (if η i = none then 0 else 1)

end Run

/-- Step 1: the start, and one instruction at an unstable state. -/
def PieceRunStep : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (A : V → Type v)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (ω : Env A) (t : V → ℕ) (Z : V → ℤ),
    (∀ j, (t j : ℤ) ≤ net.H ω Z j) → 0 ≤ dL ω.2 Z →
    InvAt net ω t Z (initConf (fun i => ω.2 i 0) t, fwdAt t ω) 0 ∧
    ∀ c y, InvAt net ω t Z c y → ¬Stable c.1 →
      ∃ y', InvAt net ω t Z (Chain.next net c) y' ∧
        potAt ω Z (Chain.next net c).1 y' < potAt ω Z c.1 y

/-- The conclusion of step 2: the run ends in the bits at the least solution. -/
def RunEnds : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (A : V → Type v)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (ω : Env A) (t : V → ℕ), ω ∈ net.Gev →
    (∃ z, IsLeast {z | (fun j => (t j : ℤ)) ≤ net.H ω z} z) →
    ∀ᶠ n in atTop, Stable (runAt net t ω n) ∧
      pattern (runAt net t ω n) = fun i => ω.2 i (net.zL ω (fun j => (t j : ℤ)) i)

def AllZeroAtZero : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (A : V → Type v)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A), ZeroAtZero net

def AllFreshFutureIID : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (A : V → Type v)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A), FreshFutureIID net

def AllForwardRealizes : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (A : V → Type v)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)],
    ForwardRealizes (V := V) (A := A)

/-- Step 2: the run stops, in the right pattern. -/
def PieceRunEnd : Prop := PieceRunStep.{u, v} → AllZeroAtZero.{u, v} → RunEnds.{u, v}

/-- Step 3: the law. -/
def PieceRunLaw : Prop := RunEnds.{u, v} → AllFreshFutureIID.{u, v} → AllForwardRealizes.{u, v}

/-- The conclusion of step 4: under the first conditioned law each letter takes its share. -/
def LetterF : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (A : V → Type v)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (ν : Measure (Bits V)), Stationary ν → net.Transient →
    ∀ t : V → ℤ, t ≤ 0 → ∀ (i : V) (a : A i),
      Integrable (fun ω => (count (ω.1 i) {a} (net.ysol ω t i) : ℝ)) (net.lawF ν) ∧
      ∫ ω, (count (ω.1 i) {a} (net.ysol ω t i) : ℝ) ∂net.lawF ν
        = (net.p i a).toReal * ∫ ω, (net.ysol ω t i : ℝ) ∂net.lawF ν

def PieceLetterF : Prop := LetterF.{u, v}

def AllAdditions : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (A : V → Type v)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (ν : Measure (Bits V)),
    AdditionsPreserve net ν ∧ AdditionCocycle net ν ∧ MeanJumpsStationary net ν

def AllMeanLetterJumps : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (A : V → Type v)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)],
    MeanLetterJumps (V := V) (A := A)

/-- Step 5: the passage to the second conditioned law. -/
def PieceLetterG : Prop := LetterF.{u, v} → AllAdditions.{u, v} → AllMeanLetterJumps.{u, v}

end Rest

end ArwStacks
