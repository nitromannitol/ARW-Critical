/-
Activated random walk in dimension one: the stationary driven odometer on `{1, ..., n}`.

This file has definitions only.

For each `n` the sample space is a product: the first state, the `n` addition sites and the
instructions at all sites. Its law is the product of the three laws, so the independence which the
text asks for is part of the construction. The spaces for different `n` are not coupled; every
statement about them is a statement about laws.

The finite stationary law `wired`, the instructions `Instr` and `instrLaw`, one toppling
`toppleAt` and the count `jumpsOut` are those of the libraries `ArwMonotonicity` and `ArwDensity`;
the interval `seg` is that of the statements on number fluctuations.
-/
import HyperuniformD1.Statements

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

/-- The site of `ℤ^1` with coordinate `i`. -/
def pt (i : ℕ) : Site 1 := fun _ => (i : ℤ)

/-- The interval `{1, ..., n}`. The two sinks `0` and `n + 1` are not in it. -/
def dom (n : ℕ) : Finset (Site 1) := ArwHyper.seg 1 n

/-- One sample: the first state, the addition sites in their order, the instructions. -/
abbrev Sample (n : ℕ) := (dom n → Bool) × (Fin n → dom n) × (Site 1 → ℕ → Instr 1)

/-- The law of the first state: the stationary law `π_n`, that is, the law after one active
particle at every site is stabilized. -/
noncomputable def firstLaw (lam : ℝ) (n : ℕ) : Measure (dom n → Bool) :=
  ∑ y : dom n → Bool, ENNReal.ofReal (wired 1 lam (dom n) y) • Measure.dirac y

/-- `n` independent uniform sites of `{1, ..., n}`. -/
noncomputable def addLaw (n : ℕ) : Measure (Fin n → dom n) :=
  Measure.pi fun _ : Fin n => (n : ℝ≥0∞)⁻¹ • Measure.count

/-- Independent instructions at every site. -/
noncomputable def insLaw (lam : ℝ) : Measure (Site 1 → ℕ → Instr 1) :=
  Measure.infinitePi fun _ : Site 1 => Measure.infinitePi fun _ : ℕ => instrLaw 1 lam

/-- The law of a sample. -/
noncomputable def sampleLaw (lam : ℝ) (n : ℕ) : Measure (Sample n) :=
  (firstLaw lam n).prod ((addLaw n).prod (insLaw lam))

/-! ### The stabilizations

All `n` stabilizations are one run. At each step the leftmost site of `{1, ..., n}` with an active
particle uses its next instruction; when no site has an active particle, the next particle is
added. The order is fixed by the additions, the first state and the instructions used so far, so
the run explores the instruction stacks adaptively and never looks ahead. By the abelian property
the numbers of jumps and the final state do not depend on this choice of order; that property is
not part of the definition. -/

/-- The configuration, the number of instructions used at each site, the number of additions
made. -/
abbrev State := (Site 1 → Option ℕ) × (Site 1 → ℕ) × ℕ

/-- The first state: a sleeper where `ξ` says so, nothing elsewhere. -/
def startState (n : ℕ) (ξ : dom n → Bool) : State :=
  (fun x => if h : x ∈ dom n then ofPattern ξ ⟨x, h⟩ else some 0, fun _ => 0, 0)

/-- The leftmost site of `{1, ..., n}` with an active particle, if there is one. -/
def firstActive (n : ℕ) (η : Site 1 → Option ℕ) : Option (Site 1) :=
  ((List.range n).map fun k => pt (k + 1)).find? fun x => decide (0 < actives (η x))

/-- One step: a toppling; or, if the configuration is stable in `{1, ..., n}`, the next
addition; or nothing, if all `n` particles have been added. -/
def step (n : ℕ) (ω : Sample n) (s : State) : State :=
  match firstActive n s.1 with
  | some x =>
    let t := toppleAt 1 (0, ω.2.2) (s.1, s.2.1) x
    (t.1, t.2, s.2.2)
  | none =>
    if h : s.2.2 < n then
      (Function.update s.1 (ω.2.1 ⟨s.2.2, h⟩) (arrive (s.1 (ω.2.1 ⟨s.2.2, h⟩))), s.2.1,
        s.2.2 + 1)
    else s

/-- The state after `t` steps. -/
def run (n : ℕ) (ω : Sample n) (t : ℕ) : State := (step n ω)^[t] (startState n ω.1)

/-- All particles have been added and the configuration is stable. -/
def Done (n : ℕ) (s : State) : Prop := firstActive n s.1 = none ∧ s.2.2 = n

open Classical in
/-- The state at the end of the `n` stabilizations. If the run never ends the value has no
meaning; that this is a null event is `Terminates`. -/
noncomputable def final (n : ℕ) (ω : Sample n) : State :=
  if h : ∃ t, Done n (run n ω t) then run n ω (Nat.find h) else startState n ω.1

/-- The run ends almost surely. -/
def Terminates : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ n : ℕ, ∀ᵐ ω ∂sampleLaw lam n, ∃ t, Done n (run n ω t)

/-! ### The variables of the model -/

/-- `u_i`: the number of jumps emitted from `i` in all `n` stabilizations. It is `0` outside
`{1, ..., n}`. -/
noncomputable def modelU (n i : ℕ) (ω : Sample n) : ℕ :=
  jumpsOut 1 (0, ω.2.2) (pt i) ((final n ω).2.1 (pt i))

/-- The site of the addition number `r`, counted from `0`; the value `0` for `r ≥ n`. -/
def modelX (n r : ℕ) (ω : Sample n) : ℕ :=
  if h : r < n then ((ω.2.1 ⟨r, h⟩ : Site 1) 0).toNat else 0

/-- The sign of a jump instruction: `1` to the right, `-1` to the left; `0` for sleep. -/
def signOf : Instr 1 → ℤ
  | none => 0
  | some p => if p.2 then 1 else -1

/-- The direction stack at `j`: the sign of the jump instruction number `k` at `j`,
counted from `0`. If there are fewer than `k + 1` jump instructions the value has no meaning;
this is a null event. -/
noncomputable def modelSig (n j k : ℕ) (ω : Sample n) : ℤ :=
  signOf (ω.2.2 (pt j) (Nat.nth (fun t => ω.2.2 (pt j) t ≠ none) k))

/-- `ξ_i`: `1` if the first state has a sleeper at `i`. -/
def modelXi (n i : ℕ) (ω : Sample n) : ℕ :=
  if h : pt i ∈ dom n then (if ω.1 ⟨pt i, h⟩ then 1 else 0) else 0

/-- `η_i`: `1` if the final state has a sleeper at `i`. -/
noncomputable def modelEta (n i : ℕ) (ω : Sample n) : ℕ :=
  if pt i ∈ dom n ∧ (final n ω).1 (pt i) = none then 1 else 0

end ArwInterface
