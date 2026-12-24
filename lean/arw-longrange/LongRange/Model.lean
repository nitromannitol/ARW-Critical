/-
Runs of activated random walk with any jump law (line 93 of the text), on the vocabulary of
`ArwDensity`: a move is a sleep, a jump to the sink or a jump to a site, `MStacks V` gives the moves
of every site in order, and `mrun` uses a list of topplings. Added here: a threshold at every site,
which gives holding and killing domains; the marks of retention; the comparison of two stacks and of
two configurations; the particle counts. Definitions only.
-/
import LongRange.Statements
import ArwDensity.MissPieces

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange

variable {V : Type} [DecidableEq V]

/-! ## Thresholds -/

/-- Every site of `l` has at least `θ` active particles when its turn comes. `θ x = 1` is the
ordinary rule, `θ x = 2` holds one active particle at `x` (weak stabilization), `θ x = ⊤` freezes
`x`. -/
def TLegal (θ : V → ℕ∞) (s : MStacks V) (η : Conf V) (l : List V) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), θ l[k] ≤ (actives ((mrun s η (l.take k)).1 l[k]) : ℕ∞)

/-- After `l` no site of `S` may be toppled. -/
def TStable (θ : V → ℕ∞) (s : MStacks V) (η : Conf V) (l : List V) (S : Set V) : Prop :=
  ∀ x ∈ S, (actives ((mrun s η l).1 x) : ℕ∞) < θ x

/-- The odometer at `x`: the supremum of the number of topplings of `x` over the legal lists. -/
noncomputable def odometer (θ : V → ℕ∞) (s : MStacks V) (η : Conf V) (x : V) : ℕ∞ :=
  ⨆ (l : List V) (_ : TLegal θ s η l), (l.count x : ℕ∞)

/-- The sites which hold an active particle at some time. -/
def visitedSites (θ : V → ℕ∞) (s : MStacks V) (η : Conf V) : Set V :=
  {x | ∃ l, TLegal θ s η l ∧ 0 < actives ((mrun s η l).1 x)}

/-- The killing domain `W`: the threshold `θ` in `W`, and no toppling outside. A particle which
leaves `W` stays where it lands. -/
noncomputable def inside (W : Set V) (θ : V → ℕ∞) : V → ℕ∞ :=
  open Classical in fun x => if x ∈ W then θ x else ⊤

/-- Weak stabilization at `S`: one active particle is held at every site of `S`. -/
noncomputable def held (S : Set V) : V → ℕ∞ :=
  open Classical in fun x => if x ∈ S then 2 else 1

/-! ## Retention and comparison -/

/-- Keep move `j` of `x` where `keep x j`; elsewhere a jump is discarded, that is, goes to the sink.
It still counts as a departure. A sleep stays. -/
def thin (keep : V → ℕ → Bool) (s : MStacks V) : MStacks V :=
  fun x j => if keep x j then s x j else (s x j).map fun _ => none

/-- The law of independent retention marks, each kept with probability `p`. -/
noncomputable def keepLaw (V : Type) (p : ℝ) : Measure (V → ℕ → Bool) :=
  Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => coin p

/-- `a` delivers no more than `b`: the same move, or a discarded jump in place of a jump. -/
def MoveLe (a b : Move V) : Prop := a = b ∨ (a = some none ∧ b ≠ none)

/-- The order of the states of a site: empty, sleeper, one active particle, two, and so on. -/
def confRank : Option ℕ → ℕ
  | none => 1
  | some 0 => 0
  | some (k + 1) => k + 2

/-! ## Particle counts -/

/-- The number of jumps among the first `n` moves of `x`. -/
def departures (s : MStacks V) (x : V) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => s x j ≠ none).card

/-- The number of particles delivered to `x` by the topplings `l`. -/
def arrivals (s : MStacks V) (l : List V) (x : V) : ℕ :=
  ∑ y ∈ l.toFinset, ((Finset.range (l.count y)).filter fun j => s y j = some (some x)).card

/-! ## Steps on a group -/

/-- The moves given by step instructions: `some y` at `x` is a jump from `x` to `x + y`. With
`G = Site d` the instructions are those of `Env d`. -/
def ofSteps {G : Type} [AddCommGroup G] (ins : G → ℕ → Option G) : MStacks G :=
  fun x j => (ins x j).map fun y => some (x + y)

end ArwLongrange
