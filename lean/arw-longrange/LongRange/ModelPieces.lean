/-
The statements on the model (line 93 of the text): the counters and one more toppling, and the
comparison at a first excess with its consequences. All of them are deterministic and hold for every
graph of sites, hence for every jump law. A statement of the form `A → B` is the step which proves
`B` from the earlier statement `A`.
-/
import LongRange.Model

open ArwMonotonicity ArwDensity

namespace ArwLongrange

/-- Counters, one more toppling, and the particle balance: an equality for legal lists, an
inequality for arbitrary ones.

Route: induction on the list from the right, `mrun` being a `List.foldl`. The balance: a sleep
attempt keeps `count`, a jump moves one particle, and legality gives that there is one to move.
Without legality a jump from a site with no active particle removes at most one particle there and
still delivers one, so `count` never falls below the balance. -/
def RunPiece : Prop :=
  ∀ (V : Type) [DecidableEq V] (s : MStacks V) (η : Conf V),
    (∀ (l : List V) (z : V), (mrun s η l).2 z = l.count z) ∧
    (∀ (l : List V) (a : V),
      (mrun s η (l ++ [a])).1 = move a (s a (l.count a)) (mrun s η l).1) ∧
    (∀ (θ : V → ℕ∞) (l : List V) (a : V),
      TLegal θ s η (l ++ [a]) ↔
        TLegal θ s η l ∧ θ a ≤ (actives ((mrun s η l).1 a) : ℕ∞)) ∧
    (∀ (θ : V → ℕ∞) (l : List V), (∀ x, 1 ≤ θ x) → TLegal θ s η l → ∀ x,
      ArwMonotonicity.count ((mrun s η l).1 x) + departures s x (l.count x)
        = ArwMonotonicity.count (η x) + arrivals s l x) ∧
    ∀ (l : List V) (x : V),
      ArwMonotonicity.count (η x) + arrivals s l x
        ≤ ArwMonotonicity.count ((mrun s η l).1 x) + departures s x (l.count x)

/-- The comparison at a first excess. A list `l'`, legal or not, which uses every site at least as
often as the legal list `l`, on stacks which deliver at least as much and from a configuration
which is at least as large, has at least as many active particles at every site which the two use
equally often.

Route: by the balance (an equality for `l`, an inequality for `l'`), `count` at `x` after `l'` is at
least that after `l`: departures at `x` are equal and arrivals are not fewer. With at least two particles
all are active. With one particle which is active after `l`, the last move of `x` is a jump, or `x`
was not toppled, so it is active after `l'` too. -/
def ComparisonPiece : Prop :=
  RunPiece →
  ∀ (V : Type) [DecidableEq V] (θ : V → ℕ∞) (s s' : MStacks V) (η η' : Conf V) (l l' : List V),
    (∀ x, 1 ≤ θ x) → (∀ x j, MoveLe (s x j) (s' x j)) →
    (∀ x, confRank (η x) ≤ confRank (η' x)) → TLegal θ s η l → (∀ y, l.count y ≤ l'.count y) →
    ∀ x, l'.count x = l.count x →
      actives ((mrun s η l).1 x) ≤ actives ((mrun s' η' l').1 x)

/-- A legal list of the larger system extends to one which uses every site at least as often as a
given legal list of the smaller one.

Route: induction on `l` from the right. If the last site `a` of `l` is used too rarely, the two
counts at `a` differ by one, and `ComparisonPiece` shows that `a` may be toppled. -/
def ExtendPiece : Prop :=
  RunPiece → ComparisonPiece →
  ∀ (V : Type) [DecidableEq V] (θ θ' : V → ℕ∞) (s s' : MStacks V) (η η' : Conf V) (l l' : List V),
    (∀ x, 1 ≤ θ' x) → (∀ x, θ' x ≤ θ x) → (∀ x j, MoveLe (s x j) (s' x j)) →
    (∀ x, confRank (η x) ≤ confRank (η' x)) → TLegal θ s η l → TLegal θ' s' η' l' →
    ∃ m : List V, TLegal θ' s' η' (l' ++ m) ∧ (∀ x ∈ m, x ∈ l) ∧
      ∀ x, l.count x ≤ (l' ++ m).count x

/-- Least action: a list which leaves stable the sites of the legal list `l` uses every site at
least as often as `l`, also when it is run with more deliveries, a larger configuration or a smaller
threshold.

Route: take the first toppling of `l` which exceeds the count of `l'`, and apply `ComparisonPiece`
to the part of `l` before it. -/
def LeastActionPiece : Prop :=
  RunPiece → ComparisonPiece →
  ∀ (V : Type) [DecidableEq V] (θ θ' : V → ℕ∞) (s s' : MStacks V) (η η' : Conf V) (l l' : List V),
    (∀ x, 1 ≤ θ' x) → (∀ x, θ' x ≤ θ x) → (∀ x j, MoveLe (s x j) (s' x j)) →
    (∀ x, confRank (η x) ≤ confRank (η' x)) → TLegal θ s η l →
    TStable θ' s' η' l' {x | x ∈ l} → ∀ x, l.count x ≤ l'.count x

/-- Order independence: two legal lists which stabilize a set containing their sites use every site
equally often and end in the same configuration.

Route: `LeastActionPiece` twice gives the counts; `ComparisonPiece` twice gives the active
particles, and the balance the particles; the two determine the state. -/
def OrderPiece : Prop :=
  RunPiece → ComparisonPiece → LeastActionPiece →
  ∀ (V : Type) [DecidableEq V] (θ : V → ℕ∞) (s : MStacks V) (η : Conf V) (l l' : List V)
    (S : Set V), (∀ x, 1 ≤ θ x) → TLegal θ s η l → TLegal θ s η l' →
    (∀ x ∈ l, x ∈ S) → (∀ x ∈ l', x ∈ S) → TStable θ s η l S → TStable θ s η l' S →
    (∀ x, l.count x = l'.count x) ∧ (mrun s η l).1 = (mrun s η l').1

/-- Monotonicity of the odometer and of the visited sites, in the configuration, in the deliveries
and in the threshold. The last two parts say how retention marks and killing domains enter; holding
is the threshold itself. A delivery which is postponed and never made is a discarded one; a process
which makes postponed deliveries later is not defined here.

Route: `ExtendPiece` from the empty list. A site used more often than in `l` was active when it was
toppled; for one used equally often apply `ComparisonPiece`. -/
def MonotonePiece : Prop :=
  RunPiece → ComparisonPiece → ExtendPiece →
  ∀ (V : Type) [DecidableEq V],
    (∀ (θ θ' : V → ℕ∞) (s s' : MStacks V) (η η' : Conf V),
      (∀ x, 1 ≤ θ' x) → (∀ x, θ' x ≤ θ x) → (∀ x j, MoveLe (s x j) (s' x j)) →
      (∀ x, confRank (η x) ≤ confRank (η' x)) →
      (∀ x, odometer θ s η x ≤ odometer θ' s' η' x) ∧
        visitedSites θ s η ⊆ visitedSites θ' s' η') ∧
    (∀ (keep keep' : V → ℕ → Bool) (s : MStacks V), (∀ x j, keep x j = true → keep' x j = true) →
      (∀ x j, MoveLe (thin keep s x j) (thin keep' s x j)) ∧
        ∀ x j, MoveLe (thin keep s x j) (s x j)) ∧
    ∀ (W W' : Set V) (θ : V → ℕ∞), W ⊆ W' → ∀ x, inside W' θ x ≤ inside W θ x

/-- A finite set with killing outside is stabilized, when every site of it has infinitely many moves
which leave it (to the sink or to a site outside); the odometer is that of the stabilizing list.

Route: the number of particles in `W` does not increase and drops at every jump which leaves `W`;
in an endless legal run some site of `W` is toppled infinitely often. The last part is
`LeastActionPiece`. -/
def BoxPiece : Prop :=
  RunPiece → ComparisonPiece → LeastActionPiece →
  ∀ (V : Type) [DecidableEq V] (θ : V → ℕ∞) (W : Finset V) (s : MStacks V) (η : Conf V),
    (∀ x, 1 ≤ θ x) →
    (∀ x ∈ W, {j : ℕ | s x j ≠ none ∧ ∀ y ∈ W, s x j ≠ some (some y)}.Infinite) →
    ∃ l : List V, TLegal (inside W θ) s η l ∧ TStable (inside W θ) s η l Set.univ ∧
      ∀ x, odometer (inside W θ) s η x = (l.count x : ℕ∞)

/-- The runs of `Statements.lean` are the runs of `Model.lean` with the threshold `1`.

Route: both are the same `List.foldl`; `useStep` with `some y` is `jump` from `x` to `x + y`. -/
def BridgePiece : Prop :=
  ∀ (d : ℕ) (η : Conf (Site d)) (ins : Site d → ℕ → Step d),
    (∀ l, run η ins l = mrun (ofSteps ins) η l) ∧
    (∀ l, Legal η ins l ↔ TLegal (fun _ => 1) (ofSteps ins) η l) ∧
    (∀ l, jumpCount ins l = ∑ x ∈ l.toFinset, departures (ofSteps ins) x (l.count x)) ∧
    range η ins = (visitedSites (fun _ => 1) (ofSteps ins) η).encard

end ArwLongrange
