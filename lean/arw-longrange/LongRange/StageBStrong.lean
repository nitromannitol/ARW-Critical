/-
The parts of `StrongLinkPiece`: the torus model and the tree for one seed. Definitions and
statements; the only proof shows that the parts give `StrongLinkPiece`.

The forest with a lookback `H` is the tree with the full history only as far as depth `H`. So the
depths up to `H` are counted in the forest with the lookback `H`, and `H` tends to infinity under the
integral. No limit of laws is used: on each realisation with fewer than `H` jumps nothing is
deferred, the forest is one tree, and it is the whole cluster.
-/
import LongRange.StageBLink
import LongRange.StageBIdent

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

/-! ## Words -/

/-- The kept jumps made by the topplings `l`. -/
def keptOf {V : Type} [Fintype V] [DecidableEq V] (s : MStacks V) (l : List V) : ℕ :=
  ∑ y : V, arrivals s l y

/-- The vertices of a tree of the forest which are there, below its next number. -/
def presentNow {G : Type} [AddCommGroup G] (e : Epoch G) : Finset ℕ :=
  (Finset.range e.next).filter fun i => Present e.tree i

/-- The kept jumps of the whole stabilization. -/
noncomputable def torusKept {d N : ℕ} [NeZero N] (β : Torus d N → ℕ) (ω : TorusEnv d N) : ℕ :=
  ∑ x : Torus d N,
    ((Finset.range (odometer (fun _ => 1) (torusMoves ω) (initConf β ω.1) x).toNat).filter
      fun j => ∃ y, torusMoves ω x j = some (some y)).card

/-! ## The parts -/

/-- **Up to depth `H` the forest with the lookback `H` and no obstacle is the tree with the full
history.** The first clause says that a tree which pays nothing and gains nothing has mean `0`.

Route: a number below `2 ^ (H + 1)` is never deferred, and `lastBitBack H` reads all earlier numbers
there, as `lastBitBack m` does at depth `m ≤ H`; a later number changes neither presence nor the
flag of a vertex of depth at most `H` (`dropKid` lowers the count of a vertex of depth at least `H`),
and the weights of one number add up to `1`. -/
def DepthTreeBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (P : G → ℝ) (s r p : ℝ),
    ∑ x, P x = 1 →
      (∀ (H : ℕ) (E : Finset G),
        treeMean P s r p H E (fun _ _ _ => 0) (fun _ => 0) = 0) ∧
      (∀ H : ℕ, 1 ≤ H →
        treeMean P s r p H ∅ (fun _ _ _ => 0)
            (fun T => (((Finset.range (2 ^ (H + 1))).filter (Present T)).card : ℝ))
          = ∑ m ∈ Finset.range (H + 1), depthMean P s r p m m ∧
        treeMean P s r p H ∅ (fun _ _ _ => 0)
            (fun T => (((Finset.range (2 ^ (H + 1))).filter
              fun i => Present T i ∧ (T i).new = true).card : ℝ))
          = ∑ m ∈ Finset.range (H + 1), newDepthMean P s r p m m) ∧
      ((∀ x, 0 ≤ P x) → s ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
        p ∈ Set.Icc (0 : ℝ) 1 →
        ∀ m, 0 ≤ depthMean P s r p m m ∧ 0 ≤ newDepthMean P s r p m m)

/-- **What one visit adds**: its targets are the kept jumps of the instructions which it reads, and
there are at most two. -/
def VisitCountBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (s : MStacks G) (σ : PState G) (y : G),
    keptOf s (visitSite s σ y).1.log = keptOf s σ.log + (visitSite s σ y).2.2.length ∧
      (visitSite s σ y).2.2.length ≤ 2

/-- **The first tree and the number of kept jumps**, for one added particle. Each of its vertices but
the root was reached by its own kept jump. While at most `H` jumps are made no number is deep enough
to be deferred: there is one tree, nothing waits, and each kept jump is a vertex or an undelivered
target. -/
def FirstCountBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G) (a : G → Bool),
    1 ≤ H → ∀ (n : ℕ) (e : Epoch G) (l : List (Epoch G)),
      let σ := (step H s)^[n] (start a (Pi.single 0 1))
      allTrees σ = e :: l →
        (presentNow e).card ≤ 1 + keptOf s σ.log ∧
          (keptOf s σ.log ≤ H →
            l = [] ∧ σ.queue = [] ∧ σ.waiting = [] ∧
              (presentNow e).card + (curTodo σ).length = 1 + keptOf s σ.log ∧
              ∀ i ∈ presentNow e, i < 2 ^ (keptOf s σ.log + 1))

/-- Route: induction on `n`. A present number below `next` was accepted, by `LinkTodoBound`, and a
number which is tried has depth at most the number of kept jumps, one for each edge of its path, the
last one undelivered. So while `keptOf ≤ H` it is below `2 ^ (H + 1)`, where `max 1 (m / 2 ^ H) = 1`
and nothing is `Blocked`. At the closing of a tree no `todo` is left, by `GoodFactsPiece`. -/
def FirstCountPiece : Prop :=
  GoodFactsPiece → LinkGoodPiece → LinkTodoBound → VisitCountBound → FirstCountBound

/-- **Whether a site is toppled more than `j` times does not depend on its instruction `j`.** -/
def KeptReadBound : Prop :=
  ∀ (V : Type) [DecidableEq V] (η : Conf V) (s s' : MStacks V) (x : V) (j : ℕ),
    (∀ y i, ¬(y = x ∧ i = j) → s y i = s' y i) →
      ((j : ℕ∞) < odometer (fun _ => 1) s η x ↔ (j : ℕ∞) < odometer (fun _ => 1) s' η x)

/-- Route: from a legal list which topples `x` more than `j` times take the part before the toppling
number `j + 1` of `x`. It reads at `x` only instructions below `j`, so it is legal for `s'` and
leaves `x` active there too; then `x` may be toppled. -/
def KeptReadPiece : Prop := RunPiece → KeptReadBound

/-- **`E kept = p E J`**, both finite. -/
def KeepMeanBound : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), ModelOK d N lam α r p → ∀ β : Torus d N → ℕ,
    Integrable (fun ω => (torusJumps β ω : ℝ)) (torusLaw d N lam α r p) ∧
      Integrable (fun ω => (torusKept β ω : ℝ)) (torusLaw d N lam α r p) ∧
      ∫ ω, (torusKept β ω : ℝ) ∂(torusLaw d N lam α r p)
        = p * ∫ ω, (torusJumps β ω : ℝ) ∂(torusLaw d N lam α r p)

/-- Route: the event "`x` is toppled more than `j` times and instruction `j` at `x` is not a sleep"
does not depend on the mark `(x, j)` (`KeptReadBound` on the thinned stacks), so the mark is
independent of it. Sum over `x` and `j < n`. The discarded jumps are at most the particles,
`∑ β + N ^ d` (`RunPiece`, balance on the log of the process with `H = 1`, which is legal and gives
the odometer). So `(1 - p) E J_n` is bounded, `J_n` counting the first `n` instructions of each site;
then `n → ∞`. -/
def KeepMeanPiece : Prop :=
  RunPiece → TorusLawPiece → ArwLongrange.MeasurablePiece → KeptReadBound → LinkBound →
    LinkLegalBound → LinkSinksPiece → KeepMeanBound

/-- **The assembly.** For each `H ≥ 1`, almost surely the process ends and the first tree is the only
one with `seen = ∅` (`LinkGoodPiece`). So `MarkovPiece`, applied to the functions which vanish for
`seen ≠ ∅`, and `DepthTreeBound` give the sum over the depths `m ≤ H` as the mean number of vertices,
or of new vertices, of depth at most `H` in the first tree. It is at most `1 + torusKept`
(`FirstCountBound`), at most `N ^ d` for the new ones (`NewVertexPiece`), and once `H` exceeds
`torusJumps` it equals `1 + torusKept`, resp. the number of used sites, which are the visited sites.
Dominated convergence (`KeepMeanBound`), and the terms are nonnegative. -/
def StrongAsmPiece : Prop :=
  TorusLawPiece → ArwLongrange.MeasurablePiece → LinkBound → MarkovPiece → MeasurablePiece →
    LinkGoodPiece → NewVertexPiece → DepthTreeBound → FirstCountBound → KeepMeanBound →
    StrongLinkPiece

/-- The parts give `StrongLinkPiece`. -/
theorem strongLinkPiece_of_parts (hFacts : GoodFactsPiece) (hRun : RunPiece)
    (hTorus : TorusLawPiece) (hModel : ArwLongrange.MeasurablePiece) (hLink : LinkBound)
    (hMarkov : MarkovPiece) (hMeas : MeasurablePiece) (hGood : LinkGoodPiece)
    (hNew : NewVertexPiece) (hTodo : LinkTodoBound) (hLegal : LinkLegalBound)
    (hSinks : LinkSinksPiece) (hDepth : DepthTreeBound) (hVisit : VisitCountBound)
    (hFirst : FirstCountPiece) (hRead : KeptReadPiece) (hKeep : KeepMeanPiece)
    (hAsm : StrongAsmPiece) : StrongLinkPiece :=
  hAsm hTorus hModel hLink hMarkov hMeas hGood hNew hDepth (hFirst hFacts hGood hTodo hVisit)
    (hKeep hRun hTorus hModel (hRead hRun) hLink hLegal hSinks)

end Forest
end ArwLongrange
