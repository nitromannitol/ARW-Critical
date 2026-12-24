/-
The parts of `LinkPiece`: what the state of the forest process keeps true, that every move of the
process is a legal toppling, that the process ends, and the assembly. Definitions and statements
only, and the proof that the parts give `LinkPiece`.
-/
import LongRange.ModelPieces
import LongRange.StageBProcess

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ## The trees of a state -/

/-- The sites of the vertices of a tree with numbers below `next`. -/
def treeSites (e : Epoch G) : Finset G :=
  ((Finset.range e.next).filter fun i => Present e.tree i).image fun i => e.root + posOf e.tree i

/-- The finished trees, then the current one. -/
def allTrees (σ : PState G) : List (Epoch G) := σ.done ++ σ.cur.toList

/-- The sites of a list of trees. -/
def sitesOf (l : List (Epoch G)) : Finset G := l.foldr (fun e A => treeSites e ∪ A) ∅

/-- The used sites are the sites of the trees; each tree has an unused root and sees the sites of
the trees before it; each tree is `Good`; a finished tree has reached `numBound`; and the deferred
deliveries are at used sites. -/
def GoodState (H : ℕ) (σ : PState G) : Prop :=
  σ.used = sitesOf (allTrees σ) ∧
    (∀ (l₁ l₂ : List (Epoch G)) (e : Epoch G), allTrees σ = l₁ ++ e :: l₂ →
      e.root ∉ sitesOf l₁ ∧ e.seen = (sitesOf l₁).image (· - e.root)) ∧
    (∀ e ∈ allTrees σ, 2 ≤ e.next ∧ e.next ≤ numBound H (Fintype.card G) ∧
      Good H e.seen e.next e.tree) ∧
    (∀ e ∈ σ.done, e.next = numBound H (Fintype.card G)) ∧
    ∀ y ∈ σ.queue, y ∈ σ.used

/-- The targets not yet delivered: in the current tree a vertex has one for every child which is
present and not yet numbered; in a finished tree there are none and no number is left. -/
def TodoOK (σ : PState G) : Prop :=
  (∀ e, σ.cur = some e →
    (∀ i, e.next ≤ i → e.todo i = []) ∧
    ∀ i < e.next,
      (Present e.tree i →
        (e.todo i).length
            + (({2 * i, 2 * i + 1} : Finset ℕ).filter
                fun c => c < e.next ∧ Present e.tree c).card
          = ((e.tree i).kids : ℕ)) ∧
      (¬ Present e.tree i → e.todo i = [])) ∧
  ∀ e ∈ σ.done, ∀ i, e.todo i = [] ∧ (Present e.tree i → i < e.next)

/-- The targets which the current tree has not delivered. -/
def curTodo (σ : PState G) : List G :=
  σ.cur.elim [] fun e => (List.range e.next).flatMap e.todo

/-- The particles at `y` which were added or have jumped there and are not yet handled. -/
def pending (σ : PState G) (y : G) : ℕ := (σ.waiting ++ σ.queue ++ curTodo σ).count y

/-- Every stack has infinitely many jumps to the sink. -/
def Sinks (s : MStacks G) : Prop := ∀ y i, ∃ j, i ≤ j ∧ s y j = some none

/-! ## The parts -/

/-- **`Good` along the process**, with the used sites and the obstacles. No condition on the
instructions.

Route: induction on `n`, one case for each branch of `step`; a deferred jump changes only the number
of children of the parent, which changes no site and no vertex below `next`. -/
def LinkGoodPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ) (n : ℕ), GoodState H ((step H s)^[n] (start a β))

/-- **Each used site has exactly one new vertex**, and the trees have disjoint sites.

Route: a later tree has no vertex at a used site (second clause of `Good`); within one tree the new
vertex is the first at its site (third clause). -/
def NewVertexPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (σ : PState G),
    GoodState H σ →
      (∀ e ∈ allTrees σ, (0 : G) ∉ e.seen) ∧
      (∀ f : G → ℝ, ∑ x ∈ σ.used, f x
        = ((allTrees σ).map fun e =>
            ∑ i ∈ newV e.next e.tree, f (e.root + posOf e.tree i)).sum) ∧
      ∀ (k l : ℕ) (e e' : Epoch G) (i j : ℕ), (allTrees σ)[k]? = some e →
        (allTrees σ)[l]? = some e' → i < e.next → Present e.tree i → j < e'.next →
        Present e'.tree j → e.root + posOf e.tree i = e'.root + posOf e'.tree j → k = l

/-- The targets not yet delivered, at every time. -/
def LinkTodoBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ) (n : ℕ), 1 ≤ H → TodoOK ((step H s)^[n] (start a β))

/-- **No target is lost.** A deferred jump keeps `next`, so the number is tried again with the next
target of the parent; a tree is closed at `numBound`, where no present number is left.

Route: induction on `n`; at the closing step, the last clause of `GoodFactsPiece`. -/
def LinkTodoPiece : Prop := GoodFactsPiece → LinkGoodPiece → LinkTodoBound

/-- The log is legal in the model and the state of the model is that of the process with the
pending particles. -/
def LinkLegalBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ) (n : ℕ), 1 ≤ H → Sinks s →
      let σ := (step H s)^[n] (start a β)
      TLegal (fun _ => 1) s (initConf β a) σ.log ∧
        (mrun s (initConf β a) σ.log).1 = initConf (pending σ) σ.bit ∧
        σ.used = σ.log.toFinset

/-- **Every move of the process is a legal toppling.** A sleep which is read while another particle
is pending has no effect in the model; that particle is read later.

Route: induction on `n`; one lemma for the run of `visitSite` from a state `initConf β a`, then the
bookkeeping of `pending` in each branch of `step`; at the closing of a tree `LinkTodoBound`. -/
def LinkLegalPiece : Prop := RunPiece → LinkGoodPiece → LinkTodoBound → LinkLegalBound

/-- The process ends. -/
def LinkStopBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ), 1 ≤ H → Sinks s → ∃ n, Done ((step H s)^[n] (start a β))

/-- **The process ends** when every stack has infinitely many jumps to the sink.

Route: the log is legal and each jump to the sink removes a particle (`RunPiece`, balance summed
over the sites), so the log is bounded. Between two visits there are finitely many steps: `next` is
at most `numBound`, a deferred jump shortens a `todo`, and a waiting particle at a used site is
visited at the next step. -/
def LinkStopPiece : Prop := RunPiece → LinkGoodPiece → LinkLegalBound → LinkStopBound

/-- **Almost surely every stack has infinitely many jumps to the sink**, as `p < 1` and
`sOf lam < 1`. -/
def LinkSinksPiece : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), ModelOK d N lam α r p →
    ∀ᵐ ω ∂(torusLaw d N lam α r p), Sinks (torusMoves ω)

/-- **The assembly.** At the end nothing is pending, so the model is stable; least action gives the
odometer, and the visited sites are those in the log. -/
def LinkAsmPiece : Prop :=
  RunPiece → ComparisonPiece → LeastActionPiece → LinkLegalBound → LinkStopBound →
    LinkSinksPiece → LinkBound

/-- The parts give `LinkPiece`. -/
theorem linkPiece_of_parts (hRun : RunPiece) (hCmp : ComparisonPiece) (hLA : LeastActionPiece)
    (hGood : LinkGoodPiece) (hTodo : LinkTodoPiece) (hLegal : LinkLegalPiece)
    (hStop : LinkStopPiece) (hSinks : LinkSinksPiece) (hAsm : LinkAsmPiece) : LinkPiece :=
  fun hFacts =>
    have hL : LinkLegalBound := hLegal hRun hGood (hTodo hFacts hGood)
    hAsm hRun hCmp hLA hL (hStop hRun hGood hL) hSinks

end Forest
end ArwLongrange
