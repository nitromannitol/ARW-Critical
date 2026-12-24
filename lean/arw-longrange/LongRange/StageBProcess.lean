/-
The forest on the torus as a function of the instructions, and the three statements which link it
to the model and to the trees among obstacles. Definitions and statements only.

The process handles one thing at a time: the next number of the current tree; if there is no tree,
the next deferred delivery, which is stabilized on the used sites; if there is none, the next
waiting arrival, which starts a tree if its site is unused. A particle which has jumped and is not
yet handled is not counted at its site, so that every move of the process is a legal toppling of the
model, and at the end all particles have been counted.
-/
import LongRange.StageBFaces
import LongRange.StageBForest

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ## One visit -/

open Classical in
/-- The number of sleeps at `y` from instruction `i` to the next jump (`0` if there is none). -/
noncomputable def nextJump (s : MStacks G) (y : G) (i : ℕ) : ℕ :=
  if h : ∃ j, s y (i + j) ≠ none then Nat.find h else 0

/-- The visit with one active particle: the number of instructions used, the bit left, and the
targets of the jumps (`none` for a discarded jump). -/
def oneLeft (s : MStacks G) (y : G) (i : ℕ) : ℕ × Bool × List (Option G) :=
  match s y i with
  | none => (1, true, [])
  | some t => (1, false, [t])

/-- The visit to `y` from instruction `i` on, with one active particle and, if `a`, a sleeper which
it wakes: with two active particles the sleeps have no effect. -/
noncomputable def visitAt (s : MStacks G) (y : G) (i : ℕ) (a : Bool) :
    ℕ × Bool × List (Option G) :=
  if a then
    match s y (i + nextJump s y i) with
    | none => (0, true, [])
    | some t =>
      let v := oneLeft s y (i + nextJump s y i + 1)
      (nextJump s y i + 1 + v.1, v.2.1, t :: v.2.2)
  else oneLeft s y i

/-! ## The states -/

/-- One tree of the forest: the site of its root; the sites used before it, relative to the root;
the records of its vertices; the targets which each vertex has not yet delivered; the next number;
and, for each deferred jump, its number, the tree before it and its step. -/
structure Epoch (G : Type) where
  root : G
  seen : Finset G
  tree : ℕ → TCell G
  todo : ℕ → List G
  next : ℕ
  blocked : List (ℕ × (ℕ → TCell G) × G)

/-- The state of the process: the topplings so far, the stored bit of every site, the used sites,
the current tree, the finished trees, the deferred deliveries and the waiting arrivals. -/
structure PState (G : Type) where
  log : List G
  bit : G → Bool
  used : Finset G
  cur : Option (Epoch G)
  done : List (Epoch G)
  queue : List G
  waiting : List G

/-- The visit to `y`: the new state, the bit left and the targets of the kept jumps. -/
noncomputable def visitSite (s : MStacks G) (σ : PState G) (y : G) : PState G × Bool × List G :=
  let v := visitAt s y (σ.log.count y) (σ.bit y)
  ({ σ with
      log := σ.log ++ List.replicate v.1 y
      bit := Function.update σ.bit y v.2.1
      used := insert y σ.used },
    v.2.1, v.2.2.filterMap id)

/-- The number of children of a vertex which makes the kept jumps `l`. -/
def kidsOf (l : List G) : Fin 3 := ⟨min l.length 2, by omega⟩

/-- A tree starts at the unused site `x`. -/
noncomputable def rootStep (s : MStacks G) (σ : PState G) (x : G) (w : List G) : PState G :=
  let v := visitSite s σ x
  { v.1 with
    waiting := w
    cur := some
      { root := x
        seen := σ.used.image (· - x)
        tree := Function.update (fun _ => blank) 1 ⟨0, v.2.1, true, kidsOf v.2.2⟩
        todo := Function.update (fun _ => []) 1 v.2.2
        next := 2
        blocked := [] } }

open Classical in
/-- The next number of the current tree: one try. -/
noncomputable def treeStep (H : ℕ) (s : MStacks G) (σ : PState G) (e : Epoch G) : PState G :=
  if numBound H (Fintype.card G) ≤ e.next then
    { σ with cur := none, done := σ.done ++ [e] }
  else if ¬ Present e.tree e.next then
    { σ with cur := some { e with next := e.next + 1 } }
  else
    match e.todo (e.next / 2) with
    | [] => { σ with cur := some { e with next := e.next + 1 } }
    | z :: rest =>
      let x := z - e.root - posOf e.tree (e.next / 2)
      let todo := Function.update e.todo (e.next / 2) rest
      if Blocked H e.seen e.tree e.next (z - e.root) then
        { σ with
          queue := σ.queue ++ [z]
          cur := some { e with
            tree := dropKid e.tree e.next
            todo := todo
            blocked := e.blocked ++ [(e.next, e.tree, x)] } }
      else
        let v := visitSite s σ z
        { v.1 with
          cur := some { e with
            tree := Function.update e.tree e.next
              ⟨x, v.2.1, decide (z ∉ σ.used), kidsOf v.2.2⟩
            todo := Function.update todo e.next v.2.2
            next := e.next + 1 } }

/-- One deferred delivery, at a used site. Jumps to unused sites are halted and wait. -/
noncomputable def queueStep (s : MStacks G) (σ : PState G) (y : G) (q : List G) : PState G :=
  let v := visitSite s σ y
  { v.1 with
    queue := q ++ v.2.2.filter (fun z => decide (z ∈ v.1.used))
    waiting := σ.waiting ++ v.2.2.filter (fun z => decide (z ∉ v.1.used)) }

/-- One step of the process. -/
noncomputable def step (H : ℕ) (s : MStacks G) (σ : PState G) : PState G :=
  match σ.cur with
  | some e => treeStep H s σ e
  | none =>
    match σ.queue with
    | y :: q => queueStep s σ y q
    | [] =>
      match σ.waiting with
      | [] => σ
      | x :: w =>
        if x ∈ σ.used then { σ with queue := [x], waiting := w } else rootStep s σ x w

/-- Nothing is left to do. -/
def Done (σ : PState G) : Prop := σ.cur.isNone = true ∧ σ.queue = [] ∧ σ.waiting = []

/-- The start: the sleepers `a`, and `β x` arrivals waiting at `x`. -/
noncomputable def start (a : G → Bool) (β : G → ℕ) : PState G :=
  { log := []
    bit := a
    used := ∅
    cur := none
    done := []
    queue := []
    waiting := Finset.univ.toList.flatMap fun x => List.replicate (β x) x }

open Classical in
/-- The state at the end (the start, if the process does not end). -/
noncomputable def final (H : ℕ) (s : MStacks G) (a : G → Bool) (β : G → ℕ) : PState G :=
  if h : ∃ n, Done ((step H s)^[n] (start a β)) then (step H s)^[Nat.find h] (start a β)
  else start a β

/-- The forest on the torus. -/
noncomputable def proc {d N : ℕ} [NeZero N] (H : ℕ) (β : Torus d N → ℕ) (ω : TorusEnv d N) :
    PState (Torus d N) :=
  final H (torusMoves ω) ω.1 β

/-! ## The pieces which link the forest -/

/-- The parameters of the model on the torus. -/
def ModelOK (d N : ℕ) (lam α r p : ℝ) : Prop :=
  1 ≤ d ∧ 1 < N ∧ 0 < lam ∧ 0 < α ∧ r ∈ Set.Icc (0 : ℝ) 1 ∧ p ∈ Set.Ico (0 : ℝ) 1

/-- **All trees and deferred deliveries together are a legal stabilization of the model**: the
process ends, and its topplings are the odometer and its used sites the visited sites.

Route: every toppling of the process is legal in the model, because the configuration of the model
has at least the active particles which the process counts at the site; at the end the two
configurations agree and no particle is active; then the abelian property. The process ends almost
surely: the torus is finite and `p < 1`. -/
def LinkBound : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), ModelOK d N lam α r p → ∀ H : ℕ, 1 ≤ H →
    ∀ β : Torus d N → ℕ, ∀ᵐ ω ∂(torusLaw d N lam α r p),
      Done (proc H β ω) ∧
      (∀ x, odometer (fun _ => 1) (torusMoves ω) (initConf β ω.1) x
        = ((proc H β ω).log.count x : ℕ∞)) ∧
      visitedSites (fun _ => 1) (torusMoves ω) (initConf β ω.1) = ↑(proc H β ω).used

/-- The linking step. It needs the bound of `GoodFactsPiece` on the numbers of the accepted
vertices: otherwise a tree could be closed with targets not yet delivered. -/
def LinkPiece : Prop := GoodFactsPiece → LinkBound

/-- Every function of the final state is measurable.

Route: the state after `n` steps takes countably many values, each on a measurable set. -/
def MeasurablePiece : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), ModelOK d N lam α r p → ∀ H : ℕ, 1 ≤ H →
    ∀ (β : Torus d N → ℕ) (F : PState (Torus d N) → ℝ),
      AEStronglyMeasurable (fun ω => F (proc H β ω)) (torusLaw d N lam α r p)

/-- **Each tree of the forest has the law of a tree among obstacles**, the obstacles being the
sites used before it: the sum over the trees of any function of the final tree, and of any payments
at the deferred jumps, has the same mean as the sum of the means of one tree.

Route: when a tree starts, its root is unused; during the tree only unread instructions and the bits
of unused sites are read, and the sites of the obstacles are not read at all; strong Markov, one
number after the other. -/
def MarkovPiece : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), ModelOK d N lam α r p → ∀ H : ℕ, 1 ≤ H →
    ∀ (β : Torus d N → ℕ) (g : Finset (Torus d N) → (ℕ → TCell (Torus d N)) → ℝ)
      (pay : Finset (Torus d N) → ℕ → (ℕ → TCell (Torus d N)) → Torus d N → ℝ),
      ∫ ω, ((proc H β ω).done.map fun e =>
          g e.seen e.tree + (e.blocked.map fun b => pay e.seen b.1 b.2.1 b.2.2).sum).sum
          ∂(torusLaw d N lam α r p)
        = ∫ ω, ((proc H β ω).done.map fun e =>
            treeMean (torusStep α) (sOf lam) r p H e.seen (pay e.seen) (g e.seen)).sum
            ∂(torusLaw d N lam α r p)

end Forest
end ArwLongrange
