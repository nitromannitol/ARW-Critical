/-
The facts shared by the rows on far visits, and the parts of `FarFirstPiece` and of
`FarSinglePiece`. Definitions and statements only.
-/
import LongRange.StageBFar
import LongRange.StageBLink
import LongRange.StageBModelPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

/-! ## Shared facts -/

/-- **The step law of a large odd torus** satisfies the hypotheses of the forest, lines 95-99. -/
def TorusStepBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ D : ℕ,
    ∃ Cw α₀ : ℝ, 0 < Cw ∧ 0 < α₀ ∧ α₀ ≤ 1 / 4 ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        1 < N ∧ 0 < torusEps d N α ∧ eps d α ≤ torusEps d N α ∧
        torusEps d N α ≤ 2 * eps d α ∧
        StepOK (fun x : Torus d N => torusStep α x) (torusEps d N α) Cw D ∧
        IsStepLaw (fun x : Torus d N => torusStep α x) (torusEps d N α)

def TorusStepFacts : Prop := WalkMassPiece → WalkTorusPiece → TorusStepBound

/-- **The shares of the trees add up** to `T`, `E K_0` and `B(K)`, lines 242-246. -/
def TreeSumBound : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), ModelOK d N lam α r p → ∀ H : ℕ, 1 ≤ H →
    ∀ β : Torus d N → ℕ,
      let total : (Finset (Torus d N) → ℝ) → ℝ := fun f =>
        ∫ ω, ((proc H β ω).done.map fun e => f e.seen).sum ∂(torusLaw d N lam α r p)
      total (sizeT (torusStep α) (sOf lam) r p H) = reachMean d N lam α r p β ∧
      total (deferK (torusStep α) (sOf lam) r p H) = kZero d N lam α r p H β ∧
      ∀ K : Torus d N → ℝ, (∀ x, K (-x) = K x) → ∀ L : ℕ,
        total (fun E => farSum (torusStep α) (sOf lam) r p H E K L)
          = bSum d N lam α r p H L β K

/-- (The law of the model is a probability: `TorusLawPiece`, which is proved.) -/
def TreeSumFacts : Prop :=
  LinkGoodPiece → NewVertexPiece → LinkBound → MarkovPiece → MeasurablePiece → TreeSumBound

/-! ## The first bound of `eq:far`, lines 251 and 256 -/

section Moment

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- The state after `n` steps. -/
noncomputable def stateSeq (H : ℕ) (s : MStacks G) (a : G → Bool) (β : G → ℕ) (n : ℕ) :
    PState G :=
  (step H s)^[n] (start a β)

open Classical in
/-- The unused site which the next step visits, if there is one. -/
noncomputable def newSite (H : ℕ) (σ : PState G) : Option G :=
  match σ.cur with
  | some e =>
    if numBound H (Fintype.card G) ≤ e.next ∨ ¬ Present e.tree e.next then none
    else
      match e.todo (e.next / 2) with
      | [] => none
      | z :: _ =>
        if Blocked H e.seen e.tree e.next (z - e.root) ∨ z ∈ σ.used then none else some z
  | none =>
    match σ.queue, σ.waiting with
    | [], x :: _ => if x ∈ σ.used then none else some x
    | _, _ => none

/-- `x` has a vertex in the current tree within distance `L` of the vertex about to be made. -/
def NearNew (L : ℕ) (σ : PState G) (x : G) : Prop :=
  ∃ e, σ.cur = some e ∧ ∃ i ∈ newV e.next e.tree,
    e.root + posOf e.tree i = x ∧ vdist i e.next ≤ L

/-- `w` is used, is `y`, or is a target which the current tree has not delivered. -/
def Found (σ : PState G) (y w : G) : Prop := w ∈ σ.used ∨ w = y ∨ w ∈ curTodo σ

/-- The first visits of `x` and of the found site `w` are within distance `L`. -/
def NearFound (L : ℕ) (σ : PState G) (x w : G) : Prop :=
  (∃ e ∈ allTrees σ, ∃ i ∈ newV e.next e.tree, ∃ j ∈ newV e.next e.tree,
      e.root + posOf e.tree i = x ∧ e.root + posOf e.tree j = w ∧ vdist i j ≤ L) ∨
    (w ∉ σ.used ∧ ∃ e, σ.cur = some e ∧ ∃ i ∈ newV e.next e.tree,
      e.root + posOf e.tree i = x ∧ ∃ j < e.next, w ∈ e.todo j ∧ vdist i j + 1 ≤ L)

/-- The second case: every found site of the ball around `x` is near `x`, and `y` is not in it. -/
def Case2 (L : ℕ) (R : Finset G) (σ : PState G) (x y : G) : Prop :=
  ∀ z ∈ R, Found σ y (x + z) → x + z ≠ y ∧ NearFound L σ x (x + z)

open Classical in
/-- The first site of the ball around `x` which is not found. -/
noncomputable def pick (R : Finset G) (σ : PState G) (x y : G) : Option G :=
  (R.toList.map (x + ·)).find? fun w => decide (¬ Found σ y w)

/-- The first jump instruction read at the unused site `y` is kept and goes to `w`. -/
def FirstKept (s : MStacks G) (a : G → Bool) (y w : G) : Prop :=
  (visitAt s y 0 (a y)).2.2.head? = some (some w)

open Classical in
/-- The sum over the moments of the first visits, over the used sites `x` which are not near. -/
noncomputable def moments (H L : ℕ) (s : MStacks G) (a : G → Bool) (β : G → ℕ) (n₀ : ℕ)
    (f : PState G → G → G → ℝ) : ℝ :=
  ∑ n ∈ Finset.range n₀, (newSite H (stateSeq H s a β n)).elim 0 fun y =>
    ∑ x ∈ (stateSeq H s a β n).used,
      if NearNew L (stateSeq H s a β n) x then 0 else f (stateSeq H s a β n) x y

end Moment

/-- **Each pair of distinct used sites is counted at the first visit of the later one.** -/
def FirstSplitBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H L : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ) (n₀ : ℕ), 1 ≤ H → Done (stateSeq H s a β n₀) →
    ∀ K : G → ℝ, (∀ z, K (-z) = K z) →
      farPairs H L K (stateSeq H s a β n₀) = 2 * moments H L s a β n₀ fun _ x y => K (y - x)

def FirstSplitPiece : Prop := LinkGoodPiece → NewVertexPiece → FirstSplitBound

open Classical in
/-- **The first case**: a found site of the ball is far from `x` at the end too. -/
def FirstNearBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H L : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ) (n₀ : ℕ), 1 ≤ H → Done (stateSeq H s a β n₀) →
    ∀ R : Finset G, (0 : G) ∉ R → (∀ z ∈ R, -z ∈ R) →
    ∀ K : G → ℝ, (∀ z, 0 ≤ K z) → ∑ z, K z ≤ 1 →
      (moments H L s a β n₀ fun σ x y => if Case2 L R σ x y then 0 else K (y - x))
        ≤ farPairs H L (fun z => if z ∈ R then 1 else 0) (stateSeq H s a β n₀)

def FirstNearPiece : Prop :=
  LinkGoodPiece → NewVertexPiece → LinkTodoBound → FirstNearBound

open Classical in
/-- **The second case**: the first kept jump of the new site to the chosen site makes a far pair,
and each such pair is made once. -/
def FirstChargeBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H L : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ) (n₀ : ℕ), 1 ≤ H → Done (stateSeq H s a β n₀) →
    ∀ R : Finset G, (0 : G) ∉ R → (∀ z ∈ R, -z ∈ R) →
      (moments H L s a β n₀ fun σ x y =>
          if Case2 L R σ x y ∧ ∃ w, pick R σ x y = some w ∧ FirstKept s a y w then 1 else 0)
        ≤ farPairs H L (fun z => if z ∈ R then 1 else 0) (stateSeq H s a β n₀)

def FirstChargePiece : Prop :=
  LinkGoodPiece → NewVertexPiece → LinkTodoBound → FirstChargeBound

/-- **In the second case the ball has a site which is not found**: the found sites near `x` are at
most `3 (2 ^ L - 1)`. -/
def FirstPickBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H L : ℕ) (s : MStacks G)
    (a : G → Bool) (β : G → ℕ) (n : ℕ), 1 ≤ H →
    ∀ R : Finset G, (0 : G) ∉ R → 3 * 2 ^ L ≤ R.card →
    ∀ x y : G, newSite H (stateSeq H s a β n) = some y → x ∈ (stateSeq H s a β n).used →
      Case2 L R (stateSeq H s a β n) x y → ∃ w, pick R (stateSeq H s a β n) x y = some w

def FirstPickPiece : Prop :=
  LinkGoodPiece → NewVertexPiece → LinkTodoBound → FirstPickBound

/-- **The one visit of the new site reads fresh variables**: for a function of the state before the
step which does not see the bit of `y` and vanishes once `y` is used. -/
def FreshVisitBound : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), ModelOK d N lam α r p → ∀ H : ℕ, 1 ≤ H →
    ∀ (β : Torus d N → ℕ) (n : ℕ) (y w : Torus d N) (F : PState (Torus d N) → ℝ≥0∞),
      (∀ σ b, F { σ with bit := Function.update σ.bit y b } = F σ) →
      (∀ σ, y ∈ σ.used → F σ = 0) →
        (∫⁻ ω, F (stateSeq H (torusMoves ω) ω.1 β n) ∂(torusLaw d N lam α r p))
            * ENNReal.ofReal ((1 - sOf lam) * p * torusStep α (w - y))
          ≤ ∫⁻ ω, Set.indicator {ω | FirstKept (torusMoves ω) ω.1 y w}
              (fun ω => F (stateSeq H (torusMoves ω) ω.1 β n)) ω ∂(torusLaw d N lam α r p)

def FreshVisitPiece : Prop := TorusLawPiece → FreshVisitBound

/-- The assembly of `FarFirstPiece`. -/
def FarFirstAsmPiece : Prop :=
  FirstSplitBound → FirstNearBound → FirstChargeBound → FirstPickBound → FreshVisitBound →
    TorusLawPiece → FarFirstPiece

/-! ## One particle, lines 253 and 261: the proposal tree -/

/-- At a nonempty address: is the jump from the parent retained, and its step. -/
abbrev PropMarks (G : Type) := List (Fin 2) → Bool × G

/-- Independent marks. -/
noncomputable def propLaw (d N : ℕ) [NeZero N] (α p : ℝ) : Measure (PropMarks (Torus d N)) :=
  Measure.infinitePi fun _ => (coin p).prod (torusStepLaw d N α)

/-- Every jump on the way from the root is retained. -/
def PPresent {G : Type} (m : PropMarks G) (w : List (Fin 2)) : Prop :=
  ∀ k < w.length, (m (w.take (k + 1))).1 = true

/-- The sum of the steps on the way from the root. -/
def ppos {G : Type} [AddCommMonoid G] (m : PropMarks G) (w : List (Fin 2)) : G :=
  ∑ k ∈ Finset.range w.length, (m (w.take (k + 1))).2

/-- The length of the common prefix. -/
def lcp : List (Fin 2) → List (Fin 2) → ℕ
  | a :: s, b :: t => if a = b then lcp s t + 1 else 0
  | _, _ => 0

/-- The distance of two addresses in the binary tree. -/
def wdist (v w : List (Fin 2)) : ℕ := v.length + w.length - 2 * lcp v w

section Labels

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- The addresses carried beside the process: of the vertices of the current tree, of the targets
not delivered, of the deferred and of the waiting arrivals; all arrivals; and for each jump read,
its address and its place in the stacks. -/
structure Lab (G : Type) where
  vert : ℕ → List (Fin 2)
  todo : ℕ → List (List (Fin 2))
  queue : List (List (Fin 2))
  waiting : List (List (Fin 2))
  arrivals : Finset (List (Fin 2))
  reads : List (List (Fin 2) × G × ℕ)

/-- The addresses of the retained targets of a visit by the arrival `w`. -/
def kidWords (l : List (Option G)) (w : List (Fin 2)) : List (List (Fin 2)) :=
  l.zipIdx.filterMap fun q => q.1.map fun _ => w ++ [Fin.ofNat 2 q.2]

/-- For the jumps among the `m` instructions of `y` from `i` on: address and place. -/
def readsOf (s : MStacks G) (y : G) (i m : ℕ) (w : List (Fin 2)) :
    List (List (Fin 2) × G × ℕ) :=
  ((List.range m).filter fun k => (s y (i + k)).isSome).zipIdx.map fun q =>
    (w ++ [Fin.ofNat 2 q.2], y, i + q.1)

/-- The addresses before anything is done: one particle. -/
def labStart : Lab G := ⟨fun _ => [], fun _ => [], [], [[]], {[]}, []⟩

open Classical in
/-- The addresses follow the step of the process from `σ`. -/
noncomputable def labStep (H : ℕ) (s : MStacks G) (σ : PState G) (l : Lab G) : Lab G :=
  let kids := fun (y : G) (w : List (Fin 2)) =>
    kidWords (visitAt s y (σ.log.count y) (σ.bit y)).2.2 w
  let new := fun (y : G) (w : List (Fin 2)) =>
    readsOf s y (σ.log.count y) (visitAt s y (σ.log.count y) (σ.bit y)).1 w
  match σ.cur with
  | some e =>
    if numBound H (Fintype.card G) ≤ e.next ∨ ¬ Present e.tree e.next then l
    else
      match e.todo (e.next / 2) with
      | [] => l
      | z :: _ =>
        let w := (l.todo (e.next / 2)).headD []
        let todo := Function.update l.todo (e.next / 2) (l.todo (e.next / 2)).tail
        if Blocked H e.seen e.tree e.next (z - e.root) then
          { l with todo := todo, queue := l.queue ++ [w] }
        else
          { l with
            vert := Function.update l.vert e.next w
            todo := Function.update todo e.next (kids z w)
            arrivals := l.arrivals ∪ (kids z w).toFinset
            reads := l.reads ++ new z w }
  | none =>
    match σ.queue with
    | y :: _ =>
      let w := l.queue.headD []
      let both := (visitSite s σ y).2.2.zip (kids y w)
      { l with
        queue := l.queue.tail
          ++ (both.filter fun q => decide (q.1 ∈ (visitSite s σ y).1.used)).map Prod.snd
        waiting := l.waiting
          ++ (both.filter fun q => decide (q.1 ∉ (visitSite s σ y).1.used)).map Prod.snd
        arrivals := l.arrivals ∪ (kids y w).toFinset
        reads := l.reads ++ new y w }
    | [] =>
      match σ.waiting with
      | [] => l
      | x :: _ =>
        let w := l.waiting.headD []
        if x ∈ σ.used then { l with queue := [w], waiting := l.waiting.tail }
        else
          { l with
            waiting := l.waiting.tail
            vert := Function.update (fun _ => []) 1 w
            todo := Function.update (fun _ => []) 1 (kids x w)
            arrivals := l.arrivals ∪ (kids x w).toFinset
            reads := l.reads ++ new x w }

/-- The process and its addresses after `n` steps, for one particle at `0`. -/
noncomputable def labRun (H : ℕ) (s : MStacks G) (a : G → Bool) (n : ℕ) : PState G × Lab G :=
  (fun q => (step H s q.1, labStep H s q.1 q.2))^[n] (start a (Pi.single 0 1), labStart)

open Classical in
/-- The addresses at the end (none, if the process does not end). -/
noncomputable def labFinal (H : ℕ) (s : MStacks G) (a : G → Bool) : Lab G :=
  if h : ∃ n, Done ((step H s)^[n] (start a (Pi.single 0 1))) then (labRun H s a (Nat.find h)).2
  else ⟨fun _ => [], fun _ => [], [], [], ∅, []⟩

/-- The jumps read in the first `n` steps: address and place. -/
noncomputable def readsAt (H : ℕ) (s : MStacks G) (a : G → Bool) (n : ℕ) :
    List (List (Fin 2) × G × ℕ) :=
  (labRun H s a n).2.reads

/-- The marks agree with the jumps which were read. -/
def ReadsMarks (s : MStacks G) (l : Lab G) (m : PropMarks G) : Prop :=
  ∀ q ∈ l.reads, ∀ t : Option G, s q.2.1 q.2.2 = some t →
    (m q.1).1 = t.isSome ∧ ∀ z ∈ t, (m q.1).2 = z - q.2.1

/-- The addresses of the targets which the current tree has not delivered. -/
def curWords (σ : PState G) (l : Lab G) : List (List (Fin 2)) :=
  σ.cur.elim [] fun e => (List.range e.next).flatMap l.todo

/-- The addresses of the arrivals not yet handled. -/
def words (σ : PState G) (l : Lab G) : List (List (Fin 2)) :=
  l.queue ++ l.waiting ++ curWords σ l

end Labels

/-- **Addresses are used once**: the lists of addresses run beside those of the process, an arrival
not yet handled has made no read, and no address and no place is read twice. -/
def DomReadsBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (n : ℕ), 1 ≤ H →
    let σ := (labRun H s a n).1
    let l := (labRun H s a n).2
    σ = stateSeq H s a (Pi.single 0 1) n ∧
    l.queue.length = σ.queue.length ∧ l.waiting.length = σ.waiting.length ∧
    (∀ e, σ.cur = some e → ∀ i, (l.todo i).length = (e.todo i).length) ∧
    (words σ l).Nodup ∧ (∀ w ∈ words σ l, w ∈ l.arrivals) ∧
    (l.reads.map Prod.fst).Nodup ∧ (l.reads.map Prod.snd).Nodup ∧
    (∀ q ∈ l.reads, (s q.2.1 q.2.2).isSome ∧ q.2.2 < σ.log.count q.2.1 ∧ q.1 ≠ [] ∧
      q.1.dropLast ∈ l.arrivals ∧ q.1.dropLast ∉ words σ l) ∧
    (∀ w ∈ l.arrivals, w = [] ∨ w ∈ l.reads.map Prod.fst)

def DomReadsPiece : Prop := LinkGoodPiece → LinkTodoBound → DomReadsBound

/-- **The sum of the steps of an address is the site of its arrival**, for marks which agree with
the jumps read. -/
def DomPosBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (n : ℕ), 1 ≤ H →
    let σ := (labRun H s a n).1
    let l := (labRun H s a n).2
    ∀ m : PropMarks G, ReadsMarks s l m →
      (∀ w ∈ l.arrivals, PPresent m w) ∧
      l.queue.map (ppos m) = σ.queue ∧ l.waiting.map (ppos m) = σ.waiting ∧
      (∀ e, σ.cur = some e → (∀ i, (l.todo i).map (ppos m) = e.todo i) ∧
        ∀ i < e.next, Present e.tree i →
          l.vert i ∈ l.arrivals ∧ ppos m (l.vert i) = e.root + posOf e.tree i) ∧
      ∀ x ∈ σ.used, ∃ w ∈ l.arrivals, ppos m w = x

def DomPosPiece : Prop := DomReadsBound → LinkGoodPiece → DomPosBound

/-- **The deferred jumps.** Each uses up an address. Without one there is at most one tree and the
addresses of its vertices have the distances of the numbers; with one there are two arrivals at one
site at distance more than `H`. -/
def DomShapeBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool) (n : ℕ), 1 ≤ H →
    let σ := (labRun H s a n).1
    let l := (labRun H s a n).2
    ((allTrees σ).map fun e => e.blocked.length).sum + (curWords σ l).length ≤ l.arrivals.card ∧
    ((∀ e ∈ allTrees σ, e.blocked = []) →
      (allTrees σ).length ≤ 1 ∧
      ∀ e ∈ allTrees σ, ∀ i < e.next, ∀ j < e.next, Present e.tree i → Present e.tree j →
        wdist (l.vert i) (l.vert j) = vdist i j) ∧
    ((¬ ∀ e ∈ allTrees σ, e.blocked = []) →
      ∀ m : PropMarks G, ReadsMarks s l m →
        ∃ v ∈ l.arrivals, ∃ w ∈ l.arrivals, H < wdist v w ∧ ppos m v = ppos m w)

def DomShapePiece : Prop :=
  DomReadsBound → DomPosBound → LinkGoodPiece → LinkTodoBound → DomShapeBound

/-- **One particle, for any stacks**: what the arrivals say about the process at the end. -/
def DomPathBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s : MStacks G)
    (a : G → Bool), 1 ≤ H →
    let σ := final H s a (Pi.single 0 1)
    ∃ (A : Finset (List (Fin 2))) (R : List (List (Fin 2) × G × ℕ)),
      (∀ q ∈ R, ∃ n, q ∈ readsAt H s a n) ∧
      ∀ m : PropMarks G, (∀ q ∈ R, ∀ t : Option G, s q.2.1 q.2.2 = some t →
          (m q.1).1 = t.isSome ∧ ∀ z ∈ t, (m q.1).2 = z - q.2.1) →
        (∀ w ∈ A, PPresent m w) ∧ σ.used.card ≤ A.card ∧ deferredCount σ ≤ A.card ∧
        (deferredCount σ ≠ 0 → ∃ v ∈ A, ∃ w ∈ A, H < wdist v w ∧ ppos m v = ppos m w) ∧
        (deferredCount σ = 0 → ∀ (L : ℕ) (K : G → ℝ), (∀ y, 0 ≤ K y) →
          farPairs H L K σ
            ≤ ∑ v ∈ A, ∑ w ∈ A, if L < wdist v w then K (ppos m v - ppos m w) else 0)

def DomPathPiece : Prop :=
  DomReadsBound → DomPosBound → DomShapeBound → LinkGoodPiece → NewVertexPiece → DomPathBound

/-- **The process looks only at what it has read**: stacks with the same pattern of jumps which
agree on the jumps read so far give the same state, and the same next reads. -/
def DomCausalBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (H : ℕ) (s s' : MStacks G)
    (a : G → Bool), (∀ y i, (s' y i).isSome = (s y i).isSome) → ∀ n : ℕ,
    (∀ q ∈ readsAt H s a n, s' q.2.1 q.2.2 = s q.2.1 q.2.2) →
      labRun H s' a n = labRun H s a n ∧ readsAt H s' a (n + 1) = readsAt H s a (n + 1)

def DomCausalPiece : Prop := DomCausalBound

open Classical in
/-- The marks of the proposal tree: those of the jumps read at some time, and independent ones `ξ`
elsewhere. -/
noncomputable def domMarks {d N : ℕ} [NeZero N] (H : ℕ) (ω : TorusEnv d N)
    (ξ : PropMarks (Torus d N)) : PropMarks (Torus d N) := fun w =>
  if h : ∃ q : List (Fin 2) × Torus d N × ℕ,
      (∃ n, q ∈ readsAt H (torusMoves ω) ω.1 n) ∧ q.1 = w then
    (ω.2.2 h.choose.2.1 h.choose.2.2, (ω.2.1 h.choose.2.1 h.choose.2.2).getD 0)
  else ξ w

/-- The `n`-th value read: `f` names, from the earlier values, a place and an address. -/
def readVal {ι κ V : Type} [Inhabited V] (f : (n : ℕ) → (Fin n → V) → Option (ι × κ))
    (ξ : ι → V) : ℕ → V
  | n => (f n fun i => readVal f ξ i.val).elim default fun q => ξ q.1
  termination_by n => n
  decreasing_by exact i.isLt

open Classical in
/-- At each address the value read for it, or else a spare one. -/
noncomputable def readOut {ι κ V : Type} [Inhabited V]
    (f : (n : ℕ) → (Fin n → V) → Option (ι × κ)) (z : (ι → V) × (κ → V)) : κ → V := fun k =>
  if h : ∃ n i, f n (fun j => readVal f z.1 j.val) = some (i, k) then z.1 h.choose_spec.choose
  else z.2 k

/-- **Reading independent variables of one law at places chosen from the earlier values**, no place
and no address twice, gives independent variables of that law. -/
def AdaptReadPiece : Prop :=
  ∀ (ι κ V : Type) [Countable ι] [Countable κ] [Countable V] [Inhabited V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (μ : Measure V) [IsProbabilityMeasure μ]
    (f : (n : ℕ) → (Fin n → V) → Option (ι × κ)),
    (∀ (v : ℕ → V) (n n' : ℕ) (q q' : ι × κ), n ≠ n' → f n (fun j => v j.val) = some q →
        f n' (fun j => v j.val) = some q' → q.1 ≠ q'.1 ∧ q.2 ≠ q'.2) →
      ((Measure.infinitePi fun _ : ι => μ).prod (Measure.infinitePi fun _ : κ => μ)).map
          (readOut f)
        = Measure.infinitePi fun _ : κ => μ

/-- **The marks so made have the law of the proposal tree.** -/
def DomLawBound : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), ModelOK d N lam α r p → ∀ H : ℕ, 1 ≤ H →
    Measurable (fun z : TorusEnv d N × PropMarks (Torus d N) => domMarks H z.1 z.2) ∧
      ((torusLaw d N lam α r p).prod (propLaw d N α p)).map (fun z => domMarks H z.1 z.2)
        = propLaw d N α p

def DomLawPiece : Prop :=
  AdaptReadPiece → DomReadsBound → DomCausalBound → TorusLawPiece → DomLawBound

/-- **One particle: all arrivals are addresses of the proposal tree.** A deferred jump comes from a
coincidence at distance more than `H`, and without one the pairs far in the forest are far in the
proposal tree. -/
def DomSingleBound : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), ModelOK d N lam α r p → ∀ H : ℕ, 1 ≤ H →
    ∃ μ : Measure (TorusEnv d N × PropMarks (Torus d N)),
      μ.map Prod.fst = torusLaw d N lam α r p ∧ μ.map Prod.snd = propLaw d N α p ∧
      ∀ᵐ x ∂μ, ∃ A : Finset (List (Fin 2)),
        let σ := proc H (Pi.single 0 1) x.1
        (∀ w ∈ A, PPresent x.2 w) ∧
        σ.used.card ≤ A.card ∧ deferredCount σ ≤ A.card ∧
        (deferredCount σ ≠ 0 →
          ∃ v ∈ A, ∃ w ∈ A, H < wdist v w ∧ ppos x.2 v = ppos x.2 w) ∧
        (deferredCount σ = 0 → ∀ (L : ℕ) (K : Torus d N → ℝ), (∀ y, 0 ≤ K y) →
          farPairs H L K σ
            ≤ ∑ v ∈ A, ∑ w ∈ A, if L < wdist v w then K (ppos x.2 v - ppos x.2 w) else 0)

def DomSinglePiece : Prop :=
  DomReadsBound → DomPathBound → DomLawBound → TorusLawPiece → DomSingleBound

open Classical in
/-- The number of addresses of the proposal tree which are there. -/
noncomputable def propSize {G : Type} (m : PropMarks G) : ℝ≥0∞ :=
  ∑' w : List (Fin 2), if PPresent m w then 1 else 0

open Classical in
/-- The number of pairs at distance more than `H` at one site. -/
noncomputable def propMeet {G : Type} [AddCommMonoid G] (H : ℕ) (m : PropMarks G) : ℝ≥0∞ :=
  ∑' v : List (Fin 2), ∑' w : List (Fin 2),
    if PPresent m v ∧ PPresent m w ∧ H < wdist v w ∧ ppos m v = ppos m w then 1 else 0

open Classical in
/-- The sum of `K` over the pairs at distance more than `L`. -/
noncomputable def propFar {G : Type} [AddCommGroup G] (L : ℕ) (K : G → ℝ) (m : PropMarks G) :
    ℝ≥0∞ :=
  ∑' v : List (Fin 2), ∑' w : List (Fin 2),
    if PPresent m v ∧ PPresent m w ∧ L < wdist v w then ENNReal.ofReal (K (ppos m v - ppos m w))
    else 0

/-- **The subcritical binary tree with independent steps.** -/
def PropTreeBound : Prop :=
  ∀ (H L q : ℕ) (Cw : ℝ), 2 * q ≤ H → q ≤ L → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] [MeasurableSpace G]
      [MeasurableSingletonClass G] (P : G → ℝ) (ε p : ℝ), StepOK P ε Cw (2 * q) → 0 ≤ ε →
      p ∈ Set.Icc (0 : ℝ) (1 / 8) →
      ∀ ν : Measure G, IsProbabilityMeasure ν → (∀ x, ν.real {x} = P x) →
        let μ := Measure.infinitePi fun _ : List (Fin 2) => (coin p).prod ν
        (∫⁻ m, propSize m ^ 4 ∂μ) ≤ ENNReal.ofReal C ∧
        (∫⁻ m, propMeet H m ∂μ) ≤ ENNReal.ofReal (C * ε ^ (2 * q)) ∧
        (∫⁻ m, propFar L P m ∂μ) ≤ ENNReal.ofReal (C * ε ^ q)

def PropTreePiece : Prop := PropTreeBound

/-- The assembly of `FarSinglePiece`. -/
def FarSingleAsmPiece : Prop :=
  DomSingleBound → PropTreeBound → TorusStepBound → TorusLawPiece → FarSinglePiece

/-! ## The parts give the two rows -/

theorem farFirst_of_parts (split : FirstSplitPiece) (near : FirstNearPiece)
    (charge : FirstChargePiece) (pickw : FirstPickPiece) (fresh : FreshVisitPiece)
    (asm : FarFirstAsmPiece) (good : LinkGoodPiece) (new : NewVertexPiece) (todo : LinkTodoBound)
    (law : TorusLawPiece) : FarFirstPiece :=
  asm (split good new) (near good new todo) (charge good new todo) (pickw good new todo)
    (fresh law) law

theorem farSingle_of_parts (step' : TorusStepFacts) (reads : DomReadsPiece) (pos : DomPosPiece)
    (shape : DomShapePiece) (path : DomPathPiece) (causal : DomCausalPiece)
    (adapt : AdaptReadPiece) (dlaw : DomLawPiece) (single : DomSinglePiece)
    (tree : PropTreePiece) (asm : FarSingleAsmPiece) (good : LinkGoodPiece)
    (new : NewVertexPiece) (todo : LinkTodoBound) (law : TorusLawPiece) : FarSinglePiece := by
  intro link markov meas mass torus
  have h1 : DomReadsBound := reads good todo
  have h2 : DomPosBound := pos h1 good
  have h3 : DomShapeBound := shape h1 h2 good todo
  have h4 : DomPathBound := path h1 h2 h3 good new
  have h5 : DomLawBound := dlaw adapt h1 causal law
  exact asm (single h1 h4 h5 law) tree (step' mass torus) law link markov meas mass torus

end Forest
end ArwLongrange
