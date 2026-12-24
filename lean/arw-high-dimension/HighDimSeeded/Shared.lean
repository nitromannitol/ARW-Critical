/-
The parts shared by the two halves of the seeded theorem, each written once. Definitions and
`def ... : Prop` only; nothing here is proved.

Compiled as the module `HighDim.Shared10`.

1. The walk with retention on `ℤ^d`, and its reading from the branching tree with full history
   (p.120, o. "walk with retention").
2. The finite state space of the depth-`h` branching model, with first-visit flags and with the
   states of empty frontier (p.122-131, o.454-457).
3. Weak stabilization with killing and held sites, on the walk of part 1 (o.100-123, o.276-282).
4. Least action, measurability and existence for that stabilization.

"p." is polynomial.tex (SHA256 c71f7bec56b3), "o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Statements

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

/-! ## 1. The walk with retention

On any vertex type `V` with a step `nxt : V → Fin d × Bool → V`; `V = ℤ^d` with `nbr` is the walk
of the statements, a torus is another instance.

What exists already on `ℤ^d`: the stacks, the law of the initial sleepers and instructions
`law`, `toppleAt`, `jumpCount` (`Threshold.Statements`); extra arrivals `initStateA`
(`HighDim.LowerStatements`). The definitions below agree with them for retention of every jump. -/

/-- Sleepers, instructions, and for every vertex and every index whether that instruction, if it
is a jump, is retained. -/
abbrev KEnvV (V : Type) (d : ℕ) := ((V → Bool) × (V → ℕ → Instr d)) × (V → ℕ → Bool)

/-- Sleepers of density `r`, instructions, and independent retention with probability `p`. -/
noncomputable def lawKV (V : Type) (d : ℕ) (lam r p : ℝ) : Measure (KEnvV V d) :=
  ((Measure.infinitePi fun _ : V => coin r).prod
      (Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => instrLaw d lam)).prod
    (Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => coin01 p)

/-- The environment on `ℤ^d`. -/
abbrev KEnv (d : ℕ) := KEnvV (Site d) d

/-- Its law. -/
noncomputable abbrev lawK (d : ℕ) (lam r p : ℝ) : Measure (KEnv d) := lawKV (Site d) d lam r p

section Walk
variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Use one instruction at `x`; a jump which is not retained removes the particle. -/
def useK (nxt : V → Fin d × Bool → V) (x : V) (ins : Instr d) (keep : Bool)
    (η : V → Option ℕ) : V → Option ℕ :=
  match ins with
  | none => Function.update η x (sleepTry (η x))
  | some e =>
    let η' := Function.update η x (some (actives (η x) - 1))
    if keep then Function.update η' (nxt x e) (arrive (η' (nxt x e))) else η'

/-- Topple `x`. The state is the configuration and the number of instructions used. -/
def toppleK (nxt : V → Fin d × Bool → V) (κ : KEnvV V d) (s : (V → Option ℕ) × (V → ℕ))
    (x : V) : (V → Option ℕ) × (V → ℕ) :=
  (useK nxt x (κ.1.2 x (s.2 x)) (κ.2 x (s.2 x)) s.1, Function.update s.2 x (s.2 x + 1))

/-- Sleepers where `a` says and `α x` active particles arriving at `x`. -/
def initK (α : V →₀ ℕ) (a : V → Bool) : V → Option ℕ :=
  fun x => arrive^[α x] (if a x then none else some 0)

/-- Topple the vertices of `l` in order. -/
def runListK (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ) (κ : KEnvV V d) (l : List V) :
    (V → Option ℕ) × (V → ℕ) :=
  l.foldl (toppleK nxt κ) (initK α κ.1.1, fun _ => 0)

/-- Every vertex of `l` has an active particle when its turn comes. -/
def LegalK (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ) (κ : KEnvV V d) (l : List V) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), 0 < actives ((runListK nxt α κ (l.take k)).1 l[k])

/-- The vertices which hold an active particle at some time. -/
def VisitedK (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ) (κ : KEnvV V d) : Set V :=
  {x | ∃ l : List V, LegalK nxt α κ l ∧ 0 < actives ((runListK nxt α κ l).1 x)}

/-- The number of distinct visited vertices. -/
noncomputable def RK (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ) (κ : KEnvV V d) : ℕ∞ :=
  (VisitedK nxt α κ).encard

/-- The number of jump instructions among those used by the topplings `l`, killed ones
included. -/
def jumpCountK (κ : KEnvV V d) (l : List V) : ℕ :=
  ∑ x ∈ l.toFinset, ((Finset.range (l.count x)).filter fun j => κ.1.2 x j ≠ none).card

/-- The number of jumps. -/
noncomputable def JK (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ) (κ : KEnvV V d) : ℕ∞ :=
  ⨆ (l : List V) (_ : LegalK nxt α κ l), (jumpCountK κ l : ℕ∞)

end Walk

/-- With `seed = true` the sleeper at the origin is removed: the single seed. -/
def seedEnv {d : ℕ} (seed : Bool) (κ : KEnv d) : KEnv d :=
  if seed then ((Function.update κ.1.1 0 false, κ.1.2), κ.2) else κ

/-- On `ℤ^d`, one particle arrives at the origin. The range and the number of jumps of the walk
with retention have the joint law of the number of new visits and the number of emitted jumps of
the tree with full history, with the same `seed`. -/
def WalkReadingStmt : Prop :=
  ∀ (d : ℕ) (lam r p : ℝ) (seed : Bool), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    p ∈ Set.Icc (0 : ℝ) 1 →
    (∀ α : Site d →₀ ℕ, Measurable (RK nbr α : KEnv d → ℕ∞) ∧
      Measurable (JK nbr α : KEnv d → ℕ∞)) ∧
    (lawK d lam r p).map (fun κ =>
        ((RK nbr (Finsupp.single 0 1) (seedEnv seed κ) : ℝ≥0∞),
          (JK nbr (Finsupp.single 0 1) (seedEnv seed κ) : ℝ≥0∞)))
      = (marksLaw d lam r p).map (fun ω => (newCount seed ⊤ ω, jumpTotal seed ⊤ ω))

/-! ## 2. The finite state space

The state of a vertex is its subtree through relative depth `h - 1`, numbered as in a heap. For
each vertex of it: the step from its parent, the old bit, the fresh bit, whether the visit is the
first one, and which of its two children exist (for the last generation: which jumps are
pending). Axes are numbered in the order of first appearance and a new axis is used in the
positive direction, so that states are the classes under signed coordinate permutations. The
transition probabilities are polynomials in `(r, p, τ)`, `τ = 1/D`, written as variables
`0, 1, 2`, as for `ev`. -/

/-- A step: an axis and a direction. -/
abbrev Step (h : ℕ) := Fin (2 ^ (h + 1)) × Bool

/-- `(step, old, fresh, first, child 0 exists, child 1 exists)`. -/
abbrev Node (h : ℕ) := Step h × Bool × Bool × Bool × Bool × Bool

namespace Node
variable {h : ℕ}
def step (n : Node h) : Step h := n.1
def old (n : Node h) : Bool := n.2.1
def fresh (n : Node h) : Bool := n.2.2.1
def first (n : Node h) : Bool := n.2.2.2.1
def kid (n : Node h) (c : ℕ) : Bool := if c = 0 then n.2.2.2.2.1 else n.2.2.2.2.2
end Node

/-- A pattern of vertices through relative depth `h - 1`. -/
abbrev RawState (h : ℕ) := Fin (2 ^ h - 1) → Option (Node h)

/-- The root exists, and another vertex exists exactly when its parent exists and has that
child. -/
def Closed {h : ℕ} (t : RawState h) : Prop :=
  ∀ k : Fin (2 ^ h - 1), (t k).isSome =
    if k.val = 0 then true
    else (t ⟨parent k.val, lt_of_le_of_lt (by unfold parent; omega) k.isLt⟩).elim false
      (fun n => n.kid (childNo k.val))

instance {h : ℕ} : DecidablePred (Closed (h := h)) := fun t => by unfold Closed; infer_instance

/-- Every step of the pattern uses one of the first `2 ^ h` axes. The next generation then leaves
an unused axis at each of its vertices, so that the step weights sum to one. -/
def FewAxes {h : ℕ} (t : RawState h) : Prop :=
  ∀ k : Fin (2 ^ h - 1), ∀ n ∈ t k, n.step.1.val < 2 ^ h

instance {h : ℕ} : DecidablePred (FewAxes (h := h)) := fun t => by unfold FewAxes; infer_instance

/-- A pattern which is a state: it is closed and uses few axes. -/
def IsState {h : ℕ} (t : RawState h) : Prop := Closed t ∧ FewAxes t

instance {h : ℕ} : DecidablePred (IsState (h := h)) := fun t => by unfold IsState; infer_instance

/-- The states. -/
abbrev State (h : ℕ) := {t : RawState h // IsState t}

noncomputable instance (h : ℕ) : DecidableEq (RawState h) := Classical.decEq _

noncomputable instance (h : ℕ) : DecidableEq (State h) := Classical.decEq _

noncomputable instance (h : ℕ) : Fintype (State h) := Fintype.ofFinite _

/-- Vertices of the heap, while one more generation is explored. -/
abbrev Forest (h : ℕ) := ℕ → Option (Node h)

/-- The displacement of one step. -/
def unit {h : ℕ} (e : Step h) : Fin (2 ^ (h + 1)) → ℤ := Pi.single e.1 (if e.2 then 1 else -1)

/-- The position of a vertex relative to the root. -/
def fpos {h : ℕ} (F : Forest h) : ℕ → (Fin (2 ^ (h + 1)) → ℤ)
  | 0 => 0
  | k + 1 => fpos F (parent (k + 1)) + (F (k + 1)).elim 0 (fun n => unit n.step)
  termination_by k => k
  decreasing_by unfold parent; omega

/-- The number of axes used before the vertex `k`. -/
def axesBefore {h : ℕ} (F : Forest h) (k : ℕ) : ℕ :=
  (Finset.range k).sup fun j => if j = 0 then 0 else (F j).elim 0 (fun n => n.step.1.val + 1)

/-- The probability of the step `e` when `l` axes have appeared: each used direction has
probability `τ`, and the first unused axis, taken positively, has the rest. -/
noncomputable def stepWeight {h : ℕ} (l : ℕ) (e : Step h) : MvPolynomial (Fin 3) ℝ :=
  if e.1.val < l then MvPolynomial.X 2
  else if e.1.val = l ∧ e.2 = true then 1 - MvPolynomial.C (2 * l : ℝ) * MvPolynomial.X 2
  else 0

/-- The weight of a bit whose probability of `true` is `x`. -/
noncomputable def bitWeight (x : MvPolynomial (Fin 3) ℝ) (b : Bool) : MvPolynomial (Fin 3) ℝ :=
  if b then x else 1 - x

/-- The step, the fresh bit, the proposed old bit and the two retentions of the children. -/
abbrev Draw (h : ℕ) := Step h × Bool × Bool × Bool × Bool

/-- The weight of a draw when `l` axes have appeared. -/
noncomputable def drawWeight {h : ℕ} (lam : ℝ) (l : ℕ) (c : Draw h) : MvPolynomial (Fin 3) ℝ :=
  stepWeight l c.1 * bitWeight (MvPolynomial.C (sOf lam)) c.2.1 *
    bitWeight (MvPolynomial.X 0) c.2.2.1 * bitWeight (MvPolynomial.X 1) c.2.2.2.1 *
    bitWeight (MvPolynomial.X 1) c.2.2.2.2

/-- Process the vertex `k`: the old bit is the fresh bit of the last earlier vertex at the same
position, and the proposed one if there is none. -/
def addNode {h : ℕ} (F : Forest h) (k : ℕ) (c : Draw h) : Forest h :=
  let x := fpos F (parent k) + unit c.1
  let prior := (Finset.range k).filter fun j => (F j).isSome = true ∧ fpos F j = x
  let old : Bool := if hp : prior.Nonempty then (F (prior.max' hp)).elim false Node.fresh
    else c.2.2.1
  Function.update F k (some (c.1, old, c.2.1, !decide prior.Nonempty,
    c.2.2.2.1 && !(c.2.1 && !old), c.2.2.2.2 && (old && !c.2.1)))

/-- The vertex `k` is a child which its parent has. -/
def pending {h : ℕ} (F : Forest h) (k : ℕ) : Bool :=
  (F (parent k)).elim false (fun n => n.kid (childNo k))

/-- The expectation of `Φ` after the vertices `ks` are processed in this order. -/
noncomputable def explore {h : ℕ} (lam : ℝ) (Φ : Forest h → MvPolynomial (Fin 3) ℝ) :
    List ℕ → Forest h → MvPolynomial (Fin 3) ℝ
  | [], F => Φ F
  | k :: ks, F =>
    if pending F k then
      ∑ c : Draw h, drawWeight lam (axesBefore F k) c * explore lam Φ ks (addNode F k c)
    else explore lam Φ ks F

/-- The pattern of the vertices `ix j`, with axes renumbered in the order of first appearance. -/
def canon {h : ℕ} (F : Forest h) (ix : ℕ → ℕ) : RawState h := fun j =>
  (F (ix j.val)).map fun n =>
    if j.val = 0 then ((0, true), n.2)
    else
      let same := (Finset.range (j.val + 1)).filter fun i =>
        i ≠ 0 ∧ (F (ix i)).elim false (fun m => decide (m.step.1 = n.step.1)) = true
      let i0 := if hs : same.Nonempty then same.min' hs else j.val
      let used := ((Finset.range i0).filter fun i => i ≠ 0).biUnion fun i =>
        (F (ix i)).elim ∅ (fun m => {m.step.1})
      ((Fin.ofNat (2 ^ (h + 1)) used.card,
        decide ((F (ix i0)).elim true (fun m => m.step.2) = n.step.2)), n.2)

/-- The forest which consists of the state `t`. -/
def ofState {h : ℕ} (t : RawState h) : Forest h := fun k =>
  if hk : k < 2 ^ h - 1 then t ⟨k, hk⟩ else none

/-- The number in the heap of the vertex `j` of the subtree of the child `w` of the root. -/
def subIx (w j : ℕ) : ℕ := j + (w + 1) * 2 ^ gen j

/-- The matrix `M_h` of mean offspring: the next generation of the tree is processed, and each
child of the root becomes a state. -/
noncomputable def stateMat (lam : ℝ) (h : ℕ) :
    Matrix (State h) (State h) (MvPolynomial (Fin 3) ℝ) := fun t t' =>
  explore lam (fun F => ∑ w : Fin 2,
      if (F (w.val + 1)).isSome = true ∧ canon F (subIx w.val) = t'.1 then 1 else 0)
    (List.range' (2 ^ h - 1) (2 ^ h)) (ofState t.1)

/-- The root vertex. With `seed = true` its old bit is `0`. -/
def rootNode {h : ℕ} (seed b a k0 k1 : Bool) : Node h :=
  ((0, true), !seed && a, b, true, k0 && !(b && !(!seed && a)), k1 && ((!seed && a) && !b))

/-- The law of the state of the root: `ν` for `seed = false`, `ν₀` for `seed = true`. -/
noncomputable def stateInit (lam : ℝ) (h : ℕ) (seed : Bool) :
    State h → MvPolynomial (Fin 3) ℝ := fun t =>
  ∑ c : Bool × Bool × Bool × Bool,
    bitWeight (MvPolynomial.C (sOf lam)) c.1 * bitWeight (MvPolynomial.X 0) c.2.1 *
      bitWeight (MvPolynomial.X 1) c.2.2.1 * bitWeight (MvPolynomial.X 1) c.2.2.2 *
      explore lam (fun F => if canon F id = t.1 then 1 else 0) (List.range' 1 (2 ^ h - 2))
        (fun k => if k = 0 then some (rootNode seed c.1 c.2.1 c.2.2.1 c.2.2.2) else none)

/-- The root of the state, if `h ≥ 1`. -/
def stateRoot {h : ℕ} (t : State h) : Option (Node h) := ofState t.1 0

/-- `F(t)`: the visit of the root is the first one. -/
def stateFirst {h : ℕ} (t : State h) : ℝ := if (stateRoot t).elim false Node.first then 1 else 0

/-- The number of jumps emitted by the root, `1 + a - b`. -/
def stateEmit {h : ℕ} (t : State h) : ℝ :=
  (stateRoot t).elim 0 (fun n => 1 + (n.old.toNat : ℝ) - n.fresh.toNat)

/-- `W(t)`: the number of pending jumps out of the last generation. -/
def stateWidth {h : ℕ} (t : State h) : ℝ :=
  ∑ k : Fin (2 ^ h - 1), if gen k.val = h - 1 then
    (t.1 k).elim 0 (fun n => ((n.kid 0).toNat : ℝ) + (n.kid 1).toNat) else 0

/-- `M_h` at `(r, p, τ)`. -/
noncomputable def matAt (lam : ℝ) (h : ℕ) (r p τ : ℝ) : Matrix (State h) (State h) ℝ :=
  (stateMat lam h).map fun P => ev P r p τ

/-- `ν` or `ν₀` at `(r, p, τ)`. -/
noncomputable def initAt (lam : ℝ) (h : ℕ) (seed : Bool) (r p τ : ℝ) : State h → ℝ := fun t =>
  ev (stateInit lam h seed t) r p τ

/-- The tree is the multitype branching process with these states: the expected numbers of new
visits and of emitted jumps are the sums over the generations. -/
def TreeChainStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∀ d : ℕ, 2 ^ (h + 1) ≤ d →
    ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ seed : Bool,
      (∫⁻ ω, newCount seed h ω ∂marksLaw d lam r p) = ∑' n : ℕ, ENNReal.ofReal
          (initAt lam h seed r p (tauOf d) ⬝ᵥ
            (matAt lam h r p (tauOf d) ^ n).mulVec stateFirst) ∧
      (∫⁻ ω, jumpTotal seed h ω ∂marksLaw d lam r p) = ∑' n : ℕ, ENNReal.ofReal
          (initAt lam h seed r p (tauOf d) ⬝ᵥ
            (matAt lam h r p (tauOf d) ^ n).mulVec stateEmit)

/-- `pol:eq:rank` (p.128): at `τ = 0`, where `m = u + r`. -/
def StateRankStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∀ r p : ℝ,
    matAt lam h r p 0 ^ h = Matrix.vecMulVec stateWidth (initAt lam h false r p 0) ∧
    (matAt lam h r p 0).mulVec stateWidth = (p * (uOf lam + r)) • stateWidth ∧
    initAt lam h false r p 0 ⬝ᵥ stateWidth = (p * (uOf lam + r)) ^ h ∧
    initAt lam h true r p 0 ⬝ᵥ stateWidth = p * uOf lam * (p * (uOf lam + r)) ^ (h - 1) ∧
    initAt lam h false r p 0 ⬝ᵥ stateFirst = 1

/-! ## 3. Weak stabilization with killing

On the walk of part 1. Particles which jump out of the domain `D` are never toppled (killing). A
site of `H` is held: it is toppled only while it has at least two active particles (o.100-123,
o.276-282). -/

section Weak

variable {V : Type} [DecidableEq V] {d : ℕ}

open scoped Classical in
/-- The number of active particles which a site may keep: one if it is held. -/
noncomputable def keepsW (H : Set V) (x : V) : ℕ := if x ∈ H then 1 else 0

/-- Every site of `l` is in `D` and has more active particles than it may keep. -/
def LegalW (nxt : V → Fin d × Bool → V) (D H : Set V) (α : V →₀ ℕ) (κ : KEnvV V d) (l : List V) :
    Prop :=
  ∀ (k : ℕ) (h : k < l.length),
    l[k] ∈ D ∧ keepsW H l[k] < actives ((runListK nxt α κ (l.take k)).1 l[k])

/-- After `l` no site of `D` has more than it may keep. -/
def StableW (nxt : V → Fin d × Bool → V) (D H : Set V) (α : V →₀ ℕ) (κ : KEnvV V d) (l : List V) :
    Prop :=
  ∀ x ∈ D, actives ((runListK nxt α κ l).1 x) ≤ keepsW H x

open scoped Classical in
/-- The state and the instruction counts after the weak stabilization of `D` with `H` held. If no
finite legal list stabilizes, the initial state. -/
noncomputable def holdK (nxt : V → Fin d × Bool → V) (D H : Set V) (α : V →₀ ℕ) (κ : KEnvV V d) :
    Conf V × (V → ℕ) :=
  if h : ∃ l : List V, LegalW nxt D H α κ l ∧ StableW nxt D H α κ l then
    runListK nxt α κ h.choose
  else runListK nxt α κ []

/-- The sites of `D` which hold an active particle at some time of the weak stabilization. -/
def VisitedW (nxt : V → Fin d × Bool → V) (D H : Set V) (α : V →₀ ℕ) (κ : KEnvV V d) : Set V :=
  {x | x ∈ D ∧ ∃ l : List V, LegalW nxt D H α κ l ∧ 0 < actives ((runListK nxt α κ l).1 x)}

/-- A site is occupied: a sleeper or a held particle. -/
def occW (η : Conf V) (x : V) : Bool := decide (η x ≠ some 0)

/-- The number of jumps among the used instructions, killed jumps included. -/
noncomputable def jumpsW (κ : KEnvV V d) (n : V → ℕ) : ℝ≥0∞ :=
  ∑' x, (((Finset.range (n x)).filter fun i => κ.1.2 x i ≠ none).card : ℝ≥0∞)

end Weak

/-! ## 4. Least action and measurability for the weak stabilization

Any vertex type, any domain `D` and held set `H` (o.116-122 (i), (ii); o.284-290). The first
statement is for every environment; measurability is needed before any integral of these objects
means what it says. -/

/-- A legal stabilizing list dominates every legal list, gives `holdK`, and carries the visited
sites. In particular `holdK` does not depend on the chosen list. -/
def LeastWStmt : Prop :=
  ∀ (V : Type) [DecidableEq V] (d : ℕ) (nxt : V → Fin d × Bool → V) (D H : Set V) (α : V →₀ ℕ)
    (κ : KEnvV V d) (l : List V), LegalW nxt D H α κ l → StableW nxt D H α κ l →
      (∀ l', LegalW nxt D H α κ l' → ∀ x, l'.count x ≤ l.count x) ∧
      holdK nxt D H α κ = runListK nxt α κ l ∧
      ∀ x, x ∈ VisitedW nxt D H α κ ↔
        x ∈ D ∧ ∃ k ≤ l.length, 0 < actives ((runListK nxt α κ (l.take k)).1 x)

/-- Existence of a stabilizing list, membership in the visited set, and the values of `holdK` are
measurable. -/
def MeasWStmt : Prop :=
  ∀ (V : Type) [DecidableEq V] [Countable V] (d : ℕ) (nxt : V → Fin d × Bool → V) (D H : Set V)
    (α : V →₀ ℕ),
    MeasurableSet {κ : KEnvV V d | ∃ l, LegalW nxt D H α κ l ∧ StableW nxt D H α κ l} ∧
    ∀ x : V, MeasurableSet {κ : KEnvV V d | x ∈ VisitedW nxt D H α κ} ∧
      (∀ o : Option ℕ, MeasurableSet {κ : KEnvV V d | (holdK nxt D H α κ).1 x = o}) ∧
      ∀ k : ℕ, MeasurableSet {κ : KEnvV V d | (holdK nxt D H α κ).2 x = k}

/-- On a finite vertex set and with killing, a stabilizing list exists almost surely. (On an
infinite one this is false in general.) -/
def StabExistsStmt : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (d : ℕ) (nxt : V → Fin d × Bool → V) (lam r p : ℝ),
    0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (D H : Set V) (α : V →₀ ℕ), ∀ᵐ κ ∂lawKV V d lam r p,
      ∃ l, LegalW nxt D H α κ l ∧ StableW nxt D H α κ l

end ArwHighDim.Seeded
