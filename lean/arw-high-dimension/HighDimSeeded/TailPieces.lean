/-
The tail laws of the seeded theorem and the reading of the walk, cut into pieces. Definitions and
`def ... : Prop` only; nothing here is proved. A claim is named `..Goal`; the piece that proves it
is named `..Stmt` and takes what it uses as hypotheses. A `..Stmt` without hypotheses stands alone.

Compiled as the module `HighDimSeeded.TailPieces`.

Line numbers are those of polynomial.tex (SHA256 c71f7bec56b3).
-/
import HighDimSeeded.Shared

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

/-- The exponent of the number `D^B` of vertices which the coupling reaches (l.140). -/
def Bk (k : ℕ) : ℕ := 20 * (k + 3)

/-! # The walk read as a tree (the reading of part 1 of the shared file) -/

/-- The index of the jump number `n` of a stack. -/
noncomputable def jumpAt {d : ℕ} (I : ℕ → Instr d) (n : ℕ) : ℕ := Nat.nth (fun i => I i ≠ none) n

/-- A sleep instruction lies between the jumps `n - 1` and `n`. -/
noncomputable def gapBit {d : ℕ} (I : ℕ → Instr d) (n : ℕ) : Bool :=
  decide ((if n = 0 then 0 else jumpAt I (n - 1) + 1) < jumpAt I n)

/-- The direction of the jump `n`. -/
noncomputable def jumpDir {d : ℕ} (I : ℕ → Instr d) (n : ℕ) : Site d :=
  match I (jumpAt I n) with
  | some e => nbr (0 : Site d) e
  | none => 0

structure WalkSt (d : ℕ) where
  /-- jumps used at each site -/
  used : Site d → ℕ
  /-- the stored bit of each visited site -/
  bit : Site d → Option Bool
  /-- position and emitted jumps (step, retention) of each processed vertex -/
  node : ℕ → Option (Site d × List (Site d × Bool))
  mark : ℕ → Mark d

/-- Process the vertex `k`. Marks which the walk does not use are taken from `ω'`. -/
noncomputable def walkStep {d : ℕ} (seed : Bool) (κ : KEnv d) (ω' : Marks d) (s : WalkSt d)
    (k : ℕ) : WalkSt d :=
  let into : Option (Site d × Site d × Bool) :=
    if k = 0 then some (0, (ω' 0).1, (ω' 0).2.2.2)
    else (s.node (parent k)).bind fun nd =>
      (nd.2[childNo k]?).map fun e => (nd.1 + e.1, e.1, e.2)
  match into with
  | none => { s with mark := Function.update s.mark k (ω' k) }
  | some (y, e, keep) =>
    if k = 0 ∨ keep = true then
      let a : Bool := (s.bit y).getD (if seed && decide (k = 0) then false else κ.1.1 y)
      let n := s.used y
      let n' := n + a.toNat
      let b := gapBit (κ.1.2 y) n'
      let out : ℕ → Site d × Bool := fun m =>
        (jumpDir (κ.1.2 y) m, κ.2 y (jumpAt (κ.1.2 y) m))
      let prop : Bool :=
        if (s.bit y).isNone && !(seed && decide (k = 0)) then κ.1.1 y else (ω' k).2.2.1
      { used := Function.update s.used y (n' + (!b).toNat)
        bit := Function.update s.bit y (some b)
        node := Function.update s.node k
          (some (y, (if a then [out n] else []) ++ (if b then [] else [out n'])))
        mark := Function.update s.mark k (e, b, prop, if k = 0 then (ω' 0).2.2.2 else keep) }
    else { s with mark := Function.update s.mark k (e, (ω' k).2.1, (ω' k).2.2.1, false) }

/-- The marks of the tree read from the walk. -/
noncomputable def walkMarks {d : ℕ} (seed : Bool) (κ : KEnv d) (ω' : Marks d) : Marks d :=
  fun k => ((List.range (k + 1)).foldl (walkStep seed κ ω')
    ⟨fun _ => 0, fun _ => none, fun _ => none, ω'⟩).mark k

/-- Values read at adaptively chosen indices. -/
def adaptRead {ι α : Type} (f : (n : ℕ) → (Fin n → α) → ι) (ξ : ι → α) : ℕ → α
  | n => ξ (f n fun i => adaptRead f ξ i.val)
  termination_by n => n
  decreasing_by exact i.isLt

/-- Reading an i.i.d. family at adaptively chosen distinct indices gives an i.i.d. sequence. -/
def AdaptiveReadStmt : Prop :=
  ∀ (ι α : Type) [Countable ι] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : (n : ℕ) → (Fin n → α) → ι),
    (∀ v : ℕ → α, Function.Injective fun n => f n fun i => v i.val) →
      (Measure.infinitePi fun _ : ι => μ).map (adaptRead f) = Measure.infinitePi fun _ : ℕ => μ

/-- The gap form of the stacks with retention. -/
def GapLawStmt : Prop :=
  ∀ (d : ℕ) (lam p : ℝ), 0 < d → 0 < lam → p ∈ Set.Icc (0 : ℝ) 1 →
    ((Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam).prod
        (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p)).map
      (fun z (x : Site d) (n : ℕ) =>
        (gapBit (z.1 x) n, jumpDir (z.1 x) n, z.2 x (jumpAt (z.1 x) n)))
      = Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ =>
          (coin01 (sOf lam)).prod ((stepLaw d).prod (coin01 p))

/-- The marks read from the walk are i.i.d. marks. -/
def WalkMarkLawGoal : Prop :=
  ∀ (d : ℕ) (lam r p : ℝ) (seed : Bool), 0 < d → 0 < lam →
    r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 →
      Measurable (fun z : KEnv d × Marks d => walkMarks seed z.1 z.2) ∧
      ((lawK d lam r p).prod (marksLaw d lam r p)).map (fun z => walkMarks seed z.1 z.2)
        = marksLaw d lam r p

def WalkMarkLawStmt : Prop :=
  AdaptiveReadStmt → GapLawStmt → WalkMarkLawGoal

/-! ## The numbers of jumps, cut in three -/

/-- The state of the walk after the vertices below `K` are processed. -/
noncomputable def walkAfter {d : ℕ} (seed : Bool) (κ : KEnv d) (ω' : Marks d) (K : ℕ) :
    WalkSt d :=
  (List.range K).foldl (walkStep seed κ ω') ⟨fun _ => 0, fun _ => none, fun _ => none, ω'⟩

/-- Deterministic: the processed vertices of the walk are the vertices of the tree with full
history, at the same positions and with the same numbers of jumps. -/
def WalkMatchStmt : Prop :=
  ∀ (d : ℕ) (seed : Bool) (κ : KEnv d) (ω' : Marks d) (k : ℕ),
    (Alive seed ⊤ (walkMarks seed κ ω') k ↔
      ((walkAfter seed κ ω' (k + 1)).node k).isSome = true) ∧
    ∀ (y : Site d) (l : List (Site d × Bool)),
      (walkAfter seed κ ω' (k + 1)).node k = some (y, l) →
        pos (walkMarks seed κ ω') k = y ∧ emitted seed ⊤ (walkMarks seed κ ω') k = l.length

/-- The number of jumps of the site `x` after `ℓ` arrivals: the arrivals and the initial sleeper
all jump, except the last one if a sleep instruction comes before its jump. -/
noncomputable def siteJumps {d : ℕ} (seed : Bool) (κ : KEnv d) (x : Site d) (ℓ : ℕ) : ℕ :=
  if ℓ = 0 then 0 else
    ℓ + ((seedEnv seed κ).1.1 x).toNat -
      (gapBit (κ.1.2 x) (ℓ + ((seedEnv seed κ).1.1 x).toNat - 1)).toNat

/-- The arrivals at `x` if every site `y` has made `u y` jumps: the particle which starts at the
origin, and the retained jumps into `x`. -/
noncomputable def inflow {d : ℕ} (κ : KEnv d) (u : Site d →₀ ℕ) (x : Site d) : ℕ :=
  (if x = 0 then 1 else 0) + ∑ y ∈ u.support,
    ((Finset.range (u y)).filter fun i =>
      y + jumpDir (κ.1.2 y) i = x ∧ κ.2 y (jumpAt (κ.1.2 y) i) = true).card

/-- `u` solves the equations of the numbers of jumps. -/
def IsOdo {d : ℕ} (seed : Bool) (κ : KEnv d) (u : Site d →₀ ℕ) : Prop :=
  ∀ x, u x = siteJumps seed κ x (inflow κ u x)

/-- The least total number of jumps of a finite solution, and `⊤` if there is none. -/
noncomputable def minJumps {d : ℕ} (seed : Bool) (κ : KEnv d) : ℝ≥0∞ :=
  ⨅ (u : Site d →₀ ℕ) (_ : IsOdo seed κ u), ((u.sum fun _ n => n : ℕ) : ℝ≥0∞)

/-- Deterministic: the tree read from the walk has the least number of jumps, and if that number
is finite the positions of the tree are the sites at which something arrives. -/
def OdoTreeGoal : Prop :=
  ∀ (d : ℕ) (seed : Bool) (κ : KEnv d) (ω' : Marks d),
    jumpTotal seed ⊤ (walkMarks seed κ ω') = minJumps seed κ ∧
    (minJumps seed κ ≠ ⊤ → ∃ u : Site d →₀ ℕ, IsOdo seed κ u ∧
      ((u.sum fun _ n => n : ℕ) : ℝ≥0∞) = minJumps seed κ ∧
      ∀ x, 0 < inflow κ u x ↔
        ∃ k, Alive seed ⊤ (walkMarks seed κ ω') k ∧ pos (walkMarks seed κ ω') k = x)

def OdoTreeStmt : Prop :=
  WalkMatchStmt → OdoTreeGoal

/-- Deterministic: the walk on `ℤ^d` has the same number of jumps, and at a finite solution of
that size the visited sites are those at which something arrives (least action, site by site). -/
def OdoStackGoal : Prop :=
  ∀ (d : ℕ) (seed : Bool) (κ : KEnv d), (∀ x : Site d, {i | κ.1.2 x i ≠ none}.Infinite) →
    (JK nbr (Finsupp.single 0 1) (seedEnv seed κ) : ℝ≥0∞) = minJumps seed κ ∧
    ∀ u : Site d →₀ ℕ, IsOdo seed κ u → ((u.sum fun _ n => n : ℕ) : ℝ≥0∞) = minJumps seed κ →
      ∀ x, x ∈ VisitedK nbr (Finsupp.single 0 1) (seedEnv seed κ) ↔ 0 < inflow κ u x

def OdoStackStmt : Prop :=
  LeastWStmt → OdoStackGoal

/-- Deterministic: the numbers of jumps agree. -/
def WalkJumpStmt : Prop :=
  ∀ (d : ℕ) (seed : Bool) (κ : KEnv d) (ω' : Marks d), 0 < d →
    (∀ x : Site d, {i | κ.1.2 x i ≠ none}.Infinite) →
      jumpTotal seed ⊤ (walkMarks seed κ ω')
        = (JK nbr (Finsupp.single 0 1) (seedEnv seed κ) : ℝ≥0∞)

/-- Almost surely the ranges agree (both infinite or both finite). -/
def WalkRangeGoal : Prop :=
  ∀ (d : ℕ) (lam r p : ℝ) (seed : Bool), 0 < d → 0 < lam →
    r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 →
      ∀ᵐ z ∂(lawK d lam r p).prod (marksLaw d lam r p),
        newCount seed ⊤ (walkMarks seed z.1 z.2)
            = (RK nbr (Finsupp.single 0 1) (seedEnv seed z.1) : ℝ≥0∞) ∧
          jumpTotal seed ⊤ (walkMarks seed z.1 z.2)
            = (JK nbr (Finsupp.single 0 1) (seedEnv seed z.1) : ℝ≥0∞)

def WalkRangeStmt : Prop :=
  OdoTreeGoal → OdoStackGoal → WalkRangeGoal

/-- Measurability of the range and the number of jumps. -/
def MeasRKGoal : Prop :=
  ∀ (d : ℕ) (α : Site d →₀ ℕ), Measurable (RK nbr α : KEnv d → ℕ∞) ∧
    Measurable (JK nbr α : KEnv d → ℕ∞)

def MeasRKStmt : Prop :=
  MeasWStmt → MeasRKGoal

/-- The counts of the tree of any depth are measurable. -/
def MeasTreeStmt : Prop :=
  ∀ (d : ℕ) (seed : Bool) (h : ℕ∞), Measurable (newCount seed h : Marks d → ℝ≥0∞) ∧
    Measurable (jumpTotal seed h : Marks d → ℝ≥0∞)

def WalkReadingAsmStmt : Prop :=
  WalkMarkLawGoal → AdaptiveReadStmt → GapLawStmt → WalkJumpStmt → WalkRangeGoal → MeasRKGoal → MeasTreeStmt →
    WalkReadingStmt

/-! # The walk is the tree with full history -/

/-- The walk is the tree with full history. -/
def WalkTreeGoal : Prop :=
  ∀ (d : ℕ) (lam r : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    (law d lam r).map (fun ω => ((R ω : ℝ≥0∞), (J ω : ℝ≥0∞)))
      = (marksLaw d lam r 1).map (fun ω => (newCount true ⊤ ω, jumpTotal true ⊤ ω))

def WalkTreeStmt : Prop :=
  WalkReadingStmt → WalkTreeGoal

/-! # The model (l.122-139) -/

/-- The eigen-data used below. `V` vanishes on states with empty frontier. -/
def PerronData (lam : ℝ) (h d : ℕ) (r γ : ℝ) (V : State h → ℝ) : Prop :=
  0 < γ ∧ (matAt lam h r 1 (tauOf d)).mulVec V = γ • V ∧
  (∀ t, stateWidth t / 2 ≤ V t ∧ V t ≤ 2 * stateWidth t) ∧
  (∀ i ≤ 2 * h, 1 / 2 ≤ γ ^ i ∧ γ ^ i ≤ 2)

/-- Simple eigenvalue near `1` with an eigenvector near `W`. -/
def PerronGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h → ∃ (ρ : ℝ) (d₀ : ℕ), 0 < ρ ∧
    ∃ (γ : ℕ → ℝ → ℝ) (V : ℕ → ℝ → State h → ℝ),
      (∀ d, d₀ ≤ d → ∀ r, |r - sOf lam| ≤ ρ → PerronData lam h d r (γ d r) (V d r)) ∧
      (∀ d, d₀ ≤ d → ∀ r, |r - sOf lam| ≤ ρ → ∀ γ' V', PerronData lam h d r γ' V' →
        γ' = γ d r) ∧
      ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 (sOf lam)) →
        Tendsto (fun d => γ d (r d)) atTop (𝓝 1) ∧
          ∀ t, Tendsto (fun d => V d (r d) t) atTop (𝓝 (stateWidth t))

/-! ## The eigenvalue, cut in four -/

/-- The entries of `M_h` are nonnegative, and a state with empty frontier has only children with
empty frontier. -/
def PerronZeroStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h →
    (∀ d : ℕ, 2 ^ (h + 1) ≤ d → ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t t' : State h,
      0 ≤ matAt lam h r 1 (tauOf d) t t') ∧
    ∀ (r τ : ℝ) (t t' : State h), stateWidth t = 0 → stateWidth t' ≠ 0 →
      matAt lam h r 1 τ t t' = 0

/-- The simple eigenvalue near `1` of a family of matrices whose `h`-th power at the base point
`(s, 0)` is a projection of rank one, with its right eigenvector. -/
def PerronSolveStmt : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (h : ℕ), 0 < h →
    ∀ (A : ℝ → ℝ → Matrix S S ℝ) (s : ℝ) (w ν : S → ℝ),
    (∀ t t', ContDiff ℝ 1 fun x : ℝ × ℝ => A x.1 x.2 t t') →
    A s 0 ^ h = Matrix.vecMulVec w ν → (A s 0).mulVec w = w → ν ⬝ᵥ w = 1 → (∀ t, 0 ≤ w t) →
    (∀ r τ t t', w t = 0 → w t' ≠ 0 → A r τ t t' = 0) →
    ∃ (γ : ℝ → ℝ → ℝ) (V : ℝ → ℝ → S → ℝ),
      ContinuousAt (fun x : ℝ × ℝ => γ x.1 x.2) (s, 0) ∧
      ContinuousAt (fun x : ℝ × ℝ => V x.1 x.2) (s, 0) ∧
      γ s 0 = 1 ∧ V s 0 = w ∧
      ∀ᶠ x in 𝓝 ((s, 0) : ℝ × ℝ),
        (A x.1 x.2).mulVec (V x.1 x.2) = γ x.1 x.2 • V x.1 x.2 ∧ ∀ t, w t = 0 → V x.1 x.2 t = 0

/-- An eigenvector of a nonnegative matrix which lies between `w / 2` and `2 w` determines the
eigenvalue. -/
def PerronUniqueStmt : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Matrix S S ℝ) (w V V' : S → ℝ) (γ γ' : ℝ),
    (∀ t t', 0 ≤ A t t') → (∀ t, 0 ≤ w t) → (∃ t, w t ≠ 0) →
    (∀ t, w t / 2 ≤ V t ∧ V t ≤ 2 * w t) → (∀ t, w t / 2 ≤ V' t ∧ V' t ≤ 2 * w t) →
    0 < γ → 0 < γ' → A.mulVec V = γ • V → A.mulVec V' = γ' • V' → γ' = γ

def PerronAsmStmt : Prop :=
  PerronZeroStmt → PerronSolveStmt → PerronUniqueStmt → StateRankStmt → PerronGoal

/-- `r_h` is the root of `γ_h = 1`, and `∂_r γ_h → 1`. -/
def RhRootGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h →
    Tendsto (fun d => rh d lam h) atTop (𝓝 (sOf lam)) ∧
    (∀ᶠ d in atTop, ∀ γ V, PerronData lam h d (rh d lam h) γ V → γ = 1) ∧
    ∀ (ε : ℕ → ℝ) (γ : ℕ → ℝ) (V : ℕ → State h → ℝ), Tendsto ε atTop (𝓝 0) →
      (∀ᶠ d in atTop, ε d ≠ 0 ∧ PerronData lam h d (rh d lam h + ε d) (γ d) (V d)) →
        Tendsto (fun d => (γ d - 1) / ε d) atTop (𝓝 1)

def RhRootStmt : Prop :=
  PerronGoal → TreeChainStmt → StateRankStmt → RhRootGoal

/-! ## The branching tree of states -/

/-- The two children of a vertex. -/
def Off (S : Type) := Option S × Option S

instance (S : Type) : MeasurableSpace (Off S) := ⊤
instance (h : ℕ) : MeasurableSpace (Option (State h)) := ⊤

/-- The type of the vertex `k` of the heap, when the root has type `t₀`. -/
def gwType {S : Type} (t₀ : S) (ξ : ℕ → S → Off S) : ℕ → Option S
  | 0 => some t₀
  | k + 1 => (gwType t₀ ξ (parent (k + 1))).bind fun t =>
      if childNo (k + 1) = 0 then (ξ (parent (k + 1)) t).1 else (ξ (parent (k + 1)) t).2
  termination_by k => k
  decreasing_by unfold parent; omega

/-- Independent offspring with the weights `off`. -/
noncomputable def gwLaw {S : Type} [Fintype S] [DecidableEq S]
    (off : S → Option S × Option S → ℝ) : Measure (ℕ → S → Off S) :=
  Measure.infinitePi fun _ : ℕ => Measure.pi fun t : S =>
    ∑ c : Option S × Option S, ENNReal.ofReal (off t c) • Measure.dirac (α := Off S) c

/-- The heap indices of the generation `n`. -/
def genSet (n : ℕ) : Finset ℕ := Finset.Ico (2 ^ n - 1) (2 ^ (n + 1) - 1)

/-- The sum of `f` over the vertices of the generation `n`. -/
noncomputable def genSum {S : Type} (t₀ : S) (ξ : ℕ → S → Off S) (f : S → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ genSet n, (gwType t₀ ξ k).elim 0 f

/-- Offspring weights are probability weights. -/
def IsOff {S : Type} [Fintype S] [DecidableEq S] (off : S → Option S × Option S → ℝ) : Prop :=
  (∀ t c, 0 ≤ off t c) ∧ ∀ t, ∑ c, off t c = 1

/-- The child `w` of the root of a forest, as a state. -/
noncomputable def childSt {h : ℕ} (F : Forest h) (w : ℕ) : Option (State h) :=
  if (F (w + 1)).isSome = true then
    if hc : IsState (canon F (subIx w)) then some ⟨_, hc⟩ else none
  else none

open scoped Classical in
/-- The offspring weights of the model, at `p = 1` and general `p`. -/
noncomputable def offAt (lam : ℝ) (h : ℕ) (r p τ : ℝ) (t : State h)
    (c : Option (State h) × Option (State h)) : ℝ :=
  ev (explore lam (fun F => if (childSt F 0, childSt F 1) = c then 1 else 0)
    (List.range' (2 ^ h - 1) (2 ^ h)) (ofState t.1)) r p τ

open scoped Classical in
/-- The subtree of `v` in the tree of `Model.lean` through relative depth `m - 1`, with its axes
renumbered in the order of first appearance. -/
noncomputable def vraw {d : ℕ} (m : ℕ) (seed : Bool) (h : ℕ) (ω : Marks d) (v : ℕ) : Forest h :=
  fun j =>
    let sub : ℕ → ℕ := fun i => i + v * 2 ^ gen i
    let ex : ℕ → Prop := fun i => Alive seed h ω (sub i)
    let e : ℕ → Site d := fun i => (ω (sub i)).1
    let same : ℕ → ℕ → Prop := fun i i' => e i = e i' ∨ e i = -e i'
    if j < 2 ^ m - 1 ∧ ex j then
      let cand := (Finset.range (j + 1)).filter fun i => i ≠ 0 ∧ ex i ∧ same i j
      let i0 := if hs : cand.Nonempty then cand.min' hs else j
      let used := ((Finset.range i0).filter fun i => i ≠ 0 ∧ ex i ∧
        ∀ i' < i, i' ≠ 0 → ex i' → ¬ same i' i).card
      some (if j = 0 then (0, true) else (Fin.ofNat (2 ^ (h + 1)) used, decide (e j = e i0)),
        (data seed h ω (sub j)).2, (ω (sub j)).2.1,
        decide (IsNew seed h ω (sub j)),
        decide (Alive seed h ω (2 * sub j + 1)), decide (Alive seed h ω (2 * sub j + 2)))
    else none

open scoped Classical in
/-- The state of the vertex `v`, if `v` exists. -/
noncomputable def vstate {d : ℕ} (seed : Bool) (h : ℕ) (ω : Marks d) (v : ℕ) :
    Option (State h) :=
  let raw : RawState h := fun j => vraw h seed h ω v j.val
  if Alive seed h ω v then if hc : IsState raw then some ⟨raw, hc⟩ else none else none

open scoped Classical in
/-- The probability that the arrivals of the last generation turn the forest `F` into `G`. -/
noncomputable def newWeight (lam : ℝ) (h : ℕ) (r p τ : ℝ) (F G : Forest h) : ℝ :=
  ev (explore lam (fun F' => if F' = G then 1 else 0) (List.range' (2 ^ h - 1) (2 ^ h)) F) r p τ

/-- Deterministic: states exist exactly at existing vertices, and the states of the children are
read from the subtree of depth one more. -/
def VStepStmt : Prop :=
  ∀ (d : ℕ) (seed : Bool) (h : ℕ) (ω : Marks d) (v : ℕ), 1 ≤ h → 2 ^ (h + 1) ≤ d →
    ((vstate seed h ω v).isSome = true ↔ Alive seed h ω v) ∧
    (Alive seed h ω v → ∀ w : Fin 2,
      childSt (vraw (h + 1) seed h ω v) w.val = vstate seed h ω (2 * v + 1 + w.val))

open scoped Classical in
/-- Probability: given the generations below `n + h`, the new arrivals under the vertices of the
generation `n` are independent, with the weights of `explore`. -/
def VLawStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∀ d : ℕ, 2 ^ (h + 1) ≤ d →
    ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ (seed : Bool) (n : ℕ)
      (A : Set (Marks d)), MeasurableSet A →
      (∀ ω ω' : Marks d, (∀ k < 2 ^ (n + h) - 1, ω k = ω' k) → (ω ∈ A ↔ ω' ∈ A)) →
      ∀ f : ℕ → Forest h,
        (marksLaw d lam r p).real
            (A ∩ {ω | ∀ v ∈ genSet n, Alive seed h ω v → vraw (h + 1) seed h ω v = f v})
          = ∫ ω in A, (∏ v ∈ genSet n, if Alive seed h ω v then
              newWeight lam h r p (tauOf d) (vraw h seed h ω v) (f v) else 1) ∂marksLaw d lam r p

/-- The state of the root has the initial law. -/
def InitLawStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∀ d : ℕ, 2 ^ (h + 1) ≤ d →
    ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ (seed : Bool) (t : State h),
      (marksLaw d lam r p).real {ω | vstate seed h ω 0 = some t}
        = initAt lam h seed r p (tauOf d) t

/-- The tree of `Model.lean`, read through its states, is the branching tree with offspring
`offAt` and initial law `initAt`. -/
def StateTreeStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∀ d : ℕ, 2 ^ (h + 1) ≤ d →
    ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ seed : Bool,
      IsOff (offAt lam h r p (tauOf d)) ∧
      (∀ t t', matAt lam h r p (tauOf d) t t' = ∑ c, offAt lam h r p (tauOf d) t c *
        ((if c.1 = some t' then 1 else 0) + (if c.2 = some t' then 1 else 0))) ∧
      (marksLaw d lam r p).map (fun ω k => vstate seed h ω k)
        = ∑ t : State h, ENNReal.ofReal (initAt lam h seed r p (tauOf d) t) •
            (gwLaw (offAt lam h r p (tauOf d))).map (fun ξ k => gwType t ξ k)

def StateTreeAsmStmt : Prop :=
  VStepStmt → VLawStmt → InitLawStmt → StateTreeStmt

/-- Means of the branching tree of states. -/
def TreeChainPieceStmt : Prop :=
  StateTreeStmt → TreeChainStmt

/-! # Coupling and tails (l.140-188) -/

/-- A simple random walk of length at least `2j` is at a given point with probability at most
`C D^{-j}`. -/
def PointBoundStmt : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ n : ℕ, 2 * j ≤ n →
    ∀ x : Site d, (Measure.pi fun _ : Fin n => stepLaw d).real {e | ∑ i, e i = x}
      ≤ C / (d : ℝ) ^ j

open scoped Classical in
/-- The number of existing vertices before `k`. -/
noncomputable def rankA {d : ℕ} (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun j => Alive seed h ω j).card

/-- Lemma `pol:lem:couple`: the first `D^B` processed vertices agree. -/
def CoupleGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ d in atTop, ∀ r, |r - sOf lam| ≤ ρ → ∀ seed : Bool,
      (marksLaw d lam r 1).real {ω | ∃ v, Alive seed h ω v ∧ rankA seed h ω v < (2 * d) ^ Bk k ∧
        (data seed ⊤ ω v ≠ data seed h ω v ∨ ¬ (IsNew seed ⊤ ω v ↔ IsNew seed h ω v))}
      ≤ tauOf d ^ (2 * k + 1)

/-! ## The coupling, cut in three -/

/-- Two of the first `N` vertices are at one position, and the depth-`h` rule does not see it. -/
def BadPair {d : ℕ} (seed : Bool) (h N : ℕ) (ω : Marks d) : Prop :=
  ∃ j v, j < v ∧ Alive seed h ω j ∧ Alive seed h ω v ∧ rankA seed h ω v < N ∧
    pos ω j = pos ω v ∧ ¬ Below (top h v) j

/-- Deterministic: without such a pair the two depths agree on the first `N` vertices. -/
def CoupleDetStmt : Prop :=
  ∀ (d : ℕ) (seed : Bool) (h N : ℕ) (ω : Marks d), ¬ BadPair seed h N ω →
    ∀ v, Alive seed h ω v → rankA seed h ω v < N →
      data seed ⊤ ω v = data seed h ω v ∧ (IsNew seed ⊤ ω v ↔ IsNew seed h ω v)

/-- The vertex number `w` of the generation `m` of the subtree of `c`. -/
def descIx (c m w : ℕ) : ℕ := (c + 1) * 2 ^ m + w - 1

/-- Deterministic: such a pair gives a coincidence across `h / 2` generations of steps below a
vertex `c`, either with an older vertex or with a vertex below another `c'` of the same
generation. -/
def CutCoverStmt : Prop :=
  ∀ (d : ℕ) (seed : Bool) (h N : ℕ) (ω : Marks d), 2 ∣ h → BadPair seed h N ω →
    ∃ c, Alive seed h ω c ∧ rankA seed h ω c < N ∧ ∃ w < 2 ^ (h / 2),
      (∃ j, Alive seed h ω j ∧ rankA seed h ω j < N ∧ gen j ≤ gen c ∧
        pos ω j = pos ω (descIx c (h / 2) w)) ∨
      ∃ c', c' ≠ c ∧ gen c' = gen c ∧ Alive seed h ω c' ∧ rankA seed h ω c' < N ∧
        ∃ m ≤ h / 2, ∃ w' < 2 ^ m, pos ω (descIx c' m w') = pos ω (descIx c (h / 2) w)

/-- Such pairs are rare. -/
def CutProbGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∀ᶠ d in atTop, ∀ (r : ℝ) (seed : Bool),
      (marksLaw d lam r 1).real {ω | BadPair seed h ((2 * d) ^ Bk k) ω} ≤ tauOf d ^ (2 * k + 1)

def CutProbStmt : Prop :=
  PointBoundStmt → CutCoverStmt → CutProbGoal

/-- `e^{-zX}` with `e^{-∞} = 0`. -/
noncomputable def expNeg (z : ℝ) (X : ℝ≥0∞) : ℝ := if X = ⊤ then 0 else Real.exp (-z * X.toReal)

/-- The left eigenvector, the quadratic term `ℓ B(V,V) = su` and the projected equation
(l.158-171), stated for the vector `q_z = 1 - E e^{-z · size}` of one state. `V → W` fixes the
normalization of `V`: without it the quadratic relation is false. -/
def ProjectedGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h →
    ∀ (r : ℕ → ℝ) (γ : ℕ → ℝ) (V : ℕ → State h → ℝ) (z : ℕ → ℝ),
      Tendsto r atTop (𝓝 (sOf lam)) → Tendsto z atTop (𝓝 0) → (∀ d, 0 ≤ z d) →
      (∀ᶠ d in atTop, PerronData lam h d (r d) (γ d) (V d)) →
      (∀ t, Tendsto (fun d => V d t) atTop (𝓝 (stateWidth t))) →
      let q : ℕ → State h → ℝ := fun d t => ∫ ξ, 1 - expNeg (z d)
          (∑' n : ℕ, ENNReal.ofReal (genSum t ξ (fun _ => 1) n))
        ∂gwLaw (offAt lam h (r d) 1 (tauOf d))
      (∀ t, Tendsto (fun d => q d t) atTop (𝓝 0)) ∧
      ∃ v : ℕ → ℝ, (∀ᶠ d in atTop, 0 ≤ v d) ∧ Tendsto v atTop (𝓝 0) ∧
        (∀ η > 0, ∀ᶠ d in atTop, ∀ t, |q d t - v d * V d t| ≤ η * v d + (2 : ℝ) ^ (h + 2) * z d) ∧
        (∀ η > 0, ∀ᶠ d in atTop,
          |sOf lam * uOf lam * v d ^ 2 - z d - (γ d - 1) * v d| ≤ η * (z d + v d ^ 2)) ∧
        ∀ᶠ d in atTop, z d = 0 → 1 < γ d → 0 < v d

/-! ## The projected equation, cut in six -/

/-- `q_z(t) = 1 - E e^{-z · size}` for the branching tree started at `t`. -/
noncomputable def gwQ {S : Type} [Fintype S] [DecidableEq S]
    (off : S → Option S × Option S → ℝ) (z : ℝ) (t : S) : ℝ :=
  ∫ ξ, 1 - expNeg z (∑' n : ℕ, ENNReal.ofReal (genSum t ξ (fun _ => 1) n)) ∂gwLaw off

/-- The mean over the children of `t` of the product of `1 - f`. -/
noncomputable def gwG {S : Type} [Fintype S] [DecidableEq S]
    (off : S → Option S × Option S → ℝ) (f : S → ℝ) (t : S) : ℝ :=
  ∑ c : Option S × Option S, off t c * ((1 - c.1.elim 0 f) * (1 - c.2.elim 0 f))

/-- The fixed point equation of `q_z` (l.166). -/
def GWFixStmt : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (off : S → Option S × Option S → ℝ), IsOff off →
    ∀ z : ℝ, 0 ≤ z → ∀ t, 0 ≤ gwQ off z t ∧ gwQ off z t ≤ 1 ∧
      gwQ off z t = 1 - Real.exp (-z) * gwG off (gwQ off z) t

/-- The survival probability is the largest solution: it is above every subsolution. -/
def GWMaxStmt : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (off : S → Option S × Option S → ℝ), IsOff off →
    ∀ f : S → ℝ, (∀ t, 0 ≤ f t ∧ f t ≤ 1) → (∀ t, f t ≤ 1 - gwG off f t) →
      ∀ t, f t ≤ gwQ off 0 t

/-- The left eigenvector of the simple eigenvalue near `1`, and the inverse of `γ - A` on its
complement, for matrices near one whose `h`-th power is a projection of rank one. -/
def LeftSolveStmt : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (h : ℕ), 0 < h →
    ∀ (A₀ : Matrix S S ℝ) (w ν : S → ℝ),
    A₀ ^ h = Matrix.vecMulVec w ν → A₀.mulVec w = w → ν ⬝ᵥ w = 1 →
    ∀ (A : ℕ → Matrix S S ℝ) (γ : ℕ → ℝ) (V : ℕ → S → ℝ),
      Tendsto A atTop (𝓝 A₀) → Tendsto γ atTop (𝓝 1) → Tendsto V atTop (𝓝 w) →
      (∀ᶠ n in atTop, (A n).mulVec (V n) = γ n • V n) →
      ∃ (ℓ : ℕ → S → ℝ) (C : ℝ), Tendsto ℓ atTop (𝓝 ν) ∧
        ∀ᶠ n in atTop, Matrix.vecMul (ℓ n) (A n) = γ n • ℓ n ∧ ℓ n ⬝ᵥ V n = 1 ∧
          (∀ x : S → ℝ, ℓ n ⬝ᵥ x = 0 → ‖x‖ ≤ C * ‖γ n • x - (A n).mulVec x‖) ∧
          ((∀ t t', 0 ≤ A n t t') → (∀ t, 0 ≤ w t) → ∀ t, 0 ≤ ℓ n t)

/-- At the critical point the tree of states dies. -/
def CritDiesGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h → ∀ f : State h → ℝ, (∀ t, 0 ≤ f t ∧ f t ≤ 1) →
    (∀ t, f t = 1 - gwG (offAt lam h (sOf lam) 1 0) f t) → ∀ t, f t = 0

def CritDiesStmt : Prop :=
  StateTreeStmt → StateRankStmt → CritDiesGoal

/-- The quadratic term `ν B(W, W) = s u` (l.159). -/
def QuadIdStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h →
    ∑ t : State h, initAt lam h false (sOf lam) 1 0 t *
      ∑ c : Option (State h) × Option (State h), offAt lam h (sOf lam) 1 0 t c *
        (c.1.elim 0 stateWidth * c.2.elim 0 stateWidth)
      = sOf lam * uOf lam

def ProjectedAsmStmt : Prop :=
  PerronZeroStmt → GWFixStmt → GWMaxStmt → LeftSolveStmt → CritDiesGoal → QuadIdStmt →
    StateRankStmt → StateTreeStmt → PerronGoal → ProjectedGoal

/-! ## The Laplace transform and the tails -/

/-- The Laplace transform of the size of the truncated tree on the scale `n`. -/
def BranchLaplaceGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h →
    ∀ (n : ℕ → ℕ), Tendsto n atTop atTop →
    ∀ (r : ℕ → ℝ) (a : ℝ), Tendsto (fun d => Real.sqrt (n d) * (r d - rh d lam h)) atTop (𝓝 a) →
    ∀ t : ℝ, 0 < t →
      Tendsto (fun d => Real.sqrt (n d) *
          ∫ ω, 1 - expNeg (t / n d) (jumpTotal true h ω) ∂marksLaw d lam (r d) 1)
        atTop (𝓝 ((a + Real.sqrt (a ^ 2 + 4 * sOf lam * uOf lam * t)) / (2 * sOf lam)))

def BranchLaplaceStmt : Prop :=
  ProjectedGoal → PerronGoal → RhRootGoal → StateTreeStmt → StateRankStmt → BranchLaplaceGoal

/-- The continuity theorem for the tail measures, with `∫ (1 - e^{-ty}) dμ_a = F(t)`
(l.181-187). No property of the walk enters. -/
def ContinuityStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ a : ℝ, ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
    ∀ μ : ℕ → Measure ℝ≥0∞, (∀ d, IsProbabilityMeasure (μ d)) →
    (∀ t : ℝ, 0 < t → Tendsto (fun d => Real.sqrt (n d) * ∫ X, 1 - expNeg (t / n d) X ∂μ d)
      atTop (𝓝 ((a + Real.sqrt (a ^ 2 + 4 * sOf lam * uOf lam * t)) / (2 * sOf lam)))) →
    ∀ x : ℝ, 0 < x →
      Tendsto (fun d => Real.sqrt (n d) * (μ d).real {X | ENNReal.ofReal (x * n d) ≤ X})
        atTop (𝓝 (tailLimit lam a x))

/-- The tails of the number of jumps. -/
def TailJGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h →
    ∀ (n : ℕ → ℕ), Tendsto n atTop atTop → (∀ᶠ d in atTop, (n d : ℝ) ≤ (2 * d : ℝ) ^ (2 * k)) →
    ∀ (r : ℕ → ℝ) (a : ℝ), Tendsto (fun d => Real.sqrt (n d) * (r d - rh d lam h)) atTop (𝓝 a) →
    ∀ x : ℝ, 0 < x →
      Tendsto (fun d => Real.sqrt (n d) *
          (law d lam (r d)).real {ω | ENNReal.ofReal (x * n d) ≤ (J ω : ℝ≥0∞)})
        atTop (𝓝 (tailLimit lam a x))

def TailJStmt : Prop :=
  BranchLaplaceGoal → CoupleGoal → ContinuityStmt → WalkTreeGoal → RhRootGoal → TailJGoal

/-- The range: `R ≤ 1 + J`, and few visits repeat (l.188). -/
def TailRStmt : Prop :=
  TailJGoal → BranchLaplaceGoal → CoupleGoal → ContinuityStmt → WalkTreeGoal → RhRootGoal →
    TailStatement

end ArwHighDim.Seeded
