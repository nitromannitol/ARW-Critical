/-
Second cut of the row `LocalStmt` (o.462-480, `lem:localmean`).

The exploration is driven by independent draws, one for each toppling, and every accepted vertex
leaves a record `(site, vertex, (old bit, new bit, jumps with their retention))`. The state of a
record is read off the list of records.

  `LazyStmt`         the records of the exploration on the torus have the law of the driven ones
  `RecordStmt`       what every run of the driven exploration satisfies
  `RewardStmt`       the sets with close first vertices, as a sum over the records
  `RewardCountStmt`  the reward of a state is a polynomial in `(z, p, τ)` and is `O(τ³)`
  `SolveStmt`        `V - M V + a F = f`, `π V = 0`, with `a = N / Δ` and `|V| ≤ C τ³`
  `IdealStmt`        on the tree without deferrals the root has the law `π` and the children `M`
  `RootStmt`         the mean of `V` over the roots of the epochs
  `ChildStmt`        the mean of `Σ_children V - M V` over the records
`localPiece_of_cut` proves `LocalPiece`.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Cuts.Rules
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-! ## The exploration driven by independent draws -/

/-- What one toppling does: the sleeper before, the sleeper after, and its jumps in order, each
with its retention. -/
abbrev Out (d : ℕ) := Bool × Bool × List ((Fin d × Bool) × Bool)

/-- An accepted vertex: its site, its address and its toppling. -/
abbrev Rec (d n : ℕ) := Torus d n × Vtx × Out d

/-- One draw: the initial bit of an unused site, the new bit, and two jumps with retention. -/
abbrev Drw (d : ℕ) := Bool × TreeDatum d

/-- Independent draws. -/
noncomputable def drwLaw (d : ℕ) (lam r p : ℝ) : Measure (ℕ → Drw d) :=
  Measure.infinitePi fun _ => (coin r).prod
    ((coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 =>
      (((2 * d : ℕ) : ℝ≥0∞)⁻¹ • ∑ e : Fin d × Bool, Measure.dirac e).prod (coin01 p)))

/-- The start: nothing is recorded. The bits of `Exp.start` are never read. -/
noncomputable def dstart (α : Torus d n →₀ ℕ) : Exp d n × List (Rec d n) :=
  (Exp.start α (fun _ => false), [])

open scoped Classical in
/-- The toppling of the next draw at `y`. The index of the draw is the number of topplings so far.
The sleeper before is the stored one at a used site and a fresh one at an unused site. -/
noncomputable def dout (g : ℕ → Drw d) (E : Exp d n) (y : Torus d n) : Out d :=
  let D := g (∑ x, E.cnt x)
  let old : Bool := if E.used y then decide (E.conf y = none) else D.1
  (old, D.2.1, ((List.finRange 2).take (1 + old.toNat - D.2.1.toNat)).map D.2.2)

/-- The sites to which the retained jumps of a toppling at `y` go. -/
def targets (y : Torus d n) (o : Out d) : List (Torus d n) :=
  (o.2.2.filter fun j => j.2).map fun j => tstep y j.1

open scoped Classical in
/-- `Exp.step`, with the topplings taken from the draws and every accepted vertex recorded. -/
noncomputable def dstep (g : ℕ → Drw d) (H : ℕ) (P : Exp d n × List (Rec d n)) :
    Exp d n × List (Rec d n) :=
  let E := P.1
  match E.queue with
  | (y, w) :: rest =>
    let o := dout g E y
    let conf := Function.update E.conf y (if o.2.1 then none else some 0)
    let cnt := Function.update E.cnt y (E.cnt y + 1)
    if E.forest then
      if E.accepts H y w then
        ({ E with
            conf := conf, cnt := cnt
            queue := rest ++ (targets y o).mapIdx fun i z => (z, (w.1, w.2 ++ [i]))
            acc := E.acc ++ [(y, w)] }, P.2 ++ [(y, w, o)])
      else ({ E with queue := rest, dfr := E.dfr ++ [y], defer := E.defer + 1 }, P.2)
    else
      ({ E with
          conf := conf, cnt := cnt
          queue := rest ++ ((targets y o).filter fun z => decide (E.used z)).map fun z => (z, w)
          bdry := E.bdry ++ (targets y o).filter fun z => !decide (E.used z) }, P.2)
  | [] =>
    if E.forest then
      ({ E with forest := false, queue := E.dfr.map fun y => (y, (0, [])), dfr := [] }, P.2)
    else if E.bdry = [] then P
    else
      ({ E with
          forest := true
          queue := E.bdry.dedup.mapIdx fun i y => (y, (E.trees + i, []))
          dfr := E.bdry.diff E.bdry.dedup
          bdry := []
          trees := E.trees + E.bdry.dedup.length }, P.2)

open scoped Classical in
/-- The finished driven exploration (the start if it does not finish). -/
noncomputable def drun (α : Torus d n →₀ ℕ) (H : ℕ) (g : ℕ → Drw d) :
    Exp d n × List (Rec d n) :=
  if h : ∃ N, ((dstep g H)^[N] (dstart α)).1.done then (dstep g H)^[Nat.find h] (dstart α)
  else dstart α

/-- What is observed: the records and the number of deferred deliveries. -/
noncomputable def obsD (α : Torus d n →₀ ℕ) (H : ℕ) (g : ℕ → Drw d) : List (Rec d n) × ℕ :=
  ((drun α H g).2, (drun α H g).1.defer)

/-! ## The state of a record -/

/-- The index, among the retained jumps, of the jump in the slot `k`. -/
def rankO (o : Out d) (k : ℕ) : ℕ := ((o.2.2.take k).filter fun j => j.2).length

/-- The jump of the slot `k` exists and is retained. -/
def keptO (o : Out d) (k : ℕ) : Bool := (o.2.2[k]?).any fun j => j.2

/-- The record of the child of `v` through the slot `k`. -/
def childR (l : List (Rec d n)) (v : Rec d n) (k : ℕ) : Option (Rec d n) :=
  if keptO v.2.2 k then
    l.find? fun c => decide (c.2.1 = (v.2.1.1, v.2.1.2 ++ [rankO v.2.2 k]))
  else none

/-- The record at the heap number `k` below `q`, with the jump which leads to it. -/
def heapR (l : List (Rec d n)) (q : Rec d n) : ℕ → Option (Rec d n × Option (Fin d × Bool))
  | 0 => some (q, none)
  | k + 1 => (heapR l q (parent (k + 1))).bind fun v =>
      (childR l v.1 (childNo (k + 1))).map fun c =>
          (c, (v.1.2.2.2.2[childNo (k + 1)]?).map Prod.fst)
  termination_by k => k
  decreasing_by unfold parent; omega

/-- The axes of the jumps which lead to the vertices below `q`. -/
def axesR (l : List (Rec d n)) (q : Rec d n) (H : ℕ) : Finset (Fin d) :=
  (Finset.range (2 ^ H - 1)).biUnion fun k =>
    ((heapR l q k).bind fun v => v.2).elim ∅ fun e => {e.1}

/-- A jump as a step: the axis is replaced by its rank among the axes in use. -/
def stepR (H : ℕ) (A : Finset (Fin d)) : Option (Fin d × Bool) → Step H
  | none => (0, true)
  | some e => (Fin.ofNat (2 ^ (H + 1)) (A.filter (· < e.1)).card, e.2)

/-- `v` is the first record at its site. -/
def isFirstR (l : List (Rec d n)) (v : Rec d n) : Bool :=
  decide ((l.find? fun c => decide (c.1 = v.1)).map (fun c => c.2.1) = some v.2.1)

/-- The vertices below `q` through relative depth `H - 1`. The children of the last generation are
the retained jumps; those of the others are the accepted vertices. -/
def forestR (H : ℕ) (l : List (Rec d n)) (q : Rec d n) : Forest H := fun k =>
  if k < 2 ^ H - 1 then
    (heapR l q k).map fun v =>
      (stepR H (axesR l q H) v.2, v.1.2.2.1, v.1.2.2.2.1, isFirstR l v.1,
        if gen k + 1 < H then (childR l v.1 0).isSome else keptO v.1.2.2 0,
        if gen k + 1 < H then (childR l v.1 1).isSome else keptO v.1.2.2 1)
  else none

/-- The state of the record `q`. -/
def stateR (H : ℕ) (l : List (Rec d n)) (q : Rec d n) : RawState H := canon (forestR H l q) id

open scoped Classical in
/-- A function on states, as a function on patterns. -/
noncomputable def vR {H : ℕ} (V : State H → ℝ) (t : RawState H) : ℝ :=
  if h : IsState t then V ⟨t, h⟩ else 0

/-- `c` is a child of `q`. -/
def isChild (q c : Rec d n) : Bool :=
  decide (c.2.1.1 = q.2.1.1 ∧ c.2.1.2 ≠ [] ∧ c.2.1.2.dropLast = q.2.1.2)

/-- `Σ` of `V` over the roots of the epochs. -/
noncomputable def rootSum (H : ℕ) (V : State H → ℝ) (l : List (Rec d n)) : ℝ :=
  (l.map fun q => if q.2.1.2 = [] then vR V (stateR H l q) else 0).sum

/-- `Σ_{children c of q} V(state c) - W(state q)`. -/
noncomputable def childTerm (H : ℕ) (V W : State H → ℝ) (l : List (Rec d n)) (q : Rec d n) : ℝ :=
  ((l.filter fun c => isChild q c).map fun c => vR V (stateR H l c)).sum - vR W (stateR H l q)

/-- The sum of `childTerm` over the records. -/
noncomputable def childSum (H : ℕ) (V W : State H → ℝ) (l : List (Rec d n)) : ℝ :=
  (l.map (childTerm H V W l)).sum

/-! ## The tree without deferrals -/

/-- One vertex of the tree without deferrals, on the draw of its heap number `k`: it exists if its
parent does and has a retained jump in its slot. The sleeper before is the new bit of the last
earlier vertex at the same site, if there is one. -/
def freeStep (g : ℕ → Drw d) (P : List (ℕ × Rec d n)) (k : ℕ) : List (ℕ × Rec d n) :=
  let at? : Option (Torus d n × Vtx) :=
    if k = 0 then some (0, (0, []))
    else (P.find? fun x => decide (x.1 = parent k)).bind fun x =>
      (x.2.2.2.2.2[childNo k]?).bind fun j =>
        if j.2 then some (tstep x.2.1 j.1, (0, x.2.2.1.2 ++ [rankO x.2.2.2 (childNo k)]))
        else none
  match at? with
  | none => P
  | some (y, w) =>
    let old : Bool :=
      ((P.filter fun x => decide (x.2.1 = y)).getLast?).elim (g k).1 fun x => x.2.2.2.2.1
    P ++ [(k, (y, w, (old, (g k).2.1,
      ((List.finRange 2).take (1 + old.toNat - (g k).2.1.toNat)).map (g k).2.2)))]

/-- The records of one tree through depth `H`, rooted at the origin, with nothing deferred. -/
def freeRecs (H : ℕ) (g : ℕ → Drw d) : List (Rec d n) :=
  ((List.range (2 ^ (H + 1) - 1)).foldl (freeStep g) []).map Prod.snd

/-! ## The reward -/

/-- The position of the heap vertex `k`, the root at the origin and the axis `i` of the state being
the axis `i` of the torus. -/
def posH (H : ℕ) (t : RawState H) (k : ℕ) : Torus d n := fun i =>
  if h : i.val < 2 ^ (H + 1) then ((fpos (ofState t) k ⟨i.val, h⟩ : ℤ) : ZMod (2 * n + 2)) else 0

/-- The heap vertices whose visit is a first one. -/
def firstSet (H : ℕ) (t : RawState H) : Finset ℕ :=
  (Finset.range (2 ^ H - 1)).filter fun k => (ofState t k).elim false Node.first

/-- The ancestor of `k` at generation `g`. -/
def anc (k g : ℕ) : ℕ := parent^[gen k - g] k

/-- The generation of the last common ancestor. -/
def lcaGen (j k : ℕ) : ℕ := Nat.findGreatest (fun g => anc j g = anc k g) (min (gen j) (gen k))

/-- The distance in the heap. -/
def hdist (j k : ℕ) : ℕ := gen j + gen k - 2 * lcaGen j k

/-- The points of `A` are first visits of the state, within `L` of each other, and their last
common ancestor is the root. -/
def nearH (H L : ℕ) (t : RawState H) (A : Finset (Torus d n)) : Prop :=
  (∀ x ∈ A, ∃ k ∈ firstSet H t, posH H t k = x) ∧
  (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ j ∈ firstSet H t, posH H t j = x →
    ∀ k ∈ firstSet H t, posH H t k = y → hdist j k ≤ L) ∧
  ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ j ∈ firstSet H t, posH H t j = x ∧
    ∃ k ∈ firstSet H t, posH H t k = y ∧ lcaGen j k = 0

open scoped Classical in
/-- The reward of a state: `b` is the coefficient of the adjacent term. -/
noncomputable def fR (d n H L : ℕ) (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ))
    (b r p τ : ℝ) (t : RawState H) : ℝ :=
  b * ((Finset.univ.filter fun x : Torus d n × (Fin d × Bool) =>
        nearH H L t {x.1, tstep x.1 x.2}).card : ℝ) +
    (Ps.map fun P => ev P.2 r p τ *
      ((Finset.univ.filter fun e : Place P.1 d n => nearH H L t (P.1.img e)).card : ℝ)).sum

open scoped Classical in
/-- The sum of `nearAll` before the mean is taken. -/
noncomputable def nearInd (b r p τ : ℝ) (L : ℕ) (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ))
    (E : Exp d n) : ℝ :=
  b * (∑ v : Torus d n, ∑ e : Fin d × Bool, if E.near L {v, tstep v e} then (1 : ℝ) else 0) +
    (Ps.map fun P => ev P.2 r p τ *
      ∑ e : Place P.1 d n, if E.near L (P.1.img e) then (1 : ℝ) else 0).sum

/-- The bound on the pattern kernel which `LocalStmt` assumes. -/
def KerHyp (lam : ℝ) (L₀ : ℕ) (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ)) : Prop :=
  ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ v w : Torus d n, v ≠ w →
      patKer (sOf lam + z * tauOf d) p (tauOf d) Ps v w
        ≤ C * tauOf d ^ 3 * ∑ ℓ ∈ Finset.Icc 1 L₀, (walkT d n ^ ℓ) v w

/-! ## The pieces -/

/-- The exploration on the torus reads each instruction and each bit once, so its records have the
law of those of the driven exploration, and the driven one stops. -/
def LazyStmt : Prop :=
  ExploStmt → ∀ (H d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    p ∈ Set.Ico (0 : ℝ) 1 → ∀ α : Torus d n →₀ ℕ,
      ∃ obs : KEnvV (Torus d n) d → List (Rec d n) × ℕ,
        (∀ c, MeasurableSet {κ | obs κ = c} ∧ MeasurableSet {g | obsD α H g = c} ∧
          lawT d n lam r p {κ | obs κ = c} = drwLaw d lam r p {g | obsD α H g = c}) ∧
        (∀ᵐ g ∂drwLaw d lam r p, ∃ N, ((dstep g H)^[N] (dstart α)).1.done) ∧
        ∀ᵐ κ ∂lawT d n lam r p,
          (explo α H κ).acc = ((obs κ).1.map fun q => (q.1, q.2.1)) ∧
          (explo α H κ).defer = (obs κ).2

/-- After any number of moves, for any draws. -/
def RecordStmt : Prop :=
  ∀ (d n : ℕ) (α : Torus d n →₀ ℕ) (H : ℕ), 1 ≤ H → ∀ (g : ℕ → Drw d) (k : ℕ),
    let P := (dstep g H)^[k] (dstart α)
    P.1.acc = (P.2.map fun q => (q.1, q.2.1)) ∧
    P.1.defer ≤ 2 * P.2.length ∧
    (P.2.map fun q => q.2.1).Nodup ∧
    (∀ c ∈ P.2, c.2.1.2 ≠ [] → ∃ q ∈ P.2, isChild q c = true) ∧
    (∀ q ∈ P.2, IsState (stateR H P.2 q)) ∧
    (P.2.map fun q => vR stateFirst (stateR H P.2 q)).sum
      = ((P.2.map fun q => q.1).toFinset.card : ℝ)

/-- Every set with close first vertices is counted once, at their last common ancestor. -/
def RewardStmt : Prop :=
  RecordStmt → ∀ (H L : ℕ) (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ)), L < H →
    ∃ d₀ : ℕ, Large d₀ fun d n =>
      ∀ (α : Torus d n →₀ ℕ) (g : ℕ → Drw d) (k : ℕ) (b r p τ : ℝ),
        let P := (dstep g H)^[k] (dstart α)
        nearInd b r p τ L Ps P.1
          = (P.2.map fun q => fR d n H L Ps b r p τ (stateR H P.2 q)).sum

/-- The number of placements in a state is a polynomial in `D`, and the kernel bound makes the
coefficients small enough to absorb it. -/
def RewardCountStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ (H L L₀ : ℕ) (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ)),
    KerHyp lam L₀ Ps →
      (∀ t : RawState H, ∃ F : MvPolynomial (Fin 3) ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
        ∀ z p : ℝ, fR d n H L Ps (bCoef lam p z * tauOf d ^ 3) (sOf lam + z * tauOf d) p
          (tauOf d) t = ev F z p (tauOf d)) ∧
      ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, ∃ d₀ : ℕ, Large d₀ fun d n =>
        ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 → ∀ t : RawState H,
          |fR d n H L Ps (bCoef lam p z * tauOf d ^ 3) (sOf lam + z * tauOf d) p (tauOf d) t|
            ≤ C * tauOf d ^ 3

/-- The Poisson equation with the reward, by linearity from the indicators of the states. -/
def SolveStmt : Prop :=
  PoissonStmt → RewardCountStmt → ∀ lam : ℝ, 0 < lam → ∀ (H L L₀ : ℕ)
    (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ)), 1 ≤ H → KerHyp lam L₀ Ps →
    ∃ N Δ : MvPolynomial (Fin 3) ℝ,
      (∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Icc (0 : ℝ) 1 → ev Δ z p 0 ≠ 0) ∧
      ∀ p₀ : ℝ, 0 < p₀ → ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, Large d₀ fun d n =>
        ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Ico p₀ 1 →
          let τ := tauOf d
          let r := sOf lam + z * τ
          ∃ V : State H → ℝ,
            (∀ t, V t - (matAt lam H r p τ).mulVec V t + ev N z p τ / ev Δ z p τ * stateFirst t
              = fR d n H L Ps (bCoef lam p z * τ ^ 3) r p τ t.1) ∧
            initAt lam H false r p τ ⬝ᵥ V = 0 ∧ ∀ t, |V t| ≤ C * τ ^ 3

/-- On the tree without deferrals the state of the root has the law `π`, and the states of its
children have the mean `M` of the state of the root. -/
def IdealStmt : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ H : ℕ, 1 ≤ H → ∃ d₀ : ℕ, Large d₀ fun d n =>
    ∀ r p : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 → ∀ V : State H → ℝ,
      ∫ g, rootSum H V (freeRecs (n := n) H g) ∂drwLaw d lam r p
          = initAt lam H false r p (tauOf d) ⬝ᵥ V ∧
      ∫ g, ((freeRecs (n := n) H g).map fun q =>
          if q.2.1.2 = [] then
            childTerm H V ((matAt lam H r p (tauOf d)).mulVec V) (freeRecs H g) q
          else 0).sum ∂drwLaw d lam r p = 0

/-- The state of the root of an epoch has the law `π`, unless a delivery in its tree is
deferred. -/
def RootStmt : Prop :=
  ExploStmt → LazyStmt → RecordStmt → IdealStmt → ∀ lam : ℝ, 0 < lam → ∀ H : ℕ, 1 ≤ H →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, Large d₀ fun d n =>
      ∀ r p : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
        ∀ (α : Torus d n →₀ ℕ) (V : State H → ℝ) (B : ℝ), 0 ≤ B → (∀ t, |V t| ≤ B) →
          initAt lam H false r p (tauOf d) ⬝ᵥ V = 0 →
          |∫ g, rootSum H V (obsD α H g).1 ∂drwLaw d lam r p|
            ≤ C * B * ∫ g, ((obsD α H g).2 : ℝ) ∂drwLaw d lam r p

/-- The states of the children of a record follow `M`, unless a delivery in the group is
deferred. -/
def ChildStmt : Prop :=
  ExploStmt → LazyStmt → RecordStmt → IdealStmt → ∀ lam : ℝ, 0 < lam → ∀ H : ℕ, 1 ≤ H →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d₀ : ℕ, Large d₀ fun d n =>
      ∀ r p : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
        ∀ (α : Torus d n →₀ ℕ) (V : State H → ℝ) (B : ℝ), 0 ≤ B → (∀ t, |V t| ≤ B) →
          |∫ g, childSum H V ((matAt lam H r p (tauOf d)).mulVec V) (obsD α H g).1
              ∂drwLaw d lam r p|
            ≤ C * B * ∫ g, ((obsD α H g).2 : ℝ) ∂drwLaw d lam r p

/-! ## The pieces give the row -/

section Glue

/-- Equal fibres give equal images. -/
private lemma map_eq_of_fibres {A B β : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β] {μ : Measure A} {ν : Measure B}
    {X : A → β} {Y : B → β}
    (h : ∀ c, MeasurableSet {a | X a = c} ∧ MeasurableSet {b | Y b = c} ∧
      μ {a | X a = c} = ν {b | Y b = c}) :
    Measurable X ∧ Measurable Y ∧ μ.map X = ν.map Y := by
  have mX : Measurable X := measurable_to_countable' fun c => (h c).1
  have mY : Measurable Y := measurable_to_countable' fun c => (h c).2.1
  refine ⟨mX, mY, Measure.ext_of_singleton fun c => ?_⟩
  rw [Measure.map_apply mX (measurableSet_singleton c),
    Measure.map_apply mY (measurableSet_singleton c)]
  exact (h c).2.2

/-- A sum over the records splits into the roots and the children of the records. -/
private lemma sum_split (l : List (Rec d n)) (hn : (l.map fun q => q.2.1).Nodup)
    (hp : ∀ c ∈ l, c.2.1.2 ≠ [] → ∃ q ∈ l, isChild q c = true) (X : Rec d n → ℝ) :
    (l.map X).sum = (l.map fun q => if q.2.1.2 = [] then X q else 0).sum +
      (l.map fun q => ((l.filter fun c => isChild q c).map X).sum).sum := by
  classical
  have hl : l.Nodup := List.Nodup.of_map _ hn
  have hf : ∀ q : Rec d n, ((l.filter fun c => isChild q c).map X).sum
      = ∑ c ∈ l.toFinset, if isChild q c = true then X c else 0 := by
    intro q
    rw [← List.sum_toFinset X (hl.filter _), List.toFinset_filter, Finset.sum_filter]
  simp only [hf]
  rw [← List.sum_toFinset X hl, ← List.sum_toFinset _ hl, ← List.sum_toFinset _ hl,
    Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [List.mem_toFinset] at hc
  by_cases h0 : c.2.1.2 = []
  · have : ∀ q : Rec d n, isChild q c = false := by
      intro q
      simp [isChild, h0]
    simp [h0, this]
  · obtain ⟨q, hq, hqc⟩ := hp c hc h0
    have : ∑ q' ∈ l.toFinset, (if isChild q' c = true then X c else 0) = X c := by
      rw [Finset.sum_eq_single q]
      · simp [hqc]
      · intro q' hq' hne
        rw [ite_eq_right]
        intro hc'
        apply hne
        rw [List.mem_toFinset] at hq'
        refine List.inj_on_of_nodup_map hn hq' hq ?_
        simp only [isChild, decide_eq_true_eq] at hqc hc'
        exact Prod.ext (hc'.1.symm.trans hqc.1) (hc'.2.2.symm.trans hqc.2.2)
      · intro h
        exact absurd (List.mem_toFinset.2 hq) h
    rw [ite_eq_right h0, zero_add, this]

private lemma length_le_of_fibres {α : Type*} [Fintype α] [DecidableEq α] {β : Type*}
    (l : List β) (f : β → α) (M : ℕ) (h : ∀ x, (l.filter fun q => decide (f q = x)).length ≤ M) :
    l.length ≤ Fintype.card α * M := by
  have e : l.length = ∑ x : α, (l.filter fun q => decide (f q = x)).length := by
    clear h
    induction l with
    | nil => simp
    | cons a l ih =>
      have : ∀ x : α, ((a :: l).filter fun q => decide (f q = x)).length
          = (if f a = x then 1 else 0) + (l.filter fun q => decide (f q = x)).length := by
        intro x
        by_cases hx : f a = x
        · simp [hx, Nat.add_comm]
        · simp [hx]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← ih, List.length_cons]
      omega
  rw [e]
  calc ∑ x : α, (l.filter fun q => decide (f q = x)).length ≤ ∑ _x : α, M :=
        Finset.sum_le_sum fun x _ => h x
    _ = Fintype.card α * M := by simp

private lemma abs_list_sum_le {β : Type*} (l : List β) (f : β → ℝ) (K : ℝ)
    (h : ∀ x ∈ l, |f x| ≤ K) : |(l.map f).sum| ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    calc |f a + (l.map f).sum| ≤ |f a| + |(l.map f).sum| := abs_add_le _ _
      _ ≤ K + l.length * K := add_le_add h1 h2
      _ = (l.length + 1) * K := by ring

private lemma integral_list_sum {Ω β : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : List β)
    (f : β → Ω → ℝ) (h : ∀ x ∈ l, Integrable (f x) μ) :
    Integrable (fun ω => (l.map fun x => f x ω).sum) μ ∧
      ∫ ω, (l.map fun x => f x ω).sum ∂μ = (l.map fun x => ∫ ω, f x ω ∂μ).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    obtain ⟨hi, he⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨ha.add hi, by rw [integral_add ha hi, he]⟩

private lemma nearInd_congr (b r p τ : ℝ) (L : ℕ) (Ps : List (Pattern × MvPolynomial (Fin 3) ℝ))
    {E E' : Exp d n} (h : E.acc = E'.acc) :
    nearInd b r p τ L Ps E = nearInd b r p τ L Ps E' := by
  have : Exp.near E L = Exp.near E' L := by
    funext A
    simp only [Exp.near, Exp.used, Exp.far, Exp.first, h]
  unfold nearInd
  rw [this]

end Glue

theorem localPiece_of_cut (hLazy : LazyStmt) (hRec : RecordStmt) (hRew : RewardStmt)
    (hCnt : RewardCountStmt) (hSol : SolveStmt) (hIdeal : IdealStmt) (hRoot : RootStmt)
    (hChild : ChildStmt) : LocalPiece := by
  intro hExp hMeas _ hPois lam hlam q L₀ _ _ Ps hker
  classical
  set H := Hsize q L₀ with hHdef
  set L := Lsize q L₀ with hLdef
  have hLH : L < H := by
    rw [hHdef, hLdef]
    unfold Hsize
    omega
  have hH : 1 ≤ H := by omega
  obtain ⟨N, Δ, hΔ, hsol⟩ := hSol hPois hCnt lam hlam H L L₀ Ps hH hker
  refine ⟨N, Δ, hΔ, fun p₀ hp₀ => ?_⟩
  obtain ⟨C₁, hC₁, d₁, h₁⟩ := hsol p₀ hp₀
  obtain ⟨d₂, h₂⟩ := hRew hRec H L Ps hLH
  obtain ⟨C₃, hC₃, d₃, h₃⟩ := hRoot hExp hLazy hRec hIdeal lam hlam H hH
  obtain ⟨C₄, hC₄, d₄, h₄⟩ := hChild hExp hLazy hRec hIdeal lam hlam H hH
  obtain ⟨d₅, h₅⟩ := shift_mem hlam
  obtain ⟨M, hM⟩ := hExp H
  refine ⟨C₁ * (C₃ + C₄), max (max (max d₁ d₂) (max d₃ d₄)) d₅, fun d hd => ?_⟩
  obtain ⟨n₁, h₁⟩ := h₁ d (by omega)
  obtain ⟨n₂, h₂⟩ := h₂ d (by omega)
  obtain ⟨n₃, h₃⟩ := h₃ d (by omega)
  obtain ⟨n₄, h₄⟩ := h₄ d (by omega)
  obtain ⟨hd0, hshift⟩ := h₅ d (by omega)
  refine ⟨max (max n₁ n₂) (max n₃ n₄), fun n hn z p hz hp α => ?_⟩
  intro τ r
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hshift z hz)
  have hp' : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.le.trans hp.1, hp.2⟩
  obtain ⟨V, hV, hπ, hVb⟩ := h₁ n (by omega) z p hz hp
  obtain ⟨obs, hfib, _, hae⟩ := hLazy hExp H d n lam r p hd0 hlam hr hp' α
  set μ := lawT d n lam r p with hμ
  set ν := drwLaw d lam r p with hν
  have hprob : IsProbabilityMeasure μ := by
    have hI : IsProbabilityMeasure (instrLaw d lam) :=
      isProbabilityMeasure_instrLaw d lam hd0 hlam
    have hA : IsProbabilityMeasure (coin r) := by
      have : coin01 r = coin r := by
        rw [coin01, min_eq_left hr.2, max_eq_right hr.1]
      rw [← this]
      infer_instance
    rw [hμ]
    unfold lawT lawKV
    infer_instance
  let : MeasurableSpace (List (Rec d n) × ℕ) := ⊤
  obtain ⟨mX, mY, hmap⟩ := map_eq_of_fibres (μ := μ) (ν := ν) (X := obs) (Y := obsD α H) hfib
  have htr : ∀ h : List (Rec d n) × ℕ → ℝ, ∫ κ, h (obs κ) ∂μ = ∫ g, h (obsD α H g) ∂ν := by
    intro h
    have hs : ∀ m : Measure (List (Rec d n) × ℕ), AEStronglyMeasurable h m := fun m =>
      (Measurable.of_discrete (f := h)).aestronglyMeasurable
    rw [← integral_map mX.aemeasurable (hs _), hmap, integral_map mY.aemeasurable (hs _)]
  have hae_tr : ∀ Q : List (Rec d n) × ℕ → Prop, (∀ g, Q (obsD α H g)) →
      ∀ᵐ κ ∂μ, Q (obs κ) := by
    intro Q hQ
    have h1 : ∀ᵐ c ∂ν.map (obsD α H), Q c :=
      (ae_map_iff mY.aemeasurable (MeasurableSet.of_discrete)).2 (ae_of_all _ hQ)
    rw [← hmap] at h1
    exact (ae_map_iff mX.aemeasurable (MeasurableSet.of_discrete)).1 h1
  -- every run is an iterate
  have hrun : ∀ g : ℕ → Drw d, ∃ k, drun α H g = (dstep g H)^[k] (dstart α) := by
    intro g
    unfold drun
    split
    · exact ⟨_, rfl⟩
    · exact ⟨0, rfl⟩
  set a := ev N z p τ / ev Δ z p τ with ha
  set bτ := bCoef lam p z * τ ^ 3 with hbτ
  set Sf : List (Rec d n) × ℕ → ℝ := fun c =>
    (c.1.map fun q => fR d n H L Ps bτ r p τ (stateR H c.1 q)).sum with hSf
  set Sr : List (Rec d n) × ℕ → ℝ := fun c => rootSum H V c.1 with hSr
  set Sc : List (Rec d n) × ℕ → ℝ := fun c =>
    childSum H V ((matAt lam H r p τ).mulVec V) c.1 with hSc
  set S1 : List (Rec d n) × ℕ → ℝ := fun c =>
    (c.1.map fun q => vR stateFirst (stateR H c.1 q)).sum with hS1
  -- what holds for the records of every run
  have hQ : ∀ g : ℕ → Drw d,
      Sf (obsD α H g) = Sr (obsD α H g) + Sc (obsD α H g) + a * S1 (obsD α H g) ∧
      nearInd bτ r p τ L Ps
          { Exp.start (d := d) (n := n) 0 (fun _ => false) with
            acc := (obsD α H g).1.map fun q => (q.1, q.2.1) } = Sf (obsD α H g) ∧
      (obsD α H g).2 ≤ 2 * (obsD α H g).1.length ∧
      S1 (obsD α H g) = (((obsD α H g).1.map fun q => q.1).toFinset.card : ℝ) := by
    intro g
    obtain ⟨k, hk⟩ := hrun g
    have hR := hRec d n α H hH g k
    have hW := h₂ n (by omega) α g k bτ r p τ
    simp only at hR hW
    have e1 : (obsD α H g).1 = ((dstep g H)^[k] (dstart α)).2 := by
      rw [← hk]; rfl
    have e2 : (obsD α H g).2 = ((dstep g H)^[k] (dstart α)).1.defer := by
      rw [← hk]; rfl
    obtain ⟨hacc, hdef, hnod, hpar, hst, hfirst⟩ := hR
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hSf, hSr, hSc, hS1, rootSum, childSum, e1]
      unfold childTerm
      set l := ((dstep g H)^[k] (dstart α)).2 with hl
      have hpt : ∀ q ∈ l, fR d n H L Ps bτ r p τ (stateR H l q)
          = vR V (stateR H l q) - vR ((matAt lam H r p τ).mulVec V) (stateR H l q)
            + a * vR stateFirst (stateR H l q) := by
        intro q hq
        have hs := hst q hq
        have := hV ⟨stateR H l q, hs⟩
        simp only [vR, dite_eq_left hs]
        exact this.symm
      have h3 := sum_split l hnod hpar fun q => vR V (stateR H l q)
      have hsub : ∀ f g : Rec d n → ℝ,
          (l.map fun q => f q - g q).sum = (l.map f).sum - (l.map g).sum := by
        intro f g
        clear hpt h3 hl
        induction l with
        | nil => simp
        | cons x l' ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          ring
      rw [List.map_congr_left hpt, List.sum_map_add, List.sum_map_mul_left, hsub, hsub, h3]
      ring
    · simp only [hSf, e1]
      rw [← hW]
      exact nearInd_congr _ _ _ _ _ _ hacc.symm
    · rw [e1, e2]
      exact hdef
    · simp only [hS1, e1]
      exact hfirst
  have hQμ := hae_tr (fun c => Sf c = Sr c + Sc c + a * S1 c ∧
      nearInd bτ r p τ L Ps
          { Exp.start (d := d) (n := n) 0 (fun _ => false) with
            acc := c.1.map fun q => (q.1, q.2.1) } = Sf c ∧
      c.2 ≤ 2 * c.1.length ∧ S1 c = ((c.1.map fun q => q.1).toFinset.card : ℝ)) hQ
  -- bounds, for integrability
  set B₀ := Fintype.card (Torus d n) * M with hB₀
  have hex := hM d n lam r p hd0 hlam hr hp' α
  have hlen : ∀ᵐ κ ∂μ, (obs κ).1.length ≤ B₀ := by
    filter_upwards [hex, hae] with κ h1 h2
    have := length_le_of_fibres (explo α H κ).acc Prod.fst M h1.2.2.2
    rw [h2.1, List.length_map] at this
    exact this
  have hint : ∀ (h : List (Rec d n) × ℕ → ℝ) (K : ℝ),
      (∀ᵐ κ ∂μ, |h (obs κ)| ≤ K) → Integrable (fun κ => h (obs κ)) μ := by
    intro h K hK
    exact Integrable.of_bound ((Measurable.of_discrete (f := h)).comp mX).aestronglyMeasurable K
      (by simpa only [Real.norm_eq_abs] using hK)
  have hB : 0 ≤ C₁ * τ ^ 3 := by
    have : 0 ≤ τ := by
      show 0 ≤ tauOf d
      unfold tauOf
      positivity
    positivity
  have hvR : ∀ t : RawState H, |vR V t| ≤ C₁ * τ ^ 3 := by
    intro t
    unfold vR
    split
    · exact hVb _
    · simpa using hB
  have hfin : ∀ φ : RawState H → ℝ, ∃ K, 0 ≤ K ∧ ∀ t, |φ t| ≤ K := by
    intro φ
    exact ⟨∑ t, |φ t|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun t =>
      Finset.single_le_sum (f := fun t => |φ t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)⟩
  have hsum : ∀ (l : List (Rec d n)) (f : Rec d n → ℝ) (K : ℝ), l.length ≤ B₀ → 0 ≤ K →
      (∀ q ∈ l, |f q| ≤ K) → |(l.map f).sum| ≤ B₀ * K := by
    intro l f K hl hK hf
    refine (abs_list_sum_le l f K hf).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hK
  have hiF : Integrable (fun κ => Sf (obs κ)) μ := by
    obtain ⟨K, hK0, hK⟩ := hfin (fR d n H L Ps bτ r p τ)
    refine hint Sf (B₀ * K) ?_
    filter_upwards [hlen] with κ hl
    exact hsum _ _ K hl hK0 fun q _ => hK _
  have hir : Integrable (fun κ => Sr (obs κ)) μ := by
    refine hint Sr (B₀ * (C₁ * τ ^ 3)) ?_
    filter_upwards [hlen] with κ hl
    refine hsum _ _ _ hl hB fun q _ => ?_
    split
    · exact hvR _
    · simpa using hB
  have hi1 : Integrable (fun κ => S1 (obs κ)) μ := by
    obtain ⟨K, hK0, hK⟩ := hfin (vR stateFirst)
    refine hint S1 (B₀ * K) ?_
    filter_upwards [hlen] with κ hl
    exact hsum _ _ K hl hK0 fun q _ => hK _
  have hic : Integrable (fun κ => Sc (obs κ)) μ := by
    have : (fun κ => Sc (obs κ)) =ᵐ[μ]
        fun κ => Sf (obs κ) - Sr (obs κ) - a * S1 (obs κ) := by
      filter_upwards [hQμ] with κ h
      linarith [h.1]
    exact ((hiF.sub hir).sub (hi1.const_mul a)).congr this.symm
  -- the sum of the sets
  have hnear : nearAll lam r p τ z α H L Ps = ∫ κ, Sf (obs κ) ∂μ := by
    have hm : ∀ A : Finset (Torus d n), MeasurableSet {κ | (explo α H κ).near L A} := by
      intro A
      exact (hMeas d n H L α 0 0 A).2.1
    have hind : ∀ A : Finset (Torus d n),
        (fun κ => if (explo α H κ).near L A then (1 : ℝ) else 0)
          = Set.indicator {κ | (explo α H κ).near L A} (1 : KEnvV (Torus d n) d → ℝ) := by
      intro A
      funext κ
      simp [Set.indicator_apply]
    have hii : ∀ A : Finset (Torus d n),
        Integrable (fun κ => if (explo α H κ).near L A then (1 : ℝ) else 0) μ := by
      intro A
      rw [hind A]
      exact (integrable_const (1 : ℝ)).indicator (hm A)
    have hiv : ∀ A : Finset (Torus d n),
        ∫ κ, (if (explo α H κ).near L A then (1 : ℝ) else 0) ∂μ
          = μ.real {κ | (explo α H κ).near L A} := by
      intro A
      rw [hind A, integral_indicator_one (hm A)]
    have e : ∫ κ, Sf (obs κ) ∂μ = ∫ κ, nearInd bτ r p τ L Ps (explo α H κ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hQμ, hae] with κ h1 h2
      rw [← h1.2.1]
      exact nearInd_congr _ _ _ _ _ _ h2.1.symm
    have h1 : Integrable (fun κ => ∑ v : Torus d n, ∑ e : Fin d × Bool,
        if (explo α H κ).near L {v, tstep v e} then (1 : ℝ) else 0) μ :=
      integrable_finsetSum _ fun v _ => integrable_finsetSum _ fun e _ => hii _
    have h2 := integral_list_sum μ Ps
      (fun P κ => ev P.2 r p τ *
        ∑ e : Place P.1 d n, if (explo α H κ).near L (P.1.img e) then (1 : ℝ) else 0)
      (fun P _ => (integrable_finsetSum _ fun e _ => hii _).const_mul _)
    rw [e]
    unfold nearInd nearAll
    rw [integral_add (h1.const_mul _) h2.1, integral_const_mul, h2.2,
      integral_finsetSum _ fun v _ => integrable_finsetSum _ fun e _ => hii _]
    congr 1
    · rw [hbτ]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [integral_finsetSum _ fun e _ => hii _]
      exact Finset.sum_congr rfl fun e _ => (hiv _).symm
    · congr 1
      refine List.map_congr_left fun P _ => ?_
      rw [integral_const_mul, integral_finsetSum _ fun e _ => hii _]
      exact congrArg _ (Finset.sum_congr rfl fun e _ => (hiv _).symm)
  -- the first vertices count the visited sites
  have hT : Tsum lam r p α = ∫ κ, S1 (obs κ) ∂μ := by
    set S : Torus d n → Set (KEnvV (Torus d n) d) := fun x =>
      obs ⁻¹' {c | x ∈ (c.1.map fun q => q.1).toFinset} with hS
    have hSm : ∀ x, MeasurableSet (S x) := fun x => mX (MeasurableSet.of_discrete)
    have hvis : ∀ x, ∀ᵐ κ ∂μ, ind (visT α ∅ x) κ = (S x).indicator (fun _ => (1 : ℝ)) κ := by
      intro x
      filter_upwards [hex, hae] with κ h1 h2
      have : κ ∈ visT α ∅ x ↔ κ ∈ S x := by
        rw [← h1.2.1 x]
        simp only [Exp.used, h2.1, List.mem_map, hS, Set.mem_preimage, Set.mem_ofPred_eq,
          List.mem_toFinset]
        constructor
        · rintro ⟨w, q, hq, he⟩
          exact ⟨q, hq, (Prod.mk.inj he).1⟩
        · rintro ⟨q, hq, he⟩
          exact ⟨q.2.1, q, hq, by rw [← he]⟩
      unfold ind
      by_cases h : κ ∈ visT α ∅ x
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.1 h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt this.2 h)]
    have hQf : ∀ x, Qf lam r p α {x} = ∫ κ, (S x).indicator (fun _ => (1 : ℝ)) κ ∂μ := by
      intro x
      unfold Qf Lf
      refine integral_congr_ae ?_
      filter_upwards [hvis x] with κ h
      rw [Finset.prod_singleton, Finset.prod_empty, mul_one]
      exact h
    have e : ∫ κ, S1 (obs κ) ∂μ = ∫ κ, ∑ x, (S x).indicator (fun _ => (1 : ℝ)) κ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hQμ] with κ h
      rw [h.2.2.2]
      simp only [Set.indicator_apply, hS, Set.mem_preimage, Set.mem_ofPred_eq,
        Finset.sum_boole, Finset.filter_univ_mem]
    rw [e, integral_finsetSum _ fun x _ => (integrable_const (1 : ℝ)).indicator (hSm x)]
    unfold Tsum
    exact Finset.sum_congr rfl fun x _ => hQf x
  -- the deferred deliveries
  have hEK : (EKdef lam r p α H).toReal = ∫ κ, ((obs κ).2 : ℝ) ∂μ := by
    have hm : Measurable fun κ : KEnvV (Torus d n) d => ((explo α H κ).defer : ℝ) :=
      (Measurable.of_discrete (f := fun k : ℕ => (k : ℝ))).comp
        (hMeas d n H 0 α 0 0 ∅).2.2
    have e : ∫ κ, ((obs κ).2 : ℝ) ∂μ = ∫ κ, ((explo α H κ).defer : ℝ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with κ h
      rw [h.2]
    rw [e, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Nat.cast_nonneg _)
      hm.aestronglyMeasurable]
    unfold EKdef
    simp only [ENNReal.ofReal_natCast, hμ]
  have hroot : |∫ κ, Sr (obs κ) ∂μ| ≤ C₃ * (C₁ * τ ^ 3) * (EKdef lam r p α H).toReal := by
    rw [hEK, htr Sr, htr fun c => (c.2 : ℝ)]
    exact h₃ n (by omega) r p hr hp' α V _ hB hVb hπ
  have hchild : |∫ κ, Sc (obs κ) ∂μ| ≤ C₄ * (C₁ * τ ^ 3) * (EKdef lam r p α H).toReal := by
    rw [hEK, htr Sc, htr fun c => (c.2 : ℝ)]
    exact h₄ n (by omega) r p hr hp' α V _ hB hVb
  have htot : nearAll lam r p τ z α H L Ps - a * Tsum lam r p α
      = ∫ κ, Sr (obs κ) ∂μ + ∫ κ, Sc (obs κ) ∂μ := by
    have e : ∫ κ, Sf (obs κ) ∂μ
        = ∫ κ, (Sr (obs κ) + Sc (obs κ) + a * S1 (obs κ)) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hQμ] with κ h
      exact h.1
    rw [hnear, hT, e, integral_add (f := fun κ => Sr (obs κ) + Sc (obs κ)) (hir.add hic)
      (hi1.const_mul a), integral_add hir hic, integral_const_mul]
    ring
  show |nearAll lam r p τ z α H L Ps - a * Tsum lam r p α|
      ≤ C₁ * (C₃ + C₄) * τ ^ 3 * (EKdef lam r p α H).toReal
  rw [htot]
  refine (abs_add_le _ _).trans ((add_le_add hroot hchild).trans_eq ?_)
  ring

end ArwHighDim.Seeded.Lower.LowerCut
