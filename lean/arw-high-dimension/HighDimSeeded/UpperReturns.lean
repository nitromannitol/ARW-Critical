import HighDimSeeded.UpperPieces

/-!
The returns to the starting site in the expansion of `r_h` (`d4:lem:expansion`, l.253-266): the
statements from which the facts on the neighbours, on the first return and on the later returns are
proved.
-/

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

/-! ## Common pieces -/

/-- Almost surely the walk is bounded; its range has bounded moments, uniformly in `d` and `r`. -/
def WalkFiniteGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ p : ℝ, 0 < p → p < 1 / 8 → ∀ m : ℕ, ∃ C : ℝ, ∀ (d : ℕ) (r : ℝ),
    0 < d → r ∈ Set.Icc (0 : ℝ) 1 →
      (∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) ∧
      (∫⁻ κ, ((RK nbr (δ₀ d) κ : ℕ∞) : ℝ≥0∞) ^ m ∂lawK d lam r p) ≤ ENNReal.ofReal C

def WalkFiniteStmt : Prop :=
  SubcritStmt → WalkMarkLawGoal → WalkJumpStmt → WalkRangeGoal → WalkFiniteGoal

/-- The number of instructions used at each site after `j` releases at `v`. -/
noncomputable def relCount {d : ℕ} (v : Site d) (κ : KEnv d) (j : ℕ) : Site d → ℕ :=
  (runListK nbr (δ₀ d) κ (relList v κ j)).2

/-- The instructions and retention bits from the counts `n` on. -/
def kShift {d : ℕ} (κ : KEnv d) (n : Site d → ℕ) :
    (Site d → ℕ → Instr d) × (Site d → ℕ → Bool) :=
  (fun x i => κ.1.2 x (n x + i), fun x i => κ.2 x (n x + i))

/-- The law of the instructions and retention bits. -/
noncomputable def stackLaw (d : ℕ) (lam p : ℝ) :
    Measure ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) :=
  (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam).prod
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p)

/-- The instructions and retention bits used below the counts `n`. -/
def kUsed {d : ℕ} (κ : KEnv d) (n : Site d → ℕ) : Site d → ℕ → Option (Instr d × Bool) :=
  fun x i => if i < n x then some (κ.1.2 x i, κ.2 x i) else none

/-- What is known after `j` releases: the state and the counts, the sleepers, and everything read
from the stacks so far. -/
noncomputable def kPast {d : ℕ} (v : Site d) (κ : KEnv d) (j : ℕ) :
    ((Site d → Option ℕ) × (Site d → ℕ)) × (Site d → Bool) ×
      (Site d → ℕ → Option (Instr d × Bool)) :=
  (runListK nbr (δ₀ d) κ (relList v κ j), κ.1.1, kUsed κ (relCount v κ j))

/-- The past after `j` releases is independent of the unused stacks, which have the law of new
stacks. -/
def FreshGoal : Prop :=
  ∀ (d : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 →
    (∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) → ∀ (v : Site d) (j : ℕ),
      -- every set of states of one site is measurable (there are countably many)
      letI : MeasurableSpace (Option ℕ) := ⊤
      letI : MeasurableSpace (Option (Instr d × Bool)) := ⊤
      AEMeasurable (fun κ => (kPast v κ j, kShift κ (relCount v κ j))) (lawK d lam r p) ∧
      (lawK d lam r p).map (fun κ => (kPast v κ j, kShift κ (relCount v κ j)))
        = ((lawK d lam r p).map fun κ => kPast v κ j).prod (stackLaw d lam p)

def FreshStmt : Prop :=
  LeastWStmt → MeasWStmt → FreshGoal

open scoped Classical in
/-- Given that the weak run at `v` visits `v` and no site of `W`, the bits on `W` are independent
Bernoulli(`r`). -/
def UnvisitedGoal : Prop :=
  ∀ (d : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 →
    (∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) →
    ∀ (v : Site d) (W : Finset (Site d)) (g : (W → Bool) → ℝ),
      (∫ κ, (if v ∈ VisitedK nbr (δ₀ d) κ ∧ (∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ)
          then g (fun w => occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 w) else 0) ∂lawK d lam r p)
        = (lawK d lam r p).real {κ | v ∈ VisitedK nbr (δ₀ d) κ ∧
              ∀ w ∈ W, w ∉ VisitedW nbr Set.univ {v} (δ₀ d) κ}
          * ∫ b, g b ∂(Measure.pi fun _ : W => coin01 r)

def UnvisitedStmt : Prop :=
  LeastWStmt → MeasWStmt → UnvisitedGoal

open scoped Classical in
/-- The number of vertices of the retention tree. -/
noncomputable def retSize {d : ℕ} (ω : Marks d) : ℝ≥0∞ :=
  ∑' k, if Retained ω k then (1 : ℝ≥0∞) else 0

/-- The number of vertices of the retention tree whose step uses the coordinate axis of the step
of an earlier vertex. -/
noncomputable def axisReps {d : ℕ} (ω : Marks d) : ℕ∞ :=
  Set.encard {k : ℕ | k ≠ 0 ∧ Retained ω k ∧
    ∃ j < k, j ≠ 0 ∧ Retained ω j ∧ ∃ i : Fin d, (ω j).1 i ≠ 0 ∧ (ω k).1 i ≠ 0}

open scoped Classical in
def AxisRepGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ p : ℝ, 0 < p → p < 1 / 8 → ∀ q m : ℕ, ∃ C : ℝ, ∀ (d : ℕ) (r : ℝ),
    0 < d → r ∈ Set.Icc (0 : ℝ) 1 →
      (∫⁻ ω, retSize ω ^ m * (if (q : ℕ∞) ≤ axisReps ω then 1 else 0) ∂marksLaw d lam r p)
        ≤ ENNReal.ofReal (C * tauOf d ^ q)

def AxisRepStmt : Prop :=
  SubcritStmt → AxisRepGoal

/-- The two proxies at the tree vertex `k`: the parent's final bit, and the final bit of the child
of the compulsory departure (the first child, when the old bit is `1`). -/
noncomputable def treeNb {d : ℕ} (r : ℝ) (ω : Marks d) (k : ℕ) : ℝ :=
  open scoped Classical in
  (if k = 0 then 0 else ((ω (parent k)).2.1.toNat : ℝ) - r) +
    (if (data false ⊤ ω k).2 = true ∧ Alive false ⊤ ω (2 * k + 1)
      then ((ω (2 * k + 1)).2.1.toNat : ℝ) - r else 0)

/-- The walk read as a tree: in one environment whose tree is finite and has no repeated axis,
positions are distinct and the visited set is the set of positions. -/
def TreeWalkGoal : Prop :=
  ∀ (d : ℕ) (κ : KEnv d) (ω' : Marks d), 0 < d →
    (∀ x : Site d, {i | κ.1.2 x i ≠ none}.Infinite) →
    let ω := walkMarks false κ ω'
    {k | Alive false ⊤ ω k}.Finite → axisReps ω = 0 →
      Set.InjOn (pos ω) {k | Alive false ⊤ ω k} ∧
      VisitedK nbr (δ₀ d) κ = pos ω '' {k | Alive false ⊤ ω k}

def TreeWalkStmt : Prop :=
  LeastWStmt → TreeWalkGoal

open scoped Classical in
/-- The same with the bits: the visited neighbours of `v` after the weak run at `v` are the parent
and the compulsory child, with these final bits. -/
def TreeWeakGoal : Prop :=
  ∀ (d : ℕ) (κ : KEnv d) (ω' : Marks d), 0 < d →
    (∀ x : Site d, {i | κ.1.2 x i ≠ none}.Infinite) →
    let ω := walkMarks false κ ω'
    {k | Alive false ⊤ ω k}.Finite → axisReps ω = 0 →
      Set.InjOn (pos ω) {k | Alive false ⊤ ω k} ∧
      VisitedK nbr (δ₀ d) κ = pos ω '' {k | Alive false ⊤ ω k} ∧
      ∀ k, Alive false ⊤ ω k → ∀ r : ℝ,
        (∑ e : Fin d × Bool,
            if nbr (pos ω k) e ∈ VisitedW nbr Set.univ {pos ω k} (δ₀ d) κ then
              ((occW (holdK nbr Set.univ {pos ω k} (δ₀ d) κ).1 (nbr (pos ω k) e)).toNat : ℝ) - r
            else 0)
          = treeNb r ω k

def TreeWeakStmt : Prop :=
  LeastWStmt → TreeWalkGoal → TreeWeakGoal

/-! ## Returns from a state with `v` held and fresh stacks -/

/-- `v` holds one particle and no other site has an active one. -/
def HeldState {d : ℕ} (v : Site d) (η : Site d → Option ℕ) : Prop :=
  η v = some 1 ∧ ∀ x, x ≠ v → actives (η x) = 0

/-- The state and counts after the topplings `l` from `η` with the unused stacks `ξ`. -/
def runFrom {d : ℕ} (η : Site d → Option ℕ)
    (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (l : List (Site d)) :
    (Site d → Option ℕ) × (Site d → ℕ) :=
  l.foldl (toppleK nbr ((fun _ => false, ξ.1), ξ.2)) (η, fun _ => 0)

/-- From `η`, one toppling of `v` and then topplings of sites of `S` only bring a particle back to
`v`. -/
def RetFrom {d : ℕ} (η : Site d → Option ℕ)
    (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (v : Site d) (S : Set (Site d)) : Prop :=
  ∃ l : List (Site d), (∀ x ∈ l, x ∈ S) ∧
    (∀ (k : ℕ) (hk : k < (v :: l).length),
      0 < actives ((runFrom η ξ ((v :: l).take k)).1 (v :: l)[k])) ∧
    0 < actives ((runFrom η ξ (v :: l)).1 v)

/-- The environment of the walk from `η`, seen from `v`: a walk from one particle at the origin,
with sleepers where `η` has one. -/
def envFrom {d : ℕ} (η : Site d → Option ℕ) (v : Site d)
    (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) : KEnv d :=
  ((fun x => decide (η (v + x) = none), fun x i => ξ.1 (v + x) i), fun x i => ξ.2 (v + x) i)

/-- A return is a live vertex of the tree at the starting position. -/
def ReturnSeenGoal : Prop :=
  ∀ (d : ℕ) (v : Site d) (η : Site d → Option ℕ)
    (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (ω' : Marks d), 0 < d → HeldState v η →
    (∀ x, {i | ξ.1 x i ≠ none}.Infinite) → ∀ S : Set (Site d), RetFrom η ξ v S →
      ∃ k, k ≠ 0 ∧ Alive false ⊤ (walkMarks false (envFrom η v ξ) ω') k ∧
        pos (walkMarks false (envFrom η v ξ) ω') k = 0

def ReturnSeenStmt : Prop :=
  LeastWStmt → ReturnSeenGoal

/-- Conversely the sites of the proper ancestors suffice to come back, unless an earlier vertex
which is not an ancestor is at one of their positions. -/
def ReturnViaGoal : Prop :=
  ∀ (d : ℕ) (v : Site d) (η : Site d → Option ℕ)
    (ξ : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (ω' : Marks d), 0 < d → HeldState v η →
    (∀ x, {i | ξ.1 x i ≠ none}.Infinite) →
    let ω := walkMarks false (envFrom η v ξ) ω'
    ∀ k, k ≠ 0 → Alive false ⊤ ω k → pos ω k = 0 →
      (∀ i j, Below i k → i ≠ k → j < k → Alive false ⊤ ω j → pos ω j = pos ω i → Below j k) →
      RetFrom η ξ v ((fun i => v + pos ω i) '' {i | Below i k ∧ i ≠ k ∧ i ≠ 0})

def ReturnViaStmt : Prop :=
  ReturnViaGoal

/-- The steps and retention bits of the marks. -/
def skel {d : ℕ} (ω : Marks d) : ℕ → Site d × Bool := fun k => ((ω k).1, (ω k).2.2.2)

/-- Marks with these steps and retention bits. -/
def unskel {d : ℕ} (σ : ℕ → Site d × Bool) : Marks d :=
  fun k => ((σ k).1, false, false, (σ k).2)

/-- Whatever the state, the tree of the walk from it has independent steps and retention bits. -/
def ReturnLawGoal : Prop :=
  ∀ (d : ℕ) (lam p : ℝ), 0 < d → 0 < lam → p ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (v : Site d) (η : Site d → Option ℕ),
      AEMeasurable (fun z => skel (walkMarks false (envFrom η v z.1) z.2))
          ((stackLaw d lam p).prod (marksLaw d lam 0 p)) ∧
        ((stackLaw d lam p).prod (marksLaw d lam 0 p)).map
            (fun z => skel (walkMarks false (envFrom η v z.1) z.2))
          = (marksLaw d lam 0 p).map skel

def ReturnLawStmt : Prop :=
  ReturnLawGoal

/-- In the binary tree of retention bits, paths of length at least `2n` which end at the start. -/
def TreeHitGoal : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 / 8 → ∀ n : ℕ, ∃ C : ℝ, ∀ (d : ℕ) (lam : ℝ), 0 < d →
    ((marksLaw d lam 0 p).map skel)
        {σ | ∃ k, 2 * n ≤ gen k ∧ Retained (unskel σ) k ∧ pos (unskel σ) k = 0}
      ≤ ENNReal.ofReal (C * tauOf d ^ n)

def TreeHitStmt : Prop :=
  PointBoundStmt → TreeHitGoal

/-- Returns along paths of length at least `2n` are dominated by the binary tree. -/
def ReturnLongGoal : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 / 8 → ∀ n : ℕ, ∃ C : ℝ, ∀ (d : ℕ) (lam : ℝ), 0 < d → 0 < lam →
    ∀ (v : Site d) (η : Site d → Option ℕ),
      ((stackLaw d lam p).prod (marksLaw d lam 0 p))
          {z | ∃ k, 2 * n ≤ gen k ∧ Alive false ⊤ (walkMarks false (envFrom η v z.1) z.2) k ∧
            pos (walkMarks false (envFrom η v z.1) z.2) k = 0}
        ≤ ENNReal.ofReal (C * tauOf d ^ n)

/-- What the pieces on returns may use. -/
def ReturnFacts : Prop :=
  ReturnSeenGoal ∧ ReturnViaGoal ∧ ReturnLawGoal ∧ ReturnLongGoal

/-! ## The neighbours -/

open scoped Classical in
/-- On the tree the two proxies have mean `p C(r)` per vertex, up to `O(1/D)`. -/
def NbTreeMeanGoal : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ p : ℝ, 0 < p → p < 1 / 8 → ∃ C : ℝ, ∀ (d : ℕ) (r : ℝ),
    0 < d → r ∈ Set.Icc (0 : ℝ) 1 →
      |(∫ ω, (∑' k, if Alive false ⊤ ω k then treeNb r ω k else 0) ∂marksLaw d lam r p)
        - p * (r * sOf lam - r * (uOf lam + r) + r * (sOf lam - r))
          * ∫ ω, (∑' k, if Alive false ⊤ ω k then (1 : ℝ) else 0) ∂marksLaw d lam r p|
        ≤ C * tauOf d

def NbTreeMeanStmt : Prop :=
  SubcritStmt → AxisRepGoal → NbTreeMeanGoal

def NbJoinStmt : Prop :=
  ConservGoal → WalkFiniteGoal → AxisRepGoal → TreeWeakGoal → NbTreeMeanGoal → UnvisitedGoal →
    WalkMarkLawGoal → WalkRangeGoal → MeasWStmt → LeastWStmt → NeighbourGoal

/-! ## Returns after a release -/

/-- After `j` releases, one more release at `v` and topplings of sites of `S` only bring a
particle back to `v`. -/
def RetAt {d : ℕ} (v : Site d) (j : ℕ) (S : Set (Site d)) (κ : KEnv d) : Prop :=
  ∃ l : List (Site d), (∀ x ∈ l, x ∈ S) ∧ LegalK nbr (δ₀ d) κ (relList v κ j ++ v :: l) ∧
    0 < actives ((runListK nbr (δ₀ d) κ (relList v κ j ++ v :: l)).1 v)

/-- The release after `j` releases comes back by a two-step path. -/
def TwoRet {d : ℕ} (v : Site d) (j : ℕ) (κ : KEnv d) : Prop :=
  Held v j κ ∧ ∃ e : Fin d × Bool, RetAt v j {nbr v e} κ

/-- The first release comes back through one neighbour and one further site. -/
def SameRet {d : ℕ} (v : Site d) (κ : KEnv d) : Prop :=
  Held v 0 κ ∧ ∃ e f : Fin d × Bool, nbr (nbr v e) f ≠ v ∧
    RetAt v 0 {nbr v e, nbr (nbr v e) f} κ

/-- The first release comes back through at most three sites. -/
def ShortRet {d : ℕ} (v : Site d) (κ : KEnv d) : Prop :=
  Held v 0 κ ∧ ∃ S : Finset (Site d), S.card ≤ 3 ∧ v ∉ S ∧ RetAt v 0 (S : Set (Site d)) κ

/-- The events of return are measurable up to null sets. -/
def RetMeasGoal : Prop :=
  ∀ (d : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 →
    (∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) → ∀ v : Site d,
      (∀ j, NullMeasurableSet {κ | Held v j κ} (lawK d lam r p) ∧
        NullMeasurableSet {κ | TwoRet v j κ} (lawK d lam r p)) ∧
      NullMeasurableSet {κ | SameRet v κ} (lawK d lam r p) ∧
      NullMeasurableSet {κ | ShortRet v κ} (lawK d lam r p)

def RetMeasStmt : Prop :=
  LeastWStmt → MeasWStmt → FreshGoal → RetMeasGoal

open scoped Classical in
/-- The exact probability of a two-step first return (l.259-260). -/
def TwoRetGoal : Prop :=
  ∀ (d : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 →
    (∀ᵐ κ ∂lawK d lam r p, WalkBounded κ) → ∀ v : Site d,
      (lawK d lam r p).real {κ | TwoRet v 0 κ}
        = ∫ κ, (if Held v 0 κ then
            ∑ e : Fin d × Bool, uOf lam * p * tauOf d * (p * tauOf d *
              (uOf lam + (1 - uOf lam * p * tauOf d)
                * ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 (nbr v e)).toNat : ℝ)))
          else 0) ∂lawK d lam r p

def TwoRetStmt : Prop :=
  LeastWStmt → MeasWStmt → FreshGoal → TwoRetGoal

/-- Four-step paths `(v,i,y,i,v)`: the term `(u² + r) m` (l.263). -/
def SameRetGoal : Prop :=
  NearS fun lam p d r C =>
    |(∑' v : Site d, (lawK d lam r p).real {κ | SameRet v κ ∧ ¬TwoRet v 0 κ})
      - uOf lam * p ^ 4 * ((uOf lam ^ 2 + r) * (uOf lam + r)) * tauOf d ^ 2 * Tm d lam r p|
      ≤ C * tauOf d ^ 3

def SameRetStmt : Prop :=
  ConservGoal → SubcritStmt → PointBoundStmt → WalkFiniteGoal → LeastWStmt → MeasWStmt →
    FreshGoal → UnvisitedGoal → ReturnFacts → SameRetGoal

/-- Four-step paths `(v,i,y,k,v)` with `k ≠ i`: the term `m³` (l.263). -/
def ThreeRetGoal : Prop :=
  NearS fun lam p d r C =>
    |(∑' v : Site d, (lawK d lam r p).real
          {κ | ShortRet v κ ∧ ¬TwoRet v 0 κ ∧ ¬SameRet v κ})
      - uOf lam * p ^ 4 * (uOf lam + r) ^ 3 * tauOf d ^ 2 * Tm d lam r p| ≤ C * tauOf d ^ 3

open scoped Classical in
/-- The weights, given the weak state, of the returns along `(v, i, y, k, v)` with `k ≠ i`. -/
noncomputable def squareSum {d : ℕ} (lam p : ℝ) (v : Site d) (κ : KEnv d) : ℝ :=
  let b := fun x => ((occW (holdK nbr Set.univ {v} (δ₀ d) κ).1 x).toNat : ℝ)
  ∑ e : Fin d × Bool, ∑ f : Fin d × Bool,
    if f.1 = e.1 then 0 else
      uOf lam * (p * tauOf d) ^ 4 *
        ((uOf lam + b (nbr v e)) * (uOf lam + b (nbr (nbr v e) f)) * (uOf lam + b (nbr v f)))

open scoped Classical in
/-- Given the weak state, the other short returns are those along these squares. -/
def ThreeProbGoal : Prop :=
  NearS fun lam p d r C =>
    |(∑' v : Site d, (lawK d lam r p).real
          {κ | ShortRet v κ ∧ ¬TwoRet v 0 κ ∧ ¬SameRet v κ})
      - ∑' v : Site d, ∫ κ, (if Held v 0 κ then squareSum lam p v κ else 0) ∂lawK d lam r p|
      ≤ C * tauOf d ^ 3

def ThreeProbStmt : Prop :=
  ConservGoal → SubcritStmt → PointBoundStmt → WalkFiniteGoal → LeastWStmt → MeasWStmt →
    FreshGoal → ReturnFacts → ThreeProbGoal

open scoped Classical in
/-- The mean of these weights: almost all the bits are at unvisited sites. -/
def ThreeMeanGoal : Prop :=
  NearS fun lam p d r C =>
    |(∑' v : Site d, ∫ κ, (if Held v 0 κ then squareSum lam p v κ else 0) ∂lawK d lam r p)
      - uOf lam * p ^ 4 * (uOf lam + r) ^ 3 * tauOf d ^ 2 * Tm d lam r p| ≤ C * tauOf d ^ 3

def ThreeMeanStmt : Prop :=
  ConservGoal → SubcritStmt → WalkFiniteGoal → LeastWStmt → MeasWStmt → UnvisitedGoal →
    ThreeMeanGoal

/-- Paths of length at least six (l.263). -/
def LongRetGoal : Prop :=
  NearS fun lam p d r C =>
    (∑' v : Site d, (lawK d lam r p).real {κ | Held v 1 κ ∧ ¬ShortRet v κ}) ≤ C * tauOf d ^ 3

def LongRetStmt : Prop :=
  ConservGoal → SubcritStmt → PointBoundStmt → WalkFiniteGoal → LeastWStmt → MeasWStmt →
    FreshGoal → ReturnFacts → LongRetGoal

def FirstJoinStmt : Prop :=
  ConservGoal → NeighbourGoal → WalkFiniteGoal → LeastWStmt → MeasWStmt → RetMeasGoal →
    TwoRetGoal → SameRetGoal → ThreeRetGoal → LongRetGoal → FirstReturnGoal

/-! ## Later releases -/

/-- Each release comes back with probability `O(1/D)`, given what came before (l.266). The second
part is the same on the event that the first return was not a two-step one. -/
def OneReturnGoal : Prop :=
  NearS fun lam p d r C => ∀ (v : Site d) (j : ℕ),
    pRel d lam r p v (j + 1) ≤ C * tauOf d * pRel d lam r p v j ∧
    (1 ≤ j → (lawK d lam r p).real {κ | Held v (j + 1) κ ∧ ¬TwoRet v 0 κ}
      ≤ C * tauOf d * (lawK d lam r p).real {κ | Held v j κ ∧ ¬TwoRet v 0 κ})

def OneReturnStmt : Prop :=
  SubcritStmt → WalkFiniteGoal → LeastWStmt → MeasWStmt → FreshGoal → ReturnFacts →
    OneReturnGoal

/-- A return which is not a two-step one costs `O(1/D²)`. -/
def NonTwoGoal : Prop :=
  NearS fun lam p d r C => ∀ (v : Site d) (j : ℕ),
    (lawK d lam r p).real {κ | Held v (j + 1) κ ∧ ¬TwoRet v j κ}
      ≤ C * tauOf d ^ 2 * pRel d lam r p v j

def NonTwoStmt : Prop :=
  SubcritStmt → WalkFiniteGoal → LeastWStmt → MeasWStmt → FreshGoal → ReturnFacts →
    NonTwoGoal

/-- Two two-step returns in a row (l.266). -/
def SquareGoal : Prop :=
  NearS fun lam p d r C =>
    |(∑' v : Site d, (lawK d lam r p).real {κ | TwoRet v 0 κ ∧ TwoRet v 1 κ})
      - uOf lam ^ 2 * p ^ 4 * (uOf lam + r) ^ 2 * tauOf d ^ 2 * Tm d lam r p| ≤ C * tauOf d ^ 3

def SquareStmt : Prop :=
  ConservGoal → SubcritStmt → WalkFiniteGoal → LeastWStmt → MeasWStmt → FreshGoal →
    UnvisitedGoal → ReturnFacts → SquareGoal

def LaterJoinStmt : Prop :=
  ConservGoal → WalkFiniteGoal → LeastWStmt → MeasWStmt → RetMeasGoal → OneReturnGoal →
    NonTwoGoal → SquareGoal → LaterReturnGoal

end ArwHighDim.Seeded
