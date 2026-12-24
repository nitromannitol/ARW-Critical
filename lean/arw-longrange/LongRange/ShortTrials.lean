/-
The marks from which the environment is built, and the trials of boxes.
Definitions only.
-/
import LongRange.ShortDefs

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

variable {d : ℕ}

/-! ## Boxes -/

/-- The index of the box of level `n` which contains `x`; the box of level `0` is the site. -/
noncomputable def boxAt (d : ℕ) (sc : Scale) : ℕ → Site d → Site d
  | 0, x => x
  | n + 1, x => fun i => (boxAt d sc n x i + (side d sc (n + 1) : ℤ) / 2) / (side d sc (n + 1) : ℤ)

/-- The position of the box of level `n - 1` of `x` in its box of level `n`. -/
noncomputable def offset (d : ℕ) (sc : Scale) (n : ℕ) (x : Site d) : Site d :=
  boxAt d sc (n - 1) x - (side d sc n : ℤ) • boxAt d sc n x

/-- `x` is in the central part of its boxes up to level `n`. -/
def Central (d : ℕ) (sc : Scale) (n : ℕ) (x : Site d) : Prop :=
  ∀ m, 1 ≤ m → m ≤ n → offset d sc m x ∈ zBox d sc m

/-! ## Marks -/

/-- The marks of one level of one jump: category, local step, remaining step, offset. -/
abbrev LevelMark (d : ℕ) := Fin 3 × Site d × Site d × Site d

/-- The marks of one instruction: sleep or not, the levels (entry `i` is level `i + 1`), and for
every `N` the jump of the top level `N`. -/
abbrev JumpMark (d : ℕ) := Bool × (ℕ → LevelMark d) × (ℕ → Site d)

/-- The product sigma-algebra on the marks of all instructions, which instance search does not find
by itself. -/
instance instMeasurableSpaceStacks (d : ℕ) : MeasurableSpace (Site d → ℕ → JumpMark d) :=
  MeasurableSpace.pi

/-- The initial sleepers and the marks of every instruction. -/
abbrev Marks (d : ℕ) := (Site d → Bool) × (Site d → ℕ → JumpMark d)

/-- The law of the marks of level `n` at the site `x`. -/
noncomputable def levelLaw (d : ℕ) (sc : Scale) (n : ℕ) (x : Site d) : Measure (LevelMark d) :=
  (catLaw d sc n).prod ((vLaw d sc n).prod ((resLaw d sc n (offset d sc n x)).prod (zLaw d sc n)))

/-- The law of the marks of one instruction at `x`. -/
noncomputable def jumpLaw (d : ℕ) (lam : ℝ) (sc : Scale) (x : Site d) : Measure (JumpMark d) :=
  (coin (sOf lam)).prod ((Measure.infinitePi fun i : ℕ => levelLaw d sc (i + 1) x).prod
    (Measure.infinitePi fun N : ℕ => dLaw d sc N))

/-- The law of the marks. -/
noncomputable def marksLaw (d : ℕ) (lam : ℝ) (sc : Scale) : Measure (Marks d) :=
  (Measure.infinitePi fun _ : Site d => coin (rOf lam)).prod
    (Measure.infinitePi fun x : Site d => Measure.infinitePi fun _ : ℕ => jumpLaw d lam sc x)

/-- Instruction `j` at `x` is a sleep. -/
def sigma (ξ : Marks d) (x : Site d) (j : ℕ) : Bool := (ξ.2 x j).1

/-- The category of level `n`. -/
def cat (ξ : Marks d) (n : ℕ) (q : Site d × ℕ) : Fin 3 := ((ξ.2 q.1 q.2).2.1 (n - 1)).1

/-- The local step of level `n`. -/
def vv (ξ : Marks d) (n : ℕ) (q : Site d × ℕ) : Site d := ((ξ.2 q.1 q.2).2.1 (n - 1)).2.1

/-- The remaining step of level `n`. -/
def oo (ξ : Marks d) (n : ℕ) (q : Site d × ℕ) : Site d := ((ξ.2 q.1 q.2).2.1 (n - 1)).2.2.1

/-- The offset of level `n`. -/
def zz (ξ : Marks d) (n : ℕ) (q : Site d × ℕ) : Site d := ((ξ.2 q.1 q.2).2.1 (n - 1)).2.2.2

/-- The step of level `0` obtained from the step `y` of level `m`. -/
noncomputable def lower (d : ℕ) (sc : Scale) (ξ : Marks d) (q : Site d × ℕ) : ℕ → Site d → Site d
  | 0, y => y
  | m + 1, y =>
    open Classical in
    lower d sc ξ q m
      (if cat ξ (m + 1) q = 0 then vv ξ (m + 1) q
       else if cat ξ (m + 1) q = 1 ∧ offset d sc (m + 1) q.1 ∈ wBox d sc (m + 1) then
         (side d sc (m + 1) : ℤ) • y + zz ξ (m + 1) q - offset d sc (m + 1) q.1
       else oo ξ (m + 1) q)

/-- The jump of an instruction, built from the top level `N`. -/
noncomputable def jumpVec (d : ℕ) (sc : Scale) (ξ : Marks d) (N : ℕ) (q : Site d × ℕ) : Site d :=
  lower d sc ξ q N ((ξ.2 q.1 q.2).2.2 N)

/-- The environment built from the marks with top level `N`. -/
noncomputable def envOf (d : ℕ) (sc : Scale) (N : ℕ) (ξ : Marks d) : Env d :=
  (ξ.1, fun x j => if sigma ξ x j then none else some (jumpVec d sc ξ N (x, j)))

/-- What holds outside a null set. -/
def Good (d : ℕ) (sc : Scale) (ξ : Marks d) : Prop :=
  ∀ x : Site d, (∃ j, sigma ξ x j = false) ∧ ∀ j,
    (∀ N, jumpVec d sc ξ N (x, j) ≠ 0) ∧
    ∀ n, 1 ≤ n → zz ξ n (x, j) ∈ zBox d sc n ∧ vv ξ n (x, j) ∈ locSet d sc n

/-! ## Level one -/

/-- The jumps made when a site which has received a particle is processed: one instruction, or, with
the old bit `γ`, the instructions up to the first jump and one more. -/
noncomputable def emit (ξ : Marks d) (x : Site d) (γ : Bool) : List (Site d × ℕ) :=
  if γ then
    let τ := sInf {j : ℕ | sigma ξ x j = false}
    (x, τ) :: if sigma ξ x (τ + 1) then [] else [(x, τ + 1)]
  else if sigma ξ x 0 then [] else [(x, 0)]

/-- The exploration of a box of level one: the processed sites, the queue of local jumps, and all
jumps in the order in which they were made. -/
structure State1 (d : ℕ) where
  /-- The processed sites. -/
  done : List (Site d)
  /-- The queue. -/
  queue : List (Site d × ℕ)
  /-- All jumps. -/
  out : List (Site d × ℕ)

/-- One step of the exploration at level one. -/
noncomputable def step1 (sc : Scale) (ξ : Marks d) (s : State1 d) : State1 d :=
  if s.done.length < sc.K then
    match s.queue with
    | [] => s
    | q :: rest =>
      let x := q.1 + vv ξ 1 q
      if x ∈ s.done then ⟨s.done, rest, s.out⟩
      else
        let new := emit ξ x (ξ.1 x)
        ⟨x :: s.done, rest ++ new.filter (fun p => decide (cat ξ 1 p = 0)), s.out ++ new⟩
  else s

/-- The exploration from the entrance `e`. -/
noncomputable def run1 (sc : Scale) (ξ : Marks d) (e : Site d) : State1 d :=
  (step1 sc ξ)^[2 * sc.K + 1]
    ⟨[e], (emit ξ e false).filter (fun p => decide (cat ξ 1 p = 0)), emit ξ e false⟩

/-- The long jumps among the first `K - 1`. -/
def long1 (sc : Scale) (ξ : Marks d) (s : State1 d) : List (Site d × ℕ) :=
  (s.out.take (sc.K - 1)).filter fun p => decide (cat ξ 1 p = 1)

/-- A trial of a box of level one. -/
noncomputable def trial1 (sc : Scale) (ξ : Marks d) (e : Site d) : Option (List (Site d × ℕ)) :=
  let s := run1 sc ξ e
  if s.done.length = sc.K ∧ mOut d sc 1 ≤ (long1 sc ξ s).length then
    some ((long1 sc ξ s).take (mOut d sc 1))
  else none

/-! ## One level up

`n` is the level of the child boxes and `child` their trial; the box is of level `n + 1`. -/

/-- The entrance of the box of level `n` with index `y`, given by the offsets of the jump `q`. -/
noncomputable def entrance (d : ℕ) (sc : Scale) (ξ : Marks d) (q : Site d × ℕ) : ℕ → Site d → Site d
  | 0, y => y
  | i + 1, y => entrance d sc ξ q i ((side d sc (i + 1) : ℤ) • y + zz ξ (i + 1) q)

/-- The exploration of a box: the tried child boxes, the queue of open ones with their jumps, and
the jumps of the processed ones. -/
structure StateUp (d : ℕ) where
  /-- Indices of the tried boxes. -/
  tried : List (Site d)
  /-- Open boxes which wait. -/
  queue : List (List (Site d × ℕ))
  /-- Processed boxes. -/
  done : List (List (Site d × ℕ))

/-- Use the jump `q`: if it is local at level `n + 1` and lands in an untried box, try that box. -/
noncomputable def useJump (sc : Scale) (ξ : Marks d) (n : ℕ)
    (child : Site d → Option (List (Site d × ℕ)))
    (t : List (Site d) × List (List (Site d × ℕ))) (q : Site d × ℕ) :
    List (Site d) × List (List (Site d × ℕ)) :=
  if cat ξ (n + 1) q = 0 then
    let I := boxAt d sc n q.1 + vv ξ (n + 1) q
    if I ∈ t.1 then t
    else (I :: t.1, t.2 ++ (child (entrance d sc ξ q n I)).toList)
  else t

/-- Process the first open box of the queue, using its first `k` jumps. -/
noncomputable def stepUp (sc : Scale) (ξ : Marks d) (n : ℕ)
    (child : Site d → Option (List (Site d × ℕ))) (s : StateUp d) : StateUp d :=
  if s.done.length < kn sc (n + 1) then
    match s.queue with
    | [] => s
    | L :: rest =>
      let t := (L.take sc.k).foldl (useJump sc ξ n child) (s.tried, rest)
      ⟨t.1, t.2, s.done ++ [L]⟩
  else s

/-- The number `J_n` of jumps which the root box uses. -/
noncomputable def rootUse (d : ℕ) (sc : Scale) (n : ℕ) : ℕ := min (mOut d sc n / 2) (kn sc (n + 1))

/-- The exploration from the root box, whose jumps are `L₀`. -/
noncomputable def runUp (sc : Scale) (ξ : Marks d) (n : ℕ)
    (child : Site d → Option (List (Site d × ℕ))) (e : Site d) (L₀ : List (Site d × ℕ)) :
    StateUp d :=
  let t := (L₀.take (rootUse d sc n)).foldl (useJump sc ξ n child) ([boxAt d sc n e], [])
  (stepUp sc ξ n child)^[kn sc (n + 1)] ⟨t.1, t.2, [L₀]⟩

/-- The long jumps among those which were kept unused in the processed boxes. -/
noncomputable def longUp (sc : Scale) (ξ : Marks d) (n : ℕ) (s : StateUp d) : List (Site d × ℕ) :=
  (s.done.flatMap fun L => L.drop (mOut d sc n / 2)).filter fun p => decide (cat ξ (n + 1) p = 1)

/-- A trial of a box of level `n` with entrance `e`: `none` if it fails, else the long jumps. -/
noncomputable def trial (d : ℕ) (sc : Scale) (ξ : Marks d) : ℕ → Site d → Option (List (Site d × ℕ))
  | 0, _ => none
  | 1, e => trial1 sc ξ e
  | n + 2, e =>
    (trial d sc ξ (n + 1) e).bind fun L₀ =>
      let s := runUp sc ξ (n + 1) (trial d sc ξ (n + 1)) e L₀
      if s.done.length = kn sc (n + 2) ∧ mOut d sc (n + 2) ≤ (longUp sc ξ (n + 1) s).length then
        some ((longUp sc ξ (n + 1) s).take (mOut d sc (n + 2)))
      else none

/-! ## The events whose probabilities are bounded -/

/-- The exploration of level one from `e` processes `K` sites. -/
def Full1 (sc : Scale) (e : Site d) : Set (Marks d) := {ξ | (run1 sc ξ e).done.length = sc.K}

/-- It does, but has too few long jumps. -/
def Short1 (sc : Scale) (e : Site d) : Set (Marks d) :=
  {ξ | (run1 sc ξ e).done.length = sc.K ∧ (long1 sc ξ (run1 sc ξ e)).length < mOut d sc 1}

/-- The root box of level `n` succeeds and `K_{n+1}` boxes are processed. -/
def FullUp (sc : Scale) (n : ℕ) (e : Site d) : Set (Marks d) :=
  {ξ | ∃ L₀, trial d sc ξ n e = some L₀ ∧
    (runUp sc ξ n (trial d sc ξ n) e L₀).done.length = kn sc (n + 1)}

/-- It is so, but there are too few long jumps. -/
def ShortUp (sc : Scale) (n : ℕ) (e : Site d) : Set (Marks d) :=
  {ξ | ∃ L₀, trial d sc ξ n e = some L₀ ∧
    (runUp sc ξ n (trial d sc ξ n) e L₀).done.length = kn sc (n + 1) ∧
    (longUp sc ξ n (runUp sc ξ n (trial d sc ξ n) e L₀)).length < mOut d sc (n + 1)}

/-- `π_n(e)`: the success probability of a trial of level `n` with entrance `e`. -/
noncomputable def piN (d : ℕ) (lam : ℝ) (sc : Scale) (n : ℕ) (e : Site d) : ℝ :=
  (marksLaw d lam sc).real {ξ | (trial d sc ξ n e).isSome}

end Short
end ArwLongrange
