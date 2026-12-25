import StoredChipsThreshold.Statements
import StoredChips.Defs

/-!
The definitions used by the claims of the threshold theorem.

There is one notion of a jump count, `jumps V t e b`: the numbers of jumps when the input `t` is
stabilized in the finite set `V`, read from directions `e` and sequences of heights `b` at the sites
of `ℤ^d`. Three systems are instances of it: the rule itself, with `b` from `heightLaw`; ordinary
walks killed outside `V`, whose sites store nothing (`store 0`); and the first of the two stages of
the paper, whose sites store `B` particles and send every other one (`store B`).

Cubes given by a corner and a side are `ArwDensity.shift d z (ArwDensity.cube d m)`, as in the
library's bounds for the Green function; the cubes `Q_L(x)` of the paper are `StoredChips.centred x
L`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-! ### Directions and heights at the sites of `ℤ^d`, and their law -/

/-- Directions at every site; the entry `k` is used by the `(k+1)`-st jump. -/
abbrev DirSt (d : ℕ) := Site d → ℕ → Fin d × Bool

/-- Heights at every site; the entry `0` is the initial height, the entry `n` the height after `n`
arrivals. -/
abbrev HtSt (R : Rule) (d : ℕ) := Site d → ℕ → Fin (R.B + 1)

/-- Independent uniform directions. -/
noncomputable def dirLaw (d : ℕ) [NeZero d] : Measure (DirSt d) :=
  Measure.infinitePi fun _ : Site d =>
    Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype (Fin d × Bool)).toMeasure

/-- Independent chains of the rule, the one at `x` started from the height `x0 x`. -/
noncomputable def heightLaw (R : Rule) (d : ℕ) (x0 : Site d → Fin (R.B + 1)) :
    Measure (HtSt R d) :=
  Measure.infinitePi fun x => chainLaw R (x0 x)

/-- Directions and chains, independent of each other. -/
noncomputable def stackLaw (R : Rule) (d : ℕ) [NeZero d] (x0 : Site d → Fin (R.B + 1)) :
    Measure (DirSt d × HtSt R d) :=
  (dirLaw d).prod (heightLaw R d x0)

/-- Poisson input of mean `p`, directions, and chains from the height `0`, all independent. -/
noncomputable def testLaw (R : Rule) (d : ℕ) [NeZero d] (p : ℝ≥0) :
    Measure ((Site d → ℕ) × DirSt d × HtSt R d) :=
  (poissonInput d p).prod (stackLaw R d fun _ => 0)

/-- Sequences of heights that start at `0` and rise by at most `1`; almost all have this property
under `heightLaw` from the height `0`. -/
def FromZero {B : ℕ} (b : Site d → ℕ → Fin (B + 1)) : Prop :=
  ∀ x, b x 0 = 0 ∧ ∀ n, (b x (n + 1) : ℕ) ≤ (b x n : ℕ) + 1

/-! ### The jump count -/

/-- The number of particles that the first `n` jumps from `y` send to `x`. -/
def sentTo (e : DirSt d) (y x : Site d) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k => nbr y (e y k) = x).card

/-- The number of jumps required after `n` arrivals, read from the heights `s`: the sum of `h + 1 -
k` over the first `n` changes from `h` to `k`. If the heights rise by at most `1`, it is `n` plus
the initial height minus the present one. -/
def needed {B : ℕ} (s : ℕ → Fin (B + 1)) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, ((s k : ℕ) + 1 - (s (k + 1) : ℕ))

/-- A function on `ℕ` at a possibly infinite argument: the supremum of its values up to there. -/
noncomputable def upto (f : ℕ → ℕ) (m : ℕ∞) : ℕ∞ := ⨆ (n : ℕ) (_ : (n : ℕ∞) ≤ m), (f n : ℕ∞)

/-- The number of particles that come to `x` when every site `y` of `V` has made `u y` jumps. -/
def deliver (V : Finset (Site d)) (e : DirSt d) (u : Site d → ℕ) (x : Site d) : ℕ :=
  ∑ y ∈ V, sentTo e y x (u y)

/-- The jumps required when the numbers of jumps are `u`; `0` outside `V`. -/
noncomputable def required {B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (u : Site d → ℕ∞) : Site d → ℕ∞ :=
  fun x => if x ∈ V then
    upto (needed (b x)) ((t x : ℕ∞) + ∑ y ∈ V, upto (sentTo e y x) (u y)) else 0

/-- The jump counts `U_V` for the input `t`: the least `u` with at least the jumps that it requires.
Particles that leave `V` are lost. -/
noncomputable def jumps {B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) : Site d → ℕ∞ :=
  sInf {u | required V t e b u ≤ u}

/-- A legal list of jumps: every entry is a site of `V` that has made fewer jumps than required when
its turn comes. -/
def LegalList {B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (hk : k < l.length), l[k] ∈ V ∧
    (l.take k).count l[k]
      < needed (b l[k]) (t l[k] + deliver V e (fun y => (l.take k).count y) l[k])

/-- After the numbers of jumps `u` no site of `V` has to jump. -/
def StableAt {B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (u : Site d → ℕ) : Prop :=
  ∀ x ∈ V, needed (b x) (t x + deliver V e u x) ≤ u x

/-- The jump counts as natural numbers; an infinite count, which has probability zero, gives `0`. -/
noncomputable def madeJumps {B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ)
    (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) : Site d → ℕ :=
  fun x => (jumps V t ω.1 ω.2 x).toNat

/-- The numbers of arrivals, the input included; `0` outside `V`. -/
noncomputable def arrived {B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ)
    (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) : Site d → ℕ :=
  fun x => if x ∈ V then t x + deliver V ω.1 (madeJumps V t ω) x else 0

/-- The terminal heights. -/
noncomputable def terminal {B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ)
    (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) : Site d → Fin (B + 1) :=
  fun x => ω.2 x (arrived V t ω x)

/-- What is left of sequences at the sites after the first `u x` entries at every site `x`. -/
def after {α : Type} (f : Site d → ℕ → α) (u : Site d → ℕ) : Site d → ℕ → α :=
  fun x k => f x (u x + k)

/-- The first `u x` directions at every site `x`; the others are replaced by a fixed one. -/
def usedDirs [NeZero d] (e : DirSt d) (u : Site d → ℕ) : DirSt d :=
  fun x k => if k < u x then e x k else ((0 : Fin d), true)

/-- What a stabilization reads: the numbers of jumps and of arrivals, the used directions, and the
heights up to the terminal one, which is repeated. -/
noncomputable def readPart [NeZero d] {B : ℕ} (V : Finset (Site d)) (t : Site d → ℕ)
    (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) :
    (Site d → ℕ) × (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1)) :=
  (madeJumps V t ω, arrived V t ω, usedDirs ω.1 (madeJumps V t ω),
    fun x n => ω.2 x (min n (arrived V t ω x)))

/-! ### Ordinary walks and the two stages -/

/-- The heights of a site that stores its first `B` particles and sends every later one. -/
def store (B : ℕ) (n : ℕ) : Fin (B + 1) := ⟨min n B, Nat.lt_succ_of_le (min_le_right n B)⟩

/-- The visits, starts included, of walks killed on leaving `V`, `s x` of them started at `x`, read
from the directions `e`: every arrival is followed by a jump. -/
noncomputable def walkVisits (V : Finset (Site d)) (s : Site d → ℕ) (e : DirSt d) : Site d → ℕ∞ :=
  jumps V s e fun _ => store 0

/-- The jumps of the first stage: the halves `⌊h/2⌋` move until exit or until they come to a site
with fewer than `B` particles. -/
noncomputable def firstJ (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) (e : DirSt d) :
    Site d → ℕ :=
  madeJumps V (fun x => h x / 2) (e, fun _ => store B)

/-- After the first stage, which is finite, every site of `V` holds `B` particles. -/
def Full (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) (e : DirSt d) : Prop :=
  ∀ x ∈ V, jumps V (fun y => h y / 2) e (fun _ => store B) x ≠ ⊤ ∧
    B ≤ arrived V (fun y => h y / 2) (e, fun _ => store B) x

/-- The visits of the second stage: the halves `⌈h/2⌉` walk to exit on the directions that the first
stage has not used. -/
noncomputable def secondVisits (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) (e : DirSt d) :
    Site d → ℕ∞ :=
  walkVisits V (fun x => (h x + 1) / 2) (after e (firstJ B V h e))

/-- The jumps of both stages. -/
noncomputable def bothJ (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) (e : DirSt d) :
    Site d → ℕ :=
  fun x => firstJ B V h e x + (secondVisits B V h e x).toNat

/-- The arrivals `l_x` in both stages, the input included; `0` outside `V`. -/
noncomputable def bothA (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) (e : DirSt d) :
    Site d → ℕ :=
  fun x => if x ∈ V then h x + deliver V e (bothJ B V h e) x else 0

/-- The excess at a site of `V` that holds `B` particles and keeps the height `b x 0`. -/
def excess {B : ℕ} (V : Finset (Site d)) (b : Site d → ℕ → Fin (B + 1)) (x : Site d) : ℕ :=
  if x ∈ V then B - (b x 0 : ℕ) else 0

/-- The run from `B` particles at every site of `V` of which `b x 0` are kept: the excess jumps, and
what it delivers is stabilized with the directions and heights that follow. These are the numbers of
jumps after those of the excess. -/
noncomputable def restartJumps {B : ℕ} (V : Finset (Site d))
    (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) : Site d → ℕ∞ :=
  jumps V (deliver V ω.1 (excess V ω.2)) (after ω.1 (excess V ω.2)) ω.2

/-- The terminal heights of the run of `restartJumps`. -/
noncomputable def restartHeights {B : ℕ} (V : Finset (Site d))
    (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) : Site d → Fin (B + 1) :=
  terminal V (deliver V ω.1 (excess V ω.2)) (after ω.1 (excess V ω.2), ω.2)

/-- The law of the height after `t` arrivals at the height `h`. -/
noncomputable def kPow (R : Rule) : ℕ → Fin (R.B + 1) → PMF (Fin (R.B + 1))
  | 0, h => PMF.pure h
  | t + 1, h => (kPow R t h).bind R.K

/-- A family on `V` extended to `ℤ^d` by a constant. -/
noncomputable def extend {α : Type} {V : Finset (Site d)} (f : V → α) (a : α) (x : Site d) : α :=
  if h : x ∈ V then f ⟨x, h⟩ else a

/-! ### Potentials and harmonic extensions -/

/-- The potential `G_V f` at `x`, and `0` for `x` outside `V`. In particular `gpot V 1` is the mean
lifetime `τ_V`. -/
noncomputable def gpot (V : Finset (Site d)) (f : Site d → ℝ) (x : Site d) : ℝ :=
  ext0 V (pot d V fun i => f i) x

/-- The exterior boundary: the neighbours of sites of `Q` that are not in `Q`. -/
def outerBd (Q : Finset (Site d)) : Finset (Site d) :=
  (Q.biUnion fun x => Finset.univ.image (nbr x)) \ Q

/-- The mean number of particles that come to `x` when every site `y` of the exterior boundary sends
`f y` particles in uniform directions. -/
noncomputable def enterMean (Q : Finset (Site d)) (f : Site d → ℝ) (x : Site d) : ℝ :=
  ∑ y ∈ outerBd Q, f y * ((Finset.univ.filter fun a : Fin d × Bool => nbr y a = x).card : ℝ)
    / (2 * (d : ℝ))

/-- `H_Q f`: on `Q` the potential of `enterMean Q f`, elsewhere `f`. Claim `HarmonicExtension` says
that it is the harmonic extension of `f`. -/
noncomputable def harm (Q : Finset (Site d)) (f : Site d → ℝ) (x : Site d) : ℝ :=
  if x ∈ Q then gpot Q (enterMean Q f) x else f x

/-- The side `⌊L^(1/(2d))⌋` of the small cubes. -/
noncomputable def side (d L : ℕ) : ℕ := ⌊(L : ℝ) ^ (1 / (2 * (d : ℝ)))⌋₊

/-! ### Tests -/

/-- The input of the test on `Q`: `t` inside, and what the first `bd y` directions at the sites `y`
of the exterior boundary send into `Q`. -/
def testInput (Q : Finset (Site d)) (t bd : Site d → ℕ) (e : DirSt d) (x : Site d) : ℕ :=
  t x + deliver (outerBd Q) e bd x

/-- The jump counts of the test on `Q`. -/
noncomputable def testJumps {B : ℕ} (Q : Finset (Site d)) (t bd : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) : Site d → ℕ∞ :=
  jumps Q (testInput Q t bd e) e b

/-- The terminal heights of the test as real numbers. -/
noncomputable def testEta {R : Rule} (Q : Finset (Site d)) (bd : Site d → ℕ)
    (ω : (Site d → ℕ) × DirSt d × HtSt R d) (x : Site d) : ℝ :=
  ((terminal Q (testInput Q ω.1 bd ω.2.1) ω.2 x : ℕ) : ℝ)

/-- The jump counts along the centred cubes. -/
noncomputable def limJumps {B : ℕ} (t : Site d → ℕ) (ω : DirSt d × (Site d → ℕ → Fin (B + 1)))
    (x : Site d) : ℕ∞ :=
  ⨆ n : ℕ, jumps (centred 0 n) t ω.1 ω.2 x

/-- The square of the Euclidean norm. -/
def normSq (x : Site d) : ℝ := ∑ i, (x i : ℝ) ^ 2

/-- `w_r(x) = a (r^2 - |x|^2)_+`, with the Euclidean norm. -/
noncomputable def bump (a : ℝ) (r : ℕ) (x : Site d) : ℝ := max (a * ((r : ℝ) ^ 2 - normSq x)) 0

end HeightStacks.Threshold
