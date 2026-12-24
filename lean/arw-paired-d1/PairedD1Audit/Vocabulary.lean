import Mathlib

/-!
The definitions of the challenge: the stochastic sandpile on `n` sites with its driven chain, and
the critical density of the stochastic sandpile on the line. Only Mathlib is used.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PairedD1Audit

/-! ### Stabilization on `n` sites

The index `i : Fin n` stands for the site `i + 1` of `{1, ..., n}`. -/

/-- The neighbour of the integer `z`: to the right if `d` is `true`, to the left otherwise. -/
def neighbour (z : ℤ) (d : Bool) : ℤ := z + if d then 1 else -1

/-- One more particle at the index `z`. It is lost if `z` is not the index of a site. -/
def put {n : ℕ} (z : ℤ) (m : Fin n → ℕ) : Fin n → ℕ :=
  fun j => m j + if (j : ℤ) = z then 1 else 0

/-- The number of particles at every site, and the sites to which a particle has jumped. -/
abbrev State (n : ℕ) := (Fin n → ℕ) × Finset (Fin n)

/-- The site `i` topples: two particles leave it, in the directions `d` and `e`. -/
def topple {n : ℕ} (i : Fin n) (d e : Bool) (s : State n) : State n :=
  (put (neighbour i e) (put (neighbour i d) (Function.update s.1 i (s.1 i - 2))),
    s.2 ∪ Finset.univ.filter fun j : Fin n =>
      (j : ℤ) = neighbour i d ∨ (j : ℤ) = neighbour i e)

/-- The sites with at least two particles. -/
def unstable {n : ℕ} (m : Fin n → ℕ) : Finset (Fin n) := Finset.univ.filter fun i => 2 ≤ m i

/-- One step of stabilization: the leftmost site with at least two particles topples, the two
directions being independent and fair. A stable state does not change. -/
noncomputable def step {n : ℕ} (s : State n) : PMF (State n) :=
  if h : (unstable s.1).Nonempty then
    (PMF.uniformOfFintype (Bool × Bool)).map fun d => topple ((unstable s.1).min' h) d.1 d.2 s
  else PMF.pure s

/-- The state after `k` steps of stabilization. -/
noncomputable def run {n : ℕ} : ℕ → State n → PMF (State n)
  | 0, s => PMF.pure s
  | k + 1, s => (step s).bind (run k)

/-- The probability that the stabilization of the configuration `m` is ever in `A`. It is used only
for sets `A` which are not left once they are entered. -/
noncomputable def chance {n : ℕ} (m : Fin n → ℕ) (A : Set (State n)) : ℝ :=
  ⨆ k : ℕ, ((run k (m, ∅)).toOuterMeasure A).toReal

/-! ### The driven chain -/

/-- The configuration with one particle where `x` is `true` and none elsewhere. -/
def conf {n : ℕ} (x : Fin n → Bool) : Fin n → ℕ := fun i => if x i then 1 else 0

/-- One step of the driven chain, on weights of stable configurations: a particle is added at a
uniform site and the configuration is stabilized. -/
noncomputable def driven {n : ℕ} (p : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun y => (∑ i : Fin n, ∑ x, p x * chance (conf x + Pi.single i 1) {s | s.1 = conf y}) / n

/-- `p` is a stationary law of the driven chain. -/
def IsStationary {n : ℕ} (p : (Fin n → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ driven p = p

/-! ### Observables of a stable configuration -/

/-- The probability of the event `E` under the weights `p`. -/
noncomputable def prob {n : ℕ} (p : (Fin n → Bool) → ℝ) (E : Set (Fin n → Bool)) : ℝ :=
  ∑ y, E.indicator p y

/-- The number of particles at the indices `a, ..., a + m - 1`. -/
def count {n : ℕ} (a m : ℕ) (y : Fin n → Bool) : ℝ :=
  ((Finset.univ.filter fun i : Fin n => a ≤ (i : ℕ) ∧ (i : ℕ) < a + m ∧ y i = true).card : ℝ)

/-- The pattern at the indices `a, ..., a + m - 1`. -/
def window {n m : ℕ} (a : ℕ) (h : a + m ≤ n) (y : Fin n → Bool) : Fin m → Bool :=
  fun i => y ⟨a + i, by omega⟩

/-- The mean of `f` under the weights `p`. -/
noncomputable def mean {n : ℕ} (p f : (Fin n → Bool) → ℝ) : ℝ := ∑ y, p y * f y

/-- The variance of `f` under the weights `p`. -/
noncomputable def var {n : ℕ} (p f : (Fin n → Bool) → ℝ) : ℝ := ∑ y, p y * (f y - mean p f) ^ 2

/-- The probability that a particle jumps to the site `j` when one particle is added at the site
`i` to a configuration with the weights `p` and the result is stabilized. -/
noncomputable def reach {n : ℕ} (p : (Fin n → Bool) → ℝ) (i j : Fin n) : ℝ :=
  ∑ x, p x * chance (conf x + Pi.single i 1) {s | j ∈ s.2}

/-! ### The critical density on the line -/

/-- Independent Poisson numbers of particles of mean `r` at the points of `ℤ`, and at every point an
independent sequence of fair directions. -/
noncomputable def lineLaw (r : ℝ≥0) : Measure ((ℤ → ℕ) × (ℤ → ℕ → Bool)) :=
  (Measure.infinitePi fun _ : ℤ => poissonMeasure r).prod
    (Measure.infinitePi fun _ : ℤ => Measure.infinitePi fun _ : ℕ =>
      (PMF.uniformOfFintype Bool).toMeasure)

/-- The point `x` topples: two particles leave it along its next two directions. One component
is the configuration, the other one the number of jumps made from each point. -/
def lineTopple (ins : ℤ → ℕ → Bool) (s : (ℤ → ℕ) × (ℤ → ℕ)) (x : ℤ) : (ℤ → ℕ) × (ℤ → ℕ) :=
  let a := neighbour x (ins x (s.2 x))
  let b := neighbour x (ins x (s.2 x + 1))
  let m := Function.update s.1 x (s.1 x - 2)
  let m' := Function.update m a (m a + 1)
  (Function.update m' b (m' b + 1), Function.update s.2 x (s.2 x + 2))

/-- Topple the points of `l` in order. -/
def lineRun (ω : (ℤ → ℕ) × (ℤ → ℕ → Bool)) (l : List ℤ) : (ℤ → ℕ) × (ℤ → ℕ) :=
  l.foldl (lineTopple ω.2) (ω.1, fun _ => 0)

/-- Every point of `l` holds at least two particles when its turn comes. -/
def Legal (ω : (ℤ → ℕ) × (ℤ → ℕ → Bool)) (l : List ℤ) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), 2 ≤ (lineRun ω (l.take k)).1 l[k]

/-- Fixation at Poisson mean `r`: almost surely the number of topplings of the origin is bounded
over all legal finite sequences of topplings. -/
def Fixates (r : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂lineLaw r, ∃ K : ℕ, ∀ l : List ℤ, Legal ω l → l.count 0 ≤ K

/-- The critical density of the stochastic sandpile on `ℤ`: the supremum of the Poisson means at
which there is fixation, in the sense of the stacks of directions (it is `0` if these means are
unbounded). That this is fixation of the system in continuous time is not formalised, and
`rho < 1` is not proved here. -/
noncomputable def rho : ℝ≥0 := sSup {r | Fixates r}

end PairedD1Audit
