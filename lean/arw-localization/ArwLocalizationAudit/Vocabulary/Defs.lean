/-
The definitions of the module `ArwDensity/Defs.lean` (library arw-density) that the statement of the challenge uses,
restated under their library names. The code is copied from that module, and the comparator rejects the solution if
a definition used by the statement differs.
-/
import ArwLocalizationAudit.Vocabulary.Grid
import ArwLocalizationAudit.Vocabulary.BStatements

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

/-- `{-n, ..., n}^d`. -/
def box (d n : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- `{0, ..., w-1}^d`. -/
def cube (d w : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) w

/-- The origin, as a site of a box. -/
def origin (d n : ℕ) : box d n :=
  ⟨0, Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr ⟨by simp, by simp⟩⟩

/-- Independent Poisson(`r`) numbers of active particles. -/
noncomputable def input {V : Type} [Fintype V] (r : ℝ≥0) : Measure (V → ℕ) :=
  Measure.pi fun _ => ProbabilityTheory.poissonMeasure r

/-- The terminal law from Poisson(`r`) input plus the fixed particles `a`. -/
noncomputable def muAdd (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (r : ℝ≥0) (a : V → ℕ)
    (y : V → Bool) : ℝ :=
  ∫ ξ, law (grid d lam V) (ξ + a) y ∂input r

/-- The terminal law from Poisson(`r`) input. -/
noncomputable def mu (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (r : ℝ≥0) : (V → Bool) → ℝ :=
  muAdd d lam V r 0

/-- Number of occupied sites of a pattern. -/
def occ {V : Type} [Fintype V] (y : V → Bool) : ℕ :=
  (Finset.univ.filter fun v => y v = true).card

/-- Mean number of occupied sites under `p`. -/
noncomputable def meanCount {V : Type} [Fintype V] [DecidableEq V] (p : (V → Bool) → ℝ) : ℝ :=
  ∑ y, p y * (occ y : ℝ)

/-- Input mean minus final mean: the expected number of particles which jump out of `V`
(`E N = r|V| - E M`, where `N` is the number of particles which jump out and `M` the number which
stay). -/
noncomputable def lossM (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (r : ℝ≥0) : ℝ :=
  (r : ℝ) * (V.card : ℝ) - meanCount (mu d lam V r)

/-- Mean density of the wired law on `V`. -/
noncomputable def meanDens (d : ℕ) (lam : ℝ) (V : Finset (Site d)) : ℝ :=
  meanCount (wired d lam V) / (V.card : ℝ)

/-- Probability under the wired law on the box that the density differs from `m` by more
than `ε`. -/
noncomputable def boxFluct (d : ℕ) (lam : ℝ) (n : ℕ) (m ε : ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : box d n → Bool =>
      ε < |(occ y : ℝ) / ((box d n).card : ℝ) - m|),
    wired d lam (box d n) y

/-- One step of the driven-dissipative chain acting on laws `p` of stable
patterns: one active particle is added at a uniform site of `V`, then `V` is stabilized.
On the empty set the value is `0`. -/
noncomputable def driven (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (p : (V → Bool) → ℝ) :
    (V → Bool) → ℝ :=
  fun y => (∑ i : V, addAt (grid d lam V) i p y) / (V.card : ℝ)

/-- Probability, over the instructions, that `x` has no particle after all other sites of `V`
are stabilized from `h`. -/
noncomputable def missAt (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (x : V) (h : V → ℕ) : ℝ :=
  stab (grid d lam V) (Finset.univ.erase x) (fun ζ => if ζ x = some 0 then 1 else 0)
    (fun v => some (h v))

/-- The same, averaged over Poisson(`r`) input. -/
noncomputable def missProb (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (x : V) (r : ℝ≥0) : ℝ :=
  ∫ h, missAt d lam V x h ∂input r

/-- `missProb` at the origin of the box. -/
noncomputable def missBox (d : ℕ) (lam : ℝ) (r : ℝ≥0) (n : ℕ) : ℝ :=
  missProb d lam (box d n) (origin d n) r

/-- Probability that at least `K` instructions are used at the origin when the box is
stabilized from Poisson(`r`) input. -/
noncomputable def reachProb (d : ℕ) (lam : ℝ) (r : ℝ≥0) (n K : ℕ) : ℝ :=
  ∫ h, reachX (grid d lam (box d n)) (origin d n) (Finset.univ.erase (origin d n)) K
    (fun v => some (h v)) ∂input r

/-- Fixation at Poisson mean `r`: the number of instructions used at the origin of the boxes is
tight.

In words, `reachX N x U K` of the library, for `U` all sites of `N` but `x`, is the probability
that at least `K` instructions are used at `x` when `N` is stabilized: it stabilizes `U`, then, if
`x` has an active particle, uses one instruction at `x` and asks for `K - 1` more, and otherwise
gives `0`. So `reachProb d lam r n K` is the probability, over Poisson(`r`) input and the
instructions, that at least `K` instructions are used at the origin when `[-n, n]^d` is
stabilized, and `Fixates` says that this is small for large `K`, uniformly in `n`. That this is
fixation of the continuous-time system is not formalized. -/
def Fixates (d : ℕ) (lam : ℝ) (r : ℝ≥0) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, reachProb d lam r n K < ε

/-- The threshold: the supremum of the fixating Poisson means.

In Lean the supremum of an unbounded set is `0`. The conclusion `0 < rhoC` of the density conjecture rules
that case out. -/
noncomputable def rhoC (d : ℕ) (lam : ℝ) : ℝ≥0 := sSup {r | Fixates d lam r}

/-- Probability under `p` of the pattern `σ` on `W`, sites of `W` outside `V` read as vacant. -/
noncomputable def cylP (d : ℕ) (V W : Finset (Site d)) (p : (V → Bool) → ℝ) (σ : W → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : V → Bool =>
      ∀ w : W, (if h : (w : Site d) ∈ V then x ⟨w, h⟩ else false) = σ w), p x

/-- `μ` is the translation-invariant local limit of the laws `p V` as `V` grows. -/
def IsLocalLimit (d : ℕ) (p : (V : Finset (Site d)) → (V → Bool) → ℝ)
    (μ : Measure (Site d → Bool)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ z : Site d, μ.map (fun ω y => ω (y + z)) = μ) ∧
    ∀ (W : Finset (Site d)) (σ : W → Bool),
      Tendsto (fun V : Finset (Site d) => cylP d V W (p V) σ) atTop
        (𝓝 (μ.real {ω | ∀ w : W, ω w = σ w}))

/-- `μ` is the infinite-volume limit of the wired laws. -/
def IsWiredLimit (d : ℕ) (lam : ℝ) (μ : Measure (Site d → Bool)) : Prop :=
  IsLocalLimit d (wired d lam) μ

/-- Probability that the origin is occupied. -/
noncomputable def dens (d : ℕ) (μ : Measure (Site d → Bool)) : ℝ := μ.real {ω | ω 0 = true}

/-- One instruction: `none` is a sleep attempt, `some p` a jump in direction `p`. -/
abbrev Instr (d : ℕ) := Option (Fin d × Bool)

instance instMeasurableSpaceInstr (d : ℕ) : MeasurableSpace (Instr d) := ⊤

/-- Sleep with probability `lam / (1 + lam)`, otherwise a uniform neighbour. -/
noncomputable def instrLaw (d : ℕ) (lam : ℝ) : Measure (Instr d) :=
  ENNReal.ofReal (lam / (1 + lam)) • Measure.dirac (none : Instr d)
    + ∑ p : Fin d × Bool,
        ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) • Measure.dirac (some p : Instr d)

/-- The numbers of particles and the instructions at every site. -/
abbrev Stacks (d : ℕ) := (Site d → ℕ) × (Site d → ℕ → Instr d)

/-- Independent Poisson(`r`) numbers and independent instructions. -/
noncomputable def stackMeasure (d : ℕ) (lam : ℝ) (r : ℝ≥0) : Measure (Stacks d) :=
  (Measure.infinitePi fun _ : Site d => ProbabilityTheory.poissonMeasure r).prod
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam)

/-- Use one instruction at `x`. -/
def useInstr (d : ℕ) (x : Site d) (ins : Instr d) (η : Site d → Option ℕ) : Site d → Option ℕ :=
  match ins with
  | none => Function.update η x (sleepTry (η x))
  | some p =>
    let η' := Function.update η x (some (actives (η x) - 1))
    Function.update η' (nbr x p) (arrive (η' (nbr x p)))

/-- Topple `x`: use its next instruction. The state is the configuration together with the
number of instructions used at each site. -/
def toppleAt (d : ℕ) (ω : Stacks d) (s : (Site d → Option ℕ) × (Site d → ℕ)) (x : Site d) :
    (Site d → Option ℕ) × (Site d → ℕ) :=
  (useInstr d x (ω.2 x (s.2 x)) s.1, Function.update s.2 x (s.2 x + 1))

/-- Topple the sites of `l` in order, starting with all particles active. -/
def runList (d : ℕ) (ω : Stacks d) (l : List (Site d)) :
    (Site d → Option ℕ) × (Site d → ℕ) :=
  l.foldl (toppleAt d ω) (fun x => some (ω.1 x), fun _ => 0)

/-- Every site of `l` is in `V` and has an active particle when its turn comes. -/
def Legal (d : ℕ) (V : Finset (Site d)) (ω : Stacks d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), l[k] ∈ V ∧ 0 < actives ((runList d ω (l.take k)).1 l[k])

/-- Number of instructions used at `x` when `V` is stabilized. -/
noncomputable def odoV (d : ℕ) (V : Finset (Site d)) (ω : Stacks d) (x : Site d) : ℕ∞ :=
  ⨆ (l : List (Site d)) (_ : Legal d V ω l), (l.count x : ℕ∞)

/-- The odometer of `ℤ^d`. -/
noncomputable def odometer (d : ℕ) (ω : Stacks d) (x : Site d) : ℕ∞ :=
  ⨆ V : Finset (Site d), odoV d V ω x

/-- Number of jumps among the first `k` instructions of `x`. -/
def jumpsOut (d : ℕ) (ω : Stacks d) (x : Site d) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun j => ω.2 x j ≠ none).card

end ArwDensity
