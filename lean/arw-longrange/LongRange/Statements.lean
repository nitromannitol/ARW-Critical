/-
Activated random walk on `ℤ^d` with power-law steps, started from one active particle among
independent sleepers, as the tail exponent `α` tends to zero: definitions and the statements to be
proved.
-/
import ArwDensity.Defs

open MeasureTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwLongrange

variable {d : ℕ}

/-! ## The step law -/

/-- The Euclidean norm on the lattice. -/
noncomputable def euclNorm (x : Site d) : ℝ := Real.sqrt (∑ i, ((x i : ℝ)) ^ 2)

/-- `|x| ^ (-d - α)` away from the origin, and `0` at the origin. -/
noncomputable def weight (α : ℝ) (x : Site d) : ℝ :=
  open Classical in if x = 0 then 0 else euclNorm x ^ (-((d : ℝ) + α))

/-- The normalizing constant `ε`. -/
noncomputable def eps (d : ℕ) (α : ℝ) : ℝ := (∑' x : Site d, weight α x)⁻¹

/-- The step distribution `P`. -/
noncomputable def stepP (α : ℝ) (x : Site d) : ℝ := eps d α * weight α x

/-- `P^{*2}(0)`. -/
noncomputable def returnTwo (d : ℕ) (α : ℝ) : ℝ := ∑' x : Site d, stepP α x * stepP α (-x)

/-- The law of one step. -/
noncomputable def stepLaw (d : ℕ) (α : ℝ) : Measure (Site d) :=
  Measure.sum fun x : Site d => ENNReal.ofReal (stepP α x) • Measure.dirac x

/-- `s = λ / (1 + λ)`. -/
noncomputable def sOf (lam : ℝ) : ℝ := lam / (1 + lam)

/-- `u = 1 - s`. -/
noncomputable def uOf (lam : ℝ) : ℝ := 1 - sOf lam

/-- A coin showing `true` with probability `p`. -/
noncomputable def coin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-! ## The particle system

The process is given by stacks of instructions at the sites and legal topplings. An instruction is
`none`, a sleep attempt, or `some y`, a jump by `y`. A state of a site is `none` (one sleeping
particle) or `some k` (`k` active particles). -/

/-- One instruction. -/
abbrev Step (d : ℕ) := Option (Site d)

instance instMeasurableSpaceStep (d : ℕ) : MeasurableSpace (Step d) := ⊤

/-- Sleep with probability `s`, otherwise a jump with law `P`. -/
noncomputable def instrLawP (d : ℕ) (lam α : ℝ) : Measure (Step d) :=
  ENNReal.ofReal (sOf lam) • Measure.dirac none
    + ENNReal.ofReal (uOf lam) • (stepLaw d α).map some

/-- The initial sleepers and the instructions at every site. -/
abbrev Env (d : ℕ) := (Site d → Bool) × (Site d → ℕ → Step d)

/-- Independent sleepers of density `r` and independent instructions. -/
noncomputable def law (d : ℕ) (lam α r : ℝ) : Measure (Env d) :=
  (Measure.infinitePi fun _ : Site d => coin r).prod
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLawP d lam α)

/-- Use one instruction at `x`. -/
def useStep (x : Site d) (ins : Step d) (η : Site d → Option ℕ) : Site d → Option ℕ :=
  match ins with
  | none => Function.update η x (sleepTry (η x))
  | some y =>
    let η' := Function.update η x (some (actives (η x) - 1))
    Function.update η' (x + y) (arrive (η' (x + y)))

/-- Topple `x`: use its next instruction. -/
def topple (ins : Site d → ℕ → Step d) (c : (Site d → Option ℕ) × (Site d → ℕ)) (x : Site d) :
    (Site d → Option ℕ) × (Site d → ℕ) :=
  (useStep x (ins x (c.2 x)) c.1, Function.update c.2 x (c.2 x + 1))

/-- Topple the sites of `l` in order, from the configuration `η`. -/
def run (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d) (l : List (Site d)) :
    (Site d → Option ℕ) × (Site d → ℕ) :=
  l.foldl (topple ins) (η, fun _ => 0)

/-- Every site of `l` has an active particle when its turn comes. -/
def Legal (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), 0 < actives ((run η ins (l.take k)).1 l[k])

/-- The number of jumps in the topplings `l`. -/
def jumpCount (ins : Site d → ℕ → Step d) (l : List (Site d)) : ℕ :=
  ∑ x ∈ l.toFinset, ((Finset.range (l.count x)).filter fun j => ins x j ≠ none).card

/-- The total number of jumps from the configuration `η`. -/
noncomputable def jumps (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d) : ℕ∞ :=
  ⨆ (l : List (Site d)) (_ : Legal η ins l), (jumpCount ins l : ℕ∞)

/-- The number of distinct sites which hold an active particle at some time. -/
noncomputable def range (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d) : ℕ∞ :=
  {x : Site d | ∃ l : List (Site d), Legal η ins l ∧ 0 < actives ((run η ins l).1 x)}.encard

/-- One active particle at the origin, with no sleeper there, and sleepers where `a` says. -/
def seedInit (a : Site d → Bool) : Site d → Option ℕ :=
  fun x => if x = 0 then some 1 else if a x then none else some 0

/-- `β x` active particles added at `x`; a sleeper at a site which receives one is reactivated. -/
def addInit (β : Site d →₀ ℕ) (a : Site d → Bool) : Site d → Option ℕ :=
  fun x => if β x = 0 then (if a x then none else some 0) else some (β x + if a x then 1 else 0)

/-- The total number `J` of jumps from the single seed. -/
noncomputable def J (ω : Env d) : ℕ∞ := jumps (seedInit ω.1) ω.2

/-- The number `R` of visited sites from the single seed. -/
noncomputable def R (ω : Env d) : ℕ∞ := range (seedInit ω.1) ω.2

/-- The survival probability `θ_α(r)`. -/
noncomputable def theta (d : ℕ) (lam α r : ℝ) : ℝ := (law d lam α r).real {ω | R ω = ⊤}

/-- The survival threshold `ρ_⋆(α)`. -/
noncomputable def rhoStar (d : ℕ) (lam α : ℝ) : ℝ :=
  sInf {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta d lam α r}

/-! ## The truncated-history branching process

The vertices of a tree with at most two children at each vertex are processed breadth first. Each
vertex is a visit to a site. It reads the bit stored by the most recent earlier visit to the same
site in the subtree of its ancestor `h` levels up (of the root, when the depth is less than `h`), or
a fresh Bernoulli(`r`) bit when there is none. It draws a new Bernoulli(`s`) bit `b`, stores it, and
has `1 + a - b` children, each one step of law `P` away. -/

/-- The randomness at one address: the fresh old bit, the new bit, and the step which leads there.
The step at the root is not used. -/
abbrev Mark (d : ℕ) := Bool × Bool × Site d

/-- A processed vertex. -/
structure Visit (d : ℕ) where
  /-- The address in the binary tree. -/
  addr : List (Fin 2)
  /-- The site visited. -/
  pos : Site d
  /-- The bit stored. -/
  bit : Bool

/-- The processed vertices, the most recent first, and the queue of vertices with their sites. -/
abbrev Exploration (d : ℕ) := List (Visit d) × List (List (Fin 2) × Site d)

/-- Process the first vertex of the queue. -/
def explore (h : ℕ) (ω : List (Fin 2) → Mark d) : Exploration d → Exploration d
  | (done, []) => (done, [])
  | (done, (w, x) :: rest) =>
    let old : Bool :=
      match done.find? fun v => decide (v.pos = x ∧ w.take (w.length - h) <+: v.addr) with
      | some v => v.bit
      | none => (ω w).1
    let new : Bool := (ω w).2.1
    let children := (List.range (1 + old.toNat - new.toNat)).map fun i =>
      let c := w ++ [Fin.ofNat 2 i]
      (c, x + (ω c).2.2)
    (⟨w, x, new⟩ :: done, rest ++ children)

/-- The law of the marks. -/
noncomputable def markLaw (d : ℕ) (lam α r : ℝ) : Measure (List (Fin 2) → Mark d) :=
  Measure.infinitePi fun _ => (coin r).prod ((coin (sOf lam)).prod (stepLaw d α))

/-- The expected number of vertices: the sum over `n` of the probability that the queue is not
empty after `n` vertices have been processed. -/
noncomputable def meanSize (d : ℕ) (lam α : ℝ) (h : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, markLaw d lam α r {ω | ((explore h ω)^[n] ([], [([], 0)])).2 ≠ []}

/-- The critical density `r_h(α)` of the process with lookback depth `h`: the least density at which
the expected number of vertices is infinite. -/
noncomputable def rCrit (d : ℕ) (lam α : ℝ) (h : ℕ) : ℝ :=
  sInf {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ meanSize d lam α h r = ⊤}

/-! ## The first theorem -/

/-- The threshold is within `O(ε^q)` of the critical density of the branching process. -/
def LocalizationStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → q ≤ h →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rhoStar d lam α - rCrit d lam α h| ≤ C * eps d α ^ q

/-- `ρ_⋆ = s + s u P^{*2}(0) + O(ε^3)`. -/
def SecondOrderStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rhoStar d lam α - (sOf lam + sOf lam * uOf lam * returnTwo d α)| ≤ C * eps d α ^ 3

/-- The threshold has an asymptotic expansion in powers of `α` to every order. -/
def AllOrdersStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ c : ℕ → ℝ, ∀ N : ℕ,
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rhoStar d lam α - ∑ k ∈ Finset.range N, c k * α ^ k| ≤ C * α ^ N

/-- The threshold is less than one, and some density below one has survival. -/
def BelowOneStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
    rhoStar d lam α < 1 ∧ ∃ r ∈ Set.Ico (0 : ℝ) 1, 0 < theta d lam α r

/-- The bound for the mean range below the critical density, for any added active particles. -/
def SusceptibilityStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → q ≤ h →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      ∀ β : Site d →₀ ℕ, β ≠ 0 → ∀ r : ℝ, |r - sOf lam| ≤ 2 * eps d α →
        r < rCrit d lam α h - C * eps d α ^ q →
          ENNReal.ofReal (rCrit d lam α h - C * eps d α ^ q - r)
              * ∫⁻ ω, (range (addInit β ω.1) ω.2 : ℝ≥0∞) ∂law d lam α r
            ≤ ENNReal.ofReal ((1 + C * eps d α) * ((β.sum fun _ n => n : ℕ) : ℝ))

/-- The first theorem. -/
def MainStatement : Prop :=
  LocalizationStatement ∧ SecondOrderStatement ∧ AllOrdersStatement ∧ BelowOneStatement ∧
    SusceptibilityStatement

/-! ## The second theorem -/

/-- `θ_α(ρ_⋆ + δ) ∼ δ / s` whenever `δ` tends to zero with `δ ≥ ε^k`. -/
def MeanFieldStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℝ, 0 < k →
    ∀ α δ : ℕ → ℝ, Tendsto α atTop (𝓝[>] 0) → Tendsto δ atTop (𝓝 0) →
      (∀ m, 0 < δ m) → (∀ m, eps d (α m) ^ k ≤ δ m) →
      Tendsto (fun m => theta d lam (α m) (rhoStar d lam (α m) + δ m) / (δ m / sOf lam))
        atTop (𝓝 1)

/-- The limit of `√n P(X ≥ x n)`. -/
noncomputable def tailLimit (lam a x : ℝ) : ℝ :=
  max a 0 / sOf lam
    + Real.sqrt (uOf lam / sOf lam) / (2 * Real.sqrt Real.pi)
      * ∫ t in Set.Ioi x, t ^ (-(3 / 2) : ℝ) * Real.exp (-(a ^ 2 * t) / (4 * sOf lam * uOf lam))

/-- The near-critical tails of the number of jumps and of the range. -/
def TailStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℝ, 0 < k →
    ∀ (α : ℕ → ℝ) (n : ℕ → ℕ) (r : ℕ → ℝ) (a : ℝ),
      Tendsto α atTop (𝓝[>] 0) → Tendsto n atTop atTop →
      (∀ m, (n m : ℝ) ≤ eps d (α m) ^ (-(2 * k))) → (∀ m, r m ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto (fun m => Real.sqrt (n m) * (r m - rhoStar d lam (α m))) atTop (𝓝 a) →
      ∀ x : ℝ, 0 < x →
        Tendsto (fun m => Real.sqrt (n m) *
            (law d lam (α m) (r m)).real {ω | ENNReal.ofReal (x * n m) ≤ (J ω : ℝ≥0∞)})
          atTop (𝓝 (tailLimit lam a x)) ∧
        Tendsto (fun m => Real.sqrt (n m) *
            (law d lam (α m) (r m)).real {ω | ENNReal.ofReal (x * n m) ≤ (R ω : ℝ≥0∞)})
          atTop (𝓝 (tailLimit lam a x))

/-- At the threshold, `√n P(J ≥ n)` tends to `(π λ)^{-1/2}`. -/
def CriticalTailStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℝ, 0 < k →
    ∀ (α : ℕ → ℝ) (n : ℕ → ℕ), Tendsto α atTop (𝓝[>] 0) → Tendsto n atTop atTop →
      (∀ m, (n m : ℝ) ≤ eps d (α m) ^ (-(2 * k))) →
      Tendsto (fun m => Real.sqrt (n m) *
          (law d lam (α m) (rhoStar d lam (α m))).real {ω | (n m : ℕ∞) ≤ J ω})
        atTop (𝓝 (Real.sqrt (Real.pi * lam))⁻¹)

/-- At the threshold, the survival probability is smaller than every power of `α`. -/
def CriticalSurvivalStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ j : ℝ, 0 < j →
    Tendsto (fun α => theta d lam α (rhoStar d lam α) / α ^ j) (𝓝[>] 0) (𝓝 0)

/-- The second theorem. -/
def ScaleStatement : Prop :=
  MeanFieldStatement ∧ TailStatement ∧ CriticalTailStatement ∧ CriticalSurvivalStatement

end ArwLongrange
