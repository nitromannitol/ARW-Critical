/-
The definitions of the modules `LongRange/Statements.lean` and `LongRange/RootExpansionStatement.lean`
of this folder that the second statement of the challenge uses, beyond those of
`LongRangeStatements.lean`, restated under their library names. The code is copied from those
modules, and the comparator rejects the solution if a definition used by the statement differs.
-/
import LongRangeAudit.Vocabulary.LongRangeStatements

open MeasureTheory Filter ArwMonotonicity
open scoped ENNReal Topology

namespace ArwLongrange

variable {d : ℕ}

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

/-- The critical density `r_h(α)` of the process with lookback depth `h`: the infimum of the
densities at which the expected number of vertices is infinite. -/
noncomputable def rCrit (d : ℕ) (lam α : ℝ) (h : ℕ) : ℝ :=
  sInf {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ meanSize d lam α h r = ⊤}

/-- Let `r_h(α) = rCrit d lam α h` be the infimum of the densities `r` at which the expected number of
vertices of the branching process with lookback depth `h` is infinite, let `s = lam / (1 + lam)`, let
`P = stepP α` be the step law and `ε = eps d α` its normalizing constant. In every dimension, for
every sleep rate and every depth `h ≥ 1`:

1. `r_h(α)` has an expansion in powers of `α` to every order;
2. `r_h(α) = s + O(ε)`;
3. if `h ≥ 4`, then `r_h(α) = s + s (1 - s) P^{*2}(0) + O(ε^3)`, where
   `P^{*2}(0) = ∑ x, P x * P (-x)` is the probability that two steps return.

The statement is about the branching process only, not about the survival threshold `rhoStar`. -/
def RCritExpansionStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h →
    (∃ c : ℕ → ℝ, ∀ q : ℕ, 1 ≤ q → ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h - ∑ k ∈ Finset.range q, c k * α ^ k| ≤ C * α ^ q) ∧
    (∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h - sOf lam| ≤ C * eps d α) ∧
    (4 ≤ h → ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h -
          (sOf lam + sOf lam * (1 - sOf lam) * ∑' x : Site d, stepP α x * stepP α (-x))|
        ≤ C * eps d α ^ 3)

end ArwLongrange
