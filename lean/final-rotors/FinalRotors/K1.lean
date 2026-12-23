/-
Symmetry in final rotors: the first half of the proof of the half error lemma and the
paragraph on the directions in the ball. Seven statements.

The paragraph on the directions is a finite statement about the four values at one vertex (`k1_groups`):
two groups that both go straight give mark (ii) of one unit change against a reference of the ball. It uses
no planar fact.

Each conclusion that a later statement uses has its own name; each statement has the form
`premises → conclusion`. They are put together in `halfError` of Interfaces.lean in K2.lean.
-/
import FinalRotors.Interfaces
import FinalRotors.Ready
import FinalRotors.E1

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

section Defs

variable {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (X : Sys) (Cst σ : ℝ) (s : Scale) (one : Bool)
  (lam ζ : ℂ) (x : Z2)

/-- `rf_a` on the half-edge `(x, d)`, without the phase correction. -/
noncomputable def rfRef (k ℓ : Z2) (d : Fin 4) : ℝ := pdir d (R.Ta k ℓ x) - stepVal (T.E ζ k) x d / 2

/-- The stack test of the true arrows on `(x, d)`. -/
noncomputable def rfTrue (d : Fin 4) : ℝ := pdir d (X.arrow x) - stepVal X.E x d / 2

/-- `𝓛 = ∑_a W_a^1 d_a^s`. -/
noncomputable def calL : ℝ :=
  ∑' a : Ref, Wtail 1 ζ (toC a.1.1) * lossS T R X lam ζ x a.1.1 a.1.2

/-- `e^{-R/2}`, where `R` is the largest `n` for which `B_n` does not occur: zero if no `B_n`
occurs, `e^{1/2}` if `B_0` occurs. -/
noncomputable def tailExp : ℝ :=
  open Classical in
  if h : ∃ n, Bad T R X lam ζ x n then Real.exp (-((Nat.find h : ℝ) - 1) / 2) else 0

end Defs

/-- A unit flow through a vertex: one direction out, one in. -/
def UnitTurn (C : Fin 4 → ℝ) : Prop :=
  ∃ d d' : Fin 4, d ≠ d' ∧ C d = 1 ∧ C d' = -1 ∧ ∀ i, i ≠ d → i ≠ d' → C i = 0

/-- No mark for a unit change within the ball, against the true current `a` or a reference of the ball. -/
def NoMarks (n : ℕ) (kc : Z2) (e : Z2 → Fin 4 → ℝ) (a : Fin 4 → ℝ) : Prop :=
  ∀ k0 k1, InBall n kc k0 → InBall n kc k1 → Nbr k0 k1 →
    ¬ Marked (e k1 - e k0) (a - e k0) ∧ ∀ k2, InBall n kc k2 → ¬ Marked (e k1 - e k0) (e k2 - e k0)

/-- The streams of the references and the potentials of `rf_a` on vertices
and midpoints, which `TrialFields` takes as hypotheses. -/
def k1_exist : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), q ≠ 0 →
    (∀ k, ∃ H : Z2 → ℝ, IsStream q (T.E0 k) H) ∧
    ∀ (R : RotorFields T) (k ℓ : Z2), Compatible k ℓ → ∃ U : MidPos → ℝ, IsMid T R k ℓ U

/-- At a vertex a unit change of the index changes the current by nothing or
by a unit flow (from `unit_E`, a simple cycle), and `¬ B_n` gives `NoMarks`. -/
def k1_vertex : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), q ≠ 0 →
    (∀ (ζ : ℂ) (x k k' : Z2), Nbr k k' →
      let C := fun d => stepVal (T.E ζ k') x d - stepVal (T.E ζ k) x d
      C = 0 ∨ UnitTurn C) ∧
    ∀ (X : Sys) (lam ζ : ℂ) (x : Z2) (n : ℕ), ¬ MarkedAt T X lam ζ x n →
      NoMarks n (kstar ζ) (fun k d => stepVal (T.E ζ k) x d) (fun d => stepVal X.E x d - corr lam q m d)

def trialForms : Prop :=
  ∀ c0 Cu Cst C : ℝ, 0 < c0 → 0 ≤ Cst → ∃ K : ℝ, ForLargePeriods c0 Cu fun σ one lam q m T R =>
    ∀ (θ : ℂ) (s : Scale), (s = .sharp ∨ s = .one) → ∀ (F : TrialFields T R Cst σ C s one lam θ) (x : Z2) (z0 : ℝ),
      let ζ := zetaAt T lam θ x
      let Y := fun d => stepVal F.Et x d - Etil T Cst σ s one ζ x d
      let Z := fun d => F.rft x d - rftil T R Cst σ s one ζ x d
      let err := epsOf lam q m / NN q
      (∀ d, |Y d| ≤ K * (σ ^ 2 * (∑' k : Z2, Wtail 1 ζ (toC k) * |stepVal (T.E ζ k) x d - z0|) + err)) ∧
      (∀ d, |Y d + Y (d + 1)| ≤ K * (σ ^ 2 * (∑' k : Z2, Wtail 1 ζ (toC k)
          * |stepVal (T.E ζ k) x d + stepVal (T.E ζ k) x (d + 1) - z0|) + err)) ∧
      (∀ d, |Z d| ≤ K * (σ ^ 2 * (∑' a : Ref, Wtail 1 ζ (toC a.1.1) * |rfRef T R ζ x a.1.1 a.1.2 d - z0|) + err)) ∧
      ∀ d d', |Z d - Z d'| ≤ K * (σ ^ 2 * (∑' a : Ref, Wtail 1 ζ (toC a.1.1)
          * |rfRef T R ζ x a.1.1 a.1.2 d - rfRef T R ζ x a.1.1 a.1.2 d' - z0|) + err)

/-- The two forms of the trial potential lemma with `γ = 1`, for one or two
consecutive directions of `Y` and for one or a difference of two of `Z`, each with a free constant `z0`.
From `est_s`, `est_m` of `TrialFields`, the streams and potentials above, and `weightUpper` (the weights add
to one). -/
def k1_forms : Prop :=
  k1_exist → k1_vertex → weightUpper → trialForms

/-- The directions on which the references of the ball
vary fall into disjoint pairs, on each of which every reference and the true current take one of two
restrictions, and the two straight pairs do not both occur. A finite statement; no torus. -/
def k1_groups : Prop :=
  ∀ (n : ℕ) (kc : Z2) (e : Z2 → Fin 4 → ℝ) (a : Fin 4 → ℝ),
    (∀ k k', Nbr k k' → e k' - e k = 0 ∨ UnitTurn (e k' - e k)) → NoMarks n kc e a →
    ∃ G : Finset (Finset (Fin 4)),
      (∀ g ∈ G, g.card = 2) ∧ (∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → Disjoint g g') ∧
      ¬ (({0, 2} : Finset (Fin 4)) ∈ G ∧ ({1, 3} : Finset (Fin 4)) ∈ G) ∧
      (∀ k k', InBall n kc k → InBall n kc k' → ∀ d, (∀ g ∈ G, d ∉ g) → e k d = e k' d) ∧
      ∀ g ∈ G, ∃ r C : Fin 4 → ℝ, (∀ d ∈ g, C d = 1 ∨ C d = -1) ∧ ∑ d ∈ g, C d = 0 ∧
        (∀ k, InBall n kc k → (∀ d ∈ g, e k d = r d) ∨ ∀ d ∈ g, e k d = r d + C d) ∧
        ((∀ d ∈ g, a d = r d) ∨ ∀ d ∈ g, a d = r d + C d) ∧
        (∃ k, InBall n kc k ∧ ∀ d ∈ g, e k d = r d) ∧ ∃ k, InBall n kc k ∧ ∀ d ∈ g, e k d = r d + C d

def crudeBound : Prop :=
  ∀ c0 Cu Cst C : ℝ, 0 < c0 → 0 ≤ Cst → ∃ K : ℝ, ForLargePeriods c0 Cu fun σ one lam q _ T R =>
    ∀ (θ : ℂ) (s : Scale), (s = .sharp ∨ s = .one) → ∀ (F : TrialFields T R Cst σ C s one lam θ) (x : Z2) (d : Fin 4),
      let ζ := zetaAt T lam θ x
      |stepVal F.Et x d - Etil T Cst σ s one ζ x d| ≤ K * σ ^ 2 ∧
      |F.rft x d - rftil T R Cst σ s one ζ x d| ≤ K * σ ^ 2

/-- `|Y| + |Z| ≲ τ`, by subtracting the values at
a reference with `k = k_*` in the two forms. One unit step moves the current by no more than one,
`p` is bounded, and `ε / N ≤ σ²`. -/
def k1_crude : Prop :=
  trialForms → k1_vertex → weightUpper → crudeBound

def baseBound : Prop :=
  ∀ c0 Cu Cst C : ℝ, 0 < c0 → 0 ≤ Cst → ∃ K : ℝ, ForLargePeriods c0 Cu fun σ one lam q _ T R =>
    ∀ (θ : ℂ) (B : Set Z2) (X : Sys), IsSystem B lam θ X → ∀ x, x ∈ B → (∀ d, x + step d ∈ B) →
      ∀ (s : Scale), (s = .sharp ∨ s = .one) → ∀ (F : TrialFields T R Cst σ C s one lam θ),
      let ζ := zetaAt T lam θ x
      ∀ a0 : Ref, a0.1.1 = kstar ζ → 0 < lossS T R X lam ζ x a0.1.1 a0.1.2 →
        |∑ d : Fin 4, (stepVal X.E x d - Etil T Cst σ s one ζ x d) * (F.rft x d - rftil T R Cst σ s one ζ x d)|
          + |∑ d : Fin 4, (stepVal F.Et x d - Etil T Cst σ s one ζ x d)
              * (rfTrue X x d - rftil T R Cst σ s one ζ x d)|
          + |∑ d : Fin 4, (stepVal F.Et x d - Etil T Cst σ s one ζ x d)
              * (F.rft x d - rftil T R Cst σ s one ζ x d)|
        ≤ K * σ ^ 2 * calL T R X lam ζ x

/-- Where the stack loss against the base reference is
positive, the three products at `x` cost `τ 𝓛`. `lemVertex` for `1 + |E - E°| ≲ d^s`; the bound of one unit
step and `weightUpper` for `|Ẽ - E_{k_*}| ≲ 1` and for the convergence of `𝓛`; `W_{a_0}^1` is bounded
below. -/
def k1_base : Prop :=
  crudeBound → k1_vertex → weightUpper → e1_true → e1_corr → lemVertex → baseBound

def tailBound : Prop :=
  ∀ c0 Cu : ℝ, 0 < c0 → ∃ (K C1 : ℝ), 0 ≤ C1 ∧ ForLargePeriods c0 Cu fun σ one lam q _ T R =>
    ∀ (Cst : ℝ) (θ c : ℂ) (L : ℝ), ‖toC q‖ ≤ L → ∀ X : Sys, IsSystem (boxAt c (L + 2 * C1 * ‖toC q‖ + 2)) lam θ X →
    ∀ Ω : Finset Z2, (Ω : Set Z2) ⊆ boxAt c L →
      ∑ x ∈ Ω, tailExp T R X lam (zetaAt T lam θ x) x
      ≤ K * ((DsumOf T Cst σ .thirtytwo one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ)
                (boxAt c (L + 2 * C1 * ‖toC q‖))).toReal + (boxAt c L).ncard / NN q)

/-- The tail of the radius of the good ball: from the bad-site bound, summing over `n`. -/
def k1_tail : Prop :=
  corBad → tailBound

end FinalRotors
