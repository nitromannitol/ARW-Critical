/-
The expansion of the critical density `r_h` in powers of `α`: the normalizing constant and the sums
over graphs are analytic at `α = 0`, `A_h` is approximated by such sums, and the root has an
expansion to every order. Definitions and statements only.

Line numbers are those of the text.
-/
import LongRange.StageBTreeEnds

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

variable {d : ℕ}

/-! ## Sums over graphs -/

/-- Every vertex of the multigraph with the edges `E` is joined to the vertex `0`. -/
def Conn {n : ℕ} (E : List (Fin (n + 1) × Fin (n + 1))) : Prop :=
  ∀ v, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) 0 v

/-- The sum over the positions of the vertices, vertex `0` at the origin, of the product of
`weight β` over the edges. A self-loop gives `0`. -/
noncomputable def graphWeight (d : ℕ) (β : ℝ) {n : ℕ} (E : List (Fin (n + 1) × Fin (n + 1))) : ℝ :=
  ∑' x : Fin n → Site d, (E.map fun e =>
    weight β (Fin.cons (α := fun _ => Site d) 0 x e.2
      - Fin.cons (α := fun _ => Site d) 0 x e.1)).prod

/-- The same sum for independent steps of law `P` along the edges. -/
noncomputable def graphSum (d : ℕ) (α : ℝ) {n : ℕ} (E : List (Fin (n + 1) × Fin (n + 1))) : ℝ :=
  eps d α ^ E.length * graphWeight d α E

/-! ## E1 -/

/-- **E1. `ε` extends analytically to `α = 0`, with `ε = α / σ + O(α ^ 2)`**, `σ` the area of the
unit sphere.

Text: line 320. -/
def EpsAnalyticPiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ ρ : ℝ, 0 < ρ ∧ ∃ E : ℂ → ℂ, AnalyticOnNhd ℂ E (Metric.ball 0 ρ) ∧ E 0 = 0 ∧
    deriv E 0
      = ((d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal : ℝ) : ℂ)⁻¹ ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) ρ, E α = eps d α

/-! ## E2 -/

/-- **E2. A connected multigraph without bridges has a summable majorant for exponents near `0`.**

Text: line 324. Hölder's inequality over the spanning trees. -/
def BridgelessPiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (n : ℕ) (E : List (Fin (n + 1) × Fin (n + 1))), Conn E →
    (∀ i < E.length, Conn (E.eraseIdx i)) → ∃ α₀ : ℝ, 0 < α₀ ∧
      Summable fun x : Fin n → Site d => (E.map fun e =>
        weight (-α₀) (Fin.cons (α := fun _ => Site d) 0 x e.2
          - Fin.cons (α := fun _ => Site d) 0 x e.1)).prod

/-- **E2. The sum over a connected multigraph extends analytically to `α = 0`.** A bridge gives a
factor `ε⁻¹`.

Text: lines 322-328. -/
def GraphAnalytic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (n : ℕ) (E : List (Fin (n + 1) × Fin (n + 1))), Conn E →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 ρ) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) ρ, F α = graphSum d α E

/-- The piece for `GraphAnalytic`. -/
def GraphAnalyticPiece : Prop :=
  EpsAnalyticPiece → BridgelessPiece → GraphAnalytic

/-! ## E3 -/

/-- **E3. The moments `ν M ^ i W` and `ν M ^ i F` are finite combinations of sums over connected
multigraphs**, with coefficients polynomial in `r`. The graphs do not depend on `d` or `α`.

Text: line 322. The conditions that positions are equal or not, on trees of bounded depth. -/
def MomentPiece : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∀ i : ℕ, ∀ g : Bool,
    ∃ (m : ℕ) (n : Fin m → ℕ) (E : ∀ j, List (Fin (n j + 1) × Fin (n j + 1)))
      (c : Fin m → Polynomial ℂ), (∀ j, Conn (E j)) ∧
      ∀ d : ℕ, 1 ≤ d → ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ r : ℂ,
        nu (h := h) (fun x : Site d => stepP α x) (sOf lam) r 1
            ((meanOp (fun x : Site d => stepP α x) (sOf lam) r 1)^[i]
              (if g then Wfun else Ffun))
          = ∑ j, (c j).eval r * (graphSum d α (E j) : ℂ)

/-- **E3. `A_h` is a fixed polynomial in `r`, `(u + r)⁻¹`, `(ν W)⁻¹` and finitely many moments, up
to `C δ ^ q`.**

Text: lines 320 and 322, from `l:linear`. -/
def Truncation : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 1 ≤ q →
    ∃ (N : ℕ) (Φ : MvPolynomial (Fin 3 ⊕ Fin (N + 1) ⊕ Fin (N + 1)) ℂ) (δ₀ ρ C : ℝ),
      0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r : ℂ, ‖r - (sOf lam : ℂ)‖ ≤ ρ →
        ‖branchA P (sOf lam) r 1 h
          - MvPolynomial.eval (Sum.elim
              ![r, ((uOf lam : ℂ) + r)⁻¹, (nu (h := h) P (sOf lam) r 1 Wfun)⁻¹]
              (Sum.elim
                (fun i : Fin (N + 1) =>
                  nu (h := h) P (sOf lam) r 1 ((meanOp P (sOf lam) r 1)^[i] Wfun))
                (fun i : Fin (N + 1) =>
                  nu (h := h) P (sOf lam) r 1 ((meanOp P (sOf lam) r 1)^[i] Ffun)))) Φ‖
          ≤ C * δ ^ q

/-- The piece for `Truncation`. -/
def TruncationPiece : Prop :=
  RankPiece → SystemPiece → Truncation

/-- **E3. `A_h` is within `C ε ^ q` of a function analytic near `(s, 0)` in `(r, α)`, equal to
`s - r` at `α = 0`.**

Text: lines 320-330. -/
def AnalyticApprox : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ h q : ℕ, 1 ≤ h → 1 ≤ q →
    ∃ ρ α₀ C : ℝ, 0 < ρ ∧ 0 < α₀ ∧ α₀ < ρ ∧ 0 < C ∧ ∃ At : ℂ × ℂ → ℂ,
      AnalyticOnNhd ℂ At (Metric.ball ((sOf lam : ℂ), 0) ρ) ∧
      (∀ r : ℂ, ‖r - (sOf lam : ℂ)‖ < ρ → At (r, 0) = (sOf lam : ℂ) - r) ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∀ r : ℂ, ‖r - (sOf lam : ℂ)‖ < ρ →
        ‖branchA (fun x : Site d => stepP α x) (sOf lam) r 1 h - At (r, α)‖ ≤ C * eps d α ^ q

/-- The piece for `AnalyticApprox`. -/
def AnalyticApproxPiece : Prop :=
  GraphAnalytic → MomentPiece → Truncation → ExpansionPiece → AnalyticApprox

/-! ## E4 -/

/-- **E4. The critical density at depth `h` has an expansion in powers of `α` to every order.**

Text: line 330. The analytic zero of `Ã` near `s` is within `C ε ^ q` of `r_h`. -/
def RootExpansionPiece : Prop :=
  AnalyticApprox → CritPiece → DerivativePiece → RootSeries

end StageB
end ArwLongrange
