/-
Symmetry in final rotors: the orthogonality estimate, the pairing `T` of the true fields with every set of
trial fields. The pairing of the true fields with each other is the centre lemma
(`lemCenter`); every term with a trial field is a boundary sum after summation by parts. Three statements and
the composition. Each statement has the form `premises → conclusion`.
-/
import FinalRotors.Interfaces
import FinalRotors.H2

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

/-- For the ordinary test: on a square of side `L` of a system whose currents are at most `M`, `T` is minus the
sum of `E · α` up to a sum along the boundary. `E` is solenoidal against `α^t`, `α` is a gradient against
`E^t`, and `E^t` against `α^t` is a dual gradient against a gradient. -/
def boxDot : Prop :=
  ∃ K : ℝ, ∀ (q m : Z2) (T : TorusFields q m) (R : RotorFields T) (Cst σ C : ℝ) (s : Scale) (one : Bool)
    (lam θ : ℂ) (F : TrialFields T R Cst σ C s one lam θ) (B : Set Z2) (X : Sys), IsSystem B lam θ X →
    ∀ (c : ℂ) (L M : ℝ), 1 ≤ L → 1 ≤ M → boxAt c (L + 4) ⊆ B → (∀ i x, x ∈ boxAt c (L + 4) → |X.E i x| ≤ M) →
    ∀ Ω : Finset Z2, (Ω : Set Z2) = boxAt c L →
      |F.TsumF X Ω + ∑ x ∈ Ω, pairingDot X x| ≤ K * L * (M + |C| * ‖toC q‖ ^ 2) ^ 2

/-- The same for the stack test: `rf` is a gradient on the graph with the midpoints (`rf_grad`), and on an
edge the two halves of `rf^t` add to a gradient of its values at the vertices. -/
def boxStack : Prop :=
  ∃ K : ℝ, ∀ (q m : Z2) (T : TorusFields q m) (R : RotorFields T) (Cst σ C : ℝ) (s : Scale) (one : Bool)
    (lam θ : ℂ) (F : TrialFields T R Cst σ C s one lam θ) (B : Set Z2) (X : Sys), IsSystem B lam θ X →
    ∀ (c : ℂ) (L M : ℝ), 1 ≤ L → 1 ≤ M → boxAt c (L + 4) ⊆ B → (∀ i x, x ∈ boxAt c (L + 4) → |X.E i x| ≤ M) →
    ∀ Ω : Finset Z2, (Ω : Set Z2) = boxAt c L →
      |F.TsumS X Ω + ∑ x ∈ Ω, pairingStack X x| ≤ K * L * (M + |C| * ‖toC q‖ ^ 2) ^ 2

/-- The orthogonality estimate on the squares `4 B₀` and `8 B₀`, for both true fields. The centering `m₀` does not
depend on the
period or the trial fields. -/
def orthoBound : Prop :=
  ∀ Cs C : ℝ, ∃ K r₀ : ℝ, ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → ∀ r : ℝ, r = Real.sqrt (n / Real.pi) → r₀ ≤ r →
    ∀ z : ℂ, Ann r z → Region A u (boxAt (r * z) (20 * S0 r ^ 2)) → Shift Cs (S0 r) (lamOf z) →
    ∀ η η' : Fin 2 → AlignedRotor.Z2 → ℝ,
      IsEta (fun x => (u x : ℤ)) (boxAt (r * z) (20 * S0 r ^ 2)) η →
      IsEta (fun x => (rotCount A u x : ℤ)) (boxAt (r * z) (20 * S0 r ^ 2)) η' →
    ∃ m0 : ℂ, ‖m0‖ ≤ (r ^ ((1 : ℝ) / 10 ^ 6)) ^ 3 ∧
      ∀ (q m : AlignedRotor.Z2), ‖toC q‖ ≤ r ^ ((1 : ℝ) / 500) → ∀ (T : TorusFields q m) (R : RotorFields T)
        (Cst σ : ℝ) (s : Scale) (one : Bool) (F : TrialFields T R Cst σ C s one (lamOf z) (theta0 r z - m0)),
      ∀ j ∈ ({4, 8} : Finset ℕ), ∀ Ω : Finset AlignedRotor.Z2, (Ω : Set AlignedRotor.Z2) = boxAt (r * z) (j * S0 r) →
        |F.TsumF (trueSys (fun x => (u x : ℤ)) r z m0 η) Ω| + |F.TsumS (trueSys (fun x => (u x : ℤ)) r z m0 η) Ω|
          ≤ K * S0 r ^ (-((1 : ℝ) / 8)) * S0 r ^ 2 ∧
        |F.TsumF (trueSys (fun x => (rotCount A u x : ℤ)) r z m0 η') Ω|
            + |F.TsumS (trueSys (fun x => (rotCount A u x : ℤ)) r z m0 η') Ω|
          ≤ K * S0 r ^ (-((1 : ℝ) / 8)) * S0 r ^ 2

/-- Summation by parts on a square. `|∂Ω| ≲ L`, `|α| ≤ M + 1/2`,
and the trial potential and stream are at most `|C| |q|²`. -/
def i1_dot : Prop := boxDot

/-- The same with the half-edges collected into edges; the
midpoint of an edge is the same from its two ends. -/
def i1_stack : Prop := boxStack

/-- `lemCenter` for the first pairing; `bulkBound` and `‖m₀‖` give
`M = 2 H³`; `trueSysSystem` for the two systems; then `(H³ + |q|²)² S₀ ≤ S₀^{-1/8} S₀²` for large `r`, since
`|q| ≤ r^{1/500}` and `S₀` is about `r^{1/20}`. -/
def i1_ortho : Prop :=
  boxDot → boxStack → lemCenter → bulkBound → trueSysSystem → orthoBound

theorem orthoBound_of (h1 : i1_dot) (h2 : i1_stack) (h3 : i1_ortho) (hc : lemCenter) (hb : bulkBound)
    (ht : trueSysSystem) : orthoBound :=
  h3 h1 h2 hc hb ht

end FinalRotors
