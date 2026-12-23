/-
Symmetry in final rotors: the statements of the vertex lemma, the kernels and tails, the lattice heat kernel,
the pigeonhole approximation and the reverse reduced-slope square.
Only definitions and `def ... : Prop`; nothing is proved here.
-/
import FinalRotors.D4
import AlignedRotor.Turning

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex MeasureTheory
open scoped ENNReal

/-! ### The vertex lemma -/

/-- Two top arrows `t, t'` at one vertex and the values `E d`, `E' d` of two ordinary fields on its four
outgoing edges, with integer difference `A` of zero sum. The text assumes both fields solenoidal; only the
difference is used. `Ds` is the local stack loss, and it is the stack loss `lossS` of D4.lean with
`E d = stepVal X.E x d` and `E' = Eref`. -/
def lemVertex : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (t t' : Fin 4) (E E' : Fin 4 → ℝ) (A : Fin 4 → ℤ),
    (∀ d, E d - E' d = (A d : ℝ)) → ∑ d, A d = 0 →
    let rf := fun d => pdir d t - E d / 2
    let rf' := fun d => pdir d t' - E' d / 2
    let Ds := -∑ d : Fin 4, (E d - E' d) * (rf d - rf' d)
    (∃ n : ℕ, Ds = n) ∧
      (Ds = 0 → (∀ d, A d = 0 ∨ A d = 1 ∨ A d = -1) ∧
        ∀ d e, A d ≠ 0 → A e ≠ 0 → rf d - rf' d = rf e - rf' e) ∧
      ∀ d, |(A d : ℝ)| ≤ C * (1 + Real.sqrt Ds)

/-! ### The kernels and the tails -/

/-- The number `s` of a scale. -/
def sval (σ : ℝ) : Scale → ℝ
  | .sharp => σ
  | .one => 1
  | .thirtytwo => 32

/-- The marginal weight of `k`. -/
noncomputable def margK (Cst σ : ℝ) (s : Scale) (one : Bool) (ζ : ℂ) (k : Z2) : ℝ :=
  ∑' ℓ : Z2, wt_a Cst σ s one ζ k ℓ

/-- The marginal weight of `ℓ`. -/
noncomputable def margL (Cst σ : ℝ) (s : Scale) (one : Bool) (ζ : ℂ) (ℓ : Z2) : ℝ :=
  ∑' k : Z2, wt_a Cst σ s one ζ k ℓ

/-- `K_s` is a symmetric probability density, `s |∇K_s| ≲ K_s`, and its second moment is
`O(s²)`. `C₀`, the constant of the derivative bound, does not depend on `C_*`; `C`, that of the second
moment, may. The bound `σ ≤ 1` is an added assumption. -/
def kernFacts : Prop :=
  ∃ C₀ : ℝ, ∀ Cst : ℝ, 0 ≤ Cst → ∃ C : ℝ, ∀ σ : ℝ, 0 < σ → σ ≤ 1 → Cst * σ ^ 2 ≤ 1 / 2 → ∀ s : Scale,
    (∀ u, 0 ≤ kern Cst σ s u ∧ kern Cst σ s (-u) = kern Cst σ s u) ∧
    Integrable (kern Cst σ s) ∧ ∫ u : ℂ, kern Cst σ s u = 1 ∧
    (∀ u, DifferentiableAt ℝ (kern Cst σ s) u ∧
      sval σ s * ‖fderiv ℝ (kern Cst σ s) u‖ ≤ C₀ * kern Cst σ s u) ∧
    Integrable (fun u : ℂ => ‖u‖ ^ 2 * kern Cst σ s u) ∧
    ∫ u : ℂ, ‖u‖ ^ 2 * kern Cst σ s u ≤ C * sval σ s ^ 2

/-- The weights are a probability on compatible pairs, and the upper half of the weight tail bounds,
for the pairs and for both marginals. `∇` is the derivative in the real and imaginary part of `ζ`. The
marginal of `ℓ` is measured from `ℓ + (1+i)/2`. -/
def weightUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Cst σ : ℝ, 0 ≤ Cst → 0 < σ → σ ≤ 1 → Cst * σ ^ 2 ≤ 1 / 2 →
    ∀ (s : Scale) (one : Bool) (ζ : ℂ),
      (∀ k ℓ, 0 ≤ wt_a Cst σ s one ζ k ℓ ∧ (¬ Compatible k ℓ → wt_a Cst σ s one ζ k ℓ = 0)) ∧
      HasSum (fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2) 1 ∧
      (∀ k ℓ, DifferentiableAt ℝ (fun z => wt_a Cst σ s one z k ℓ) ζ) ∧
      (∀ k, DifferentiableAt ℝ (fun z => margK Cst σ s one z k) ζ) ∧
      (∀ ℓ, DifferentiableAt ℝ (fun z => margL Cst σ s one z ℓ) ζ) ∧
      ∀ γ : ℝ, Allowed s γ →
        (∀ k ℓ, wt_a Cst σ s one ζ k ℓ + sval σ s * ‖fderiv ℝ (fun z => wt_a Cst σ s one z k ℓ) ζ‖
            ≤ C * Wtail γ ζ (toC k)) ∧
        (∀ k, margK Cst σ s one ζ k + sval σ s * ‖fderiv ℝ (fun z => margK Cst σ s one z k) ζ‖
            ≤ C * Wtail γ ζ (toC k)) ∧
        (∀ ℓ, margL Cst σ s one ζ ℓ + sval σ s * ‖fderiv ℝ (fun z => margL Cst σ s one z ℓ) ζ‖
            ≤ C * Wtail γ ζ (toC ℓ + hhalf))

/-- The lower half of the weight tail bounds (`s = 1/γ`); the constant does not depend on `C_*`. The
lower bounds for the marginals follow from these, one term each, and are not listed. -/
def weightLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ Cst σ : ℝ, 0 ≤ Cst → 0 < σ → σ ≤ 1 → Cst * σ ^ 2 ≤ 1 / 2 →
    ∀ (one : Bool) (ζ : ℂ) (k ℓ : Z2), Compatible k ℓ →
      c * Wtail (1 / 32) ζ (toC k) ≤ wt_a Cst σ .thirtytwo one ζ k ℓ ∧
      c * Wtail 1 ζ (toC k) ≤ wt_a Cst σ .one one ζ k ℓ ∧
      c * (Cst * σ ^ 2) * Wtail 1 ζ (toC k) ≤ wt_a Cst σ .sharp one ζ k ℓ

/-! ### The lattice heat kernel -/

/-- The difference of two independent Poisson variables of mean `s`. -/
noncomputable def heat1 (s : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-2 * s) * ∑' m : ℕ, s ^ (2 * m + n.natAbs) / (m.factorial * (m + n.natAbs).factorial)

/-- `h_s`, the kernel of `Δ f(x) = Σ_d (f(x + d) - f(x))`: each of the four signed steps has rate one,
as in the multipliers of the text. -/
noncomputable def heat (s : ℝ) (x : Z2) : ℝ := heat1 s (x 0) * heat1 s (x 1)

/-- What the heat kernel lemma uses without saying: initial value, heat equation, mass one, semigroup. -/
def heatKernelFacts : Prop :=
  (∀ x : Z2, heat 0 x = if x = 0 then 1 else 0) ∧
  (∀ (s : ℝ) (x : Z2), HasDerivAt (fun t => heat t x) (∑ d : Fin 4, (heat s (x + step d) - heat s x)) s) ∧
  (∀ s : ℝ, 0 ≤ s → (∀ x, 0 ≤ heat s x) ∧ HasSum (heat s) 1) ∧
  (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x : Z2, HasSum (fun y : Z2 => heat s y * heat t (x - y)) (heat (s + t) x))

/-- The `ℓ¹` norms of first differences and of second differences (by convolution). -/
def heatDiff : Prop :=
  ∃ C : ℝ, ∀ s : ℝ, 0 < s → ∀ i : Fin 2,
    (Summable (fun x : Z2 => |heat s (x + unitStep i) - heat s x|) ∧
      ∑' x : Z2, |heat s (x + unitStep i) - heat s x| ≤ C / Real.sqrt s) ∧
    ∀ j : Fin 2,
      Summable (fun x : Z2 => |heat s (x + unitStep i + unitStep j) - heat s (x + unitStep i)
        - heat s (x + unitStep j) + heat s x|) ∧
      ∑' x : Z2, |heat s (x + unitStep i + unitStep j) - heat s (x + unitStep i)
        - heat s (x + unitStep j) + heat s x| ≤ C / s

/-! ### Approximations by pigeonhole -/

/-- Approximation by pigeonhole, with the common factors cancelled. -/
def pigeonholeApprox : Prop :=
  ∀ (lam : ℂ) (K : ℕ), 1 ≤ K → ∃ q m : Z2, 0 < ‖toC q‖ ∧ ‖toC q‖ ≤ 2 * K ∧
    ‖lam * (starRingEnd ℂ) (toC q) - toC m‖ ≤ 2 / K ∧ IsCoprime (gi m) (star (gi q))

/-- The shift condition fails on a small set of `λ`. The exponent `-1/6` is `S^{1/3} S^{-1/2}`. -/
def shiftArea : Prop :=
  ∃ C S1 : ℝ, 0 < C ∧ ∀ S : ℝ, S1 ≤ S →
    volume {lam : ℂ | 0 ≤ lam.re ∧ lam.re < 1 ∧ 0 ≤ lam.im ∧ lam.im < 1 ∧ ¬ Shift C S lam}
      ≤ ENNReal.ofReal (C * S ^ (-((1 : ℝ) / 6)))

/-- A bad scale `j` gives a short vector at an interval `[i, l]` near `j`. `L_* = 2^D`,
`c_0 = 2^{-4D}`. The fixed-factor enlargement is written `l ≤ j ≤ l + (l - i)`. The bounds `8 ≤ D` and
`D + 1 ≤ j` are added ones (`D` large; the scales used have `2^j ≥ L_* r^{1/1000}`). -/
def badScaleWitness : Prop :=
  ∀ D j : ℕ, 8 ≤ D → D + 1 ≤ j → ∀ (lam : ℂ) (q m : Z2),
    0 < ‖toC q‖ → ‖toC q‖ ≤ 2 ^ (j + 1) → ‖lam * (starRingEnd ℂ) (toC q) - toC m‖ ≤ 2 / 2 ^ j →
    IsCoprime (gi m) (star (gi q)) →
    (‖toC q‖ < 2 ^ j / 2 ^ D ∨ ¬ Dioph ((2 : ℝ) ^ (-(4 * (D : ℤ)))) q m) →
    ∃ i l : ℕ, i < l ∧ D - 4 ≤ l - i ∧ l ≤ j ∧ j ≤ l + (l - i) ∧
      ∃ s : Z2, (2 : ℝ) ^ ((i : ℤ) - 1) < ‖toC s‖ ∧ ‖toC s‖ ≤ 2 ^ i ∧
        distZi (lam * (starRingEnd ℂ) (toC s)) ≤ (2 : ℝ) ^ (-(l : ℤ))

/-! ### The reverse reduced-slope square -/

/-- A simple essential closed walk on the torus has turning number zero. The medial cycles of the midpoint construction
have steps `(±1, ±1)` in doubled coordinates; turned by an eighth they are walks of this form for the
period `(1+i) q`, with the same turns. -/
def essentialTurning : Prop :=
  ∀ q h : Z2, q ≠ 0 → h ≠ 0 → ∀ c : TorusCycle q h,
    ∑ k ∈ Finset.range c.len, turn (c.d k) (c.d (k + 1)) = 0

end FinalRotors
