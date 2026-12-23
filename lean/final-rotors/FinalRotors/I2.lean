/-
Symmetry in final rotors: the initial bound, in the form `InitBound` of R0.lean.
The trial sums are small by the orthogonality estimate; the pairs of references cost little by the cost average
lemma; the first cost estimate and the second cost estimate then give the losses, each time absorbing the broad
test on the right. Each statement has the form `premises → conclusion`.
-/
import FinalRotors.I1
import FinalRotors.R0
import FinalRotors.X1
import FinalRotors.M0

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

/-- The second moments of the three kernels: `m_s ≲ s²`. -/
def msecBound : Prop :=
  ∀ Cst : ℝ, 0 ≤ Cst → ∃ Mc : ℝ, ∀ σ : ℝ, 0 < σ → σ ≤ 1 → Cst * σ ^ 2 ≤ 1 →
    msec Cst σ .sharp ≤ Mc * σ ^ 2 ∧ msec Cst σ .one ≤ Mc ∧ msec Cst σ .thirtytwo ≤ Mc

/-- One system on a square about `B₀` of side `10 S`, with trial sums at most `σ² S² / N` on `4 B₀` and
`8 B₀`, has `𝒜(4 B₀) ≲ σ² S² / N`. `Ct` is the constant of the trial potential lemma. -/
def absorb : Prop :=
  ∀ c0 Cu Ct : ℝ, 0 < c0 → ∃ Cst₀ : ℝ, ∀ Cst : ℝ, Cst₀ ≤ Cst → 0 ≤ Cst → ∃ K M : ℝ,
    ForLargePeriods c0 Cu fun σ one lam q _ T R =>
      ∀ (θ c : ℂ) (S : ℝ), M * ‖toC q‖ ≤ S → σ ^ (-(6 : ℝ)) * ‖toC q‖ ≤ S →
      (∀ s : Scale, Nonempty (TrialFields T R Cst σ Ct s one lam θ)) →
      ∀ X : Sys, IsSystem (boxAt c (10 * S)) lam θ X →
      (∀ (s : Scale) (F : TrialFields T R Cst σ Ct s one lam θ), ∀ j ∈ ({4, 8} : Finset ℕ),
        ∀ Ω : Finset Z2, (Ω : Set Z2) = boxAt c (j * S) →
          |F.TsumF X Ω| + |F.TsumS X Ω| ≤ σ ^ 2 * S ^ 2 / NN q) →
      Asum T R X Cst σ one lam θ (boxAt c (4 * S)) ≤ ENNReal.ofReal (K * σ ^ 2 * S ^ 2 / NN q)

/-- A square of side at least `1` with acyclic rotors carries an orientation `η`. -/
def etaOnSquare : Prop :=
  ∀ (u : Z2 → ℤ) (c : ℂ) (L : ℝ), 1 ≤ L → AcyclicOn u (boxAt c L) → ∃ η, IsEta u (boxAt c L) η

/-- A system on a set is a system on every subset. -/
def sysMono : Prop :=
  ∀ (B B' : Set Z2) (lam θ : ℂ) (X : Sys), B' ⊆ B → IsSystem B lam θ X → IsSystem B' lam θ X

/-- The hypothesis `hInit` of `root_closed` in R0.lean. -/
def initAll : Prop :=
  ∀ c0 Cu : ℝ, 0 < c0 → ∃ Cst₀ : ℝ, ∀ Cst Cs : ℝ, Cst₀ ≤ Cst → InitBound Cst c0 Cs Cu

/-- The second moments of the kernels, from `integral_sq_kern0`. -/
def i2_moments : Prop := msecBound

/-- `C_s ≲ s² |Ω| / N` from `costAverage`; the first cost estimate
at `32` absorbing `D_32^f`, then at `σ`; the second cost estimate on `4 B₀` with `1`, then `σ`, with
`D_32^f (B⁺)` bounded on `8 B₀`; `sysMono` gives the smaller squares, `sumsFinite` makes `toReal` of the losses
the sum. `M` is at least the `C1` of `cost2`. -/
def i2_absorb : Prop :=
  msecBound → (∀ Cu : ℝ, sumsFinite Cu) → sysMono → costAverage → cost1 → cost2 → absorb

/-- The sites of the square are a rectangle `[p, p']`. -/
def i2_eta : Prop :=
  planarObservation → etaOnSquare

/-- Each field of `IsSystem` restricts. -/
def i2_mono : Prop := sysMono

/-- Choose `σ₀`, then `r₀`: `S₀` is about `r^{1/20}`, the periods lie
between `r^{1/1000}` and `r^{1/500}`, so they are large, `M ‖q‖ ≤ S₀`, `σ^{-6} ‖q‖ ≤ S₀` and the bound of
the orthogonality estimate is at most `σ² S₀² / N`. -/
def i2_init : Prop :=
  orthoBound → absorb → (∀ c0 Cu : ℝ, 0 < c0 → TrialExists c0 Cu) → etaOnSquare → sysMono → trueSysSystem →
    initAll

theorem initAll_of (h1 : i2_moments) (h3 : i2_absorb) (h4 : i2_eta) (h5 : i2_mono) (h6 : i2_init)
    (hf : ∀ Cu : ℝ, sumsFinite Cu) (hA : costAverage) (h1c : cost1) (h2c : cost2) (ho : orthoBound)
    (ht : ∀ c0 Cu : ℝ, 0 < c0 → TrialExists c0 Cu) (hp : planarObservation) (hy : trueSysSystem) : initAll :=
  h6 ho (h3 h1 hf h5 hA h1c h2c) ht (h4 hp) h5 hy

end FinalRotors
