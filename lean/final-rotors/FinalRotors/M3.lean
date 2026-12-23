/-
Symmetry in final rotors: the first cost estimate, ending in `cost1` of Interfaces.lean. Five
statements along the steps of the text and the composition. Each has the form
`premises → conclusion`, and later statements take conclusions.
-/
import FinalRotors.Interfaces
import FinalRotors.M2
import FinalRotors.K1

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

section Defs

variable {q m : Z2} (T : TorusFields q m) (X : Sys) (Cst σ : ℝ) (s : Scale) (one : Bool) (lam ζ : ℂ)
  (x : Z2) (d : Fin 4)

/-- `α = η - E` on the half-edge `(x, d)`. -/
noncomputable def alphaHalf : ℝ := stepVal X.η x d - stepVal X.E x d

/-- `α̃`: the weighted mean of the unshifted reference gradients. `Ẽ` is `Etil`. -/
noncomputable def altil : ℝ := ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * stepVal (T.al ζ a.2) x d

/-- The summands of `B_E`. -/
noncomputable def termBE (kj : Z2 × Fin 2) : ℝ :=
  Wtail (1 / 32) ζ (toC kj.1) * |stepVal (T.E ζ (kj.1 + unitStep kj.2)) x d - stepVal (T.E ζ kj.1) x d|

/-- The summands of `B_P`. -/
noncomputable def termBP (lj : Z2 × Fin 2) : ℝ :=
  Wtail (1 / 32) ζ (toC lj.1 + hhalf)
    * |stepVal (T.al ζ (lj.1 + unitStep lj.2)) x d - stepVal (T.al ζ lj.1) x d|

noncomputable def sumBE : ℝ := ∑' kj, termBE T ζ x d kj

noncomputable def sumBP : ℝ := ∑' lj, termBP T ζ x d lj

/-- The density of `D_32^f` at `x`. -/
noncomputable def dens32 : ℝ :=
  ∑' a : Z2 × Z2, wt_a Cst σ .thirtytwo one ζ a.1 a.2 * lossF T X lam ζ x a.1 a.2

end Defs

def vertexIdentity : Prop :=
  ∀ c0 Cu Cst : ℝ, 0 < c0 → 0 ≤ Cst → ∃ K : ℝ, ForLargePeriods c0 Cu fun σ one lam q m T _ =>
    ∀ (θ : ℂ) (B : Set Z2) (X : Sys), IsSystem B lam θ X → ∀ x, x ∈ B → (∀ d, x + step d ∈ B) →
      ∀ s : Scale,
        let ζ := zetaAt T lam θ x
        |(∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * lossF T X lam ζ x a.1 a.2)
            - (∑' ab : (Z2 × Z2) × (Z2 × Z2), wt_a Cst σ s one ζ ab.1.1 ab.1.2 * wt_a Cst σ s one ζ ab.2.1 ab.2.2
                * pairF T ζ x ab.1.1 ab.1.2 ab.2.1 ab.2.2 / 2)
            + ∑ d : Fin 4, (stepVal X.E x d - Etil T Cst σ s one ζ x d)
                * (alphaHalf X x d - altil T Cst σ s one ζ x d) / 2|
          ≤ K * (epsOf lam q m / NN q) * (1 + dens32 T X Cst σ one lam ζ x) ∧
        (∑ d : Fin 4, (|stepVal X.E x d - Etil T Cst σ s one ζ x d|
            + |alphaHalf X x d - altil T Cst σ s one ζ x d|))
          ≤ K * (1 + dens32 T X Cst σ one lam ζ x)

/-- The cost identity at one vertex, and the bound of `|E - Ẽ| + |α - α̃|`. From `edgeFacts`
(`|E - E°| + |α - α°| ≤ 2 d + 3`) and `w_s ≤ C w_32` (both halves of the weight tail bounds). -/
def m3_vertex : Prop :=
  edgeFacts → k1_vertex → weightUpper → weightLower → vertexIdentity

def trialDiff : Prop :=
  ∀ c0 Cu Cst C : ℝ, 0 < c0 → 0 ≤ Cst → ∃ K : ℝ, ForLargePeriods c0 Cu fun σ one lam q m T R =>
    ∀ (θ : ℂ) (s : Scale) (F : TrialFields T R Cst σ C s one lam θ) (x : Z2) (d : Fin 4),
      let ζ := zetaAt T lam θ x
      Summable (termBE T ζ x d) ∧ Summable (termBP T ζ x d) ∧ sumBE T ζ x d ≤ K ∧ sumBP T ζ x d ≤ K ∧
      |stepVal F.Et x d - Etil T Cst σ s one ζ x d| ≤ K * (σ ^ 2 * sumBE T ζ x d + epsOf lam q m / NN q) ∧
      |stepVal F.alt x d - altil T Cst σ s one ζ x d|
        ≤ K * (σ ^ 2 * sumBP T ζ x d + epsOf lam q m / NN q)

/-- The trial estimate on the two ends of an edge, telescoped
to a nearest index; `B_E` and `B_P` are bounded by the uniform bounds. -/
def m3_trial : Prop :=
  k1_exist → k1_vertex → weightUpper → trialDiff

def sumsCross : Prop :=
  ∀ c0 Cu Cst : ℝ, 0 < c0 → 0 ≤ Cst → ∃ K : ℝ, ForLargePeriods c0 Cu fun σ one lam q m T _ =>
    ∀ (θ c : ℂ) (L : ℝ), ‖toC q‖ ≤ L → ∀ X : Sys, IsSystem (boxAt c (L + 2)) lam θ X →
    ∀ Ω : Finset Z2, (Ω : Set Z2) ⊆ boxAt c L → ∀ s : Scale,
      (∑ x ∈ Ω, ∑ d : Fin 4, |stepVal X.E x d - Etil T Cst σ s one (zetaAt T lam θ x) x d|
          * sumBP T (zetaAt T lam θ x) x d)
        ≤ K * ((∑ x ∈ Ω, dens32 T X Cst σ one lam (zetaAt T lam θ x) x) + (boxAt c L).ncard / NN q) ∧
      (∑ x ∈ Ω, ∑ d : Fin 4, |alphaHalf X x d - altil T Cst σ s one (zetaAt T lam θ x) x d|
          * sumBE T (zetaAt T lam θ x) x d)
        ≤ K * ((∑ x ∈ Ω, dens32 T X Cst σ one lam (zetaAt T lam θ x) x) + (boxAt c L).ncard / NN q)

/-- The first crossed bound and the second crossed bound. The payment inequality on the support of each summand
(between references: `refInt`), then the second bound of `costAverage`. -/
def m3_cross : Prop :=
  costAverage → weightUpper → weightLower → edgeFacts → refInt → sumsCross

def sumsBoth : Prop :=
  ∀ c0 Cu : ℝ, 0 < c0 → ∃ K : ℝ, ForLargePeriods c0 Cu fun _ _ lam q _ T _ =>
    ∀ (θ c : ℂ) (L : ℝ), ‖toC q‖ ≤ L → ∀ Ω : Finset Z2, (Ω : Set Z2) ⊆ boxAt c L →
      (∑ x ∈ Ω, ∑ d : Fin 4, sumBE T (zetaAt T lam θ x) x d * sumBP T (zetaAt T lam θ x) x d)
        ≤ K * (boxAt c L).ncard / NN q

/-- The bound for the two tails, from references only. -/
def m3_both : Prop :=
  costAverage → refInt → sumsBoth

/-- The real sums for `D` and `C` over `Ω`
(finite), the three terms of the three products, and `ε ≤ 2 σ³ ≤ σ²`. -/
def cost1Assembly : Prop :=
  vertexIdentity → trialDiff → sumsCross → sumsBoth → costAverage → weightUpper → weightLower →
    edgeFacts → refInt → cost1

theorem cost1_of (h1 : m3_vertex) (h2 : m3_trial) (h3 : m3_cross) (h4 : m3_both) (h5 : cost1Assembly)
    (hx : k1_exist) (hk : k1_vertex) (hA : costAverage) (hu : weightUpper) (hl : weightLower) (he : edgeFacts)
    (hr : refInt) : cost1 :=
  h5 (h1 he hk hu hl) (h2 hx hk hu) (h3 hA hu hl he hr) (h4 hA hr) hA hu hl he hr

end FinalRotors
