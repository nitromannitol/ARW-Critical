/-
Critical densities of activated random walk and of the stochastic sandpile on `ℤ^d` as `d` grows,
and a lower bound for the sandpile in every dimension. STATEMENTS ONLY. Nothing here is proved.

Line numbers "l." are those of driven.tex (SHA256 802fbba52fdb).

Differences from the text:
* The critical density of activated random walk is `ArwDensity.rhoC`: the supremum of the Poisson
  means at which the number of instructions used at the origin of the boxes is tight. That this is
  fixation of the continuous-time system is not formalised.
* The critical density of the sandpile is `ArwPoint.rhoCS`: the supremum of the Poisson means at
  which the odometer of `ℤ^d`, built from stacks of directions, is finite at the origin almost
  surely. Continuous time is not formalised.
* Both are suprema in `ℝ≥0`, so an unbounded set would give the value `0`. Every statement below
  bounds the value from below by a positive number for large `d` or for every `d`, so this value
  cannot make a statement true for a wrong reason.
* The text also says that the coefficients of order `D^(-j)` are computed from the Taylor
  coefficients through degree `2j` of the driven density on finite connected subgraphs
  (l.70, l.327-331). No statement below says this.
* The constants in `O(·)` may depend on the order and, for activated random walk, on `lam`.
-/
import ArwPoint.PointStatements
import ArwStacks.Thermo

open MeasureTheory Filter ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal

namespace ArwHighDim

/-- `f d` has the expansion `∑ a_k (2d)^(-k)` to every finite order as `d → ∞`. -/
def HasExpansion (f : ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ J : ℕ, ∃ C : ℝ, ∀ᶠ d : ℕ in atTop,
    |f d - ∑ k ∈ Finset.range (J + 1), a k / (2 * (d : ℝ)) ^ k| ≤ C / (2 * (d : ℝ)) ^ (J + 1)

/-- The coefficients `1/2, 1/2, 1/2` of l.67. The later ones are not named. -/
def CoeffSSM (a : ℕ → ℝ) : Prop := a 0 = 1 / 2 ∧ a 1 = 1 / 2 ∧ a 2 = 1 / 2

/-- The coefficients `s, su, su(2+u²)` of l.68, with `s = lam/(1+lam)` and `u = 1 - s`. -/
def CoeffARW (lam : ℝ) (a : ℕ → ℝ) : Prop :=
  let s := lam / (1 + lam)
  a 0 = s ∧ a 1 = s * (1 - s) ∧ a 2 = s * (1 - s) * (2 + (1 - s) ^ 2)

/-! ### The theorems of the text -/

/-- `t:main` (l.64-71) for activated random walk. -/
def MainARWExpansion : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ a : ℕ → ℝ, CoeffARW lam a ∧ HasExpansion (fun d => (rhoC d lam : ℝ)) a

/-- `t:main` (l.64-71) for the stochastic sandpile. -/
def MainSSMExpansion : Prop :=
  ∃ a : ℕ → ℝ, CoeffSSM a ∧ HasExpansion (fun d => (rhoCS d : ℝ)) a

/-- The excess `(3/4 - log 2)/(36 d)` over `1/2` (l.78). -/
noncomputable def lowerBound (d : ℕ) : ℝ := 1 / 2 + (3 / 4 - Real.log 2) / (36 * d)

/-- `t:strict` (l.75-80). -/
def StrictBound : Prop := ∀ d : ℕ, 1 ≤ d → lowerBound d ≤ (rhoCS d : ℝ)

/-! ### Parts which can be finished alone

None of these is a theorem of the text as it stands. Each is a step of it. -/

/-- `t:strict` without the supremum: fixation at every Poisson mean below the bound. This needs
only the half `ρ ≤ ρ_c` of `sd:prop:ident`. It gives `StrictBound` once the set of fixating means
is known to be bounded. -/
def StrictFixation : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ r : ℝ≥0, (r : ℝ) < lowerBound d → SFixates d r

/-- The expansion for the density of the driven sandpile on large cubes, `d ≥ 2`: `t:main` before
`sd:prop:ident`. -/
def DrivenSSMExpansion : Prop :=
  ∃ a : ℕ → ℝ, CoeffSSM a ∧ ∃ ρ : ℕ → ℝ, HasExpansion ρ a ∧
    ∀ (d : ℕ) [NeZero d], 2 ≤ d →
      ρ d ∈ Set.Icc (0 : ℝ) 1 ∧ Concentrates d (fun _ => parityBits) (ρ d)

/-- `t:strict` for the density of the driven sandpile, `d ≥ 2`. -/
def DrivenSSMStrict : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
    Concentrates d (fun _ => parityBits) ρ → lowerBound d ≤ ρ

/-! ### The identification `sd:prop:ident` (l.201-221), sandpile only

No literature input is assumed: `ArwPoint.RhoEqSSM` carries `CFTPositive` as a premise, the two
inequalities of the text do not use it. -/

/-- `d ≥ 2`. The existence of `ρ` is `ArwThermodynamic.Sandpile.sandpileDensityTheorem` for the
finite chain and `ArwStacks.ThermoSSM` for the stacks. -/
def IdentSSM : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
    Concentrates d (fun _ => parityBits) ρ → ρ = rhoCS d

/-- `d = 1`: both `sd:prop:thermo` (l.178) and `sd:prop:ident`. Only `StrictBound` needs it. -/
def IdentSSMOne : Prop :=
  ∃ ρ ∈ Set.Icc (0 : ℝ) 1, Concentrates 1 (fun _ => parityBits) ρ ∧ ρ = (rhoCS 1 : ℝ)

end ArwHighDim
