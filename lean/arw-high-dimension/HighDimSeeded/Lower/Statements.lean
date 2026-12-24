/-
Activated random walk on `ℤ^d` from one seed, `d` large: the lower bound
of the survival threshold to
every order, and the results which follow from it. STATEMENTS ONLY; the proofs are in other files.

Compiled as the module `HighDimSeeded.Lower.Statements`. It imports, unchanged, the model of the walk
(`Threshold.Statements`), the depth-`h` branching model and its critical density `rh`
(`HighDimSeeded.Model`, `HighDimSeeded.Interface`) and the statements of the upper part (`HighDimSeeded.Statements`,
for `tailLimit`, `UpperBoundStatement`, `SurvivalStatement`, `TailStatement`).

Line numbers: "o." orders.tex (SHA256 173b5ae64274), "g." driven.tex (802fbba52fdb),
"p." polynomial.tex (c71f7bec56b3).

Where Lean says more or less than the text:
* `D = 2 d`, `τ = tauOf d = 1 / D`. "All large `d`" is `∃ d₀, ∀ d ≥ d₀`; constants are chosen after
  `lam`, `q`, `h` and before `d`, the arrivals and the density.
* The multiset `α` of extra arrivals is `Site d →₀ ℕ`; `|α|` is the sum of its values.
* Means are lower integrals in `ℝ≥0∞`; measurability is stated beside them.
* The sandpile part of g. and the statements about `p < 1` are not here.
-/
import HighDimSeeded.Statements

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded.Lower

/-! ## Extra arrivals on sleepers at every site (o.63-71) -/

/-- Independent sleepers at every site, the origin included, and `α x` active particles arriving on
top at `x`. An arrival on a sleeping particle wakes it. -/
def initStateA {d : ℕ} (α : Site d →₀ ℕ) (a : Site d → Bool) : Site d → Option ℕ :=
  fun x => arrive^[α x] (if a x then none else some 0)

/-- Topple the sites of `l` in order. -/
def runListA {d : ℕ} (α : Site d →₀ ℕ) (ω : Env d) (l : List (Site d)) :
    (Site d → Option ℕ) × (Site d → ℕ) :=
  l.foldl (toppleAt d (stk ω)) (initStateA α ω.1, fun _ => 0)

/-- Every site of `l` has an active particle when its turn comes. -/
def LegalA {d : ℕ} (α : Site d →₀ ℕ) (ω : Env d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), 0 < actives ((runListA α ω (l.take k)).1 l[k])

/-- The sites which hold an active particle at some time. -/
def VisitedA {d : ℕ} (α : Site d →₀ ℕ) (ω : Env d) : Set (Site d) :=
  {x | ∃ l : List (Site d), LegalA α ω l ∧ 0 < actives ((runListA α ω l).1 x)}

/-- The number of distinct visited sites. -/
noncomputable def RA {d : ℕ} (α : Site d →₀ ℕ) (ω : Env d) : ℕ∞ := (VisitedA α ω).encard

/-- The number of extra arrivals. -/
def sizeA {d : ℕ} (α : Site d →₀ ℕ) : ℕ := α.sum fun _ k => k

/-! ## The lower part of `t:main` -/

/-- `eq:sus` (o.67-71), and `ord:prop:lower` (o.474-480). -/
def SusceptibilityStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ α : Site d →₀ ℕ, Measurable (RA α : Env d → ℕ∞) ∧
      ∀ r : ℝ, |r - sOf lam| ≤ 2 * tauOf d → r < rh d lam h - C * tauOf d ^ q →
        ENNReal.ofReal (rh d lam h - C * tauOf d ^ q - r) * (∫⁻ ω, (RA α ω : ℝ≥0∞) ∂law d lam r)
          ≤ ENNReal.ofReal ((1 + C * tauOf d) * sizeA α)

/-- `ρ_⋆ ≥ r_h - C D^{-q}` (o.480). -/
def LowerBoundStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    rh d lam h - C * tauOf d ^ q ≤ rhoStar d lam

/-- A lower bound without the model. Only `c 0`, `c 1` and `c 2` are named and the bound is
one-sided, so the other coefficients can be taken negative: this says no more than the lower bound
to second order, `ρ_⋆ ≥ c 0 + c 1 τ + c 2 τ^2 - C τ^3`. It is not an expansion to every order; for
that see `ExpansionStatement`. -/
def LowerExpansionStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c : ℕ → ℝ, c 0 = sOf lam ∧ c 1 = sOf lam * uOf lam ∧
    c 2 = sOf lam * uOf lam * (2 + uOf lam - 2 * sOf lam * uOf lam) ∧
    ∀ q : ℕ, ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j) - C * tauOf d ^ (q + 1) ≤ rhoStar d lam

/-! ## `t:main` with both sides -/

/-- `eq:loc` (o.60-61). -/
def LocalizationStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    |rhoStar d lam - rh d lam h| ≤ C * tauOf d ^ q

/-- The expansion of `ρ_⋆` to every order, without the model (o.62-66). -/
def ExpansionStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c : ℕ → ℝ, c 0 = sOf lam ∧ c 1 = sOf lam * uOf lam ∧
    c 2 = sOf lam * uOf lam * (2 + uOf lam - 2 * sOf lam * uOf lam) ∧
    ∀ q : ℕ, ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rhoStar d lam - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j| ≤ C * tauOf d ^ (q + 1)

/-! ## `c:cons` (o.76-86): the laws at the true threshold -/

/-- (i): `θ(ρ_⋆ + δ) ~ δ / s` whenever `δ → 0` with `δ ≥ D^{-k}`. -/
def NearSurvivalStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) →
    (∀ᶠ d in atTop, tauOf d ^ k ≤ δ d) →
      Tendsto (fun d => theta d lam (rhoStar d lam + δ d) / δ d) atTop (𝓝 (1 / sOf lam))

/-- (ii): the tails of the number of jumps and of the range on the scales `n ≤ D^{2k}`. -/
def NearTailStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k : ℕ,
    ∀ (n : ℕ → ℕ), Tendsto n atTop atTop → (∀ᶠ d in atTop, (n d : ℝ) ≤ (2 * d : ℝ) ^ (2 * k)) →
    ∀ (r : ℕ → ℝ) (a : ℝ), Tendsto (fun d => Real.sqrt (n d) * (r d - rhoStar d lam)) atTop (𝓝 a) →
    ∀ x : ℝ, 0 < x →
      Tendsto (fun d => Real.sqrt (n d) *
          (law d lam (r d)).real {ω | ENNReal.ofReal (x * n d) ≤ (J ω : ℝ≥0∞)})
        atTop (𝓝 (tailLimit lam a x)) ∧
      Tendsto (fun d => Real.sqrt (n d) *
          (law d lam (r d)).real {ω | ENNReal.ofReal (x * n d) ≤ (R ω : ℝ≥0∞)})
        atTop (𝓝 (tailLimit lam a x))

/-- The last sentence of `c:cons`: the laws at `ρ_⋆` itself. -/
def AtThresholdStatement : Prop :=
  ∀ lam : ℝ, 0 < lam →
    (∀ j : ℕ, Tendsto (fun d => theta d lam (rhoStar d lam) / tauOf d ^ j) atTop (𝓝 0)) ∧
    ∀ k : ℕ, ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
      (∀ᶠ d in atTop, (n d : ℝ) ≤ (2 * d : ℝ) ^ (2 * k)) →
      Tendsto (fun d => Real.sqrt (n d) *
          (law d lam (rhoStar d lam)).real {ω | (n d : ℕ∞) ≤ J ω})
        atTop (𝓝 (1 / Real.sqrt (Real.pi * lam))) ∧
      Tendsto (fun d => Real.sqrt (n d) *
          (law d lam (rhoStar d lam)).real {ω | (n d : ℕ∞) ≤ R ω})
        atTop (𝓝 (1 / Real.sqrt (Real.pi * lam)))

/-! ## `c:critical` of the second paper (p.71-81) -/

/-- (i) to (iii). The `limsup` of (i) is written with `ε`, so that an unbounded sequence cannot
satisfy it. "Growing at most polynomially" is `n ≤ D^k` for some `k`; "`n = o(D^6)`" is
`n τ^6 → 0`; "`D^3 δ → ∞`" is `δ / τ^3 → ∞`. -/
def CorCriticalStatement : Prop :=
  ∀ lam : ℝ, 0 < lam →
    (∀ j : ℕ, Tendsto (fun d => theta d lam (rhoStar d lam) / tauOf d ^ j) atTop (𝓝 0)) ∧
    (∀ (k : ℕ) (n : ℕ → ℕ), Tendsto n atTop atTop →
      (∀ᶠ d in atTop, (n d : ℝ) ≤ (2 * d : ℝ) ^ k) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ d in atTop,
        Real.sqrt (n d) * (law d lam (rhoStar d lam)).real {ω | (n d : ℕ∞) ≤ J ω}
            ≤ 1 / Real.sqrt (Real.pi * lam) + ε ∧
          Real.sqrt (n d) * (law d lam (rhoStar d lam)).real {ω | (n d : ℕ∞) ≤ R ω}
            ≤ 1 / Real.sqrt (Real.pi * lam) + ε) ∧
    (∀ n : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun d => (n d : ℝ) * tauOf d ^ 6) atTop (𝓝 0) →
      Tendsto (fun d => Real.sqrt (n d) *
          (law d lam (rhoStar d lam)).real {ω | (n d : ℕ∞) ≤ J ω})
        atTop (𝓝 (1 / Real.sqrt (Real.pi * lam))) ∧
      Tendsto (fun d => Real.sqrt (n d) *
          (law d lam (rhoStar d lam)).real {ω | (n d : ℕ∞) ≤ R ω})
        atTop (𝓝 (1 / Real.sqrt (Real.pi * lam)))) ∧
    ∀ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) → Tendsto (fun d => δ d / tauOf d ^ 3) atTop atTop →
      Tendsto (fun d => theta d lam (rhoStar d lam + δ d) / δ d) atTop (𝓝 (1 / sOf lam))

/-! ## `t:gap` of the first paper (g.84-92) -/

/-- `eq:seedloc`. -/
def SeedSecondOrderStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    |rhoStar d lam - (sOf lam + sOf lam * uOf lam * tauOf d
        + sOf lam * uOf lam * (2 + uOf lam - 2 * sOf lam * uOf lam) * tauOf d ^ 2)|
      ≤ C * tauOf d ^ 3

/-- The second-order expansion of the critical density of the driven system (g.68). It is proved
apart, as part of the expansion to every order; here it is an input of `GapStatement`. -/
def ArwSecondOrderStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    |(rhoC d lam : ℝ) - (sOf lam + sOf lam * uOf lam * tauOf d
        + sOf lam * uOf lam * (2 + uOf lam ^ 2) * tauOf d ^ 2)|
      ≤ C * tauOf d ^ 3

/-- `eq:gap`: the two critical densities separate at order `D^{-2}`. -/
def GapStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    |(rhoC d lam : ℝ) - rhoStar d lam - sOf lam ^ 2 * uOf lam ^ 2 * tauOf d ^ 2|
      ≤ C * tauOf d ^ 3

/-! ## The whole -/

/-- The lower bound and the susceptibility bound. The closed proof uses four results of the upper
half, all proved: `RhExpansionStatement`, `SurvivalStatement`, `FullHistoryStatement` and
`ModelRationalStatement`. -/
def LowerStatement : Prop :=
  SusceptibilityStatement ∧ LowerBoundStatement

/-- With the upper part (`UpperStatement`) and `ArwSecondOrderStatement`. -/
def SeededStatement : Prop :=
  LocalizationStatement ∧ ExpansionStatement ∧ NearSurvivalStatement ∧ NearTailStatement ∧
    AtThresholdStatement ∧ CorCriticalStatement ∧ SeedSecondOrderStatement ∧ GapStatement

end ArwHighDim.Seeded.Lower
