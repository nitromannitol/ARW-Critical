/-
The intermediate statements of the proof of `localization.tex` for activated random walk, as
`def ... : Prop`; the other files of this library prove them. "l." are line numbers of the text.
-/
import Localization.StatementsInner
import SpreadLine.Statements

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction

namespace ArwLocalization

/-- `l:cone_alg`(ii), l.480-486: `0 ≤ Q_i μ ≤ μ` and `M_i` keeps the cone. -/
def ConeFacts : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (V : Finset (Site d)) (μ : Fn d V),
    InCone (net d lam V) Finset.univ μ → ∀ i : V,
      (∀ g : Conf V → ℝ, ReadsOn Finset.univ g → NonnegOn Finset.univ g →
        0 ≤ μ (proj (net d lam V) Finset.univ ∅ i g) ∧
          μ (proj (net d lam V) Finset.univ ∅ i g) ≤ μ g) ∧
      InCone (net d lam V) Finset.univ (mOp d lam V i μ)

/-- l.486-488: `A_i` keeps the cone. -/
def AddCone : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (V : Finset (Site d)) (μ : Fn d V),
    InCone (net d lam V) Finset.univ μ → ∀ i : V,
      InCone (net d lam V) Finset.univ (addOp d lam V i μ) ∧
        addOp d lam V i μ (fun _ => 1) = μ (fun _ => 1)

/-- l.541-542: the law from Poisson input is a probability measure in the cone. -/
def PoissonCone : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (V : Finset (Site d)) (q : V → ℝ≥0),
    InCone (net d lam V) Finset.univ (muP d lam V q) ∧ muP d lam V q (fun _ => 1) = 1

/-- `e:recursive`, l.490-494. -/
def Recursion : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (V : Finset (Site d)) (μ : Fn d V),
    InCone (net d lam V) Finset.univ μ → ∀ (i : V) (g : Conf V → ℝ),
      addOp d lam V i μ g - μ g
        = sP lam * μ (proj (net d lam V) Finset.univ ∅ i
              (fun η => g (Function.update η i none) - g η))
          + ∑ j : V, (net d lam V).P i j *
              (addOp d lam V j (mOp d lam V i μ) g - mOp d lam V i μ g)

/-- `e:loss`, l.509-511. -/
def Loss : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (V : Finset (Site d)) (μ : Fn d V),
    InCone (net d lam V) Finset.univ μ → ∀ i x : V,
      Filter.Tendsto (fun n => walkD d lam V x n (i : Site d) μ) Filter.atTop
        (𝓝 (addOp d lam V i μ (occAt d V x) - μ (occAt d V x)))

/-- `e:visits`, l.514-530: the walk sum is finite and solves the mass balance. -/
def Visits : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (V : Finset (Site d)) (μ : Fn d V),
    InCone (net d lam V) Finset.univ μ → ∀ i : V,
      (∀ x : V, BddAbove (Set.range fun n => walkH d lam V x n (i : Site d) μ)) ∧
      ∀ x : V, hJumps d lam V i x μ - ∑ y : V, hJumps d lam V i y μ * (net d lam V).P y x
        = (if x = i then μ (fun _ => 1) else 0)
          - (addOp d lam V i μ (occAt d V x) - μ (occAt d V x))

/-- Mass balance in expectation, used at l.524 and l.645. -/
def Balance : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (V : Finset (Site d)) (q : Site d → ℝ≥0) (x : V),
    Integrable (fun ω => uV d V ω x) (stackP d lam q) ∧
      ∫ ω, uV d V ω x ∂stackP d lam q
        = ∑ y : V, ((q y : ℝ) - muP d lam V (fun v => q v) (occAt d V y)) * green d lam V y x

/-- `e:before`, l.550 and l.556. -/
def Before : Prop :=
  SpreadLine.SpreadARWAll → ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ p : ℝ≥0, p < rhoC d lam →
    ∀ δ : ℝ, 0 < δ → ∃ C c : ℝ, 0 < c ∧
      ∀ (V : Finset (Site d)) (q : V → ℝ≥0), (∀ v, q v ≤ p) →
        ∀ (z : Site d) (r : ℕ), 1 ≤ r → cubeAt d z r ⊆ V →
          muP d lam V q (fun η => if (p + δ) * (r : ℝ) ^ d < occIn d V (cubeAt d z r) η
              then 1 else 0)
            ≤ C * Real.exp (-c * Real.sqrt r)

/-- l.558: the total number of instructions used has an exponential tail. -/
def TotalTail : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∃ C c : ℝ, 0 < c ∧
    ∀ (N : ℕ), 1 ≤ N → ∀ (V : Finset (Site d)), V ⊆ box d N →
      ∀ h : V → ℕ, ∑ v, h v ≤ 2 * V.card →
        (moveMeasure (net d lam V)).real
            {s | ((N ^ (3 * d + 4) : ℕ) : ℕ∞) ≤ ∑ x, modo s (fun v => some (h v)) x}
          ≤ C * Real.exp (-c * (N : ℝ) ^ (2 * d))

/-- `e:after`, l.551 and l.558-563, from every stable state. -/
def After : Prop :=
  ArwThermodynamic.DensityTheoremAll → SpreadLine.SpreadARWAll → TotalTail →
    ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ δ : ℝ, 0 < δ →
      ∃ C0 C c : ℝ, 0 < c ∧ ∃ r0 : ℕ,
        ∀ (N r : ℕ), 1 ≤ N → r0 ≤ r → C0 * Real.log (2 * N) ≤ r →
          ∀ z : Site d, cubeAt d z r ⊆ box d N →
            ∀ η0 : Conf (box d N), Stable η0 →
              stab (net d lam (box d N)) Finset.univ
                  (fun η => if occIn d (box d N) (cubeAt d z r) η
                      < ((rhoC d lam : ℝ) - δ) * (r : ℝ) ^ d then 1 else 0)
                  (addOn d (box d N) (cubeAt d z r) η0)
                ≤ C * Real.exp (-c * (r : ℝ) ^ d)

/-- `ξ` is a probability measure in the cone with density at most `1/a` against `μ`. -/
structure Tilted (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (a : ℝ) (μ ξ : Fn d V) : Prop where
  cone : InCone (net d lam V) Finset.univ ξ
  mass : ξ (fun _ => 1) = 1
  le : ∀ g : Conf V → ℝ, NonnegOn Finset.univ g → ξ g ≤ a⁻¹ * μ g

/-- `e:gain`, l.553-566, with `δ = (ρ_c - p)/5`. -/
def Gain : Prop :=
  Before → After → TotalTail → ArwThermodynamic.DensityTheoremAll → SpreadLine.SpreadARWAll →
    ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ p : ℝ≥0, p < rhoC d lam →
      ∃ C0 c0 : ℝ, 0 < c0 ∧ ∃ r0 : ℕ,
        ∀ (N r : ℕ), 1 ≤ N → r0 ≤ r → C0 * Real.log (2 * N) ≤ r →
          ∀ z : Site d, cubeAt d z r ⊆ box d N →
            ∀ q : box d N → ℝ≥0, (∀ v, q v ≤ p) → ∀ a : ℝ, Real.exp (-c0 * Real.sqrt r) ≤ a →
              ∀ ξ, Tilted d lam (box d N) a (muP d lam (box d N) q) ξ →
                2 * (((rhoC d lam : ℝ) - p) / 5) * (r : ℝ) ^ d
                  ≤ addAll d lam (box d N) (cubeAt d z r) ξ (occIn d (box d N) (cubeAt d z r))
                    - ξ (occIn d (box d N) (cubeAt d z r))

/-- `l:green_basic`, `l:harm_diff`, l.578-581: an almost harmonic function bounded by one
has small differences in the middle half. A logarithm is allowed. -/
def Harmonic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ (z : Site d) (L : ℕ), 4 ≤ L →
    ∀ (g : Site d → ℝ) (ε : ℝ), 0 ≤ ε → (∀ x ∈ ballAt d z (L + 1), |g x| ≤ 1) →
      (∀ x ∈ ballAt d z L, |g x - (∑ e : Fin d × Bool, g (nbr x e)) / (2 * d)| ≤ ε) →
        ∀ x ∈ ballAt d z (L / 2), ∀ y ∈ ballAt d z (L / 2),
          |g x - g y| ≤ C * (1 + ∑ k, |((x k - y k : ℤ) : ℝ)|) * (Real.log L / L + L ^ 2 * ε)

/-- `l:force`, l.568-595. -/
def Force : Prop :=
  Gain → Harmonic → AddCone → ConeFacts → Recursion → Loss →
    Before → After → TotalTail → ArwThermodynamic.DensityTheoremAll → SpreadLine.SpreadARWAll →
    ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ p : ℝ≥0, p < rhoC d lam →
      ∃ C0 c0 : ℝ, 0 < c0 ∧ ∃ r1 : ℕ,
        ∀ (N r : ℕ), 1 ≤ N → r1 ≤ r → C0 * Real.log (2 * N) ≤ r →
          ∀ z : Site d, ballAt d z (r ^ (d + 2)) ⊆ box d N →
            ∀ q : box d N → ℝ≥0, (∀ v, q v ≤ p) → ∀ a : ℝ, Real.exp (-c0 * Real.sqrt r) ≤ a →
              ∀ ξ, Tilted d lam (box d N) a (muP d lam (box d N) q) ξ →
                ∃ j : box d N, (j : Site d) ∈ ballAt d z (r ^ (d + 2)) ∧
                  (((r ^ (d + 2) : ℕ) : ℝ) ^ 3)⁻¹ ≤ qMass d lam (box d N) j ξ

/-- l.611-613: the walk visits a given site of the ball with a polynomial probability. -/
def Hit : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c K : ℝ, 0 < c ∧ ∀ (L : ℕ), 1 ≤ L → ∀ x j : Site d,
    j ∈ ballAt d x L → c * (L : ℝ) ^ (-K) ≤ hitP d j (2 * d * L ^ 2 + 1) x

/-- The conclusion of `p:decay` (l.597-600). -/
def DecayBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ β : ℝ, 0 < β ∧ ∀ lam : ℝ, 0 < lam → ∀ p : ℝ≥0, p < rhoC d lam →
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ q : box d N → ℝ≥0, (∀ v, q v ≤ p) →
      ∀ i x : box d N, (∃ k, (N : ℤ) ≤ 8 * |(i : Site d) k - (x : Site d) k|) →
        hJumps d lam (box d N) i x (muP d lam (box d N) q) ≤ C * Real.exp (-c * (N : ℝ) ^ β)

/-- `p:decay`, l.602-634. -/
def Decay : Prop :=
  Force → Hit → Gain → Harmonic → ConeFacts → AddCone → PoissonCone → Recursion → Loss →
    Visits → Before → After → TotalTail →
    ArwThermodynamic.DensityTheoremAll → SpreadLine.SpreadARWAll → DecayBound

/-- l.640-649: the derivative in the Poisson mean, integrated. The means are `p` on `W`
and `t` on the rest of `V`. -/
def Derivative : Prop :=
  Balance → Visits → PoissonCone →
    ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (V W : Finset (Site d)) (p : ℝ≥0) (x : V) (M : ℝ),
      0 ≤ M →
      (∀ t : ℝ≥0, t ≤ p → ∀ i : V, (i : Site d) ∉ W →
        hJumps d lam V i x (muP d lam V (fun v => if (v : Site d) ∈ W then p else t)) ≤ M) →
      ∫ ω, uV d V ω x ∂stackP d lam (fun y => if y ∈ V then p else 0)
          - ∫ ω, uV d V ω x ∂stackP d lam (fun y => if y ∈ W then p else 0)
        ≤ p * V.card * M

/-- What `e:local` says at one density, with the integrability which goes with it. -/
structure LocalBound (d : ℕ) (lam : ℝ) (p : ℝ≥0) (β : ℝ) : Prop where
  finite : ∀ᵐ ω ∂stackMeasure d lam p, ∀ x, ArwSpread.jumpsInf d ω x ≠ ⊤
  memLp4 : ∀ x, MemLp (fun ω => uInf d ω x) 4 (stackMeasure d lam p)
  local_approx : ∃ C c : ℝ, 0 < c ∧ ∀ (x : Site d) (R : ℕ), 1 ≤ R →
    eLpNorm (fun ω => uInf d ω x - uBox d R ω x) 2 (stackMeasure d lam p)
      ≤ ENNReal.ofReal (C * Real.exp (-c * (R : ℝ) ^ β))

/-- The bound `e:local` for every dimension and subcritical density. -/
def LocalAll : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ β : ℝ, 0 < β ∧ ∀ lam : ℝ, 0 < lam → ∀ p : ℝ≥0, p < rhoC d lam →
    LocalBound d lam p β

/-- `e:local`, l.636-661. -/
def Local : Prop :=
  DecayBound → Derivative → Balance → Visits → PoissonCone → SpreadLine.SpreadARWAll → LocalAll

/-- `Cov(u(x), u(y))`. -/
noncomputable def covU (d : ℕ) (lam : ℝ) (p : ℝ≥0) (x y : Site d) : ℝ :=
  cov[fun ω => uInf d ω x, fun ω => uInf d ω y; stackMeasure d lam p]

/-- Step 1, l.668-680. -/
def Variance : Prop :=
  ∀ (d : ℕ) (lam : ℝ) (p : ℝ≥0) (β : ℝ), 1 ≤ d → 0 < lam → 0 < β → LocalBound d lam p β →
    Summable (fun z : Site d => |covU d lam p 0 z|) ∧
      Filter.Tendsto (fun R : ℕ =>
          variance (fun ω => ∑ x ∈ box d R, uInf d ω x) (stackMeasure d lam p)
            / ((box d R).card : ℝ)) Filter.atTop (𝓝 (∑' z : Site d, covU d lam p 0 z))

/-- Step 2, l.682-691. -/
def Clt : Prop :=
  Variance → ∀ (d : ℕ) (lam : ℝ) (p : ℝ≥0) (β : ℝ), 1 ≤ d → 0 < lam → 0 < β →
    LocalBound d lam p β → ∀ σ2 : ℝ≥0, 0 < σ2 → (σ2 : ℝ) = ∑' z : Site d, covU d lam p 0 z →
      ∀ f : ℝ →ᵇ ℝ, Filter.Tendsto
        (fun R : ℕ => ∫ ω, f (normSum d lam p R ω) ∂stackMeasure d lam p) Filter.atTop
        (𝓝 (∫ y, f y ∂gaussianReal 0 σ2))

/-- Step 3, l.693-705. -/
def Positive : Prop :=
  Variance → ∀ (d : ℕ) (lam : ℝ) (p : ℝ≥0) (β : ℝ), 1 ≤ d → 0 < lam → 0 < β → 0 < p →
    LocalBound d lam p β → 0 < ∑' z : Site d, covU d lam p 0 z

end ArwLocalization
