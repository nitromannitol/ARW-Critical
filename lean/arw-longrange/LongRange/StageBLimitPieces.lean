/-
The finer steps of `LimitsEnd` and `TransferEnd` (lines 303-313): from the torus inequalities to the
lattice, through `p ↑ 1`, `N → ∞` and the exhaustion by boxes, and from the critical density of the
branching process to the survival threshold. Statements, and the proofs that they give the two main
statements. No step is proved here.

Line numbers are those of the text. `r_h` is `rCrit d lam α h`, `ε` is `eps d α`.
-/
import LongRange.StageBLimit

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-! ## Two clauses of `IdentBound` -/

/-- **Independence of the lookback depth** (line 303), the third clause of `IdentBound`. -/
def DepthEnd : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q h h' : ℕ, 4 ≤ q → q ≤ h → q ≤ h' →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h' - rCrit d lam α h| ≤ C * eps d α ^ q

/-- **`r_h = s + s u P^{*2}(0) + O(ε^3)`** (lines 303-304), from the second clause. -/
def SecondOrderRoot : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 4 ≤ h → ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h - (sOf lam + sOf lam * uOf lam * returnTwo d α)| ≤ C * eps d α ^ 3

/-! ## L1: the torus at `p = 1` -/

/-- Added particles of the lattice on a large torus: none is lost and none are merged. -/
def ArrivalsPiece : Prop :=
  ∀ (d : ℕ) (β : Site d →₀ ℕ), β ≠ 0 → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
    torusArrivals (N := N) β ≠ 0 ∧
      ∑ x : Torus d N, torusArrivals (N := N) β x = β.sum fun _ n => n

/-- `(A_h(1) - C ε^q) T ≤ |β|` on a large torus without discarding. -/
def TorusSus : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → q ≤ h → ∀ C₀ : ℝ, 0 < C₀ →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∀ β : Site d →₀ ℕ, β ≠ 0 →
      ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        ∀ r ∈ Set.Icc (0 : ℝ) 1, |r - sOf lam| ≤ C₀ * torusEps d N α ^ 2 →
          (branchA (fun x : Torus d N => torusStep α x) (sOf lam) r 1 h
              - C * torusEps d N α ^ q) * reachMean d N lam α r 1 (torusArrivals β)
            ≤ ((β.sum fun _ n => n : ℕ) : ℝ)

/-- **L1. `p ↑ 1` on a fixed large torus** (line 305). The mean excess is at most `|β|`, so
`IdentBound` gives `(A_*(p) - C ε^q) T(p) ≤ |β|`; `T(p)` tends to `T(1)` by `KeepLimitPiece` at
each site, `A_*(p)` is within `O(ε^q)` of a function continuous at `1`, and `eq:ident` replaces
`A_*(1)` by `A_h(1)`. -/
def PLimitPiece : Prop :=
  ModelFacts → KeepLimitPiece → ArrivalsPiece → IdentBound → TorusSus

/-- **The first release on a large torus without discarding** (lines 307-311). -/
def TorusSusFar : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∀ β : Site d →₀ ℕ, β ≠ 0 →
      ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        ∀ r ∈ Set.Icc (0 : ℝ) 1, sOf lam - 2 * torusEps d N α ≤ r → r ≤ sOf lam →
          (aZero lam 1 r (torusStep (d := d) (N := N) α) - C * torusEps d N α ^ 3)
              * reachMean d N lam α r 1 (torusArrivals β)
            ≤ ((β.sum fun _ n => n : ℕ) : ℝ)

/-- **L1. `p ↑ 1` from `FirstReleaseEnd`**: as `PLimitPiece`, with `A_0` in place of `A_*`; `A_0`
is a polynomial in `p`. -/
def PLimitFarPiece : Prop :=
  ModelFacts → KeepLimitPiece → ArrivalsPiece → FirstReleaseEnd → TorusSusFar

/-! ## L2, L3: `N → ∞`, then the boxes -/

/-- A bound `c_m T ≤ b` on the tori of side `2 m + 1`, with `c_m → a`, holds on the lattice with
killing outside a finite box which contains the added particles. -/
def BoxBound : Prop :=
  ∀ (d : ℕ) (lam α r : ℝ), 1 ≤ d → 0 < lam → α ∈ Set.Ioc (0 : ℝ) (1 / 4) →
    r ∈ Set.Icc (0 : ℝ) 1 → ∀ (β : Site d →₀ ℕ) (Λ : Finset (Site d)), β.support ⊆ Λ →
    ∀ (c : ℕ → ℝ) (a b : ℝ), Tendsto c atTop (𝓝 a) →
      (∀ᶠ m in atTop, c m * reachMean d (2 * m + 1) lam α r 1 (torusArrivals β) ≤ b) →
        ENNReal.ofReal a * ∫⁻ ω, ((boxVisited Λ β ω).encard : ℝ≥0∞) ∂keptLaw d lam α r 1
          ≤ ENNReal.ofReal b

/-- **L2. `N → ∞` for one box** (line 305): by `TorusDominatePiece` at `p = 1` the mean number of
visited sites of the box is at most `T` on every large torus. If `a ≤ 0` there is nothing to show. -/
def VolumePiece : Prop :=
  ModelFacts → TorusDominatePiece → BoxBound

/-- The bound of `BoxBound` without the box. -/
def LatticeBound : Prop :=
  ∀ (d : ℕ) (lam α r : ℝ), 1 ≤ d → 0 < lam → α ∈ Set.Ioc (0 : ℝ) (1 / 4) →
    r ∈ Set.Icc (0 : ℝ) 1 → ∀ (β : Site d →₀ ℕ) (c : ℕ → ℝ) (a b : ℝ), Tendsto c atTop (𝓝 a) →
      (∀ᶠ m in atTop, c m * reachMean d (2 * m + 1) lam α r 1 (torusArrivals β) ≤ b) →
        ENNReal.ofReal a * ∫⁻ ω, (range (addInit β ω.1) ω.2 : ℝ≥0∞) ∂law d lam α r
          ≤ ENNReal.ofReal b

/-- **L3. Exhaustion by boxes** (line 305): `ExhaustPiece`; the boxes containing the support of `β`
are cofinal and the mean number of visited sites increases with the box. -/
def BoxStepPiece : Prop :=
  ModelFacts → ExhaustPiece → BoxBound → LatticeBound

/-- **L2. The walk on large tori**: the torus sums are sums over the boxes of odd side. -/
def WalkLimitPiece : Prop :=
  WalkMassPiece → WalkLimit

/-- **`A_h(1)` on the tori tends to `A_h(1)` on the lattice.** -/
def RootLimit : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∀ r : ℝ, |r - sOf lam| ≤ ρ →
      Tendsto (fun m : ℕ => branchA (fun x : Torus d (2 * m + 1) => torusStep α x)
          (sOf lam) r 1 h) atTop
        (𝓝 (branchA (fun x : Site d => stepP α x) (sOf lam) r 1 h))

/-- **L2.** From `TorusLimitPiece`, with `δ = 2 ε` and the reduction maps `ℤ^d → T_N`. -/
def RootLimitPiece : Prop :=
  WalkMassPiece → WalkTorusPiece → WalkLimit → TorusLimitPiece → RootLimit

/-! ## `eq:sus` for `|r - s| ≤ C₀ ε^2` -/

/-- `(A_h(1) - C ε^q) E R ≤ |β|` on the lattice. -/
def SusNearA : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → q ≤ h → ∀ C₀ : ℝ, 0 < C₀ →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∀ β : Site d →₀ ℕ, β ≠ 0 →
      ∀ r ∈ Set.Icc (0 : ℝ) 1, |r - sOf lam| ≤ C₀ * eps d α ^ 2 →
        ENNReal.ofReal
              (branchA (fun x : Site d => stepP α x) (sOf lam) r 1 h - C * eps d α ^ q)
            * ∫⁻ ω, (range (addInit β ω.1) ω.2 : ℝ≥0∞) ∂law d lam α r
          ≤ ENNReal.ofReal ((β.sum fun _ n => n : ℕ) : ℝ)

/-- **The limits of line 305 in order**: `TorusSus` on the tori of side `2 m + 1`, then
`LatticeBound`. Since `ε ≤ ε_N`, the window of the lattice lies in that of the torus. -/
def NearLimitPiece : Prop :=
  WalkLimit → RootLimit → ArrivalsPiece → TorusSus → LatticeBound → SusNearA

/-- **`eq:sus` on `|r - s| ≤ C₀ ε^2`.** -/
def SusNear : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → q ≤ h → ∀ C₀ : ℝ, 0 < C₀ →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∀ β : Site d →₀ ℕ, β ≠ 0 →
      ∀ r ∈ Set.Icc (0 : ℝ) 1, |r - sOf lam| ≤ C₀ * eps d α ^ 2 →
        r < rCrit d lam α h - C * eps d α ^ q →
          ENNReal.ofReal (rCrit d lam α h - C * eps d α ^ q - r)
              * ∫⁻ ω, (range (addInit β ω.1) ω.2 : ℝ≥0∞) ∂law d lam α r
            ≤ ENNReal.ofReal ((1 + C * eps d α) * ((β.sum fun _ n => n : ℕ) : ℝ))

/-- **`eq:A` at `p = 1`** (lines 126 and 305): `A_h(r_h) = 0` and `∂_r A_h = -1 + O(ε)`, so
`A_h(1) = (r_h - r) (1 + O(ε))`. -/
def NearRootPiece : Prop :=
  WalkMassPiece → DerivativePiece → CritPiece → SusNearA → SusNear

/-! ## `eq:sus` on the remaining range, and `eq:loc` -/

/-- `(s - r + s u P^{*2}(0) - C ε^3) E R ≤ |β|` for `s - 2 ε ≤ r ≤ s`. -/
def SusFarA : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∀ β : Site d →₀ ℕ, β ≠ 0 →
      ∀ r ∈ Set.Icc (0 : ℝ) 1, sOf lam - 2 * eps d α ≤ r → r ≤ sOf lam →
        ENNReal.ofReal
              (sOf lam - r + sOf lam * uOf lam * returnTwo d α - C * eps d α ^ 3)
            * ∫⁻ ω, (range (addInit β ω.1) ω.2 : ℝ≥0∞) ∂law d lam α r
          ≤ ENNReal.ofReal ((β.sum fun _ n => n : ℕ) : ℝ)

/-- **The same limits from the first release** (line 311). `u + r = 1 - (s - r)` and
`P^{*2}(0) ≤ C ε^2`, so `A_0(1)` is at least `s - r + s u P^{*2}(0) - C ε^3`. -/
def FarLimitPiece : Prop :=
  WalkMassPiece → WalkBoundPiece → WalkLimit → ArrivalsPiece → TorusSusFar → LatticeBound →
    SusFarA

/-- **`eq:sus` on `s - 2 ε ≤ r < s - C₀ ε^2`**, for a large `C₀`. -/
def SusFar : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → q ≤ h →
    ∃ C₀ C α₀ : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      ∀ β : Site d →₀ ℕ, β ≠ 0 → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        sOf lam - 2 * eps d α ≤ r → r < sOf lam - C₀ * eps d α ^ 2 →
          ENNReal.ofReal (rCrit d lam α h - C * eps d α ^ q - r)
              * ∫⁻ ω, (range (addInit β ω.1) ω.2 : ℝ≥0∞) ∂law d lam α r
            ≤ ENNReal.ofReal ((1 + C * eps d α) * ((β.sum fun _ n => n : ℕ) : ℝ))

/-- **`O(ε^3) ≤ C ε (r_h - r)` for large `C₀`** (line 311), by `SecondOrderRoot`. -/
def FarRootPiece : Prop :=
  WalkMassPiece → WalkBoundPiece → SecondOrderRoot → SusFarA → SusFar

/-- **The ranges together**: `eq:sus` for `|r - s| ≤ 2 ε`. Use `SusNear` with the larger of the
`C₀` of `SusFar` and the constant `C₂` of `r_h ≤ s + C₂ ε^2`; above `s + C₂ ε^2` there is no `r`
below `r_h`. The density is in `[0,1]` for small `α`. -/
def RangesPiece : Prop :=
  WalkMassPiece → WalkBoundPiece → SecondOrderRoot → SusNear → SusFar → SusceptibilityStatement

/-- The survival probability does not decrease with the density of sleepers. -/
def ThetaMono : Prop :=
  ∀ (d : ℕ) (lam α r r' : ℝ), 1 ≤ d → 0 < lam → α ∈ Set.Ioc (0 : ℝ) (1 / 4) → 0 ≤ r → r ≤ r' →
    r' ≤ 1 → theta d lam α r ≤ theta d lam α r'

/-- Monotonicity in the sleepers for fixed instructions (`MonotonePiece`), and a coupling of the
coins at the two densities. -/
def ThetaMonoPiece : Prop :=
  ModelFacts → ThetaMono

/-- **`eq:loc`** (lines 303 and 311). Above: `ThresholdUpper` at a large depth and `DepthEnd`.
Below: the single seed has at most the particles of `addInit` with one added particle, which may
also find a sleeper at `0`, so `eq:sus` for that configuration and monotonicity in the particles
give `θ(r) = 0` for `r ∈ [s - 2 ε, r_h - C ε^q)`, `ThetaMono` for smaller `r`, and the set in the
definition of `ρ_⋆` is nonempty by `BelowOneStatement`. The range of `r` in `eq:sus` needs
`|r_h - s| ≤ ε`, which `SecondOrderRoot` and `P^{*2}(0) ≤ C ε^2` give. -/
def LocPiece : Prop :=
  ModelFacts → WalkBoundPiece → SecondOrderRoot → ThresholdUpper → DepthEnd → ThetaMono →
    BelowOneStatement → SusceptibilityStatement → LocalizationStatement

/-! ## The scaling at `ρ_⋆` (line 313) -/

/-- **`θ(ρ_⋆ + δ) ∼ δ / s`.** `|ρ_⋆ - r_h| = O(ε^q) = o(δ)` for a large `q`, and `SurvivalLower`,
`SurvivalUpper` at a larger exponent. -/
def MeanFieldPiece : Prop :=
  WalkMassPiece → LocalizationStatement → SurvivalLower → SurvivalUpper → MeanFieldStatement

/-- **The tails at `ρ_⋆`.** `√n (ρ_⋆ - r_h) → 0` for `n ≤ ε^(-2 k)` and `q > k + 1`, so the window
at `ρ_⋆` is a window of `TailAtRoot`. -/
def TailPiece : Prop :=
  WalkMassPiece → LocalizationStatement → TailAtRoot → TailStatement

/-- **At the threshold** `√n P(J ≥ n) → (π λ)^{-1/2}`: `TailStatement` with `r = ρ_⋆`, `a = 0`,
`x = 1`. -/
def CriticalTailPiece : Prop :=
  TailStatement → CriticalTailStatement

/-- **`θ(ρ_⋆) = o(α^j)`**: `θ(ρ_⋆) ≤ θ(ρ_⋆ + ε^k)` for a large `k`, and `ε ≍ α`. That
`ρ_⋆ + ε^k ≤ 1` follows from `eq:loc` and `r_h = s + O(ε)`. -/
def CriticalSurvivalPiece : Prop :=
  WalkMassPiece → CritPiece → LocalizationStatement → ThetaMono → MeanFieldStatement →
    CriticalSurvivalStatement

/-! ## Second order and all orders at `ρ_⋆` (line 303) -/

/-- **`ρ_⋆ = s + s u P^{*2}(0) + O(ε^3)`**: `eq:loc` at `q = h = 4` and `SecondOrderRoot`. -/
def SecondOrderPiece : Prop :=
  WalkMassPiece → SecondOrderRoot → LocalizationStatement → SecondOrderStatement

/-- **All orders.** For `k < N ≤ h` the coefficient of `α^k` in the series of `r_h` does not depend
on `h`, by `DepthEnd` and `ε ≍ α`; `eq:loc` at `q = N` transfers the series to `ρ_⋆`. -/
def AllOrdersPiece : Prop :=
  WalkMassPiece → DepthEnd → RootSeries → LocalizationStatement → AllOrdersStatement

/-! ## The statements give the theorems -/

/-- `eq:sus` near `s` from the pieces (line 305). -/
theorem susNear_of_pieces (model : ModelFacts) (keep : KeepLimitPiece) (arr : ArrivalsPiece)
    (dom : TorusDominatePiece) (exh : ExhaustPiece) (wtorus : WalkTorusPiece)
    (torusLim : TorusLimitPiece) (deriv : DerivativePiece) (crit : CritPiece)
    (ident : IdentBound) (l1 : PLimitPiece) (l2 : VolumePiece)
    (l3 : BoxStepPiece) (walk : WalkLimitPiece) (rootLim : RootLimitPiece)
    (near : NearLimitPiece) (root : NearRootPiece) : SusNear := by
  have mass : WalkMassPiece := model.2.2.2.2.2.2.1
  have hw : WalkLimit := walk mass
  exact root mass deriv crit (near hw (rootLim mass wtorus hw torusLim) arr
    (l1 model keep arr ident) (l3 model exh (l2 model dom)))

/-- `eq:sus` and `eq:loc` from `eq:sus` near `s` and the pieces (lines 307-311). -/
theorem sus_and_loc_of_pieces (model : ModelFacts) (keep : KeepLimitPiece)
    (arr : ArrivalsPiece) (dom : TorusDominatePiece) (exh : ExhaustPiece)
    (wbound : WalkBoundPiece) (first : FirstReleaseEnd)
    (upper : ThresholdUpper) (depth : DepthEnd) (second : SecondOrderRoot)
    (below : BelowOneStatement) (near : SusNear) (l1 : PLimitFarPiece) (l2 : VolumePiece)
    (l3 : BoxStepPiece) (walk : WalkLimitPiece) (far : FarLimitPiece) (farRoot : FarRootPiece)
    (ranges : RangesPiece) (mono : ThetaMonoPiece) (loc : LocPiece) :
    SusceptibilityStatement ∧ LocalizationStatement := by
  have mass : WalkMassPiece := model.2.2.2.2.2.2.1
  have farA : SusFarA := far mass wbound (walk mass) arr (l1 model keep arr first)
    (l3 model exh (l2 model dom))
  have sus : SusceptibilityStatement :=
    ranges mass wbound second near (farRoot mass wbound second farA)
  exact ⟨sus, loc model wbound second upper depth (mono model) below sus⟩

/-- The second theorem from `eq:loc` and the end statements at `r_h` (line 313). -/
theorem scale_of_pieces (model : ModelFacts) (crit : CritPiece) (loc : LocalizationStatement)
    (lower : SurvivalLower) (upper : SurvivalUpper) (tailRoot : TailAtRoot)
    (mono : ThetaMonoPiece) (meanField : MeanFieldPiece) (tail : TailPiece)
    (critTail : CriticalTailPiece) (critSurv : CriticalSurvivalPiece) : ScaleStatement := by
  have mass : WalkMassPiece := model.2.2.2.2.2.2.1
  have mf : MeanFieldStatement := meanField mass loc lower upper
  have tl : TailStatement := tail mass loc tailRoot
  exact ⟨mf, tl, critTail tl, critSurv mass crit loc (mono model) mf⟩


/-- The pieces give `LimitsEnd`. -/
theorem limitsEnd_of_pieces (arr : ArrivalsPiece) (l1 : PLimitPiece) (l1far : PLimitFarPiece)
    (l2 : VolumePiece) (l3 : BoxStepPiece) (walk : WalkLimitPiece) (rootLim : RootLimitPiece)
    (near : NearLimitPiece) (root : NearRootPiece) (far : FarLimitPiece)
    (farRoot : FarRootPiece) (ranges : RangesPiece) (mono : ThetaMonoPiece) (loc : LocPiece) :
    LimitsEnd := by
  intro ⟨model, dom, keep, exh, wtorus, wbound⟩
    ⟨_, _, ⟨_, deriv, _, _, torusLim, crit⟩, _, _, _, _, upper⟩ first ident below
  have depth : DepthEnd := ident.2.2
  have second : SecondOrderRoot := fun d hd lam hlam h hh =>
    ident.2.1 d hd lam hlam 4 h le_rfl hh
  exact sus_and_loc_of_pieces model keep arr dom exh wbound first upper depth second below
    (susNear_of_pieces model keep arr dom exh wtorus torusLim deriv crit ident l1 l2 l3 walk
      rootLim near root)
    l1far l2 l3 walk far farRoot ranges mono loc

/-- The pieces give `TransferEnd`. -/
theorem transferEnd_of_pieces (second : SecondOrderPiece) (orders : AllOrdersPiece)
    (mono : ThetaMonoPiece) (meanField : MeanFieldPiece) (tail : TailPiece)
    (critTail : CriticalTailPiece) (critSurv : CriticalSurvivalPiece) : TransferEnd := by
  intro ⟨model, _⟩ ⟨_, _, ⟨_, _, _, _, _, crit⟩, series, tailRoot, lower, upper, _⟩
    ident loc
  have mass : WalkMassPiece := model.2.2.2.2.2.2.1
  have depth : DepthEnd := ident.2.2
  have secondRoot : SecondOrderRoot := fun d hd lam hlam h hh =>
    ident.2.1 d hd lam hlam 4 h le_rfl hh
  exact ⟨second mass secondRoot loc, orders mass depth series loc,
    scale_of_pieces model crit loc lower upper tailRoot mono meanField tail critTail critSurv⟩

end StageB
end ArwLongrange
