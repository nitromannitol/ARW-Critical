/-
Interpolating paths and separation of input ranges (section 6, lines 962 to 1141). Definitions and
statements.

What the section gives is stated in `LimitFamily/Family.lean` (`RowFamily`, `Paths.ReflectStmt`,
`Paths.HighStmt`, `Paths.PositiveStmt`) and `LimitFamily/LocalStatements.lean` (`Paths.LocalStmt`,
`Paths.GapCoupling`, `Paths.LimitCoupling`). A declaration ending in `Piece` is an implication from
named statements.
-/

import PairedD1.LimitFamily.LocalStatements
import PairedD1.LimitFamily.Family
import PairedD1.Balanced.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

/-- A property of every limit family of every scales with `ScaleHyp`. -/
def ForLimits (𝓜 : Set Model) (X : (b B κ : ℝ) → (q : ℝ → ℝ) → (Ω : Type) → [MeasurableSpace Ω] → Measure Ω →
    (ℚ → ℚ → ℝ → ℝ → Ω → ℝ) → (ℚ → ℚ → ℝ → ℝ → Ω → ℝ) →
    (ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ) → Prop) : Prop :=
  ∀ (lam : Model) (b B κ : ℝ) (q : ℝ → ℝ) (S : Scales), ScaleHyp 𝓜 lam b B κ q S →
    ∀ φ : ℕ → ℕ, StrictMono φ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ),
      IsLimitFamily P F G R lam κ q S φ → X b B κ q Ω P F G R

/-! ### The unit function and the fields that pass directly -/

/-- The unit function of the limit: `q 1 = 1` and the two ratio bounds of lines 882 to 884 (the
constants are those of the scales). -/
def QStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B κ : ℝ) (q : ℝ → ℝ) (S : Scales), ScaleHyp 𝓜 lam b B κ q S →
    q 1 = 1 ∧ ∀ r s : ℝ, 0 < r → r ≤ s →
      0 < q r ∧ (r / s) ^ B ≤ q r / q s ∧ q r / q s ≤ (r / s) ^ b

/-- The fields of `RowBase` (lines 878 to 958, read for section 6). -/
def BasePiece (𝓜 : Set Model) : Prop :=
  MapFamilyOfLimit → QStmt 𝓜 → ForLimits 𝓜 fun _ _ κ q _ _ P F G _ => RowBase P F G q κ

/-! ### `paths:eq:tail` (lines 969 to 977) -/

/-- Covering by boxes of radius `(y - x) q (y - x)`, with the confidence raised by the
logarithm of the lattice index. -/
def TailPiece : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (κ : ℝ),
    RowBase P F G q κ → TailBound P F G q

/-! ### `paths:pr:path` (lines 978 to 1012) -/

/-- `paths:eq:path` at one interval `(s, t]`, with end inputs `α`, `β` and the values `u`, `v` in
place of `p' s`, `p' t`. -/
structure PathIneq {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (ω : Ω) (s t : ℚ)
    (α β u v : ℝ) : Prop where
  lowF : -F s t α β ω ≤ u
  highF : ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝[Ioi α ×ˢ Ioi β] (α, β), F s t w.1 w.2 ω ≤ -u + ε
  lowG : ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝[Ioi α ×ˢ Ioi β] (α, β), G s t w.1 w.2 ω ≤ v + ε
  highG : v ≤ G s t α β ω

section CutData

variable {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ)

/-- The value of the path at the rational point `w` of `[x, y]`: the limit cut input. -/
def cutIn (x y : ℚ) (a c : ℝ) (w : ℚ) (ω : Ω) : ℝ :=
  if w ≤ x then a else if y ≤ w then c else R x w y a c ω

/-- The value of the derivative at the rational point `w` of `[x, y]`: the right response of the
portion up to the cut (lines 990 to 992). -/
noncomputable def cutVal (x y : ℚ) (a c : ℝ) (w : ℚ) (ω : Ω) : ℝ :=
  if w ≤ x then -F x y a c ω
  else if y ≤ w then G x y a c ω else G x w a (cutIn R x y a c w ω) ω

end CutData

/-- Lines 989 to 996: `paths:eq:path` at all rational subintervals, at the cut data of rational
inputs. From `cutConv` and `discRise` in the joint realisation of the discrete systems, and the
restriction of the discrete solution to every subinterval (lines 989 to 993). -/
def CutValuesStmt (𝓜 : Set Model) : Prop :=
  GoodAE 𝓜 → MeasOut → Restriction → ForLimits 𝓜 fun _ _ _ _ _ _ P F G R => ∀ᵐ ω ∂P, ∀ (x y a c : ℚ), x < y →
    ∀ s t : ℚ, x ≤ s → s < t → t ≤ y →
      PathIneq F G ω s t (cutIn R x y a c s ω) (cutIn R x y a c t ω)
        (cutVal F G R x y a c s ω) (cutVal F G R x y a c t ω)

/-- The `i`-th dyadic point of level `j` in `[x, y]`. -/
noncomputable def dy (x y : ℝ) (j i : ℕ) : ℝ := x + (y - x) * i / 2 ^ j

/-- The analytic step of lines 998 to 1006: values `z` and slopes `v` that agree with the slopes
of the dyadic cells up to a summable error come from one `C¹` function. -/
def DyadicStmt : Prop :=
  ∀ (x y : ℝ), x < y → ∀ (z v : ℝ → ℝ) (η : ℕ → ℝ), (∀ j, 0 ≤ η j) → Summable η →
    (∀ j i : ℕ, i < 2 ^ j →
      |v (dy x y j i) - (z (dy x y j (i + 1)) - z (dy x y j i)) / ((y - x) / 2 ^ j)| ≤ η j ∧
      |v (dy x y j (i + 1))
        - (z (dy x y j (i + 1)) - z (dy x y j i)) / ((y - x) / 2 ^ j)| ≤ η j) →
    ∃ p p' : ℝ → ℝ, (∀ s ∈ Icc x y, HasDerivWithinAt p (p' s) (Icc x y) s) ∧
      ContinuousOn p' (Icc x y) ∧
      (∀ j i : ℕ, i ≤ 2 ^ j → p (dy x y j i) = z (dy x y j i) ∧ p' (dy x y j i) = v (dy x y j i)) ∧
      ∀ j : ℕ, ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, |s - t| ≤ (y - x) / 2 ^ j →
        |p' s - p' t| ≤ 8 * ∑' k, η (j + k)

/-- Paths at all rational inputs, with constants that are uniform over compact sets of inputs. -/
def RatPaths {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ)
    (q : ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ (x y : ℚ), x < y → ∀ M : ℝ, ∃ (p p' : ℚ → ℚ → ℝ → ℝ) (K : ℝ),
    (∀ a c : ℚ, |(a : ℝ)| ≤ M → |(c : ℝ)| ≤ M →
      IsPath F G ω x y a c (p a c) (p' a c) ∧ ∀ u ∈ Icc (x : ℝ) y, |p' a c u| ≤ K) ∧
    ∀ β e : ℝ≥0, β < e → (∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → q r ≤ C * r ^ (e : ℝ)) →
      ∃ C : ℝ≥0, ∀ a c : ℚ, |(a : ℝ)| ≤ M → |(c : ℝ)| ≤ M →
        HolderOnWith C β (p' a c) (Icc (x : ℝ) y)

/-- Lines 998 to 1008: tails on all dyadic cells at once, the dyadic step, and the agreement at
the other rational points. -/
def RatPathsPiece : Prop :=
  DyadicStmt → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (κ : ℝ),
    RowBase P F G q κ → TailBound P F G q →
    (∀ᵐ ω ∂P, ∀ (x y a c : ℚ), x < y → ∀ s t : ℚ, x ≤ s → s < t → t ≤ y →
      PathIneq F G ω s t (cutIn R x y a c s ω) (cutIn R x y a c t ω)
        (cutVal F G R x y a c s ω) (cutVal F G R x y a c t ω)) →
    RatPaths P F G q

/-- Lines 1010 to 1012: real inputs from rational ones strictly below, by compactness in `C¹`. -/
def PathExtendPiece : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (κ : ℝ),
    RowBase P F G q κ → RatPaths P F G q → PathProp P F G q

/-! ### `paths:le:glue` (lines 1014 to 1028) -/

/-- The concatenation is a discrete supersolution, for rational inputs; then from strictly
below. -/
def GlueUpPiece (𝓜 : Set Model) : Prop :=
  GoodAE 𝓜 → MeasOut → GlueLe → ForLimits 𝓜 fun _ _ _ _ _ _ P F G _ => GlueProp P F G

/-! ### `paths:eq:local` (lines 1053 to 1083) -/

/-- The intervals of the bisection of `(0, n]`: `InTree n lev u m` says that `(u, u + m]` occurs
at the level `lev`. -/
inductive InTree (n : ℕ) : ℕ → ℕ → ℕ → Prop
  | root : InTree n 0 0 n
  | left {lev u m : ℕ} : InTree n lev u m → 2 ≤ m → InTree n (lev + 1) u (m / 2)
  | right {lev u m : ℕ} : InTree n lev u m → 2 ≤ m → InTree n (lev + 1) (u + m / 2) (m - m / 2)

/-- `paths:eq:macro`, line 1055: all intervals of the bisection with `m >= n ^ (4/5)`, at all
inputs of size at most `H D_n`. -/
def MacroStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B κ : ℝ) (q : ℝ → ℝ) (S : Scales), ScaleHyp 𝓜 lam b B κ q S → RateHyp S → B < 2 / 3 →
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℝ), 0 < l → ∀ n' : ℕ → ℕ,
      Tendsto (fun j => (n' j : ℝ) / S.n j) atTop (𝓝 l) → ∀ H t : ℝ, 1 ≤ H → 1 ≤ t →
      ∀ θ : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        lawLeft lam {ω | ∃ lev u m : ℕ, InTree (n' j) lev u m ∧
          (n' j : ℝ) ^ (4 / 5 : ℝ) ≤ m ∧ ∃ a c : ℤ,
          |(a : ℝ)| ≤ H * bigD (S.Q j) (n' j) ∧ |(c : ℝ)| ≤ H * bigD (S.Q j) (n' j) ∧
          C * S.Q j m * (t + lev + Real.log (2 + H)) < resAt lam (θ j) ω u m a c}
          ≤ ENNReal.ofReal (C * Real.exp (-t) + ε)

/-- `paths:eq:micro`, lines 1064 to 1070, for one interval and one input pair, before the union
bound. -/
def MicroStmt (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ (θ : ℝ) (u a c : ℤ) (t : ℝ), 1 ≤ t →
    lawLeft lam {ω | C * ((m : ℝ) ^ (3 / 5 : ℝ) * t
        + Real.sqrt (t * (|(a : ℝ)| + |(c : ℝ)|) / (m + 1)) + t) < resAt lam θ ω u m a c}
      ≤ ENNReal.ofReal (C * (m + 1) * Real.exp (-t))

/-- Step 1 for the long intervals: boxes of radius `D_m` and a change of origin at each centre. -/
def MacroPiece (𝓜 : Set Model) : Prop := BoxBound 𝓜 → ChangeOrigins 𝓜 → LineShiftStmt 𝓜 → MacroStmt 𝓜

/-- Step 1 for the short intervals: the tree law, walk shifts for the inputs, and the factor
`m + 1` back to `P^L`. -/
def MicroPiece (𝓜 : Set Model) : Prop :=
  TreeProb 𝓜 → WalkPreserve 𝓜 → WalkAdd 𝓜 → WalkChange 𝓜 → WalkBernstein 𝓜 → NeedSourceChange 𝓜 →
    ZeroExit 𝓜 → LineShiftStmt 𝓜 → MicroStmt 𝓜

/-- Step 2: bracketing at all cuts, by induction from the root. -/
def BisectPiece (𝓜 : Set Model) : Prop :=
  MacroStmt 𝓜 → MicroStmt 𝓜 → Restriction → GoodAE 𝓜 → MonoInputs → LocalStmt 𝓜

/-! ### `paths:th:sep` (lines 1085 to 1098) -/

/-- The coupling of the maps, for every limit family of scales with the rate. -/
def SepLimit (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B κ : ℝ) (q : ℝ → ℝ) (S : Scales), ScaleHyp 𝓜 lam b B κ q S → RateHyp S → B < 2 / 3 →
    ∀ φ : ℕ → ℕ, StrictMono φ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ),
      IsLimitFamily P F G R lam κ q S φ → SepProp P F G q

def GapCouplingPiece (𝓜 : Set Model) : Prop := GapCoupling 𝓜

/-- Lines 1093 to 1098: joint subsequential limit at countably many inputs, the oscillation bound
at the translated inputs, and the extension from strictly below. -/
def LimitCouplingPiece (𝓜 : Set Model) : Prop := OscStmt 𝓜 → MapFamilyOfLimit → DataStmt → LimitCoupling 𝓜

/-- Lines 1085 to 1096: the changes of origin, the shared gap lists with radii `w_j D / 2`, and
`paths:eq:local` in each shifted environment. -/
def SepPiece (𝓜 : Set Model) : Prop :=
  LocalStmt 𝓜 → GapCoupling 𝓜 → LimitCoupling 𝓜 → ShiftId → ShiftLaw 𝓜 → ShiftTail 𝓜 → GoodAE 𝓜 → QStmt 𝓜 →
    SepLimit 𝓜

/-! ### `paths:th:positive` (lines 1102 to 1127) -/

section Positive

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ)

/-- No length carries a pulse with `u + v > 0`. -/
def NoPulse : Prop :=
  ∀ (l : ℚ) (u v p₀ : ℝ), 0 < l → 0 < u + v → 0 < p₀ → ¬ Pulse P F G l u v p₀

/-- The mass `M = U + V = F + G` is nowhere positive. -/
def MassNonpos : Prop :=
  ∀ᵐ ω ∂P, ∀ x y : ℚ, x < y → ∀ a c : ℝ, F x y a c ω + G x y a c ω ≤ 0

/-- `paths:eq:loss`, line 1112, at intervals of length `l`. -/
def Loss (l : ℚ) (η τ p₀ : ℝ) : Prop :=
  ∀ (x : ℚ) (a c : ℝ), ENNReal.ofReal p₀ ≤ P {ω | ∀ a' c' : ℝ, |a' - a| ≤ η → |c' - c| ≤ η →
    F x (x + l) a' c' ω + G x (x + l) a' c' ω ≤ -τ}

end Positive

/-- Lines 1104 to 1114: without a pulse the mass is nonpositive, and it is not zero because the
family is not deterministic. -/
def LossStmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (κ : ℝ), RowPaths P F G q κ → 0 < κ →
    NoPulse P F G → MassNonpos P F G ∧
      ∃ (l : ℚ) (η τ p₀ : ℝ), 0 < l ∧ 0 < η ∧ 0 < τ ∧ 0 < p₀ ∧ Loss P F G l η τ p₀

/-- Lines 1117 to 1124: the values at the cut points `l i` of the concave paths with slope at most
`K ^ (2/3)` have a deterministic net of size `exp (o(K))`. -/
def NetStmt : Prop :=
  ∀ l η δ : ℝ, 0 < l → 0 < η → 0 < δ → ∀ᶠ K : ℕ in atTop,
    ∃ N : Finset (Fin (K + 1) → ℝ), (N.card : ℝ) ≤ Real.exp (δ * K) ∧
      ∀ p p' : ℝ → ℝ, (∀ s ∈ Icc 0 (l * K), HasDerivWithinAt p (p' s) (Icc 0 (l * K)) s) →
        AntitoneOn p' (Icc 0 (l * K)) → (∀ s ∈ Icc 0 (l * K), |p' s| ≤ (K : ℝ) ^ (2 / 3 : ℝ)) →
        p 0 = 0 → ∃ z ∈ N, ∀ i : Fin (K + 1), |p (l * (i : ℕ)) - z i| ≤ η

/-- Lines 1108 to 1127: the external responses are at most `K ^ (2/3)`, the binomial bound over
the net, and the contradiction with the total decrease of the slope. -/
def PositivePiece : Prop := LossStmt → NetStmt → PositiveStmt

/-! ### What section 6 gives -/

/-- Paths and gluing need no rate: the second use of the limit family (line 1232) takes only
this. -/
def PathsStmt (𝓜 : Set Model) : Prop := ForLimits 𝓜 fun _ _ κ q _ _ P F G _ => RowPaths P F G q κ

/-- The whole structure, for scales with the rate and upper exponent below `2/3`. -/
def FamilyStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (b B κ : ℝ) (q : ℝ → ℝ) (S : Scales), ScaleHyp 𝓜 lam b B κ q S → RateHyp S → B < 2 / 3 →
    ∀ φ : ℕ → ℕ, StrictMono φ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ),
      IsLimitFamily P F G R lam κ q S φ → RowFamily P F G q κ

end ArwHyper.Paths
