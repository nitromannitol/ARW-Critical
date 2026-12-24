/-
Lengths with positive response fluctuations (section 7, lines 1143 to 1283). Definitions and
statements.

What the section gives is `RunningMaxima.NeedUnits` (`RunningMaxima/Statements.lean`): every limit
family at record scales has a unit function `q`, with the structure of section 6 in the units `q`,
`q <= sqrt`, the two ratio bounds with `b = 9/20`, `B = 11/20`, and part 2 of `lengths:th:freq`.
A declaration ending in `Piece` is an implication from named statements.
-/

import PairedD1.Paths.Statements
import PairedD1.RunningMaxima.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Lengths

/-- A property of every limit family at record scales, with its scales and subsequence. -/
def ForRec (𝓜 : Set Model) (X : (lam : Model) → (S : Scales) → (φ : ℕ → ℕ) → (Ω : Type) → [MeasurableSpace Ω] →
    Measure Ω → (ℚ → ℚ → ℝ → ℝ → Ω → ℝ) → (ℚ → ℚ → ℝ → ℝ → Ω → ℝ) →
    (ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ) → Prop) : Prop :=
  ∀ (lam : Model) (ε : ℕ → ℝ) (S : Scales), RecordScales 𝓜 lam ε S → ∀ φ : ℕ → ℕ, StrictMono φ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ),
      IsLimitFamily P F G R lam 1 Real.sqrt S φ → X lam S φ Ω P F G R

/-! ### The functions `dsize` and `q` (lines 1145 to 1153) -/

/-- `P (s, r)` with `b = 9/20`, `B = 11/20`. -/
noncomputable def Pfun (s r : ℝ) : ℝ := min ((s / r) ^ (9 / 20 : ℝ)) ((s / r) ^ (11 / 20 : ℝ))

/-- `q s = sup_{r > 0} P (s, r) dsize r`. The set is bounded when `dsize r <= sqrt r`. -/
noncomputable def qOf (dz : ℝ → ℝ) (s : ℝ) : ℝ := sSup ((fun r => Pfun s r * dz r) '' Ioi 0)

/-- `dsize`: the limit of the largest norm `d_m` in record units, at all real lengths
(lines 1196 to 1198), with its values at rational lengths in the limit family. -/
structure IsDsize {Ω : Type} [MeasurableSpace Ω] (lam : Model) (S : Scales) (φ : ℕ → ℕ)
    (P : Measure Ω) (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (dz : ℝ → ℝ) : Prop where
  cont : ContinuousOn dz (Ioi 0)
  nonneg : ∀ s : ℝ, 0 < s → 0 ≤ dz s
  one : dz 1 = 1
  le_sqrt : ∀ s : ℝ, 0 < s → dz s ≤ Real.sqrt s
  conv : ∀ (m : ℕ → ℕ) (l : ℝ), 0 < l →
    Tendsto (fun j => (m j : ℝ) / S.n (φ j)) atTop (𝓝 l) →
    Tendsto (fun j => dNorm lam (m j) / S.unit (φ j)) atTop (𝓝 (dz l))
  rat : ∀ l : ℚ, 0 < l → dz l = normExp P fun ω => bigger (F 0 l 0 0 ω, G 0 l 0 0 ω)

/-- `lengths:le:time` and the paragraph after it: `dsize` exists for every record limit family
(no further subsequence is needed). -/
def DsizeStmt (𝓜 : Set Model) : Prop :=
  ForRec 𝓜 fun lam S φ _ _ P F G _ => ∃ dz : ℝ → ℝ, IsDsize lam S φ P F G dz

def DsizePiece (𝓜 : Set Model) : Prop :=
  RecordsScaleHyp 𝓜 → RecordsRate 𝓜 → StretchStmt 𝓜 → OscStmt 𝓜 → UniformMoment 𝓜 → MapFamilyOfLimit →
    LineShiftStmt 𝓜 → DsizeStmt 𝓜

/-- What `q` has, lines 1163 to 1166 and 1203 to 1207; `attain` is the maximiser of line 1274. -/
structure UnitFn (dz q : ℝ → ℝ) : Prop where
  one : q 1 = 1
  pos : ∀ s : ℝ, 0 < s → 0 < q s
  dz_le : ∀ s : ℝ, 0 < s → dz s ≤ q s
  le_sqrt : ∀ s : ℝ, 0 < s → q s ≤ Real.sqrt s
  ratio : ∀ s t : ℝ, 0 < s → s ≤ t →
    (s / t) ^ (11 / 20 : ℝ) ≤ q s / q t ∧ q s / q t ≤ (s / t) ^ (9 / 20 : ℝ)
  cont : ContinuousOn q (Ioi 0)
  attain : ∀ s : ℝ, 0 < s → ∃ r : ℝ, 0 < r ∧ dz r = q r ∧ q s = Pfun s r * q r

/-- Analysis only. -/
def UnitFunStmt : Prop :=
  ∀ dz : ℝ → ℝ, ContinuousOn dz (Ioi 0) → (∀ s : ℝ, 0 < s → 0 ≤ dz s) → dz 1 = 1 →
    (∀ s : ℝ, 0 < s → dz s ≤ Real.sqrt s) → UnitFn dz (qOf dz)

/-! ### The new scales (lines 1199 to 1207) -/

/-- `Q*_m` of line 1201, at level `j`. -/
noncomputable def qStar (lam : Model) (S : Scales) (j m : ℕ) : ℝ :=
  max (Real.sqrt (S.Q j 1) * (m : ℝ) ^ (9 / 20 : ℝ))
    (sSup ((fun k : ℕ => Pfun m k * dNorm lam k) '' Ici 1))

/-- The scales `Q*` along `φ`, with the record lengths and phases. -/
noncomputable def newScales (lam : Model) (S : Scales) (φ : ℕ → ℕ) : Scales :=
  ⟨fun j => S.n (φ j), fun j m => qStar lam S (φ j) m, fun j => S.θ (φ j)⟩

/-- Lines 1199 to 1207. The first `j₀` levels are dropped: there the record exponents may lie
outside `[9/20, 11/20]`, and the supremum in `Q*` need not be finite. -/
def NewScalesStmt (𝓜 : Set Model) : Prop :=
  ForRec 𝓜 fun lam S φ _ _ P F G _ => ∀ dz : ℝ → ℝ, IsDsize lam S φ P F G dz →
    ∃ j₀ : ℕ, (∀ j, (newScales lam S fun i => φ (i + j₀)).unit j = S.unit (φ (j + j₀))) ∧
      ScaleHyp 𝓜 lam (9 / 20) (11 / 20) 1 (qOf dz) (newScales lam S fun i => φ (i + j₀))

def NewScalesPiece (𝓜 : Set Model) : Prop := RecordsScaleHyp 𝓜 → UnitFunStmt → LineShiftStmt 𝓜 → NewScalesStmt 𝓜

/-! ### Step 1: the estimates in the new units (lines 1208 to 1215) -/

/-- Two limit families of the same discrete maps have the same laws. -/
def SameLawStmt : Prop :=
  ∀ (lam : Model) (κ κ' : ℝ) (q q' : ℝ → ℝ) (S S' : Scales) (φ φ' σ : ℕ → ℕ), StrictMono σ →
    (∀ j, S'.n (φ' j) = S.n (φ (σ j))) → (∀ j, S'.unit (φ' j) = S.unit (φ (σ j))) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ),
      IsLimitFamily P F G R lam κ q S φ →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (F' G' : ℚ → ℚ → ℝ → ℝ → Ω' → ℝ) (R' : ℚ → ℚ → ℚ → ℝ → ℝ → Ω' → ℝ),
      IsLimitFamily P' F' G' R' lam κ' q' S' φ' →
    ∀ x y : ℚ, x < y → P.map (dataOf F G x y) = P'.map (dataOf F' G' x y)

def SameLawPiece : Prop := MapFamilyOfLimit → DataStmt → SameLawStmt

/-- The record family is itself a limit family for the new scales, in the units `q`. -/
def UpgradeStmt (𝓜 : Set Model) : Prop :=
  ForRec 𝓜 fun lam S φ _ _ P F G R => ∀ dz : ℝ → ℝ, IsDsize lam S φ P F G dz →
    ∀ σ : ℕ → ℕ, StrictMono σ →
      (∀ j, (newScales lam S fun i => φ (σ i)).unit j = S.unit (φ (σ j))) →
      ScaleHyp 𝓜 lam (9 / 20) (11 / 20) 1 (qOf dz) (newScales lam S fun j => φ (σ j)) →
      IsLimitFamily P F G R lam 1 (qOf dz) (newScales lam S fun j => φ (σ j)) id

/-- `LimitFamily` on the new scales, and the two moment fields carried over by equality of
laws. -/
def UpgradePiece (𝓜 : Set Model) : Prop :=
  LimitFamily 𝓜 → MapFamilyOfLimit → DataStmt → SameLawStmt → UpgradeStmt 𝓜

/-! ### `lengths:le:nonzero` (lines 1220 to 1236) -/

/-- The maps in the units of the length `s`, with `u = q s`: space in units `s`, inputs in units
`s u`, responses in units `u`. -/
noncomputable def rescale {Ω : Type} (F : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (s : ℚ) (u : ℝ) :
    ℚ → ℚ → ℝ → ℝ → Ω → ℝ :=
  fun x y a c ω => F (s * x) (s * y) (s * u * a) (s * u * c) ω / u

/-- Lines 1222 to 1232: along a subsequence of contact lengths the rescaled maps converge to a
family with the path property. From `LimitFamily` on diagonal scales. -/
def RescaleLimitStmt (𝓜 : Set Model) : Prop :=
  ForRec 𝓜 fun lam S φ _Ω _ P F G _ => ∀ dz : ℝ → ℝ, IsDsize lam S φ P F G dz →
    ∀ s : ℕ → ℚ, (∀ j, 0 < s j) → (∀ j, qOf dz (s j) / 2 ≤ dz (s j)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (q₀ : ℝ → ℝ) (κ : ℝ) (Ω' : Type) (_ : MeasurableSpace Ω')
      (P' : Measure Ω'), IsProbabilityMeasure P' ∧ ∃ (F' G' : ℚ → ℚ → ℝ → ℝ → Ω' → ℝ),
      RowPaths P' F' G' q₀ κ ∧ 1 / 2 ≤ κ ∧ (∀ r : ℝ, 1 ≤ r → q₀ r ≤ r ^ (11 / 20 : ℝ)) ∧
      (∀ l : ℚ, 0 < l →
        Tendsto (fun j => qOf dz (s (ψ j) * l) / qOf dz (s (ψ j))) atTop (𝓝 (q₀ l))) ∧
      ∀ (k : ℕ) (e : Fin k → Eval) (f : BoundedContinuousFunction (Fin k → ℝ × ℝ) ℝ),
        Tendsto (fun j => ∫ ω, f (fun i => val (rescale F (s (ψ j)) (qOf dz (s (ψ j))))
            (rescale G (s (ψ j)) (qOf dz (s (ψ j)))) (e i) ω) ∂P) atTop
          (𝓝 (∫ ω, f (fun i => val F' G' (e i) ω) ∂P'))

def RescaleLimitPiece (𝓜 : Set Model) : Prop :=
  LimitFamily 𝓜 → MapFamilyOfLimit → OscStmt 𝓜 → StretchStmt 𝓜 → UniformMoment 𝓜 → Paths.PathsStmt 𝓜 →
    UnitFunStmt → NewScalesStmt 𝓜 → LineShiftStmt 𝓜 →
    RescaleLimitStmt 𝓜

/-- One of the two responses at zero on `(0, r]` has variance at least `c q r ^ 2`. -/
def VarAt {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ)
    (q : ℝ → ℝ) (c : ℝ) (r : ℚ) : Prop :=
  c * q r ^ 2 ≤ variance (F 0 r 0 0) P ∨ c * q r ^ 2 ≤ variance (G 0 r 0 0) P

/-- `lengths:le:nonzero`, both parts. -/
def NonzeroStmt (𝓜 : Set Model) : Prop :=
  ForRec 𝓜 fun lam S φ _ _ P F G _ => ∀ dz : ℝ → ℝ, IsDsize lam S φ P F G dz →
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ s : ℚ, 0 < s → qOf dz s / 2 ≤ dz s →
      (∃ (r : ℚ) (u v : ℝ), (s : ℝ) / C ≤ r ∧ (r : ℝ) ≤ C * s ∧ c ≤ u + v ∧ |u| + |v| ≤ C ∧
        Paths.Pulse P F G r (u * qOf dz r) (v * qOf dz r) c) ∧
      ∃ r : ℚ, (s : ℝ) / C ≤ r ∧ (r : ℝ) ≤ C * s ∧ VarAt P F G (qOf dz) c r

/-- Lines 1224 to 1236: compactness, `paths:th:positive` in the limit, and transfer back. -/
def NonzeroPiece (𝓜 : Set Model) : Prop :=
  RescaleLimitStmt 𝓜 → UpgradeStmt 𝓜 → NewScalesStmt 𝓜 → Paths.PositiveStmt → NonzeroStmt 𝓜

/-! ### `lengths:le:descent` (lines 1238 to 1265) -/

/-- `lengths:eq:split`: from a length with a fluctuating response to its `K` parts. -/
def SplitStmt (𝓜 : Set Model) : Prop :=
  ForRec 𝓜 fun lam S φ _ _ P F G _ => ∀ dz : ℝ → ℝ, IsDsize lam S φ P F G dz →
    ∀ c₀ : ℝ, 0 < c₀ → ∃ c : ℝ, 0 < c ∧ ∀ l : ℚ, 0 < l → VarAt P F G (qOf dz) c₀ l →
      ∀ K : ℕ, 2 ≤ K →
        c * qOf dz l / (Real.sqrt K * Real.log (2 + K)) ≤ qOf dz (l / K : ℚ)

/-- The conditional variance calculation of section 5 with the scales `Q*` (lines 1248 to
1262). The tests at the cuts (lines 854 to 862) take the last three premises of the first
line. -/
def SplitPiece (𝓜 : Set Model) : Prop :=
  NewScalesStmt 𝓜 → UpgradeStmt 𝓜 → GoodAE 𝓜 → MonoInputs → Restriction →
    VarBound 𝓜 → BoxBound 𝓜 → IncreaseStmt 𝓜 → OscStmt 𝓜 → LineShiftStmt 𝓜 → UniformMoment 𝓜 → SplitStmt 𝓜

/-- The conclusion of `lengths:le:descent`. -/
def Descent (dz q : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s → dz s = q s → ∀ r : ℝ, 0 < r → r ≤ s →
    c * q s * Real.sqrt (r / s) / Real.log (2 + s / r) ≤ q r

def DescentStmt (𝓜 : Set Model) : Prop :=
  ForRec 𝓜 fun lam S φ _ _ P F G _ => ∀ dz : ℝ → ℝ, IsDsize lam S φ P F G dz →
    Descent dz (qOf dz)

/-- Lines 1264 to 1265: a rational length near the contact and the ratio bounds. -/
def DescentPiece (𝓜 : Set Model) : Prop := UnitFunStmt → NonzeroStmt 𝓜 → SplitStmt 𝓜 → DescentStmt 𝓜

/-! ### Frequency (lines 1267 to 1283) -/

/-- Analysis only: at least `J / 2 - 2` dyadic ranges up to `J` contain a contact length. -/
def FreqStmt : Prop :=
  ∀ dz q : ℝ → ℝ, UnitFn dz q → Descent dz q →
    ∃ C : ℝ, 1 ≤ C ∧ ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∃ K : Finset ℕ, K ⊆ Finset.Icc 1 J ∧ (J : ℝ) / 2 - 2 ≤ K.card ∧
        ∀ j ∈ K, ∃ s : ℝ, 0 < s ∧ dz s = q s ∧ (2 : ℝ) ^ (-(j : ℤ)) / C ≤ s ∧
          s ≤ C * (2 : ℝ) ^ (-(j : ℤ))

/-- Part 2 of `lengths:th:freq`, as `RunningMaxima.Units` has it. -/
def PulsesOf {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ)
    (q : ℝ → ℝ) : Prop :=
  ∃ Lc p₀ η : ℝ, 1 < Lc ∧ 0 < p₀ ∧ 0 < η ∧ ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
    ∃ K : Finset ℕ, K ⊆ Finset.Icc 1 J ∧ (J : ℝ) / 2 - 2 ≤ K.card ∧
      ∀ j ∈ K, ∃ (s : ℚ) (u v : ℝ), 0 < s ∧ (2 : ℝ) ^ (-(j : ℤ)) / Lc ≤ s ∧
        (s : ℝ) ≤ Lc * (2 : ℝ) ^ (-(j : ℤ)) ∧ η ≤ u + v ∧ |u| + |v| ≤ Lc ∧
        Paths.Pulse P F G s (u * q s) (v * q s) p₀

def PulsesStmt (𝓜 : Set Model) : Prop :=
  ForRec 𝓜 fun lam S φ _ _ P F G _ => ∀ dz : ℝ → ℝ, IsDsize lam S φ P F G dz →
    PulsesOf P F G (qOf dz)

def PulsesPiece (𝓜 : Set Model) : Prop :=
  UnitFunStmt → NonzeroStmt 𝓜 → DescentStmt 𝓜 → FreqStmt → PulsesStmt 𝓜

end ArwHyper.Lengths
