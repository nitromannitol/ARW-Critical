/-
Variance reduction and the headline (section 9, lines 1553 to 1808), with what it takes from the
other sections. Definitions and statements.

The input is `RowFamily` (section 6) at response unit `Real.sqrt`. The steps are stated for the
laws `μ l` of the map of an interval of length `l`: independent samples are then points of a
product, and expectations over unrevealed parts are integrals. The reflected family is a second
family.

The number of intervals is `K = k ^ 4`. The source takes any large `K`; fourth powers make the grid
spacing `K ^ (-1/2)` and the margin `K ^ (-3/4)` rational and suffice for the contradiction.
-/

import PairedD1.Common.Inputs
import PairedD1.Maps.Statements
import PairedD1.LimitFamily.Family
import PairedD1.Common.Scales
import PairedD1.LimitFamily.LocalStatements
import PairedD1.Common.Source
import PairedD1.Common.Main

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-! ### Laws of the maps of intervals -/

/-- The residual pair of the data of an interval of length `l` (line 1557). -/
noncomputable def residD (l : ℚ) (d : MapData) (a c : ℝ) : ℝ × ℝ :=
  ((d.ev a c).1 - (a - c) / l, (d.ev a c).2 - (c - a) / l)

/-- The facts of `RowFamily` read on the laws, with the gluing of maps (a step of section 9). -/
structure Laws (μ : ℚ → Measure MapData) : Prop where
  prob : ∀ l : ℚ, 0 < l → IsProbabilityMeasure (μ l)
  version : ∀ l : ℚ, 0 < l → ∀ᵐ d ∂μ l, ∀ a c : ℚ, d.ev a c = d (a, c)
  usc : ∀ l : ℚ, 0 < l → ∀ᵐ d ∂μ l,
    UpperSemicontinuous (fun p : ℝ × ℝ => (d.ev p.1 p.2).1) ∧
    UpperSemicontinuous (fun p : ℝ × ℝ => (d.ev p.1 p.2).2)
  fromBelow : ∀ l : ℚ, 0 < l → ∀ᵐ d ∂μ l, ∀ a c : ℝ,
    Tendsto (fun p : ℝ × ℝ => d.ev p.1 p.2) (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c)) (𝓝 (d.ev a c))
  lineLeft : ∀ l : ℚ, 0 < l → ∀ a : ℝ, ∀ᵐ d ∂μ l, ∀ c : ℝ,
    Tendsto (fun c' => d.ev a c') (𝓝[<] c) (𝓝 (d.ev a c))
  lineRight : ∀ l : ℚ, 0 < l → ∀ c : ℝ, ∀ᵐ d ∂μ l, ∀ a : ℝ,
    Tendsto (fun a' => d.ev a' c) (𝓝[<] a) (𝓝 (d.ev a c))
  opposite : ∀ l : ℚ, 0 < l → ∀ᵐ d ∂μ l,
    (∀ a : ℝ, Antitone fun c => (d.ev a c).1) ∧ (∀ c : ℝ, Antitone fun a => (d.ev a c).2)
  contAt : ∀ l : ℚ, 0 < l → ∀ a c : ℝ, ∀ᵐ d ∂μ l,
    ContinuousAt (fun p : ℝ × ℝ => d.ev p.1 p.2) (a, c)
  /-- The residual field is invariant under all real translations of the inputs. -/
  invariant : ∀ l : ℚ, 0 < l → ∀ α γ : ℝ,
    (μ l).map (fun d (p : ℚ × ℚ) => residD l d (p.1 + α) (p.2 + γ))
      = (μ l).map (fun d (p : ℚ × ℚ) => residD l d p.1 p.2)
  glued : ∀ l l' : ℚ, 0 < l → 0 < l' →
    μ (l + l') = ((μ l).prod (μ l')).map fun p => glue p.1 p.2
  /-- Joining three successive independent maps does not depend on the order, line 1603. -/
  assoc : ∀ l l' l'' : ℚ, 0 < l → 0 < l' → 0 < l'' →
    ∀ᵐ p ∂(μ l).prod ((μ l').prod (μ l'')),
      glue (glue p.1 p.2.1) p.2.2 = glue p.1 (glue p.2.1 p.2.2)
  /-- The cut rule at deterministic exterior inputs. -/
  cut : ∀ l l' : ℚ, 0 < l → 0 < l' → ∀ a c : ℝ, ∀ᵐ p ∂(μ l).prod (μ l'), ∃ r : ℝ,
    IsGLB {s : ℝ | 0 ≤ (p.1.ev a s).2 + (p.2.ev s c).1} r ∧
    (p.1.ev a r).2 + (p.2.ev r c).1 = 0 ∧
    (glue p.1 p.2).ev a c = ((p.1.ev a r).1, (p.2.ev r c).2)
  /-- Exponential moments of the residuals in units `sqrt l`. -/
  moments : ∀ M : ℝ, ∃ C : ℝ≥0, ∀ l : ℚ, 0 < l → ∀ a c : ℝ,
    ∫⁻ d, ENNReal.ofReal (Real.exp (M * bigger (residD l d a c) / Real.sqrt l)) ∂μ l ≤ C

/-- A property of every limit family at record scales. -/
def ForRecords (𝓜 : Set Model) (X : (Ω : Type) → [MeasurableSpace Ω] → Measure Ω →
    (ℚ → ℚ → ℝ → ℝ → Ω → ℝ) → (ℚ → ℚ → ℝ → ℝ → Ω → ℝ) → Prop) : Prop :=
  ∀ (lam : Model) (ε : ℕ → ℝ) (S : Scales), RecordScales 𝓜 lam ε S → ∀ φ : ℕ → ℕ, StrictMono φ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ),
      IsLimitFamily P F G R lam 1 Real.sqrt S φ → X Ω P F G

/-- A property of the laws in both orientations, for every limit family at record scales. -/
def ForBoth (𝓜 : Set Model) (X : (ℚ → Measure MapData) → Prop) : Prop :=
  ForRecords 𝓜 fun _ _ P F G => X (mapLaw P F G) ∧ X (mapLaw P (reflect G) (reflect F))

/-- The limit family at record scales has the structure of section 6. -/
def NeedFamily (𝓜 : Set Model) : Prop := ForRecords 𝓜 fun _ _ P F G => RowFamily P F G Real.sqrt 1

/-! ### The properties of `RowFamily` on the laws (lines 971 to 1039) -/

/-- The limits of `T` from strictly above `w` are at most `v` (the form of `IsPath`). -/
def AboveLe (T : ℝ × ℝ → ℝ) (w : ℝ × ℝ) (v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ w' in 𝓝[Set.Ioi w.1 ×ˢ Set.Ioi w.2] w, T w' ≤ v + ε

/-- The bound at all inputs at once, and the path and gluing properties for two and three
successive maps. -/
structure LawPaths (μ : ℚ → Measure MapData) : Prop where
  /-- `paths:eq:tail` with the affine function `0`, line 1563. -/
  box : ∃ C : ℝ, 0 < C ∧ ∀ l : ℚ, 0 < l → ∀ u : ℝ, 1 ≤ u →
    μ l {d | ∃ a c : ℝ, C * Real.sqrt l * (u + Real.log (2 + (|a| + |c|) / (l : ℝ) ^ (3 / 2 : ℝ)))
      < bigger (residD l d a c)} ≤ ENNReal.ofReal (C * Real.exp (-u))
  /-- `paths:pr:path` at one cut: a cut position `r` and the derivative `s` of the path there.
  Each response is at least the value of the path derivative, and its limits from above are at
  most that value (line 1561). -/
  path2 : ∀ l l' : ℚ, 0 < l → 0 < l' → ∀ᵐ p ∂(μ l).prod (μ l'), ∀ a c : ℝ, ∃ r s : ℝ,
    ((glue p.1 p.2).ev a c).1 ≤ (p.1.ev a r).1 ∧
    AboveLe (fun w => (p.1.ev w.1 w.2).1) (a, r) ((glue p.1 p.2).ev a c).1 ∧
    s ≤ (p.1.ev a r).2 ∧ AboveLe (fun w => (p.1.ev w.1 w.2).2) (a, r) s ∧
    -s ≤ (p.2.ev r c).1 ∧ AboveLe (fun w => (p.2.ev w.1 w.2).1) (r, c) (-s) ∧
    ((glue p.1 p.2).ev a c).2 ≤ (p.2.ev r c).2 ∧
    AboveLe (fun w => (p.2.ev w.1 w.2).2) (r, c) ((glue p.1 p.2).ev a c).2
  /-- The same at two cuts. -/
  path3 : ∀ l l' l'' : ℚ, 0 < l → 0 < l' → 0 < l'' →
    ∀ᵐ p ∂(μ l).prod ((μ l').prod (μ l'')), ∀ a c : ℝ, ∃ r z s s' : ℝ,
    ((glue (glue p.1 p.2.1) p.2.2).ev a c).1 ≤ (p.1.ev a r).1 ∧
    AboveLe (fun w => (p.1.ev w.1 w.2).1) (a, r) ((glue (glue p.1 p.2.1) p.2.2).ev a c).1 ∧
    s ≤ (p.1.ev a r).2 ∧ AboveLe (fun w => (p.1.ev w.1 w.2).2) (a, r) s ∧
    -s ≤ (p.2.1.ev r z).1 ∧ AboveLe (fun w => (p.2.1.ev w.1 w.2).1) (r, z) (-s) ∧
    s' ≤ (p.2.1.ev r z).2 ∧ AboveLe (fun w => (p.2.1.ev w.1 w.2).2) (r, z) s' ∧
    -s' ≤ (p.2.2.ev z c).1 ∧ AboveLe (fun w => (p.2.2.ev w.1 w.2).1) (z, c) (-s') ∧
    ((glue (glue p.1 p.2.1) p.2.2).ev a c).2 ≤ (p.2.2.ev z c).2 ∧
    AboveLe (fun w => (p.2.2.ev w.1 w.2).2) (z, c) ((glue (glue p.1 p.2.1) p.2.2).ev a c).2
  /-- `paths:le:glue` at one cut. -/
  glue2 : ∀ l l' : ℚ, 0 < l → 0 < l' → ∀ᵐ p ∂(μ l).prod (μ l'), ∀ a c r : ℝ,
    0 < (p.1.ev a r).2 + (p.2.ev r c).1 →
    (p.1.ev a r).1 ≤ ((glue p.1 p.2).ev a c).1 ∧ (p.2.ev r c).2 ≤ ((glue p.1 p.2).ev a c).2
  /-- The same at two cuts. -/
  glue3 : ∀ l l' l'' : ℚ, 0 < l → 0 < l' → 0 < l'' →
    ∀ᵐ p ∂(μ l).prod ((μ l').prod (μ l'')), ∀ a c r z : ℝ,
    0 < (p.1.ev a r).2 + (p.2.1.ev r z).1 → 0 < (p.2.1.ev r z).2 + (p.2.2.ev z c).1 →
    (p.1.ev a r).1 ≤ ((glue (glue p.1 p.2.1) p.2.2).ev a c).1 ∧
      (p.2.2.ev z c).2 ≤ ((glue (glue p.1 p.2.1) p.2.2).ev a c).2

/-! ### From sections 7 and 8 (lines 1299 to 1341) -/

/-- `records:le:up` with `q r <= sqrt r`: the increase of the response at one end. -/
def NeedNearIncrease (μ : ℚ → Measure MapData) : Prop :=
  ∀ M : ℕ, ∃ (C : ℝ) (L₀ : ℕ), 0 < C ∧ ∀ L : ℕ, L₀ ≤ L → ∀ T : ℚ,
    (T : ℝ) ≤ (L : ℝ) ^ M → (T : ℝ)⁻¹ ≤ (L : ℝ) ^ M → ∀ r : ℚ, 0 < r → r < T / 2 →
    μ T {d | ∃ a c a' c' : ℝ, |a| ≤ (L : ℝ) ^ M + 2 ∧ |c| ≤ (L : ℝ) ^ M + 2 ∧
        |a'| ≤ (L : ℝ) ^ M + 2 ∧ |c'| ≤ (L : ℝ) ^ M + 2 ∧ a ≤ a' ∧ c ≤ c' ∧
        (a' - a) / r + C * Real.sqrt r * (L + Real.log (2 + 1 / (r : ℝ)))
          < (d.ev a' c').1 - (d.ev a c).1}
      ≤ ENNReal.ofReal (C * Real.exp (-(L : ℝ)))

/-- `z` is a running maximum of `S` (line 1297). -/
def RunMax (S : ℝ → ℝ) (z : ℝ) : Prop := ∀ y < z, S y ≤ S z

/-- `records:th:main`, line 1299, for the maps of two adjacent intervals. -/
def NeedRecords (μ : ℚ → Measure MapData) : Prop :=
  ∀ M : ℕ, ∃ (C c : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ L : ℕ, L₀ ≤ L → ∀ T₁ T₂ : ℚ,
    0 < T₁ → 0 < T₂ → (T₁ : ℝ) ≤ (L : ℝ) ^ M → (T₁ : ℝ)⁻¹ ≤ (L : ℝ) ^ M →
    (T₂ : ℝ) ≤ (L : ℝ) ^ M → (T₂ : ℝ)⁻¹ ≤ (L : ℝ) ^ M →
    μ T₁ {d | ¬ ∀ a b s : ℝ, |a| ≤ (L : ℝ) ^ M → |b| ≤ (L : ℝ) ^ M → |s| ≤ (L : ℝ) ^ M →
        μ T₂ {e | ∃ z ∈ Set.Icc s (s + (2 : ℝ) ^ (-(L : ℤ))),
            RunMax (fun y => (d.ev a y).2 + (e.ev y b).1) z}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * L / Real.log (2 + L))))}
      ≤ ENNReal.ofReal (C * Real.exp (-(c * L)))

/-! ### `hyperuniformity:le:strip` (line 1572) -/

/-- Coupling of one map with independent copies on separated squares. -/
def Strip (μ : ℚ → Measure MapData) : Prop :=
  ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∀ m : ℚ, 0 < m → ∀ u : ℝ, 1 ≤ u →
    ∀ (ι : Type) [Fintype ι] (lo hi : ι → ℝ), (∀ i, lo i ≤ hi i) →
    (∀ i j, i ≠ j → ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo j) (hi j),
      C₀ * u * (m : ℝ) ^ (3 / 2 : ℝ) ≤ |x - y|) →
    ∃ Γ : Measure (MapData × (ι → MapData)),
      Γ.map Prod.fst = μ m ∧ Γ.map Prod.snd = Measure.pi (fun _ => μ m) ∧
      Γ {q | ∃ i, ∃ a ∈ Set.Icc (lo i) (hi i), ∃ c ∈ Set.Icc (lo i) (hi i),
          q.1.ev a c ≠ (q.2 i).ev a c}
        ≤ ENNReal.ofReal (C * Fintype.card ι * Real.exp (-u))

/-! ### The martingale step (lines 1594 to 1608) -/

/-- The averaged right response `Y`, line 1598. -/
noncomputable def Yof (δ : ℝ) (d : MapData) : ℝ :=
  (δ ^ 2)⁻¹ * ∫ a in Set.Icc 0 δ, ∫ c in Set.Icc 0 δ, (d.ev a c).2

/-- The law of a part of length `t`, which may be empty. -/
noncomputable def lawAt (μ : ℚ → Measure MapData) (t : ℚ) : Measure MapData :=
  if t = 0 then Measure.dirac 0 else μ t

/-- The whole map from the preceding part `p`, the current interval `b` and the rest `r`. -/
noncomputable def join3 (t l : ℚ) (p b r : MapData) : MapData :=
  if t = 0 then (if l = 0 then b else glue b r)
  else if l = 0 then glue p b else glue (glue p b) r

/-- `f(P, B)`, line 1603. -/
noncomputable def fval (μ : ℚ → Measure MapData) (δ : ℝ) (t l : ℚ) (p b : MapData) : ℝ :=
  ∫ r, Yof δ (join3 t l p b r) ∂lawAt μ l

/-- The length of one interval, of the preceding part and of the rest at step `j`. -/
def stepLen (T : ℚ) (k : ℕ) : ℚ := T / (k : ℚ) ^ 4

def preLen (T : ℚ) (k j : ℕ) : ℚ := (j : ℚ) * stepLen T k

def postLen (T : ℚ) (k j : ℕ) : ℚ := ((k ^ 4 - 1 - j : ℕ) : ℚ) * stepLen T k

/-- The contribution of step `j` to the variance, `hyperuniformity:eq:cost`. -/
noncomputable def stepCost (μ : ℚ → Measure MapData) (δ : ℝ) (T : ℚ) (k j : ℕ) : ℝ≥0∞ :=
  ∫⁻ p, evariance (fval μ δ (preLen T k j) (postLen T k j) p) (μ (stepLen T k))
    ∂lawAt μ (preLen T k j)

/-- `Log = log K`. -/
noncomputable def Lg (k : ℕ) : ℝ := Real.log ((k : ℝ) ^ 4)

/-- The variance of `Y` is the sum of the contributions (line 1604). -/
def SumStmt (μ : ℚ → Measure MapData) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℚ, 0 < T → ∀ k : ℕ, 1 ≤ k →
    MemLp (Yof δ) 2 (μ T) ∧
      evariance (Yof δ) (μ T) = ∑ j ∈ Finset.range (k ^ 4), stepCost μ δ T k j

/-- `hyperuniformity:le:rough` (line 1620), for every step. -/
def RoughStmt (μ : ℚ → Measure MapData) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℚ, 0 < T → ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ j < k ^ 4,
    stepCost μ δ T k j ≤ ENNReal.ofReal (C * stepLen T k * Lg k ^ 2)

/-- The steps with `t, l >= Log ^ (-4)` (line 1655). -/
def Interior (T : ℚ) (k j : ℕ) : Prop :=
  j < k ^ 4 ∧ (Lg k ^ 4)⁻¹ ≤ (preLen T k j : ℝ) ∧ (Lg k ^ 4)⁻¹ ≤ (postLen T k j : ℝ)

/-- `hyperuniformity:eq:small` (line 1651), uniformly over the interior steps. -/
def SmallStmt (μ : ℚ → Measure MapData) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℚ, 0 < T → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ j : ℕ,
    Interior T k j → stepCost μ δ T k j ≤ ENNReal.ofReal (ε * stepLen T k)

/-! ### The formula with running maxima (lines 1655 to 1700) -/

/-- `H(z) + J(z)` with `H` from the joined prefix `pb` and `J` from the rest `r`. -/
noncomputable def sumHJ (pb r : MapData) (a z : ℝ) : ℝ := (pb.ev a z).2 + (r.ev z 0).1

/-- `M(v)`, the supremum of `H + J` up to `v`. -/
noncomputable def Mval (pb r : MapData) (a v : ℝ) : ℝ := sSup (sumHJ pb r a '' Set.Iic v)

/-- The function `g`, line 1663. -/
noncomputable def gcut (l δ y : ℝ) : ℝ := min 1 (max 0 (l * y / δ))

/-- The measure with `μ [u, v) = Z u - Z v`, where `Z z = G_R(z, 0)`; it is `0` if `Z` is not
nonincreasing, which has probability zero. -/
noncomputable def muZ (r : MapData) : Measure ℝ :=
  open Classical in
  if h : Monotone fun z => -(r.ev z 0).2 then h.stieltjesFunction.measure else 0

/-- `ν`, line 1669: the window `[-Log^10, Log^10)`, with the cap `Log^20` on its mass. -/
noncomputable def nu (L : ℝ) (r : MapData) : Measure ℝ :=
  open Classical in
  if muZ r (Set.Ico (-(L ^ 10)) (L ^ 10)) ≤ ENNReal.ofReal (L ^ 20)
  then (muZ r).restrict (Set.Ico (-(L ^ 10)) (L ^ 10)) else 0

/-- The average over `a` uniform on `[0, δ]`. -/
noncomputable def avgA (δ : ℝ) (h : ℝ → ℝ) : ℝ := δ⁻¹ * ∫ a in Set.Icc 0 δ, h a

/-- `D`, `hyperuniformity:eq:formula`. -/
noncomputable def Dval (μ : ℚ → Measure MapData) (δ : ℝ) (T : ℚ) (k j : ℕ)
    (p b b₀ : MapData) : ℝ :=
  avgA δ fun a => ∫ r, (∫ v, (gcut (postLen T k j) δ (Mval (glue p b) r a v)
      - gcut (postLen T k j) δ (Mval (glue p b₀) r a v)) ∂nu (Lg k) r) ∂μ (postLen T k j)

/-- The maximum of `h` up to `v` is attained, and only at points of `[-W, W]`. -/
def MaximizersIn (h : ℝ → ℝ) (v W : ℝ) : Prop :=
  (∃ z ≤ v, ∀ y ≤ v, h y ≤ h z) ∧ ∀ z ≤ v, (∀ y ≤ v, h y ≤ h z) → |z| ≤ W

/-- `hyperuniformity:le:max` (line 1672), both claims. -/
def MaxStmt (μ : ℚ → Measure MapData) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℚ, 0 < T → ∃ C C₃ : ℝ, 0 < C ∧ 0 < C₃ ∧
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, Interior T k j →
    AEMeasurable (fun q : MapData × MapData × MapData => Dval μ δ T k j q.1 q.2.1 q.2.2)
      ((μ (preLen T k j)).prod ((μ (stepLen T k)).prod (μ (stepLen T k)))) ∧
    ∫⁻ q, ENNReal.ofReal ((fval μ δ (preLen T k j) (postLen T k j) q.1 q.2.1
          - fval μ δ (preLen T k j) (postLen T k j) q.1 q.2.2
          - Dval μ δ T k j q.1 q.2.1 q.2.2) ^ 2)
        ∂(μ (preLen T k j)).prod ((μ (stepLen T k)).prod (μ (stepLen T k)))
      ≤ ENNReal.ofReal (C * (((k : ℝ) ^ 4) ^ 20)⁻¹) ∧
    (μ (preLen T k j)).prod ((μ (stepLen T k)).prod ((μ (stepLen T k)).prod (μ (postLen T k j))))
        {q | ¬ ∀ a ∈ Set.Icc 0 δ, ∀ v : ℝ, |v| ≤ Lg k ^ 10 →
          MaximizersIn (sumHJ (glue q.1 q.2.1) q.2.2.2 a) v (Lg k ^ 20) ∧
          MaximizersIn (sumHJ (glue q.1 q.2.2.1) q.2.2.2 a) v (Lg k ^ 20) ∧
          |gcut (postLen T k j) δ (Mval (glue q.1 q.2.1) q.2.2.2 a v)
              - gcut (postLen T k j) δ (Mval (glue q.1 q.2.2.1) q.2.2.2 a v)|
            ≤ C₃ * Real.sqrt (stepLen T k) * Lg k}
      ≤ ENNReal.ofReal (C * (((k : ℝ) ^ 4) ^ 50)⁻¹)

/-! ### Copies on separated ranges (lines 1711 to 1788) -/

/-- The grid spacing `w = K ^ (-1/2)` and the margin `b_* = K ^ (-3/4)`. -/
noncomputable def gridW (k : ℕ) : ℝ := ((k : ℝ) ^ 2)⁻¹

noncomputable def marg (k : ℕ) : ℝ := ((k : ℝ) ^ 3)⁻¹

/-- The offset number `i`, `0 <= i < K`. -/
noncomputable def offs (k i : ℕ) : ℝ := (i : ℝ) * gridW k / (k : ℝ) ^ 4

/-- The cells meeting `[-Log^20, Log^20]`. -/
noncomputable def cells (k i : ℕ) : Finset ℤ :=
  Finset.Icc (⌈(-(Lg k ^ 20) - offs k i) / gridW k⌉ - 1) ⌊(Lg k ^ 20 - offs k i) / gridW k⌋

/-- The closed interval `I_n` and the open interval `C_n` of cell `n`. -/
noncomputable def cellI (k i : ℕ) (n : ℤ) : Set ℝ :=
  Set.Icc (offs k i + n * gridW k + marg k / 4) (offs k i + (n + 1) * gridW k - marg k / 4)

noncomputable def cellC (k i : ℕ) (n : ℤ) : Set ℝ :=
  Set.Ioo (offs k i + n * gridW k + marg k / 2) (offs k i + (n + 1) * gridW k - marg k / 2)

/-- `H_i(z)` of line 1720: the first crossing in `I` computed with the copy `e`; `⊥` if none. -/
noncomputable def Hcopy (p e : MapData) (I : Set ℝ) (a z : ℝ) : EReal :=
  open Classical in
  if {r | r ∈ I ∧ 0 ≤ (p.ev a r).2 + (e.ev r z).1}.Nonempty
  then ((e.ev (sInf {r | r ∈ I ∧ 0 ≤ (p.ev a r).2 + (e.ev r z).1}) z).2 : EReal) else ⊥

/-- `M_i(v)`, line 1724. -/
noncomputable def Mcopy (p e r : MapData) (I C : Set ℝ) (a v : ℝ) : EReal :=
  ⨆ z : {z : ℚ // (z : ℝ) ∈ C ∧ (z : ℝ) ≤ v}, Hcopy p e I a (z.1 : ℝ) + ((r.ev (z.1 : ℝ) 0).1 : EReal)

/-- `g` on the extended line, with `g ⊥ = 0`. -/
noncomputable def gE (l δ : ℝ) (y : EReal) : ℝ :=
  if y = ⊥ then 0 else if y = ⊤ then 1 else gcut l δ y.toReal

/-- `n` is the first index at which `M` is maximal. -/
def IsFirst {s : Finset ℤ} (M : s → EReal) (n : s) : Prop :=
  (∀ n', M n' ≤ M n) ∧ ∀ n' : s, (n' : ℤ) < n → M n' < M n

/-- `W_i`, line 1738. -/
noncomputable def Wcopy (μ : ℚ → Measure MapData) (δ : ℝ) (T : ℚ) (k j i : ℕ) (p : MapData)
    (e : cells k i → MapData) (n : cells k i) : ℝ :=
  avgA δ fun a => ∫ r, (nu (Lg k) r).real
    {v | IsFirst (fun n' => Mcopy p (e n') r (cellI k i n') (cellC k i n') a v) n}
      ∂μ (postLen T k j)

/-- `D~`, `hyperuniformity:eq:approx`, with the clipping level `A = C₃ sqrt m Log`. -/
noncomputable def Dtil (μ : ℚ → Measure MapData) (δ : ℝ) (T : ℚ) (k j i : ℕ) (C₃ : ℝ)
    (p b₀ : MapData) (e : cells k i → MapData) : ℝ :=
  avgA δ fun a => ∫ r, (∫ v,
    max (-(C₃ * Real.sqrt (stepLen T k) * Lg k)) (min (C₃ * Real.sqrt (stepLen T k) * Lg k)
      (gE (postLen T k j) δ (⨆ n : cells k i, Mcopy p (e n) r (cellI k i n) (cellC k i n) a v)
        - gcut (postLen T k j) δ (Mval (glue p b₀) r a v))) ∂nu (Lg k) r) ∂μ (postLen T k j)

/-- A coupling as given by `Strip` with `u = 70 Log`, for the offset number `i`. -/
def IsCopyCoupling (μm : Measure MapData) (k i : ℕ)
    (Γ : Measure (MapData × (cells k i → MapData))) : Prop :=
  Γ.map Prod.fst = μm ∧ Γ.map Prod.snd = Measure.pi (fun _ => μm) ∧
    Γ {q | ∃ n : cells k i, ∃ a ∈ cellI k i n, ∃ c ∈ cellI k i n, q.1.ev a c ≠ (q.2 n).ev a c}
      ≤ ENNReal.ofReal ((((k : ℝ) ^ 4) ^ 60)⁻¹)

/-- `hyperuniformity:le:agree` (line 1734), both claims, uniformly over the interior steps.
The average over `i` is the average over the offset. -/
def AgreeStmt (μ : ℚ → Measure MapData) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℚ, 0 < T → ∃ C₃₀ : ℝ, ∀ C₃ : ℝ, C₃₀ ≤ C₃ →
    ∀ ε : ℝ, 0 < ε → ∀ power : ℕ, ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, Interior T k j →
    ∀ Γ : (i : Fin (k ^ 4)) → Measure (MapData × (cells k i → MapData)),
      (∀ i : Fin (k ^ 4), IsCopyCoupling (μ (stepLen T k)) k i (Γ i)) →
    (∀ i : Fin (k ^ 4), AEMeasurable
        (fun q : MapData × MapData × (cells k i → MapData) =>
          Dtil μ δ T k j i C₃ q.1 q.2.1 q.2.2)
        ((μ (preLen T k j)).prod
          ((μ (stepLen T k)).prod (Measure.pi fun _ => μ (stepLen T k))))) ∧
    (∑ i : Fin (k ^ 4), ∫⁻ p, ∫⁻ b₀, ∫⁻ q, ENNReal.ofReal
          ((fval μ δ (preLen T k j) (postLen T k j) p q.1
            - fval μ δ (preLen T k j) (postLen T k j) p b₀
            - Dtil μ δ T k j i C₃ p b₀ q.2) ^ 2)
          ∂Γ i ∂μ (stepLen T k) ∂μ (preLen T k j)) / ((k : ℝ≥0∞) ^ 4)
      ≤ ENNReal.ofReal (ε * stepLen T k) ∧
    (∑ i : Fin (k ^ 4), ∫⁻ p, ∫⁻ e, ⨆ n : cells k i, ENNReal.ofReal (Wcopy μ δ T k j i p e n)
          ∂(Measure.pi fun _ : cells k i => μ (stepLen T k)) ∂μ (preLen T k j)) / ((k : ℝ≥0∞) ^ 4)
      ≤ ENNReal.ofReal (ε * (Lg k ^ power)⁻¹)

/-! ### The end (lines 1594 to 1599 and 1802 to 1808) -/

/-- Some orientation has `Var Y > 0` on some rational length. -/
def OrientStmt (𝓜 : Set Model) : Prop :=
  ForRecords 𝓜 fun _ _ P F G => ∃ T : ℚ, 0 < T ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    (evariance (Yof δ) (mapLaw P F G T) ≠ 0 ∨
      evariance (Yof δ) (mapLaw P (reflect G) (reflect F) T) ≠ 0)

/-! ### The steps of section 9

Each step has as premises the statements of other
steps that its proof uses. Those about the maps
of intervals are in `Maps/Statements.lean`. Every piece that integrates a function of a map needs
evaluation, and with it gluing, to be measurable. -/

/-- The fields of `RowFamily` give the facts on the laws. -/
def LawsPiece : Prop :=
  BelowStmt → EvMeasurableStmt → GlueMeasurableStmt → DataStmt → GlueStmt → PiecesLawStmt →
    GlueLawStmt →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ), RowFamily P F G Real.sqrt 1 →
      Laws (mapLaw P F G) ∧ LawPaths (mapLaw P F G)

/-- `le:strip`, lines 1572 to 1590. Besides the limit family at record scales it takes the two
discrete statements and the passage to the limit of section 6 (`LimitFamily/LocalStatements.lean`), the shift of
the stacks and the rate of the record scales from section 5, and the structure of section 6 for the
reflected orientation, where the coupling is the one of the family with the two inputs and the two
responses exchanged. The changes of origin of lines 1581 and 1589 are `ShiftId`, which holds on the
good environments. -/
def StripPiece (𝓜 : Set Model) : Prop :=
  EvMeasurableStmt → DataStmt → Paths.ReflectStmt → ShiftId → GoodAE 𝓜 → Restriction →
    Paths.LocalStmt 𝓜 → Paths.GapCoupling 𝓜 → Paths.LimitCoupling 𝓜 → ShiftLaw 𝓜 → ShiftTail 𝓜 →
    RecordsScaleHyp 𝓜 → RecordsRate 𝓜 → NeedFamily 𝓜 → ForBoth 𝓜 Strip

/-- The variance of `Y` is not zero in one of the two orientations, lines 1594 to 1599. -/
def OrientPiece (𝓜 : Set Model) : Prop :=
  EvMeasurableStmt → DataStmt → Paths.ReflectStmt → NeedFamily 𝓜 → OrientStmt 𝓜

def SumPiece : Prop :=
  EvMeasurableStmt → GlueMeasurableStmt → ∀ μ, Laws μ → LawPaths μ → SumStmt μ

def RoughPiece : Prop :=
  BelowStmt → EvMeasurableStmt → GlueMeasurableStmt → ∀ μ, Laws μ → LawPaths μ → RoughStmt μ

def MaxPiece : Prop :=
  EvMeasurableStmt → GlueMeasurableStmt →
    ∀ μ, Laws μ → LawPaths μ → NeedNearIncrease μ → MaxStmt μ

def AgreePiece : Prop :=
  EvMeasurableStmt → GlueMeasurableStmt →
    ∀ μ, Laws μ → LawPaths μ → NeedRecords μ → MaxStmt μ → AgreeStmt μ

/-- The Efron and Stein step, lines 1790 to 1801. -/
def SmallPiece : Prop :=
  EvMeasurableStmt → GlueMeasurableStmt →
    ∀ μ, Laws μ → LawPaths μ → Strip μ → MaxStmt μ → AgreeStmt μ → SmallStmt μ

end ArwHyper.Variance
