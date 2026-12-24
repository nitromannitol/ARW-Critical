/-
Four steps of section 9, each cut into parts. The short theorems at the end of each block say that
the parts give `LawsPiece`, `StripPiece`, `MaxPiece` and `AgreePiece` of
`Variance/Statements.lean`. A part has as premises the statements its proof uses.
-/

import PairedD1.Variance.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

variable {𝓜 : Set Model}

/-! ## `LawsPiece`: lines 1557 to 1570 -/

/-- B1, lines 1557 to 1559 and 1603: the facts on the laws of the maps. -/
def LawsFieldsPiece : Prop :=
  BelowStmt → EvMeasurableStmt → GlueMeasurableStmt → DataStmt → GlueStmt → PiecesLawStmt →
    GlueLawStmt →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ), RowFamily P F G Real.sqrt 1 → Laws (mapLaw P F G)

/-- B2, lines 1561 to 1570: the box bound at all inputs, the paths and the gluing for two and
three successive maps. -/
def LawPathsPiece : Prop :=
  BelowStmt → EvMeasurableStmt → GlueMeasurableStmt → DataStmt → GlueStmt → PiecesLawStmt →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ), RowFamily P F G Real.sqrt 1 → Laws (mapLaw P F G) →
      LawPaths (mapLaw P F G)

theorem lawsPiece_of_parts (h1 : LawsFieldsPiece) (h2 : LawPathsPiece) : LawsPiece := by
  intro hB hE hGM hD hG hPL hGL Ω _ P _ F G hfam
  have l := h1 hB hE hGM hD hG hPL hGL Ω P F G hfam
  exact ⟨l, h2 hB hE hGM hD hG hPL Ω P F G hfam l⟩

/-! ## `StripPiece`: lines 1572 to 1590 -/

/-- The discrete length `n` with `n / N -> l` at level `j`, as in `Paths.DiscAgree`. -/
abbrev lenAt (S : Scales) (j : ℕ) (l : ℚ) : ℕ := ⌊(S.n j : ℚ) * l⌋.toNat

/-- `hyperuniformity:eq:corner`, line 1579: with both exterior inputs equal to `floor (D a)`,
the signed number of left jumps at every site `k + 1` of `(0, n]` is within `C u D_n` of `D a`.
`C` does not depend on `l`, `a`, `u` or the phases. -/
def CornerStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (ε₀ : ℕ → ℝ) (S : Scales), RecordScales 𝓜 lam ε₀ S → ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℚ), 0 < l → ∀ a u : ℝ, 1 ≤ u → ∀ θ : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      lawLeft lam {ω | ∃ k < lenAt S j l,
          C * u * bigD (S.Q j) (lenAt S j l)
            < |(cutL (balanced (lam.rho) (θ j)) ω 0 (lenAt S j l)
                  ⌊S.inUnit j * a⌋ ⌊S.inUnit j * a⌋ k : ℝ) - S.inUnit j * a|}
        ≤ ENNReal.ofReal (C * Real.exp (-u) + ε)

/-- Lines 1583 to 1586, in the environment already centred: on the square of radius
`(b + l ^ (3/2)) D` about zero, the signed number of left jumps at every site is at most
`D b + C u D_n` in absolute value. -/
def SquareStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (ε₀ : ℕ → ℝ) (S : Scales), RecordScales 𝓜 lam ε₀ S → ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℚ), 0 < l → ∀ b u : ℝ, 0 ≤ b → 1 ≤ u → ∀ θ : ℕ → ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop,
      lawLeft lam {ω | ∃ a c : ℤ,
          |(a : ℝ)| ≤ (b + (l : ℝ) ^ (3 / 2 : ℝ)) * S.inUnit j ∧
          |(c : ℝ)| ≤ (b + (l : ℝ) ^ (3 / 2 : ℝ)) * S.inUnit j ∧
          ∃ k < lenAt S j l, S.inUnit j * b + C * u * bigD (S.Q j) (lenAt S j l)
            < |(cutL (balanced (lam.rho) (θ j)) ω 0 (lenAt S j l) a c k : ℝ)|}
        ≤ ENNReal.ofReal (C * Real.exp (-u) + ε)

/-- Lines 1587 to 1589: the coupling of the discrete maps for separated squares, in the form that
`Paths.LimitCoupling` takes. The margin is `l ^ (3/2)`. -/
def DiscStmt (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (ε₀ : ℕ → ℝ) (S : Scales), RecordScales 𝓜 lam ε₀ S → ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
    ∀ (l : ℚ), 0 < l → ∀ u : ℝ, 1 ≤ u → ∀ (K : ℕ) (α b : Fin K → ℝ), (∀ i, 0 ≤ b i) →
    (∀ i j, i ≠ j → ∀ x ∈ Set.Icc (α i - b i) (α i + b i),
      ∀ y ∈ Set.Icc (α j - b j) (α j + b j), C₀ * u * (l : ℝ) ^ (3 / 2 : ℝ) ≤ |x - y|) →
    ∀ θ : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      Paths.DiscAgree lam (θ j) S j l α α b ((l : ℝ) ^ (3 / 2 : ℝ)) (C * K * Real.exp (-u)) ε

/-- Lines 1578 to 1581. -/
def StripCornerPiece (𝓜 : Set Model) : Prop :=
  ShiftId → GoodAE 𝓜 → Restriction → Paths.LocalStmt 𝓜 → ShiftLaw 𝓜 → ShiftTail 𝓜 → RecordsScaleHyp 𝓜 →
    RecordsRate 𝓜 → CornerStmt 𝓜

/-- First part, lines 1583 to 1586: from the two corners, by monotonicity in the inputs
(the shared statements on least solutions). The record scales give `D_n / D -> l ^ (3/2)`. -/
def StripSquarePiece (𝓜 : Set Model) : Prop := CornerStmt 𝓜 → GoodAE 𝓜 → RecordsScaleHyp 𝓜 → SquareStmt 𝓜

/-- Second part, lines 1587 to 1589: the centres, the coupling of the gap lists with radii
from the square bound, and equality of the least solutions on the good event. -/
def StripCouplePiece (𝓜 : Set Model) : Prop :=
  SquareStmt 𝓜 → ShiftId → GoodAE 𝓜 → ShiftLaw 𝓜 → ShiftTail 𝓜 → RecordsScaleHyp 𝓜 → RecordsRate 𝓜 →
    Paths.GapCoupling 𝓜 → DiscStmt 𝓜

/-- Line 1589: the passage to the limit, and the reflected orientation. -/
def StripLimitPiece (𝓜 : Set Model) : Prop :=
  DiscStmt 𝓜 → EvMeasurableStmt → DataStmt → Paths.ReflectStmt → Paths.LimitCoupling 𝓜 →
    RecordsScaleHyp 𝓜 → NeedFamily 𝓜 → ForBoth 𝓜 Strip

theorem stripPiece_of_parts (h1 : StripCornerPiece 𝓜) (h2 : StripSquarePiece 𝓜)
    (h3 : StripCouplePiece 𝓜) (h4 : StripLimitPiece 𝓜) : StripPiece 𝓜 := by
  intro hEv hData hRefl hId hGood hRes hLocal hGap hLimit hSL hST hScale hRate hFam
  have corner := h1 hId hGood hRes hLocal hSL hST hScale hRate
  have disc := h3 (h2 corner hGood hScale) hId hGood hSL hST hScale hRate hGap
  exact h4 disc hEv hData hRefl hLimit hScale hFam

/-! ## `MaxPiece`: `hyperuniformity:le:max`, lines 1672 to 1707 -/

/-- The second claim of the lemma, line 1677: the third part of `MaxStmt`. -/
def WindowStmt (μ : ℚ → Measure MapData) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℚ, 0 < T → ∃ C C₃ : ℝ, 0 < C ∧ 0 < C₃ ∧
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, Interior T k j →
    (μ (preLen T k j)).prod ((μ (stepLen T k)).prod ((μ (stepLen T k)).prod (μ (postLen T k j))))
        {q | ¬ ∀ a ∈ Set.Icc 0 δ, ∀ v : ℝ, |v| ≤ Lg k ^ 10 →
          MaximizersIn (sumHJ (glue q.1 q.2.1) q.2.2.2 a) v (Lg k ^ 20) ∧
          MaximizersIn (sumHJ (glue q.1 q.2.2.1) q.2.2.2 a) v (Lg k ^ 20) ∧
          |gcut (postLen T k j) δ (Mval (glue q.1 q.2.1) q.2.2.2 a v)
              - gcut (postLen T k j) δ (Mval (glue q.1 q.2.2.1) q.2.2.2 a v)|
            ≤ C₃ * Real.sqrt (stepLen T k) * Lg k}
      ≤ ENNReal.ofReal (C * (((k : ℝ) ^ 4) ^ 50)⁻¹)

/-- The first claim of the lemma, line 1673: the first two parts of `MaxStmt`. -/
def FormulaStmt (μ : ℚ → Measure MapData) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℚ, 0 < T → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, Interior T k j →
    AEMeasurable (fun q : MapData × MapData × MapData => Dval μ δ T k j q.1 q.2.1 q.2.2)
      ((μ (preLen T k j)).prod ((μ (stepLen T k)).prod (μ (stepLen T k)))) ∧
    ∫⁻ q, ENNReal.ofReal ((fval μ δ (preLen T k j) (postLen T k j) q.1 q.2.1
          - fval μ δ (preLen T k j) (postLen T k j) q.1 q.2.2
          - Dval μ δ T k j q.1 q.2.1 q.2.2) ^ 2)
        ∂(μ (preLen T k j)).prod ((μ (stepLen T k)).prod (μ (stepLen T k)))
      ≤ ENNReal.ofReal (C * (((k : ℝ) ^ 4) ^ 20)⁻¹)

/-- E1, lines 1686 to 1691 (maximisers in the window) and 1697 to 1707. -/
def MaxWindowPiece : Prop :=
  EvMeasurableStmt → GlueMeasurableStmt →
    ∀ μ, Laws μ → LawPaths μ → NeedNearIncrease μ → WindowStmt μ

/-- E2, lines 1682 to 1695. -/
def MaxFormulaPiece : Prop :=
  EvMeasurableStmt → GlueMeasurableStmt →
    ∀ μ, Laws μ → LawPaths μ → WindowStmt μ → FormulaStmt μ

theorem maxPiece_of_parts (h1 : MaxWindowPiece) (h2 : MaxFormulaPiece) : MaxPiece := by
  intro hEv hGM μ l p n δ hδ hδ1 T hT
  have w := h1 hEv hGM μ l p n
  obtain ⟨C, C₃, hC, hC₃, hw⟩ := w δ hδ hδ1 T hT
  obtain ⟨C', _, hf⟩ := h2 hEv hGM μ l p w δ hδ hδ1 T hT
  refine ⟨max C C', C₃, lt_max_of_lt_left hC, hC₃, ?_⟩
  filter_upwards [hw, hf] with k hwk hfk j hj
  refine ⟨(hfk j hj).1, (hfk j hj).2.trans (ENNReal.ofReal_le_ofReal ?_),
    (hwk j hj).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-! ## `AgreePiece`: `hyperuniformity:le:agree`, lines 1734 to 1788 -/

/-- The second claim of the lemma, lines 1739 to 1743: the third part of `AgreeStmt`. -/
def WeightStmt (μ : ℚ → Measure MapData) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℚ, 0 < T →
    ∀ ε : ℝ, 0 < ε → ∀ power : ℕ, ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, Interior T k j →
    ∀ Γ : (i : Fin (k ^ 4)) → Measure (MapData × (cells k i → MapData)),
      (∀ i : Fin (k ^ 4), IsCopyCoupling (μ (stepLen T k)) k i (Γ i)) →
    (∑ i : Fin (k ^ 4), ∫⁻ p, ∫⁻ e, ⨆ n : cells k i, ENNReal.ofReal (Wcopy μ δ T k j i p e n)
          ∂(Measure.pi fun _ : cells k i => μ (stepLen T k)) ∂μ (preLen T k j)) / ((k : ℝ≥0∞) ^ 4)
      ≤ ENNReal.ofReal (ε * (Lg k ^ power)⁻¹)

/-- The first claim of the lemma, line 1737, with the measurability of `Dtil`: the first two parts
of `AgreeStmt`. -/
def CloseStmt (μ : ℚ → Measure MapData) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℚ, 0 < T → ∃ C₃₀ : ℝ, ∀ C₃ : ℝ, C₃₀ ≤ C₃ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, Interior T k j →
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
      ≤ ENNReal.ofReal (ε * stepLen T k)

/-- F1, lines 1746 to 1760 and 1768 to 1788. -/
def AgreeWeightPiece : Prop :=
  EvMeasurableStmt → GlueMeasurableStmt →
    ∀ μ, Laws μ → LawPaths μ → NeedRecords μ → WindowStmt μ → WeightStmt μ

/-- F2, lines 1746 to 1767. It uses the lines 1746 to 1760 as F1 does, not the claim of F1. -/
def AgreeClosePiece : Prop :=
  EvMeasurableStmt → GlueMeasurableStmt → ∀ μ, Laws μ → LawPaths μ → MaxStmt μ → CloseStmt μ

theorem windowStmt_of_maxStmt {μ : ℚ → Measure MapData} (m : MaxStmt μ) : WindowStmt μ := by
  intro δ hδ hδ1 T hT
  obtain ⟨C, C₃, hC, hC₃, h⟩ := m δ hδ hδ1 T hT
  exact ⟨C, C₃, hC, hC₃, h.mono fun k hk j hj => (hk j hj).2.2⟩

theorem agreePiece_of_parts (h1 : AgreeWeightPiece) (h2 : AgreeClosePiece) : AgreePiece := by
  intro hEv hGM μ l p r m δ hδ hδ1 T hT
  obtain ⟨C₃₀, hc⟩ := h2 hEv hGM μ l p m δ hδ hδ1 T hT
  refine ⟨C₃₀, fun C₃ hC₃ ε hε power => ?_⟩
  filter_upwards [hc C₃ hC₃ ε hε,
    h1 hEv hGM μ l p r (windowStmt_of_maxStmt m) δ hδ hδ1 T hT ε hε power] with k h1k h2k j hj Γ hΓ
  exact ⟨(h1k j hj Γ hΓ).1, (h1k j hj Γ hΓ).2, h2k j hj Γ hΓ⟩

end ArwHyper.Variance
