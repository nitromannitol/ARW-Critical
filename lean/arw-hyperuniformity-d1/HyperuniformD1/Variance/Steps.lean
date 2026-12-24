import HyperuniformD1.Variance.Statements

/-!
Four long statements of the variance reduction cut into parts, each a `def ...: Prop`. The short
theorems at the end of each block say that the parts give `LawsPiece`, `StripPiece`, `MaxPiece` and
`AgreePiece` of `Variance.Statements`.

A part has as premises the statements its proof uses. A part that comes later may take the
conclusion of an earlier one.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-! ## `LawsPiece`: -/

/-- The facts on the laws of the maps. -/
def LawsFieldsPiece : Prop :=
  BelowStmt → EvMeasurableStmt → GlueMeasurableStmt → DataStmt → GlueStmt → PiecesLawStmt →
    GlueLawStmt →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ), FullFamily P F G Real.sqrt 1 → Laws (mapLaw P F G)

/-- The box bound at all inputs, the paths and the gluing for two and three successive maps. -/
def LawPathsPiece : Prop :=
  BelowStmt → EvMeasurableStmt → GlueMeasurableStmt → DataStmt → GlueStmt → PiecesLawStmt →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ), FullFamily P F G Real.sqrt 1 → Laws (mapLaw P F G) →
      LawPaths (mapLaw P F G)

theorem lawsPiece_of_parts (h1 : LawsFieldsPiece) (h2 : LawPathsPiece) : LawsPiece := by
  intro hB hE hGM hD hG hPL hGL Ω _ P _ F G hfam
  have l := h1 hB hE hGM hD hG hPL hGL Ω P F G hfam
  exact ⟨l, h2 hB hE hGM hD hG hPL Ω P F G hfam l⟩

/-! ## `StripPiece`: -/

/-- The discrete length `n` with `n / N -> l` at level `j`, as in `Paths.DiscAgree`. -/
abbrev lenAt (S : Scales) (j : ℕ) (l : ℚ) : ℕ := ⌊(S.n j : ℚ) * l⌋.toNat

/--
The corner bound: with both exterior inputs equal to `floor (D a)`, the signed number of left jumps
at every site `k + 1` of `(0, n]` is within `C u D_n` of `D a`. `C` does not depend on `l`, `a`, `u`
or the phases.
-/
def CornerStmt : Prop :=
  ∀ (lam : ℝ) (ε₀ : ℕ → ℝ) (S : Scales), RecordScales lam ε₀ S → ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℚ), 0 < l → ∀ a u : ℝ, 1 ≤ u → ∀ θ : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      lawLeft lam {ω | ∃ k < lenAt S j l,
          C * u * bigD (S.Q j) (lenAt S j l)
            < |(cutL (balanced (rhoC 1 lam) (θ j)) ω 0 (lenAt S j l)
                  ⌊S.inUnit j * a⌋ ⌊S.inUnit j * a⌋ k : ℝ) - S.inUnit j * a|}
        ≤ ENNReal.ofReal (C * Real.exp (-u) + ε)

/--
, in the environment already centred: on the square of radius `(b + l ^ (3/2)) D` about zero, the
signed number of left jumps at every site is at most `D b + C u D_n` in absolute value.
-/
def SquareStmt : Prop :=
  ∀ (lam : ℝ) (ε₀ : ℕ → ℝ) (S : Scales), RecordScales lam ε₀ S → ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℚ), 0 < l → ∀ b u : ℝ, 0 ≤ b → 1 ≤ u → ∀ θ : ℕ → ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop,
      lawLeft lam {ω | ∃ a c : ℤ,
          |(a : ℝ)| ≤ (b + (l : ℝ) ^ (3 / 2 : ℝ)) * S.inUnit j ∧
          |(c : ℝ)| ≤ (b + (l : ℝ) ^ (3 / 2 : ℝ)) * S.inUnit j ∧
          ∃ k < lenAt S j l, S.inUnit j * b + C * u * bigD (S.Q j) (lenAt S j l)
            < |(cutL (balanced (rhoC 1 lam) (θ j)) ω 0 (lenAt S j l) a c k : ℝ)|}
        ≤ ENNReal.ofReal (C * Real.exp (-u) + ε)

/--
: the coupling of the discrete maps for separated squares, in the form that `Paths.LimitCoupling`
takes. The margin is `l ^ (3/2)`.
-/
def DiscStmt : Prop :=
  ∀ (lam : ℝ) (ε₀ : ℕ → ℝ) (S : Scales), RecordScales lam ε₀ S → ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
    ∀ (l : ℚ), 0 < l → ∀ u : ℝ, 1 ≤ u → ∀ (K : ℕ) (α b : Fin K → ℝ), (∀ i, 0 ≤ b i) →
    (∀ i j, i ≠ j → ∀ x ∈ Set.Icc (α i - b i) (α i + b i),
      ∀ y ∈ Set.Icc (α j - b j) (α j + b j), C₀ * u * (l : ℝ) ^ (3 / 2 : ℝ) ≤ |x - y|) →
    ∀ θ : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      Paths.DiscAgree lam (θ j) S j l α α b ((l : ℝ) ^ (3 / 2 : ℝ)) (C * K * Real.exp (-u)) ε

/-- The corners of the square. -/
def StripCornerPiece : Prop :=
  ShiftId → GoodAE → Restriction → Paths.LocalStmt → ShiftLaw → ShiftTail → RecordsScaleHyp →
    RecordsRate → CornerStmt

/--
The square bound from the two corners, by monotonicity in the inputs. The record scales give `D_n /
D -> l ^ (3/2)`.
-/
def StripSquarePiece : Prop := CornerStmt → GoodAE → RecordsScaleHyp → SquareStmt

/--
The centres, the coupling of the gap lists with radii from the square bound, and equality of the
least solutions on the good event.
-/
def StripCouplePiece : Prop :=
  SquareStmt → ShiftId → GoodAE → ShiftLaw → ShiftTail → RecordsScaleHyp → RecordsRate →
    Paths.GapCoupling → DiscStmt

/-- The passage to the limit, and the reflected orientation. -/
def StripLimitPiece : Prop :=
  DiscStmt → EvMeasurableStmt → DataStmt → Paths.ReflectStmt → Paths.LimitCoupling →
    RecordsScaleHyp → NeedFamily → ForBoth Strip

theorem stripPiece_of_parts (h1 : StripCornerPiece) (h2 : StripSquarePiece)
    (h3 : StripCouplePiece) (h4 : StripLimitPiece) : StripPiece := by
  intro hEv hData hRefl hId hGood hRes hLocal hGap hLimit hSL hST hScale hRate hFam
  have corner := h1 hId hGood hRes hLocal hSL hST hScale hRate
  have disc := h3 (h2 corner hGood hScale) hId hGood hSL hST hScale hRate hGap
  exact h4 disc hEv hData hRefl hLimit hScale hFam

/-! ## `MaxPiece`: the running-maximum formula -/

/-- The second claim of the lemma: the third part of `MaxStmt`. -/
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

/-- The first claim of the lemma: the first two parts of `MaxStmt`. -/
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

/-- E1 (maximisers in the window) and 1697 to 1707. -/
def MaxWindowPiece : Prop :=
  EvMeasurableStmt → GlueMeasurableStmt →
    ∀ μ, Laws μ → LawPaths μ → NeedNearIncrease μ → WindowStmt μ

/-- E2. -/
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

/-! ## `AgreePiece`: the agreement lemma -/

/-- The second claim of the lemma: the third part of `AgreeStmt`. -/
def WeightStmt (μ : ℚ → Measure MapData) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ T : ℚ, 0 < T →
    ∀ ε : ℝ, 0 < ε → ∀ power : ℕ, ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, Interior T k j →
    ∀ Γ : (i : Fin (k ^ 4)) → Measure (MapData × (cells k i → MapData)),
      (∀ i : Fin (k ^ 4), IsCopyCoupling (μ (stepLen T k)) k i (Γ i)) →
    (∑ i : Fin (k ^ 4), ∫⁻ p, ∫⁻ e, ⨆ n : cells k i, ENNReal.ofReal (Wcopy μ δ T k j i p e n)
          ∂(Measure.pi fun _ : cells k i => μ (stepLen T k)) ∂μ (preLen T k j)) / ((k : ℝ≥0∞) ^ 4)
      ≤ ENNReal.ofReal (ε * (Lg k ^ power)⁻¹)

/--
The first claim of the lemma, with the measurability of `Dtil`: the first two parts of `AgreeStmt`.
-/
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

/-- The formula with a running maximum on one window. -/
def AgreeWeightPiece : Prop :=
  EvMeasurableStmt → GlueMeasurableStmt →
    ∀ μ, Laws μ → LawPaths μ → NeedRecords μ → WindowStmt μ → WeightStmt μ

/--
The formula with a running maximum on the whole interval. It uses the same inputs as the statement
on one window, not its conclusion.
-/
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
