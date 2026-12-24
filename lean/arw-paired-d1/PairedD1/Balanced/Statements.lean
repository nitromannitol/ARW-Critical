/-
Section 5 (lines 723-876 and 934), with the shift of the two stacks (lines 418-445 and 809-834)
and the record scales. Definitions and statements.

`Need...` is what another part of the argument proves. A `...Stmt` is what one step concludes, with
what it may use as premises. `Balanced/All.lean` shows that the steps and the `Need...` give the
conclusions.
-/

import PairedD1.Common.Main
import PairedD1.Common.FirstBound
import PairedD1.Common.Source
import PairedD1.Common.Scales
import PairedD1.Common.LimitSteps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal

namespace ArwHyper

/-! ## Conclusions not already named

`BoxBound`, `UniformMoment`, `ChangeOrigins`, `PhaseChange` are in `Common/Inputs.lean`,
`WalkStmt` in `Common/Source.lean`, `RecordsExist`, `RecordsScaleHyp`,
`RecordsRate` in `Common/Scales.lean`. -/

/-- `critical:th:crit`, part 1 (line 753). -/
def CritOne (𝓜 : Set Model) : Prop := ∀ (lam : Model) (β : ℝ), lam ∈ 𝓜 → 1 / 2 < β → HasBound lam β

/-! ## What the other parts give -/

/-- `scale:th:main` (line 382) on `π_n`, for the prefixes of `[1, n]`, at the common scale
`n ^ β`. -/
def NeedCount (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (β : ℝ), lam ∈ 𝓜 → 1 / 2 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ t : ℝ, 1 ≤ t →
      tailS lam n (seg 1 k) (lam.rho * k) (t * (n : ℝ) ^ β)
        ≤ C * Real.exp (-(c * t))

/-- The return comparison (lines 698-719) for the number of terminal sleepers, which is `F + G`
at zero source and zero input. -/
def NeedReturn (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ m a : ℝ,
    tailS lam n (seg 1 n) m a
      ≤ 2 * (lawLeft lam).real {ω | a < |(respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 - m|}
        + C * Real.exp (-(c * n))

/-! ## W: the shift of the two stacks (lines 418-445, 809-825)

`ShiftId`, `ShiftLaw` and `ShiftTail` of `Common/Source.lean` are proved here. -/

/-- All subintervals at once, from the identity at each origin. -/
def WalkAllStmt (𝓜 : Set Model) : Prop := GoodAE 𝓜 → ShiftId → WalkStmt 𝓜

/-- `scale:le:shift` with its tail (line 418), from the shift. -/
def ChangeOriginsStmt (𝓜 : Set Model) : Prop := GoodAE 𝓜 → ShiftId → ShiftLaw 𝓜 → ShiftTail 𝓜 → ChangeOrigins 𝓜

/-- Line 934, from the shift with `d = j = 0`. -/
def PhaseChangeStmt (𝓜 : Set Model) : Prop := WalkStmt 𝓜 → ShiftLaw 𝓜 → ShiftTail 𝓜 → PhaseChange 𝓜

/-! ## From the statements on sampling and counts (lines 358-388, 699-719) -/

def NeedReturnStmt (𝓜 : Set Model) : Prop := GoodAE 𝓜 → ZeroBound → ReturnIneq 𝓜 → NeedReturn 𝓜

/-! ## A: the bounds at a balanced source and the records (lines 723-769, 843-852) -/

/-- Lines 767-768: at zero source and zero input each response is near `ρ n / 2`. -/
def ZeroExitStmt (𝓜 : Set Model) : Prop :=
  SamplerPi 𝓜 → ZeroJoint 𝓜 → NeedCount 𝓜 → ∀ (lam : Model) (β : ℝ), lam ∈ 𝓜 → 1 / 2 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
      lawTree lam n {ω | t * (n : ℝ) ^ β < |(respS 0 ω 0 n 0 0).1 - lam.rho * n / 2|}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * t))) ∧
      lawTree lam n {ω | t * (n : ℝ) ^ β < |(respS 0 ω 0 n 0 0).2 - lam.rho * n / 2|}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * t)))

/-- What `ZeroExitStmt` concludes. -/
def ZeroExit (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (β : ℝ), lam ∈ 𝓜 → 1 / 2 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
      lawTree lam n {ω | t * (n : ℝ) ^ β < |(respS 0 ω 0 n 0 0).1 - lam.rho * n / 2|}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * t))) ∧
      lawTree lam n {ω | t * (n : ℝ) ^ β < |(respS 0 ω 0 n 0 0).2 - lam.rho * n / 2|}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * t)))

/-- The tail of the residual at a balanced source, lines 764-768. -/
def CritTail (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (β : ℝ), lam ∈ 𝓜 → 1 / 2 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ θ t : ℝ, 1 ≤ t →
      lawLeft lam {ω | t * (n : ℝ) ^ β < errZero lam θ ω n}
        ≤ ENNReal.ofReal (C * Real.exp (-(c * t)))

def CritTailStmt (𝓜 : Set Model) : Prop := NeedSourceChange 𝓜 → ZeroExit 𝓜 → TreeProb 𝓜 → CritTail 𝓜

/-- "These exponential tails give the bounds" (line 768), with nothing from the model. -/
def TailMomentStmt : Prop :=
  ∀ c C : ℝ, 0 < c → 0 < C → ∃ K : ℝ, 0 < K ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ),
      Measurable X → (∀ ω, 0 ≤ X ω) → ∀ σ : ℝ, 0 < σ →
      (∀ t : ℝ, 1 ≤ t → μ {ω | t * σ < X ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * t)))) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / (K * σ))) ∂μ ≤ 2

/-- The residual at zero input is at most `n`. -/
def ErrBound (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ, ∀ᵐ ω ∂lawLeft lam, errZero lam θ ω n ≤ n

def ErrBoundStmt (𝓜 : Set Model) : Prop := NeedSourceChange 𝓜 → NeedZeroBound 𝓜 → TreeProb 𝓜 → ErrBound 𝓜

/-- Line 768: the exponential tails give the bounds on `d_n`. -/
def CritOneStmt (𝓜 : Set Model) : Prop := LineShiftStmt 𝓜 → CritTail 𝓜 → TailMomentStmt → CritOne 𝓜

/-- "The supremum is a maximum" (line 749), and the moment at any level above `d_n`. -/
def NormAttain (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ n : ℕ, 1 ≤ n → 0 ≤ dNorm lam n ∧
    (∃ θ : ℝ, normExp (lawLeft lam) (fun ω => errZero lam θ ω n) = dNorm lam n) ∧
    ∀ θ v : ℝ, 0 < v → dNorm lam n ≤ v →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω n / v)) ∂lawLeft lam ≤ 2

def NormAttainStmt (𝓜 : Set Model) : Prop := LineShiftStmt 𝓜 → ErrBound 𝓜 → NormAttain 𝓜

/-- Lines 842-852 for a sequence of numbers. -/
def RecordAnalysisStmt : Prop :=
  ∀ d : ℕ → ℝ, (∀ n, 0 ≤ d n) →
    (∀ β : ℝ, 1 / 2 < β → ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → d n ≤ K * (n : ℝ) ^ β) →
    (∀ β : ℝ, β < 1 / 2 → ∀ K : ℝ, ∃ n : ℕ, 1 ≤ n ∧ K * (n : ℝ) ^ β < d n) →
    ∀ e M : ℝ, 0 < e → e < 1 / 4 → ∃ N : ℕ, 1 ≤ N ∧ M ≤ N ∧
      M ≤ d N * (1 / (N : ℝ)) ^ (1 / 2 - e) ∧
      ∀ m : ℕ, 1 ≤ m →
        d m ≤ d N * ((m : ℝ) / N) ^ (if m ≤ N then 1 / 2 - e else 1 / 2 + e)

def RecordsExistStmt (𝓜 : Set Model) : Prop := NormAttain 𝓜 → RecordAnalysisStmt → CritOne 𝓜 → RecordsExist 𝓜

def RecordsScaleHypStmt (𝓜 : Set Model) : Prop := NormAttain 𝓜 → RecordsScaleHyp 𝓜

/-- The rate `Q_n = n ^ (1/2 + o(1))` at the record length (lines 852 and 1227). -/
def RecordsRateStmt (𝓜 : Set Model) : Prop := CritOne 𝓜 → RecordsRate 𝓜

/-! ## B: the box bound (lines 778-806) -/

/-- The estimate on the box of radius `t D_n` about zero with threshold `C0 t Q_n`. -/
def BoxOriginAt (lam : Model) (Q : ℕ → ℝ) (n : ℕ) (C0 : ℝ) : Prop :=
  ∀ θ t : ℝ, 1 ≤ t →
    lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ t * bigD Q n ∧ |(c : ℝ)| ≤ t * bigD Q n ∧
        C0 * t * Q n < resAt lam θ ω 0 n a c}
      ≤ ENNReal.ofReal (Real.exp (-t))

/-- The body of `BoxBound` at one length. -/
def BoxMovedAt (lam : Model) (Q : ℕ → ℝ) (n : ℕ) (C H : ℝ) : Prop :=
  ∀ θ t p₁ p₂ : ℝ, 1 ≤ t → |p₁| ≤ H * t * bigD Q n → |p₂| ≤ H * t * bigD Q n →
    lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ H * t * bigD Q n ∧
        |(c : ℝ) - p₂| ≤ H * t * bigD Q n ∧
        C * (t + Real.log (2 + H)) * Q n < resAt lam θ ω 0 n a c}
      ≤ ENNReal.ofReal (Real.exp (-t))

/-- Lines 787-792: moving the box. -/
def MoveStmt (𝓜 : Set Model) : Prop :=
  ChangeOrigins 𝓜 → ∀ (lam : Model) (b B : ℝ), Consts 𝓜 lam b B → ∃ C1 : ℝ, 0 < C1 ∧
    ∀ H C0 : ℝ, 1 ≤ H → 1 ≤ C0 → ∃ Q0 : ℝ, ∀ (n : ℕ) (Q : ℕ → ℝ), 1 ≤ n →
      ScalesUpTo lam b B Q n → Q0 ≤ Q 1 → BoxOriginAt lam Q n C0 → BoxMovedAt lam Q n (C1 * C0) H

/-- There are no anchors: the event that some input of the box is not bracketed by two inputs,
close to it, at which the residual is small. -/
def anchorBad (lam : Model) (Q : ℕ → ℝ) (n : ℕ) (γ CA θ t : ℝ) : Set LineEnv :=
  {ω | ¬ ∀ a c : ℤ, |(a : ℝ)| ≤ t * bigD Q n → |(c : ℝ)| ≤ t * bigD Q n →
    ∃ a₀ c₀ a₁ c₁ : ℤ, a₀ ≤ a ∧ a ≤ a₁ ∧ c₀ ≤ c ∧ c ≤ c₁ ∧
      (a₁ : ℝ) - a₀ ≤ 4 * γ ^ 2 * t * bigD Q n ∧ (c₁ : ℝ) - c₀ ≤ 4 * γ ^ 2 * t * bigD Q n ∧
      |(a₀ : ℝ)| ≤ 3 * t * bigD Q n ∧ |(c₀ : ℝ)| ≤ 3 * t * bigD Q n ∧
      |(a₁ : ℝ)| ≤ 3 * t * bigD Q n ∧ |(c₁ : ℝ)| ≤ 3 * t * bigD Q n ∧
      resAt lam θ ω 0 n a₀ c₀ ≤ CA * (t + Real.log (2 / γ)) * Q n ∧
      resAt lam θ ω 0 n a₁ c₁ ≤ CA * (t + Real.log (2 / γ)) * Q n}

/-- Line 794: the anchors. -/
def AnchorGridStmt (𝓜 : Set Model) : Prop :=
  ChangeOrigins 𝓜 → ∀ (lam : Model) (b B : ℝ), Consts 𝓜 lam b B → ∃ CA : ℝ, 0 < CA ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ Q0 : ℝ, ∀ (n : ℕ) (Q : ℕ → ℝ), 2 / γ ≤ (n : ℝ) →
      ScalesUpTo lam b B Q n → Q0 ≤ Q 1 → ∀ θ t : ℝ, 1 ≤ t →
        lawLeft lam (anchorBad lam Q n γ CA θ t) ≤ ENNReal.ofReal (Real.exp (-t) / 3)

/-- Lines 796-805: the comparison with the anchors through the two end intervals. -/
def StepStmt (𝓜 : Set Model) : Prop :=
  LineSolveStmt 𝓜 → LineShiftStmt 𝓜 → LineCutStmt 𝓜 → OneSidedStmt 𝓜 →
  ∀ (lam : Model) (b B : ℝ), Consts 𝓜 lam b B → ∀ C1 CA : ℝ, 0 < C1 → 0 < CA →
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 8 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∃ Q0 : ℝ,
      ∀ (n : ℕ) (Q : ℕ → ℝ), 2 / γ ≤ (n : ℝ) → ScalesUpTo lam b B Q n → Q0 ≤ Q 1 →
        BoxMovedAt lam Q ⌊γ * n⌋₊ (C1 * γ ^ (-(b / 2))) (γ ^ (-10 : ℝ)) → ∀ θ t : ℝ, 1 ≤ t →
          lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ t * bigD Q n ∧ |(c : ℝ)| ≤ t * bigD Q n ∧
              γ ^ (-(b / 2)) * t * Q n < resAt lam θ ω 0 n a c}
            ≤ lawLeft lam (anchorBad lam Q n γ CA θ t)
              + ENNReal.ofReal (2 * Real.exp (-t) / 3)

/-- Line 805: the bounded lengths. -/
def SmallOriginStmt (𝓜 : Set Model) : Prop :=
  NeedCoarse 𝓜 → ∀ (lam : Model) (b B : ℝ), Consts 𝓜 lam b B → ∀ (n0 : ℕ) (C0 : ℝ), 1 ≤ C0 → ∃ Q0 : ℝ,
    ∀ (n : ℕ) (Q : ℕ → ℝ), 1 ≤ n → n ≤ n0 → ScalesUpTo lam b B Q n → Q0 ≤ Q 1 →
      BoxOriginAt lam Q n C0

/-- Lines 796-805: induction on the length. -/
def BoxBoundStmt (𝓜 : Set Model) : Prop :=
  MoveStmt 𝓜 → AnchorGridStmt 𝓜 → StepStmt 𝓜 → SmallOriginStmt 𝓜 → ChangeOrigins 𝓜 → NeedCoarse 𝓜 →
    LineSolveStmt 𝓜 → LineShiftStmt 𝓜 → LineCutStmt 𝓜 → OneSidedStmt 𝓜 → BoxBound 𝓜

/-! ## U: the exponential moments (lines 854-875) -/

/-- The input from the right at the cut after `s` sites of `(0, m]`. -/
noncomputable def cutC (lam : Model) (θ : ℝ) (ω : LineEnv) (m : ℕ) (a c : ℤ) (s : ℕ) : ℤ :=
  if s = m then c else (cutInt lam θ ω 0 s m a c).1

/-- The input from the left at the cut after `s` sites of `(0, m]`. -/
noncomputable def cutA (lam : Model) (θ : ℝ) (ω : LineEnv) (m : ℕ) (a c : ℤ) (s : ℕ) : ℤ :=
  if s = 0 then a else (cutInt lam θ ω 0 s m a c).1 - (cutInt lam θ ω 0 s m a c).2

/-- The largest residual on `(u, u+m]` over integer inputs of size at most `R`. -/
noncomputable def boxSup (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (R : ℝ) : ℝ :=
  (Finset.Icc (-⌊R⌋) ⌊R⌋ ×ˢ Finset.Icc (-⌊R⌋) ⌊R⌋).fold max 0
    fun p => resAt lam θ ω u m p.1 p.2

/-- The gluing identity `scale:eq:linear` (lines 572-585) as it is used at line 869. -/
def LinearGlueStmt (𝓜 : Set Model) : Prop :=
  GoodAE 𝓜 → Restriction → LineCutStmt 𝓜 → GlueLinear → ∀ lam : Model, lam ∈ 𝓜 → ∀ᵐ ω ∂lawLeft lam,
    ∀ (θ : ℝ) (m K : ℕ) (s : ℕ → ℕ),
    s 0 = 0 → s K = m → (∀ i < K, s i < s (i + 1)) → ∀ a c : ℤ,
      resAt lam θ ω 0 m a c ≤ 2 * ∑ i ∈ Finset.range K,
        resAt lam θ ω (s i) (s (i + 1) - s i)
          (cutA lam θ ω m a c (s i)) (cutC lam θ ω m a c (s (i + 1)))

/-- Line 861: the inputs at the `K` cuts. -/
def CutLocStmt (𝓜 : Set Model) : Prop :=
  LineSolveStmt 𝓜 → LineShiftStmt 𝓜 → LineCutStmt 𝓜 → BoxBound 𝓜 →
  ∀ (lam : Model) (b B : ℝ), Consts 𝓜 lam b B → ∃ C3 : ℝ, 0 < C3 ∧ ∀ K : ℕ, 2 ≤ K → ∃ Q0 : ℝ,
    ∀ (n : ℕ) (Q : ℕ → ℝ) (m : ℕ), ScalesUpTo lam b B Q n → Q0 ≤ Q 1 → 2 * K ≤ m → m ≤ n →
      ∀ θ t : ℝ, 1 ≤ t →
        lawLeft lam {ω | ∃ i ≤ K, C3 * K ^ 3 * t * bigD Q m < |(cutC lam θ ω m 0 0 (i * m / K) : ℝ)|
            ∨ C3 * K ^ 3 * t * bigD Q m < |(cutA lam θ ω m 0 0 (i * m / K) : ℝ)|}
          ≤ ENNReal.ofReal (Real.exp (-t))

/-- Lines 863-867: the largest residual on one of the `K` intervals. `C1` does not depend on
`K`. -/
def PieceSupStmt (𝓜 : Set Model) : Prop :=
  LineShiftStmt 𝓜 → BoxBound 𝓜 → ∀ (lam : Model) (b B : ℝ), Consts 𝓜 lam b B → ∀ C3 : ℝ, 0 < C3 →
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ K : ℕ, 2 ≤ K → ∃ Q0 : ℝ,
      ∀ (n : ℕ) (Q : ℕ → ℝ) (m : ℕ), ScalesUpTo lam b B Q n → Q0 ≤ Q 1 → 2 * K ≤ m → m ≤ n →
        ∀ θ t u : ℝ, 1 ≤ t → 1 ≤ u → ∀ i < K,
          lawLeft lam {ω | C1 * Q ((i + 1) * m / K - i * m / K)
                * (u + t / K ^ 2 + Real.log (2 + K))
              < boxSup lam θ ω (i * m / K : ℕ) ((i + 1) * m / K - i * m / K)
                  (C3 * K ^ 3 * t * bigD Q m)}
            ≤ ENNReal.ofReal (Real.exp (-u))

/-- "These are independent across `i`" (line 863). -/
def PieceIndepStmt (𝓜 : Set Model) : Prop :=
  LineShiftStmt 𝓜 → ∀ lam : Model, lam ∈ 𝓜 → ∀ (θ R : ℝ) (m K : ℕ),
    (∀ i : Fin K, Measurable fun ω =>
      boxSup lam θ ω (i.1 * m / K : ℕ) ((i.1 + 1) * m / K - i.1 * m / K) R) ∧
    iIndepFun (fun (i : Fin K) ω =>
      boxSup lam θ ω (i.1 * m / K : ℕ) ((i.1 + 1) * m / K - i.1 * m / K) R) (lawLeft lam)

/-- Lines 869-874. -/
def MomentStmt (𝓜 : Set Model) : Prop :=
  GoodAE 𝓜 → Restriction → LineShiftStmt 𝓜 → LineCutStmt 𝓜 → GlueLinear → LinearGlueStmt 𝓜 → CutLocStmt 𝓜 → PieceSupStmt 𝓜 → PieceIndepStmt 𝓜 →
    BoxBound 𝓜 → LineSolveStmt 𝓜 → UniformMoment 𝓜

/-! ## S: shooting and part 2 (lines 827-840) -/

/-- `Δ(j)` of line 817. -/
noncomputable def shootEnd (n : ℕ) (j : ℤ) (h h' : ℤ → ℤ) (ω : LineEnv) : ℤ :=
  dlt h h' 0 j j ω n

/-- Line 831: the two ends have the two signs. -/
def EndSignStmt (𝓜 : Set Model) : Prop :=
  ShiftTail 𝓜 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ lam : Model, lam ∈ 𝓜 → ∀ (n : ℕ), 1 ≤ n →
    ∀ h h' : ℤ → ℤ, (∀ l, |h' l - h l| ≤ 1) →
      lawLeft lam {ω | ¬ (shootEnd n (-(4 * n)) h h' ω < 0 ∧ 0 < shootEnd n (4 * n) h h' ω)}
        ≤ ENNReal.ofReal (C * Real.exp (-(c * n)))

/-- Line 833: `Δ (j+1) - Δ j` is geometric on `{1, 2, ...}` with mean `n + 1`. Only its
positivity and its upper tail are used. -/
def GapStmt (𝓜 : Set Model) : Prop :=
  GoodAE 𝓜 → ∀ lam : Model, lam ∈ 𝓜 → ∀ (n : ℕ) (j : ℤ) (h h' : ℤ → ℤ),
    (∀ᵐ ω ∂lawLeft lam, 0 < shootEnd n (j + 1) h h' ω - shootEnd n j h h' ω) ∧
    ∀ s : ℕ, lawLeft lam {ω | (s : ℤ) < shootEnd n (j + 1) h h' ω - shootEnd n j h h' ω}
      ≤ ENNReal.ofReal (((n : ℝ) / (n + 1)) ^ s)

/-- `critical:le:shoot` (lines 827-829). -/
def Shoot (𝓜 : Set Model) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ lam : Model, lam ∈ 𝓜 → ∀ (n : ℕ), 1 ≤ n →
    ∀ h h' : ℤ → ℤ, (∀ l, |h' l - h l| ≤ 1) → ∀ t : ℝ, 1 ≤ t → t ≤ n →
      lawLeft lam {ω | ¬ ∃ j : ℤ, |j| ≤ 4 * n ∧ |(shootEnd n j h h' ω : ℝ)| ≤ C * (n + 1) * t}
        ≤ ENNReal.ofReal (C * (n + 1) * Real.exp (-(c * t)))

def ShootStmt (𝓜 : Set Model) : Prop := GoodAE 𝓜 → EndSignStmt 𝓜 → GapStmt 𝓜 → ShiftTail 𝓜 → Shoot 𝓜

/-- Line 837: the number of terminal sleepers at zero source, under `P^L`. -/
def ZeroCount (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (β : ℝ), lam ∈ 𝓜 → 0 < β → β < 1 / 2 → HasBound lam β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ t : ℝ, 1 ≤ t → t ≤ n →
      lawLeft lam {ω | C * t * (n : ℝ) ^ β
          < |(respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 - lam.rho * n|}
        ≤ ENNReal.ofReal (C * (n + 1) * Real.exp (-(c * t)))

def ZeroCountStmt (𝓜 : Set Model) : Prop := WalkStmt 𝓜 → ShiftLaw 𝓜 → Shoot 𝓜 → BoxBound 𝓜 → LineShiftStmt 𝓜 → ZeroCount 𝓜

/-- Part 2 of the critical theorem on `1, ..., n` (paired.tex, lines 736-741): the count of the
whole interval about `lam.rho * n`, at every scale `n ^ β'` with `max β 0 < β' < 1 / 2`. -/
def CritTwoRow (𝓜 : Set Model) : Prop :=
  ∀ (lam : Model) (β β' : ℝ), lam ∈ 𝓜 → β < 1 / 2 → HasBound lam β → max β 0 < β' → β' < 1 / 2 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
      tailS lam n (seg 1 n) (lam.rho * n) (t * (n : ℝ) ^ β') ≤ C * Real.exp (-(c * t))

/-- Its statement. The walk takes a restriction step here, to pass to the infinite-volume limit;
on `1, ..., n` none is needed. -/
def CritTwoRowStmt (𝓜 : Set Model) : Prop := ZeroCount 𝓜 → NeedReturn 𝓜 → CritTwoRow 𝓜

end ArwHyper
