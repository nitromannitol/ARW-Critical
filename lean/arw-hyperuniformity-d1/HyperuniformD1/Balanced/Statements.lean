import HyperuniformD1.Statements
import HyperuniformD1.FirstBound.Statements
import HyperuniformD1.FirstBound.Source
import HyperuniformD1.Balanced.Scales
import HyperuniformD1.LimitFamily.Steps

/-!
Statements on balanced inputs, with the shift of the two stacks and the record scales.

`Need...` is what another part of the argument proves. A `...Stmt` is the conclusion of one step,
with what it may use as premises. `Balanced.Assembly` shows that these give the conclusions.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal

namespace ArwHyper

/-!
## Conclusions not already named

`BoxBound`, `UniformMoment`, `ChangeOrigins`, `PhaseChange` are in `LimitFamily.Inputs`, `WalkStmt`
in `FirstBound.Source`, `RecordsExist`, `RecordsScaleHyp`, `RecordsRate` in `Balanced.Scales`.
-/

/-- The critical theorem, part 1. -/
def CritOne : Prop := ∀ lam β : ℝ, 0 < lam → 1 / 2 < β → HasBound lam β

/-- The critical theorem, part 2, for the infinite-volume limit. -/
def CritTwo : Prop :=
  ∀ lam β β' : ℝ, 0 < lam → β < 1 / 2 → HasBound lam β → max β 0 < β' → β' < 1 / 2 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ →
      ∀ (x : ℤ) (n : ℕ), 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
        tailZ μ (seg x n) ((rhoC 1 lam : ℝ) * n) (t * (n : ℝ) ^ β') ≤ C * Real.exp (-(c * t))

/-! ## What the other parts give -/

/-- The first bound on `π_n`, for the prefixes of `[1, n]`, at the common scale `n ^ β`. -/
def NeedCount : Prop :=
  ∀ lam β : ℝ, 0 < lam → 1 / 2 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ t : ℝ, 1 ≤ t →
      tailV lam (seg 1 n) (seg 1 k) ((rhoC 1 lam : ℝ) * k) (t * (n : ℝ) ^ β)
        ≤ C * Real.exp (-(c * t))

/-- Restriction to a part under the limit law, for counts. -/
def NeedRestriction : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ →
    ∀ (x : ℤ) (n : ℕ), 1 ≤ n → ∀ m a : ℝ,
      tailZ μ (seg x n) m a ≤ C * n * Real.sqrt (tailV lam (seg 1 n) (seg 1 n) m a)

/--
The return comparison for the number of terminal sleepers, which is `F + G` at zero source and zero
input.
-/
def NeedReturn : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ m a : ℝ,
    tailV lam (seg 1 n) (seg 1 n) m a
      ≤ 2 * (lawLeft lam).real {ω | a < |(respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 - m|}
        + C * Real.exp (-(c * n))

/-!
## The shift of the two stacks

`ShiftId`, `ShiftLaw` and `ShiftTail` of `FirstBound.Source`.
-/

/-- All subintervals at once, from the identity at each origin. -/
def WalkAllStmt : Prop := GoodAE → ShiftId → WalkStmt

/-- The shift lemma with its tail, from the shift. -/
def ChangeOriginsStmt : Prop := GoodAE → ShiftId → ShiftLaw → ShiftTail → ChangeOrigins

/-- The change of phase, from the shift with `d = j = 0`. -/
def PhaseChangeStmt : Prop := WalkStmt → ShiftLaw → ShiftTail → PhaseChange

/-! ## From the statements on sampling and counts -/

def NeedCountStmt : Prop := FirstBoundLine → NeedCount

def NeedRestrictionStmt : Prop := RestrictLimit → NeedRestriction

def NeedReturnStmt : Prop := GoodAE → ZeroBound → ReturnIneq → NeedReturn

/-! ## A: the bounds at a balanced source and the records -/

/-- At zero source and zero input each response is near `ρ n / 2`. -/
def ZeroExitStmt : Prop :=
  SamplerPi → ZeroJoint → NeedCount → ∀ lam β : ℝ, 0 < lam → 1 / 2 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
      lawTree lam n {ω | t * (n : ℝ) ^ β < |(respS 0 ω 0 n 0 0).1 - (rhoC 1 lam : ℝ) * n / 2|}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * t))) ∧
      lawTree lam n {ω | t * (n : ℝ) ^ β < |(respS 0 ω 0 n 0 0).2 - (rhoC 1 lam : ℝ) * n / 2|}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * t)))

/-- What `ZeroExitStmt` concludes. -/
def ZeroExit : Prop :=
  ∀ lam β : ℝ, 0 < lam → 1 / 2 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 1 ≤ t →
      lawTree lam n {ω | t * (n : ℝ) ^ β < |(respS 0 ω 0 n 0 0).1 - (rhoC 1 lam : ℝ) * n / 2|}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * t))) ∧
      lawTree lam n {ω | t * (n : ℝ) ^ β < |(respS 0 ω 0 n 0 0).2 - (rhoC 1 lam : ℝ) * n / 2|}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * t)))

/-- The tail of the residual at a balanced source. -/
def CritTail : Prop :=
  ∀ lam β : ℝ, 0 < lam → 1 / 2 < β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ θ t : ℝ, 1 ≤ t →
      lawLeft lam {ω | t * (n : ℝ) ^ β < errZero lam θ ω n}
        ≤ ENNReal.ofReal (C * Real.exp (-(c * t)))

def CritTailStmt : Prop := NeedSourceChange → ZeroExit → TreeProb → CritTail

/-- "These exponential tails give the bounds", with nothing from the model. -/
def TailMomentStmt : Prop :=
  ∀ c C : ℝ, 0 < c → 0 < C → ∃ K : ℝ, 0 < K ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ),
      Measurable X → (∀ ω, 0 ≤ X ω) → ∀ σ : ℝ, 0 < σ →
      (∀ t : ℝ, 1 ≤ t → μ {ω | t * σ < X ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * t)))) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / (K * σ))) ∂μ ≤ 2

/-- The residual at zero input is at most `n`. -/
def ErrBound : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ, ∀ᵐ ω ∂lawLeft lam, errZero lam θ ω n ≤ n

def ErrBoundStmt : Prop := NeedSourceChange → NeedZeroBound → TreeProb → ErrBound

/-- The exponential tails give the bounds on `d_n`. -/
def CritOneStmt : Prop := LineShiftStmt → CritTail → TailMomentStmt → CritOne

/-- "The supremum is a maximum", and the moment at any level above `d_n`. -/
def NormAttain : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ n : ℕ, 1 ≤ n → 0 ≤ dNorm lam n ∧
    (∃ θ : ℝ, normExp (lawLeft lam) (fun ω => errZero lam θ ω n) = dNorm lam n) ∧
    ∀ θ v : ℝ, 0 < v → dNorm lam n ≤ v →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω n / v)) ∂lawLeft lam ≤ 2

def NormAttainStmt : Prop := LineShiftStmt → ErrBound → NormAttain

/-- For a sequence of numbers. -/
def RecordAnalysisStmt : Prop :=
  ∀ d : ℕ → ℝ, (∀ n, 0 ≤ d n) →
    (∀ β : ℝ, 1 / 2 < β → ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → d n ≤ K * (n : ℝ) ^ β) →
    (∀ β : ℝ, β < 1 / 2 → ∀ K : ℝ, ∃ n : ℕ, 1 ≤ n ∧ K * (n : ℝ) ^ β < d n) →
    ∀ e M : ℝ, 0 < e → e < 1 / 4 → ∃ N : ℕ, 1 ≤ N ∧ M ≤ N ∧
      M ≤ d N * (1 / (N : ℝ)) ^ (1 / 2 - e) ∧
      ∀ m : ℕ, 1 ≤ m →
        d m ≤ d N * ((m : ℝ) / N) ^ (if m ≤ N then 1 / 2 - e else 1 / 2 + e)

def RecordsExistStmt : Prop := NormAttain → RecordAnalysisStmt → CritOne → RecordsExist

def RecordsScaleHypStmt : Prop := NormAttain → RecordsScaleHyp

/-- The rate `Q_n = n ^ (1/2 + o(1))` at the record length. -/
def RecordsRateStmt : Prop := CritOne → RecordsRate

/-! ## B: the box bound -/

/-- The estimate on the box of radius `t D_n` about zero with threshold `C0 t Q_n`. -/
def BoxOriginAt (lam : ℝ) (Q : ℕ → ℝ) (n : ℕ) (C0 : ℝ) : Prop :=
  ∀ θ t : ℝ, 1 ≤ t →
    lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ t * bigD Q n ∧ |(c : ℝ)| ≤ t * bigD Q n ∧
        C0 * t * Q n < resAt lam θ ω 0 n a c}
      ≤ ENNReal.ofReal (Real.exp (-t))

/-- The body of `BoxBound` at one length. -/
def BoxMovedAt (lam : ℝ) (Q : ℕ → ℝ) (n : ℕ) (C H : ℝ) : Prop :=
  ∀ θ t p₁ p₂ : ℝ, 1 ≤ t → |p₁| ≤ H * t * bigD Q n → |p₂| ≤ H * t * bigD Q n →
    lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ H * t * bigD Q n ∧
        |(c : ℝ) - p₂| ≤ H * t * bigD Q n ∧
        C * (t + Real.log (2 + H)) * Q n < resAt lam θ ω 0 n a c}
      ≤ ENNReal.ofReal (Real.exp (-t))

/-- Moving the box. -/
def MoveStmt : Prop :=
  ChangeOrigins → ∀ lam b B : ℝ, Consts lam b B → ∃ C1 : ℝ, 0 < C1 ∧
    ∀ H C0 : ℝ, 1 ≤ H → 1 ≤ C0 → ∃ Q0 : ℝ, ∀ (n : ℕ) (Q : ℕ → ℝ), 1 ≤ n →
      ScalesUpTo lam b B Q n → Q0 ≤ Q 1 → BoxOriginAt lam Q n C0 → BoxMovedAt lam Q n (C1 * C0) H

/-- There are no anchors: the event that some input of the box is not bracketed by two inputs,
close to it, at which the residual is small. -/
def anchorBad (lam : ℝ) (Q : ℕ → ℝ) (n : ℕ) (γ CA θ t : ℝ) : Set LineEnv :=
  {ω | ¬ ∀ a c : ℤ, |(a : ℝ)| ≤ t * bigD Q n → |(c : ℝ)| ≤ t * bigD Q n →
    ∃ a₀ c₀ a₁ c₁ : ℤ, a₀ ≤ a ∧ a ≤ a₁ ∧ c₀ ≤ c ∧ c ≤ c₁ ∧
      (a₁ : ℝ) - a₀ ≤ 4 * γ ^ 2 * t * bigD Q n ∧ (c₁ : ℝ) - c₀ ≤ 4 * γ ^ 2 * t * bigD Q n ∧
      |(a₀ : ℝ)| ≤ 3 * t * bigD Q n ∧ |(c₀ : ℝ)| ≤ 3 * t * bigD Q n ∧
      |(a₁ : ℝ)| ≤ 3 * t * bigD Q n ∧ |(c₁ : ℝ)| ≤ 3 * t * bigD Q n ∧
      resAt lam θ ω 0 n a₀ c₀ ≤ CA * (t + Real.log (2 / γ)) * Q n ∧
      resAt lam θ ω 0 n a₁ c₁ ≤ CA * (t + Real.log (2 / γ)) * Q n}

/-- The anchors. -/
def AnchorGridStmt : Prop :=
  ChangeOrigins → ∀ lam b B : ℝ, Consts lam b B → ∃ CA : ℝ, 0 < CA ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ Q0 : ℝ, ∀ (n : ℕ) (Q : ℕ → ℝ), 2 / γ ≤ (n : ℝ) →
      ScalesUpTo lam b B Q n → Q0 ≤ Q 1 → ∀ θ t : ℝ, 1 ≤ t →
        lawLeft lam (anchorBad lam Q n γ CA θ t) ≤ ENNReal.ofReal (Real.exp (-t) / 3)

/-- The comparison with the anchors through the two end intervals. -/
def StepStmt : Prop :=
  LineSolveStmt → LineShiftStmt → LineCutStmt → OneSidedStmt →
  ∀ lam b B : ℝ, Consts lam b B → ∀ C1 CA : ℝ, 0 < C1 → 0 < CA →
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 8 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∃ Q0 : ℝ,
      ∀ (n : ℕ) (Q : ℕ → ℝ), 2 / γ ≤ (n : ℝ) → ScalesUpTo lam b B Q n → Q0 ≤ Q 1 →
        BoxMovedAt lam Q ⌊γ * n⌋₊ (C1 * γ ^ (-(b / 2))) (γ ^ (-10 : ℝ)) → ∀ θ t : ℝ, 1 ≤ t →
          lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ t * bigD Q n ∧ |(c : ℝ)| ≤ t * bigD Q n ∧
              γ ^ (-(b / 2)) * t * Q n < resAt lam θ ω 0 n a c}
            ≤ lawLeft lam (anchorBad lam Q n γ CA θ t)
              + ENNReal.ofReal (2 * Real.exp (-t) / 3)

/-- The bounded lengths. -/
def SmallOriginStmt : Prop :=
  NeedCoarse → ∀ lam b B : ℝ, Consts lam b B → ∀ (n0 : ℕ) (C0 : ℝ), 1 ≤ C0 → ∃ Q0 : ℝ,
    ∀ (n : ℕ) (Q : ℕ → ℝ), 1 ≤ n → n ≤ n0 → ScalesUpTo lam b B Q n → Q0 ≤ Q 1 →
      BoxOriginAt lam Q n C0

/-- Induction on the length. -/
def BoxBoundStmt : Prop :=
  MoveStmt → AnchorGridStmt → StepStmt → SmallOriginStmt → ChangeOrigins → NeedCoarse →
    LineSolveStmt → LineShiftStmt → LineCutStmt → OneSidedStmt → BoxBound

/-! ## U: the exponential moments -/

/-- The input from the right at the cut after `s` sites of `(0, m]`. -/
noncomputable def cutC (lam θ : ℝ) (ω : LineEnv) (m : ℕ) (a c : ℤ) (s : ℕ) : ℤ :=
  if s = m then c else (cutInt lam θ ω 0 s m a c).1

/-- The input from the left at the cut after `s` sites of `(0, m]`. -/
noncomputable def cutA (lam θ : ℝ) (ω : LineEnv) (m : ℕ) (a c : ℤ) (s : ℕ) : ℤ :=
  if s = 0 then a else (cutInt lam θ ω 0 s m a c).1 - (cutInt lam θ ω 0 s m a c).2

/-- The largest residual on `(u, u+m]` over integer inputs of size at most `R`. -/
noncomputable def boxSup (lam θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (R : ℝ) : ℝ :=
  (Finset.Icc (-⌊R⌋) ⌊R⌋ ×ˢ Finset.Icc (-⌊R⌋) ⌊R⌋).fold max 0
    fun p => resAt lam θ ω u m p.1 p.2

/-- The gluing identity the gluing identity as it is used. -/
def LinearGlueStmt : Prop :=
  GoodAE → Restriction → LineCutStmt → GlueLinear → ∀ lam : ℝ, 0 < lam → ∀ᵐ ω ∂lawLeft lam,
    ∀ (θ : ℝ) (m K : ℕ) (s : ℕ → ℕ),
    s 0 = 0 → s K = m → (∀ i < K, s i < s (i + 1)) → ∀ a c : ℤ,
      resAt lam θ ω 0 m a c ≤ 2 * ∑ i ∈ Finset.range K,
        resAt lam θ ω (s i) (s (i + 1) - s i)
          (cutA lam θ ω m a c (s i)) (cutC lam θ ω m a c (s (i + 1)))

/-- The inputs at the `K` cuts. -/
def CutLocStmt : Prop :=
  LineSolveStmt → LineShiftStmt → LineCutStmt → BoxBound →
  ∀ lam b B : ℝ, Consts lam b B → ∃ C3 : ℝ, 0 < C3 ∧ ∀ K : ℕ, 2 ≤ K → ∃ Q0 : ℝ,
    ∀ (n : ℕ) (Q : ℕ → ℝ) (m : ℕ), ScalesUpTo lam b B Q n → Q0 ≤ Q 1 → 2 * K ≤ m → m ≤ n →
      ∀ θ t : ℝ, 1 ≤ t →
        lawLeft lam {ω | ∃ i ≤ K, C3 * K ^ 3 * t * bigD Q m < |(cutC lam θ ω m 0 0 (i * m / K) : ℝ)|
            ∨ C3 * K ^ 3 * t * bigD Q m < |(cutA lam θ ω m 0 0 (i * m / K) : ℝ)|}
          ≤ ENNReal.ofReal (Real.exp (-t))

/-- The largest residual on one of the `K` intervals. `C1` does not depend on `K`. -/
def PieceSupStmt : Prop :=
  LineShiftStmt → BoxBound → ∀ lam b B : ℝ, Consts lam b B → ∀ C3 : ℝ, 0 < C3 →
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ K : ℕ, 2 ≤ K → ∃ Q0 : ℝ,
      ∀ (n : ℕ) (Q : ℕ → ℝ) (m : ℕ), ScalesUpTo lam b B Q n → Q0 ≤ Q 1 → 2 * K ≤ m → m ≤ n →
        ∀ θ t u : ℝ, 1 ≤ t → 1 ≤ u → ∀ i < K,
          lawLeft lam {ω | C1 * Q ((i + 1) * m / K - i * m / K)
                * (u + t / K ^ 2 + Real.log (2 + K))
              < boxSup lam θ ω (i * m / K : ℕ) ((i + 1) * m / K - i * m / K)
                  (C3 * K ^ 3 * t * bigD Q m)}
            ≤ ENNReal.ofReal (Real.exp (-u))

/-- "These are independent across `i`". -/
def PieceIndepStmt : Prop :=
  LineShiftStmt → ∀ lam : ℝ, 0 < lam → ∀ (θ R : ℝ) (m K : ℕ),
    (∀ i : Fin K, Measurable fun ω =>
      boxSup lam θ ω (i.1 * m / K : ℕ) ((i.1 + 1) * m / K - i.1 * m / K) R) ∧
    iIndepFun (fun (i : Fin K) ω =>
      boxSup lam θ ω (i.1 * m / K : ℕ) ((i.1 + 1) * m / K - i.1 * m / K) R) (lawLeft lam)

/-- . -/
def MomentStmt : Prop :=
  GoodAE → Restriction → LineShiftStmt → LineCutStmt → GlueLinear → LinearGlueStmt → CutLocStmt →
      PieceSupStmt → PieceIndepStmt →
    BoxBound → LineSolveStmt → UniformMoment

/-! ## S: shooting and part 2 -/

/-- `Δ(j)`. -/
noncomputable def shootEnd (n : ℕ) (j : ℤ) (h h' : ℤ → ℤ) (ω : LineEnv) : ℤ :=
  dlt h h' 0 j j ω n

/-- The two ends have the two signs. -/
def EndSignStmt : Prop :=
  ShiftTail → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ lam : ℝ, 0 < lam → ∀ (n : ℕ), 1 ≤ n →
    ∀ h h' : ℤ → ℤ, (∀ l, |h' l - h l| ≤ 1) →
      lawLeft lam {ω | ¬ (shootEnd n (-(4 * n)) h h' ω < 0 ∧ 0 < shootEnd n (4 * n) h h' ω)}
        ≤ ENNReal.ofReal (C * Real.exp (-(c * n)))

/--
`Δ (j+1) - Δ j` is geometric on `{1, 2, ...}` with mean `n + 1`. Only its positivity and its upper
tail are used.
-/
def GapStmt : Prop :=
  GoodAE → ∀ lam : ℝ, 0 < lam → ∀ (n : ℕ) (j : ℤ) (h h' : ℤ → ℤ),
    (∀ᵐ ω ∂lawLeft lam, 0 < shootEnd n (j + 1) h h' ω - shootEnd n j h h' ω) ∧
    ∀ s : ℕ, lawLeft lam {ω | (s : ℤ) < shootEnd n (j + 1) h h' ω - shootEnd n j h h' ω}
      ≤ ENNReal.ofReal (((n : ℝ) / (n + 1)) ^ s)

/-- The shooting lemma. -/
def Shoot : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ lam : ℝ, 0 < lam → ∀ (n : ℕ), 1 ≤ n →
    ∀ h h' : ℤ → ℤ, (∀ l, |h' l - h l| ≤ 1) → ∀ t : ℝ, 1 ≤ t → t ≤ n →
      lawLeft lam {ω | ¬ ∃ j : ℤ, |j| ≤ 4 * n ∧ |(shootEnd n j h h' ω : ℝ)| ≤ C * (n + 1) * t}
        ≤ ENNReal.ofReal (C * (n + 1) * Real.exp (-(c * t)))

def ShootStmt : Prop := GoodAE → EndSignStmt → GapStmt → ShiftTail → Shoot

/-- The number of terminal sleepers at zero source, under `P^L`. -/
def ZeroCount : Prop :=
  ∀ lam β : ℝ, 0 < lam → 0 < β → β < 1 / 2 → HasBound lam β → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ t : ℝ, 1 ≤ t → t ≤ n →
      lawLeft lam {ω | C * t * (n : ℝ) ^ β
          < |(respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 - (rhoC 1 lam : ℝ) * n|}
        ≤ ENNReal.ofReal (C * (n + 1) * Real.exp (-(c * t)))

def ZeroCountStmt : Prop := WalkStmt → ShiftLaw → Shoot → BoxBound → LineShiftStmt → ZeroCount

/-- . -/
def CritTwoStmt : Prop := ZeroCount → NeedReturn → NeedRestriction → CritTwo

end ArwHyper
