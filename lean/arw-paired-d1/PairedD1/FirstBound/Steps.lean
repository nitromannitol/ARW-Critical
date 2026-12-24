/-
The steps of sections 3 and 4 (lines 296-721). Definitions and statements.

Each `P1_...` is one step: what it may use, then what it has to prove.
-/

import PairedD1.Common.FirstBound

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-! ## Two intermediate statements of the induction step (lines 517-528) -/

/-- The anchors of Step 7, lines 517-521: off probability `exp (-t) / 3`, every input of the box
about zero lies between two inputs, at distance at most `2 θ² t D_n`, at which the error is of
order `(t + log (2 / θ)) Q_n`. -/
def Anchors (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ Ca : ℝ, 0 < Ca ∧
    ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ A1 : ℝ, 1 ≤ A1 ∧ ∀ A : ℝ, A1 ≤ A → ∀ N n : ℕ,
      IndHyp lam β A N → 1 ≤ n → n ≤ N → ∀ t : ℝ, 1 ≤ t →
        lawLeft lam {ω | ¬ ∀ a c : ℤ,
            |(a : ℝ)| ≤ t * bigD (Qs β A) n → |(c : ℝ)| ≤ t * bigD (Qs β A) n →
            (∃ a0 c0 : ℤ, a0 ≤ a ∧ c0 ≤ c ∧
              (a : ℝ) - a0 ≤ 2 * θ ^ 2 * t * bigD (Qs β A) n ∧
              (c : ℝ) - c0 ≤ 2 * θ ^ 2 * t * bigD (Qs β A) n ∧
              errS lam ω 0 n a0 c0 ≤ Ca * (t + Real.log (2 / θ)) * Qs β A n) ∧
            (∃ a1 c1 : ℤ, a ≤ a1 ∧ c ≤ c1 ∧
              (a1 : ℝ) - a ≤ 2 * θ ^ 2 * t * bigD (Qs β A) n ∧
              (c1 : ℝ) - c ≤ 2 * θ ^ 2 * t * bigD (Qs β A) n ∧
              errS lam ω 0 n a1 c1 ≤ Ca * (t + Real.log (2 / θ)) * Qs β A n)}
          ≤ ENNReal.ofReal (Real.exp (-t) / 3)

/-- The comparison of lines 523-526 for one environment: the inside input of an anchor lies in
the window of radius `R2` about the deterministic centre, and `scale:eq:oneside` gives the error
between the anchors. -/
def DetStep : Prop :=
  ∀ ω, SolEnv ω → ∀ (lam : Model) (n r : ℕ), 1 ≤ r → r ≤ n → ∀ R1 R2 δ0 E1 E2 : ℝ,
    0 ≤ δ0 → 0 ≤ E1 → 0 ≤ E2 → E1 + E2 < (R2 - 3 * R1 - 1) / (r + 1) →
    (∀ a v : ℤ, |(a : ℝ)| ≤ R1 → |(v : ℝ) - (r + 1) * (fmean lam r - fmean lam n)| ≤ R2 →
      errS lam ω 0 r a v ≤ E2) →
    (∀ v c : ℤ, |(v : ℝ) - (r + 1) * (gmean lam r - gmean lam n)| ≤ R2 → |(c : ℝ)| ≤ R1 →
      errS lam ω (n - r : ℕ) r v c ≤ E2) →
    ∀ a c a0 c0 a1 c1 : ℤ, a0 ≤ a → a ≤ a1 → c0 ≤ c → c ≤ c1 →
      (a : ℝ) - a0 ≤ δ0 → (a1 : ℝ) - a ≤ δ0 → (c : ℝ) - c0 ≤ δ0 → (c1 : ℝ) - c ≤ δ0 →
      |(a0 : ℝ)| ≤ R1 → |(c0 : ℝ)| ≤ R1 → |(a1 : ℝ)| ≤ R1 → |(c1 : ℝ)| ≤ R1 →
      errS lam ω 0 n a0 c0 ≤ E1 → errS lam ω 0 n a1 c1 ≤ E1 →
      errS lam ω 0 n a c ≤ E1 + 2 * E2 + 3 * δ0 / (r + 1)

/-! ## Intermediate statements of the longer lemmas -/

/-- The first clause of `Boxes`, lines 557-563: the cut inputs are located. -/
def BoxesLocated (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ K : ℕ, 2 ≤ K → ∃ (A1 : ℝ) (N0 : ℕ), ∀ A : ℝ, A1 ≤ A → ∀ N : ℕ, N0 ≤ N →
      Record lam β A N → ∀ t : ℝ, 1 ≤ t →
        lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ bigD (Qs β A) N ∧ |(c : ℝ)| ≤ bigD (Qs β A) N ∧ ∃ i < K,
            C * (K : ℝ) ^ 3 * t * bigD (Qs β A) N
              < bigger (((cutR 0 ω 0 N a c (cutAt N K i) : ℝ),
                  (cutL 0 ω 0 N a c (cutAt N K (i + 1)) : ℝ)) - centre lam N K i)}
          ≤ ENNReal.ofReal (Real.exp (-t))

/-- The second clause of `Boxes`, lines 564-572, for the radius of any constant `C`. -/
def BoxesSup (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∀ C : ℝ, 0 < C →
    ∀ H : ℝ, 1 ≤ H → ∃ C2 : ℝ, 0 < C2 ∧ ∀ K : ℕ, 2 ≤ K →
      ∃ (A1 : ℝ) (N0 : ℕ), ∀ A : ℝ, A1 ≤ A → ∀ N : ℕ, N0 ≤ N → Record lam β A N →
        ∀ i < K, ∀ t v : ℝ, 1 ≤ t → (t ≤ H * N / Qs β A N ∨ t ≤ 100 * Real.log (2 + K)) → 1 ≤ v →
          lawLeft lam (boxBad lam (cutAt N K i) (cutAt N K (i + 1) - cutAt N K i)
              (centre lam N K i) (C * (K : ℝ) ^ 3 * t * bigD (Qs β A) N + bigD (Qs β A) N)
              (C2 * Qs β A (cutAt N K (i + 1) - cutAt N K i)
                * (v + Real.log (2 + K) + Real.log (2 + t))))
            ≤ ENNReal.ofReal (Real.exp (-v))

/-- Lines 610-622: off a small probability the average of each response lies between the
response at the shifted copy, which is the response at the upper anchor, and the response at the
lower anchor zero. -/
def AvgSandwich (𝓜 : Set Model) : Prop :=
  ∀ lam : Model, lam ∈ 𝓜 → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∃ (A1 : ℝ) (N0 : ℕ), ∀ A : ℝ, A1 ≤ A → ∀ N : ℕ, N0 ≤ N →
      Record lam β A N →
        let K : ℝ := ⌈δ ^ (-(1 / 2 : ℝ))⌉
        let W : ℕ := ⌊δ * bigD (Qs β A) N⌋₊
        let T : LineEnv → LineEnv := shiftEnv 0 0 0 N ⌈2 * δ * bigD (Qs β A) N⌉ 0
        let ε : ℝ := C * (δ * K + K ^ (-β) * Real.log (2 + K)) * Qs β A N
        lawLeft lam {ω | ¬ (((respS 0 (T ω) 0 N 0 0).1 - ε ≤ (avgS 0 ω N W).1 ∧
              (avgS 0 ω N W).1 ≤ (respS 0 ω 0 N 0 0).1 + ε) ∧
            ((respS 0 (T ω) 0 N 0 0).2 - ε ≤ (avgS 0 ω N W).2 ∧
              (avgS 0 ω N W).2 ≤ (respS 0 ω 0 N 0 0).2 + ε))}
          ≤ ENNReal.ofReal (C * (2 + K) ^ (-10 : ℝ))

/-- `VarBound` for one of the two responses, with half of the constant. -/
def VarSide (𝓜 : Set Model) (sel : ℝ × ℝ → ℝ) : Prop :=
  ∃ Cs : ℝ, 0 < Cs ∧ ∀ lam : Model, lam ∈ 𝓜 → ∀ (h : ℤ → ℤ) (n K : ℕ) (s : ℕ → ℕ), s 0 = 0 → s K = n →
    (∀ i < K, s i < s (i + 1)) → ∀ (E : ℕ → ℤ), (∀ i < K, 1 ≤ E i) → ∀ (W D : ℕ) (t : ℝ), 1 ≤ t →
    ∀ (p : ℕ → ℝ × ℝ) (r : ℝ) (e : ℕ → ℝ × ℝ) (h0 : ℝ × ℝ) (q M : ℝ), 0 ≤ q → 0 ≤ M →
    (∀ i < K, Cs * ((n + 1) * Real.sqrt (30 * t * E i) + n * t)
      ≤ ((s (i + 1) - s i : ℕ) + 1) * E i) →
    (∀ i < K, (W : ℤ) + 30 * (n + 1) * E i ≤ D) →
    (∀ i < K, lawLeft lam {σ | ¬ GoodBlock h σ n (s i) (s (i + 1) - s i) (E i) (p i) r (e i) W}
      ≤ ENNReal.ofReal q) →
    ∫⁻ σ, ENNReal.ofReal (supDev h σ n D h0 ^ 4) ∂lawLeft lam ≤ ENNReal.ofReal (M ^ 4) →
    ∫ σ, (sel (avgS h σ n W) - ∫ τ, sel (avgS h τ n W) ∂lawLeft lam) ^ 2 ∂lawLeft lam
      ≤ ∑ i ∈ Finset.range K, 2000 * ((E i : ℝ) ^ 2
          + ((n + 1) * E i / (W + 1)) ^ 2 * M ^ 2 + Real.sqrt (q + Real.exp (-t)) * M ^ 2)

/-! ## A. The line (lines 296-416) -/

def P1_SolAE (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → SolAE 𝓜
def P1_Pinned (𝓜 : Set Model) : Prop := PinnedAE 𝓜
def P1_Meas : Prop := OutMeas ∧ RespOut
def P1_Mono (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → MonoSol
def P1_Restriction (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → RestrictionSol
def P1_Glue (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → GlueSol
def P1_Translate (𝓜 : Set Model) : Prop := Translate 𝓜
def P1_Zero (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → ZeroSol

/-! ## B. The tree law and the walks (lines 320-356, 449-464) -/

def P1_TreeProb (𝓜 : Set Model) : Prop := TreeProb 𝓜
def P1_TreeSelected (𝓜 : Set Model) : Prop := TreeSelected 𝓜
def P1_Sampler (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → SolAE 𝓜 → TreeSelected 𝓜 → SamplerPi 𝓜
def P1_ZeroJoint (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → SolAE 𝓜 → OutMeas → ZeroSol → TreeSelected 𝓜 → SamplerPi 𝓜 →
  WalkMGF 𝓜 → ZeroJoint 𝓜
def P1_WalkMaps (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → SolAE 𝓜 → WalkPreserve 𝓜 ∧ WalkAdd 𝓜
def P1_WalkChange (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → SolAE 𝓜 → WalkAdd 𝓜 → WalkChange 𝓜
def P1_WalkMGF (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → SolAE 𝓜 → WalkMGF 𝓜
def P1_Hoeffding (𝓜 : Set Model) : Prop := WalkPreserve 𝓜 → WalkMGF 𝓜 → WalkHoeffding 𝓜
def P1_Bernstein (𝓜 : Set Model) : Prop := WalkMGF 𝓜 → WalkBernstein 𝓜
def P1_CoarseTree (𝓜 : Set Model) : Prop := SolAE 𝓜 → OutMeas → ZeroSol → WalkPreserve 𝓜 → WalkAdd 𝓜 → WalkChange 𝓜 →
  WalkHoeffding 𝓜 → WalkBernstein 𝓜 → CoarseTree 𝓜
def P1_CoarseLeft (𝓜 : Set Model) : Prop := TreeProb 𝓜 → CoarseTree 𝓜 → CoarseLeft 𝓜 ∧ NeedCoarse 𝓜
def P1_Coarse (𝓜 : Set Model) : Prop := SolAE 𝓜 → OutMeas → ZeroSol → WalkPreserve 𝓜 → WalkAdd 𝓜 → WalkChange 𝓜 →
  WalkBernstein 𝓜 → TreeProb 𝓜 → Coarse 𝓜
def P1_SourceChange (𝓜 : Set Model) : Prop :=
  LeastOnLine 𝓜 → SolAE 𝓜 → WalkPreserve 𝓜 → WalkAdd 𝓜 → WalkChange 𝓜 → WalkHoeffding 𝓜 → NeedSourceChange 𝓜

/-! ## C. The induction about the origin (lines 466-530) -/

def P1_OneSide : Prop := MonoSol → RestrictionSol → OneSide
def P1_MoveBox (𝓜 : Set Model) : Prop := SolAE 𝓜 → PinnedAE 𝓜 → OutMeas → ZeroSol → Translate 𝓜 →
  ShiftId → ShiftLaw 𝓜 → ShiftTail 𝓜 → MoveBox 𝓜
def P1_SmallLengths (𝓜 : Set Model) : Prop := OutMeas → Coarse 𝓜 → SmallLengths 𝓜
def P1_Anchors (𝓜 : Set Model) : Prop := SolAE 𝓜 → PinnedAE 𝓜 → OutMeas → ZeroSol →
  ShiftId → ShiftLaw 𝓜 → ShiftTail 𝓜 → Anchors 𝓜
def P1_DetStep : Prop := RestrictionSol → MonoSol → OneSide → DetStep
def P1_OriginStep (𝓜 : Set Model) : Prop := SolAE 𝓜 → OutMeas → ZeroSol → Translate 𝓜 → MoveBox 𝓜 → Anchors 𝓜 →
  DetStep → OriginStep 𝓜
def P1_Uniform (𝓜 : Set Model) : Prop := SmallLengths 𝓜 → OriginStep 𝓜 → MoveBox 𝓜 → Uniform 𝓜

/-! ## D. Records, boxes, the stronger moment (lines 533-624) -/

def P1_Records (𝓜 : Set Model) : Prop := SolAE 𝓜 → OutMeas → ZeroSol → Records 𝓜
def P1_BoxesLocated (𝓜 : Set Model) : Prop := SolAE 𝓜 → OutMeas → ZeroSol → Translate 𝓜 → MonoSol → RestrictionSol →
  Uniform 𝓜 → BoxesLocated 𝓜
def P1_BoxesSup (𝓜 : Set Model) : Prop := SolAE 𝓜 → OutMeas → ZeroSol → Translate 𝓜 → Uniform 𝓜 → BoxesSup 𝓜
def P1_Linear : Prop := GlueLinear
def P1_Strong (𝓜 : Set Model) : Prop := SolAE 𝓜 → OutMeas → ZeroSol → Translate 𝓜 → RestrictionSol → Boxes 𝓜 →
  GlueLinear → StrongMoment 𝓜
def P1_AvgSandwich (𝓜 : Set Model) : Prop := SolAE 𝓜 → PinnedAE 𝓜 → ZeroSol → OneSide → ShiftId → ShiftTail 𝓜 →
  Uniform 𝓜 → BoxesLocated 𝓜 → BoxesSup 𝓜 → AvgSandwich 𝓜
def P1_Average (𝓜 : Set Model) : Prop := SolAE 𝓜 → PinnedAE 𝓜 → OutMeas → ZeroSol → ShiftId → ShiftLaw 𝓜 → Uniform 𝓜 →
  AvgSandwich 𝓜 → AverageClose 𝓜

/-! ## E. Revealing the intervals (lines 626-695) -/

def P1_Reveal : Prop := RevealVar
def P1_StepRight : Prop := MonoSol → RestrictionSol → GlueSol → StepRight
def P1_StepLeft : Prop := MonoSol → RestrictionSol → GlueSol → StepLeft
def P1_VarRight (𝓜 : Set Model) : Prop := SolAE 𝓜 → PinnedAE 𝓜 → OutMeas → Translate 𝓜 → RestrictionSol →
  ShiftId → ShiftLaw 𝓜 → ShiftTail 𝓜 → RevealVar → StepRight → VarSide 𝓜 Prod.snd
def P1_VarLeft (𝓜 : Set Model) : Prop := SolAE 𝓜 → PinnedAE 𝓜 → OutMeas → Translate 𝓜 → RestrictionSol →
  ShiftId → ShiftLaw 𝓜 → ShiftTail 𝓜 → RevealVar → StepLeft → VarSide 𝓜 Prod.fst
def P1_VarSmall (𝓜 : Set Model) : Prop := SolAE 𝓜 → OutMeas → ZeroSol → Uniform 𝓜 → Boxes 𝓜 → VarBound 𝓜 → VarSmall 𝓜
def P1_NoRecord (𝓜 : Set Model) : Prop := SolAE 𝓜 → OutMeas → ZeroSol → StrongMoment 𝓜 → AverageClose 𝓜 → VarSmall 𝓜 →
  NoRecord 𝓜

/-! ## F. The return to the stationary law and restriction (lines 358-388, 697-721) -/

def P1_BackArrow (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → SolAE 𝓜 → PinnedAE 𝓜 → TreeSelected 𝓜 → BackArrow 𝓜
def P1_EmptyHalf (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → SamplerPi 𝓜 → EmptyHalf 𝓜
def P1_Count (𝓜 : Set Model) : Prop := SolAE 𝓜 → PinnedAE 𝓜 → OutMeas → ZeroSol → SamplerPi 𝓜 → ReturnIneq 𝓜 →
  FinalNorm 𝓜 → CountBound 𝓜
def P1_Product (𝓜 : Set Model) : Prop := LeastOnLine 𝓜 → SolAE 𝓜 → Translate 𝓜 → RestrictionSol → TreeProb 𝓜 →
  TreeSelected 𝓜 → SamplerPi 𝓜 → BlockProduct 𝓜
end ArwHyper
