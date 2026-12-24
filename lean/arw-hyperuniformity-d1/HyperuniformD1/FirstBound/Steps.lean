import HyperuniformD1.FirstBound.Statements

/-!
The statements from which the first bound is assembled.

Each of them lists what it may use and then what it has to prove. `FirstBound.Assembly` shows that
together they give everything that this part hands to the later parts.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-! ## Two intermediate statements of the induction step -/

/--
The anchors for the bounded lengths: off probability `exp (-t) / 3`, every input of the box about
zero lies between two inputs, at distance at most `2 θ² t D_n`, at which the error is of order `(t +
log (2 / θ)) Q_n`.
-/
def Anchors : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ Ca : ℝ, 0 < Ca ∧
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

/--
The comparison for one environment: the inside input of an anchor lies in the window of radius `R2`
about the deterministic centre, and the one-sided comparison gives the error between the anchors.
-/
def DetStep : Prop :=
  ∀ ω, SolEnv ω → ∀ (lam : ℝ) (n r : ℕ), 1 ≤ r → r ≤ n → ∀ R1 R2 δ0 E1 E2 : ℝ,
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

/-- The first clause of `Boxes`: the cut inputs are located. -/
def BoxesLocated : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ K : ℕ, 2 ≤ K → ∃ (A1 : ℝ) (N0 : ℕ), ∀ A : ℝ, A1 ≤ A → ∀ N : ℕ, N0 ≤ N →
      Record lam β A N → ∀ t : ℝ, 1 ≤ t →
        lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ)| ≤ bigD (Qs β A) N ∧ |(c : ℝ)| ≤ bigD (Qs β A) N ∧
            ∃ i < K,
            C * (K : ℝ) ^ 3 * t * bigD (Qs β A) N
              < bigger (((cutR 0 ω 0 N a c (cutAt N K i) : ℝ),
                  (cutL 0 ω 0 N a c (cutAt N K (i + 1)) : ℝ)) - centre lam N K i)}
          ≤ ENNReal.ofReal (Real.exp (-t))

/-- The second clause of `Boxes`, for the radius of any constant `C`. -/
def BoxesSup : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∀ C : ℝ, 0 < C →
    ∀ H : ℝ, 1 ≤ H → ∃ C2 : ℝ, 0 < C2 ∧ ∀ K : ℕ, 2 ≤ K →
      ∃ (A1 : ℝ) (N0 : ℕ), ∀ A : ℝ, A1 ≤ A → ∀ N : ℕ, N0 ≤ N → Record lam β A N →
        ∀ i < K, ∀ t v : ℝ, 1 ≤ t → (t ≤ H * N / Qs β A N ∨ t ≤ 100 * Real.log (2 + K)) → 1 ≤ v →
          lawLeft lam (boxBad lam (cutAt N K i) (cutAt N K (i + 1) - cutAt N K i)
              (centre lam N K i) (C * (K : ℝ) ^ 3 * t * bigD (Qs β A) N + bigD (Qs β A) N)
              (C2 * Qs β A (cutAt N K (i + 1) - cutAt N K i)
                * (v + Real.log (2 + K) + Real.log (2 + t))))
            ≤ ENNReal.ofReal (Real.exp (-v))

/--
Off a small probability the average of each response lies between the response at the shifted copy,
which is the response at the upper anchor, and the response at the lower anchor zero.
-/
def AvgSandwich : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ C : ℝ, 0 < C ∧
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
def VarSide (sel : ℝ × ℝ → ℝ) : Prop :=
  ∃ Cs : ℝ, 0 < Cs ∧ ∀ lam : ℝ, 0 < lam → ∀ (h : ℤ → ℤ) (n K : ℕ) (s : ℕ → ℕ), s 0 = 0 → s K = n →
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

/-! ## A. The line -/

def P1_SolAE : Prop := LeastOnLine → SolAE
def P1_Pinned : Prop := PinnedAE
def P1_Meas : Prop := OutMeas ∧ RespOut
def P1_Mono : Prop := LeastOnLine → MonoSol
def P1_Restriction : Prop := LeastOnLine → RestrictionSol
def P1_Glue : Prop := LeastOnLine → GlueSol
def P1_Translate : Prop := Translate
def P1_Zero : Prop := LeastOnLine → ZeroSol

/-! ## B. The tree law and the walks -/

def P1_TreeProb : Prop := TreeProb
def P1_TreeSelected : Prop := TreeSelected
def P1_Sampler : Prop := LeastOnLine → SolAE → TreeSelected → SamplerPi
def P1_ZeroJoint : Prop := LeastOnLine → SolAE → OutMeas → ZeroSol → TreeSelected → SamplerPi →
  WalkMGF → ZeroJoint
def P1_WalkMaps : Prop := LeastOnLine → SolAE → WalkPreserve ∧ WalkAdd
def P1_WalkChange : Prop := LeastOnLine → SolAE → WalkAdd → WalkChange
def P1_WalkMGF : Prop := LeastOnLine → SolAE → WalkMGF
def P1_Hoeffding : Prop := WalkPreserve → WalkMGF → WalkHoeffding
def P1_Bernstein : Prop := WalkMGF → WalkBernstein
def P1_CoarseTree : Prop := SolAE → OutMeas → ZeroSol → WalkPreserve → WalkAdd → WalkChange →
  WalkHoeffding → WalkBernstein → CoarseTree
def P1_CoarseLeft : Prop := TreeProb → CoarseTree → CoarseLeft ∧ NeedCoarse
def P1_Coarse : Prop := SolAE → OutMeas → ZeroSol → WalkPreserve → WalkAdd → WalkChange →
  WalkBernstein → TreeProb → Coarse
def P1_SourceChange : Prop :=
  LeastOnLine → SolAE → WalkPreserve → WalkAdd → WalkChange → WalkHoeffding → NeedSourceChange

/-! ## C. The induction about the origin -/

def P1_OneSide : Prop := MonoSol → RestrictionSol → OneSide
def P1_MoveBox : Prop := SolAE → PinnedAE → OutMeas → ZeroSol → Translate →
  ShiftId → ShiftLaw → ShiftTail → MoveBox
def P1_SmallLengths : Prop := OutMeas → Coarse → SmallLengths
def P1_Anchors : Prop := SolAE → PinnedAE → OutMeas → ZeroSol →
  ShiftId → ShiftLaw → ShiftTail → Anchors
def P1_DetStep : Prop := RestrictionSol → MonoSol → OneSide → DetStep
def P1_OriginStep : Prop := SolAE → OutMeas → ZeroSol → Translate → MoveBox → Anchors →
  DetStep → OriginStep
def P1_Uniform : Prop := SmallLengths → OriginStep → MoveBox → Uniform

/-! ## D. Records, boxes, the stronger moment -/

def P1_Records : Prop := SolAE → OutMeas → ZeroSol → Records
def P1_BoxesLocated : Prop := SolAE → OutMeas → ZeroSol → Translate → MonoSol → RestrictionSol →
  Uniform → BoxesLocated
def P1_BoxesSup : Prop := SolAE → OutMeas → ZeroSol → Translate → Uniform → BoxesSup
def P1_Linear : Prop := GlueLinear
def P1_Strong : Prop := SolAE → OutMeas → ZeroSol → Translate → RestrictionSol → Boxes →
  GlueLinear → StrongMoment
def P1_AvgSandwich : Prop := SolAE → PinnedAE → ZeroSol → OneSide → ShiftId → ShiftTail →
  Uniform → BoxesLocated → BoxesSup → AvgSandwich
def P1_Average : Prop := SolAE → PinnedAE → OutMeas → ZeroSol → ShiftId → ShiftLaw → Uniform →
  AvgSandwich → AverageClose

/-! ## E. Revealing the intervals -/

def P1_Reveal : Prop := RevealVar
def P1_StepRight : Prop := MonoSol → RestrictionSol → GlueSol → StepRight
def P1_StepLeft : Prop := MonoSol → RestrictionSol → GlueSol → StepLeft
def P1_VarRight : Prop := SolAE → PinnedAE → OutMeas → Translate → RestrictionSol →
  ShiftId → ShiftLaw → ShiftTail → RevealVar → StepRight → VarSide Prod.snd
def P1_VarLeft : Prop := SolAE → PinnedAE → OutMeas → Translate → RestrictionSol →
  ShiftId → ShiftLaw → ShiftTail → RevealVar → StepLeft → VarSide Prod.fst
def P1_VarSmall : Prop := SolAE → OutMeas → ZeroSol → Uniform → Boxes → VarBound → VarSmall
def P1_NoRecord : Prop := SolAE → OutMeas → ZeroSol → StrongMoment → AverageClose → VarSmall →
  NoRecord

/-! ## F. The return to the stationary law and restriction -/

def P1_BackArrow : Prop := LeastOnLine → SolAE → PinnedAE → TreeSelected → BackArrow
def P1_EmptyHalf : Prop := LeastOnLine → SamplerPi → EmptyHalf
def P1_Count : Prop := SolAE → PinnedAE → OutMeas → ZeroSol → SamplerPi → ReturnIneq →
  FinalNorm → CountBound
def P1_Product : Prop := LeastOnLine → SolAE → Translate → RestrictionSol → TreeProb →
  TreeSelected → SamplerPi → BlockProduct
def P1_RestrictLimit : Prop := BlockProduct → RestrictLimit
def P1_RestrictFinite : Prop := RestrictLimit → RestrictFinite
def P1_Density : Prop := DensityId
def P1_FirstBound : Prop := CountBound → RestrictFinite → RestrictLimit → DensityId →
  FirstBoundLine

end ArwHyper
