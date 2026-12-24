/-
Spread on the line. The definitions of the public chain for `d ≥ 2`, copied by `mkforms.py`, with
`1 ≤ d` for `2 ≤ d` and `gBound d m` for `Real.log (2 * m)`. `gBound d m` is `m` for `d = 1` and
`log (2m)` for `d ≥ 2` (ArwStacks/Sides.lean). In `T5cond` and in the clause (T5) of `Pde`, "for all `j`"
is "for all large `j`" (`T5condLarge`, `PdeLarge`). Nothing else is changed. A comment names the source.
-/
import Spread.Pieces
import ArwPoint.PiecesB
import HighDim.Ident.Pieces
import ArwStacks.Sides

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwSpread
  ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SpreadLine

/-! ## Walk on the cubes and the Green function -/

/-- `WalkConc`, arw-point-source/ArwPoint/StatementsA.lean:53. -/
def WalkConcAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∃ c : ℝ, 0 < c ∧
    ∀ m : ℕ, 1 ≤ m → ∀ (z : Site d) (h : Site d → ℕ) (j : ArwDensity.shift d z (cube d m))
      (t : ℝ), 0 < t →
      let w := meanVisits d (ArwDensity.shift d z (cube d m)) h j
      arrowMeasure d {a | ∀ n : ℕ, walkOdo d (ArwDensity.shift d z (cube d m)) h a j = n →
          t ≤ |(n : ℝ) - w|}
        ≤ ENNReal.ofReal (2 * Real.exp (-c * t ^ 2 / (gBound d m * (w + t))))

/-- `WalkParity`, arw-point-source/ArwPoint/StatementsA.lean:63. -/
def WalkParityAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∃ c : ℝ, 0 < c ∧
    ∀ m : ℕ, 1 ≤ m → ∀ (z : Site d) (h : Site d → ℕ) (b : ℝ), 0 < b →
      let Q := ArwDensity.shift d z (cube d m)
      (∀ j : Q, b ≤ meanVisits d Q h j) → ∀ β : Q → Bool,
      arrowMeasure d {a | ∀ j : Q, (walkOdo d Q h a j).toNat % 2 = (β j).toNat}
        ≤ ENNReal.ofReal ((1 / 2) ^ Q.card *
            (2 + 2 ^ Q.card * Real.exp (-c * b / gBound d m)))

/-- `HighARW`, arw-point-source/ArwPoint/StatementsA.lean:75. -/
def HighARWAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∃ c : ℝ, 0 < c ∧ ∃ C4 C5 : ℝ,
    ∀ lam : ℝ, 0 < lam → ∀ m : ℕ, 1 ≤ m → ∀ (z : Site d) (h : Site d → ℕ),
      let Q := ArwDensity.shift d z (cube d m)
      ∀ (E : Set (Q → Bool)) (k : ℕ),
        C4 * ((m : ℝ) ^ 2 + gBound d m * Q.card) ≤ k →
        instrMeasure d lam {ins | (∀ j : Q, (k : ℕ∞) ≤ (arwModel d lam).jumps Q h ins j) ∧
            (fun j : Q => (arwModel d lam).occ Q h ins j) ∈ E}
          ≤ 3 * (gridNet d Q).stat (iidBits fun _ => lam / (1 + lam)) E
            + ENNReal.ofReal (C5 * Q.card * Real.exp (-c * k / gBound d m))

/-- `HighFor`, critical-densities/HighDim/Ident/Pieces.lean:98. -/
def HighForAll {d : ℕ} [NeZero d] (m : Model d) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C4 C5 : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ (z : Site d) (h : Site d → ℕ),
    let Q := ArwDensity.shift d z (cube d n)
    ∀ (E : Set (Q → Bool)) (k : ℕ),
      C4 * ((n : ℝ) ^ 2 + gBound d n * Q.card) ≤ k →
      m.μ {ω | (∀ j : Q, (k : ℕ∞) ≤ m.jumps Q h ω j) ∧ (fun j : Q => m.occ Q h ω j) ∈ E}
        ≤ 3 * (gridNet d Q).stat (m.nu Q) E
          + ENNReal.ofReal (C5 * Q.card * Real.exp (-c * k / gBound d n))

/-- `GradGreen`, arw-point-source/ArwPoint/StatementsA.lean:93. -/
def GradGreenAll : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ z : Site d,
    ∀ x ∈ ArwDensity.shift d z (cube d s),
      let Q := ArwDensity.shift d z (cube d s)
      let α₁ : ℝ := 2 * d / (2 * d - 1)
      (∑ y ∈ nbhd Q, ∑ e : Fin d × Bool,
          |greenAt d Q x (nbr y e) - greenAt d Q x y| ^ α₁) ^ α₁⁻¹
        ≤ C * (s : ℝ) ^ ((1 : ℝ) / 2)

/-- `DirLpProb`, arw-point-source/ArwPoint/StatementsA.lean:109. -/
def DirLpProbAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ A M : ℝ, 0 < A → 1 ≤ M →
    ∃ c : ℝ, 0 < c ∧ ∃ C C1 : ℝ, ∀ R : ℕ, 1 ≤ R →
      arrowMeasure d {a | ¬ T1 a ⌈A * R⌉₊ M R C1} ≤ ENNReal.ofReal (C * Real.exp (-c * R))

/-- `DirLpBound`, arw-point-source/ArwPoint/StatementsA.lean:115. -/
def DirLpBoundAll : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ M C1 : ℝ, 1 ≤ M → ∃ C : ℝ,
    ∀ (a : Site d → ℕ → Fin d × Bool) (N R : ℕ), 1 ≤ R → ∀ u : Site d → ℕ,
      (∀ x ∈ nbox (0 : Site d) (N + 1), (u x : ℝ) ≤ M * (R : ℝ) ^ 2) → T1 a N M R C1 →
      ∀ s : ℕ, 1 ≤ s → ∀ z : Site d,
        let Q := ArwDensity.shift d z (cube d s)
        Q ⊆ nbox (0 : Site d) N → ∀ x : Q,
          |pot d Q (fun i => divE a u i) x| ≤ C * (R : ℝ) ^ ((3 : ℝ) / 2) * (s : ℝ) ^ ((1 : ℝ) / 2)

/-- `StepDirProb`, arw-point-source/ArwPoint/StatementsA.lean:125. -/
def StepDirProbAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ A M : ℝ, 0 < A → 1 ≤ M → ∀ n : ℕ, 1 ≤ n →
    ∀ φ : E d → ℝ, IsTest A φ → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ,
      ∀ lev : Site d → ℚ, (∀ b, 0 ≤ lev b ∧ (lev b : ℝ) ≤ M) → ∀ R : ℕ, 1 ≤ R →
        arrowMeasure d {a | δ < |stepSum a ⌈A * R⌉₊ R (stepLevel n lev R) φ|}
          ≤ ENNReal.ofReal (C * Real.exp (-c * (R : ℝ) ^ d))

/-- `FluctDirProb`, arw-point-source/ArwPoint/StatementsA.lean:134. -/
def FluctDirProbAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ A M : ℝ, 0 < A → 1 ≤ M → ∃ C6 : ℝ,
    ∀ h : ℝ, 0 < h → ∀ n : ℕ, 1 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ,
      ∀ lev : Site d → ℚ, (∀ b, 0 ≤ lev b ∧ (lev b : ℝ) ≤ M) → ∀ R : ℕ, 1 ≤ R →
        arrowMeasure d {a | C6 * Real.sqrt h * (R : ℝ) ^ d <
            ∑ y ∈ nbox (0 : Site d) ⌈A * R⌉₊, psiDir a M h R (stepLevel n lev R y) y}
          ≤ ENNReal.ofReal (C * Real.exp (-c * (R : ℝ) ^ d))

/-! ## Potential, compactness, growth and empty paths -/

/-- `PoissonPotC`, arw-point-source/ArwPoint/PiecesB.lean:289. -/
def PoissonPotAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ A : ℝ, 0 < A → ∀ (p : ℝ≥0) (δ : ℝ), 0 < δ →
    ExpSmall (poissonInput (arwModel d lam) p) fun R => {ω | ¬ T2 ⌈A * R⌉₊ R p δ ω.1}

/-- `CompactC`, arw-point-source/ArwPoint/PiecesB.lean:404. -/
def CompactAll : Prop := ∀ (d : ℕ), 1 ≤ d → ∀ m : Model d, Compact m

/-- `GrowC`, arw-point-source/ArwPoint/PiecesB.lean:401. -/
def GrowAll : Prop := ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → Grow (arwModel d lam)

/-- `EmptyPathC`, arw-point-source/ArwPoint/PiecesB.lean:868. -/
def EmptyPathAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → EmptyPath (arwModel d lam)

/-! ## The limit equation, with (T5) for all large j -/

/-- `T5cond`, arw-point-source/ArwPoint/PiecesB.lean:55. -/
def T5condLarge {d : ℕ} {m : Model d} (s : Seq m) (A ρ : ℝ) : Prop :=
  ∀ b γ : ℚ, 0 < b → 0 < γ → ∀ᶠ j : ℕ in atTop, ∀ᶠ k in atTop,
    T5 ⌈A * s.R k⌉₊ (s.R k) b γ (1 / (j + 1)) ρ (s.t k)

/-- `EtaRhoC`, arw-point-source/ArwPoint/PiecesB.lean:204. -/
def EtaRhoAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (m : Model d) (A M p ρ : ℝ), 0 < A → 1 ≤ M →
    ∀ s : Seq m, s.Basic A M p → T5condLarge s A ρ →
    ∀ U : E d → ℝ, TendstoLocallyUniformlyOn s.U U atTop (openCube d A) →
      ContinuousOn U (openCube d A) →
    ∀ lo hi : Fin d → EReal, FacesTo (fun k => (s.t k).V) s.R lo hi →
    ∀ ηb : E d → ℝ, Measurable ηb → (∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1) →
      WeakOcc A s.R (fun k => (s.t k).η) ηb →
    ∀ᵐ x : E d, x ∈ openCube d A → x ∈ limitBox lo hi → 0 < U x → ηb x = ρ

/-- `Pde`, arw-point-source/ArwPoint/StatementsInner2.lean:236. -/
def PdeLarge {d : ℕ} (m : Model d) : Prop :=
  ∀ A M p ρ : ℝ, 0 < A → 1 ≤ M → 0 ≤ p →
  ∃ D : Set (E d → ℝ), D.Countable ∧ (∀ φ ∈ D, IsTest A φ) ∧
    (∀ φ : E d → ℝ, IsTest A φ → ∃ K : Set (E d), IsCompact K ∧ K ⊆ openCube d A ∧
      ∀ ε : ℝ, 0 < ε → ∃ ψ ∈ D, tsupport ψ ⊆ K ∧ tsupport φ ⊆ K ∧
        ∀ x, |φ x - ψ x| ≤ ε ∧ ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ ε) ∧
  ∀ C6 : ℝ, ∀ s : Seq m, s.Basic A M p →
    -- (T3)
    (∀ n : ℕ, 1 ≤ n → ∀ lev : Site d → ℚ, (∀ c, 0 ≤ lev c ∧ (lev c : ℝ) ≤ M) →
      ∀ φ ∈ D, ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
        |stepSum (m.arrow (s.ω k)) ⌈A * s.R k⌉₊ (s.R k) (stepLevel n lev (s.R k)) φ| ≤ δ) →
    -- (T4)
    (∀ n : ℕ, 1 ≤ n → ∀ lev : Site d → ℚ, (∀ c, 0 ≤ lev c ∧ (lev c : ℝ) ≤ M) →
      ∀ h : ℚ, 0 < h → ∀ᶠ k in atTop,
        ∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
          psiDir (m.arrow (s.ω k)) M h (s.R k) (stepLevel n lev (s.R k) y) y
          ≤ C6 * Real.sqrt h * (s.R k : ℝ) ^ d) →
    -- (T5)
    (∀ b γ : ℚ, 0 < b → 0 < γ → ∀ᶠ j : ℕ in atTop, ∀ᶠ k in atTop,
      T5 ⌈A * s.R k⌉₊ (s.R k) b γ (1 / (j + 1)) ρ (s.t k)) →
    -- the limits along which the statement is made
    ∀ U : E d → ℝ, TendstoLocallyUniformlyOn s.U U atTop (openCube d A) →
      ContinuousOn U (openCube d A) →
    ∀ lo hi : Fin d → EReal, FacesTo (fun k => (s.t k).V) s.R lo hi →
    ∀ qs : E d → ℝ,
      (((∀ k, (s.t k).S = ∅) ∧ qs = 0) ∨
        ∃ lo' hi' : Fin d → EReal, FacesTo (fun k => ↑(s.t k).S) s.R lo' hi' ∧
          qs = (limitBox lo' hi').indicator fun _ => 2) →
    ∀ ηb : E d → ℝ, Measurable ηb → (∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ openCube d A →
        Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
            (if (s.t k).η y then (1 : ℝ) else 0) * φ (scaled (s.R k) y)) / (s.R k : ℝ) ^ d)
          atTop (𝓝 (∫ x, ηb x * φ x))) →
    let Ω := openCube d A ∩ limitBox lo hi
    (∀ x ∈ openCube d A, x ∉ Ω → U x = 0) ∧
    (∀ᵐ x : E d, x ∈ openCube d A → 0 < U x → ηb x = ρ) ∧
    -- `e:dist_pde`
    (∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      -(1 / (2 * d)) * ∫ x, U x * Laplacian.laplacian φ x
        = ∫ x, (p + qs x - ηb x) * φ x) ∧
    ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      -(1 / (2 * d)) * ∫ x, U x * Laplacian.laplacian φ x
        = ∫ x, (p + qs x - ρ) * (if 0 < U x then 1 else 0) * φ x

/-- `PdeC`, arw-point-source/ArwPoint/PiecesB.lean:260. -/
def PdeAll : Prop := ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ m : Model d, PdeLarge m

/-! ## Identification of the density -/

/-- `RhoEqARW`, arw-point-source/ArwPoint/PointStatements.lean:171. -/
def RhoEqARWAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
    Concentrates d (fun _ => iidBits fun _ => lam / (1 + lam)) ρ → ρ = rhoC d lam

/-- `SsmTupleC`, critical-densities/HighDim/Ident/Pieces.lean:201. -/
def SsmTupleAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ W : Finset (Site d), IsCube W →
    ∀ (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool), (∀ x, sOdoV d W (h, a) x ≠ ⊤) →
    ∀ (N R : ℕ) (M : ℝ),
      (∀ x ∈ nbox (0 : Site d) (N + 1), ((sOdoV d W (h, a) x).toNat : ℝ) ≤ M * (R : ℝ) ^ 2) →
      Stabilizes (ssmModel d) N M R h a
        ⟨↑W, ∅, fun x => (sOdoV d W (h, a) x).toNat, fun x => (ssmModel d).occ W h a x⟩

/-! ## The last block of the spread theorem -/

/-- `GrowAtRhoC`, arw-spread/Spread/StatementsInner.lean:28. -/
def GrowAtRhoCAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → GrowFor (arwModel d lam) (rhoC d lam)

/-- `EmptyAtRhoC`, arw-spread/Spread/StatementsInner.lean:32. -/
def EmptyAtRhoCAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → EmptyPathFor (arwModel d lam)

/-- `BallTransfer`, arw-spread/Spread/Pieces.lean:15. -/
def BallTransferAll : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ m δ : ℝ,
    (∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∑ x ∈ Finset.univ.filter (fun x : cube d n → Bool => δ < |(occ x : ℝ) / (n : ℝ) ^ d - m|),
          wired d lam (cube d n) x
        ≤ Real.exp (-c * (n : ℝ) ^ d)) →
    ∃ C c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
      boxFluct d lam R m δ ≤ C * Real.exp (-c * ((box d R).card : ℝ))

/-- `BoxTail`, arw-spread/Spread/Pieces.lean:58. -/
def BoxTailAll : Prop :=
  GrowAtRhoCAll → TameAE → ShiftCov → TupleBalance → SubStab → Doubling → ScaleSum →
    ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → BoxTailAt d lam

/-- `TailZd`, arw-spread/Spread/Pieces.lean:63. -/
def TailZdAll : Prop :=
  TameAE → JumpsMono → ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → BoxTailAt d lam →
    OdometerTail d lam

/-- `Moments`, arw-spread/Spread/Pieces.lean:68. -/
def MomentsAll : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → OdometerTail d lam → OdometerMoments d lam

/-- `ConfinementAssembly`, arw-spread/Spread/Pieces.lean:94. -/
def ConfinementAssemblyAll : Prop :=
  EmptyAtRhoCAll → TameAE → JumpsMono → ShiftCov → StableVolume → PathBack → Segment →
    ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → BoxTailAt d lam → Confinement d lam

end SpreadLine
