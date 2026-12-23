/-
Activated random walk: the hockey stick on wired boxes. ROOT: the statements of `Statements.lean`
follow from the pieces below. The pieces are `def ... : Prop`; each is proved in a file of its own.

`hockey_of_pieces` only composes them.
-/
import ArwHockey.Statements

open Filter MeasureTheory ArwMonotonicity ArwDensity ProbabilityTheory
open scoped Topology NNReal

namespace ArwHockey

/-! ### Pieces -/

/-- Number of additions at `v` in the word `w`. -/
def cnt {V : Type} [DecidableEq V] {k : ℕ} (w : Fin k → V) (v : V) : ℕ :=
  (Finset.univ.filter fun j => w j = v).card

/-- P1 (lines 167-168): after `k` additions the law is the average, over the words of `k` sites,
of the law from the numbers of letters. -/
def WordLaw : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ V : Finset (Site d), V.Nonempty →
    ∀ (k : ℕ) (y : V → Bool), chain d lam V k y =
      (∑ w : Fin k → V, law (grid d lam V) (cnt w) y) / (V.card : ℝ) ^ k

/-- P2 (lines 169-174, the pathwise inequality): one addition adds at most one particle. -/
def StepSupport : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (V : Finset (Site d)) (x y : V → Bool),
    driven d lam V (Pi.single x 1) y ≠ 0 → occ y ≤ occ x + 1

/-- What P3 gives about the laws of the chain (lines 166-178 and 193-198). -/
def MeanSteps : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ V : Finset (Site d), V.Nonempty → ∀ k : ℕ,
    ((∀ y, 0 ≤ chain d lam V k y) ∧ ∑ y, chain d lam V k y = 1) ∧
    StochLE (chain d lam V k) (chain d lam V (k + 1)) ∧
    meanCount (chain d lam V (k + 1)) ≤ meanCount (chain d lam V k) + 1 ∧
    ∀ y, chain d lam V k y ≠ 0 → occ y ≤ k

/-- P3. -/
def MeanStepsPiece : Prop := WordLaw → StepSupport → MeanSteps

/-- What P4 gives about the trajectories. -/
def ChainProbPiece : Prop := MeanSteps → ChainProb

/-- What P6 gives (lines 180-183 and 215-216): Poisson input of mean `r` at each site is a Poisson
number, of mean `n r`, of uniform additions. -/
def Mixture : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ V : Finset (Site d), V.Nonempty →
    ∀ (r : ℝ≥0) (f : (V → Bool) → ℝ),
      HasSum (fun k : ℕ => (poissonMeasure ((V.card : ℝ≥0) * r)).real {k} *
          ∑ y, f y * chain d lam V k y)
        (∑ y, f y * mu d lam V r y)

/-- P6. -/
def MixturePiece : Prop := WordLaw → Mixture

/-- P7 (replaces the citation at line 184): below the threshold almost nothing is lost, on the
boxes of every side. -/
def BelowDensity : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ r : ℝ≥0, (r : ℝ) < (rhoC d lam : ℝ) →
    Tendsto (fun L : ℕ => meanCount (mu d lam (vbox d L) r) / (L : ℝ) ^ d) atTop (𝓝 (r : ℝ))

/-- What P8 gives (equation `eq:deficit`, lines 187-190): the mean density after `⌊n zeta_c⌋`
additions tends to `zeta_c`. -/
def Deficit : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    Tendsto (fun L : ℕ =>
        meanCount (chain d lam (vbox d L) ⌊(L : ℝ) ^ d * (rhoC d lam : ℝ)⌋₊) / (L : ℝ) ^ d)
      atTop (𝓝 (rhoC d lam : ℝ))

/-- P8. `WordLaw` with `OneSiteBound` bounds the mean number at every time by `n zeta_c`. -/
def DeficitPiece : Prop := WordLaw → MeanSteps → OneSiteBound → Mixture → BelowDensity → Deficit

/-- P9 (lines 193-201). -/
def MeanPiece : Prop := WordLaw → MeanSteps → OneSiteBound → Deficit → HockeyMean

/-- P10 (lines 201 and 71). -/
def ProbPiece : Prop := MeanSteps → HockeyMean → HockeyProb

/-- P11 (lines 203-212). -/
def PathPiece : Prop := ChainProb → StepSupport → HockeyMean → HockeyPath

/-- P12 (lines 215-218). -/
def PoissonPiece : Prop := Mixture → MeanSteps → HockeyMean → HockeyPoisson

/-! ### Root -/

/-- All statements of the text, from the pieces. P5 is `OneSiteBound` (lines 153-158), which the
text proves in Section 4; here it comes from monotonicity and the density theorem. -/
theorem hockey_of_pieces (p1 : WordLaw) (p2 : StepSupport) (p3 : MeanStepsPiece)
    (p4 : ChainProbPiece) (p5 : OneSiteBound) (p6 : MixturePiece) (p7 : BelowDensity)
    (p8 : DeficitPiece) (p9 : MeanPiece) (p10 : ProbPiece) (p11 : PathPiece)
    (p12 : PoissonPiece) :
    ChainProb ∧ OneSiteBound ∧ HockeyMean ∧ HockeyProb ∧ HockeyPath ∧ HockeyPoisson := by
  have hsteps : MeanSteps := p3 p1 p2
  have hchain : ChainProb := p4 hsteps
  have hmix : Mixture := p6 p1
  have hmean : HockeyMean := p9 p1 hsteps p5 (p8 p1 hsteps p5 hmix p7)
  exact ⟨hchain, p5, hmean, p10 hsteps hmean, p11 hchain p2 hmean, p12 hmix hsteps hmean⟩

#print axioms hockey_of_pieces

end ArwHockey
