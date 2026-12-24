/-
The root for the blocks of `PiecesA.lean`: the block statements follow from the pieces.

The hypotheses `hg`, `ht`, `hn` are finished results of the shared part (`GreenBasic_holds`,
`TerminalLawARW_holds`, `GridNetWalk_holds`), and `hdens` is `density_conjecture_holds` of the
density project, restricted to the limit of the mean densities.
-/
import ArwPoint.PiecesA

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology

namespace ArwPoint

/-- The thinning of the instructions, the domination and Lemma `walk`. -/
theorem blockS2 (hg : GreenBasic) (w1 : ArrowPush) (w2 : JumpsLeWalk) (w3 : WalkMgf)
    (w4 : PieceWalkConc) : ArrowPush ∧ JumpsLeWalk ∧ WalkConc :=
  ⟨w1, w2, w4 w3 hg⟩

/-- Proposition `high`. -/
theorem blockS6 (hg : GreenBasic)
    (ht : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), TerminalLawARW (gridNet d V))
    (hn : GridNetWalk) (w1 : ArrowPush) (w2 : JumpsLeWalk) (w3 : WalkMgf) (w4 : PieceWalkConc)
    (h1 : StackPattern) (h2 : FillAbelian) (h3 : FillShift) (h4 : PieceHigh) : HighARW :=
  h4 (w4 w3 hg) w3 w1 w2 h2 h3 h1 hg ht hn

/-- The direction noise. -/
theorem blockS7 (n1 : ArrowMax) (n2 : PiecePhi) (n3 : PieceDirLp) (g1 : FreeLine)
    (g2 : PieceKilledLine) (g3 : LineSurvival) (g4 : ProductGreen) (g5 : PieceGradGreen)
    (n4 : PieceDirBound) (n5 : StepDirProb) (n6 : PieceFluct) :
    GradGreen ∧ PhiTail ∧ DirLpProb ∧ DirLpBound ∧ StepDirProb ∧ FluctDirProb :=
  have hg : GradGreen := g5 (g2 g1) g3 g4
  ⟨hg, n2 n1, n3 (n2 n1), n4 hg, n5, n6 n1⟩

/-- Proposition `rho_eq`. -/
theorem blockS10 (ht : ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), TerminalLawARW (gridNet d V))
    (hn : GridNetWalk)
    (hdens : ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
      Tendsto (fun w => meanDens d lam (cube d w)) atTop (𝓝 (rhoC d lam : ℝ)))
    (p : PieceRhoEq) : RhoEqARW :=
  p ht hn hdens

end ArwPoint
