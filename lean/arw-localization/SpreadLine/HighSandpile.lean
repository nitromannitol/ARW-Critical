/-
The sandpile and its woven lists on the line: `p:high`, what the growth argument uses of the three
models, and the explicit toppling on a cube.
-/
import SpreadLine.Pieces
import SpreadLine.WalkFacts
import ArwPoint.ArrowPush
import ArwPoint.JumpsLeWalk
import ArwPoint.WalkMgf
import ArwPoint.FillAbelian
import ArwPoint.EventMeasLocal
import ArwPoint.T5Cover
import ArwPoint.TupleBalance
import ArwPoint.SubStab
import ArwPoint.KilledTuple
import HighDim.Ident.WeavePiece
import HighDim.Ident.SOdoPiece
import HighDim.Ident.ShiftFresh
import HighDim.Ident.ThreeStagePiece
import HighDim.Ident.TerminalPiece
import HighDim.Ident.HighPiece
import HighDim.Ident.SsmFactsPiece
import HighDim.Ident.SsmTransfer
import HighDim.Ident.SsmTuple
import SandpilePoint.WovenMapPiece
import SandpilePoint.WovenLawPiece
import SandpilePoint.ModelFactsPiece
import SandpilePoint.HighWPiece

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SpreadLine

/-- **L5a.** `p:high` for the sandpile and for its woven lists. -/
theorem HighSandpile_holds : HighSandpile := by
  intro conc par d _ hd
  have sob := SOdoPiece_holds ArrowPush_holds JumpsLeWalk_holds WalkMgf_holds WeavePiece_holds
  have ssm : HighSSM := HighPiece_holds sob conc JumpsLeWalk_holds FillAbelian_holds
    WeavePiece_holds ShiftFresh_holds par (ThreeStagePiece_holds FillAbelian_holds)
    (TerminalPiece_holds WeavePiece_holds)
  exact ⟨ssm d hd, SandpilePoint.HighWPiece_holds WeavePiece_holds sob
    (SandpilePoint.WovenMapPiece_holds WeavePiece_holds) ssm d hd⟩

/-- Stabilization for the woven lists is stabilization for the walk: the two models differ in their
laws only. -/
private lemma woven_stabilizes {d : ℕ} [NeZero d] (N : ℕ) (M : ℝ) (R : ℕ) (ν0 : Site d → ℕ)
    (ω : Site d → ℕ → Instr d) (t : Tuple d) :
    Stabilizes (SandpilePoint.wovenModel d) N M R ν0 ω t ↔ Stabilizes (arwModel d 1) N M R ν0 ω t :=
  ⟨fun h => ⟨h.domain, h.seed, h.vanish, h.cap, h.balance, h.stab⟩,
    fun h => ⟨h.domain, h.seed, h.vanish, h.cap, h.balance, h.stab⟩⟩

private lemma walk_meas (d : ℕ) [NeZero d] (hd : 1 ≤ d) (lam : ℝ) (hlam : 0 < lam) :
    EventMeasLocalFor (arwModel d lam) := fun M hM A R hA hR p ρ =>
  EventMeasLocal_holds d hd lam hlam M hM A R hA hR p ρ

private lemma walk_cover (d : ℕ) [NeZero d] (hd : 1 ≤ d) (lam : ℝ) (hlam : 0 < lam) :
    T5CoverFor (arwModel d lam) := fun M hM R s hR hs z =>
  T5Cover_holds d hd lam M hlam hM R s hR hs z

private lemma woven_cover (d : ℕ) [NeZero d] (hd : 1 ≤ d) :
    T5CoverFor (SandpilePoint.wovenModel d) := by
  intro M hM R s hR hs z
  obtain ⟨F, hF, hcov⟩ := walk_cover d hd 1 one_pos M hM R s hR hs z
  exact ⟨F, hF, fun N ν0 ω t hst => hcov N ν0 ω t ((woven_stabilizes N M R ν0 ω t).1 hst)⟩

private lemma woven_meas (d : ℕ) [NeZero d] (hd : 1 ≤ d) :
    EventMeasLocalFor (SandpilePoint.wovenModel d) := by
  intro M hM A R hA hR p ρ
  have e : growEventFor (SandpilePoint.wovenModel d) M A R p ρ
      = growEventFor (arwModel d 1) M A R p ρ := by
    ext ω
    exact exists_congr fun t => and_congr_left' (woven_stabilizes _ M R ω.1 ω.2 t)
  have h := walk_meas d hd 1 one_pos M hM A R hA hR p ρ
  rw [e]
  exact h

/-- **L5b.** The three models. -/
theorem BasePiece_holds : BasePiece := by
  intro d _ hd
  have sob := SOdoPiece_holds ArrowPush_holds JumpsLeWalk_holds WalkMgf_holds WeavePiece_holds
  have ssm := SsmTransfer_holds WeavePiece_holds EventMeasLocal_holds T5Cover_holds d hd
  have law := SandpilePoint.WovenLawPiece_holds WeavePiece_holds ArrowPush_holds
    (SandpilePoint.WovenMapPiece_holds WeavePiece_holds)
  refine ⟨fun lam hlam => ⟨walkModelFacts d lam hlam, walk_meas d hd lam hlam,
      walk_cover d hd lam hlam⟩,
    ⟨SsmFactsPiece_holds sob d hd, ssm.1, ssm.2⟩,
    ⟨SandpilePoint.ModelFactsPiece_holds law.1 law.2.1 d hd, woven_meas d hd, woven_cover d hd⟩⟩

/-- **L5c.** The explicit toppling on a cube. -/
theorem SsmTupleAll_holds : SsmTupleAll :=
  SsmTuple_holds WeavePiece_holds (KilledTuple_holds TupleBalance_holds SubStab_holds)

end SpreadLine
