/-
The strict lower bound of the density of the driven sandpile from the pieces. Line numbers "l." are
those of driven.tex (SHA256 802fbba52fdb).
-/
import HighDim.Strict.Pieces

namespace ArwHighDim.Strict

/-- `t:strict` for the driven sandpile, and the bound on every finite set. -/
theorem strict_of (s1 : Rising) (s2 : Forbids) (s3 : Matching) (s4 : Averaging) (s5 : Gain)
    (s6 : OneSite) (s7 : AllSites) (s8 : NegMarks) (s9 : LogTwo) (s10 : DetCost)
    (s11 : FiniteFrom) (s12 : CubeEdges) (s13 : Numbers) (s14 : LimitStep) :
    FiniteBound ∧ DrivenSSMStrict := by
  have h : FiniteBound := s11 s5 s1 s2 s3 s4 s8 s7 s6 s10 s9
  exact ⟨h, s14 h s12 s13⟩

end ArwHighDim.Strict
