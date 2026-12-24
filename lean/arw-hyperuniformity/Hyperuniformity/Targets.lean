/-
The statements of LowerStatements.lean from the smallest intermediate statements alone: those of
LabelledSteps.lean, Inner.lean, Weight.lean and PenaltySteps.lean.
-/
import Hyperuniformity.SharedInputs
import Hyperuniformity.LabelledSteps
import Hyperuniformity.PenaltySteps

namespace ArwLower

theorem root_of_44
    (timeZero : PieceTimeZero)
    (l1 : PieceL1) (l3a : PieceL3a) (l3b : PieceL3b) (l4 : PieceL4) (forced : PieceForced)
    (u1 : PieceU1) (u2 : PieceU2) (u3 : PieceU3) (u4 : PieceU4) (u5 : PieceU5) (u6 : PieceU6)
    (u7 : PieceU7)
    (k1 : PieceCemetery) (k2 : PieceDual) (k3 : PieceConePi) (k4 : PieceTwice) (k5 : PieceGain)
    (i4 : pI4) (i5 : pI5) (ratio : PieceRatio) (p1 : pP1) (p2 : pP2) (exit : PieceExit)
    (c1 : pC1) (c2 : pC2) (c3 : pC3) (m1 : pM1) (m2 : pM2) (m3 : pM3)
    (n1 : pN1) (n2 : pN2) (n3 : pN3) (n4 : pN4) (sums : PieceSums) (t1 : pT1) (t2 : pT2)
    (miss : PieceMiss) (r1 : pR1) (r2 : pR2) (reward : PieceReward) (final : PieceFinal)
    (limit : PieceLimit) (cubes : PieceCubes) :
    LimitExists ∧ VarianceLowerBound ∧ NotHyperuniform ∧ NotLittleO :=
  root_of_pieces timeZero (link_of_cuts l1 l3a l3b l4) forced (undo_of_cuts u1 u2 u3 u4 u5 u6 u7)
    (iter_of_cuts k1 k2 k3 k4 k5 i4 i5) ratio (path_of_cuts p1 p2) exit (cov_of_cuts c1 c2 c3)
    (mean_of_cuts m1 m2 m3) (penalty_of_cuts k1 k2 k3 k4 k5 n1 n2 n3 n4) sums
    (transform_of_cuts t1 t2) miss (response_of_cuts r1 r2) reward final limit cubes


end ArwLower
