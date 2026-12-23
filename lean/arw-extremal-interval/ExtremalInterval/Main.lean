/-
The theorem for sleep rates at least one half: the two limits exist, the first is a constant below
one, and the second is one.
-/
import ExtremalInterval.Root
import ExtremalInterval.Balance
import ExtremalInterval.BlockLaw
import ExtremalInterval.Chain
import ExtremalInterval.Design
import ExtremalInterval.Law
import ExtremalInterval.LostLaw
import ExtremalInterval.Measurable
import ExtremalInterval.Mono
import ExtremalInterval.Quota
import ExtremalInterval.Reflect
import ExtremalInterval.Reverse
import ExtremalInterval.Stabilize
import ExtremalInterval.StableQuota
import ExtremalInterval.SweepSpec
import ExtremalInterval.Translate
import ExtremalInterval.TwoSite
import ExtremalInterval.Unbounded
import ExtremalInterval.VisitsOdo
import ExtremalInterval.XGlue
import ExtremalInterval.XLimExists
import ExtremalInterval.XValue
import ExtremalInterval.YBound
import ExtremalInterval.YGlue
import ExtremalInterval.YLimExists
import ExtremalInterval.YMean

namespace ArwExtremal

theorem answerNoAtRateHalf_holds : AnswerNoAtRateHalf :=
  answerNo_of_pieces
    pVisitsOdo_holds pMono_holds pTranslate_holds pXGlue_holds pMeasurable_holds pLaw_holds
    pStabilize_holds pBalance_holds pStableQuota_holds pQuota_holds pYBound_holds pYGlue_holds
    pXLimExists_holds pYLimExists_holds pTwoSite_holds pXValue_holds pSweepSpec_holds
    pDesign_holds pReflect_holds pBlockLaw_holds pLostLaw_holds pReverse_holds pUnbounded_holds
    pChain_holds pYMean_holds

end ArwExtremal
