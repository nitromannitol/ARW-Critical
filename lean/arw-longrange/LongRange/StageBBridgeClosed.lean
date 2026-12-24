/- The bridge between the law on the torus and the stabilization of finite patterns, from its rows. -/
import LongRange.Bridge.BridgeChainPiece
import LongRange.Bridge.BridgeLawPiece
import LongRange.Bridge.BridgePatternPiece
import LongRange.Bridge.SinkOftenPiece
import LongRange.Bridge.SettlePiece
import LongRange.Bridge.SettleMeasPiece
import LongRange.Bridge.SettleUnreachedPiece
import LongRange.Bridge.SettleMeanPiece
import LongRange.Bridge.SettleOrderPiece
import LongRange.Bridge.SettleMassPiece
import LongRange.Bridge.FreshInstrPiece
import LongRange.Bridge.SettleBalancePiece

set_option autoImplicit false

namespace ArwLongrange
namespace StageB

theorem BridgeEnd_holds : BridgeEnd :=
  BridgeEnd_of BridgeChainPiece_holds BridgeLawPiece_holds BridgePatternPiece_holds
    SinkOftenPiece_holds SettlePiece_holds SettleMeasPiece_holds SettleUnreachedPiece_holds
    SettleMeanPiece_holds SettleOrderPiece_holds SettleMassPiece_holds FreshInstrPiece_holds
    SettleBalancePiece_holds

end StageB
end ArwLongrange
