/-
The bounds for bounded data and their consequences with no premise left open.
-/
module

public import DimRed.Later.MinPrinciple
public import DimRed.Later.ReflectInvariant
public import DimRed.Later.BarrierFar
public import DimRed.Later.BarrierLap
public import DimRed.Later.BoundedDataDiff
public import DimRed.Later.SecondDiffUnbounded

@[expose] public section

namespace DimRed.Later

theorem barrierLap_closed : BarrierLap := barrierLap_holds barrierFar_holds

theorem boundedDataDiff_closed : BoundedDataDiff :=
  boundedDataDiff_holds reflectInvariant_holds cornerStabilizes_holds barrierLap_closed
    minPrinciple_holds

theorem secondDiffUnbounded_closed : SecondDiffUnbounded :=
  secondDiffUnbounded_holds boundedDataDiff_closed cornerStabilizes_holds

theorem boundedSecondDiffFalse_closed : BoundedSecondDiffFalse :=
  boundedSecondDiffFalse_holds boundedDataDiff_closed cornerStabilizes_holds

end DimRed.Later
