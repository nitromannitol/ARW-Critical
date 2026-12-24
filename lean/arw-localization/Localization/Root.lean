/-
Theorem `t:main` of `localization.tex` for activated random walk in every dimension `d ≥ 1`, from the
statements of `Pieces.lean`, the theorem of `spread.tex` and the density theorem.
-/
import Localization.Pieces
import ArwDensity.StackProb

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped NNReal ENNReal Classical

namespace ArwLocalization

theorem localizationAll_of
    (density : ArwThermodynamic.DensityTheoremAll) (spread : SpreadLine.SpreadARWAll)
    (l1 : ConeFacts) (l2 : AddCone) (l3 : PoissonCone) (l4 : Recursion) (l5 : Loss)
    (l6 : Visits) (l7 : Balance) (l8 : Before) (l9 : TotalTail) (l10 : After) (l11 : Gain)
    (l12 : Harmonic) (l13 : Force) (l14 : Hit) (l15 : Decay) (l16 : Derivative) (l17 : Local)
    (l18 : Variance) (l19 : Clt) (l20 : Positive) : SpreadLine.LocalizationAll := by
  have decay : DecayBound :=
    l15 l13 l14 l11 l12 l1 l2 l3 l4 l5 l6 l8 l10 l9 density spread
  have loc : LocalAll := l17 decay l16 l7 l6 l3 spread
  intro d hd
  obtain ⟨β, hβ, h⟩ := loc d hd
  refine ⟨β, hβ, fun lam hlam p hp0 hp => ?_⟩
  have lb := h lam hlam p hp
  have var := l18 d lam p β hd hlam hβ lb
  have pos := l20 l18 d lam p β hd hlam hβ hp0 lb
  have prob : IsProbabilityMeasure (stackMeasure d lam p) := stackProb_holds d lam p hd hlam
  refine ⟨lb.finite, fun x => (lb.memLp4 x).mono_exponent (by norm_num), lb.local_approx,
    (∑' z : Site d, covU d lam p 0 z).toNNReal, Real.toNNReal_pos.2 pos, var.1, ?_, ?_, ?_⟩
  · exact Real.coe_toNNReal _ pos.le
  · rw [Real.coe_toNNReal _ pos.le]
    exact var.2
  · exact l19 l18 d lam p β hd hlam hβ lb _ (Real.toNNReal_pos.2 pos) (Real.coe_toNNReal _ pos.le)

end ArwLocalization
