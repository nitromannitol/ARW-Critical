/-
Section 7 from its steps. The premises are the statements of `Lengths/Statements.lean` and the
statements of other sections that the steps use. The conclusion is `RunningMaxima.NeedUnits`, the
unit function that section 8 takes.
-/

import PairedD1.Lengths.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Lengths

theorem row4_root {𝓜 : Set Model}
    -- from the files of the limit family and of the maps
    (limitFam : LimitFamily 𝓜) (mapFam : MapFamilyOfLimit) (data : DataStmt)
    (lshift : LineShiftStmt 𝓜) (osc : OscStmt 𝓜) (inc : IncreaseStmt 𝓜) (stretch : StretchStmt 𝓜)
    -- from section 1: the tests at the cuts
    (good : GoodAE 𝓜) (mono : MonoInputs) (restr : Restriction)
    -- from sections 4 and 5
    (varBound : VarBound 𝓜) (box : BoxBound 𝓜) (umom : UniformMoment 𝓜)
    (recHyp : RecordsScaleHyp 𝓜) (recRate : RecordsRate 𝓜)
    -- from section 6
    (famStmt : Paths.FamilyStmt 𝓜) (pathsStmt : Paths.PathsStmt 𝓜) (positive : Paths.PositiveStmt)
    (dsize : DsizePiece 𝓜) (unitFun : UnitFunStmt) (newS : NewScalesPiece 𝓜)
    (sameLaw : SameLawPiece) (upgrade : UpgradePiece 𝓜) (rescaleLim : RescaleLimitPiece 𝓜)
    (nonzero : NonzeroPiece 𝓜) (split : SplitPiece 𝓜) (descent : DescentPiece 𝓜) (freq : FreqStmt)
    (pulses : PulsesPiece 𝓜) :
    RunningMaxima.NeedUnits 𝓜 := by
  have hD : DsizeStmt 𝓜 := dsize recHyp recRate stretch osc umom mapFam lshift
  have hN : NewScalesStmt 𝓜 := newS recHyp unitFun lshift
  have hU : UpgradeStmt 𝓜 := upgrade limitFam mapFam data (sameLaw mapFam data)
  have hR : RescaleLimitStmt 𝓜 :=
    rescaleLim limitFam mapFam osc stretch umom pathsStmt unitFun hN lshift
  have hZ : NonzeroStmt 𝓜 := nonzero hR hU hN positive
  have hS : SplitStmt 𝓜 := split hN hU good mono restr varBound box inc osc lshift umom
  have hP : PulsesStmt 𝓜 := pulses unitFun hZ (descent unitFun hZ hS) freq
  intro lam ε S hrec φ hφ Ω _ P _ F G R hfam
  obtain ⟨dz, hdz⟩ := hD lam ε S hrec φ hφ Ω P F G R hfam
  have hq := unitFun dz hdz.cont hdz.nonneg hdz.one hdz.le_sqrt
  obtain ⟨j₀, hunit, hsc⟩ := hN lam ε S hrec φ hφ Ω P F G R hfam dz hdz
  have hσ : StrictMono fun j : ℕ => j + j₀ := fun a b h => Nat.add_lt_add_right h j₀
  have hL := hU lam ε S hrec φ hφ Ω P F G R hfam dz hdz (fun j => j + j₀) hσ hunit hsc
  have hrate : RateHyp (newScales lam S fun i => φ (i + j₀)) := by
    intro δ hδ
    have htop : Tendsto (fun j : ℕ => φ (j + j₀)) atTop atTop := (hφ.comp hσ).tendsto_atTop
    refine (htop.eventually (recRate lam ε S hrec δ hδ)).mono fun j h => ?_
    rw [hunit j]
    exact h
  have hF := famStmt lam (9 / 20) (11 / 20) 1 (qOf dz) _ hsc hrate (by norm_num) id strictMono_id
    Ω P F G R hL
  exact ⟨qOf dz, 1, { family := hF, one := hq.one, le_sqrt := hq.le_sqrt, ratio := hq.ratio,
                      pulses := hP lam ε S hrec φ hφ Ω P F G R hfam dz hdz }⟩

end ArwHyper.Lengths
