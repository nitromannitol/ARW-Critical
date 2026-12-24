import HyperuniformD1.Lengths.Statements

/-!
Positive fluctuation lengths: the assembly.

The premises are the statements of `Lengths.Statements` and those of other parts that they use. The
conclusion is `RunningMaxima.NeedUnits`, the unit function that the part on running maxima takes.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Lengths

theorem lengths_assembly
    -- from the files of the limit family and of the maps
    (limitFam : LimitFamily) (mapFam : MapFamilyOfLimit) (data : DataStmt)
    (lshift : LineShiftStmt) (osc : OscStmt) (inc : IncreaseStmt) (stretch : StretchStmt)
    -- the tests at the cuts, from the first bound
    (good : GoodAE) (mono : MonoInputs) (restr : Restriction)
    -- From the parts on the first bound and balanced inputs
    (varBound : VarBound) (box : BoxBound) (umom : UniformMoment)
    (recHyp : RecordsScaleHyp) (recRate : RecordsRate)
    -- From the part on paths
    (famStmt : Paths.FamilyStmt) (pathsStmt : Paths.PathsStmt) (positive : Paths.PositiveStmt)
    -- the statements on lengths
    (dsize : DsizePiece) (unitFun : UnitFunStmt) (newS : NewScalesPiece)
    (sameLaw : SameLawPiece) (upgrade : UpgradePiece) (rescaleLim : RescaleLimitPiece)
    (nonzero : NonzeroPiece) (split : SplitPiece) (descent : DescentPiece) (freq : FreqStmt)
    (pulses : PulsesPiece) :
    RunningMaxima.NeedUnits := by
  have hD : DsizeStmt := dsize recHyp recRate stretch osc umom mapFam lshift
  have hN : NewScalesStmt := newS recHyp unitFun lshift
  have hU : UpgradeStmt := upgrade limitFam mapFam data (sameLaw mapFam data)
  have hR : RescaleLimitStmt :=
    rescaleLim limitFam mapFam osc stretch umom pathsStmt unitFun hN lshift
  have hZ : NonzeroStmt := nonzero hR hU hN positive
  have hS : SplitStmt := split hN hU good mono restr varBound box inc osc lshift umom
  have hP : PulsesStmt := pulses unitFun hZ (descent unitFun hZ hS) freq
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
