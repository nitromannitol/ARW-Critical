import D4.Stage3.Pieces

/-! `ThirdStage` follows from the intermediate statements of `Pieces.lean`. -/

namespace D4

theorem thirdStage_of_pieces
    (lc2 : LC2_meanLimit) (lc3 : LC3_constant) (lc4 : LC4_shift) (gb0 : GB0_gaussBounded)
    (pt1 : PT1_site) (pt2 : PT2_gauss)
    (sh1a : SH1a_scaleLaw) (sh1b : SH1b_pairBounds) (sh1c : SH1c_smallVar)
    (sh2a : SH2a_latticeBound) (sh2b : SH2b_limitBound) (sh2c : SH2c_pinnedBound)
    (sh3 : SH3_shrink) (sc1 : SC1_scaling) (sc2 : SC2_large) (um1 : UM1_uniform)
    (cn1 : CN1_lipschitz) (cn2 : CN2_gaussExp) (cn3 : CN3_transfer) (cn4 : CN4_tail)
    (cn5 : CN5_twoRegime)
    (rt1 : RT1_l2) (rt2 : RT2_as) : ThirdStage := by
  have hvar : SmallTestVariance := sh1c sh1a sh1b
  have hsmall : SmallTests := sh3 gb0 hvar (sh2b sh2a) sh2c
  have hexp : ExponentialMoment := cn3 cn2 cn1
  have htail : GaussianTail := cn4 hexp cn1
  have h2 : RatioL2 := rt1 hexp cn1
  exact
    { latticeConstant := lc3 lc2
      meanShift := lc4 lc2
      pointRepresentation := pt1
      pointGaussian := pt2 gb0 pt1
      smallTestVariance := hvar
      smallTests := hsmall
      timeScaling := sc1
      largeTimeGaussian := sc2 sc1 hsmall
      uniformMeanBounds := um1
      odometerLipschitz := cn1
      exponentialMoment := hexp
      gaussianTail := htail
      twoRegimeBound := cn5 htail
      ratioToOne := fun ν hν x => ⟨(h2 ν hν x).1, (h2 ν hν x).2, rt2 htail ν hν x⟩ }

end D4
