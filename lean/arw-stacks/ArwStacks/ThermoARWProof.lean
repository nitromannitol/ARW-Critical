/-
The thermodynamic limit for activated random walk and for the stochastic sandpile, put together
from its steps.
-/
import ArwStacks.ThermoRoot
import ArwStacks.PotentialNetAll
import ArwStacks.TestProof
import ArwStacks.Detect
import ArwStacks.StatRelabel
import ArwStacks.StatProduct
import ArwStacks.GridRestrict
import ArwStacks.GridTranslate
import ArwStacks.ThermoMoved
import ArwStacks.ThermoDelete
import ArwStacks.ThermoDetRatio
import ArwStacks.ThermoSeparated
import ArwStacks.ThermoGridFacts
import ArwStacks.ThermoBadCubes
import ArwStacks.ThermoMany
import ArwStacks.ThermoOne
import ArwStacks.ThermoAmplify
import ArwStacks.ThermoGridBound
import ArwStacks.ThermoRate

namespace ArwStacks

theorem ThermoARW_holds : ThermoARW :=
  Th.ThermoARW_of TestARW_holds PotentialNet_holds Detect_holds StatRelabel_holds
    GridRestrict_holds GridTranslate_holds StatProduct_holds Th.Moved_of Th.Delete_of
    Th.DetRatio_of Th.Separated_of Th.GridFacts_of Th.BadCubes_of Th.Many_holds Th.OneConfig_of
    Th.Amplify_of Th.GridBound_of Th.Rate_of

theorem ThermoSSM_holds : ThermoSSM :=
  Th.ThermoSSM_of TestSSM_holds PotentialNet_holds Detect_holds StatRelabel_holds
    GridRestrict_holds GridTranslate_holds StatProduct_holds Th.Moved_of Th.Delete_of
    Th.DetRatio_of Th.Separated_of Th.GridFacts_of Th.BadCubes_of Th.Many_holds Th.OneConfig_of
    Th.Amplify_of Th.GridBound_of Th.Rate_of

end ArwStacks
