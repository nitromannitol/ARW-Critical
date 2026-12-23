/-
The exact balance of particles after a legal run.
-/
import ExtremalInterval.Pieces
import ExtremalInterval.Toppling

namespace ArwExtremal

open ArwDensity ArwMonotonicity

theorem pBalance_holds : pBalance :=
  fun V I z l hl x => ArwPoint.count_add_jumpsOut V (z, I) l hl x

end ArwExtremal
