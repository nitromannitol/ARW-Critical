/-
The values of the release from a hit state are measurable: the hit state takes countably many
values, and the release from a fixed state is measurable.
-/
import HighDimSeeded.Lower.Cuts.Interp
import HighDimSeeded.Lower.Proofs.Shared.ReleaseFib

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

theorem MeasRelStmt_holds : MeasRelStmt := by
  intro d n S j E k v
  have hst : ∀ st : Conf (Torus d n),
      MeasurableSet {κ : KEnvV (Torus d n) d | hitState E κ.1.1 = st} := fun st =>
    (measurable_fst.comp measurable_fst)
      (Set.toFinite {a : Torus d n → Bool | hitState E a = st}).measurableSet
  exact measurableSet_bind hst
    (g := fun st (κ : KEnvV (Torus d n) d) => levelW tstep κ ↑S j (st, fun _ => 0) k)
    (fun st w => measurableSet_levelW tstep ↑S j (st, fun _ => 0) k w) v

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.MeasRelStmt_holds
