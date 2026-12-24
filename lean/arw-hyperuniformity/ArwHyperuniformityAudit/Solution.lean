import Hyperuniformity.Main

open ArwLower

namespace ArwHyperuniformityAudit

theorem limitExists_arw :
    LimitExists := by
  exact ArwLower.lower_main.1

theorem varianceLowerBound_arw :
    VarianceLowerBound := by
  exact ArwLower.lower_main.2.1

theorem notHyperuniform_arw :
    NotHyperuniform := by
  exact ArwLower.lower_main.2.2.1

theorem notLittleO_arw :
    NotLittleO := by
  exact ArwLower.lower_main.2.2.2

end ArwHyperuniformityAudit
