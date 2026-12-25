import StoredChipsGroups.Main

/-!
The statements of `Challenge.lean`, proved by the library.
-/

set_option autoImplicit false

open StoredChips.Groups

namespace StoredChipsGroupsAudit

/-- **Theorem 1.** For every `a ≥ 2` and `d ≥ 1`, with one number `ρ` for all `q ≥ 1`. -/
theorem density :
    Theorem1 := by
  exact StoredChips.groups_density

/-- **Theorem 2.** The line: the transfer for every `a ≥ 2`, and the power saving for `a = 2`. -/
theorem line :
    Theorem2 := by
  exact StoredChips.groups_line

end StoredChipsGroupsAudit
