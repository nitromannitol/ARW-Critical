/-
Theorem `t:main` of `localization.tex` for activated random walk, `d ≥ 2`.

`localizationARW_holds` is `LocalizationARW` with no hypothesis: it is the case `d ≥ 2` of
`SpreadLine.localizationAll_holds`, which holds for every `d ≥ 1`.
-/
import SpreadLine.Main

namespace ArwLocalization

/-- `t:main` for activated random walk. -/
theorem localizationARW_holds : LocalizationARW :=
  SpreadLine.localizationARW_of_all SpreadLine.localizationAll_holds

end ArwLocalization
