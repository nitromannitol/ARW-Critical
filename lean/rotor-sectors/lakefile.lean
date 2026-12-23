import Lake

open Lake DSL

package FourSectors where

require AlignedRotor from git
  "https://github.com/nitromannitol/Aligned-Rotor-Aggregation.git" @ "141e4301927bbc7fc7ad9ca5218a5e8bd3dc9987"

abbrev strict : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩,
  ⟨`linter.unusedVariables, true⟩,
  ⟨`linter.deprecated, true⟩
]

@[default_target]
lean_lib «FourSectors» where
  globs := #[.andSubmodules `FourSectors]
  leanOptions := strict

/-- The comparator pair. Not a default target: the challenge ends in an intentional `sorry`. -/
lean_lib «FourSectorsAudit» where
  globs := #[.submodules `FourSectorsAudit]
  leanOptions := strict
