import Lake

open Lake DSL

package FinalRotors where

require AlignedRotor from git
  "https://github.com/nitromannitol/Aligned-Rotor-Aggregation.git" @ "141e4301927bbc7fc7ad9ca5218a5e8bd3dc9987"

abbrev strict : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩,
  ⟨`linter.unusedVariables, true⟩,
  ⟨`linter.deprecated, true⟩
]

@[default_target]
lean_lib «FinalRotors» where
  globs := #[.andSubmodules `FinalRotors]
  leanOptions := strict

/-- The comparator pair. Not a default target: the challenge ends in an intentional `sorry`. -/
lean_lib «FinalRotorsAudit» where
  globs := #[.submodules `FinalRotorsAudit]
  leanOptions := strict
