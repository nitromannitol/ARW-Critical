import Lake

open Lake DSL

package FinalRotorPaths where

/-- The library of symmetry in final rotors, built from its own folder. It brings the library of the aligned rotor
aggregation with it. -/
require FinalRotors from "../final-rotors"

abbrev strict : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩,
  ⟨`linter.unusedVariables, true⟩,
  ⟨`linter.deprecated, true⟩
]

@[default_target]
lean_lib «FinalRotorPaths» where
  globs := #[.andSubmodules `FinalRotorPaths]
  leanOptions := strict

/-- The comparator pair. Not a default target: the challenge ends in an intentional `sorry`. -/
lean_lib «FinalRotorPathsAudit» where
  globs := #[.submodules `FinalRotorPathsAudit]
  leanOptions := strict
