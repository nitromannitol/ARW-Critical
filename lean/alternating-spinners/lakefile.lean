import Lake

open Lake DSL

package AlternatingSpinners where

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "81a5d257c8e410db227a6665ed08f64fea08e997"

abbrev strict : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩,
  ⟨`linter.unusedVariables, true⟩,
  ⟨`linter.deprecated, true⟩
]

@[default_target]
lean_lib «AlternatingSpinners» where
  globs := #[.andSubmodules `AlternatingSpinners]
  leanOptions := strict

/-- The comparator pair. Not a default target: the challenge ends in an intentional `sorry`. -/
lean_lib «AlternatingSpinnersAudit» where
  globs := #[.submodules `AlternatingSpinnersAudit]
  leanOptions := strict
