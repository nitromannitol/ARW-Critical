import Lake

open Lake DSL

package AlignedRotor where

require LaplacianGrowth from git
  "https://github.com/nitromannitol/laplacian-growth-lean.git" @ "2a7087564069ca9a6eaf0c741df27dce0758b1f5"

abbrev strict : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩,
  ⟨`linter.unusedVariables, true⟩,
  ⟨`linter.deprecated, true⟩
]

@[default_target]
lean_lib «AlignedRotor» where
  globs := #[.andSubmodules `AlignedRotor]
  leanOptions := strict

/-- The comparator pair. Not a default target: the challenge ends in an intentional `sorry`. -/
lean_lib «AlignedRotorAudit» where
  globs := #[.submodules `AlignedRotorAudit]
  leanOptions := strict
