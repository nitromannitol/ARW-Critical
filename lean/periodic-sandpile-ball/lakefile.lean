import Lake

open Lake DSL

package PeriodicBall where

require LaplacianGrowth from git
  "https://github.com/nitromannitol/laplacian-growth-lean.git" @ "2a7087564069ca9a6eaf0c741df27dce0758b1f5"

abbrev strict : Array LeanOption := #[
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩,
  ⟨`linter.unusedVariables, true⟩,
  ⟨`linter.deprecated, true⟩
]

@[default_target]
lean_lib «PeriodicBall» where
  globs := #[.andSubmodules `PeriodicBall]
  leanOptions := strict

/-- The comparator pair. Not a default target: the challenge has a `sorry` by design. -/
lean_lib «Audit» where
  globs := #[.submodules `Audit]
  leanOptions := strict
