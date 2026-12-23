module

public import DimRed.MainTheorems
public import DimRed.Support.OrbitRepresentative
public import DimRed.Frozen.Definitions.FoldedLift
public import DimRed.Frozen.Definitions.FoldedNeighbors
public import DimRed.Frozen.Definitions.FoldedOdometer
public import DimRed.Frozen.Definitions.Pile
public import DimRed.Frozen.Definitions.TerminalPile
public import DimRed.Frozen.Definitions.Maximum
public import DimRed.Later.Closed
public import DimRed.Later.BoundedDataClosed
public import DimRed.Later.SelfSimilarityClosed
public import DimRed.Later.PointSourceFinite
public import DimRed.Later.LineClosed
public import DimRed.Later.TauBoundary

@[expose] public section

/-!
# Axioms audit

Building this module prints the axiom dependencies of the results restated in
`DimRed/MainTheorems.lean`, the six definitional statements of `DimRed/Frozen/Definitions/`,
the cube orbit representative results, and the fourteen statements of
`DimRed/Later/Statements.lean` on the further problems, with the two lemmas on the hitting time and
the small case of `DimRed/Later/TauBoundary.lean`.
Each must report exactly the three standard foundational axioms of Mathlib: `propext`,
`Classical.choice`, `Quot.sound`; `scripts/check_axioms.py` checks the report against an explicit
list of theorems.

`python3 tools/verify.py`, through its axiom check, prints the axiom closure of every
statement recorded in `ledger/manifest.yaml`.

Nothing is assumed in this development: no theorem takes a cited result as a hypothesis,
and no `axiom` is declared.

This file is not imported by the library root; the report runs when it is built explicitly
(`lake build DimRed.Meta.AxiomsAudit`).
-/

#print axioms DimRed.pt_ind_lemma
#print axioms DimRed.parabolic_comparison
#print axioms DimRed.symmetry_lemma
#print axioms DimRed.general_difference_comparison
#print axioms DimRed.axis_monotonicity
#print axioms DimRed.derivative_bound
#print axioms DimRed.topple_limit
#print axioms DimRed.no_reduction_at_critical_dimension
#print axioms DimRed.radial_laplacian
#print axioms DimRed.base_case
#print axioms DimRed.dimensional_reduction
#print axioms DimRed.terminal_dimensional_reduction
#print axioms DimRed.self_similarity
#print axioms DimRed.sandpile_dimensional_reduction
#print axioms DimRed.sandpile_self_similarity
#print axioms DimRed.base_dimension_consistency
#print axioms DimRed.base_dimension_weak_compatibility
#print axioms DimRed.base_dimension_strong_derivative
#print axioms DimRed.base_dimension_strong_compatibility
#print axioms DimRed.base_dimension_strong_topple

#print axioms DimRed.strict_head_facet
#print axioms DimRed.one_terminal_profile
#print axioms DimRed.one_terminal_derivative
#print axioms DimRed.terminal_odometer_finite

#print axioms DimRed.Frozen.folded_lift_definition
#print axioms DimRed.Frozen.folded_neighbors_definition
#print axioms DimRed.Frozen.folded_odometer_definition
#print axioms DimRed.Frozen.pile_definition
#print axioms DimRed.Frozen.terminal_pile_characterization
#print axioms DimRed.Frozen.maximum_definition

#print axioms DimRed.toSimplexPointN_cubeSym
#print axioms DimRed.toSimplexPointN_eq_self
#print axioms DimRed.existsUnique_cubeSym_inSimplex

#print axioms DimRed.Later.codimZeroTerminal_closed
#print axioms DimRed.Later.codimZeroAllFaces_closed
#print axioms DimRed.Later.regionLarge_closed
#print axioms DimRed.Later.firstDeviation_closed
#print axioms DimRed.Later.dynamicRegion_closed
#print axioms DimRed.Later.squareOnlyCentral_closed
#print axioms DimRed.Later.boundedDataDiff_closed
#print axioms DimRed.Later.secondDiffUnbounded_closed
#print axioms DimRed.Later.boundedSecondDiffFalse_closed
#print axioms DimRed.Later.selfSimilarityAll_closed
#print axioms DimRed.Later.pointSourceFinite_holds
#print axioms DimRed.Later.radUnbounded_closed
#print axioms DimRed.Later.outerAxis_closed
#print axioms DimRed.Later.dimReductionBookTwo_closed
#print axioms DimRed.Later.tau_eq_innerBoundary
#print axioms DimRed.Later.tau_zero_eq_toppleTime
#print axioms DimRed.Later.sandpUnif_side_four_guard
