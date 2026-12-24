# Code from other libraries

This file lists the code in this folder which is taken or adapted from another library, and what the
files require from other libraries. The tables on `LongRange/` were made from the comments in the files, from the `Exists:`
lines of `LongRange/ShortPieces.lean`, by comparing the text of the declarations with the sources,
and by listing the constants of the two libraries on the activated random walk which the compiled
declarations use.

## Sources

| Key | Source repository | Commit | Licence |
| --- | --- | --- | --- |
| T | https://github.com/nitromannitol/ARW-Critical, folder `lean/arw-threshold` | `eb18597f49c1f8e14756f3206669534b5e339f70` | Apache 2.0 (`LICENSE` of the folder) |
| D | https://github.com/nitromannitol/ARW-Critical, folder `lean/arw-density` | `9682a64781eaa9c61a6116277b54acb760a3e0ec` | Apache 2.0 (`LICENSE` of the folder) |
| M | https://github.com/nitromannitol/Activated-Random-Walk-Monotonicity | `3e9e292e1ab8b4a3b78467da999253403534df96` | Apache 2.0 (`LICENSE`) |
| H | https://github.com/nitromannitol/ARW-Critical, folder `lean/arw-high-dimension` | `ff512e748bbe478afef17af472549ae2447b495c` | Apache 2.0 (`LICENSE` of the folder) |
| L | https://github.com/leanprover-community/mathlib4 | `065356127b1dc0016f66b7283ce0ce2c4055aa55` | Apache 2.0 (`LICENSE`) |

For T, the files here do not record which commit was read. The commit above is the one which last
changed each of the source files named below.

The statements in T are for nearest-neighbour steps. Here a jump is any vector of the lattice.

## Code taken or adapted

The source files are in `Threshold/` of T, except where H is named.

| Our file | What (name here; name in the source) | Source file |
| --- | --- | --- |
| `LongRange/ArrivalPiece.lean` | `legal_append`, `legal_snoc`; from `legalFor_append`, `legalFor_snoc`. The file says that the lemmas of its section on lists of topplings are adapted from `RunFacts.lean` | `RunFacts.lean` |
| `LongRange/RunTools.lean` | `run_snoc`, `run_count`, `run_snoc_fst`; from `runList_snoc`, `runList_snd`, `runList_snoc_fst` | `RunFacts.lean` |
| `LongRange/EndPiece.lean` | `useStep_apply`, `measurableSet_state`, `measurableSet_legal`, `measurable_range`; from `useInstr_apply`, `measurableSet_state_mem`, `measurableSet_legalFor`, `measurableSet_visited` with `measurable_R` | `Measure.lean` |
| `LongRange/EnvLevels.lean` | `env_resample`; the argument of `map_update_pi` | `SleeperMean.lean` |
| `LongRange/MarkLaws.lean` | `coin_prob`; the proof of `isProbabilityMeasure_coin` | `SleeperMean.lean` |
| `LongRange/PotentialPiece.lean` | `lintegral_coord_mul`; the independence argument of `indepFun_bit` | `AdaptiveTree.lean` |
| `LongRange/Model/BoxPiece.lean` | `sum_move` and the bound on the particles in `BoxPiece_holds`; the count of `sum_count_le` and `particles_le`, written again for any jump law | `BoxStable.lean` |
| `LongRange/Model/GapLawPiece.lean` | the proof of `GapLawStmt_holds`, for any step law on a countable group in place of nearest-neighbour steps; 513 of the 818 lines of the file are unchanged | `HighDimSeeded/Proofs/GapLaw.lean` of H |
| `LongRange/Seed/ContinuityCore.lean` | the whole file: a copy, with another namespace and import; 660 of its 682 lines are unchanged. The definitions `expNeg` and `ContinuityStmt` come from `HighDimSeeded/TailPieces.lean` | `HighDimSeeded/Proofs/Continuity.lean` of H |

The `NOTICE` of the folder T says that parts of `RunFacts.lean`, `Measure.lean` and `SleeperMean.lean`
are themselves taken from other folders of ARW-Critical (`lean/arw-density` and
`lean/arw-point-source`, both Apache 2.0), and names the files and commits.

## Definitions with the same or nearly the same text

No comment in our files says that these were taken. They are listed because their text is the same
as, or close to, that of the source.

| Our file | What | Source |
| --- | --- | --- |
| `LongRange/Statements.lean` | `sOf`, `uOf`, `coin` (same text) | T, `Threshold/Statements.lean` |
| `LongRange/Statements.lean` | `Env`, `law`, `seedInit`, `run`, `Legal`, `R`, `theta`, `rhoStar`; in the source `Env`, `law`, `initState`, `runList`, `Legal`, `R`, `theta`, `rhoStar` | T, `Threshold/Statements.lean` |
| `LongRange/Statements.lean` | `Step`, `instMeasurableSpaceStep`, `useStep`; in the source `Instr`, `instMeasurableSpaceInstr`, `useInstr` | D, `ArwDensity/Defs.lean` |
| `LongRange/WalkShells.lean` | `box_mono`, `exists_box`; in the sources `bridge_box_mono`, `bridge_subset_box`, `exists_subset_box` | T, `Threshold/Bridge.lean`; D, `ArwDensity/Means.lean` |

## The files of the theorem on the critical density

The files which `LongRange/RootExpansion.lean` and `LongRange/RootUnique.lean` import, beyond those of
the theorem on the threshold, were written for this folder. They were compared with the text of the
declarations of the libraries in ARW-Critical; what was found is here.

| Our file | What | Source |
| --- | --- | --- |
| `LongRange/Tree/TreeMarkPiece.lean` | `measurePreserving_update_infinitePi`, taken; the header of the file says so | H, `HighDimSeeded/Proofs/ReleaseLaw.lean` |
| `LongRange/Tree/RankReal.lean` | `sOf_mem`, nearly the same text | H, `HighDimSeeded/Proofs/Shared/RetPath4.lean` |
| `LongRange/Model.lean` | `TLegal`, `odometer`, close in text to `MLegal`, `modo` | D, `ArwDensity/MissPieces.lean` |

Code of H is copied and H is not imported: its folder requires further libraries.

## The comparator challenge and the scripts

| Our file | What | Source |
| --- | --- | --- |
| `LongRangeAudit/Vocabulary/Statements.lean` | `actives`, `arrive`, `sleepTry`, `Site`, word for word, so that the comparator can match them | M, `ArwMonotonicity/Statements.lean` |
| `LongRangeAudit/Vocabulary/RootExpansionStatements.lean` | definitions and the statement, word for word from `LongRange/` of this folder | this folder |
| `scripts/forbidden.py` | the file, unchanged | T, `scripts/forbidden.py` |
| `scripts/check_axioms.py`, `scripts/check_pair.py`, `scripts/run_comparators.sh` | the files, with the names and the number of theorems of this folder | T, the files of the same names |
| `scripts/sandbox_bwrap.sh` | the file, unchanged | T, `scripts/sandbox_bwrap.sh` |

In T these scripts were last changed at the commit of T above. The files `lakefile.toml`,
`lake-manifest.json` and `formalization.yaml` and the layout of `LongRangeAudit/` follow those of T.

## What the files require

| What | From | Source file |
| --- | --- | --- |
| `box` | D | `ArwDensity/Defs.lean` |
| `firstStep_holds` | D | `ArwDensity/FirstStep.lean` |
| `MStacks`, `moveLaw`, `moveMeasure`, `mrun`, `shiftAt` | D | `ArwDensity/MissPieces.lean` |
| `isProbabilityMeasure_moveLaw`, `moveLawSpec_holds`, `moveLaw_apply` | D | `ArwDensity/MoveLawSpec.lean` |
| `mrun_cons` | D | `ArwDensity/OdoExchange.lean` |
| `Admissible`, `Admissible.lam_pos`, `Admissible.mk`, `Admissible.nonneg`, `Admissible.row_le_one`, `Conf`, `Data`, `Data.P`, `Data.lam`, `Data.mk`, `Site`, `actives`, `arrive`, `attempt`, `jump`, `leave`, `ofPattern`, `sleepTry` | M | `ArwMonotonicity/Statements.lean` |
| `Move`, `active_move`, `actives_arrive_pos`, `deliver`, `deliver_deliver`, `diamond`, `eq_stab_of_harmonic`, `exists_bound`, `harmonic_stab`, `iterate_ostep_add`, `iterate_ostep_const`, `iterate_ostep_mono_on`, `iterate_ostep_smul`, `localMap`, `mass_move_le`, `move`, `moveWt`, `move_addParticle`, `move_eq`, `onStable_of_stable`, `onStable_of_unstable`, `ostep_choice`, `ostep_of_stable`, `site`, `site_apply_ne`, `site_comm_ne`, `stab_addParticle`, `stab_of_stable`, `stab_one`, `target`, `tendsto_stab`, `tendsto_topple`, `toppleW_eq_sum`, `topple_comm`, `topple_congr_move` | M | `ArwMonotonicity/Abelian.lean` |
| `count`, `count_arrive'`, `count_sleepTry`, `mass`, `sink_nonneg`, `sleepProb`, `sleepProb_lt_one`, `sleepProb_pos`, `topple`, `topple_add`, `topple_const`, `topple_mono`, `topple_mono_of`, `topple_smul` | M | `ArwMonotonicity/Absorption.lean` |
| `HarmonicOn`, `StableOn`, `addParticle`, `onStable`, `ostep`, `stab` | M | `ArwMonotonicity/BStatements.lean` |
| `arrive_ne_sleeper` | M | `ArwMonotonicity/Projection.lean` |
| the Mathlib declarations, among them those named in the `Exists:` lines | L | `Mathlib/` |

`lakefile.toml` requires D by the path `../arw-density`, and D requires the library of M by the path
`../arw-monotonicity`, the folder `lean/arw-monotonicity` of ARW-Critical (Apache 2.0). Its modules
in `ArwMonotonicity/` have the same text as those of M at the commit above.

## Named in the `Exists:` lines, with no copied text found

`LongRange/ShortPieces.lean` also names, as patterns or as facts which exist in T: `integral_run`,
`push`, `step`, `arrival`, `count_runList`, `legal_snoc`, `inv_push`, `inv_state`
and `isProbabilityMeasure_law`. The comparison of texts found no declaration
here which copies one of them.
