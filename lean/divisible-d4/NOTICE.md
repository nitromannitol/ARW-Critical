# Notice

Copyright Ahmed Bou-Rabee. Apache License 2.0, see `LICENSE`.

This folder copies no file of another library. Some files of `D4Audit/Vocabulary/`, the part of the audit which uses Mathlib
alone, copy declarations word for word from two libraries; the only change is the outer namespace `D4Audit`. Each of these files
names its sources.

| File in `D4Audit/Vocabulary/` | Copied from | Commit | Licence |
|---|---|---|---|
| `Domain.lean` | Divisible-Sandpile-Percolation: `Sandpile/Continuum/DomainSobolev/{Domain,Lattice,GraphCharts}.lean`, `Sandpile/Support/{ContCell,ContWeightedLimit}.lean` | db2d3018c68e7c44d4ea83af0bf7c9ab1ca0da3c | Apache License 2.0 |
| `Fourier.lean` | Divisible-Sandpile-Percolation: `Sandpile/Continuum/DomainSobolev/Fourier.lean` | db2d3018c68e7c44d4ea83af0bf7c9ab1ca0da3c | Apache License 2.0 |
| `Lattice.lean` | Divisible-Sandpile-Percolation: `Sandpile/{Basic,Law}.lean`, `Sandpile/Support/Kernel.lean` | db2d3018c68e7c44d4ea83af0bf7c9ab1ca0da3c | Apache License 2.0 |
| `Lattice.lean` | Lattice-Probability: `LatticeProb/Lattice/Site.lean`, `LatticeProb/Prob/ProductMeasuresAndResampling/IID.lean` | 4813e841be22ce80bb1ad2d24ba606a63eb98b8a | Apache License 2.0 |
| `Third.lean` | Divisible-Sandpile-Percolation: `Sandpile/Walk.lean` | db2d3018c68e7c44d4ea83af0bf7c9ab1ca0da3c | Apache License 2.0 |
| `Third.lean` | Lattice-Probability: `LatticeProb/Prob/ProductMeasuresAndResampling/IID.lean`, `LatticeProb/Walk/LocalLimitTheorem/LocalCLT.lean` | 4813e841be22ce80bb1ad2d24ba606a63eb98b8a | Apache License 2.0 |
| `Sobolev.lean` | Divisible-Sandpile-Percolation: `Sandpile/Continuum/{Kernel,Sobolev}.lean` | db2d3018c68e7c44d4ea83af0bf7c9ab1ca0da3c | Apache License 2.0 |
| `Sobolev.lean` | Lattice-Probability: `LatticeProb/Analysis/Sobolev/{Defs,SobolevYoungConvolution,DualityAssembly,PlancherelPackaging,TestFn,TestFnSub}.lean` | 4813e841be22ce80bb1ad2d24ba606a63eb98b8a | Apache License 2.0 |

`D4Audit/Vocabulary/Setting.lean` copies `D4/Statements.lean` of this folder, and `D4Audit/Vocabulary/Further.lean`
copies from `D4/Stage2/Statements2.lean` and `D4/Stage2/Further.lean` of this folder. `D4Audit/Vocabulary/Third.lean`
also copies from `D4/Objects.lean`, `D4/Pieces/Charge.lean` and `D4/Stage3/Statements3.lean` of this folder.

Lake fetches the libraries below at the commits given. Their copyright notices, licences and attributions are in those
repositories.

| Library | Source | Commit | Licence |
|---|---|---|---|
| Divisible-Sandpile-Percolation | github.com/nitromannitol/Divisible-Sandpile-Percolation | db2d3018c68e7c44d4ea83af0bf7c9ab1ca0da3c | Apache License 2.0 |
| Lattice-Probability (required by the library above) | github.com/nitromannitol/Lattice-Probability | 4813e841be22ce80bb1ad2d24ba606a63eb98b8a | Apache License 2.0 |
| Mathlib | github.com/leanprover-community/mathlib4 | 065356127b1dc0016f66b7283ce0ce2c4055aa55 | Apache License 2.0 |
