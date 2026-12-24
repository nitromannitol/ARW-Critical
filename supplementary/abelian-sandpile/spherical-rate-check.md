# spherical-rate: checks of the text

[spherical-rate.md](spherical-rate.md) is AI-generated text. No person has checked it. The reports summarized here are by AI agents, each a reading by hand, and none is a verification.

## Which file was checked

The source that was checked has SHA-256 `b84be83c2863f7ba930fe541016e68f2af9dccd9ad744b2bd419f946724a9375`. The file here has SHA-256 `725dc21d3b8b26fde77d7ac6d89b438ac057c68b36bdec9f8565278419c93b4f`. Line numbers below, and the "log lines" in the Lean comments, are the same in both.

The file here differs from that source only in its references, which pointed to notes that are not in this repository. They now point to the matching places of [spherical.tex](spherical.tex), and line 3 says what the file is. No statement, formula of the file or step of the proof is changed. The readers read the text with the notes it was written for; none of them has read it against [spherical.tex](spherical.tex) in place of those notes.

## Readings

1. The referee report in [spherical-check.md](spherical-check.md) covers this text in its section "F, logarithmic error" and lists `rate.md`, the earlier name of this file, among the files checked line by line. It found no fatal or serious problem. It remarks that "bounded first differences", after display (1), is to be read as first differences of bounded functions. The report names no checksum.
2. A first further reading of the whole proof judged every step true.
3. A second further reading judged the steps true with one gap, which it called easy.

## The gap

The theorem (line 5) is stated for every `N`, but the second half of the proof (lines 49 to 77) argues for large `n` only. The missing sentence: for the finitely many remaining `N`, and the finitely many source vertices of cell zero, the toppled sets are finite, `R_N` is bounded and `log(2+R_N)` is at least `log 2`, so after enlarging `C` the inner claim is empty and the outer one holds. The first further reading closed it the same way without calling it a gap. The text has not been edited for this.

## Lean

The theorem, for every `N`, is proved in Lean as `cellBounds_holds` in [lean/periodic-sandpile-ball](../../lean/periodic-sandpile-ball), with the source at any vertex of any cell. The readers above have not read the Lean proof.
