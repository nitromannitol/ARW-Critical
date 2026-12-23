# Four sectors of first entries in aligned rotor aggregation

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/rotor-sectors.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/rotor-sectors.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/rotor-sectors-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/rotor-sectors-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee.

Release particles one after another at the origin of the square lattice `ℤ²`. Every site has a rotor, and all rotors
point north at first. To move, a particle rotates the rotor of its site by 90 degrees, north to east to south to west, and
follows it to the next site. It stops as soon as it stands at an empty site, which is then occupied. The rotors stay as
they are between particles. The first particle stays at the origin.

Every other site `z` is entered for the first time by a step east, north, west or south.

From which direction is a site far from the origin first entered?

**The four sectors.** For every `ε > 0` there is an `R` such that for every site `z` with `|z| ≥ R`, with `θ` its angle in
`(−π, π]`, the step that first enters `z` goes

- east, if `|θ| < π/2 − ε`;
- north, if `π/2 + ε < θ < 3π/4 − ε`;
- west, if `|θ| > 3π/4 + ε`;
- south, if `−3π/4 + ε < θ < −π/2 − ε`.

So the plane is divided into a half plane for east, a quarter plane for west, and two sectors of 45 degrees for north and
south. This was a conjecture of Ahmed Bou-Rabee.

**The angular error.** There are constants `C` and `R` such that, if `|z| ≥ R` and `z` lies in one of the four open sectors
(the list above with `ε = 0`) but is first entered by a step in another direction, then the distance from `θ` to the nearest
of the four angles `±π/2`, `±3π/4` is at most `C √(log |z| / |z|)`.

**The proportions.** After `n` particles there are `n − 1` occupied sites other than the origin. As `n` tends to infinity, the
shares of them that were first entered by a step east, north, west and south tend to `1/2`, `1/8`, `1/4` and `1/8`.

## What is proved

The statements are in [`FourSectors/Statements.lean`](FourSectors/Statements.lean). The theorems have no hypotheses and use
only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement | Theorem | Content |
|---|---|---|
| `Theorem1` | `theorem1_holds` | the four sectors |
| `FirstEntryUnique` | `firstEntryUnique_holds` | each site other than the origin has exactly one direction of first entry |
| `RateTheorem` | `rateTheorem_holds` | the angular error |
| `LimitingProportions` | `limitingProportions_holds` | the proportions |

In Lean, `FirstEntry z d` says that some particle after the first one stops at `z` and that its last step was `step d`; the
directions `d = 0, 1, 2, 3` are east, north, west, south. `firstEntry_results` in `FourSectors/Final.lean` has the four
statements together.

**Not claimed.**

- The results are about this one initial configuration of rotors, in the plane, with this one order of the directions.
- The constants are not explicit: the proofs give no values for `C` and `R`.
- The bound on the angular error is not claimed to be optimal, and no rate is stated or proved for the proportions.

## About the proof

1. The aggregate of `n` particles is a disk of radius `√(n/π)` up to a bounded error. This is the theorem of
   [Aligned-Rotor-Aggregation](../aligned-rotor/README.md), on which this library is
   built.
2. Take a fixed displacement, a large aggregate, and a site in the outer half of the disk at which the displacement points
   outward by at least a fixed angle. Such a site is visited at most as often as the site one displacement further in. If
   this failed for arbitrarily large aggregates, it would fail at many sites, which together stretch far along the
   boundary. By conservation of particles there is then a second path, along last departures, on which a violation, for
   any of many displacements, is passed on to the end of the path.
3. Numbers of visits repeat on this second path. This lets the displacement of the violation grow, until the numbers of
   visits at that depth are too large for the violation to hold.
4. A site that has just been occupied has been visited once. If its first entry came from a wrong side, step 2 would give
   further sites with a single visit, one after another toward the inside, up to a depth where every site has more visits.
   In the south sector the contradiction is immediate.
5. For the angular error, step 2 gets a rate. A violation too far along the displacement would give a connected set of
   violations that crosses a slab. Around it runs a closed walk on the dual lattice. On the stretches of this walk in the
   middle of the slab, a function built from the flow of particles never decreases, although its size forces it to
   decrease on one of them. Step 4 is then used over about `√(r log r)` repetitions, where `r` is the radius of the disk.
6. For the proportions: by the four sectors, the lattice points of a slightly smaller disk that are away from the rays and
   from the origin are first entered in the direction of their sector. Counting them bounds every share from below, and in
   the limit the four lower bounds add up to one.

No theorem from the literature is assumed.

## Checking the proofs

```bash
lake exe cache get                          # prebuilt Mathlib
lake build                                  # the library, with the modules of the two libraries below it
python3 -I scripts/forbidden.py FourSectors    # no sorry, axiom, native_decide or unsafe
python3 -I scripts/check_axioms.py          # every theorem uses only the three standard axioms
```

[`FourSectorsAudit/`](FourSectorsAudit/) states the four theorems again with nothing but Mathlib, together
with the fact that every released particle stops, for
[leanprover/comparator](https://github.com/leanprover/comparator). To check what is claimed, it is enough to read
the two files in `Vocabulary/` and `Challenge.lean` there.

Versions: Lean `v4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, laplacian-growth-lean
`2a7087564069ca9a6eaf0c741df27dce0758b1f5`, Aligned-Rotor-Aggregation `141e4301927bbc7fc7ad9ca5218a5e8bd3dc9987`.

## How this was made

The proofs of the four results, that of the angular error included, follow [a text that was generated by AI
models](../../supplementary/rotor-walk/first-entry.pdf) and its supplements [rate](../../supplementary/rotor-walk/rate.pdf) and
[analytic-check](../../supplementary/rotor-walk/analytic-check.pdf), which no person has verified.
The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has yet compared the Lean statements with the manuscript.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
