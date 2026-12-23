# Constant-distance circularity for aligned rotor aggregation

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/aligned-rotor.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/aligned-rotor.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/aligned-rotor-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/aligned-rotor-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee.

Release `n` particles one after another at the origin of the square lattice `ℤ²`. Every site has a rotor, and all rotors
point north at first. To move, a particle rotates the rotor of its site by 90 degrees, north to east to south to west, and
follows it to the next site. It stops as soon as it stands at an empty site, which is then occupied. The rotors stay as
they are between particles. Let `A` be the set of occupied sites after the `n` particles.

**Theorem.** There is a constant `C` such that for every `n ≥ 1`, with `r = √(n/π)`,

- each site `x` with `|x| < r − C` has sent out a particle, and so is occupied;
- each occupied site `x` satisfies `|x| < r + C`.

So `A` looks like the disk with `n` as its area, and the radial error stays below one constant for all `n`.

## What is proved

The statements are in [`AlignedRotor/Statements.lean`](AlignedRotor/Statements.lean). The theorems have no hypotheses
and use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement | Theorem | Content |
|---|---|---|
| `alignedCircularity` | `alignedCircularity_holds` | the theorem above; the aggregate exists |
| `alignedRelease` | `alignedRelease_holds` | every released particle stops, and the result is this aggregate |
| `alignedStack_departures` | `alignedStack_departures_holds` | from each site the departures go east, south, west, north, and again |

In Lean, `IsStackAggregate alignedStack (Pi.single 0 n) A v` says that `A` is the final set of occupied sites and `v x`
the number of departures from `x`, for `n` particles that start at the origin and move in any legal order. The second
theorem links this to particles that are released one after another.

**Not claimed.**

- The theorem is about this one initial configuration of rotors, in the plane, with this one order of the directions. It
  says nothing about other rotors, other orders or other dimensions.
- The proof gives no value for `C`.

## Background

Jim Propp proposed rotor aggregation and asked why its aggregates are so close to disks. Levine and Peres proved that
the limit shape is a ball in every dimension. Their bounds for the radial error are a logarithm on the inside and a
power of `r` on the outside [LP1], and later a logarithm on both sides [LP2]. In [LP2] they ask whether the error is
bounded. The theorem here answers this for all rotors north in the plane; for general rotors the question is not
answered here. It is also posed as a problem in the draft of the textbook *Discrete Laplacian Growth: Sandpiles, Rotors,
and DLA* by Ahmed Bou-Rabee, Lionel Levine and Yuval Peres, which is formalized in
[laplacian-growth-lean](https://github.com/nitromannitol/laplacian-growth-lean).

## About the proof

Let `D` be the largest radial error for `n` particles. The proof shows that `D` cannot be large.

1. The number of departures, divided by four, is compared with the solution of the obstacle problem for the disk. The
   difference solves a Laplace equation whose right-hand side is the divergence of a bounded field.
2. This field averages out. The average is computed for periodic patterns of rotors. An energy inequality, which uses that
   the net flows are integers and that the last rotors form no cycle, carries this over to the aggregate, near the circle at
   depths larger than `D²`.
3. So the difference is close to an affine function on every scale, and the slopes on neighboring scales are close to each
   other. The sum of the changes over all scales is bounded.
4. If `D` were not bounded, the aggregates near a point of largest error, rescaled by `D`, would have a limit. The limit
   satisfies an equation in the plane that has only one solution, and this solution has no radial error.

The potential kernel of the lattice, its asymptotics and a first bound for the shape come from
[laplacian-growth-lean](https://github.com/nitromannitol/laplacian-growth-lean). No theorem from the literature is assumed.

In a few places the Lean proof takes another way than the manuscript: the potential near the circle is written as one
Cauchy transform, local energies come from an energy inequality on the lattice, and the uniqueness of the limit is proved by
an energy estimate with a logarithmic cut-off.

## Checking the proofs

```bash
lake exe cache get                          # prebuilt Mathlib
lake build                                  # the library, with the modules of laplacian-growth-lean that it uses
python3 -I scripts/forbidden.py AlignedRotor   # no sorry, axiom, native_decide or unsafe
python3 -I scripts/check_axioms.py          # every theorem uses only the three standard axioms
```

[`AlignedRotorAudit/`](AlignedRotorAudit/) states the three theorems again with nothing but Mathlib, for
[leanprover/comparator](https://github.com/leanprover/comparator). To check what is claimed, it is enough to read
the two files in `Vocabulary/` and `Challenge.lean` there.

Versions: Lean `v4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, laplacian-growth-lean
`2a7087564069ca9a6eaf0c741df27dce0758b1f5`.

## How this was made

The proof follows [a text that was generated by AI models](../../supplementary/rotor-walk/aligned-rotor.pdf), which no person has verified.
The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has yet compared the Lean statements with the manuscript.

## References

- [LP1] L. Levine and Y. Peres, *Strong spherical asymptotics for rotor-router aggregation and the divisible sandpile*,
  Potential Analysis 30 (2009), 1–27, [arXiv:0704.0688](https://arxiv.org/abs/0704.0688).
- [LP2] L. Levine and Y. Peres, *Laplacian growth, sandpiles and scaling limits*,
  [arXiv:1611.00411](https://arxiv.org/abs/1611.00411).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
