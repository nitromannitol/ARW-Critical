# Reversing the exit lists of a rotor walk

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/rotor-reversal.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/rotor-reversal.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/rotor-reversal-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/rotor-reversal-comparator.yml)

On a locally finite simple graph, reverse each cyclic order and advance each initial rotor once. Then the passage time, the number of circuits, from x to y equals the reversed passage time from y to x, if both mechanisms terminate from every finite nonempty set. one_round needs termination only for the two routings. The disk question for the limit shape stays open. The Lean proof is not the proof of the text: it uses least action against the complementary turn. The corollary of the text on limit shapes is not in Lean.

## The circuit map

Let $G$ be a locally finite simple graph with a cyclic permutation $R_v$ of the neighbors of each vertex and an initial neighbor $\rho_v$. A mechanism requires a neighbor at every vertex. Advance before moving. At degree $d$ the exits are $R_v\rho_v,\ldots,R_v^d\rho_v=\rho_v$. Replacing $(R_v,\rho_v)$ by $(R_v^{-1},R_v\rho_v)$ reads this list backwards.

For a finite seed $S$, place one particle at the outer endpoint of each edge leaving $S$. Route particles outside $S$ using shared rotors until absorbed in $S$. Termination means some finite legal sequence leaves no particles outside. The circuit map $F(S)$ adds to $S$ every vertex fired in such a completion. Each iteration starts with the given initial rotors. Write $B$ for the other circuit map.

Lean allows any two systems satisfying `Opposite`. At each vertex, exits in positions $i,j>0$ in the respective lists differ whenever $i+j\le d$. The following names are in `Rotor.Reversal` in [Main.lean](RotorReversal/Main.lean). [Statements.lean](RotorReversal/Statements.lean) gives the exact quantified propositions with suffix `_statement` and proofs with suffix `_holds`.

* `opposite_backward` proves that the reversal above satisfies `Opposite`.
* `one_round` gives $F(S)\cap T=\varnothing\iff S\cap B(T)=\varnothing$ for finite sets whenever those two routings terminate.

For the remaining results both systems terminate for every nonempty finite seed. Take nonempty finite $S,T$, vertices $x,y$ and $n\ge0$.

* `iterate` gives $F^n(S)\cap T=\varnothing\iff S\cap B^n(T)=\varnothing$.
* `reach_iff` gives $y\in F^n(\{x\})\iff x\in B^n(\{y\})$.
* `union_property` gives $F^n(S)=\bigcup_{x\in S}F^n(\{x\})$ by membership.
* `passage` gives $\tau_F(x,y)=\tau_B(y,x)$, where $\tau_F(x,y)=\inf\{n\in\mathbb N:y\in F^n(\{x\})\}$.
* `passage_backward` specializes this equality to the inverse successor and shifted initial rotor.

The text assumes connectivity. Lean uses the natural-number infimum in [Routing.lean](RotorReversal/Routing.lean), which gives zero for an empty set of indices. For vertices in different components the equality still holds with this convention.

The proof counts a full turn at each seed vertex, including internal edges. Balance then bounds a legal prefix of the opposite routing by the exits left unused in each turn. Interchanging the systems gives the converse.

## Checking the package

Run these commands here with Lean v4.32.0. For the last command install comparator, lean4export, nanoda and landrun at the revisions in the [audit workflow](../../.github/workflows/rotor-reversal-comparator.yml). The script lists their environment variables.

```sh
python3 -I scripts/forbidden.py RotorReversal
python3 -I scripts/check_pair.py
lake exe cache get
lake build
python3 -I scripts/check_axioms.py
lake build RotorReversal RotorReversalAudit
bash scripts/run_comparators.sh
```

Only the audit Challenge contains intentional proof placeholders. See the [audit guide](RotorReversalAudit/README.md).

## Related work and provenance

[Bou-Rabee and Peres](https://arxiv.org/abs/2608.23545) define the boundary routing and circuit clock. Theorem 2 of Giacaglia, Levine, Propp and Zayas-Palmer, [Local-to-global principles for rotor walk](https://arxiv.org/abs/1107.4442), concerns reversal of periodic hitting sequences at specified targets.

The Lean code was written with AI assistance, using GPT-6.3 Astra (Codex), under the direction of Ahmed Bou-Rabee. The fourteen supporting modules come from rotor-23 at 44fd938 under Apache-2.0. Only import prefixes changed in those files and in the supplied reversal proof. The [supplementary text](../../supplementary/rotor-walk/rotor-reversal.pdf) is AI-generated and unverified. No person has yet compared the Lean statements with the text.
