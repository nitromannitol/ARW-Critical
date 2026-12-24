# Proof check of *Stabilization of the divisible sandpile at the third moment*

This is a check by a second AI agent (Claude Sonnet 5.6), run by Ahmed Bou-Rabee, 24 December 2026. The agent did not write the text. It is the same model as the one that wrote it, so the check is not independent verification. No person has checked the proofs, and nothing here is a formal proof.

Checked version: `third-moment.tex`, SHA-256 `e0f81184a0cce59acd8222afa7d983810b8ab0d93d97c0dab6edd4664e01c232`, and `third-moment.pdf`, SHA-256 `d79d612fd823f5c4990327292de9c86aa53f1c205edee04dcde04f8895d42047`.

The steps were followed on the version with SHA-256 `70d8f92095c872fc2e9f7da23f86ed1b614806919417158d46b6ffb2c0ad003d`. The checked version differs from it in one added clause of the section *Provenance of this text* and in nothing else of the TeX source.

The short draft with the argument from the sixth moment, from which the text was written, is by an AI agent; the records at hand do not name the model.

Result: every step was followed and no gap was found.

## Statement and published inputs

* The theorem is for every infinite connected graph of bounded degree and independent masses with a common law, `E[(σ⁺)³] < ∞` and `E σ ∈ [−∞, 1)`. It gives `sup_x E u_∞(x) < ∞`, hence stabilization almost surely. The abstract says the same.
* The toppling rule and the odometer (emitted mass divided by the degree) agree with those of Bou-Rabee, Peres and Sava-Huss, arXiv:2604.13968.
* Their Theorem 1.3(i) (stabilization for `p > 3`) gives `sup E u^q < ∞` for `q ∈ [1, (p−1)/2)`, so it includes the conclusion with `q = 1`. Their counterexamples cover every `p ∈ (0, 3)`. The paragraph *Endpoint moment conditions* asks the question at `p = 3` in the words the text reports, and asks about two further endpoints.
* These three points were compared with the TeX source of the paper in the repository Divisible-Sandpile-RWRS at commit `e462cafefedccc724eddb3015fde8800b54dc347`. The arXiv version v1, which the bibliography cites, was not fetched and compared.
* The proof uses no result of that paper. Its two lemmas are proved in the text.

## Lemma 1: the odometer and the walk

1. `σ_{n+1} = σ_n + Δe_n` with `e_n = (σ_n − 1)⁺/deg` follows from `min(a, 1) = a − (a − 1)⁺`. Hence `σ_n = σ + Δu_n` and `u_{n+1} = max(u_n, P u_n + ζ)`.
2. `u_{n+1} = (P u_n + ζ)⁺` by induction, using that `u_n` increases in `n`. Monotonicity in `σ` follows, since `ζ` increases with `σ` and `P` preserves order.
3. `M_{n+1} = max(0, ζ(X_0) + M_n ∘ θ)`. For fixed `n` and start vertex, `M_n` takes finitely many values because the walk reaches finitely many vertices, so all expectations exist. The Markov property and the induction give `E_x M_{n+1} ≥ u_{n+1}(x)`. Monotone convergence gives the limit.

## Lemma 2: expected visits

1. The reduction to `x = y` by the first visit is right, and `n = 1` is trivial.
2. `g = δ_y/deg y + (1 − λ) P g`; reversibility gives `Σ g deg = 1/λ`. So `g` is bounded and summable, hence square summable, and summation by parts is justified with bounded degrees.
3. `λ Σ g² deg + (1 − λ) E(g) = g(y) = m > 0`, and `λ ≤ 1/2` gives `E(g) ≤ 2m`.
4. With `r = ⌊m/8⌋`, a geodesic of length `r` exists in an infinite, connected, locally finite graph. Cauchy–Schwarz gives `|g(z_i) − m|² ≤ 2rm ≤ m²/4`.
5. `m ≥ λ (r + 1) m²/4 ≥ λ m³/32`, so `m ≤ √(32n)`.
6. `(1 − 1/n)^j ≥ 1/e` for `j < n`, and `e √32 = 15.38 ≤ 16`.

## Proof of the theorem

1. **Lower truncation.** `E max(σ, −M)` decreases to `E σ` since `σ⁺` is integrable, also when `E σ = −∞`. Raising the masses keeps `σ⁺` and can only increase `u_∞`, by Lemma 1.
2. **Positive payoffs.** Each step lowers `B_n` by at most `K = M + 1`, because `deg ≥ 1`. If `B_n = t > 0` there are at least `t/K` indices `m ≥ n ≥ 1` with `B_m > 0`, which gives (1).
3. **Upper truncation.** `μ_n ∈ [−M, μ]`. The inequality `B_n ≤ Y_n − δn + R_n` uses `μ_n − 1 < 0` with `deg ≤ D`, and `deg ≥ 1` in `R_n`. For every path, `E R_n = n E(S − √n)⁺`, which gives (2).
4. **Moments.** `|ξ| ≤ 2K + T` in both cases `σ ≥ 0` and `σ < 0`. The bounds in (3) use `T ≤ S` and `T ≤ √n`.
5. **Count of times, with ties.** A sorted tuple comes from at most `6!` tuples. For a fixed partition with `r` blocks, the constraints before `t_k` and the target vertex of a repetition are known at time `t_{k−1}`. Lemma 2, applied from the current position, bounds the number of admissible `t_k ∈ [t_{k−1}, n)` by `c₀√n`; a new block allows at most `n`. Hence (4), uniformly in the start vertex.
6. **Sixth moment.** A term in which a vertex occurs once vanishes. The remaining multiplicities are `2+2+2`, `3+3`, `4+2` and `6`, bounded in absolute value by `C`, `C`, `C√n` and `C(1 + E T⁶)`. The resulting powers of `n` are `9/2`, `4`, `9/2` and `7/2`.
7. **One time.** `B_n > 0` forces `R_n > δn/2` or `|Y_n| > δn/2`. Markov's inequality for `Y_n⁶` and (2) give (5).
8. **Sum over `n`.** In (6), the terms `(s − √n)⁺` add to at most `s³`, the terms with `n < s²` of the first kind to at most `s³`, and the terms with `n ≥ s²` to at most `2s³`, separately for `s ≥ 1` and `s < 1`.
9. **Conclusion.** Tonelli's theorem and `E S³ < ∞` give a bound on `E u_∞(x)` which depends on `D`, `M`, `μ` and `E S³` only, so it is uniform in `x`. The vertex set is countable.

## Remarks on wording (no step depends on them)

* "The same paragraph asks about two other endpoints … they are not treated here." As a statement about the general cases this is right. The theorem does include the instances where the endpoint exponent equals 3, for example `p = 1 + 2/d` on `ℤ`.

## Document

The TeX compiles with pdfLaTeX in two runs, without box warnings or undefined references, and the text of the compiled file agrees with that of the PDF beside it. The PDF has five pages, each with the notice that it is AI-generated and not verified by any person, and its author field reads "AI-generated text, unverified".
