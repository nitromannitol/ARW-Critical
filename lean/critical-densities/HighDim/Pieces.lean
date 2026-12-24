/-
The pieces. STATEMENTS ONLY, nothing here is proved. Root.lean derives the theorems from them.

Line numbers "l." are those of driven.tex (SHA256 802fbba52fdb). "Size" is a guess in lines.
A piece with arrows takes the earlier pieces as premises.
-/
import HighDim.Defs

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-! ## Part A: activated random walk

### A.1 The three statements from which the expansion follows -/

/-- The mean density on any finite set is its Taylor polynomial of degree `2J` in the retention,
up to `(2d)^-(J+1)` (l.307-327). -/
def TruncMean : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ J : ℕ, ∃ C : ℝ, ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d → ∀ V : Finset (Site d),
    V.Nonempty →
    |meanDens d lam V - ∑ n ∈ Finset.range (2 * J + 1), mcoef d lam V n / V.card|
      ≤ C / (2 * (d : ℝ)) ^ (J + 1)

/-- Each coefficient per site of the large cubes tends to a polynomial in `d` of degree at most
`n/2`, over `(2d)^n` (l.327-331). -/
def CoeffPoly : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ n : ℕ, ∃ P : Polynomial ℝ, 2 * P.natDegree ≤ n ∧ ∀ d : ℕ, 1 ≤ d →
    Tendsto (fun w => mcoef d lam (cube d w) n / (w : ℝ) ^ d) atTop
      (𝓝 (P.eval (d : ℝ) / (2 * (d : ℝ)) ^ n))

/-- The coefficients of degree at most four (l.343-393). `c` is the edge term of degree four,
which only enters the order `d^-3`. -/
def LowCoeffs : Prop :=
  ∀ lam : ℝ, 0 < lam →
    let s := lam / (1 + lam)
    let u := 1 - s
    ∃ c : ℝ, ∀ d : ℕ, 1 ≤ d →
      let L : ℕ → ℝ → Prop := fun n v =>
        Tendsto (fun w => mcoef d lam (cube d w) n / (w : ℝ) ^ d) atTop (𝓝 v)
      L 0 s ∧ L 1 0 ∧ L 2 (2 * s * u * d / (2 * d) ^ 2) ∧
      L 3 (-2 * s ^ 2 * u ^ 2 * d / (2 * d) ^ 3) ∧
      L 4 ((2 * s * u * (2 - s) * (d * (2 * d - 1)) + 4 * s * u * (d * (d - 1)) + c * d)
        / (2 * d) ^ 4)

/-! ### A.2 Identities and the loop bound -/

/-- **A1** (l.162-166, l.318). The tilted probability of `G_V` is the determinant times the
moment generating function of the number of sleepers.
Route: tilt the bits at `0` out of the product (they are independent); `ShiftBijection_holds`
moves the law given `G` to the law given `F`; `TerminalLawARW_holds` identifies the law;
`SelectionProb_holds` gives the determinant.
Extreme cases: `V` empty (both sides `1`); `t = 0` gives `Phi = det (1 - x)`. Size 150. -/
def TiltIdentity : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x : Matrix V V ℝ), Good x → ∀ lam : ℝ, 0 < lam →
    ∀ t : ℝ,
      let s := lam / (1 + lam)
      Phi (arwSite s) x t * (1 - s + s * Real.exp t) ^ Fintype.card V
        = (1 - x).det *
            ∑ y : V → Bool, ArwMonotonicity.law ⟨x, fun _ => lam⟩ (fun _ => 1) y
              * Real.exp (t * occ y)

/-- **A2** (`eq:loop`, l.307-314). The trace series of `-log det` and its tail; the coefficients
of `log det (1 - pW)`.
Route: `W` is symmetric with spectrum in `(-1, 1)`; `tr W^n` is at most `|V|` times the return
probability on `ℤ^d`, which is at most P(all axes even) times `C(n, n/2) 2^-n`; this probability is
`E (mean of signs)^n`, decreasing in `n`, and the series of `C(n, n/2) 2^-n` over `n` is `log 2`.
Exists: Mathlib eigenvalues of Hermitian matrices. Extreme cases: odd `n` gives `0`; `V` empty.
Size 300. -/
def LoopBound : Prop :=
  ∀ ℓ : ℕ, ∃ C : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ V : Finset (Site d),
    0 < (1 - walkM d V).det ∧
    Summable (fun n : ℕ => (walkM d V ^ (n + 1)).trace / (n + 1)) ∧
    Real.log (1 - walkM d V).det = -∑' n : ℕ, (walkM d V ^ (n + 1)).trace / (n + 1) ∧
    (∑' n : ℕ, if ℓ ≤ n then (walkM d V ^ (n + 1)).trace / (n + 1) else 0)
      ≤ C * V.card / (2 * (d : ℝ)) ^ ((ℓ + 2) / 2) ∧
    ∀ n : ℕ, 1 ≤ n →
      coef (fun p => Real.log (1 - p • walkM d V).det) n = -(walkM d V ^ n).trace / n

/-! ### A.3 The cluster expansion, for every bit law and step matrix -/

/-- **A3** (l.262-270). The violations of size at most `ℓ` are the union of the strongly connected
elementary events.
Route: a minimal violating `w`; choose `w j` distinct arrows into each `j`; a source component of
the chosen digraph still violates. Exists: `count`, `dep`. Extreme cases: `ℓ = 0` (both empty);
loops are allowed in a specification and have probability zero later. Size 150. -/
def Violations : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x : Matrix V V ℝ) (ℓ : ℕ),
    Gcut x ℓ = avoid (Finset.univ : Finset (Spec V ℓ))

/-- **A4** (l.272-275). The probability of an intersection, and independence of events on
disjoint sites.
Route: `law` is `dirLaw.prod bits`; both are products over sites and slots; the event is a cylinder
in the letters and a set in the bits. Extreme cases: two different targets for one slot (`0`);
`F` empty (`1`). Size 200. -/
def Factorization : Prop :=
  ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (V : Type) [Fintype V] [DecidableEq V] (x : Matrix V V ℝ), Sub x → ∀ (t : ℝ) (ℓ : ℕ),
    (∀ F : Finset (Spec V ℓ), probI β x t F =
      (if ∀ a ∈ slots F, ∀ b ∈ slots F, a.1 = b.1 → a.2.1 = b.2.1 → a.2.2 = b.2.2
        then ∏ a ∈ slots F, x a.1 a.2.2 else 0) * bitP β F t) ∧
    ∀ F G : Finset (Spec V ℓ), (∀ S ∈ G, Disjoint (fverts F) (sverts S.1)) →
      (mu β x t (inter F ∩ avoid G)).toReal
        = (mu β x t (inter F)).toReal * (mu β x t (avoid G)).toReal

/-- **A5** (l.272-274). `c(t)` of activated random walk has bounded derivatives.
Route: only the bits at `0` depend on `t`; `c(t)` is a polynomial of degree at most `ℓM` in the
`tilt s t` of bounded many sites, with coefficients in `[0,1]`. Size 120. -/
def SmoothARW : Prop := ∀ s : ℝ, 0 < s → s < 1 → SmoothBits (arwSite s)

/-- **A6** (`eq:count`, l.276-279). The counting bound.
Route: the union of the digraphs of a connected family is strongly connected; so each axis used
occurs twice among the `n` slot occurrences; finitely many patterns, at most `C d^(n/2)`
embeddings rooted at `v`, each of weight `(2d)^-n` or zero. Extreme cases: loops and
non-neighbours have weight zero; `n = 0` with `v` in the union is impossible. Size 300. -/
def Counting : Prop :=
  ∀ ℓ M : ℕ, ∃ C : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ (V : Finset (Site d)) (v : V) (n : ℕ)
    (T : Finset (List (Finset (Spec V ℓ)))),
    (∀ τ ∈ T, Bounded M τ ∧ v ∈ fverts (tunion τ) ∧ tslots τ = n) →
    ∑ τ ∈ T, (τ.map fun F => ∏ a ∈ slots F, walkM d V a.1 a.2.2).prod
      ≤ C / (2 * (d : ℝ)) ^ ((n + 1) / 2)

/-- **A7** (l.283-287). For large `d` the walk at any retention is small.
Route: `eq:small` from A4 and A6; then induction on `|G|` as in the text. Extreme cases:
`ℓ = 0` or `B = 0` (no specification, or only `F` empty). Size 200. -/
def WalkSmall : Prop :=
  Factorization → Counting → ∀ ℓ B : ℕ, ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d →
    ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
      (V : Finset (Site d)) (p t : ℝ), 0 ≤ p → p ≤ 1 → Small β ℓ B (p • walkM d V) t

/-- **A8a**. Bonferroni's inequality (l.299).
Route: induction on `Γ`, or the pointwise inequality for indicators by the alternating sum of
binomial coefficients. Extreme cases: `Γ` empty; `K = 0`. Size 100. -/
def Bonferroni : Prop :=
  ∀ (Ω ι : Type) [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : ι → Set Ω) (E : Set Ω) (Γ : Finset ι) (K : ℕ),
    (∀ i ∈ Γ, MeasurableSet (A i)) → MeasurableSet E →
    |μ.real (E ∩ ⋂ i ∈ Γ, (A i)ᶜ)
        - ∑ I ∈ Γ.powerset.filter (fun I => I.card ≤ K), (-1 : ℝ) ^ I.card * μ.real (E ∩ ⋂ i ∈ I, A i)|
      ≤ ∑ I ∈ Γ.powersetCard (K + 1), μ.real (E ∩ ⋂ i ∈ I, A i)

/-- **A8b** (l.299-301). One step of the recursion: `eq:rec`, inclusion-exclusion in numerator and
denominator, the geometric series; the error is a polynomial with nonnegative coefficients in
conditional probabilities.
Route: `avoid G = avoid H ∩ avoid Γ`; `condP H F = probI F` by A4; A8a for the two
inclusion-exclusions; `q ≤ ∑ condP H {A} ≤ 1/2` by `Small` and `card (sverts S) ≤ ℓ`.
Extreme cases: `Γ` empty (all sums empty, error `0`); `K = 0`. Size 200. -/
def OneStep : Prop := Factorization → Bonferroni →
  ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (V : Type) [Fintype V] [DecidableEq V] (x : Matrix V V ℝ), Sub x → ∀ (t : ℝ) (ℓ B K : ℕ)
    (G F : Finset (Spec V ℓ)), Small β ℓ B x t → F.Nonempty → F.card + K + 1 ≤ B →
    let Γ := G.filter fun S => ¬ Disjoint (sverts S.1) (fverts F)
    let H := G \ Γ
    let J := Γ.powerset.filter fun I => I.Nonempty ∧ I.card ≤ K
    let N := probI β x t F + ∑ I ∈ J, (-1 : ℝ) ^ I.card * condP β x t H (F ∪ I)
    let Na := probI β x t F + ∑ I ∈ J, condP β x t H (F ∪ I)
    let q := ∑ I ∈ J, (-1 : ℝ) ^ (I.card + 1) * condP β x t H I
    let qa := ∑ I ∈ J, condP β x t H I
    let q1 := ∑ S ∈ Γ, condP β x t H {S}
    let eN := ∑ I ∈ Γ.powersetCard (K + 1), condP β x t H (F ∪ I)
    let eq := ∑ I ∈ Γ.powersetCard (K + 1), condP β x t H I
    |condP β x t G F - N * ∑ k ∈ Finset.range (K + 1), q ^ k|
      ≤ 2 * eN + Na * (2 * q1 ^ (K + 1) + (K : ℝ) ^ 2 * (1 + qa) ^ K * eq)

/-- **A8c**. Sums and products of expansions. A product keeps the smaller of the two counts of
events, `m₁` and `card F + m₂`; if neither factor has terms, the counts add.
Route: `tval (a ++ b) = tval a * tval b`, `tevents` adds; a term of the left factor contains `F`;
a tuple has at most `length + 1` splits, which bounds the coefficients. Third clause: a finite sum
whose tuples each come from at most `N` of the summands. Extreme cases: empty `T`, `R`, `J`.
Size 300. -/
def ExpAlgebra : Prop :=
  (∀ M : ℕ, ∀ C : ℝ, ∃ M' : ℕ, ∃ C' : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (ℓ : ℕ)
      (E₁ E₂ : Exp V ℓ) (F : Finset (Spec V ℓ)) (m₁ m₂ : ℕ),
      E₁.Fits M C m₁ F → E₂.Hangs M C m₂ (fverts F) →
      ∃ E : Exp V ℓ, E.Fits M' C' (min m₁ (F.card + m₂)) F ∧
        (E₁.T = ∅ → E₂.T = ∅ → E.T = ∅ ∧ E.Coeffs C' (m₁ + m₂)) ∧
        ∀ (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t a₁ a₂ : ℝ),
          E₁.Approx β x t a₁ → E₂.Approx β x t a₂ → E.Approx β x t (a₁ * a₂)) ∧
  (∀ M : ℕ, ∀ C : ℝ, ∃ M' : ℕ, ∃ C' : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (ℓ : ℕ)
      (E₁ E₂ : Exp V ℓ) (F : Finset (Spec V ℓ)) (m : ℕ), E₁.Fits M C m F → E₂.Fits M C m F →
      ∃ E : Exp V ℓ, E.Fits M' C' m F ∧ (E₁.T = ∅ → E₂.T = ∅ → E.T = ∅) ∧
        ∀ (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t a₁ a₂ : ℝ),
          E₁.Approx β x t a₁ → E₂.Approx β x t a₂ → E.Approx β x t (a₁ + a₂)) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (ℓ : ℕ) (ι : Type) [DecidableEq ι] (J : Finset ι)
      (E : ι → Exp V ℓ) (C : ℝ) (m N : ℕ), 0 ≤ C → (∀ i ∈ J, (E i).Coeffs C m) →
      (∀ τ, (J.filter fun i => τ ∈ (E i).T ∪ (E i).R).card ≤ N) →
      ∃ E' : Exp V ℓ, E'.T ⊆ J.biUnion (fun i => (E i).T) ∧
        E'.R ⊆ J.biUnion (fun i => (E i).R) ∧ E'.Coeffs (N * C) m ∧
        ∀ (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t : ℝ) (a : ι → ℝ),
          (∀ i ∈ J, (E i).Approx β x t (a i)) → E'.Approx β x t (∑ i ∈ J, a i))

/-- What the recursion knows at depth `k`: for every family `F` of at most `B` events, none of them
in `G`, an expansion of `condP G F` whose remainders have at least `card F + k` events. -/
def DepthExp (ℓ k B M : ℕ) (C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G F : Finset (Spec V ℓ)),
    F.Nonempty → Disjoint F G → F.card ≤ B →
    ∃ E : Exp V ℓ, E.Fits M C (F.card + k) F ∧
      ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)] (x : Matrix V V ℝ)
        (t : ℝ), Sub x → Small β ℓ M x t → E.Approx β x t (condP β x t G F)

/-- **A8d** (l.289-303). One depth of the recursion. The truncation order is `K = 2 ^ ℓ`.
Route: A8b with `M' ≥ B + 2 K + 2`; its term `I = ∅` is `probI F`, exact, with no remainder;
`DepthExp` at depth `k` for `condP H (F ∪ I)` and `condP H I`, `I` nonempty (both disjoint from
`H`), third clause of A8c for the sums over `I` (a tuple determines the few `I`
it can come from), products by A8c: `min (card F + k + 1) (card F + (k + 1))`. The error is a
product of leaves `condP ≤ 2 probI`, which have no terms, so their counts add to at least
`card F + K + 1`; it goes into the remainders. `Small` at `M'` implies `Small` at `M ≤ M'`.
Extreme cases: `Γ` empty; `k = 0`. Size 300. -/
def DepthStep : Prop :=
  Factorization → OneStep → Bonferroni → ExpAlgebra → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ k ≤ 2 ^ ℓ,
    ∀ (B M : ℕ) (C : ℝ), DepthExp ℓ k (B + 2 ^ ℓ) M C →
      ∃ M' : ℕ, ∃ C' : ℝ, DepthExp ℓ (k + 1) B M' C'

/-- **A8e** (l.289-303). The expansion of a conditional probability.
Route: induction on `k ≤ 2 ^ ℓ` of "for every `B` there are `M`, `C` with `DepthExp ℓ k B M C`";
depth `0` is the leaf `R = {[F]}`, `r = 2`, `M = B`; a step is A8d, which asks depth `k` with the
larger `B + 2 ^ ℓ`. If `F` meets `G`, then `condP G F = 0` and the empty expansion serves.
Size 100. -/
def CondExpansion : Prop :=
  Factorization → OneStep → Bonferroni → ExpAlgebra → DepthStep → ∀ ℓ : ℕ, 1 ≤ ℓ →
    ∃ M : ℕ, ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G F : Finset (Spec V ℓ)),
      F.Nonempty → F.card ≤ ℓ →
      ∃ E : Exp V ℓ, E.Fits M C (2 ^ ℓ) F ∧
        ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)] (x : Matrix V V ℝ)
          (t : ℝ), Sub x → Small β ℓ M x t → E.Approx β x t (condP β x t G F)

/-- **A9** (l.289, l.303). The same for `log P(G_ℓ)`.
Route: order the specifications; chain rule; expand each `log (1 - q)` to order `K`; substitute
A8e and A8c (powers, `K = 2 ^ ℓ`); `tevents τ < 2 ^ tslots τ` turns the events of a remainder
into more than `ℓ` slots; the coefficient of a tuple is bounded because the anchor is one of its
events. Extreme cases: no specification (both sides `0`). Size 250. -/
def LogExpansion : Prop :=
  Violations → Factorization → OneStep → Bonferroni → ExpAlgebra → DepthStep → CondExpansion → ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ M : ℕ, ∃ C : ℝ,
    ∀ (V : Type) [Fintype V] [DecidableEq V],
      ∃ (T R : Finset (List (Finset (Spec V ℓ)))) (c r : List (Finset (Spec V ℓ)) → ℝ),
        (∀ τ ∈ T ∪ R, Bounded M τ ∧ (tunion τ).Nonempty) ∧
        (∀ τ, |c τ| ≤ C ∧ 0 ≤ r τ ∧ r τ ≤ C) ∧ (∀ τ ∈ R, ℓ < tslots τ) ∧
        ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)] (x : Matrix V V ℝ)
          (t : ℝ), Sub x → Small β ℓ M x t →
          0 < Phic β ℓ x t ∧
          |Real.log (Phic β ℓ x t) - ∑ τ ∈ T, c τ * tval β x t τ|
            ≤ ∑ τ ∈ R, r τ * tval β x t τ

/-- **A10** `l:pol` (l.281-305) for the walk.
Route: by A4 each term is a monomial in `p` times `c(t)`; terms of degree at most `ℓ` are the
Taylor polynomial since the rest is `O(p^(ℓ+1))` at fixed `V`; A6 bounds the sums, summed over the
root `v`; A5 for the derivatives. Extreme cases: `V` empty; `n = 0` (coefficient `0`). Size 300. -/
def Lpol (β : ℝ → Measure (ℤ → Bool)) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ C : ℝ, ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d → ∀ V : Finset (Site d),
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) 1,
      0 < Phic β ℓ (p • walkM d V) t ∧
      |Real.log (Phic β ℓ (p • walkM d V) t)
          - ∑ n ∈ Finset.range (ℓ + 1), pcoef β ℓ d V n t * p ^ n|
        ≤ C * V.card / (2 * (d : ℝ)) ^ ((ℓ + 2) / 2)) ∧
    ∀ n ≤ ℓ, ContDiff ℝ 2 (pcoef β ℓ d V n) ∧ ∀ k ≤ 2, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDeriv k (pcoef β ℓ d V n) t| ≤ C * V.card / (2 * (d : ℝ)) ^ ((n + 1) / 2)

def LpolFrom : Prop :=
  ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)], SmoothBits β →
    Violations → Factorization → Counting → WalkSmall → Bonferroni → OneStep → ExpAlgebra →
      DepthStep → CondExpansion → LogExpansion → Lpol β

/-- **A11** (l.305, l.326). At fixed `V` the coefficients of `log P_t(G_ℓ)` are those of the
determinant at `t = 0`, and their `t`-derivatives those of the mean count.
Route: `G_V ⊆ G_ℓ` and `mu (G_ℓ \ G_V) = O(p^(ℓ+1))` (l.303-305); A1 gives `Phi` as a rational
function of `p`; differentiate in `t` under the finite bound `|V|`. Extreme cases: `n = 0`
(`meanW 0 = s |V|`, `pcoef 0 = 0`). Size 200. -/
def Agreement : Prop :=
  TiltIdentity → Violations → ∀ lam : ℝ, 0 < lam → ∀ ℓ d : ℕ, 1 ≤ d →
    ∀ V : Finset (Site d), ∀ n ≤ ℓ,
      let s := lam / (1 + lam)
      mcoef d lam V n = (if n = 0 then s * V.card else 0)
          + deriv (pcoef (arwSite s) ℓ d V n) 0 ∧
      (1 ≤ n → pcoef (arwSite s) ℓ d V n 0
          = coef (fun p => Real.log (1 - p • walkM d V).det) n)

/-- **A12** (l.307-327). The entropy comparison.
Route: `ℓ = 4J+2`; A2 and A10 at `t = 0`; `G_V ⊆ G_ℓ` bounds the moment generating function by
`H(t) - H(0)`; Jensen at `t = ±(2d)^-(J+1)`; drop the degrees above `2J` by the bound of A10.
Extreme cases: `|V|` in the denominators, `V` nonempty. Size 200. -/
def Entropy : Prop :=
  TiltIdentity → LoopBound → (∀ s : ℝ, 0 < s → s < 1 → Lpol (arwSite s)) → Agreement →
    Violations → TruncMean

/-! ### A.4 The coefficients -/

/-- **A13** (l.327). A small matrix on a fixed finite set is small.
Route: finitely many specifications; the probabilities are `O(y)`. Size 80. -/
def TinySmall : Prop :=
  Factorization → ∀ (V : Type) [Fintype V] [DecidableEq V] (ℓ B : ℕ), ∃ y0 : ℝ, 0 < y0 ∧
    ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)] (x : Matrix V V ℝ)
      (t : ℝ), Sub x → (∀ i j, x i j ≤ y0) → Small β ℓ B x t

/-- **A14** (l.327). Only strongly connected edge sets with at most `n` edges count.
Route: A9 at the matrix `y` times arbitrary weights on the edges; each term is a monomial in the
edge variables, strongly connected by A4 and `strong`; A1 gives the mean. Extreme cases: `E`
empty is excluded (its value is `s |V|` at `n = 0`); loops are excluded. Size 300. -/
def Support : Prop :=
  TiltIdentity → Violations → Factorization → Bonferroni → OneStep → ExpAlgebra →
    DepthStep → CondExpansion → LogExpansion → TinySmall → ∀ lam : ℝ, 0 < lam → ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (E : Finset (V × V)),
      OffDiag E → E.Nonempty → (¬ StrongE E ∨ n < E.card) → kappa lam n E = 0

/-- **A15** (l.327). `kappa` depends only on the digraph.
Route: the sites outside the image of `V` receive and send nothing, each sleeps with probability
`s`; their part cancels in the alternating sum. Exists: the restriction lemmas of the finite
chain in ArwMonotonicity (`Data.restrict`). Extreme case: `E` empty is excluded. Size 150. -/
def Invariance : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : V ↪ W) (n : ℕ) (E : Finset (V × V)), OffDiag E → E.Nonempty →
    kappa lam n (E.map (f.prodMap f)) = kappa lam n E

/-- **A16** (l.327-329). The coefficient of the walk is the sum of `kappa` over its edge sets.
Route: `p W = (p/2d) 1_Adj`; inversion of the alternating sum over subsets. Extreme cases:
`n = 0` (only `E` empty), `d ≥ 1`. Size 120. -/
def Decomposition : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ d : ℕ, 1 ≤ d → ∀ (V : Finset (Site d)) (n : ℕ), 1 ≤ n →
    mcoef d lam V n =
      (∑ E ∈ (Finset.univ.filter fun e : V × V => Adj (e.1 : Site d) e.2).powerset,
        kappa lam n E) / (2 * (d : ℝ)) ^ n

/-- **A17** (l.329). The copies of a strongly connected digraph in large cubes are polynomial in
`d`, of degree at most half the number of edges.
Route: fix the image of one vertex; the maps are determined by an axis and a sign for each edge
of a spanning tree; group by the pattern of equal axes; boundary of the cube negligible.
Extreme cases: no embedding (`P = 0`); `d` smaller than the degree (falling factorial `0`).
Size 300. -/
def Embeddings : Prop :=
  ∀ (k : ℕ) (E : Finset (Fin k × Fin k)), E.Nonempty → OffDiag E → StrongE E →
    verts E = Finset.univ → ∃ P : Polynomial ℝ, 2 * P.natDegree ≤ E.card ∧ ∀ d : ℕ, 1 ≤ d →
      Tendsto (fun w => ((Finset.univ.filter fun f : Fin k → cube d w =>
          Function.Injective f ∧ ∀ e ∈ E, Adj (f e.1 : Site d) (f e.2)).card : ℝ) / (w : ℝ) ^ d)
        atTop (𝓝 (P.eval (d : ℝ)))

/-- **A18** (l.327-331). The coefficients are polynomials.
Route: A16, A14; sort the edge sets by isomorphism type (at most `n + 1` sites); A15; A17 over
the number of automorphisms. Extreme case: `n = 0` is `P = s`. Size 200. -/
def PolyFrom : Prop := Support → Invariance → Decomposition → Embeddings → TiltIdentity →
  Violations → Factorization → Bonferroni → OneStep → ExpAlgebra → DepthStep → CondExpansion →
  LogExpansion → TinySmall → CoeffPoly

/-- **A19** (l.343-371). The edge, degrees two and three.
Route: either the chain on two sites (rational function) or the violations of l.357-361.
Checked outside Lean by check_coeffs.py. Size 150. -/
def EdgeCoeffs : Prop :=
  ∀ lam : ℝ, 0 < lam →
    let s := lam / (1 + lam)
    let E : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
    kappa lam 2 E = 2 * s * (1 - s) ∧ kappa lam 3 E = -2 * s ^ 2 * (1 - s) ^ 2

/-- **A20** (l.373-378). The two-edge path, degree four. Checked by check_coeffs.py. Size 200. -/
def PathCoeff : Prop :=
  ∀ lam : ℝ, 0 < lam →
    let s := lam / (1 + lam)
    kappa lam 4 ({(0, 1), (1, 0), (1, 2), (2, 1)} : Finset (Fin 3 × Fin 3))
      = 2 * s * (1 - s) * (2 - s)

/-- **A21** (l.380-384). One oriented square, degree four (the text adds both orientations).
Checked by check_coeffs.py for the sum of the two. Size 200. -/
def CycleCoeff : Prop :=
  ∀ lam : ℝ, 0 < lam →
    let s := lam / (1 + lam)
    kappa lam 4 ({(0, 1), (1, 2), (2, 3), (3, 0)} : Finset (Fin 4 × Fin 4)) = 4 * s * (1 - s)

/-- **A22** (l.343-393). The limits of degree at most four.
Route: A16, A14; the strongly connected subsets of `Adj` with at most four edges are the two
opposite edges, two such pairs at a common site, and oriented squares (no triangles); count them.
Extreme case: `d = 1` (no square). Size 250. -/
def LowFrom : Prop := EdgeCoeffs → PathCoeff → CycleCoeff → Support → Invariance →
  Decomposition → TiltIdentity → Violations → Factorization → Bonferroni → OneStep →
  ExpAlgebra → DepthStep → CondExpansion → LogExpansion → TinySmall → LowCoeffs

end ArwHighDim
