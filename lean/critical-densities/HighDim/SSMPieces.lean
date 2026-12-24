/-
The expansion for the stochastic sandpile: what the expansion for activated random walk does not
already give. Definitions and statements only; each statement is a `def ... : Prop`, proved in the
files SSM*.lean, and SSMRoot.lean derives `DrivenSSMExpansion` from them.

Line numbers "l." are those of driven.tex (SHA256 802fbba52fdb). A statement with arrows takes the
earlier statements as premises.

The sandpile needs no comparison with a finite chain: the coefficients are defined as the
`t`-derivatives at `0` of the coefficients of `log P_t(G_l)` with `l` equal to the degree.
-/
import HighDim.CycleCoeff

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-! ### Definitions -/

/-- Bits of one site for the sandpile: `h xor (k odd)` with a tilted coin `h` (l.258). -/
noncomputable def ssmSite (t : ℝ) : Measure (ℤ → Bool) :=
  Measure.map (fun (h : Bool) (k : ℤ) => xor h (decide (Odd k))) (coin (tilt (1 / 2) t)).toMeasure

instance (t : ℝ) : IsProbabilityMeasure (ssmSite t) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance

/-- The coefficient of `p^n` of the mean number of particles kept, without the constant `|V|/2`. -/
noncomputable def mS (d : ℕ) (V : Finset (Site d)) (n : ℕ) : ℝ :=
  deriv (pcoef ssmSite n d V n) 0

/-- The part of the coefficient of degree `n` which uses every edge of `E` (l.329). -/
noncomputable def kappaS {V : Type} [Fintype V] [DecidableEq V] (n : ℕ) (E : Finset (V × V)) : ℝ :=
  ∑ E' ∈ E.powerset, (-1 : ℝ) ^ (E.card - E'.card) *
    deriv (fun t => coef (fun y => Real.log (Phic ssmSite n (ind E' y) t)) n) 0

/-! ### The identities and the two comparisons of levels -/

/-- **B1** (l.159-162, l.319). The tilted probability of `G_V` is the determinant times the moment
generating function of the number of kept particles, for every network with this matrix.
Route: under `P_t` the bits at `0` are the tilted coins and the tilt comes out of the product;
`ShiftBijection_holds` moves the law given `G` to the law given `F`, under which the bits at `0`
are the terminal configuration (`TerminalLawSourceFree_holds`); `SelectionProb_holds` gives the
determinant; `G` sees the letters only through their heads, so its probability for `net` is that
for `HighDim.net net.P`. Extreme cases: `V` empty (`1 = 1`); `t = 0` gives `Phi = det`. Model:
TiltIdentity.lean. -/
def SSMTilt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → Type) [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] (N : Net V A),
    N.Transient → ∀ t : ℝ,
      Phi ssmSite N.P t * ((1 + Real.exp t) / 2) ^ Fintype.card V
        = (1 - N.P).det * ∫ η, Real.exp (t * occ η) ∂N.stat parityBits

/-- **B2** (l.264-268). The bit part `c(t)` of the parity bits has bounded derivatives.
Route: the map `h -> bits` is fixed, so `c(t)` is a sum over the coins of the sites of the family
(at most `l M` of them, plus one) of products of `tilt (1/2) t` and `1 - tilt (1/2) t`. Model:
SmoothARW.lean. -/
def SmoothSSM : Prop := SmoothBits ssmSite

/-- **B3** (l.304). `G_l` and `G_V` differ on an event of probability `O(p^(l+1))`, whatever the
law of the bits.
Route: the union bound `diff_bound` of CutAgree.lean; its proof uses only that a letter leaves the
sink with probability `O(p)`, so the law `dirLaw.prod (bits)` can be any product. -/
def CutB : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x : Matrix V V ℝ), (∀ i j, 0 ≤ x i j) → ∀ ℓ : ℕ,
    ∃ K δ : ℝ, 0 < δ ∧ ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
      (t p : ℝ), p ∈ Set.Icc 0 δ →
      (mu β (p • x) t (Gcut (p • x) ℓ \ (net (p • x)).Gev)).toReal ≤ K * p ^ (ℓ + 1)

/-- **B4**. The coefficient of degree `n` of `log P_t(G_l)` does not depend on `l >= n`.
Route: B3 gives `|P(G_l) - P(G_l')| = O(p^(n+1))`; both are polynomials in `p` with value `1` at
`0` (`cycle_Phic`, `Factorization`); `iteratedDeriv_flat` of CutAgree.lean. -/
def LevelB : Prop := CutB →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x : Matrix V V ℝ), (∀ i j, 0 ≤ x i j) →
    ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)] (t : ℝ) (n ℓ ℓ' : ℕ),
      n ≤ ℓ → n ≤ ℓ' →
      coef (fun p => Real.log (Phic β ℓ (p • x) t)) n
        = coef (fun p => Real.log (Phic β ℓ' (p • x) t)) n

/-- The coefficients of `log P_0(G_l)` through degree `l` are those of `log det` (l.302-309). -/
def ZeroSSM : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x : Matrix V V ℝ), Good x → ∀ ℓ n : ℕ, n ≤ ℓ →
    coef (fun p => Real.log (Phic ssmSite ℓ (p • x) 0)) n
      = coef (fun p => Real.log (1 - p • x).det) n

/-- **B5**. Route: B1 at `t = 0` for `net x`; B3; `iteratedDeriv_flat`. -/
def ZeroFrom : Prop := SSMTilt → CutB → ZeroSSM

/-! ### The entropy comparison -/

/-- The mean density on any finite set, up to `(2d)^-(J+1)` (l.307-327). -/
def TruncSSM : Prop :=
  ∀ J : ℕ, ∃ C : ℝ, ∃ d0 : ℕ, ∀ (d : ℕ) [NeZero d], d0 ≤ d → ∀ V : Finset (Site d),
    V.Nonempty →
    |(∫ η, (occ η : ℝ) ∂(gridNet d V).stat parityBits) / V.card
        - (1 / 2 + ∑ n ∈ Finset.range (2 * J + 1), mS d V n / V.card)|
      ≤ C / (2 * (d : ℝ)) ^ (J + 1)

/-- **B6** (l.307-327). Route: `Entropy_holds` with `N/2 + sum` in the place of `sN + sum`: B1
for `gridNet`, `GridNetWalk_holds`, `GridTransient_holds`; B5 for the determinant; `a 0 t = 0`
since `P(G_0) = 1`; B4 to pass from the level `4J+2` to the level `n` of `mS`. -/
def EntropyB : Prop :=
  SSMTilt → LoopBound → Lpol ssmSite → LevelB → CutB → ZeroSSM → Violations → TruncSSM

/-! ### The coefficients -/

/-- Only strongly connected edge sets with at most `n` edges count, for every law of the bits and
every tilt (l.329). -/
def SupportGen : Prop :=
  ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)], SmoothBits β →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (E : Finset (V × V)), 1 ≤ n →
      DifferentiableAt ℝ (fun t => coef (fun y => Real.log (Phic β n (ind E y) t)) n) 0 ∧
      (OffDiag E → E.Nonempty → (¬ StrongE E ∨ n < E.card) → ∀ t : ℝ,
        ∑ E' ∈ E.powerset, (-1 : ℝ) ^ (E.card - E'.card) *
          coef (fun y => Real.log (Phic β n (ind E' y) t)) n = 0)

/-- **B7**. Route: `support_of_cutAgree` of Support.lean; its core uses the expansion A9 and the
size of the families, not the law of the bits and not the chain. Differentiability: the
coefficient is a polynomial in finitely many `bitP` (`cycle_Phic_poly`). The private helpers of
Support.lean which are needed are for every law of the bits. -/
def SupportB : Prop :=
  Violations → Factorization → Bonferroni → OneStep → ExpAlgebra → DepthStep → CondExpansion →
    LogExpansion → TinySmall → SupportGen

/-- **B8** (l.329). Sites which carry no edge do not change `P(G_l)`.
Route: `cycle_Phic_poly`; the specifications with non-zero weight on `W` are the images of those
on `V`; `bitP` of an image is `bitP` of the family (marginal of a product). Model:
Invariance.lean. -/
def InvarianceB : Prop :=
  ∀ (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : V ↪ W) (ℓ : ℕ) (E : Finset (V × V)) (y t : ℝ), Sub (ind E y) →
    Phic β ℓ (ind (E.map (f.prodMap f)) y) t = Phic β ℓ (ind E y) t

/-- Each coefficient per site of the large cubes tends to a polynomial in `d` of degree at most
`n/2`, over `(2d)^n` (l.329-331). -/
def CoeffPolyS : Prop :=
  ∀ n : ℕ, ∃ P : Polynomial ℝ, 2 * P.natDegree ≤ n ∧ ∀ d : ℕ, 1 ≤ d →
    Tendsto (fun w => mS d (cube d w) n / (w : ℝ) ^ d) atTop
      (𝓝 (P.eval (d : ℝ) / (2 * (d : ℝ)) ^ n))

/-- The coefficient of the cube is the sum of `kappaS` over its sets of oriented nearest
neighbour edges (l.329). -/
def DecompS : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (V : Finset (Site d)) (n : ℕ), 1 ≤ n →
    mS d V n =
      (∑ E ∈ (Finset.univ.filter fun e : V × V => Adj (e.1 : Site d) e.2).powerset,
        kappaS n E) / (2 * (d : ℝ)) ^ n

/-- **B9a**. Route: `Decomposition_holds`: rescaling of `p` and inversion of the alternating sum;
the derivative in `t` passes through the finite sum by the differentiability in `SupportGen`. -/
def DecompB : Prop := SupportGen → SmoothSSM → DecompS

/-- **B9b** (l.329-331). Route: B9a; `SupportGen` and B8; `Embeddings_holds`; the sum over
isomorphism types of PolyFrom.lean. `n = 0`: `P = 0`, since `P(G_0) = 1`. -/
def PolyB : Prop :=
  DecompS → SupportGen → SmoothSSM → InvarianceB → Embeddings → CoeffPolyS

/-- **B10a** (l.343, l.360-368). The edge, degree two.
Route: `cycle_Phic_poly` on the two sites, `cycle_leading`, as in the text l.360-363 with the
values at l.348-355. Model: CycleCoeff.lean. -/
def EdgeTwoSSM : Prop :=
  kappaS 2 ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) = 1

/-- **B10b** (l.360-368). The edge, degree three: the same two sites, the families with three
slots. -/
def EdgeThreeSSM : Prop :=
  kappaS 3 ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) = -1

/-- The two-edge path, both ways on each edge. -/
def pathS : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 0), (1, 2), (2, 1)}

/-- The coefficient of `y ^ n` of `Phic ssmSite 4 (ind E y) t` (`cycle_Phic_poly`). -/
noncomputable def pathSum (t : ℝ) (E : Finset (Fin 3 × Fin 3)) (n : ℕ) : ℝ :=
  ∑ F ∈ (Finset.univ : Finset (Spec (Fin 3) 4)).powerset.filter (fun F => (slots F).card = n),
    cycleCo ssmSite t E F

/-- **B11a** (l.370-373). The families with two slots on the path are the two 2-cycles.
Route: `path_a2` of PathCoeff.lean; here each of the coins gives its bits. -/
def PathTwoSSM : Prop :=
  ∀ t : ℝ, ∀ E ⊆ pathS,
    pathSum t E 2 = -(2 * (1 - tilt (1 / 2) t)) ^ 2 *
      ((if ({(0, 1), (1, 0)} : Finset (Fin 3 × Fin 3)) ⊆ E then 1 else 0)
        + (if ({(1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) ⊆ E then 1 else 0))

/-- **B11b** (l.370-373). The families with four slots which use both edges.
Route: `path_fam_sum`, `path_count`, `path_full` of PathCoeff.lean with the parity bits. -/
def PathFourSSM : Prop :=
  ∀ t : ℝ,
    ∑ E ∈ pathS.powerset, (-1 : ℝ) ^ (pathS.card - E.card) * pathSum t E 4
      = (2 * (1 - tilt (1 / 2) t)) ^ 2 * (2 - 4 * tilt (1 / 2) t)

/-- **B11c** (l.370-373). The two-edge path, degree four. Route: `pathCoeff_of` of
PathCoeff.lean: `path_coef` (every law of the bits), B11a, B11b, the derivative at `0`. -/
def PathB : Prop := PathTwoSSM → PathFourSSM → kappaS 4 pathS = 1

/-- **B12** (l.375-378). One oriented square, degree four. Route: `cycle_leading`, as in
CycleCoeff.lean. -/
def CycleSSM : Prop :=
  kappaS 4 ({(0, 1), (1, 2), (2, 3), (3, 0)} : Finset (Fin 4 × Fin 4)) = 2

/-- The coefficients of degree at most four (l.341-392). `c` is the edge term of degree four,
which only enters the order `d^-3`. -/
def LowSSM : Prop :=
  ∃ c : ℝ, ∀ d : ℕ, 1 ≤ d →
    let L : ℕ → ℝ → Prop := fun n v =>
      Tendsto (fun w => mS d (cube d w) n / (w : ℝ) ^ d) atTop (𝓝 v)
    L 0 0 ∧ L 1 0 ∧ L 2 ((d : ℝ) / (2 * d) ^ 2) ∧ L 3 (-(d : ℝ) / (2 * d) ^ 3) ∧
    L 4 (((d : ℝ) * (2 * d - 1) + 2 * ((d : ℝ) * (d - 1)) + c * d) / (2 * d) ^ 4)

/-- **B13** (l.341-392). Route: `LowFrom_holds` (its counting of the copies of the edge, the path
and the square is public) with B9a, B7 and B8. -/
def LowB : Prop :=
  EdgeTwoSSM → EdgeThreeSSM → kappaS 4 pathS = 1 → CycleSSM → DecompS → SupportGen → SmoothSSM →
    InvarianceB → LowSSM

end ArwHighDim
