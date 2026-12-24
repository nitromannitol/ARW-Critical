/-
Survival below density one by repeated boxes: the statements of the pieces.

`Text` gives the place in the written proof, `supplementary/seeded-arw/below-one.pdf` of the public
repository; the numbers of the lemmas are those of that text. A statement of the form `A → B` is the
step which proves `B` from the earlier statement `A`.

Declarations said below to be of the public repository on the activation threshold are stated there
for nearest-neighbour steps: they were the patterns for the proofs.

One piece is not here: `WalkMassPiece` of `Walk.lean` (size 220) is the rest of Lemma 1.
The other statements of `Walk.lean` are not used.
-/
import LongRange.ShortTrials

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

/-! ## The walk and the constants -/

/-- Lemma 1, the part which `WalkMassPiece` does not have: the mass outside a ball of radius `ρ ≥ 1`
is of order `ρ^(-α)`, uniformly for `α ≤ 1/4`.

Text: Lemma 1(c).
Route: the shell `R < |y| ≤ 2R`, `R ≥ 1`, has between `c R^d` and `C R^d` points, so the sum of the
weights outside the ball is comparable to `∑_k (2^k ρ)^(-α) = ρ^(-α) / (1 - 2^(-α))`, and
`1 - 2^(-α)` is comparable to `α`; multiply by `ε ≍ α` from `WalkMassPiece`.
Exists: for upper bounds `sum_piFinset_Icc_rpow_le` and
`summable_norm_rpow` in Mathlib; nothing for the lower bound.

Size 150. -/
def WalkTailPiece : Prop :=
  WalkMassPiece →
  ∀ d : ℕ, 1 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ ρ : ℝ, 1 ≤ ρ →
    c * ρ ^ (-α) ≤ tailMass d α ρ ∧ tailMass d α ρ ≤ C * ρ ^ (-α)

/-- The choice of `α₀` after Lemma 1: every small `α` satisfies `Small`.

Text: the constants, after Lemma 1.
Route: `ε ≤ C₀ α → 0` and `ε^α → 1`; so `η/ε`, `Θ`, `K`, `J_*` tend to infinity, and the series in
the last condition tends to `0`.
Exists: `tendsto_nat_floor_atTop`, `tendsto_nat_ceil_atTop`, `summable_geometric_of_lt_one` in
Mathlib.

Size 150. -/
def SmallPiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ c₀ C₀ : ℝ, WalkConst d c₀ C₀ →
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀, Small d lam c₀ C₀ α

/-! ## The splitting of the jump law and the marks -/

/-- Lemma 2: the step law conditioned beyond `ρ_{n-1}` is the mixture of its local part, of the
long-jump component, and of a rest of positive mass; the bounds for `p_n`, for the atoms of the local
part and for `K_n ω_n`.

Text: the parameters and Lemma 2.
Route: a point `M J + z - w` with `J ≠ 0` has norm at least `5 M / 8`, so it is not local; the map
`(J, z) ↦ M J + z` is injective and `|M J + z - w| ≤ (1 + √d) M |J|`, which with
`tailMass ≥ c₀ ρ^(-α)` and `#zBox ≥ (M/8)^d` gives `ω_n` times the component at most `D_{n-1}`.
`p_n + ω_n < 1`: the point `(⌊cut_n⌋ + 1) e₁` is neither local nor in the support of the component.
Exists: `cond_isProbabilityMeasure`, `cond_apply`
in Mathlib; nothing else.

Size 280. -/
def SplitPiece : Prop :=
  ∀ (d : ℕ) (lam c₀ C₀ α : ℝ), Setting d lam c₀ C₀ α → ∀ n : ℕ, 1 ≤ n →
    let sc := scaleOf d lam c₀ α
    IsProbabilityMeasure (dLaw d sc (n - 1)) ∧ IsProbabilityMeasure (dLaw d sc n) ∧
    IsProbabilityMeasure (vLaw d sc n) ∧ IsProbabilityMeasure (zLaw d sc n) ∧
    IsProbabilityMeasure (catLaw d sc n) ∧ (∀ w, IsProbabilityMeasure (resLaw d sc n w)) ∧
    15 / 16 ≤ pN d sc n ∧ 1 - gOf lam / 8 ≤ pN d sc n ∧ 0 ≤ omegaN d sc n ∧
    pN d sc n + omegaN d sc n < 1 ∧
    (∀ w ∈ wBox d sc n, dLaw d sc (n - 1)
      = ENNReal.ofReal (pN d sc n) • vLaw d sc n
        + ENNReal.ofReal (omegaN d sc n) • compLaw d sc n w
        + ENNReal.ofReal (1 - pN d sc n - omegaN d sc n) • resLaw d sc n w) ∧
    (∀ w ∉ wBox d sc n, dLaw d sc (n - 1)
      = ENNReal.ofReal (pN d sc n) • vLaw d sc n
        + ENNReal.ofReal (1 - pN d sc n) • resLaw d sc n w) ∧
    (n = 1 → ∀ y, (vLaw d sc n).real {y} ≤ eps d α / pN d sc n) ∧
    (2 ≤ n → ∀ y, (vLaw d sc n).real {y} ≤ eps d α / (c₀ * pN d sc n * 2 ^ (n - 1))) ∧
    bigTheta d lam c₀ α * (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ (kn sc n : ℝ) * omegaN d sc n

/-- Lemma 3: the environment built from the marks, with any top level, has the law of the model,
and the marks are good almost surely.

Text: the marks and Lemma 3.
Route: at one instruction, downward induction on the level: `J_m` has law `D_m` and is independent
of the marks of level `m`, so by the mixture of `SplitPiece` `J_{m-1}` has law `D_{m-1}`; different
instructions use different marks.
Exists: `Measure.infinitePi_map_pi`, `Measure.infinitePi_map_eval`
in Mathlib; `isProbabilityMeasure_coin`,
`isProbabilityMeasure_law` of the repository on the activation
threshold.

Size 220. -/
def EnvPiece : Prop :=
  SplitPiece →
  ∀ (d : ℕ) (lam c₀ C₀ α : ℝ), Setting d lam c₀ C₀ α → ∀ N : ℕ,
    let sc := scaleOf d lam c₀ α
    IsProbabilityMeasure (marksLaw d lam sc) ∧ Measurable (envOf d sc N) ∧
    (marksLaw d lam sc).map (envOf d sc N) = law d lam α (rOf lam) ∧
    ∀ᵐ ξ ∂marksLaw d lam sc, Good d sc ξ

/-- Lemma 4: where a jump with categories `1, …, 1, 0` up to level `m` lands.

Text: Lemma 4.
Route: induction on the level, `boxAt i x' = boxAt i x + J_i`; the digits are unique since the side
is odd and `|z_i| ≤ M_i / 8`.
Exists: nothing.

Size 80. -/
def LandPiece : Prop :=
  ∀ (d : ℕ) (sc : Scale) (ξ : Marks d) (N : ℕ) (q : Site d × ℕ) (m : ℕ), 1 ≤ m → m ≤ N →
    (∀ i, 1 ≤ i → i < m → cat ξ i q = 1 ∧ offset d sc i q.1 ∈ wBox d sc i) → cat ξ m q = 0 →
    (∀ i, 1 ≤ i → i < m → zz ξ i q ∈ zBox d sc i) →
    boxAt d sc (m - 1) (q.1 + jumpVec d sc ξ N q) = boxAt d sc (m - 1) q.1 + vv ξ m q ∧
    ∀ i, 1 ≤ i → i < m → offset d sc i (q.1 + jumpVec d sc ξ N q) = zz ξ i q

/-- The entrance of a box: it lies in the box with the index asked for, its offsets are those of the
jump, and it is the only site with these two properties.

Text: the boxes, and the definition of `T_{n+1}`.
Route: induction on `n`, for all indices at once; `side` is odd, and `8 |z| ≤ M` gives
`|z| ≤ (M - 1) / 2`.
Exists: nothing.

Size 40. -/
def EntrancePiece : Prop :=
  ∀ (d : ℕ) (sc : Scale) (ξ : Marks d) (q : Site d × ℕ) (n : ℕ) (I : Site d),
    ((∀ i, 1 ≤ i → i ≤ n → zz ξ i q ∈ zBox d sc i) →
      boxAt d sc n (entrance d sc ξ q n I) = I ∧
      ∀ i, 1 ≤ i → i ≤ n → offset d sc i (entrance d sc ξ q n I) = zz ξ i q) ∧
    ∀ x : Site d, boxAt d sc n x = I → (∀ i, 1 ≤ i → i ≤ n → offset d sc i x = zz ξ i q) →
      x = entrance d sc ξ q n I

/-! ## The trials -/

/-- Lemma 9: the numbers of long jumps grow, and the bounds which the two error terms need.

Text: Lemma 9, the remark before Lemma 7, and the sizes in the proof of Lemma 13.
Route: `m_{n+1} ≥ (K_{n+1} ω_{n+1} / 4) m_n` and `K_{n+1} ω_{n+1} ≥ Θ ≥ 8` by `SplitPiece`;
`m_1 ≥ ⌈Θ / 4⌉`.
Exists: nothing.

Size 100. -/
def GrowthPiece : Prop :=
  SplitPiece →
  ∀ (d : ℕ) (lam c₀ C₀ α : ℝ), Setting d lam c₀ C₀ α →
    let sc := scaleOf d lam c₀ α
    bigTheta d lam c₀ α / 4 ≤ (mOut d sc 1 : ℝ) ∧
    ∀ n : ℕ, 1 ≤ n →
      2 * mOut d sc n ≤ mOut d sc (n + 1) ∧ sc.k ≤ mOut d sc n / 2 ∧
      2 ^ (n - 1) * jStar d lam c₀ α ≤ rootUse d sc n ∧
      (2 : ℝ) ^ (n - 1) * (jStar d lam c₀ α : ℝ)
        ≤ (kn sc (n + 1) : ℝ) * (mOut d sc n : ℝ) * omegaN d sc (n + 1) / 16

/-- The marks which a trial of level `n` with entrance `e` may read agree. -/
def Agree (d : ℕ) (sc : Scale) (n : ℕ) (e : Site d) (ξ ξ' : Marks d) : Prop :=
  ∀ x, boxAt d sc n x = boxAt d sc n e → ξ'.1 x = ξ.1 x ∧ ∀ j,
    sigma ξ' x j = sigma ξ x j ∧ ∀ i, 1 ≤ i → i ≤ n →
      cat ξ' i (x, j) = cat ξ i (x, j) ∧ vv ξ' i (x, j) = vv ξ i (x, j) ∧
      zz ξ' i (x, j) = zz ξ i (x, j)

/-- Lemma 7 at level `n` (text: also the definition of a trial): the trial reads only marks
of its box up to level `n`, and a successful trial hands up `m_n` distinct long jumps of its box,
none of them a sleep. -/
def LocalClaim (d : ℕ) (sc : Scale) (n : ℕ) : Prop :=
  ∀ e : Site d, Central d sc n e → ∀ ξ : Marks d, Good d sc ξ →
    (∀ ξ', Agree d sc n e ξ ξ' → trial d sc ξ' n e = trial d sc ξ n e) ∧
    ∀ out, trial d sc ξ n e = some out →
      out.length = mOut d sc n ∧ out.Nodup ∧ ∀ q ∈ out,
        sigma ξ q.1 q.2 = false ∧ boxAt d sc n q.1 = boxAt d sc n e ∧
        ∀ i, 1 ≤ i → i ≤ n → cat ξ i q = 1 ∧ offset d sc i q.1 ∈ wBox d sc i

/-- Lemma 7(a) at level one: every processed site lies in the middle half of the box of `e`.

Text: Lemma 7(a).
Route: induction on the steps of `step1`: a processed site is at most `K - 1` local steps from `e`,
and `M_1 / 8 + K cut_1 ≤ M_1 / 4`.
Exists: nothing.

Size 120. -/
def ConfineOnePiece : Prop :=
  ∀ (d : ℕ) (lam c₀ C₀ α : ℝ), Setting d lam c₀ C₀ α →
    let sc := scaleOf d lam c₀ α
    ∀ e : Site d, Central d sc 1 e → ∀ ξ : Marks d, Good d sc ξ →
      ∀ x ∈ (run1 sc ξ e).done,
        boxAt d sc 1 x = boxAt d sc 1 e ∧ offset d sc 1 x ∈ wBox d sc 1

/-- Lemma 7(a) one level up: every tried box lies in the middle half of the box of level `n + 1`
of `e`.

Text: Lemma 7(a).
Route: induction on the uses of jumps. A tried box is at most `K_{n+1}` local steps from the root
box, and `M_{n+1} / 8 + K_{n+1} cut_{n+1} ≤ M_{n+1} / 4`; a jump which is used was handed up by a
tried box, so by `LocalClaim` its site lies in that box, whose index `EntrancePiece` gives.
Exists: nothing.

Size 150. -/
def ConfineUpPiece : Prop :=
  EntrancePiece →
  ∀ (d : ℕ) (lam c₀ C₀ α : ℝ), Setting d lam c₀ C₀ α → ∀ n : ℕ, 1 ≤ n →
    let sc := scaleOf d lam c₀ α
    LocalClaim d sc n → ∀ e : Site d, Central d sc (n + 1) e → ∀ ξ : Marks d, Good d sc ξ →
    ∀ L₀, trial d sc ξ n e = some L₀ →
    ∀ I ∈ (runUp sc ξ n (trial d sc ξ n) e L₀).tried, ∀ y : Site d, boxAt d sc n y = I →
      boxAt d sc (n + 1) y = boxAt d sc (n + 1) e ∧ offset d sc (n + 1) y ∈ wBox d sc (n + 1)

/-- Lemma 7 at level one.

Text: Lemma 7, with the definitions of a trial and of `T_1`.
Route: the trial reads only processed sites, which are confined (`ConfineOnePiece`); a site is
processed once, so the jumps are distinct; a jump which is made is not a sleep (`emit`, good marks).
Exists: nothing.

Size 120. -/
def LocalOnePiece : Prop :=
  ConfineOnePiece →
  ∀ (d : ℕ) (lam c₀ C₀ α : ℝ), Setting d lam c₀ C₀ α → LocalClaim d (scaleOf d lam c₀ α) 1

/-- Lemma 7, from level `n` to level `n + 1`.

Text: Lemma 7, with the definition of `T_{n+1}`.
Route: tried boxes are confined (`ConfineUpPiece`) and their entrances are central
(`EntrancePiece`, good marks); distinct tried boxes have disjoint sites, so their lists are
disjoint; the trial reads the categories and local steps of level `n + 1` only of jumps which a
tried box handed up.
Exists: nothing.

Size 200. -/
def LocalUpPiece : Prop :=
  EntrancePiece → ConfineUpPiece →
  ∀ (d : ℕ) (lam c₀ C₀ α : ℝ), Setting d lam c₀ C₀ α → ∀ n : ℕ, 1 ≤ n →
    LocalClaim d (scaleOf d lam c₀ α) n → LocalClaim d (scaleOf d lam c₀ α) (n + 1)

/-! ## Probability -/

/-- Adaptive reading (Lemmas 5, 10 and 11 in one): `next` says which coordinate a state reads, a
coordinate is never read twice, and the potential `Φ` does not increase on the average at any read.
Then its mean after `T` reads is at most its value at the start. It is used for the queues and for
the counts of long jumps.

Text: Lemmas 5, 10 and 11.
Route: induction on `T`, for all starting states. A run from a state which has seen `i` does not
depend on coordinate `i`, so integrate that coordinate first.
Exists: for independent bits `integral_run`, with `indepFun_bit` and
`measurable_run`, of the repository on the activation
threshold; `iIndepFun_infinitePi` in Mathlib.

Size 100. -/
def PotentialPiece : Prop :=
  ∀ (ι S : Type) [Countable ι] [DecidableEq ι] [Countable S] (X : ι → Type)
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (next : S → Option ι) (f : S → ∀ i, X i → S) (seen : S → Finset ι) (Φ : S → ℝ≥0∞),
    (∀ s i, next s = some i → i ∉ seen s ∧ (∀ x, insert i (seen s) ⊆ seen (f s i x)) ∧
      (∀ t, MeasurableSet {x | f s i x = t}) ∧ ∫⁻ x, Φ (f s i x) ∂μ i ≤ Φ s) →
    ∀ (s₀ : S) (T : ℕ), ∫⁻ ω, Φ ((fun s => (next s).elim s fun i => f s i (ω i))^[T] s₀)
      ∂Measure.infinitePi μ ≤ Φ s₀

/-- A trial is a measurable function of the marks.

Text: the conclusion (measurability, used without comment in Lemma 8).
Route: the marks are countably many coordinates with countably many values, and a trial is built from
them by countably many cases; induction on the level.
Exists: nothing (pattern: `measurableSet_state_mem` of the
repository on the activation
threshold).

Size 120. -/
def TrialMeasurablePiece : Prop :=
  ∀ (d : ℕ) (sc : Scale) (n : ℕ) (e : Site d) (o : Option (List (Site d × ℕ))),
    MeasurableSet {ξ : Marks d | trial d sc ξ n e = o}

/-- Lemma 12, the queue: the exploration of level one processes `K` sites.

Text: Lemma 12, the queue.
Route: `PotentialPiece` with one coordinate for each site (its bit, and all its sleeps and categories
of level one) and one for each jump (its local step of level one), `Φ = 0` once `K` sites are
processed and `e^(-g |queue| / 2)` before. The root leaves a local jump with probability `u p_1`. A
later step lands on a processed site with probability at most `K ε / p_1 ≤ g / 8`, else it makes
`1 + γ - b` jumps with fresh bits, each local with probability `p_1`, and `E e^(-g (X - 1) / 2) ≤ 1`.
Exists: the marks as a product over these coordinates: `Measure.infinitePi_map_piCurry`,
`Measure.infinitePi_map_piCongrLeft` in Mathlib; the exploration, as a pattern: `push`, `step` of
the repository on the activation
threshold.

Size 300. -/
def SurvivePiece : Prop :=
  SplitPiece → PotentialPiece →
  ∀ (d : ℕ) (lam c₀ C₀ α : ℝ), Setting d lam c₀ C₀ α → ∀ e : Site d,
    let sc := scaleOf d lam c₀ α
    15 * aOf lam / 8 ≤ (marksLaw d lam sc).real (Full1 sc e)

/-- Lemma 12, the long jumps: it is rare that `K` sites are processed with fewer than `m_1` long
jumps among the first `K - 1`.

Text: Lemma 12, the long jumps.
Route: the same coordinates and `PotentialPiece`, `Φ = 2^(-c) (1 - ω_1 / 2)^j`, `c` the long jumps
so far among the first `K - 1` and `j` the number of these jumps not yet made; then
`e^(-Θ / 16) ≤ 3 a / 8`.
Exists: as for `SurvivePiece`.

Size 200. -/
def LevelOneCountPiece : Prop :=
  SplitPiece → PotentialPiece →
  ∀ (d : ℕ) (lam c₀ C₀ α : ℝ), Setting d lam c₀ C₀ α → ∀ e : Site d,
    let sc := scaleOf d lam c₀ α
    (marksLaw d lam sc).real (Short1 sc e) ≤ 3 * aOf lam / 8

/-- Lemma 13, the queue of boxes: if a trial of level `n` succeeds with probability at least `a` from
every central entrance, then the root box succeeds and `K_{n+1}` boxes are processed with almost
the probability of the root box.

Text: Lemma 13, the queue of boxes.
Route: `PotentialPiece` with one coordinate for each box of level `n` (all its marks up to level `n`)
and one for each jump (its category and local step of level `n + 1`). When a jump is used: local with
probability at least `15/16`, in a tried box with probability at most `(k + 2) η / (c₀ p_{n+1}) ≤ 1/4`,
and a new box is open with probability at least `a`; so it opens a new box with probability at least
`q`. `Φ = 0` once `K_{n+1}` boxes are processed, and else `e^(-|queue|) (1 - q (1 - 1/e))^j`, `j` the
uses left in the current box; at the start `Φ` is the probability of the root box times
`(1 - q (1 - 1/e))^(J_n)`.
The box trial is computed from the marks of its box, the other marks set to a constant, and counts
as failed if its list violates the conclusions of `LocalClaim`, or if its entrance is not central.
On good marks this changes nothing (`LocalClaim`, first part), and good marks have full measure
(`EnvPiece`).
Exists: as for `SurvivePiece`.

Size 300. -/
def BoxesPiece : Prop :=
  EnvPiece → SplitPiece → TrialMeasurablePiece → PotentialPiece → GrowthPiece →
  ∀ (d : ℕ) (lam c₀ C₀ α : ℝ), Setting d lam c₀ C₀ α →
    let sc := scaleOf d lam c₀ α
    (∀ n, 1 ≤ n → LocalClaim d sc n) → ∀ n : ℕ, 1 ≤ n →
    (∀ e' : Site d, Central d sc n e' → aOf lam ≤ piN d lam sc n e') →
    ∀ e : Site d, Central d sc n e →
      piN d lam sc n e * (1 - 2 * Real.exp (-(qOf lam * rootUse d sc n / 8)))
        ≤ (marksLaw d lam sc).real (FullUp sc n e)

/-- Lemma 13, the long jumps: it is rare that the boxes are processed with too few long jumps among
the unused ones.

Text: Lemma 13, the long jumps and the sizes.
Route: the exploration uses at most `m_n / 2` jumps of each box (`GrowthPiece`), so the categories of
level `n + 1` of the jumps of index above `m_n / 2` are not read by it, and there are at least
`K_{n+1} m_n / 2` of them. The coordinates of `BoxesPiece`; after the exploration the unused jumps are
read one by one, `Φ = 2^(-c) (1 - ω_{n+1} / 2)^j`, `c` the long ones so far and `j` the number still
to be read among the first `⌈K_{n+1} m_n / 2⌉`.
Exists: as for `SurvivePiece`.

Size 220. -/
def BoxesCountPiece : Prop :=
  EnvPiece → SplitPiece → TrialMeasurablePiece → PotentialPiece → GrowthPiece →
  ∀ (d : ℕ) (lam c₀ C₀ α : ℝ), Setting d lam c₀ C₀ α →
    let sc := scaleOf d lam c₀ α
    (∀ n, 1 ≤ n → LocalClaim d sc n) → ∀ n : ℕ, 1 ≤ n →
    ∀ e : Site d, Central d sc n e →
      (marksLaw d lam sc).real (ShortUp sc n e)
        ≤ piN d lam sc n e *
          Real.exp (-((kn sc (n + 1) : ℝ) * (mOut d sc n : ℝ) * omegaN d sc (n + 1) / 16))

/-! ## The topplings -/

/-- Lemma 6, one arrival: a site which has received a particle and has not been toppled may be
toppled once, or, if it was a sleeper, until its first jump and once more. All targets of these
jumps then hold an active particle.

Text: Lemma 6.
Route: a sleeper which was hit holds two particles, so sleep attempts do nothing before the first
jump (`sleepTry`). No abelian property and no monotonicity.
Exists: `runList_snoc`, `legalFor_snoc`, and the same step for
nearest-neighbour instructions: `arrival` of the repository on the activation
threshold.

Size 150. -/
def ArrivalPiece : Prop :=
  ∀ (d : ℕ) (a : Site d → Bool) (ins : Site d → ℕ → Step d) (l : List (Site d)) (x : Site d)
    (γ : Bool),
    (∀ j y, ins x j = some y → y ≠ 0) → Legal (seedInit a) ins l →
    0 < actives ((run (seedInit a) ins l).1 x) → l.count x = 0 →
    (γ = true → x ≠ 0 ∧ a x = true) → (γ = true → ∃ j, ins x j ≠ none) →
    let t := if γ then sInf {j : ℕ | ins x j ≠ none} + 2 else 1
    let l' := l ++ List.replicate t x
    Legal (seedInit a) ins l' ∧
    (∀ j < t, ∀ y, ins x j = some y → 0 < actives ((run (seedInit a) ins l').1 (x + y))) ∧
    ∀ z, z ≠ x → 0 < actives ((run (seedInit a) ins l).1 z) →
      0 < actives ((run (seedInit a) ins l').1 z)

/-- A site which has not been toppled and which a jump has hit holds an active particle.

Text: Lemma 6, the last sentence of the statement.
Route: induction on `l`: after the toppling which makes the jump the site holds an active particle
(`arrive`), and a toppling elsewhere never lowers the number at a site.
Exists: nothing for these instructions (pattern: `count_runList` of the
repository on the activation
threshold).

Size 50. -/
def HitPiece : Prop :=
  ∀ (d : ℕ) (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d) (l : List (Site d))
    (x y : Site d) (j : ℕ),
    j < l.count x → ins x j = some y → y ≠ 0 → l.count (x + y) = 0 →
    0 < actives ((run η ins l).1 (x + y))

/-- Lemma 15 at level `n`: a trial from an entrance which holds an active
particle, in a box with no toppling so far, is carried out by legal topplings in its box. If it
succeeds, the jumps handed up have been made and `K_n` distinct boxes of level `n - 1` have been
toppled. -/
def RunClaim (d : ℕ) (sc : Scale) (N n : ℕ) : Prop :=
  ∀ ξ : Marks d, Good d sc ξ → ∀ e : Site d, Central d sc n e →
    (boxAt d sc n 0 = boxAt d sc n e → e = 0) → ∀ l : List (Site d),
    Legal (seedInit ξ.1) (envOf d sc N ξ).2 l →
    0 < actives ((run (seedInit ξ.1) (envOf d sc N ξ).2 l).1 e) →
    (∀ x, boxAt d sc n x = boxAt d sc n e → l.count x = 0) →
    ∃ l' : List (Site d), Legal (seedInit ξ.1) (envOf d sc N ξ).2 (l ++ l') ∧
      (∀ x ∈ l', boxAt d sc n x = boxAt d sc n e) ∧
      ∀ out, trial d sc ξ n e = some out →
        (∀ q ∈ out, q.2 < l'.count q.1) ∧
        kn sc n ≤ (l'.map (boxAt d sc (n - 1))).toFinset.card

/-- Lemma 15 at level one.

Text: the definition of `T_1`, and Lemma 15.
Route: induction on the steps of `step1` with `ArrivalPiece`: the target of a jump in the queue holds
an active particle if it has not been toppled (`HitPiece`), and it has not been toppled if it is not
in `done`. A processed site `x'` other than `e` is not `0`, as `ArrivalPiece` needs when `γ = a x'`:
`x'` lies in the box of `e` (`ConfineOnePiece`), so `x' = 0` would give `e = 0` by the premise of
`RunClaim`, and `e` is in `done` from the start.
Exists: as patterns `legal_snoc`, `inv_push`, `inv_state` of the
repository on the activation
threshold.

Size 220. -/
def RunOnePiece : Prop :=
  ArrivalPiece → LandPiece → HitPiece → ConfineOnePiece →
  ∀ (d : ℕ) (lam c₀ C₀ α : ℝ), Setting d lam c₀ C₀ α → ∀ N : ℕ, 1 ≤ N →
    RunClaim d (scaleOf d lam c₀ α) N 1

/-- Lemma 15, from level `n` to level `n + 1 ≤ N`.

Text: the definition of `T_{n+1}`, and Lemma 15.
Route: induction on the uses of jumps. A used jump of category `0` lands, by `LandPiece` and
`EntrancePiece`, exactly on the entrance of the box which is tried; that box has no toppling, being
tried for the first time, so the entrance holds an active particle (`HitPiece`) and `RunClaim` at
level `n` applies, whether the trial succeeds or not. Its topplings are in the box of `e`
(`ConfineUpPiece`). The premise of `RunClaim` about `0` holds for every box tried: `runUp` has the
child box of `e` as tried from the start, so a later child box has another index, and that index is
not `0`, since else the box of `e` would contain `0`, whence `e = 0`.
Exists: as for `RunOnePiece`.

Size 300. -/
def RunUpPiece : Prop :=
  ArrivalPiece → LandPiece → EntrancePiece → HitPiece → ConfineUpPiece →
  ∀ (d : ℕ) (lam c₀ C₀ α : ℝ), Setting d lam c₀ C₀ α → ∀ N n : ℕ, 1 ≤ n → n + 1 ≤ N →
    LocalClaim d (scaleOf d lam c₀ α) n →
    RunClaim d (scaleOf d lam c₀ α) N n → RunClaim d (scaleOf d lam c₀ α) N (n + 1)

/-! ## The end -/

/-- The events `R ≥ K` are measurable, and if they have probability at least `a` for arbitrarily
large `K`, then `θ ≥ a`.

Text: the conclusion.
Route: `R ≥ K` is a countable union over finite sets of sites and legal lists; the events decrease
to `R = ∞`.
Exists: `measurableSet_legal`, `measurableSet_visited`, `measurable_R` of the
repository on the activation
threshold, for nearest-neighbour instructions.

Size 150. -/
def EndPiece : Prop :=
  WalkMassPiece →
  ∀ (d : ℕ), 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
    ∀ r ∈ Set.Icc (0 : ℝ) 1,
    (∀ K : ℕ, MeasurableSet {ω : Env d | (K : ℕ∞) ≤ R ω}) ∧
    ∀ a : ℝ, (∀ K : ℕ, ∃ K', K ≤ K' ∧ a ≤ (law d lam α r).real {ω | (K' : ℕ∞) ≤ R ω}) →
      a ≤ theta d lam α r

end Short
end ArwLongrange
