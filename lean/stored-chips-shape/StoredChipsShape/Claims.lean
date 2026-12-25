import StoredChipsShape.Defs

/-!
The claims from which the shape theorem follows, each a closed statement. The claims that the
threshold theorem uses too are in the library of that theorem. "S l." is a line of the text
`stored-chips.tex`. Which claim uses which is written in `ShapeFromClaims.lean`. In the order of the
file: shared lemmas; the frozen process and the bound for small jump counts (S l.396-411);
potentials and weak limits (S l.285-297, 309, 385); the killed potential (S l.365-373); the limit in
the killing box (S l.375-391); the whole lattice (S l.412-424).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

/-! ### Shared lemmas -/

/-- `CellsAndLaplacian`. For a real scale `L > 0` the cells `{x : ⌊L x⌋ = y}` are measurable with
the volume `L^(-d)`, and the integral of a function of the cell is `L^(-d)` times the sum. For a
smooth function with compact support the lattice Laplacian at the mesh `1/L` is `L^(-2)` times the
Laplacian up to `C / L^3`; both are divided by `2d`. -/
def CellsAndLaplacian : Prop :=
  ∀ (d : ℕ) [NeZero d],
    (∀ L : ℝ, 0 < L → ∀ y : Site d, MeasurableSet {x : Pt d | cellOf L x = y} ∧
      volume {x : Pt d | cellOf L x = y} = ENNReal.ofReal ((L ^ d)⁻¹)) ∧
    (∀ L : ℝ, 0 < L → ∀ f : Site d → ℝ, (Function.support f).Finite →
      ∫ x : Pt d, f (cellOf L x) = (L ^ d)⁻¹ * ∑ᶠ y, f y) ∧
    ∀ φ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∃ C : ℝ, ∀ L : ℝ, 0 < L → ∀ y : Site d,
        |nbrAvg (fun z => φ (L⁻¹ • toPt z)) y - φ (L⁻¹ • toPt y)
          - Laplacian.laplacian φ (L⁻¹ • toPt y) / (2 * d * L ^ 2)| ≤ C / L ^ 3

/-- `CompactnessAndLine`. On a compact set a sequence that is bounded and equicontinuous for large
indices has a subsequence with a uniform and continuous limit. If every subsequence has a further
one that converges to `u` in the modes of `ConvModes`, so does the sequence. For `d = 1`: integrals
and Laplacians are those of the line, and two integrations by parts on an interval. -/
def CompactnessAndLine : Prop :=
  (∀ (d : ℕ) [NeZero d] (K : Set (Pt d)), IsCompact K → ∀ g : ℕ → Pt d → ℝ, AsymEquicont K g →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ G : Pt d → ℝ, ContinuousOn G K ∧
      TendstoUniformlyOn (fun k => g (ψ k)) G atTop K) ∧
  (∀ (d : ℕ) [NeZero d] (g : ℕ → Pt d → ℝ) (u : Pt d → ℝ),
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ConvModes (fun k => g (φ (ψ k))) u) →
      ConvModes g u) ∧
  let line : ℝ → Pt 1 := fun s => WithLp.toLp 2 fun _ => s
  (∀ f : Pt 1 → ℝ, ∫ x, f x = ∫ s : ℝ, f (line s)) ∧
  (∀ φ : Pt 1 → ℝ, ContDiff ℝ 2 φ → ∀ s : ℝ,
    Laplacian.laplacian φ (line s) = deriv (deriv fun s => φ (line s)) s) ∧
  ∀ p φ : ℝ → ℝ, ContDiff ℝ 2 p → ContDiff ℝ 2 φ → ∀ a b : ℝ,
    ∫ s in a..b, p s * deriv (deriv φ) s
      = p b * deriv φ b - p a * deriv φ a - (deriv p b * φ b - deriv p a * φ a)
        + ∫ s in a..b, deriv (deriv p) s * φ s

/-- `JumpCountSuprema` (S l.46, 54, 329). For every outcome the jump counts on the whole lattice are
the same as suprema over all legal lists, over all finite sets, and along the centred cubes. -/
def JumpCountSuprema : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (t : Site d → ℕ) (e : DirSt d) (b : HtSt R d) (x : Site d),
    (⨆ V : Finset (Site d), jumps V t e b x) = limJumps t (e, b) x ∧
    (⨆ (l : List (Site d)) (_ : FreeLegal t e b l), (l.count x : ℕ∞)) = limJumps t (e, b) x

/-! ### The frozen process (S l.396-411) -/

/-- `FrozenProcessFacts` (S l.396). The jump counts of the frozen process solve their equation, are
`0` outside `V` and at most `k`; the counts of a legal list are at most these, there is a legal list
that ends stable, and its counts are the jump counts; they grow with the input and with `V`; they
are at most the jump counts without freezing, and equal to them if no site is frozen. They are
measurable, and the final numbers of particles have finite means. -/
def FrozenProcessFacts : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (k : ℕ),
    (∀ (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d) (b : HtSt R d),
      frozenReq k V t e b (frozenJumps k V t e b) = frozenJumps k V t e b ∧
      (∀ x ∉ V, frozenJumps k V t e b x = 0) ∧ (∀ x, frozenJumps k V t e b x ≤ k) ∧
      (∀ l, FrozenLegal k V t e b l → ∀ x, (l.count x : ℕ∞) ≤ frozenJumps k V t e b x) ∧
      (∃ l, FrozenLegal k V t e b l ∧ FrozenStable k V t e b l) ∧
      (∀ l, FrozenLegal k V t e b l → FrozenStable k V t e b l →
        ∀ x, frozenJumps k V t e b x = (l.count x : ℕ∞)) ∧
      frozenJumps k V t e b ≤ jumps V t e b ∧
      ((∀ x ∈ V, frozenJumps k V t e b x < k) → frozenJumps k V t e b = jumps V t e b)) ∧
    (∀ (V W : Finset (Site d)) (t t' : Site d → ℕ) (e : DirSt d) (b : HtSt R d),
      V ⊆ W → t ≤ t' → frozenJumps k V t e b ≤ frozenJumps k W t' e b) ∧
    ∀ (V : Finset (Site d)) (t : Site d → ℕ),
      (∀ x, Measurable fun ω : DirSt d × HtSt R d => frozenJumps k V t ω.1 ω.2 x) ∧
      (∀ x, Measurable fun ω : DirSt d × HtSt R d => frozenFinal k V t ω x) ∧
      ∀ x, Integrable (fun ω => (frozenFinal k V t ω x : ℝ)) (stackLaw R d fun _ => 0)

/-- `RankedOrder` (S l.397-401). Jumps in the order of a rank in which the pair `i, j` comes last:
the list ends stable, a jump from the pair is made only when no other site may jump, and there is at
most one first occasion. The event that the first occasion comes after `w` at `a` is measurable, and
it is decided by the directions that `w` has used and the heights up to the present arrivals. -/
def RankedOrder : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ), ∀ i ∈ V, ∀ j ∈ V,
    ∀ rk : Site d → ℕ, i ≠ j → Set.InjOn rk V → PairLast V rk i j →
    (∀ (w : List (Site d)) (a : Site d), MeasurableSet
      {ω : DirSt d × HtSt R d | FirstAt k V t ω.1 ω.2 rk i j w a}) ∧
    ∀ (e : DirSt d) (b : HtSt R d),
      (∃ w, Follows k V t e b rk w ∧ FrozenStable k V t e b w) ∧
      (∀ w, Follows k V t e b rk w → FrozenLegal k V t e b w ∧
        ∀ (n : ℕ) (h : n < w.length), (w[n] = i ∨ w[n] = j) →
          ∀ a, a ≠ i → a ≠ j → ¬ Elig k V t e b (w.take n) a) ∧
      (∀ w w' a a', FirstAt k V t e b rk i j w a → FirstAt k V t e b rk i j w' a' →
        w = w' ∧ a = a') ∧
      ∀ (w : List (Site d)) (a : Site d) (e' : DirSt d) (b' : HtSt R d),
        (∀ x ∈ V, ∀ n < w.count x, e' x n = e x n) →
        (∀ x ∈ V, ∀ n ≤ arrAfter V t e w x, b' x n = b x n) →
        (FirstAt k V t e b rk i j w a ↔ FirstAt k V t e' b' rk i j w a)

/-- `PairOccasion` (S l.399-401). If the pair is visited and ends empty, there is an occasion. At
the first occasion `a` holds one particle, the other site `o` holds none and has the height `0`; and
if the next direction of `a` points to `o`, and `o` is frozen or has the height `1` after its next
arrival, then the process ends there and the pair keeps a particle. -/
def PairOccasion : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ), ∀ i ∈ V, ∀ j ∈ V,
    ∀ rk : Site d → ℕ, Adj i j → Set.InjOn rk V → PairLast V rk i j →
    ∀ (e : DirSt d) (b : HtSt R d), FromZero b →
      (0 < frozenArrived k V t (e, b) i + frozenArrived k V t (e, b) j →
        frozenFinal k V t (e, b) i = 0 → frozenFinal k V t (e, b) j = 0 →
        ∃ w a, FirstAt k V t e b rk i j w a) ∧
      ∀ (w : List (Site d)) (a o : Site d), (a = i ∧ o = j ∨ a = j ∧ o = i) →
        FirstAt k V t e b rk i j w a →
        presentAfter V t e w a = 1 ∧ presentAfter V t e w o = 0 ∧
        (b o (arrAfter V t e w o) : ℕ) = 0 ∧
        (nbr a (e a (w.count a)) = o →
          (w.count o = k ∨ (b o (arrAfter V t e w o + 1) : ℕ) = 1) →
          Follows k V t e b rk (w ++ [a]) ∧ FrozenStable k V t e b (w ++ [a]) ∧
          1 ≤ frozenFinal k V t (e, b) i + frozenFinal k V t (e, b) j)

/-- `PairStep` (S l.401). At the first occasion the next direction of `a` points to the other site
`o`, and `o` is frozen or has the height `1` after its next arrival, with conditional probability at
least `K(0,1) / (2d)`. -/
def PairStep : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ), ∀ i ∈ V, ∀ j ∈ V,
    ∀ rk : Site d → ℕ, Adj i j → Set.InjOn rk V → PairLast V rk i j →
    ∀ (w : List (Site d)) (a o : Site d), (a = i ∧ o = j ∨ a = j ∧ o = i) →
      ENNReal.ofReal ((R.K 0 1).toReal / (2 * (d : ℝ))) *
          stackLaw R d (fun _ => 0) {ω | FirstAt k V t ω.1 ω.2 rk i j w a}
        ≤ stackLaw R d (fun _ => 0) {ω | FirstAt k V t ω.1 ω.2 rk i j w a ∧
            nbr a (ω.1 a (w.count a)) = o ∧
            (w.count o = k ∨ (ω.2 o (arrAfter V t ω.1 w o + 1) : ℕ) = 1)}

/-- `PairTrap`, inequality (trap) (S l.397-401). For a deterministic input on the inner boundary of
`Q_L(x)` and neighbours `i, j` in it, `s_i + s_j` is at least `c` times the probability that the
pair is visited, and this is at least `c m_i / k`; here `c = K(0,1) / (2d)`. -/
def PairTrap : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (k : ℕ), 1 ≤ k → ∀ (x : Site d) (L : ℕ) (t : Site d → ℕ),
    (∀ y ∈ centred x L, t y ≠ 0 → OnInner x L y) →
    ∀ i ∈ centred x L, ∀ j ∈ centred x L, Adj i j →
      let c : ℝ := (R.K 0 1).toReal / (2 * (d : ℝ))
      let P : ℝ := (stackLaw R d (fun _ => 0)).real
        {ω | 0 < frozenArrived k (centred x L) t ω i + frozenArrived k (centred x L) t ω j}
      c * P ≤ meanFinal R d k (centred x L) t i + meanFinal R d k (centred x L) t j ∧
        c * meanJumps R d k (centred x L) t i / k ≤ c * P

/-- `FrozenMeanInequality` (S l.403-407). Off the input `s = P m - m`, and `P^2 m ≥ (1 + c/k) m` at
every site whose neighbours are all off the inner boundary, `P` being the average over the
neighbours. -/
def FrozenMeanInequality : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (k : ℕ), 1 ≤ k → ∀ (x : Site d) (L : ℕ) (t : Site d → ℕ),
    (∀ y ∈ centred x L, t y ≠ 0 → OnInner x L y) →
    let m := meanJumps R d k (centred x L) t
    (∀ j ∈ centred x L, t j = 0 → meanFinal R d k (centred x L) t j = nbrAvg m j - m j) ∧
    ∀ y : Site d, supNorm (y - x) + 3 ≤ L →
      (1 + (R.K 0 1).toReal / (2 * (d : ℝ)) / k) * m y ≤ nbrAvg (nbrAvg m) y

/-- `FrozenDecay`, bound (cap) (S l.407-411). For every `k ≥ 1` and every deterministic input on the
inner boundary of `Q_L(x)`, the mean number of jumps from the centre in the frozen process, and the
probability of a jump there, are at most `C k exp (-c L / √k)`. -/
def FrozenDecay : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d], ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    ∀ (x : Site d) (L : ℕ), 1 ≤ L → ∀ t : Site d → ℕ,
      (∀ y ∈ centred x L, t y ≠ 0 → OnInner x L y) →
      meanJumps R d k (centred x L) t x ≤ C * k * Real.exp (-(c * L / Real.sqrt k)) ∧
      (stackLaw R d (fun _ => 0)).real {ω | 0 < frozenMade k (centred x L) t ω x}
        ≤ C * k * Real.exp (-(c * L / Real.sqrt k))

/-! ### Potentials on cubes, their limits, and weak limits (S l.285-297, 309, 385) -/

/-- `PotentialOscillation` (S l.293). For `V` in a cube of side `L`, `|f| ≤ M` on `V` and a cube of
side `⌊δ L⌋` in `V`, the potential `G_V f` varies between two points of the concentric half of the
small cube by at most `C M L^2 (δ^2 + |x - y| / (δ L))`; `C` depends on `d` only. -/
def PotentialOscillation : Prop :=
  ∀ (d : ℕ) [NeZero d], ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ) (L : ℕ), 1 ≤ L →
    ∀ (z : Site d) (V : Finset (Site d)), V ⊆ shift d z (cube d L) →
    ∀ f : Site d → ℝ, (∀ x ∈ V, |f x| ≤ M) →
    ∀ δ : ℝ, 0 < δ → ∀ x0 : Site d, shift d x0 (cube d ⌊δ * L⌋₊) ⊆ V →
    ∀ x ∈ innerCube x0 ⌊δ * L⌋₊ 1, ∀ y ∈ innerCube x0 ⌊δ * L⌋₊ 1,
      |gpot V f x - gpot V f y|
        ≤ C * M * (L : ℝ) ^ 2 * (δ ^ 2 + (supNorm (x - y) : ℝ) / (δ * L))

/-- `PotentialCompactness` (S l.293). First, for `V` in a cube of side `n` and `|f| ≤ M` on `V`, the
potential at a point of `V` is at most `C M n` times its distance from a face, in any coordinate.
Second, if scaled cubes converge to an open cube, the scaled potentials of bounded fields have a
subsequence that converges uniformly on `ℝ^d` to a continuous function, which vanishes off the open
cube. -/
def PotentialCompactness : Prop :=
  ∀ (d : ℕ) [NeZero d],
    (∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ) (n : ℕ) (z : Site d) (V : Finset (Site d)),
      V ⊆ shift d z (cube d n) → ∀ f : Site d → ℝ, (∀ x ∈ V, |f x| ≤ M) → ∀ x ∈ V, ∀ i : Fin d,
        |gpot V f x| ≤ C * M * n * ((min (x i - z i + 1) (z i + n - x i) : ℤ) : ℝ)) ∧
    ∀ (M : ℝ) (L : ℕ → ℝ) (n : ℕ → ℕ) (z : ℕ → Site d) (a : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ →
      ScaledCubes L n z a ℓ →
      ∀ f : ℕ → Site d → ℝ, (∀ k, ∀ x ∈ shift d (z k) (cube d (n k)), |f k x| ≤ M) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ U : Pt d → ℝ, Continuous U ∧ (∀ x ∉ openCube a ℓ, U x = 0) ∧
        TendstoUniformly (fun k =>
          scaledPot (L (ψ k)) (shift d (z (ψ k)) (cube d (n (ψ k)))) (f (ψ k))) U atTop

/-- `PotentialLimitEquation` (S l.293-297, (cont)). If moreover the fields converge to `g` against
continuous functions with compact support in the open cube, a uniform limit of the scaled potentials
is a solution of `-ΔU/(2d) = g`; and there is at most one solution. No condition on `g` is needed,
since it enters only through its integrals against test functions. -/
def PotentialLimitEquation : Prop :=
  ∀ (d : ℕ) [NeZero d],
    (∀ (M : ℝ) (L : ℕ → ℝ) (n : ℕ → ℕ) (z : ℕ → Site d) (a : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ →
      ScaledCubes L n z a ℓ →
      ∀ f : ℕ → Site d → ℝ, (∀ k, ∀ x ∈ shift d (z k) (cube d (n k)), |f k x| ≤ M) →
      ∀ g : Pt d → ℝ,
      (∀ φ : Pt d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ openCube a ℓ →
        Tendsto (fun k => ∫ x, f k (cellOf (L k) x) * φ x) atTop (𝓝 (∫ x, g x * φ x))) →
      ∀ U : Pt d → ℝ, TendstoUniformly
          (fun k => scaledPot (L k) (shift d (z k) (cube d (n k))) (f k)) U atTop →
        CubeSolution a ℓ g U) ∧
    ∀ (a : Fin d → ℝ) (ℓ : ℝ) (g U W : Pt d → ℝ),
      CubeSolution a ℓ g U → CubeSolution a ℓ g W → U = W

/-- `WeakCompactness` (S l.297, 309, 385). Fields on `ℤ^d` with values in `[0, B]`, read on cells of
any real scales, have a subsequence with a weak limit, which is measurable with values in `[0, B]`.
-/
def WeakCompactness : Prop :=
  ∀ (d : ℕ) [NeZero d] (B : ℝ) (L : ℕ → ℝ) (η : ℕ → Site d → ℝ),
    (∀ k x, 0 ≤ η k x ∧ η k x ≤ B) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : Pt d → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ B) ∧
      WeakLim (fun k => η (ψ k)) (fun k => L (ψ k)) g

/-- `LocalMeans` (S l.289). If the counts divided by `L^2` converge locally uniformly on an open set
to a positive continuous function, and `LocalDensity` holds at every tolerance for large indices,
then in a closed box in this set the means over all cubes of side `⌊L^(1/(2d))⌋` are close to `ρ`.
-/
def LocalMeans : Prop :=
  ∀ (d : ℕ) [NeZero d] (ρ : ℝ) (L : ℕ → ℝ) (U η : ℕ → Site d → ℝ) (g : Pt d → ℝ) (O : Set (Pt d)),
    Tendsto L atTop atTop →
    (∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, LocalDensity ρ δ (L k) (U k) (η k)) →
    IsOpen O → ContinuousOn g O → (∀ x ∈ O, 0 < g x) →
    TendstoLocallyUniformlyOn (fun k x => U k (cellOf (L k) x) / L k ^ 2) g atTop O →
    ∀ a b : Fin d → ℝ, {x : Pt d | ∀ i, a i ≤ x i ∧ x i ≤ b i} ⊆ O →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ z : Site d,
      (∀ y ∈ shift d z (cube d (realSide d (L k))), ∀ i,
        a i ≤ (y i : ℝ) / L k ∧ (y i : ℝ) / L k ≤ b i) →
      |cubeMean (η k) z (realSide d (L k)) - ρ| ≤ δ

/-- `WeakLimitDensity` (S l.289). In the same situation a weak limit of the bounded fields `η k` is
`ρ` almost everywhere on the open set. -/
def WeakLimitDensity : Prop :=
  ∀ (d : ℕ) [NeZero d] (ρ : ℝ) (L : ℕ → ℝ) (U η : ℕ → Site d → ℝ) (M : ℝ) (g f : Pt d → ℝ)
    (O : Set (Pt d)), Tendsto L atTop atTop → (∀ k x, 0 ≤ η k x ∧ η k x ≤ M) →
    (∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, LocalDensity ρ δ (L k) (U k) (η k)) →
    IsOpen O → ContinuousOn g O → (∀ x ∈ O, 0 < g x) →
    TendstoLocallyUniformlyOn (fun k x => U k (cellOf (L k) x) / L k ^ 2) g atTop O →
    WeakLim η L f → ∀ᵐ x, x ∈ O → f x = ρ

/-! ### The killed potential (S l.365-373) -/

/-- `KilledGreenBounds` (S l.369-373), `d ≥ 2`. With `s = (1 + |x|) / R` the field `S_R(x)` is at
most `C (1 + log_+ (1/s))` for `d = 2` and at most `C s^(2-d)` for `d > 2`; for `0 < b < 1` the
upper limit of the integral of `S_R(⌊R x⌋)` over the ball of radius `b` is at most
`C b^2 (1 + |log b|)`. -/
def KilledGreenBounds : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ J : ℕ, 1 ≤ J → ∃ C : ℝ, 0 < C ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x : Site d,
      (d = 2 → greenS d J n x ≤
        C * (1 + max (Real.log (scale d n / (1 + (supNorm x : ℝ)))) 0)) ∧
      (2 < d → greenS d J n x ≤ C * ((1 + (supNorm x : ℝ)) / scale d n) ^ ((2 : ℤ) - d))) ∧
    ∀ b : ℝ, 0 < b → b < 1 →
      limsup (fun n : ℕ => ∫⁻ x in Metric.closedBall (0 : Pt d) b,
          ENNReal.ofReal (scaledGreen d J n x)) atTop
        ≤ ENNReal.ofReal (C * b ^ 2 * (1 + |Real.log b|))

/-- `KilledGreenRegularity` (S l.373), `d ≥ 2`. In the outer half of the killing box `S_R` is at
most `C` times the scaled distance to the face; on compact subsets of the closed cube without the
origin the fields `S_R(⌊R x⌋)` are bounded and equicontinuous for large `n`. -/
def KilledGreenRegularity : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ J : ℕ, 1 ≤ J →
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ killBox d J n, ∀ i : Fin d,
      (J : ℝ) * scale d n / 2 ≤ |(x i : ℝ)| →
        greenS d J n x ≤ C * ((⌈(J : ℝ) * scale d n⌉₊ : ℝ) - |(x i : ℝ)|) / scale d n) ∧
    ∀ K : Set (Pt d), IsCompact K → (∀ x ∈ K, ∀ i, |x i| ≤ J) → (0 : Pt d) ∉ K →
      AsymEquicont K (scaledGreen d J)

/-- `KilledGreenLimit` (S l.369-373), `d ≥ 2`. There is a Dirichlet Green function `S` of `-Δ/(2d)`
in `(-J, J)^d` with its pole at the origin, any two agree off the origin, and `S_R(⌊R x⌋)` tends to
`S` in `L¹(ℝ^d)` and locally uniformly off the origin. -/
def KilledGreenLimit : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ J : ℕ, 1 ≤ J → ∃ S : Pt d → ℝ, PoleGreen d J S ∧
    (∀ S' : Pt d → ℝ, PoleGreen d J S' → ∀ x, x ≠ 0 → S' x = S x) ∧ ConvModes (scaledGreen d J) S

/-- `KilledGreenLine` (S l.365-369). For `d = 1` the Green function of the killing box is
`(⌈J R⌉ - |x|)_+`. The function `(J - |x|)_+` is continuous and a Dirichlet Green function in
`(-J, J)`, and `S_R(⌊R x⌋)` tends to it in `L¹` and uniformly on the line. -/
def KilledGreenLine : Prop :=
  ∀ J : ℕ, 1 ≤ J →
    (∀ (n : ℕ) (x : Site 1), greenAt 1 (killBox 1 J n) 0 x =
      max ((⌈(J : ℝ) * scale 1 n⌉₊ : ℝ) - |(x 0 : ℝ)|) 0) ∧
    let S : Pt 1 → ℝ := fun x => max ((J : ℝ) - |x 0|) 0
    Continuous S ∧ PoleGreen 1 J S ∧ ConvModes (scaledGreen 1 J) S

/-! ### The limit in the killing box (S l.375-391) -/

/-- `PotentialEquation`, equation (pot) (S l.379-383). Almost surely, uniformly on the killing box,
`R^(-2) U_V = S_R - R^(-2) G_V η + o(1) (1 + S_R)`; and one fixed power of `n` bounds all counts for
all large `n`. -/
def PotentialEquation : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ), Setting R d ρ J →
    (∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ killBox d J n,
      |boxMade J n ω x / scale d n ^ 2 -
          (greenS d J n x - gpot (killBox d J n) (boxEta J n ω) x / scale d n ^ 2)|
        ≤ ε * (1 + greenS d J n x)) ∧
    ∃ C : ℕ, ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ᶠ n in atTop, ∀ x, boxMade J n ω x ≤ (n : ℝ) ^ C

/-- `BoxSubsequences` (S l.385). For every outcome, every subsequence has a further one along which
the heights have a weak limit, and a weak limit along a subsequence has values in `[0, B]` and is
`0` off the cube, almost everywhere. There is a Dirichlet Green function `S`, continuous for
`d = 1`, to which `S_R` converges; and almost surely, whenever the heights converge weakly to `f`
along a subsequence, the potentials converge uniformly to the solution `W` for `f`, and the rescaled
counts converge to `S - W ≥ 0`. -/
def BoxSubsequences : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ), Setting R d ρ J →
    (∀ (ω : Env R d) (φ : ℕ → ℕ), StrictMono φ →
      (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ f : Pt d → ℝ,
        WeakLim (fun k => boxEta J (φ (ψ k)) ω) (fun k => scale d (φ (ψ k))) f) ∧
      ∀ f : Pt d → ℝ, WeakLim (fun k => boxEta J (φ k) ω) (fun k => scale d (φ k)) f →
        ∀ᵐ x, 0 ≤ f x ∧ f x ≤ R.B ∧ (x ∉ bigCube d J → f x = 0)) ∧
    ∃ S : Pt d → ℝ, PoleGreen d J S ∧ (d = 1 → Continuous S) ∧ ConvModes (scaledGreen d J) S ∧
      ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ (φ : ℕ → ℕ) (f : Pt d → ℝ), StrictMono φ →
        WeakLim (fun k => boxEta J (φ k) ω) (fun k => scale d (φ k)) f →
        ∃ W : Pt d → ℝ, CubeSolution (fun _ => -(J : ℝ)) (2 * J) f W ∧
          TendstoUniformly (fun k =>
            scaledPot (scale d (φ k)) (killBox d J (φ k)) (boxEta J (φ k) ω)) W atTop ∧
          ConvModes (fun k => scaledJumps J (φ k) ω) (S - W) ∧ ∀ x, x ≠ 0 → 0 ≤ S x - W x

/-- `DensityOnPositiveSet` (S l.383-385). Almost surely, whenever along a subsequence the heights
converge weakly to `f` and the rescaled counts converge to `u`, then `f = ρ` almost everywhere where
`u > 0`. -/
def DensityOnPositiveSet : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ), Setting R d ρ J →
    ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ (φ : ℕ → ℕ) (f u : Pt d → ℝ), StrictMono φ →
      WeakLim (fun k => boxEta J (φ k) ω) (fun k => scale d (φ k)) f →
      ConvModes (fun k => scaledJumps J (φ k) ω) u → ∀ᵐ x, 0 < u x → f x = ρ

/-- `EmptyOnZeroSet` (S l.385). In the same situation `f = 0` almost everywhere where `u = 0`. -/
def EmptyOnZeroSet : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ), Setting R d ρ J →
    ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ (φ : ℕ → ℕ) (f u : Pt d → ℝ), StrictMono φ →
      WeakLim (fun k => boxEta J (φ k) ω) (fun k => scale d (φ k)) f →
      ConvModes (fun k => scaledJumps J (φ k) ω) u → ∀ᵐ x, u x = 0 → f x = 0

/-- `ObstacleEquation` (S l.387-391). In the same situation `u` solves
`-Δu/(2d) = δ_0 - ρ 1_{u > 0}` in the cube, and so does the profile `F`. Moreover `F` is continuous
off the origin, and everywhere for `d = 1`; it is nonnegative, and off the origin it is positive
exactly at distance less than `r`. At the origin it is positive for `d = 1`, and it tends to
infinity there for `d ≥ 2`. -/
def ObstacleEquation : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ), Setting R d ρ J →
    (∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ (φ : ℕ → ℕ) (f u : Pt d → ℝ), StrictMono φ →
      WeakLim (fun k => boxEta J (φ k) ω) (fun k => scale d (φ k)) f →
      ConvModes (fun k => scaledJumps J (φ k) ω) u → SolvesObstacle d ρ J u) ∧
    SolvesObstacle d ρ J (profile d ρ) ∧ ContinuousOn (profile d ρ) {0}ᶜ ∧
    (d = 1 → Continuous (profile d ρ)) ∧ (∀ x, 0 ≤ profile d ρ x) ∧
    (∀ x, x ≠ 0 → (0 < profile d ρ x ↔ ‖x‖ < radius d ρ)) ∧ (d = 1 → 0 < profile d ρ 0) ∧
    (2 ≤ d → Tendsto (profile d ρ) (𝓝[≠] 0) atTop)

/-- `ObstacleUnique` (S l.391). A solution of this equation that is nonnegative and continuous off
the origin, continuous everywhere if `d = 1`, and `0` off the cube, is the profile `F` off the
origin. -/
def ObstacleUnique : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ), Setting R d ρ J →
    ∀ u : Pt d → ℝ, (∀ x, x ≠ 0 → 0 ≤ u x) → ContinuousOn u {0}ᶜ → (d = 1 → Continuous u) →
      (∀ x ∉ bigCube d J, u x = 0) → SolvesObstacle d ρ J u → ∀ x, x ≠ 0 → u x = profile d ρ x

/-- `KilledPileLimit`, the proposition for the killed pile (S l.375-391). Almost surely the rescaled
counts in the killing box converge to `F` in `L¹`, locally uniformly off the origin, and uniformly
for `d = 1`, and the heights converge weakly to `ρ` on the open ball of radius `r`. -/
def KilledPileLimit : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ), Setting R d ρ J →
    ∀ᵐ ω ∂stackLaw R d fun _ => 0,
      ConvModes (fun n => scaledJumps J n ω) (profile d ρ) ∧
      WeakLim (fun n => boxEta J n ω) (scale d)
        (Set.indicator (Metric.ball (0 : Pt d) (radius d ρ)) fun _ => ρ)

/-! ### From the killing box to the whole lattice (S l.412-424) -/

/-- `AnnulusCounts` (S l.414-418). Almost surely, for all large `n`, all counts at distance between
`(r + ε/3) R` and `(r + 2ε/3) R` are below `⌈R^(1/8)⌉`. -/
def AnnulusCounts : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ), Setting R d ρ J →
    ∀ ε : ℝ, 0 < ε → ε < min 1 (radius d ρ) →
      ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ᶠ n in atTop,
        ∀ x ∈ shell d n (radius d ρ + ε / 3) (radius d ρ + 2 * ε / 3),
          boxJumps J n ω x < (capLevel d n : ℕ∞)

/-- `AnnulusSilent` (S l.420). Almost surely, for all large `n`, no site at distance between
`(r + 5ε/12) R` and `(r + 7ε/12) R` emits. -/
def AnnulusSilent : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ), Setting R d ρ J →
    ∀ ε : ℝ, 0 < ε → ε < min 1 (radius d ρ) →
      ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ᶠ n in atTop,
        ∀ x ∈ shell d n (radius d ρ + 5 * ε / 12) (radius d ρ + 7 * ε / 12), boxJumps J n ω x = 0

/-- `VisitedInsideBall` (S l.420). For every outcome a visited site is reached from a site with an
initial particle by a path of neighbours whose sites before the last one emit. So, almost surely,
for all large `n` every site visited in the killing box is at distance less than `(r + ε) R`. -/
def VisitedInsideBall : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d],
    (∀ (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d) (b : HtSt R d),
      ∀ x ∈ visited t e (jumps V t e b), ∃ (m : ℕ) (p : ℕ → Site d), 0 < t (p 0) ∧ p m = x ∧
        ∀ l < m, p l ∈ emitting (jumps V t e b) ∧ ∃ a : Fin d × Bool, nbr (p l) a = p (l + 1)) ∧
    ∀ (ρ : ℝ) (J : ℕ), Setting R d ρ J → ∀ ε : ℝ, 0 < ε → ε < min 1 (radius d ρ) →
      ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ᶠ n in atTop,
        visited (source d n) ω.1 (boxJumps J n ω) ⊆ latBall d ((radius d ρ + ε) * scale d n)

/-- `WholeLattice` (S l.63, 420). Almost surely, for all large `n`, the counts in the killing box
are those on the whole lattice. Almost surely, for every `n`, finitely many sites are visited and
all counts on the whole lattice are finite. The same holds for every single `n` when the piles for
different `n` use stacks that are coupled in any way. -/
def WholeLattice : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ), Setting R d ρ J →
    let Fine (n : ℕ) (ω : Env R d) : Prop :=
      (visited (source d n) ω.1 (freeJumps n ω)).Finite ∧ ∀ x, freeJumps n ω x ≠ ⊤
    (∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ᶠ n in atTop, freeJumps n ω = boxJumps J n ω) ∧
    (∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ n : ℕ, Fine n ω) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → Env R d),
      (∀ n, AEMeasurable (X n) P ∧ P.map (X n) = stackLaw R d fun _ => 0) →
      ∀ n : ℕ, ∀ᵐ w ∂P, Fine n (X n w)

/-- `EmittingOffOrigin` (S l.422). Almost surely, for every `δ > 0` and all large `n`, every site at
distance at least `δ R` and less than `(r - ε) R` emits, and finitely often; for `d = 1` the lower
bound on the distance is dropped. -/
def EmittingOffOrigin : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ), Setting R d ρ J →
    ∀ ε : ℝ, 0 < ε → ε < radius d ρ → ∀ᵐ ω ∂stackLaw R d fun _ => 0,
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x : Site d, (d = 1 ∨ δ * scale d n ≤ ‖toPt x‖) →
        ‖toPt x‖ < (radius d ρ - ε) * scale d n → boxJumps J n ω x ≠ 0 ∧ boxJumps J n ω x ≠ ⊤

/-- `EmittingNearOrigin` (S l.422), `d ≥ 2`. There is `δ > 0` such that almost surely, for all large
`n`, every site at distance at most `δ R` emits, and finitely often. -/
def EmittingNearOrigin : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ), Setting R d ρ J → 2 ≤ d →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ᶠ n in atTop, ∀ x : Site d,
      ‖toPt x‖ ≤ δ * scale d n → boxJumps J n ω x ≠ 0 ∧ boxJumps J n ω x ≠ ⊤

/-- `WeakHeightLimit` (S l.72, 422). Almost surely, for every bounded continuous `f`, the sum of
`η_n(x) f(x/R)` over the sites, divided by `n`, tends to `ρ` times the integral of `f` over the open
ball of radius `r`; here `η_n` are the heights at the end on the whole lattice. -/
def WeakHeightLimit : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ), Setting R d ρ J →
    ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ f : Pt d →ᵇ ℝ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x : Site d,
        (heights ω.2 (source d n) ω.1 (freeJumps n ω) x : ℝ) * f ((scale d n)⁻¹ • toPt x))
      atTop (𝓝 (ρ * ∫ x in Metric.ball (0 : Pt d) (radius d ρ), f x))

end HeightStacks.Shape
