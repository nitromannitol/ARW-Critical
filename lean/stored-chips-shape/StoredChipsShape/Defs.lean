import StoredChipsShape.Statements
import StoredChipsThreshold.Defs

/-!
The definitions used by the claims of `Claims.lean`, over those of the threshold theorem.

The frozen process (S l.396): a site is frozen after `k` jumps, so the number of jumps
required of it is the number of `Threshold.required`, cut off at `k`. All counts are functions on
`ℤ^d` that vanish off the finite set `V`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape (Pt toPt scale cellOf radius source)
open HeightStacks.Threshold

namespace HeightStacks.Shape

/- In these files `shift d z V` is the translate `V + z` of a set of sites. -/
export ArwDensity (shift)

variable {d : ℕ} {B : ℕ}

/-! ### The frozen process (S l.396) -/

/-- The jumps required when the numbers of jumps are `u` and every site is frozen after `k` jumps;
`0` outside `V`. -/
noncomputable def frozenReq (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (u : Site d → ℕ∞) : Site d → ℕ∞ :=
  fun x => min (required V t e b u x) k

/-- The jump counts of the frozen process. They are at most `k` for every outcome. -/
noncomputable def frozenJumps (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) : Site d → ℕ∞ :=
  sInf {u | frozenReq k V t e b u ≤ u}

/-- The jump counts of the frozen process as natural numbers. -/
noncomputable def frozenMade (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ)
    (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) : Site d → ℕ :=
  fun x => (frozenJumps k V t ω.1 ω.2 x).toNat

/-- The numbers of arrivals in the frozen process, the input included; `0` outside `V`. -/
noncomputable def frozenArrived (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ)
    (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) : Site d → ℕ :=
  fun x => if x ∈ V then t x + deliver V ω.1 (frozenMade k V t ω) x else 0

/-- The number of particles present at the end, those that a frozen site holds included: arrivals
minus jumps. It may exceed `B`, so it is not a height. -/
noncomputable def frozenFinal (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ)
    (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) : Site d → ℤ :=
  fun x => (frozenArrived k V t ω x : ℤ) - frozenMade k V t ω x

/-- `m_x`: the mean number of jumps from `x`; `0` outside `V`. -/
noncomputable def meanJumps (R : Rule) (d : ℕ) [NeZero d] (k : ℕ) (V : Finset (Site d))
    (t : Site d → ℕ) (x : Site d) : ℝ :=
  ∫ ω, (frozenMade k V t ω x : ℝ) ∂stackLaw R d fun _ => 0

/-- `s_x`: the mean number of particles present at `x` at the end; `0` outside `V`. -/
noncomputable def meanFinal (R : Rule) (d : ℕ) [NeZero d] (k : ℕ) (V : Finset (Site d))
    (t : Site d → ℕ) (x : Site d) : ℝ :=
  ∫ ω, (frozenFinal k V t ω x : ℝ) ∂stackLaw R d fun _ => 0

/-- The site `y` lies on the inner boundary of `Q_L(x)`: its maximum distance from `x` is
`L - 1`. -/
def OnInner (x : Site d) (L : ℕ) (y : Site d) : Prop := supNorm (y - x) + 1 = L

/-! ### Lists of single jumps of the frozen process (S l.397-401) -/

/-- The arrivals at `x` after the jumps of the list `l`, the input included. -/
def arrAfter (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d) (l : List (Site d))
    (x : Site d) : ℕ :=
  t x + deliver V e (fun y => l.count y) x

/-- The number of particles present at `x` after the jumps of `l`. -/
def presentAfter (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d) (l : List (Site d))
    (x : Site d) : ℤ :=
  (arrAfter V t e l x : ℤ) - l.count x

/-- After `l` the site `a` of `V` may jump: it has made fewer jumps than required, and fewer than
`k`. -/
def Elig (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (l : List (Site d)) (a : Site d) : Prop :=
  a ∈ V ∧ l.count a < min (needed (b a) (arrAfter V t e l a)) k

/-- A legal list: every entry may jump when its turn comes. -/
def FrozenLegal (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (l : List (Site d)) : Prop :=
  ∀ (n : ℕ) (h : n < l.length), Elig k V t e b (l.take n) l[n]

/-- After `l` no site may jump. -/
def FrozenStable (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (l : List (Site d)) : Prop :=
  ∀ a, ¬ Elig k V t e b l a

/-- The site `a` is the one of least rank among those that may jump after `l`. -/
def IsNext (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (rk : Site d → ℕ) (l : List (Site d)) (a : Site d) : Prop :=
  Elig k V t e b l a ∧ ∀ a', Elig k V t e b l a' → rk a ≤ rk a'

/-- Every entry of `l` is the site of least rank that may jump. -/
def Follows (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (rk : Site d → ℕ) (l : List (Site d)) : Prop :=
  ∀ (n : ℕ) (h : n < l.length), IsNext k V t e b rk (l.take n) l[n]

/-- On `V` the sites `i` and `j` have the two last ranks. (On all of `ℤ^d` no injective rank has
this property.) -/
def PairLast (V : Finset (Site d)) (rk : Site d → ℕ) (i j : Site d) : Prop :=
  ∀ a ∈ V, a ≠ i → a ≠ j → rk a < rk i ∧ rk a < rk j

/-- After `w` the next jump is from `a`, a site of the pair, and the pair holds one particle. -/
def Occasion (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (rk : Site d → ℕ) (i j : Site d) (w : List (Site d))
    (a : Site d) : Prop :=
  (a = i ∨ a = j) ∧ IsNext k V t e b rk w a ∧ presentAfter V t e w i + presentAfter V t e w j = 1

/-- The first occasion of the pair comes after the jumps `w`, at the site `a`. -/
def FirstAt (k : ℕ) (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B + 1)) (rk : Site d → ℕ) (i j : Site d) (w : List (Site d))
    (a : Site d) : Prop :=
  Follows k V t e b rk w ∧ Occasion k V t e b rk i j w a ∧
    ∀ n < w.length, ∀ a', ¬ Occasion k V t e b rk i j (w.take n) a'

/-! ### The pile on the stacks of the threshold theorem, and in the killing box (S l.63-67, 365) -/

/-- A point of the probability space `stackLaw R d fun _ => 0`: directions and heights. -/
abbrev Env (R : Rule) (d : ℕ) := DirSt d × HtSt R d

/-- The jump counts of `n` particles at the origin on the whole lattice. -/
noncomputable def freeJumps (n : ℕ) (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) (x : Site d) : ℕ∞ :=
  ⨆ V : Finset (Site d), jumps V (source d n) ω.1 ω.2 x

/-- A legal list of jumps on the whole lattice: every entry has made fewer jumps than required when
its turn comes. Only sites of the list have jumped, so the arrivals come from these. -/
def FreeLegal (t : Site d → ℕ) (e : DirSt d) (b : Site d → ℕ → Fin (B + 1))
    (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (hk : k < l.length), (l.take k).count l[k]
    < needed (b l[k]) (t l[k] + deliver l.toFinset e (fun y => (l.take k).count y) l[k])

/-- The killing box `Q_⌈J R⌉(0)`, with `R = n^(1/d)`. -/
noncomputable def killBox (d J n : ℕ) : Finset (Site d) := centred 0 ⌈(J : ℝ) * scale d n⌉₊

/-- The jump counts of `n` particles at the origin, killed outside the box. -/
noncomputable def boxJumps (J n : ℕ) (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) : Site d → ℕ∞ :=
  jumps (killBox d J n) (source d n) ω.1 ω.2

/-- The same counts as real numbers; an infinite count, which has probability zero, gives `0`. -/
noncomputable def boxMade (J n : ℕ) (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) (x : Site d) : ℝ :=
  madeJumps (killBox d J n) (source d n) ω x

/-- The terminal heights in the box, and `0` outside. -/
noncomputable def boxEta (J n : ℕ) (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) (x : Site d) : ℝ :=
  if x ∈ killBox d J n then ((terminal (killBox d J n) (source d n) ω x : ℕ) : ℝ) else 0

/-- `S_R(x) = n R^(-2) G_V(0, x)` for the killing box `V`; `0` outside. -/
noncomputable def greenS (d J n : ℕ) (x : Site d) : ℝ :=
  (n : ℝ) / scale d n ^ 2 * greenAt d (killBox d J n) 0 x

/-- The rescaled jump counts `R^(-2) U_V(⌊R x⌋)`. -/
noncomputable def scaledJumps (J n : ℕ) (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) (x : Pt d) : ℝ :=
  boxMade J n ω (cellOf (scale d n) x) / scale d n ^ 2

/-- The potential `L^(-2) G_V f` on the cells of mesh `1/L`. -/
noncomputable def scaledPot (L : ℝ) (V : Finset (Site d)) (f : Site d → ℝ) (x : Pt d) : ℝ :=
  gpot V f (cellOf L x) / L ^ 2

/-- The field `S_R(⌊R x⌋)`. -/
noncomputable def scaledGreen (d J n : ℕ) (x : Pt d) : ℝ := greenS d J n (cellOf (scale d n) x)

/-! ### Modes of convergence (S l.67, 376, 385) -/

/-- The fields `η k`, read on the cells of mesh `1 / L k`, converge weakly to the locally integrable
function `f`: the integrals against continuous functions with compact support converge. -/
def WeakLim (η : ℕ → Site d → ℝ) (L : ℕ → ℝ) (f : Pt d → ℝ) : Prop :=
  LocallyIntegrable f ∧ ∀ φ : Pt d → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun k => ∫ x, η k (cellOf (L k) x) * φ x) atTop (𝓝 (∫ x, f x * φ x))

/-- Convergence in `L¹(ℝ^d)`, locally uniformly off the origin, and in dimension one uniformly on
the whole line. -/
def ConvModes (g : ℕ → Pt d → ℝ) (u : Pt d → ℝ) : Prop :=
  Tendsto (fun k => ∫⁻ x, ENNReal.ofReal |g k x - u x|) atTop (𝓝 0) ∧
  TendstoLocallyUniformlyOn g u atTop {0}ᶜ ∧
  (d = 1 → TendstoUniformly g u atTop)

/-! ### Equations in open cubes (S l.293-297, 369, 385-391) -/

/-- The open cube with the lower corner `a` and the side `ℓ`. -/
def openCube (a : Fin d → ℝ) (ℓ : ℝ) : Set (Pt d) := {x | ∀ i, a i < x i ∧ x i < a i + ℓ}

/-- The cube `Ω = (-J, J)^d`. -/
def bigCube (d J : ℕ) : Set (Pt d) := openCube (fun _ => -(J : ℝ)) (2 * J)

/-- `-ΔW/(2d) = T` in the open set `O`, tested against smooth functions with compact support in `O`;
the right side is given by its values on these functions. -/
def Solves (O : Set (Pt d)) (W : Pt d → ℝ) (T : (Pt d → ℝ) → ℝ) : Prop :=
  ∀ φ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O →
    -(∫ x in O, W x * Laplacian.laplacian φ x) / (2 * d) = T φ

/-- `W` is continuous, vanishes off the open cube and solves `-ΔW/(2d) = f` in it. -/
def CubeSolution (a : Fin d → ℝ) (ℓ : ℝ) (f W : Pt d → ℝ) : Prop :=
  Continuous W ∧ (∀ x ∉ openCube a ℓ, W x = 0) ∧
    Solves (openCube a ℓ) W fun φ => ∫ x in openCube a ℓ, f x * φ x

/-- The cubes `z k + {0, ..., n k - 1}^d`, scaled by `1 / L k` with `L k → ∞`, converge to the cube
with the lower corner `a` and the side `ℓ`. -/
def ScaledCubes (L : ℕ → ℝ) (n : ℕ → ℕ) (z : ℕ → Site d) (a : Fin d → ℝ) (ℓ : ℝ) : Prop :=
  Tendsto L atTop atTop ∧ (∀ i, Tendsto (fun k => (z k i : ℝ) / L k) atTop (𝓝 (a i))) ∧
    Tendsto (fun k => (n k : ℝ) / L k) atTop (𝓝 ℓ)

/-- `S` is a Dirichlet Green function of `-Δ/(2d)` in `Ω` with its pole at the origin: continuous
off the origin, `0` off `Ω`, integrable on `Ω`, and `-ΔS/(2d) = δ_0`, the origin included. -/
def PoleGreen (d J : ℕ) (S : Pt d → ℝ) : Prop :=
  ContinuousOn S {0}ᶜ ∧ (∀ x ∉ bigCube d J, S x = 0) ∧ IntegrableOn S (bigCube d J) ∧
    Solves (bigCube d J) S fun φ => φ 0

/-- `u` is integrable on `Ω`, and `-Δu/(2d) = δ_0 - ρ 1_{u > 0}` in `Ω`, the origin included. -/
def SolvesObstacle (d : ℕ) (ρ : ℝ) (J : ℕ) (u : Pt d → ℝ) : Prop :=
  IntegrableOn u (bigCube d J) ∧
    Solves (bigCube d J) u fun φ => φ 0 - ρ * ∫ x in bigCube d J ∩ {y | 0 < u y}, φ x

/-- The setting of S l.365: `ρ > 0` is the density, fixed by the concentration of the average
height, and the integer `J` is larger than `2 r + 4`. -/
def Setting (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) (J : ℕ) : Prop :=
  0 < ρ ∧ Concentration R d ρ ∧ 2 * radius d ρ + 4 < (J : ℝ)

/-- A sequence of functions is bounded and equicontinuous on `K`, both for large indices only. -/
def AsymEquicont (K : Set (Pt d)) (g : ℕ → Pt d → ℝ) : Prop :=
  (∃ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, |g k x| ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ y ∈ K,
      dist x y < η → |g k x - g k y| < ε

/-! ### Means over small cubes (S l.285-289) -/

/-- The side `⌊L^(1/(2d))⌋` for a real scale `L`; for a whole number it is `Threshold.side`. -/
noncomputable def realSide (d : ℕ) (L : ℝ) : ℕ := ⌊L ^ (1 / (2 * (d : ℝ)))⌋₊

/-- The mean of `η` over the cube of side `m` with the lowest corner `z`. -/
noncomputable def cubeMean (η : Site d → ℝ) (z : Site d) (m : ℕ) : ℝ :=
  (∑ y ∈ shift d z (cube d m), η y) / (m : ℝ) ^ d

/-- On every cube of side `⌊L^(1/(2d))⌋` whose sites have counts `U` of at least `δ L^2`, the mean
of `η` is within `δ` of `ρ`. -/
def LocalDensity (ρ δ L : ℝ) (U η : Site d → ℝ) : Prop :=
  ∀ z : Site d, (∀ y ∈ shift d z (cube d (realSide d L)), δ * L ^ 2 ≤ U y) →
    |cubeMean η z (realSide d L) - ρ| ≤ δ

/-! ### Annuli and their constants (S l.414-420) -/

/-- The sites at Euclidean distance between `a R` and `b R` from the origin, both included, for
`R = n^(1/d)`. -/
def shell (d n : ℕ) (a b : ℝ) : Set (Site d) :=
  {x | a * scale d n ≤ ‖toPt x‖ ∧ ‖toPt x‖ ≤ b * scale d n}

/-- The level `⌈R^(1/8)⌉`. -/
noncomputable def capLevel (d n : ℕ) : ℕ := ⌈scale d n ^ ((1 : ℝ) / 8)⌉₊

end HeightStacks.Shape
