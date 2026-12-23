/-
The steps of the proof of incompressibility.  Definitions and `def ... : Prop` only; `Root.lean`
proves `Incompressibility` from these steps and from statements of `ArwStacks`.  Line numbers are those of
the text of the incompressibility paper.
-/
import Incompressibility.Statements
import ArwStacks.ThermoCut

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

variable {d : ℕ}

/-! ### Events that see a finite set -/

/-- `E` is determined by the sites of `W`. -/
def LocalTo (W : Finset (Site d)) (E : Set (Site d → Bool)) : Prop :=
  ∀ ω ω' : Site d → Bool, (∀ i ∈ W, ω i = ω' i) → (ω ∈ E ↔ ω' ∈ E)

/-! ### The wired law: the walk with stacks, translates, limits -/

/-- The terminal law of the walk on `V` with independent bits is the wired law, and the wired law
obeys the deletion bound (l.359-366, `eq:delete`). -/
def WiredStack : Prop :=
  (∀ (d : ℕ) [NeZero d] (lam : ℝ), 0 < lam → ∀ (V : Finset (Site d)) (E : Set (V → Bool)),
    Th.law d (some (lam / (1 + lam))) V E =
      ENNReal.ofReal (∑ x ∈ Finset.univ.filter (fun x => x ∈ E), wired d lam V x)) ∧
  ∀ (d : ℕ) [NeZero d] (lam : ℝ), 0 < lam → ∀ (U A : Finset (Site d)) (h : A ⊆ U)
    (F : Set (A → Bool)),
    (∑ x ∈ Finset.univ.filter (fun x => Th.res d h x ∈ F), wired d lam U x) ≤
      (1 - walk d A).det / (1 - walk d U).det *
        ∑ y ∈ Finset.univ.filter (fun y => y ∈ F), wired d lam A y

/-- Translates, limits and domination for events that see a finite set (l.378, l.388), and Markov's
inequality for the small cubes (l.388). -/
def LimitFacts : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    (∀ (z : Site d) (V : Finset (Site d)) (E : Set (Site d → Bool)),
      wiredPr lam (ArwDensity.shift d z V) E = wiredPr lam V {ω | (fun i => ω (i - z)) ∈ E}) ∧
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ →
      (∀ (W : Finset (Site d)) (E : Set (Site d → Bool)), LocalTo W E →
        Tendsto (fun V : Finset (Site d) => wiredPr lam V E) atTop (𝓝 (μ.real E)) ∧
        (IsUpperSet E → ∀ V : Finset (Site d), W ⊆ V → wiredPr lam V E ≤ μ.real E) ∧
        (IsLowerSet E → ∀ U V : Finset (Site d), W ⊆ V → V ⊆ U →
          wiredPr lam U E ≤ wiredPr lam V E ∧ μ.real E ≤ wiredPr lam V E)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ L : ℕ, 1 ≤ L →
        μ.real (upperEv d L (dens d μ + δ)) ≤ dens d μ / (dens d μ + δ)

/-! ### Separated blocks (`mono:cor`) -/

/-- On blocks with no edge between them the wired law is the product of the wired laws, and hence
`BlockDomination`. -/
def BlockProduct : Prop :=
  (∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (n : ℕ) (A : Fin n → Finset (Site d)),
    (∀ k l, k ≠ l → ∀ x ∈ A k, ∀ y ∈ A l, x ≠ y ∧ ¬ Adj x y) →
    ∀ G : ((k : Fin n) → (A k → Bool)) → ℝ,
      (∑ y : ↥(Finset.univ.biUnion A) → Bool,
          wired d lam (Finset.univ.biUnion A) y *
            G (fun k a => y ⟨a.1, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, a.2⟩⟩)) =
        ∑ x : (k : Fin n) → (A k → Bool), (∏ k, wired d lam (A k) (x k)) * G x) ∧
  BlockDomination

/-! ### The weak limit (`le:weak`, l.254-260, first part) -/

/-- The density of the cube of side `s` under its own wired law tends to `ρ` in mean. -/
def CubeDensity : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ →
      Tendsto (fun s : ℕ => ∑ x : cube d s → Bool, wired d lam (cube d s) x *
        |(∑ z, bitReal (x z)) / (s : ℝ) ^ d - dens d μ|) atTop (𝓝 0)

/-! ### The sine basis (instead of the compactness argument of l.262) -/

/-- The product sine of frequency `k` on the cube of side `r`. -/
noncomputable def sine (r : ℕ) (k : Fin d → ℕ) (z : cube d r) : ℝ :=
  ∏ i, Real.sin (Real.pi * (k i : ℝ) * (((z : Site d) i : ℝ) + 1) / ((r : ℝ) + 1))

/-- The frequencies `{1, ..., r}^d`. -/
def freqs (d r : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ => Finset.Icc 1 r

/-- The eigenvalue of the walk at `sine r k`. -/
noncomputable def lev (r : ℕ) (k : Fin d → ℕ) : ℝ :=
  (∑ i, Real.cos (Real.pi * (k i : ℝ) / ((r : ℝ) + 1))) / (d : ℝ)

/-- Orthogonality of the sines and Parseval. -/
def SineBasis : Prop :=
  ∀ d r : ℕ,
    (∀ k ∈ freqs d r, ∀ l ∈ freqs d r,
      ∑ z : cube d r, sine r k z * sine r l z = if k = l then (((r : ℝ) + 1) / 2) ^ d else 0) ∧
    ∀ v : cube d r → ℝ,
      ∑ z, v z ^ 2 = (2 / ((r : ℝ) + 1)) ^ d * ∑ k ∈ freqs d r, (∑ z, v z * sine r k z) ^ 2

/-- The sines are eigenvectors of the killed walk, with a spectral gap. -/
def SineEigen : Prop :=
  ∀ d r : ℕ, 1 ≤ d → ∀ k ∈ freqs d r,
    (walk d (cube d r)).mulVec (sine r k) = lev r k • sine r k ∧
    2 * (∑ i, (k i : ℝ) ^ 2) / ((d : ℝ) * ((r : ℝ) + 1) ^ 2) ≤ 1 - lev r k

/-- The mean potential is bounded by the low sine coefficients and a small remainder. -/
def PotBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ r K : ℕ, 1 ≤ r → 1 ≤ K →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ x : cube d r → Bool,
      meanPot d r ρ x ≤
        C * ((∑ k ∈ freqs d (min K r), |modeCoef d r ρ k x|) + 1 / (K : ℝ) ^ 2)

/-! ### The lower tail on one cube (l.389) -/

/-- The lower tail on all large cubes, for the wired law of the cube itself. -/
def CubeLower : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ δ : ℝ, 0 < δ →
      ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
        wiredPr lam (cube d L) {ω | (occ (cube d L) ω : ℝ) ≤ (dens d μ - δ) * (L : ℝ) ^ d} ≤
          Real.exp (-(c * (L : ℝ) ^ d))

/-! ### The upper tail in infinite volume: copies, shells, deletion (l.378-388) -/

/-- The lower corner of the copy number `j` of the cube of side `L` in the cube of side `M`. -/
def place (L M : ℕ) (j : Site d) : Site d := fun i => ((M / 4 : ℕ) : ℤ) + ((L : ℤ) + 3) * j i + 1

/-- The numbers of the copies. -/
def places (d L M : ℕ) : Finset (Site d) := cube d (M / (2 * (L + 3)))

/-- The copy number `j`. -/
def tcube (L M : ℕ) (j : Site d) : Finset (Site d) := ArwDensity.shift d (place L M j) (cube d L)

/-- The sites at `ℓ∞` distance one from the copy. -/
def shell (L M : ℕ) (j : Site d) : Finset (Site d) :=
  ArwDensity.shift d (place L M j - 1) (cube d (L + 2)) \ tcube L M j

/-- The corner of the shell that is deleted first. -/
def corner (L M : ℕ) (j : Site d) : Site d := place L M j - 1

/-- The geometry of the shells (l.379). -/
def ShellFacts : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, ∀ L M : ℕ, 1 ≤ L → ∀ I ⊆ places d L M,
    (∀ j ∈ I, tcube L M j ⊆ cube d M \ I.biUnion (shell L M) ∧ shell L M j ⊆ cube d M ∧
      corner L M j ∈ shell L M j ∧ (shell L M j).card ≤ C * L ^ (d - 1)) ∧
    Set.InjOn (corner L M) (I : Set (Site d)) ∧
    Th.Peel d (cube d M \ I.image (corner L M)) (cube d M \ I.biUnion (shell L M)) ∧
    ∀ j ∈ I, ∀ x ∈ tcube L M j, ∀ y ∈ cube d M \ I.biUnion (shell L M), y ∉ tcube L M j →
      x ≠ y ∧ ¬ Adj x y

/-- Deleting the points `c i` one after the other costs at most `2d` times the distance to what is
already outside (`eq:delete` and `eq:path`, l.359-376). -/
def CornerCost : Prop :=
  ∀ (d : ℕ) [NeZero d] (U : Finset (Site d)) (n : ℕ) (c : Fin n → Site d) (a : Fin n → ℝ),
    Function.Injective c → (∀ i, c i ∈ U) →
    (∀ i, ∃ y : Site d, (y ∉ U ∨ ∃ j < i, c j = y) ∧
      ∑ k, |((c i) k : ℝ) - (y k : ℝ)| ≤ a i) →
    (1 - walk d (U \ Finset.univ.image c)).det / (1 - walk d U).det ≤ ∏ i, 2 * (d : ℝ) * a i

/-- The distances of `n` points of a cube of side `M`, each to the exterior and the earlier ones,
have a small product (l.380-381). -/
def PackBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ (M n : ℕ) (c : Fin n → Site d), 1 ≤ n →
    (∀ i, c i ∈ cube d M) → ∃ a : Fin n → ℝ,
      (∀ i, 0 ≤ a i ∧ ∃ y : Site d, (y ∉ cube d M ∨ ∃ j < i, c j = y) ∧
        ∑ k, |((c i) k : ℝ) - (y k : ℝ)| ≤ a i) ∧
      ∏ i, a i ≤ (C * (M : ℝ) / (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ n

/-- Specified copies all show the event `E` (l.382-385). -/
def ManyDense : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam → ∃ K : ℝ, 0 < K ∧
    ∀ (L M : ℕ) (E : Set (Site d → Bool)), 1 ≤ L → LocalTo (cube d L) E →
      ∀ I ⊆ places d L M, I.Nonempty →
        wiredPr lam (cube d M) {ω | ∀ j ∈ I, (fun i => ω (i + place L M j)) ∈ E} ≤
          (K * (M : ℝ) / (I.card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
            Real.exp (K * (L : ℝ) ^ (d - 1)) * wiredPr lam (cube d L) E) ^ I.card

/-- The upper tail of the infinite-volume law on all large cubes (l.386-388). -/
def UpperLarge : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ δ : ℝ, 0 < δ →
      ∃ c : ℝ, 0 < c ∧ ∃ L1 : ℕ, ∀ L : ℕ, L1 ≤ L →
        μ.real (upperEv d L (dens d μ + δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d))

end ArwIncompressibility
