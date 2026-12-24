/-
The local growth lemma and the compactness step: l.311-349 and the last step of l.358.
Line numbers "l." are those of `paired.tex`. The assemblies `tallSmall_of`, `growFromStat_of`, `noSpike_of` take the single
statements to `GrowFromStat` and `NoSpike`, which `Density/Statements.lean` needs.

The argument is cut into: probability statements (each test of l.323-340 fails with probability
exponentially small in the scale), a diagonal choice (l.323), a deterministic limit along
realizations which pass the tests (l.342-346) and a statement on functions of one variable
(l.346-348).

`toNat` sends an infinite odometer to `0`: every statement below which reads an odometer with
`toNat` has it bounded or finite as a premise, or through `Seq`, whose windows are bounded.
-/
import PairedD1.Density.Statements

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

/-! ### Sites, direction errors and the Green function of an interval (l.311-328) -/

/-- The site `k` of `ℤ`. -/
def pt (k : ℤ) : Site 1 := fun _ => k

/-- `[a, b] ∩ ℤ`. -/
def lineIcc (a b : ℤ) : Finset (Site 1) := (Finset.Icc a b).image pt

/-- `E_{y,+1}(l)` (l.316): the number of arrows to the right among the first `l` jumps from `y`,
minus `l / 2`.  `E_{y,-1}(l) = -E_{y,+1}(l)`. -/
noncomputable def dirErr (ω : SStacks 1) (y : ℤ) (l : ℕ) : ℝ :=
  (((Finset.range l).filter fun j => (ω.2 (pt y) j).2 = true).card : ℝ) - (l : ℝ) / 2

/-- `max_{0 ≤ l ≤ n} |E_{y,e}(l)|` (l.325). -/
noncomputable def maxErr (ω : SStacks 1) (y : ℤ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun l => |dirErr ω y l|

/-- The Green function of the walk on `[a, b] ∩ ℤ`, killed outside (l.325, `G_U(x, z)`). -/
noncomputable def greenI (a b x z : ℤ) : ℝ :=
  if x ∈ Finset.Icc a b ∧ z ∈ Finset.Icc a b then
    2 * ((min x z - a + 1 : ℤ) : ℝ) * ((b - max x z + 1 : ℤ) : ℝ) / ((b - a + 2 : ℤ) : ℝ)
  else 0

/-- Failure probability at most `C e^{-cR}` for all `R ≥ 1`. -/
def ExpSmall (P : Measure (SStacks 1)) (B : ℕ → Set (SStacks 1)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → P (B R) ≤ ENNReal.ofReal (C * Real.exp (-(c * R)))

/-! ### Local pieces (l.311, l.339) -/

/-- A window `[lo, hi]`, the particles which enter it at its two ends, and the interval
`[qlo, qlo + qlen)` on which two particles are added (`qlen = 0`: none). -/
structure Win where
  lo : ℤ
  hi : ℤ
  inL : ℕ
  inR : ℕ
  qlo : ℤ
  qlen : ℕ

/-- The sites of the window. -/
def Win.sites (w : Win) : Finset (Site 1) := lineIcc w.lo w.hi

/-- The inputs `ν₀ + q +` entering particles, and the directions. -/
noncomputable def Win.data (w : Win) (ω : SStacks 1) : SStacks 1 :=
  (fun v => (addTwo (lineIcc w.qlo (w.qlo + w.qlen - 1)) ω).1 v
      + (if v = pt w.lo then w.inL else 0) + (if v = pt w.hi then w.inR else 0), ω.2)

/-- The odometer of the piece.  It is read as a natural number; every statement below which uses
it has it finite. -/
noncomputable def Win.odo (w : Win) (ω : SStacks 1) (k : ℤ) : ℕ :=
  (sOdoV 1 w.sites (w.data ω) (pt k)).toNat

/-- The stable configuration of the piece. -/
noncomputable def Win.occ (w : Win) (ω : SStacks 1) (k : ℤ) : ℕ :=
  etaOn ↑w.sites (w.data ω) (pt k)

/-- The odometer of the piece is at most `h`. -/
def Win.Bounded (w : Win) (ω : SStacks 1) (h : ℕ) : Prop :=
  ∀ v, sOdoV 1 w.sites (w.data ω) v ≤ (h : ℕ∞)

/-- An admissible window inside `[-L, L]` containing `0`: particles enter only at an end which is
an end of `[-L, L]`, at most `h` of them, and the added interval lies in the window (l.339). -/
def Win.Ok (w : Win) (L : ℤ) (h : ℕ) : Prop :=
  -L ≤ w.lo ∧ w.lo ≤ 0 ∧ 0 ≤ w.hi ∧ w.hi ≤ L ∧ w.inL ≤ h ∧ w.inR ≤ h ∧
    (-L < w.lo → w.inL = 0) ∧ (w.hi < L → w.inR = 0) ∧
    (w.qlen ≠ 0 → w.lo ≤ w.qlo ∧ w.qlo + w.qlen ≤ w.hi + 1)

/-- The radius `A R - 1` of the windows.  Particles entering from `± A R` are at most `M R²`. -/
def radius (A R : ℕ) : ℤ := (A : ℤ) * R - 1

/-- `B_R` in case (1) (l.319): no particles added. -/
def Tall1 (A M R : ℕ) : Set (SStacks 1) :=
  {ω | ∃ w : Win, w.Ok (radius A R) (M * R ^ 2) ∧ w.Bounded ω (M * R ^ 2) ∧
    ((R ^ 2 : ℕ) : ℕ∞) ≤ sOdoV 1 w.sites (w.data ω) (pt 0) ∧ w.qlen = 0}

/-- `B_R` in case (2) (l.319): the window is all of `[-L, L]`. -/
def Tall2 (A M R : ℕ) : Set (SStacks 1) :=
  {ω | ∃ w : Win, w.Ok (radius A R) (M * R ^ 2) ∧ w.Bounded ω (M * R ^ 2) ∧
    ((R ^ 2 : ℕ) : ℕ∞) ≤ sOdoV 1 w.sites (w.data ω) (pt 0) ∧
    w.lo = -radius A R ∧ w.hi = radius A R}

/-! ### From the pieces of `Density/Statements.lean` to windows (l.311) -/

/-- Almost surely an interval either has a finite odometer everywhere or nowhere (l.268 and l.311,
"V = ℤ when counts are locally finite").  Needed because `OdoRestrict` asks finiteness at all
sites and `growLow` bounds the odometer on `B_{AR}` only. -/
def Dichotomy : Prop :=
  ArwSOdo.SOdoFacts 1 → OdoBasic →
    ∀ᵐ a ∂arrowMeasure 1, ∀ V : Set (Site 1), IsInterval V → ∀ (ν : Site 1 → ℕ) (x y : Site 1),
      x ∈ V → y ∈ V → odoOn V (ν, a) x = ⊤ → odoOn V (ν, a) y = ⊤

/-- A tall piece of any interval gives a tall window (l.311: restriction, with the particles which
jump in from `± A R`). -/
def WindowCover : Prop :=
  ArwSOdo.SOdoFacts 1 → OdoBasic → OdoRestrict → Dichotomy →
    ∀ (r : ℝ≥0) (A M R : ℕ), 1 ≤ A → 1 ≤ M → 1 ≤ R →
      pileLaw r (growLow A M R) ≤ pileLaw r (Tall1 A M R) ∧
      pileLaw r (growHigh A M R) ≤ pileLaw r (Tall2 A M R)

/-! ### Balance (l.312-316, eq:sbal) -/

/-- On a window with finite odometer: at most one particle per site and `L u = ν - η + Div E`. -/
def WinBalance : Prop :=
  ArwSOdo.SOdoFacts 1 → OdoBasic → ∀ (w : Win) (ω : SStacks 1),
    (∀ v, sOdoV 1 w.sites (w.data ω) v ≠ ⊤) →
    ∀ k : ℤ, w.lo ≤ k → k ≤ w.hi →
      w.occ ω k ≤ 1 ∧
        (w.odo ω k : ℝ) - ((w.odo ω (k - 1) : ℝ) + (w.odo ω (k + 1) : ℝ)) / 2
          = ((w.data ω).1 (pt k) : ℝ) - (w.occ ω k : ℝ)
            + (dirErr ω (k - 1) (w.odo ω (k - 1)) - dirErr ω (k + 1) (w.odo ω (k + 1)))

/-! ### The tests (l.323-340) -/

/-- Test of Step 1 (l.325): `∑_{y ∈ B_{AR}} F_y² ≤ K R`. -/
def SquaresOK (K : ℝ) (A M R : ℕ) (ω : SStacks 1) : Prop :=
  ∑ y ∈ Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R), maxErr ω y (M * R ^ 2) ^ 2 ≤ K * (R : ℝ) ^ 3

/-- l.325. -/
def SquaresProb : Prop :=
  ∀ (p : ℝ≥0) (A M : ℕ), 1 ≤ A → 1 ≤ M →
    ∃ K : ℝ, 0 < K ∧ ExpSmall (pileLaw p) fun R => {ω | ¬ SquaresOK K A M R ω}

/-- Test of Step 2 (l.329): the potential of `ν₀ - p` on `B_{AR}` is at most `ε R²`. -/
def PotOK (p : ℝ≥0) (ε : ℝ) (A R : ℕ) (ω : SStacks 1) : Prop :=
  ∀ x : ℤ,
    |∑ z ∈ Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R),
        greenI (-((A : ℤ) * R)) ((A : ℤ) * R) x z * ((ω.1 (pt z) : ℝ) - (p : ℝ))|
      ≤ ε * (R : ℝ) ^ 2

/-- l.329. -/
def PotProb : Prop :=
  ∀ (p : ℝ≥0) (A : ℕ), 1 ≤ A → ∀ ε : ℝ, 0 < ε →
    ExpSmall (pileLaw p) fun R => {ω | ¬ PotOK p ε A R ω}

/-- The test functions of Step 3. -/
def TestFn (A : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioo (-(A : ℝ)) A

/-- A countable family of test functions, dense in `C¹` with the supports under control
(l.330). -/
def DenseIn (A : ℕ) (Φ : ℕ → ℝ → ℝ) : Prop :=
  (∀ i, TestFn A (Φ i)) ∧
    ∀ f : ℝ → ℝ, TestFn A f → ∀ c d : ℝ, tsupport f ⊆ Set.Ioo c d → ∀ ε : ℝ, 0 < ε →
      ∃ i, tsupport (Φ i) ⊆ Set.Ioo c d ∧
        ∀ x, |Φ i x - f x| ≤ ε ∧ |deriv (Φ i) x - deriv f x| ≤ ε

/-- l.330. -/
def DenseTests : Prop := ∀ A : ℕ, 1 ≤ A → ∃ Φ : ℕ → ℝ → ℝ, DenseIn A Φ

/-- The step levels of l.330: blocks of length `R / N`, level `c_j R² / N` on block `j`,
cut at `M R²`. -/
def stepLevel (A M N : ℕ) (c : List ℕ) (R : ℕ) (y : ℤ) : ℕ :=
  min (M * R ^ 2) (c.getD (((y + (A : ℤ) * R) * N / R).toNat) 0 * R ^ 2 / N)

/-- First test of Step 3 (l.331-333). -/
def WeakDirOK (f : ℝ → ℝ) (A M N : ℕ) (c : List ℕ) (ε : ℝ) (R : ℕ) (ω : SStacks 1) : Prop :=
  |∑ y ∈ Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R),
      dirErr ω y (stepLevel A M N c R y) * (f (((y : ℝ) + 1) / R) - f (((y : ℝ) - 1) / R))|
    ≤ ε * R

/-- l.331-334. -/
def WeakDirProb : Prop :=
  ∀ (p : ℝ≥0) (A M : ℕ), 1 ≤ A → 1 ≤ M → ∀ f : ℝ → ℝ, TestFn A f →
    ∀ (N : ℕ) (c : List ℕ) (ε : ℝ), 1 ≤ N → 0 < ε →
      ExpSmall (pileLaw p) fun R => {ω | ¬ WeakDirOK f A M N c ε R ω}

/-- `max_{l ≤ n, |l - l₀| ≤ d} |E_y(l) - E_y(l₀)|` (l.336). -/
noncomputable def oscErr (ω : SStacks 1) (y : ℤ) (n l0 : ℕ) (d : ℝ) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun l =>
    if |(l : ℝ) - (l0 : ℝ)| ≤ d then |dirErr ω y l - dirErr ω y l0| else 0

/-- Second test of Step 3 (l.335-337). -/
def OscOK (K h : ℝ) (A M N : ℕ) (c : List ℕ) (R : ℕ) (ω : SStacks 1) : Prop :=
  ∑ y ∈ Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R),
      oscErr ω y (M * R ^ 2) (stepLevel A M N c R y) (h * (R : ℝ) ^ 2)
    ≤ K * Real.sqrt h * (R : ℝ) ^ 2

/-- l.335-338.  `K` does not depend on the levels or on `h`. -/
def OscProb : Prop :=
  ∀ (p : ℝ≥0) (A M : ℕ), 1 ≤ A → 1 ≤ M → ∃ K : ℝ, 0 < K ∧
    ∀ (N : ℕ) (c : List ℕ) (h : ℝ), 1 ≤ N → 0 < h → h ≤ 1 →
      ExpSmall (pileLaw p) fun R => {ω | ¬ OscOK K h A M N c R ω}

/-- Test of Step 4 (l.339), for blocks of length `⌊R / (k+1)⌋` in `B_{AR}`: every stabilization of
a block with admissible inputs whose odometer is at least `b R²` has density within `γ` of
`ρ`. -/
def BlockOK (ρ b γ : ℝ) (k A M R : ℕ) (ω : SStacks 1) : Prop :=
  1 ≤ R / (k + 1) →
    ∀ w : Win, -((A : ℤ) * R) ≤ w.lo → w.hi ≤ (A : ℤ) * R →
      w.hi - w.lo + 1 = ((R / (k + 1) : ℕ) : ℤ) → w.inL ≤ M * R ^ 2 → w.inR ≤ M * R ^ 2 →
      w.Bounded ω (M * R ^ 2) →
      (∀ j ∈ Finset.Icc w.lo w.hi, b * (R : ℝ) ^ 2 ≤ (w.odo ω j : ℝ)) →
      |(∑ j ∈ Finset.Icc w.lo w.hi, (w.occ ω j : ℝ)) / ((R / (k + 1) : ℕ) : ℝ) - ρ| ≤ γ

/-- l.339: from `HighOdometer` (p:high) and the concentration of the stationary law. -/
def BlockProb : Prop :=
  ArwSOdo.SOdoFacts 1 → OdoShift → HighOdometer →
    ∀ ρ : ℝ, Concentrates 1 (fun _ => parityBits) ρ → ∀ (p : ℝ≥0) (A M : ℕ), 1 ≤ A → 1 ≤ M →
      ∀ b γ : ℝ, 0 < b → 0 < γ → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
        ExpSmall (pileLaw p) fun R => {ω | ¬ BlockOK ρ b γ k A M R ω}

/-- l.323: if the events `B R` obey no exponential bound, there are realizations of
`B (R j)`, `R j → ∞`, which eventually pass each of countably many tests. -/
def Diagonal : Prop :=
  ∀ (P : Measure (SStacks 1)) [IsProbabilityMeasure P] (B : ℕ → Set (SStacks 1))
    (ι : Type) [Countable ι] (G : ι → ℕ → Set (SStacks 1)),
    ¬ ExpSmall P B → (∀ i, ExpSmall P fun R => (G i R)ᶜ) →
    ∃ (R : ℕ → ℕ) (ω : ℕ → SStacks 1), (∀ j, 1 ≤ R j) ∧ Tendsto R atTop atTop ∧
      (∀ j, ω j ∈ B (R j)) ∧ ∀ i, ∀ᶠ j in atTop, ω j ∈ G i (R j)

/-! ### The limit along good realizations (l.342-346) -/

/-- A sequence of admissible bounded windows at scales `R j → ∞`.  No lower bound on the odometer
is part of it. -/
structure Seq (A M : ℕ) where
  R : ℕ → ℕ
  ω : ℕ → SStacks 1
  w : ℕ → Win
  R_pos : ∀ j, 1 ≤ R j
  R_top : Tendsto R atTop atTop
  ok : ∀ j, (w j).Ok (radius A (R j)) (M * R j ^ 2)
  bdd : ∀ j, (w j).Bounded (ω j) (M * R j ^ 2)

/-- The odometer of the `j`-th window. -/
noncomputable def Seq.u {A M : ℕ} (s : Seq A M) (j : ℕ) (k : ℤ) : ℕ := (s.w j).odo (s.ω j) k

/-- The modulus of continuity at scale `R`, away from `± A R` (l.342).  The odometer is `0` off
the window, so this includes its smallness near the ends of `V`. -/
def EquiCont {A M : ℕ} (s : Seq A M) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ y z : ℤ,
    |(y : ℝ)| ≤ ((A : ℝ) - κ) * s.R j → |(z : ℝ)| ≤ ((A : ℝ) - κ) * s.R j →
    |(y : ℝ) - z| ≤ δ * s.R j → |(s.u j y : ℝ) - s.u j z| ≤ η * (s.R j : ℝ) ^ 2

/-- l.342. -/
def Modulus : Prop :=
  WinBalance → ArwSOdo.SOdoFacts 1 → OdoBasic →
    ∀ (p : ℝ≥0) (A M : ℕ), 1 ≤ A → 1 ≤ M → ∀ (K : ℝ) (s : Seq A M),
      (∀ᶠ j in atTop, SquaresOK K A M (s.R j) (s.ω j)) →
      (∀ n : ℕ, ∀ᶠ j in atTop, PotOK p (1 / (n + 1)) A (s.R j) (s.ω j)) →
      EquiCont s

/-- `q_*` (l.344). -/
noncomputable def qstar (qa qb x : ℝ) : ℝ := if x ∈ Set.Icc qa qb then 2 else 0

/-- A limit of the rescaled windows: a subsequence `φ`, the limit `U` of the odometer, the limiting
occupation density `h`, the limit `(a, b)` of the windows and `[qa, qb]` of the added interval. -/
structure Lim where
  φ : ℕ → ℕ
  U : ℝ → ℝ
  h : ℝ → ℝ
  a : ℝ
  b : ℝ
  qa : ℝ
  qb : ℝ

/-- What a limit satisfies (l.344). -/
structure IsLim {A M : ℕ} (s : Seq A M) (l : Lim) : Prop where
  mono : StrictMono l.φ
  cont : ContinuousOn l.U (Set.Ioo (-(A : ℝ)) A)
  bounds : ∀ x ∈ Set.Ioo (-(A : ℝ)) A, 0 ≤ l.U x ∧ l.U x ≤ M
  ends : -(A : ℝ) ≤ l.a ∧ l.a ≤ 0 ∧ 0 ≤ l.b ∧ l.b ≤ A
  pos : ∀ x ∈ Set.Ioo (-(A : ℝ)) A, 0 < l.U x → x ∈ Set.Ioo l.a l.b
  meas : Measurable l.h
  dens : ∀ x, 0 ≤ l.h x ∧ l.h x ≤ 1
  unif : ∀ κ : ℝ, 0 < κ → ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    ∀ x ∈ Set.Icc (-((A : ℝ) - κ)) ((A : ℝ) - κ),
      |(s.u (l.φ j) ⌊(s.R (l.φ j) : ℝ) * x⌋ : ℝ) / (s.R (l.φ j) : ℝ) ^ 2 - l.U x| ≤ η
  lo_lim : Tendsto (fun j => ((s.w (l.φ j)).lo : ℝ) / s.R (l.φ j)) atTop (𝓝 l.a)
  hi_lim : Tendsto (fun j => ((s.w (l.φ j)).hi : ℝ) / s.R (l.φ j)) atTop (𝓝 l.b)
  occ_lim : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun j => (∑ k ∈ Finset.Icc (s.w (l.φ j)).lo (s.w (l.φ j)).hi,
        ((s.w (l.φ j)).occ (s.ω (l.φ j)) k : ℝ) * f ((k : ℝ) / s.R (l.φ j))) / s.R (l.φ j))
      atTop (𝓝 (∫ x in Set.Ioo l.a l.b, l.h x * f x))
  q_lim : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun j => (∑ k ∈ Finset.Ico (s.w (l.φ j)).qlo
          ((s.w (l.φ j)).qlo + (s.w (l.φ j)).qlen),
        2 * f ((k : ℝ) / s.R (l.φ j))) / s.R (l.φ j))
      atTop (𝓝 (∫ x, qstar l.qa l.qb x * f x))
  q_none : (∀ j, (s.w j).qlen = 0) → l.qa = l.qb

/-- Compactness (l.342-344). -/
def Extract : Prop :=
  WinBalance → ArwSOdo.SOdoFacts 1 → OdoBasic → ∀ (A M : ℕ), 1 ≤ A → 1 ≤ M →
    ∀ s : Seq A M, EquiCont s → ∃ l : Lim, IsLim s l

/-- The occupation density where `U > 0` (l.344). -/
def LimDensity : Prop :=
  ArwSOdo.SOdoFacts 1 → OdoBasic → OdoRestrict →
    ∀ (ρ : ℝ) (A M : ℕ), 1 ≤ A → 1 ≤ M → ∀ (s : Seq A M) (l : Lim), IsLim s l →
      (∀ i n : ℕ, ∀ᶠ k in atTop, ∀ᶠ j in atTop,
        BlockOK ρ (1 / (i + 1)) (1 / (n + 1)) k A M (s.R j) (s.ω j)) →
      ∀ᵐ x ∂volume.restrict (Set.Ioo (-(A : ℝ)) A), 0 < l.U x → l.h x = ρ

/-- `-½ U'' = g` on `(a, b)`, against `C²` functions of compact support. -/
def WeakEq (a b : ℝ) (U g : ℝ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ Set.Ioo a b →
    -(1 / 2) * ∫ x, U x * deriv (deriv f) x = ∫ x, g x * f x

/-- l.344. -/
def LimEquation : Prop :=
  WinBalance → ArwSOdo.SOdoFacts 1 → OdoBasic →
    ∀ (p : ℝ≥0) (A M : ℕ), 1 ≤ A → 1 ≤ M → ∀ (K K' : ℝ) (Φ : ℕ → ℝ → ℝ), DenseIn A Φ →
      ∀ (s : Seq A M) (l : Lim), IsLim s l →
      (∀ᶠ j in atTop, SquaresOK K A M (s.R j) (s.ω j)) →
      (∀ n : ℕ, ∀ᶠ j in atTop, PotOK p (1 / (n + 1)) A (s.R j) (s.ω j)) →
      (∀ (i N : ℕ) (c : List ℕ) (n : ℕ), 1 ≤ N → ∀ᶠ j in atTop,
        WeakDirOK (Φ i) A M N c (1 / (n + 1)) (s.R j) (s.ω j)) →
      (∀ (N : ℕ) (c : List ℕ) (n : ℕ), 1 ≤ N → ∀ᶠ j in atTop,
        OscOK K' (1 / (n + 1)) A M N c (s.R j) (s.ω j)) →
      WeakEq l.a l.b l.U fun x => (p : ℝ) + qstar l.qa l.qb x - l.h x

/-! ### Functions of one variable (l.344-348) -/

/-- l.344: where a nonnegative solution vanishes, the right side vanishes a.e. -/
def ZeroSet : Prop :=
  ∀ (a b K : ℝ) (U g : ℝ → ℝ), ContinuousOn U (Set.Ioo a b) → (∀ x ∈ Set.Ioo a b, 0 ≤ U x) →
    Measurable g → (∀ x, |g x| ≤ K) → WeakEq a b U g →
    ∀ᵐ x ∂volume.restrict (Set.Ioo a b), U x = 0 → g x = 0

/-- l.348: the two contradictions, for `A` large. -/
def Contra : Prop :=
  ∀ p ρ : ℝ, p ≠ ρ → ∀ M : ℕ, 1 ≤ M → ∃ A : ℕ, 1 ≤ A ∧
    ∀ (U : ℝ → ℝ) (a b qa qb : ℝ), ContinuousOn U (Set.Ioo (-(A : ℝ)) A) →
      (∀ x ∈ Set.Ioo (-(A : ℝ)) A, 0 ≤ U x ∧ U x ≤ M) → 1 ≤ U 0 →
      -(A : ℝ) ≤ a → a ≤ 0 → 0 ≤ b → b ≤ A →
      (∀ x ∈ Set.Ioo (-(A : ℝ)) A, 0 < U x → x ∈ Set.Ioo a b) →
      WeakEq a b U (fun x => if 0 < U x then p + qstar qa qb x - ρ else 0) →
      (p < ρ ∧ qa = qb) ∨ (ρ < p ∧ a = -(A : ℝ) ∧ b = A) → False

/-! ### Assembly: the two bounds for windows -/

/-- The two bounds of `l:grow` for the windows. -/
def TallSmall (ρ : ℝ) : Prop :=
  ∀ p : ℝ≥0, (p : ℝ) ≠ ρ → ∀ M : ℕ, 1 ≤ M → ∃ A : ℕ, 1 ≤ A ∧
    (((p : ℝ) < ρ → ExpSmall (pileLaw p) (Tall1 A M)) ∧
      (ρ < (p : ℝ) → ExpSmall (pileLaw p) (Tall2 A M)))

lemma expSmall_empty (P : Measure (SStacks 1)) : ExpSmall P fun _ => ∅ :=
  ⟨1, one_pos, 0, fun R _ => by simp⟩

lemma measurable_qstar (qa qb : ℝ) : Measurable (qstar qa qb) :=
  Measurable.ite measurableSet_Icc measurable_const measurable_const

/-- The proof of l:grow (l.323-348) for windows. -/
theorem tallSmall_of (hF : ArwSOdo.SOdoFacts 1) (hO : OdoBasic) (hH : HighOdometer)
    (hS : OdoShift) (hRe : OdoRestrict) (hBal : WinBalance) (hSq : SquaresProb) (hPot : PotProb) (hDense : DenseTests)
    (hWD : WeakDirProb) (hOsc : OscProb) (hBl : BlockProb) (hDiag : Diagonal) (hMod : Modulus)
    (hExt : Extract) (hDen : LimDensity) (hEq : LimEquation) (hZ : ZeroSet) (hC : Contra)
    (ρ : ℝ) (hρ : Concentrates 1 (fun _ => parityBits) ρ) : TallSmall ρ := by
  intro p hp M hM
  obtain ⟨A, hA, hcontra⟩ := hC p ρ hp M hM
  have key : ∀ (B : ℕ → Set (SStacks 1)) (Q : ℕ → Win → Prop),
      (∀ R ω, ω ∈ B R → ∃ w : Win, w.Ok (radius A R) (M * R ^ 2) ∧ w.Bounded ω (M * R ^ 2) ∧
        ((R ^ 2 : ℕ) : ℕ∞) ≤ sOdoV 1 w.sites (w.data ω) (pt 0) ∧ Q R w) →
      (∀ (s : Seq A M) (l : Lim), IsLim s l → (∀ j, Q (s.R j) (s.w j)) →
        ((p : ℝ) < ρ ∧ l.qa = l.qb) ∨ (ρ < (p : ℝ) ∧ l.a = -(A : ℝ) ∧ l.b = A)) →
      ExpSmall (pileLaw p) B := by
    intro B Q hmem hQ
    by_contra hne
    obtain ⟨K, _, hK⟩ := hSq p A M hA hM
    obtain ⟨Φ, hΦ⟩ := hDense A hA
    obtain ⟨K', _, hK'⟩ := hOsc p A M hA hM
    have hk : ∀ i n : ℕ, ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ExpSmall (pileLaw p) fun R =>
        {ω | ¬ BlockOK ρ (1 / (i + 1)) (1 / (n + 1)) k A M R ω} := fun i n =>
      hBl hF hS hH ρ hρ p A M hA hM _ _ (by positivity) (by positivity)
    choose k0 hk0 using hk
    let G : Unit ⊕ ℕ ⊕ (ℕ × ℕ × List ℕ × ℕ) ⊕ (ℕ × List ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) →
        ℕ → Set (SStacks 1) := fun t R =>
      match t with
      | .inl _ => {ω | SquaresOK K A M R ω}
      | .inr (.inl n) => {ω | PotOK p (1 / (n + 1)) A R ω}
      | .inr (.inr (.inl (i, N, c, n))) => {ω | WeakDirOK (Φ i) A M (N + 1) c (1 / (n + 1)) R ω}
      | .inr (.inr (.inr (.inl (N, c, n)))) => {ω | OscOK K' (1 / (n + 1)) A M (N + 1) c R ω}
      | .inr (.inr (.inr (.inr (i, n, k)))) =>
          if k0 i n ≤ k then {ω | BlockOK ρ (1 / (i + 1)) (1 / (n + 1)) k A M R ω} else Set.univ
    have hG : ∀ t, ExpSmall (pileLaw p) fun R => (G t R)ᶜ := by
      rintro (_ | n | ⟨i, N, c, n⟩ | ⟨N, c, n⟩ | ⟨i, n, k⟩)
      · exact hK
      · exact hPot p A hA _ (by positivity)
      · exact hWD p A M hA hM _ (hΦ.1 i) (N + 1) c _ (by omega) (by positivity)
      · refine hK' (N + 1) c _ (by omega) (by positivity) ?_
        rw [div_le_one (by positivity)]
        exact le_add_of_nonneg_left (Nat.cast_nonneg n)
      · by_cases h : k0 i n ≤ k
        · simp only [G, ite_eq_left h]
          exact hk0 i n k h
        · simp only [G, ite_eq_right h, Set.compl_univ]
          exact expSmall_empty _
    obtain ⟨R, ω, hR1, hRt, hB, hG'⟩ := hDiag (pileLaw p) B _ G hne hG
    choose w hw using fun j => hmem (R j) (ω j) (hB j)
    let s : Seq A M := ⟨R, ω, w, hR1, hRt, fun j => (hw j).1, fun j => (hw j).2.1⟩
    have hsq : ∀ᶠ j in atTop, SquaresOK K A M (s.R j) (s.ω j) := hG' (.inl ())
    have hpot : ∀ n : ℕ, ∀ᶠ j in atTop, PotOK p (1 / (n + 1)) A (s.R j) (s.ω j) :=
      fun n => hG' (.inr (.inl n))
    have hec : EquiCont s := hMod hBal hF hO p A M hA hM K s hsq hpot
    obtain ⟨l, hl⟩ := hExt hBal hF hO A M hA hM s hec
    have hden := hDen hF hO hRe ρ A M hA hM s l hl fun i n => by
      filter_upwards [eventually_ge_atTop (k0 i n)] with k hk
      have h := hG' (.inr (.inr (.inr (.inr (i, n, k)))))
      simp only [G, ite_eq_left hk] at h
      exact h
    have heq := hEq hBal hF hO p A M hA hM K K' Φ hΦ s l hl hsq hpot
      (fun i N c n hN => by
        obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN
        exact hG' (.inr (.inr (.inl (i, N', c, n)))))
      (fun N c n hN => by
        obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN
        exact hG' (.inr (.inr (.inr (.inl (N', c, n))))))
    have hsub : Set.Ioo l.a l.b ⊆ Set.Ioo (-(A : ℝ)) A := Set.Ioo_subset_Ioo hl.ends.1 hl.ends.2.2.2
    have hz := hZ l.a l.b ((p : ℝ) + 3) l.U (fun x => (p : ℝ) + qstar l.qa l.qb x - l.h x)
      (hl.cont.mono hsub) (fun x hx => (hl.bounds x (hsub hx)).1)
      ((measurable_const.add (measurable_qstar _ _)).sub hl.meas)
      (fun x => by
        have h1 := hl.dens x
        have h2 : 0 ≤ qstar l.qa l.qb x ∧ qstar l.qa l.qb x ≤ 2 := by
          unfold qstar; split <;> norm_num
        have h3 : (0 : ℝ) ≤ p := p.coe_nonneg
        rw [abs_le]
        constructor <;> linarith)
      heq
    have heq' : WeakEq l.a l.b l.U fun x =>
        if 0 < l.U x then (p : ℝ) + qstar l.qa l.qb x - ρ else 0 := by
      intro f hf hfc hfs
      rw [heq f hf hfc hfs]
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hden,
        (ae_restrict_iff' measurableSet_Ioo).1 hz] with x h1 h2
      by_cases hx : x ∈ Set.Ioo l.a l.b
      · by_cases hU : 0 < l.U x
        · simp only [ite_eq_left hU, h1 (hsub hx) hU]
        · have h0 : l.U x = 0 := le_antisymm (not_lt.1 hU) (hl.bounds x (hsub hx)).1
          simp only [ite_eq_right hU, h2 hx h0]
      · have : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hfs h)
        simp only [this, mul_zero]
    have hU0 : 1 ≤ l.U 0 := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      obtain ⟨j, hj⟩ := (hl.unif (1 / 2) (by norm_num) η hη).exists
      have h0 : (0 : ℝ) ∈ Set.Icc (-((A : ℝ) - 1 / 2)) ((A : ℝ) - 1 / 2) := by
        have : (1 : ℝ) ≤ A := by exact_mod_cast hA
        constructor <;> linarith
      have h := hj 0 h0
      rw [mul_zero, Int.floor_zero] at h
      have hu : s.R (l.φ j) ^ 2 ≤ s.u (l.φ j) 0 := by
        have hfin : sOdoV 1 (s.w (l.φ j)).sites ((s.w (l.φ j)).data (s.ω (l.φ j))) (pt 0) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) (s.bdd (l.φ j) (pt 0))
        have := (hw (l.φ j)).2.2.1
        rw [← ENat.natCast_toNat hfin] at this
        exact_mod_cast this
      have hR : (0 : ℝ) < (s.R (l.φ j) : ℝ) ^ 2 := by
        have : (0 : ℝ) < s.R (l.φ j) := by exact_mod_cast s.R_pos (l.φ j)
        positivity
      have h1 : (1 : ℝ) ≤ (s.u (l.φ j) 0 : ℝ) / (s.R (l.φ j) : ℝ) ^ 2 := by
        rw [le_div_iff₀ hR, one_mul]
        exact_mod_cast hu
      have h2 := (abs_le.1 h).2
      linarith
    exact hcontra l.U l.a l.b l.qa l.qb hl.cont hl.bounds hU0 hl.ends.1 hl.ends.2.1 hl.ends.2.2.1
      hl.ends.2.2.2 hl.pos heq' (hQ s l hl fun j => (hw j).2.2.2)
  refine ⟨A, hA, fun hlt => ?_, fun hgt => ?_⟩
  · refine key _ (fun _ w => w.qlen = 0) (fun R ω h => h) fun s l hl hq => ?_
    exact Or.inl ⟨hlt, hl.q_none hq⟩
  · refine key _ (fun R w => w.lo = -radius A R ∧ w.hi = radius A R) (fun R ω h => h)
      fun s l hl hq => Or.inr ⟨hgt, ?_, ?_⟩
    all_goals
      have hR : Tendsto (fun j => (s.R (l.φ j) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (s.R_top.comp hl.mono.tendsto_atTop)
      have h0 : Tendsto (fun j => 1 / (s.R (l.φ j) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hR
      have hne : ∀ j, (s.R (l.φ j) : ℝ) ≠ 0 := fun j => by
        have := s.R_pos (l.φ j)
        positivity
    · refine tendsto_nhds_unique hl.lo_lim ?_
      have : (fun j => ((s.w (l.φ j)).lo : ℝ) / s.R (l.φ j))
          = fun j => -(A : ℝ) + 1 / (s.R (l.φ j) : ℝ) := by
        funext j
        have := hne j
        rw [(hq (l.φ j)).1, radius]
        push_cast
        field_simp
        ring
      rw [this]
      simpa using tendsto_const_nhds.add h0
    · refine tendsto_nhds_unique hl.hi_lim ?_
      have : (fun j => ((s.w (l.φ j)).hi : ℝ) / s.R (l.φ j))
          = fun j => (A : ℝ) - 1 / (s.R (l.φ j) : ℝ) := by
        funext j
        have := hne j
        rw [(hq (l.φ j)).2, radius]
        push_cast
        field_simp
      rw [this]
      simpa using tendsto_const_nhds.sub h0

/-! ### Assembly: `GrowFromStat` -/

/-- The first constant owed to `Density/Statements.lean`. -/
theorem growFromStat_of (hF : ArwSOdo.SOdoFacts 1) (hO : OdoBasic) (hH : HighOdometer)
    (hS : OdoShift) (hRe : OdoRestrict) (hDi : Dichotomy) (hWC : WindowCover)
    (hBal : WinBalance) (hSq : SquaresProb) (hPot : PotProb) (hDense : DenseTests)
    (hWD : WeakDirProb) (hOsc : OscProb) (hBl : BlockProb) (hDiag : Diagonal) (hMod : Modulus)
    (hExt : Extract) (hDen : LimDensity) (hEq : LimEquation) (hZ : ZeroSet) (hC : Contra) :
    GrowFromStat := by
  intro ρ _ hρ r M hM
  have ts := tallSmall_of hF hO hH hS hRe hBal hSq hPot hDense hWD hOsc hBl hDiag hMod hExt hDen hEq
    hZ hC ρ hρ r
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨A, hA, h1, _⟩ := ts (ne_of_lt hr) M hM
    obtain ⟨c, hc, C, hb⟩ := h1 hr
    refine ⟨A, hA, c, max C 1, hc, by positivity, fun R hR => ?_⟩
    refine ((hWC hF hO hRe hDi r A M R hA hM hR).1.trans (hb R hR)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_left _ _
  · obtain ⟨A, hA, _, h2⟩ := ts (ne_of_gt hr) M hM
    obtain ⟨c, hc, C, hb⟩ := h2 hr
    refine ⟨A, hA, c, max C 1, hc, by positivity, fun R hR => ?_⟩
    refine ((hWC hF hO hRe hDi r A M R hA hM hR).2.trans (hb R hR)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_left _ _

/-! ### Assembly: `NoSpike` (l.358, the compactness on `B_{2n}` with killing outside `B_n`) -/

lemma pt_apply (v : Site 1) : pt (v 0) = v := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

lemma pt_injective : Function.Injective pt := fun _ _ h => congrFun h 0

lemma box_eq_lineIcc (n : ℕ) : box 1 n = lineIcc (-(n : ℤ)) n := by
  ext v
  simp only [box, Fintype.mem_piFinset, lineIcc, Finset.mem_image]
  constructor
  · intro h
    exact ⟨v 0, h 0, pt_apply v⟩
  · rintro ⟨k, hk, rfl⟩ i
    exact hk

/-- The second constant owed to `Density/Statements.lean`. -/
theorem noSpike_of (hF : ArwSOdo.SOdoFacts 1) (hO : OdoBasic) (hBal : WinBalance)
    (hSq : SquaresProb) (hPot : PotProb) (hDiag : Diagonal) (hMod : Modulus) : NoSpike := by
  intro r M c hc
  by_contra hne
  push Not at hne
  set M' := max M 1 with hM'
  set E : ℝ → ℕ → Set (SStacks 1) := fun ε n =>
    {ω | (∃ x ∈ box 1 n, c * (n : ℝ) ^ 2 ≤ uB n ω x) ∧
      (∀ x ∈ box 1 n, uB n ω x ≤ (M : ℝ) * (n : ℝ) ^ 2) ∧ avgB n ω ≤ ε} with hE
  set Fin' : ℕ → Set (SStacks 1) := fun n => {ω | ∀ x, sOdoV 1 (box 1 n) ω x ≠ ⊤} with hFin
  have hnull : ∀ n, pileLaw r (Fin' n)ᶜ = 0 := by
    intro n
    have hm : MeasurableSet (Fin' n) := by
      have : Fin' n = ⋂ x, (fun ω => sOdoV 1 (box 1 n) ω x) ⁻¹' {⊤}ᶜ := by
        ext ω; simp [hFin]
      rw [this]
      exact MeasurableSet.iInter fun x => hF.meas _ _ (measurableSet_singleton _).compl
    rw [pileLaw, Measure.measure_prod_null hm.compl]
    refine Filter.Eventually.of_forall fun h => ?_
    exact ae_iff.1 (hF.finite (box 1 n) h)
  have hfreq : ∀ k : ℕ, ∃ δ : ℝ≥0∞, 0 < δ ∧ ∃ᶠ n in atTop, δ < pileLaw r (E (1 / (k + 1)) n) := by
    intro k
    have h := hne (1 / (k + 1)) (by positivity)
    rw [ENNReal.tendsto_nhds_zero] at h
    push Not at h
    exact h
  choose δ hδ hfr using hfreq
  have hlarge : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((k + 1) * Real.exp (-((n : ℝ) / (k + 1)))) ≤ δ k ∧ 1 ≤ n := by
    intro k
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) / (k + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul ((k : ℝ) + 1)
    rw [mul_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at h3
    exact (h3.eventually (ge_mem_nhds (hδ k))).and (eventually_ge_atTop 1)
  obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently fun k =>
    (hfr k).and_eventually (hlarge k)
  set B : ℕ → Set (SStacks 1) := fun R =>
    {ω | ∃ k, φ k = R ∧ ω ∈ E (1 / (k + 1)) R ∧ ω ∈ Fin' R} with hBdef
  have hnot : ¬ ExpSmall (pileLaw r) B := by
    rintro ⟨c0, hc0, C, h⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (max C (1 / c0))
    have hkC : C ≤ (k : ℝ) + 1 := by linarith [le_max_left C (1 / c0)]
    have hkc : 1 / ((k : ℝ) + 1) ≤ c0 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 / c0 < (k : ℝ) + 1 := by linarith [le_max_right C (1 / c0)]
      rw [div_lt_iff₀ hc0] at h1
      linarith
    have h1 := h (φ k) (hφP k).2.2
    have h2 : pileLaw r (E (1 / (k + 1)) (φ k)) ≤ pileLaw r (B (φ k)) := by
      rw [← measure_inter_conull (hnull (φ k))]
      exact measure_mono fun ω hω => ⟨k, rfl, hω.1, hω.2⟩
    have h3 : ENNReal.ofReal (C * Real.exp (-(c0 * φ k)))
        ≤ ENNReal.ofReal ((k + 1) * Real.exp (-((φ k : ℝ) / (k + 1)))) := by
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul hkC (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_nonneg _)
        (by positivity)
      calc (φ k : ℝ) / (k + 1) = 1 / ((k : ℝ) + 1) * φ k := by ring
        _ ≤ c0 * φ k := by gcongr
    exact absurd (((h2.trans h1).trans h3).trans (hφP k).2.1) (not_le.2 (hφP k).1)
  obtain ⟨K, _, hK⟩ := hSq r 2 M' (by norm_num) (le_max_right _ _)
  let G : Unit ⊕ ℕ → ℕ → Set (SStacks 1) := fun t R =>
    match t with
    | .inl _ => {ω | SquaresOK K 2 M' R ω}
    | .inr n => {ω | PotOK r (1 / (n + 1)) 2 R ω}
  have hG : ∀ t, ExpSmall (pileLaw r) fun R => (G t R)ᶜ := by
    rintro (_ | n)
    · exact hK
    · exact hPot r 2 (by norm_num) _ (by positivity)
  obtain ⟨R, ω, hR1, hRt, hB, hG'⟩ := hDiag (pileLaw r) B _ G hnot hG
  choose kk hkk using hB
  let w : ℕ → Win := fun j => ⟨-(R j : ℤ), R j, 0, 0, 0, 0⟩
  have hsites : ∀ j, (w j).sites = box 1 (R j) := fun j => (box_eq_lineIcc (R j)).symm
  have hdata : ∀ j, (w j).data (ω j) = ω j := by
    intro j
    refine Prod.ext (funext fun v => ?_) rfl
    simp [w, Win.data, addTwo, lineIcc]
  have hok : ∀ j, (w j).Ok (radius 2 (R j)) (M' * R j ^ 2) := by
    intro j
    have := hR1 j
    refine ⟨?_, ?_, ?_, ?_, Nat.zero_le _, Nat.zero_le _, fun _ => rfl, fun _ => rfl,
      fun h => absurd rfl h⟩ <;> simp only [w, radius] <;> push_cast <;> omega
  have hbdd : ∀ j, (w j).Bounded (ω j) (M' * R j ^ 2) := by
    intro j v
    rw [hsites, hdata]
    by_cases hv : v ∈ box 1 (R j)
    · have h1 := (hkk j).2.1.2.1 v hv
      have h2 : (sOdoV 1 (box 1 (R j)) (ω j) v).toNat ≤ M' * R j ^ 2 := by
        have h3 : (sOdoV 1 (box 1 (R j)) (ω j) v).toNat ≤ M * R j ^ 2 := by
          unfold uB at h1
          exact_mod_cast h1
        exact h3.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
      rw [← ENat.natCast_toNat ((hkk j).2.2 v)]
      exact_mod_cast h2
    · rw [hF.outside _ _ _ hv]
      exact zero_le
  let s : Seq 2 M' := ⟨R, ω, w, hR1, hRt, hok, hbdd⟩
  have hsq : ∀ᶠ j in atTop, SquaresOK K 2 M' (s.R j) (s.ω j) := hG' (.inl ())
  have hpot : ∀ n : ℕ, ∀ᶠ j in atTop, PotOK r (1 / (n + 1)) 2 (s.R j) (s.ω j) :=
    fun n => hG' (.inr n)
  have hec : EquiCont s :=
    hMod hBal hF hO r 2 M' (by norm_num) (le_max_right _ _) K s hsq hpot
  obtain ⟨d, hd, hmod⟩ := hec (1 / 2) (by norm_num) (c / 2) (by positivity)
  set d' := min d 1 with hd'
  set ε0 := d' * min 1 (c / 2) / 3 with hε0
  have hd'0 : 0 < d' := lt_min hd one_pos
  have hε00 : 0 < ε0 := by
    have : 0 < min 1 (c / 2) := lt_min one_pos (by positivity)
    positivity
  have hkk_top : ∀ N : ℕ, ∀ᶠ j in atTop, N ≤ kk j := by
    intro N
    filter_upwards [hRt.eventually_ge_atTop (φ N)] with j hj
    rw [← (hkk j).1] at hj
    exact hφ.le_iff_le.1 hj
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε00
  obtain ⟨j, hjm, hjN⟩ := (hmod.and (hkk_top N)).exists
  obtain ⟨⟨z, hz, hzc⟩, _, havg⟩ := (hkk j).2.1
  have hsmall : avgB (R j) (ω j) < ε0 := by
    refine havg.trans_lt (lt_of_le_of_lt ?_ hN)
    gcongr
  have hR0 : (0 : ℝ) < R j := by exact_mod_cast hR1 j
  have hz0 : -(R j : ℤ) ≤ z 0 ∧ z 0 ≤ R j := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hz
    exact hz 0
  have hu : ∀ y : ℤ, (s.u j y : ℝ) = uB (R j) (ω j) (pt y) := by
    intro y
    show (((w j).odo (ω j) y : ℕ) : ℝ) = _
    unfold Win.odo uB
    rw [hsites, hdata]
  set t : ℕ := ⌊d' * R j⌋₊ with ht
  have htd : (t : ℝ) ≤ d' * R j := Nat.floor_le (by positivity)
  have htR : t ≤ R j := by
    have : (t : ℝ) ≤ R j := htd.trans (mul_le_of_le_one_left hR0.le (min_le_right _ _))
    exact_mod_cast this
  obtain ⟨T, hTsub, hTcard, hTnear⟩ : ∃ T : Finset ℤ, T ⊆ Finset.Icc (-(R j : ℤ)) (R j) ∧
      T.card = t + 1 ∧ ∀ y ∈ T, |y - z 0| ≤ t := by
    by_cases h0 : z 0 ≤ 0
    · refine ⟨Finset.Icc (z 0) (z 0 + t), Finset.Icc_subset_Icc hz0.1 (by omega), ?_, ?_⟩
      · rw [Int.card_Icc]; omega
      · intro y hy
        rw [Finset.mem_Icc] at hy
        rw [abs_le]; omega
    · refine ⟨Finset.Icc (z 0 - t) (z 0), Finset.Icc_subset_Icc (by omega) hz0.2, ?_, ?_⟩
      · rw [Int.card_Icc]; omega
      · intro y hy
        rw [Finset.mem_Icc] at hy
        rw [abs_le]; omega
  have hpoint : ∀ y ∈ T, min 1 (c / 2) ≤ min 1 (uB (R j) (ω j) (pt y) / (R j : ℝ) ^ 2) := by
    intro y hy
    have hy' := Finset.mem_Icc.1 (hTsub hy)
    have hin : ∀ v : ℤ, -(R j : ℤ) ≤ v → v ≤ R j → |(v : ℝ)| ≤ (((2 : ℕ) : ℝ) - 1 / 2) * s.R j := by
      intro v h1 h2
      have h1' : -(R j : ℝ) ≤ v := by exact_mod_cast h1
      have h2' : (v : ℝ) ≤ R j := by exact_mod_cast h2
      show |(v : ℝ)| ≤ (((2 : ℕ) : ℝ) - 1 / 2) * R j
      rw [abs_le]; push_cast; constructor <;> linarith
    have hnear : |(y : ℝ) - (z 0 : ℝ)| ≤ d * s.R j := by
      have h1 : |(y : ℝ) - (z 0 : ℝ)| ≤ (t : ℝ) := by exact_mod_cast hTnear y hy
      exact h1.trans (htd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR0.le))
    have h := hjm y (z 0) (hin y hy'.1 hy'.2) (hin _ hz0.1 hz0.2) hnear
    rw [hu, hu, pt_apply] at h
    have h' := (abs_le.1 h).1
    have hR2 : (0 : ℝ) < (R j : ℝ) ^ 2 := by positivity
    refine min_le_min le_rfl ?_
    rw [le_div_iff₀ hR2]
    have : (s.R j : ℝ) = R j := rfl
    rw [this] at h'
    nlinarith
  have hbig : ε0 ≤ avgB (R j) (ω j) := by
    have hsum : ((t : ℝ) + 1) * min 1 (c / 2)
        ≤ ∑ x ∈ box 1 (R j), min 1 (uB (R j) (ω j) x / (R j : ℝ) ^ 2) := by
      rw [box_eq_lineIcc, lineIcc, Finset.sum_image fun a _ b _ h => pt_injective h]
      calc ((t : ℝ) + 1) * min 1 (c / 2) = ∑ _y ∈ T, min 1 (c / 2) := by
            rw [Finset.sum_const, hTcard, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ y ∈ T, min 1 (uB (R j) (ω j) (pt y) / (R j : ℝ) ^ 2) := Finset.sum_le_sum hpoint
        _ ≤ ∑ y ∈ Finset.Icc (-(R j : ℤ)) (R j),
              min 1 (uB (R j) (ω j) (pt y) / (R j : ℝ) ^ 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hTsub fun y _ _ => le_min zero_le_one ?_
            unfold uB; positivity
    have h1 : d' * R j ≤ (t : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have h2 : (0 : ℝ) ≤ min 1 (c / 2) := le_min zero_le_one (by positivity)
    have h3 : (1 : ℝ) ≤ R j := by exact_mod_cast hR1 j
    unfold avgB
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hsum
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 h2)
    have h4 : 0 ≤ d' * min 1 (c / 2) * ((R j : ℝ) - 1) :=
      mul_nonneg (mul_nonneg hd'0.le h2) (by linarith)
    rw [hε0]
    nlinarith
  exact absurd (lt_of_le_of_lt hbig hsmall) (lt_irrefl _)

end ArwPaired
