/-
The definitions and eleven of the statements, with Mathlib only; `CloseCountVocabulary.lean` has the
two statements on `CloseCount`. They are those of `OdometerGrowth/Statements.lean`, word for word,
without its intermediate statements. 'Close to a recurrent configuration' is read as `Rec` or
`RecOpen`.

The definitions marked (L) are also those of the public library Random-Abelian-Sandpile, up to
unfolding.
-/
import Mathlib

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped Pointwise ENNReal Classical

namespace OdometerGrowth

/-! ## The lattice -/

/-- The lattice `ℤ^d`. (L) -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

variable {d : ℕ}

/-- The coordinate vector `e_i`. (L) -/
def unit (i : Fin d) : Site d := Pi.single i 1

/-- Nearest neighbours: `y = x + e_i` or `x = y + e_i` for some `i`. (L) -/
def Adj (x y : Site d) : Prop := ∃ i : Fin d, y = x + unit i ∨ x = y + unit i

/-- The external vertex boundary `∂A`. (L) -/
def bdry (A : Set (Site d)) : Set (Site d) := {y | y ∉ A ∧ ∃ x ∈ A, Adj y x}

/-- `A ∪ ∂A`. (L) -/
def dClosure (A : Set (Site d)) : Set (Site d) := A ∪ bdry A

/-- `Δ f(x) = ∑_{y ~ x} (f y - f x)`, on integer functions. (L) -/
def lap (u : Site d → ℤ) (x : Site d) : ℤ :=
  (∑ i : Fin d, (u (x + unit i) + u (x - unit i))) - 2 * d * u x

/-- The same Laplacian on real functions. (L) -/
def lapR (f : Site d → ℝ) (x : Site d) : ℝ :=
  (∑ i : Fin d, (f (x + unit i) + f (x - unit i))) - 2 * d * f x

/-- The closed box `Q_r = {x : |x|_∞ ≤ r}` with a real radius. -/
def boxZ (r : ℝ) : Set (Site d) := {x | ∀ i, |(x i : ℝ)| ≤ r}

/-- The part of `A` at distance at least `t` from the complement of `A`. In Mathlib `dist` on
`Fin d → ℤ` is the distance in the maximum norm, so this is `dist_∞(z, ℤ^d ∖ A) ≥ t`. -/
def deep (A : Set (Site d)) (t : ℝ) : Set (Site d) := {z | z ∈ A ∧ ∀ y, y ∉ A → t ≤ dist z y}

/-- The space `ℝ^d` with Euclidean norm and Lebesgue measure. (L) -/
abbrev Rd (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The embedding of `ℤ^d` into `ℝ^d`. (L) -/
def toE (x : Site d) : Rd d := WithLp.toLp 2 (fun i => (x i : ℝ))

/-- `W_n = nW ∩ ℤ^d`. (L) -/
def discretize (W : Set (Rd d)) (n : ℕ) : Set (Site d) := {x | toE x ∈ (n : ℝ) • W}

/-! ## Toppling -/

/-- The unit mass at `z`. (L) -/
def dirac (z : Site d) : Site d → ℤ := fun x => if x = z then 1 else 0

/-- A toppling function on `A ∪ ∂A`: nonnegative and zero outside. (L) -/
def IsTopplingFn (A : Set (Site d)) (u : Site d → ℤ) : Prop :=
  (∀ x, 0 ≤ u x) ∧ ∀ x ∉ dClosure A, u x = 0

/-- `u` counts the topplings of a finite legal sequence in `A`: each toppling happens at a site
of `A` which holds at least `2d` grains at that moment. (L) -/
def IsLegal (η : Site d → ℤ) (A : Set (Site d)) (u : Site d → ℤ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → Site d), (∀ i, x i ∈ A) ∧
    (∀ i : Fin n,
      2 * (d : ℤ) ≤ lap (fun y => ∑ j ∈ Finset.Iio i, dirac (x j) y) (x i) + η (x i)) ∧
    u = fun y => ∑ i : Fin n, dirac (x i) y

/-- Toppling functions after which `η` is stable in `A`. (L) -/
def stabilizing (η : Site d → ℤ) (A : Set (Site d)) : Set (Site d → ℤ) :=
  {v | IsTopplingFn A v ∧ ∀ x ∈ A, lap v x + η x ≤ 2 * (d : ℤ) - 1}

/-- Those which do not topple `∂A`. (L) -/
def stabilizingSink (η : Site d → ℤ) (A : Set (Site d)) : Set (Site d → ℤ) :=
  {v | v ∈ stabilizing η A ∧ ∀ x ∈ bdry A, v x = 0}

/-- The pointwise infimum of a class of nonnegative integer functions; it is `0` for the empty
class, which `SinkIsCount` and `OpenIsCount` exclude for finite `A`. (L) -/
def pointwiseInf (S : Set (Site d → ℤ)) : Site d → ℤ :=
  fun x => ((sInf {n : ℕ | ∃ u ∈ S, u x = n} : ℕ) : ℤ)

/-- The sink odometer `w_A`: grains which leave `A` are lost. The paper of 2021 calls this the open
boundary. (L, where it is called `openOdometer`) -/
def wSink (η : Site d → ℤ) (A : Set (Site d)) : Site d → ℤ := pointwiseInf (stabilizingSink η A)

/-- The open odometer for the input `η 1_A`: topplings in all of `ℤ^d`; the paper of 2021 calls
this the free boundary. The function `v_n` is `vOpen η (discretize W n)`. (L, where it is called
`freeOdometer`) -/
def vOpen (η : Site d → ℤ) (A : Set (Site d)) : Site d → ℤ :=
  pointwiseInf (stabilizing (A.indicator η) Set.univ)

/-- The result `s_A = η + Δ w_A` of sink stabilization. -/
def sSink (η : Site d → ℤ) (A : Set (Site d)) : Site d → ℤ := fun x => η x + lap (wSink η A) x

/-- The result of open stabilization. -/
def sOpen (η : Site d → ℤ) (A : Set (Site d)) : Site d → ℤ :=
  fun x => A.indicator η x + lap (vOpen η A) x

/-- `w_{Q_n}` has a finite limit at every site. -/
def Stabilizable (η : Site d → ℤ) : Prop :=
  ∀ x, ∃ m : ℤ, ∀ᶠ n : ℕ in atTop, wSink η (boxZ (n : ℝ)) x = m

/-- Dhar's burning test: every nonempty finite `D ⊆ A` contains a site
with at least as many grains as it has neighbours in `D`. -/
def BurnTest (s : Site d → ℤ) (A : Set (Site d)) : Prop :=
  ∀ D : Finset (Site d), D.Nonempty → (∀ y ∈ D, y ∈ A) →
    ∃ x ∈ D, ((D.filter fun y => Adj x y).card : ℤ) ≤ s x

/-- Close to recurrent, with grains lost at the boundary: for every `ε` in `(0, 1)` and all large
`n`, the box of radius `n`, stabilized, passes the burning test on the box of radius `(1 - ε) n`. -/
def Rec (η : Site d → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ᶠ n : ℕ in atTop, BurnTest (sSink η (boxZ (n : ℝ))) (boxZ ((1 - ε) * n))

/-- The same event for the open cut-off boxes. -/
def RecOpen (η : Site d → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ᶠ n : ℕ in atTop, BurnTest (sOpen η (boxZ (n : ℝ))) (boxZ ((1 - ε) * n))

/-! ## The two alternatives -/

/-- Alternative (i), subquadratic growth: `n⁻² sup_x v_n(x) → 0` for every bounded `W` with
null boundary. It is written without a supremum. -/
def Subq (η : Site d → ℤ) : Prop :=
  ∀ W : Set (Rd d), Bornology.IsBounded W → volume (frontier W) = 0 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x, (vOpen η (discretize W n) x : ℝ) ≤ ε * (n : ℝ) ^ 2

/-- Alternative (ii), quadratic growth, with the constant `c`. -/
def Quad (c : ℝ) (η : Site d → ℤ) : Prop :=
  ∀ L ε : ℝ, 0 < L → 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ A : Set (Site d), A ⊆ boxZ (L * n) → ∀ z ∈ deep A (ε * n),
      c * ε ^ 2 * (n : ℝ) ^ 2 ≤ (wSink η A z : ℝ)

/-! ## The random field -/

/-- Configurations of integer heights. (L) -/
abbrev Config (d : ℕ) : Type := Site d → ℤ

/-- `(T_y η)(z) = η (y + z)`. (L) -/
def shift (y : Site d) (η : Config d) : Config d := fun z => η (y + z)

/-- A stationary ergodic field of integer heights with `|η| ≤ M` almost surely. (L, there as the
structure `RandomEnvironment` with two bounds) -/
structure IsErgodicField (P : Measure (Config d)) (M : ℤ) : Prop where
  prob : IsProbabilityMeasure P
  bounded : ∀ x : Site d, ∀ᵐ η ∂P, |η x| ≤ M
  stationary : ∀ y : Site d, MeasurePreserving (shift y) P P
  ergodic : ∀ S : Set (Config d), MeasurableSet S → (∀ y : Site d, shift y ⁻¹' S = S) →
    P S = 0 ∨ P S = 1

/-! ## The main statements -/

/-- Theorem 1: bounded independent identically distributed heights in the plane. The proof does not
use the hypotheses on the mean and on stabilizability. -/
def TheoremOne : Prop :=
  ∀ (P : Measure (Config 2)) (M : ℤ), IsProbabilityMeasure P →
    iIndepFun (fun (x : Site 2) (η : Config 2) => η x) P →
    (∀ x : Site 2, P.map (fun η => η x) = P.map (fun η => η 0)) →
    (∀ᵐ η ∂P, |η 0| ≤ M) →
    2 ≤ ∫ η, (η 0 : ℝ) ∂P → ∫ η, (η 0 : ℝ) ∂P ≤ 3 →
    (∀ᵐ η ∂P, ¬ Stabilizable η) → (∀ᵐ η ∂P, ¬ Rec η) →
    ∀ᵐ η ∂P, Subq η

/-- Under `Subq` the scaled odometer goes to `0` uniformly, for any
convention `ρ` that rounds `n y` to a lattice point. -/
def RoundedLimit : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ η : Config d, Subq η →
    ∀ W : Set (Rd d), Bornology.IsBounded W → volume (frontier W) = 0 →
      ∀ ρ : ℕ → Rd d → Site d,
        TendstoUniformly (fun (n : ℕ) (y : Rd d) =>
          (vOpen η (discretize W n) (ρ n y) : ℝ) / (n : ℝ) ^ 2) (fun _ => 0) atTop

/-- Theorem 2: exactly one of the two alternatives has probability one. -/
def TheoremTwo : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (P : Measure (Config d)) (M : ℤ), IsErgodicField P M →
    Xor (∀ᵐ η ∂P, Subq η) (∃ c : ℝ, 0 < c ∧ ∀ᵐ η ∂P, Quad c η)

/-- The two alternatives exclude each other for every single configuration. -/
def Exclusive : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (η : Config d) (c : ℝ), 0 < c → Quad c η → ¬ Subq η

/-- In case (ii) the interior is recurrent, for either
boundary condition and simultaneously for all sets in a box. -/
def InteriorRecurrent : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (η : Config d) (c : ℝ), 0 < c → Quad c η →
    Rec η ∧ RecOpen η ∧
      ∀ L ε : ℝ, 0 < L → 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ A : Set (Site d), A ⊆ boxZ (L * n) →
        BurnTest (sSink η A) (deep A (ε * n)) ∧ BurnTest (sOpen η A) (deep A (ε * n))

/-- In case (ii) a layer of deterministic thickness `k_n = o(n)` is enough. The same
`k` serves all sets in all boxes `Q_{Ln}` and both boundary conditions. -/
def Trimming : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (P : Measure (Config d)), IsProbabilityMeasure P →
    ∀ c : ℝ, 0 < c → (∀ᵐ η ∂P, Quad c η) →
      ∃ k : ℕ → ℕ, Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 0) ∧
        ∀ᵐ η ∂P, ∀ L : ℝ, 0 < L → ∀ᶠ n : ℕ in atTop, ∀ A : Set (Site d), A ⊆ boxZ (L * n) →
          BurnTest (sSink η A) {z | z ∈ A ∧ ∀ y, y ∉ A → (k n : ℝ) < dist z y} ∧
          BurnTest (sOpen η A) {z | z ∈ A ∧ ∀ y, y ∉ A → (k n : ℝ) < dist z y}

/-- If `Rec` or `RecOpen` fails with positive probability, then the growth is subquadratic, for
every stationary ergodic bounded field. -/
def SubqOfNotRec : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (P : Measure (Config d)) (M : ℤ), IsErgodicField P M →
    (¬ (∀ᵐ η ∂P, Rec η) ∨ ¬ (∀ᵐ η ∂P, RecOpen η)) → ∀ᵐ η ∂P, Subq η

/-- `w_A` is a count of topplings: it is the counts of a finite legal sequence in `A` with a stable
result, and the least stabilizing function. -/
def SinkIsCount : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (η : Config d) (A : Set (Site d)), A.Finite →
    IsLegal η A (wSink η A) ∧ IsLeast (stabilizingSink η A) (wSink η A)

/-- `v` is a count of topplings: it is the counts of a finite legal sequence in `ℤ^d` with a stable
result, and the least stabilizing function. -/
def OpenIsCount : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (η : Config d) (A : Set (Site d)), A.Finite →
    IsLegal (A.indicator η) Set.univ (vOpen η A) ∧
      IsLeast (stabilizing (A.indicator η) Set.univ) (vOpen η A)

/-- Recurrence alone does not decide: the constant height `d` is stable, it
passes the burning test on every set, and it is in case (i). -/
def ConstantHeight : Prop :=
  ∀ (d : ℕ), 2 ≤ d → (d : ℤ) ≤ 2 * d - 1 ∧
    BurnTest (fun _ : Site d => (d : ℤ)) Set.univ ∧ Rec (fun _ : Site d => (d : ℤ)) ∧
    Subq (fun _ : Site d => (d : ℤ))

/-- Case (ii) occurs as well: the constant height `2d`. -/
def ConstantFull : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ c : ℝ, 0 < c ∧ Quad c (fun _ : Site d => 2 * (d : ℤ))

end OdometerGrowth
