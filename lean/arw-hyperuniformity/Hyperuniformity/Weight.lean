/-
Section 2 at weight `z` (l.397-414, l.575-579) by the results of `ArwMonotonicity` at weight one.
Definitions and statements only; nothing is proved in this file.

A network with weights `r i a ≤ 1` on the letters is the weight-one network with one more site,
`none`, which receives the lost weight and is held: an outcome with a particle there has weight
zero. So `D = {none}` in `avoid` and `proj`. Columns are functions on the stable patterns, as in
the text.
-/
import Hyperuniformity.Inner
import ArwMonotonicity.ProjTwice

open MeasureTheory
open scoped ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

/-- The weighted probability of a jump from `i` to `j`. -/
noncomputable def wP (r : ∀ i, S.A i → ℝ≥0∞) (i j : S.V) : ℝ :=
  ∑ a, if S.net.head i a = some j then (S.net.p i a * r i a).toReal else 0

/-- The weighted probability of a jump from `i` to the sink. -/
noncomputable def wSink (r : ∀ i, S.A i → ℝ≥0∞) (i : S.V) : ℝ :=
  ∑ a, if S.net.head i a = none then (S.net.p i a * r i a).toReal else 0

/-- The weight-one network with one more site `none`, which receives the lost weight. Its sleep
rate is never used, since it is held. -/
noncomputable def aug (r : ∀ i, S.A i → ℝ≥0∞) : Data (Option S.V) :=
  ⟨Matrix.of fun x y => match x, y with
      | some i, some j => S.wP r i j
      | some i, none => 1 - ∑ j, S.wP r i j - S.wSink r i
      | none, _ => 0,
    fun x => match x with
      | some i => S.s i / (1 - S.s i)
      | none => 1⟩

/-- The sites which are stabilized. -/
def onV : Finset (Option S.V) := Finset.univ.map Function.Embedding.some

/-- The held site. -/
def cem : Finset (Option S.V) := {none}

/-- A state of the network as a state of `aug` with the held site empty. -/
def liftC (η : Conf S.V) : Conf (Option S.V) := fun x =>
  match x with
  | some i => η i
  | none => some 0

/-- The test "the held site is empty and the pattern on the other sites is `y`". -/
noncomputable def ind (y : S.V → Bool) (ζ : Conf (Option S.V)) : ℝ :=
  if ζ none = some 0 ∧ pattern (fun i => ζ (some i)) = y then 1 else 0

/-! ### Columns and operators -/

/-- A column as a functional on the states of `aug`. -/
noncomputable def colF (μ : (S.V → Bool) → ℝ) (g : Conf (Option S.V) → ℝ) : ℝ :=
  ∑ x, μ x * g (S.liftC (ofPattern x))

/-- `A_x(z)`. -/
noncomputable def Aop (r : ∀ i, S.A i → ℝ≥0∞) (x : S.V) (μ : (S.V → Bool) → ℝ)
    (y : S.V → Bool) : ℝ :=
  S.colF μ (fun η => stab (S.aug r) S.onV (S.ind y) (addParticle η (some x)))

/-- `B_i(z)`. -/
noncomputable def Bop (r : ∀ i, S.A i → ℝ≥0∞) (i : S.V) (μ : (S.V → Bool) → ℝ)
    (y : S.V → Bool) : ℝ :=
  S.colF μ (sendOut (S.aug r) (some i) (stab (S.aug r) S.onV (S.ind y)))

/-- `Q_i(z)`. -/
noncomputable def Qop (r : ∀ i, S.A i → ℝ≥0∞) (i : S.V) (μ : (S.V → Bool) → ℝ)
    (y : S.V → Bool) : ℝ :=
  S.colF μ (proj (S.aug r) S.onV S.cem (some i) (S.ind y))

/-- `R_i(z) = s_i⁻¹ A_i - a_i B_i`. -/
noncomputable def Rop (r : ∀ i, S.A i → ℝ≥0∞) (i : S.V) (μ : (S.V → Bool) → ℝ)
    (y : S.V → Bool) : ℝ :=
  (S.s i)⁻¹ * S.Aop r i μ y - (1 - S.s i) / S.s i * S.Bop r i μ y

/-- `M_i(z) = I - s_i Q_i(z)` as an operator; `ColumnIsMop` says that it is `Mop`. -/
noncomputable def Mz (r : ∀ i, S.A i → ℝ≥0∞) (i : S.V) (μ : (S.V → Bool) → ℝ)
    (y : S.V → Bool) : ℝ :=
  μ y - S.s i * S.Qop r i μ y

/-- `K_z` (l.400). -/
structure Kz (r : ∀ i, S.A i → ℝ≥0∞) (μ : (S.V → Bool) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  proj : ∀ i : S.V, ∀ g : Conf (Option S.V) → ℝ, NonnegOn S.onV g →
    0 ≤ S.colF μ (proj (S.aug r) S.onV S.cem (some i) g)

/-- `π_V`: one particle at every site, stabilized without weights. -/
noncomputable def piCol (y : S.V → Bool) : ℝ :=
  stab (S.aug fun _ _ => 1) S.onV (S.ind y) (S.liftC (fun _ => some 1))

/-- The weights which give `z` to the marked letters. -/
noncomputable def markW (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (i : S.V) (a : S.A i) : ℝ≥0∞ :=
  if a ∈ mark i then z else 1

end Sys

open Sys

/-! ## Statements -/

/-- W1. -/
def AugAdmissible : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) → Admissible (S.aug r)

/-- W1. The weighted chain of Inner.lean is the chain of `aug`. -/
def CemeteryLaw : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) → ∀ (η : Conf S.V) (y : S.V → Bool),
    S.wlaw r η y = ENNReal.ofReal (stab (S.aug r) S.onV (S.ind y) (S.liftC η))

/-- W2. The operators on columns are the operators on functions. -/
def ColumnDual : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) →
  ∀ (μ : (S.V → Bool) → ℝ) (i : S.V) (g : Conf (Option S.V) → ℝ),
    (∀ ζ, ζ none ≠ some 0 → g ζ = 0) →
    S.colF (S.Aop r i μ) g
        = S.colF μ (fun η => stab (S.aug r) S.onV g (addParticle η (some i))) ∧
    S.colF (S.Bop r i μ) g
        = S.colF μ (sendOut (S.aug r) (some i) (stab (S.aug r) S.onV g)) ∧
    S.colF (S.Qop r i μ) g = S.colF μ (proj (S.aug r) S.onV S.cem (some i) g)

/-- W2. `A_x(z) K_z ⊂ K_z` (the intertwining, l.405). -/
def AddKeepsCone : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) → ∀ μ, S.Kz r μ →
    ∀ x, S.Kz r (S.Aop r x μ)

/-- W3. `π_V ∈ K_z` (l.402). -/
def PiInCone : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) → S.Kz r S.piCol

/-- W3. At weight one `K_z` is the cone of the library, so `ArwMonotonicity.coneIncrease`
applies (l.583). -/
def ConeAtOne : Prop :=
  ∀ (S : Sys) (μ : (S.V → Bool) → ℝ), S.Kz (fun _ _ => 1) μ →
    InCone (S.aug fun _ _ => 1) S.onV (S.colF μ)

/-- W4. `Q_i Q_j μ ≤ Q_i μ` on the cone. -/
def ProjTwiceW : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) → ∀ μ, S.Kz r μ →
    ∀ i j y, S.Qop r i (S.Qop r j μ) y ≤ S.Qop r i μ y

/-- W4. `M_j(z) K_z ⊂ K_z`, and it does not raise any entry, so it does not raise the mass. -/
def KeepKeepsCone : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) → ∀ μ, S.Kz r μ →
    ∀ j, S.Kz r (S.Mz r j μ) ∧ ∀ y, S.Mz r j μ y ≤ μ y

/-- W5. `(A_i - B_i)(I - Q_i) = 0` with weights (l.412). -/
def GainW : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) → ∀ (i : S.V) (μ : (S.V → Bool) → ℝ),
    S.Aop r i (μ - S.Qop r i μ) = S.Bop r i (μ - S.Qop r i μ)

/-- W5. `eq:AM`. -/
def AMW : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) → ∀ (i : S.V) (μ : (S.V → Bool) → ℝ),
    S.Aop r i μ = S.s i • S.Rop r i (S.Qop r i μ) + S.Bop r i (S.Mz r i μ)

/-- W5. `R_i(z)` fills an empty `i` with no exits (l.413). -/
def FillW : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) → ∀ (i : S.V) (μ : (S.V → Bool) → ℝ),
    (∀ x, x i = true → μ x = 0) →
    ∀ y, S.Rop r i μ y = if y i then μ (Function.update y i false) else 0

/-- I4. The columns of Inner.lean are these: `vec`, `Mop` and `gen`. -/
def ColumnIsMop : Prop :=
  ∀ (S : Sys) (mark : ∀ i, Finset (S.A i)), S.SinkMarks mark →
  ∀ z : ℝ≥0∞, 0 < z → z ≤ 1 → ∀ (h : S.V → ℕ),
    (∀ ξ, S.vec mark z h ξ
      = ∑ x, ENNReal.ofReal (S.piCol x) * S.wlaw (S.markW mark z) (S.start x h) ξ) ∧
    ∀ (μ : (S.V → Bool) → ℝ), (∀ x, 0 ≤ μ x) → ∀ i η,
      S.Mop mark z i (fun x => ENNReal.ofReal (μ x)) η
        = ENNReal.ofReal (S.Mz (S.markW mark z) i μ η)

/-! ## The intermediate statements -/

def PieceCemetery : Prop := AugAdmissible ∧ CemeteryLaw
def PieceDual : Prop := AugAdmissible → ColumnDual ∧ AddKeepsCone
def PieceConePi : Prop := AugAdmissible → ColumnDual → PiInCone ∧ ConeAtOne
def PieceTwice : Prop := AugAdmissible → ColumnDual → ProjTwiceW ∧ KeepKeepsCone
def PieceGain : Prop := AugAdmissible → ColumnDual → GainW ∧ AMW ∧ FillW

end ArwLower
