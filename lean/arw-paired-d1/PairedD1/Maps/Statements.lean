/-
Activated random walk in dimension one: the response map of one spatial interval as a random
element of a standard Borel space, for sections 6, 8 and 9 of the source (lines 1557 to 1567 and
1600 to 1605).

Definitions and statements.

A map is recorded by its values at the rational input pairs. Its values at real input pairs are
limits from strictly below. Two adjacent maps are joined by the first crossing at their common
end, computed from the rational values alone, so that joining is a measurable function of the two
records and is defined on all of them. Independent copies of a map are therefore points of a
product of copies of `MapData`, and no conditional expectation is needed: an expectation over an
unrevealed part is an integral over its law.

`import `Common/Limit.lean` is the file of the limit family.
-/

import PairedD1.Common.Limit

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ArwHyper

/-! ### One map -/

/-- The data of the map of one interval: both responses at every rational input pair `(a, c)`.
It is a countable product of copies of the plane, hence a standard Borel space. -/
abbrev MapData : Type := ℚ × ℚ → ℝ × ℝ

example : StandardBorelSpace MapData := inferInstance

/-- The largest multiple of `2 ^ (-n)` strictly below `a`. -/
noncomputable def below (a : ℝ) (n : ℕ) : ℚ := ((⌈a * 2 ^ n⌉ - 1 : ℤ) : ℚ) / 2 ^ n

/-- Both responses at a real input pair: the limit along pairs strictly below it. -/
noncomputable def MapData.ev (d : MapData) (a c : ℝ) : ℝ × ℝ :=
  limUnder atTop fun n : ℕ => d (below a n, below c n)

/-! ### Joining two adjacent maps -/

/-- The right response of the left map plus the left response of the right map, at the rational
cut input `s`. -/
def cutSum (d e : MapData) (a c s : ℚ) : ℝ := (d (a, s)).2 + (e (s, c)).1

/-- The rationals `q` such that, in some bounded window to the left of `q`, the sum at rational
cut inputs is nonnegative or comes arbitrarily close to being so. -/
def crossedBy (d e : MapData) (a c : ℚ) : Set ℚ :=
  {q | ∃ N : ℕ, ∀ n : ℕ, ∃ s : ℚ, -(N : ℚ) ≤ s ∧ s ≤ q ∧
    -(1 / ((n : ℝ) + 1)) < cutSum d e a c s}

/-- The first crossing at the common end, at rational exterior inputs. It is `0` by convention if
there is none; for the maps of a family this happens with probability zero. -/
noncomputable def cutPos (d e : MapData) (a c : ℚ) : ℝ :=
  sInf (((↑) : ℚ → ℝ) '' crossedBy d e a c)

/-- The map of the union of two adjacent intervals, `d` on the left and `e` on the right. -/
noncomputable def glue (d e : MapData) : MapData := fun p =>
  ((d.ev p.1 (cutPos d e p.1 p.2)).1, (e.ev (cutPos d e p.1 p.2) p.2).2)

/-- The map of a succession of adjacent intervals, listed from left to right. The value on the
empty list is not used. -/
noncomputable def glueList : List MapData → MapData
  | [] => 0
  | [d] => d
  | d :: e :: l => glue d (glueList (e :: l))

/-! ### The maps of a family -/

section Family

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ)

/-- The data of the interval `(x, y]`. -/
def dataOf (x y : ℚ) (ω : Ω) : MapData := fun p => (F x y p.1 p.2 ω, G x y p.1 p.2 ω)

/-- The law of the map of an interval of length `l`. -/
noncomputable def mapLaw (l : ℚ) : Measure MapData := P.map (dataOf F G 0 l)

/-- The part of the properties of a limit family that the statements below use. Exchanging left
and right keeps all of them: the sum `H + J` of the cut rule is then the same function. -/
structure MapFamily : Prop where
  measF : ∀ x y, x < y → Measurable fun z : (ℝ × ℝ) × Ω => F x y z.1.1 z.1.2 z.2
  measG : ∀ x y, x < y → Measurable fun z : (ℝ × ℝ) × Ω => G x y z.1.1 z.1.2 z.2
  usc : ∀ (x y : ℚ), x < y → ∀ᵐ ω ∂P,
    UpperSemicontinuous (fun p : ℝ × ℝ => F x y p.1 p.2 ω) ∧
    UpperSemicontinuous (fun p : ℝ × ℝ => G x y p.1 p.2 ω)
  fromBelow : ∀ (x y : ℚ), x < y → ∀ᵐ ω ∂P, ∀ a c : ℝ,
    Tendsto (fun p : ℝ × ℝ => (F x y p.1 p.2 ω, G x y p.1 p.2 ω)) (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c))
      (𝓝 (F x y a c ω, G x y a c ω))
  lineLeft : ∀ (x y : ℚ), x < y → ∀ a : ℝ, ∀ᵐ ω ∂P, ∀ c : ℝ,
    Tendsto (fun c' => (F x y a c' ω, G x y a c' ω)) (𝓝[<] c) (𝓝 (F x y a c ω, G x y a c ω))
  lineRight : ∀ (x y : ℚ), x < y → ∀ c : ℝ, ∀ᵐ ω ∂P, ∀ a : ℝ,
    Tendsto (fun a' => (F x y a' c ω, G x y a' c ω)) (𝓝[<] a) (𝓝 (F x y a c ω, G x y a c ω))
  /-- The cut rule at deterministic exterior inputs, lines 895 to 903. -/
  cutAt : ∀ (x w y : ℚ), x < w → w < y → ∀ a c : ℝ, ∀ᵐ ω ∂P, ∃ r : ℝ,
    IsGLB {s : ℝ | 0 ≤ G x w a s ω + F w y s c ω} r ∧ G x w a r ω + F w y r c ω = 0 ∧
    F x y a c ω = F x w a r ω ∧ G x y a c ω = G w y r c ω
  law : ∀ (x y r : ℚ), x < y → P.map (dataOf F G (x + r) (y + r)) = P.map (dataOf F G x y)
  indep : ∀ (k : ℕ) (p : Fin (k + 1) → ℚ), StrictMono p →
    iIndepFun (fun (i : Fin k) (ω : Ω)
      (s : {s : ℚ × ℚ // p i.castSucc ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ p i.succ}) (a c : ℝ) =>
      (F s.1.1 s.1.2 a c ω, G s.1.1 s.1.2 a c ω)) P

end Family

/-! ### What is to be proved -/

/-- `below a n` increases to `a` and stays strictly below it. -/
def BelowStmt : Prop :=
  ∀ a : ℝ, (∀ n, (below a n : ℝ) < a) ∧ Monotone (below a) ∧
    Tendsto (fun n => (below a n : ℝ)) atTop (𝓝 a)

/-- Evaluation is jointly measurable in the data and the inputs. -/
def EvMeasurableStmt : Prop := Measurable fun p : MapData × (ℝ × ℝ) => p.1.ev p.2.1 p.2.2

/-- Joining is measurable on all data. -/
def GlueMeasurableStmt : Prop := Measurable fun p : MapData × MapData => glue p.1 p.2

/-- Every limit family is a family in the sense above. -/
def MapFamilyOfLimit : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ)
    (lam : Model) (κ : ℝ) (q : ℝ → ℝ) (S : Scales) (φ : ℕ → ℕ),
    IsLimitFamily P F G R lam κ q S φ → MapFamily P F G

/-- The data determine the whole map. -/
def DataStmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ), MapFamily P F G → ∀ x y : ℚ, x < y →
    Measurable (dataOf F G x y) ∧
      ∀ᵐ ω ∂P, ∀ a c : ℝ, (dataOf F G x y ω).ev a c = (F x y a c ω, G x y a c ω)

/-- `cutPos` is the first crossing. -/
def CutPosStmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ), MapFamily P F G → ∀ x w y : ℚ, x < w → w < y → ∀ a c : ℚ,
    ∀ᵐ ω ∂P, IsGLB {s : ℝ | 0 ≤ G x w a s ω + F w y s c ω}
      (cutPos (dataOf F G x w ω) (dataOf F G w y ω) a c)

/-- The map of the union is the joined map of the two portions. -/
def GlueStmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ), MapFamily P F G → ∀ x w y : ℚ, x < w → w < y →
    ∀ᵐ ω ∂P, glue (dataOf F G x w ω) (dataOf F G w y ω) = dataOf F G x y ω

/-- The same for any number of successive intervals. -/
def GlueListStmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ), MapFamily P F G →
    ∀ (k : ℕ) (p : Fin (k + 2) → ℚ), StrictMono p →
    ∀ᵐ ω ∂P, glueList (List.ofFn fun i : Fin (k + 1) => dataOf F G (p i.castSucc) (p i.succ) ω)
      = dataOf F G (p 0) (p (Fin.last (k + 1))) ω

/-- The maps of successive intervals have the product of their laws. -/
def PiecesLawStmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ), MapFamily P F G →
    ∀ (k : ℕ) (p : Fin (k + 1) → ℚ), StrictMono p →
    P.map (fun ω (i : Fin k) => dataOf F G (p i.castSucc) (p i.succ) ω)
      = Measure.pi fun i : Fin k => mapLaw P F G (p i.succ - p i.castSucc)

/-- The joined map of independent samples has the law of the map of the union. This carries
every measurable property of the family to a glued map built from independent copies. -/
def GlueLawStmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ), MapFamily P F G → ∀ l l' : ℚ, 0 < l → 0 < l' →
    mapLaw P F G (l + l')
      = ((mapLaw P F G l).prod (mapLaw P F G l')).map fun p => glue p.1 p.2

/-- All statements of this file. -/
def MapsStmt : Prop :=
  BelowStmt ∧ EvMeasurableStmt ∧ GlueMeasurableStmt ∧ MapFamilyOfLimit ∧ DataStmt ∧
    CutPosStmt ∧ GlueStmt ∧ GlueListStmt ∧ PiecesLawStmt ∧ GlueLawStmt

end ArwHyper
