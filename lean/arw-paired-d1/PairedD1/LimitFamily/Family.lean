/-
Activated random walk in dimension one: what sections 8 and 9 use of the limit family of response
maps (section 6 of the source, lines 962 to 1141), as one structure, and its reflection.

Definitions and statements.

`q` is the response unit as a function of the length; the input unit of length `r` is `r * q r`.
With `q = Real.sqrt` these are the units of section 6; with the function of `lengths:th:freq`
they are the units of sections 8 and 9 (line 1168).

The fields of `MapFamily` (measurability, upper semicontinuity, limits from below, the cut rule at
deterministic inputs, equal laws at translated intervals, independence) are not repeated here.
-/

import PairedD1.Maps.Statements

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-! ### The path of `paths:pr:path`, lines 978 to 992 -/

/-- `p` is an interpolating path of `(x, y]` with end inputs `(a, c)` and derivative `p'`.
At a rational subinterval `(s, t]`, with `w = (p s, p t)`, the two bounds of `paths:eq:path` are:
`-F(w) <= p' s <= -F⁺(w)` and `G⁺(w) <= p' t <= G(w)`, where `F⁺`, `G⁺` are the limits from
strictly above; `T⁺(w) <= v` is written as: eventually above `w`, `T <= v + ε`. -/
structure IsPath {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (ω : Ω) (x y : ℚ) (a c : ℝ)
    (p p' : ℝ → ℝ) : Prop where
  deriv : ∀ u ∈ Icc (x : ℝ) y, HasDerivWithinAt p (p' u) (Icc (x : ℝ) y) u
  cont : ContinuousOn p' (Icc (x : ℝ) y)
  left : p x = a
  right : p y = c
  derivLeft : p' x = -F x y a c ω
  derivRight : p' y = G x y a c ω
  lowF : ∀ s t : ℚ, x ≤ s → s < t → t ≤ y → -F s t (p s) (p t) ω ≤ p' s
  highF : ∀ s t : ℚ, x ≤ s → s < t → t ≤ y → ∀ ε > (0 : ℝ),
    ∀ᶠ w in 𝓝[Ioi (p s) ×ˢ Ioi (p t)] (p s, p t), F s t w.1 w.2 ω ≤ -p' s + ε
  lowG : ∀ s t : ℚ, x ≤ s → s < t → t ≤ y → ∀ ε > (0 : ℝ),
    ∀ᶠ w in 𝓝[Ioi (p s) ×ˢ Ioi (p t)] (p s, p t), G s t w.1 w.2 ω ≤ p' t + ε
  highG : ∀ s t : ℚ, x ≤ s → s < t → t ≤ y → p' t ≤ G s t (p s) (p t) ω

/-! ### The properties that have proofs of their own -/

section Props

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ)
  (q : ℝ → ℝ)

/-- All inputs in one box at once (the box bound of the limit family). -/
def BoxTail : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℚ), x < y → ∀ a₀ c₀ t : ℝ, 1 ≤ t →
  P {ω | ∃ a c : ℝ, |a - a₀| ≤ (y - x) * q (y - x) ∧ |c - c₀| ≤ (y - x) * q (y - x) ∧
    C * t * q (y - x) < bigger (resid F G x y a c ω)} ≤ ENNReal.ofReal (Real.exp (-t))

/-- `paths:eq:tail`, lines 970 to 976: all inputs at once around an affine function with end
values `α`, `γ`. The bound is continuous in `(a, c)`, so it holds for the limits from above. -/
def TailBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℚ), x < y → ∀ α γ t : ℝ, 1 ≤ t →
  P {ω | ∃ a c : ℝ, C * q (y - x) *
      (t + Real.log (2 + (|a - α| + |c - γ|) / (((y : ℝ) - x) * q (y - x))))
        < bigger (resid F G x y a c ω)} ≤ ENNReal.ofReal (C * Real.exp (-t))

/-- `paths:pr:path`, lines 978 to 992. The Hölder clause gives every order below `1/2` when
`q = Real.sqrt`. -/
def PathProp : Prop :=
  ∀ᵐ ω ∂P, ∀ (x y : ℚ), x < y → ∀ a c : ℝ, ∃ p p' : ℝ → ℝ, IsPath F G ω x y a c p p' ∧
  ∀ β e : ℝ≥0, β < e → (∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → q r ≤ C * r ^ (e : ℝ)) →
    ∃ C : ℝ≥0, HolderOnWith C β p' (Icc (x : ℝ) y)

/-- `paths:le:glue`, lines 1014 to 1022, for the pieces `(p i, p (i+1)]` and the inputs `s`. -/
def GlueProp : Prop :=
  ∀ᵐ ω ∂P, ∀ (k : ℕ) (p : Fin (k + 2) → ℚ), StrictMono p → ∀ s : Fin (k + 2) → ℝ,
  (∀ i : Fin k, 0 <
    G (p i.castSucc.castSucc) (p i.castSucc.succ) (s i.castSucc.castSucc) (s i.castSucc.succ) ω
    + F (p i.castSucc.succ) (p i.succ.succ) (s i.castSucc.succ) (s i.succ.succ) ω) →
  F (p 0) (p 1) (s 0) (s 1) ω
      ≤ F (p 0) (p (Fin.last (k + 1))) (s 0) (s (Fin.last (k + 1))) ω ∧
    G (p (Fin.last k).castSucc) (p (Fin.last (k + 1))) (s (Fin.last k).castSucc)
        (s (Fin.last (k + 1))) ω
      ≤ G (p 0) (p (Fin.last (k + 1))) (s 0) (s (Fin.last (k + 1))) ω

/-- `paths:th:sep`, lines 1032 to 1039: the map of one interval of length `l` coupled with
mutually independent copies, one for each affine centre (end values `α j`, `γ j`). -/
def SepProp : Prop :=
  ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∀ l : ℚ, 0 < l → ∀ (k : ℕ) (α γ h t : Fin k → ℝ),
  (∀ j, 1 ≤ h j) → (∀ j, 1 ≤ t j) →
  (∀ i j, i ≠ j → ∀ lam ∈ Icc (0 : ℝ) 1,
    C₀ * (h i + t i) * ((l : ℝ) * q l) + C₀ * (h j + t j) * ((l : ℝ) * q l)
      < |(1 - lam) * (α i - α j) + lam * (γ i - γ j)|) →
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (μ : Measure Ω') (M : Ω' → MapData)
    (N : Fin k → Ω' → MapData), IsProbabilityMeasure μ ∧ Measurable M ∧ (∀ j, Measurable (N j)) ∧
    μ.map M = mapLaw P F G l ∧ (∀ j, μ.map (N j) = mapLaw P F G l) ∧ iIndepFun N μ ∧
    μ {w | ∃ (j : Fin k) (a c : ℝ), |a - α j| ≤ h j * ((l : ℝ) * q l) ∧
        |c - γ j| ≤ h j * ((l : ℝ) * q l) ∧ (M w).ev a c ≠ (N j w).ev a c}
      ≤ ENNReal.ofReal (C * ∑ j, Real.exp (-t j))

end Props

/-! ### The structure, in three layers -/

/-- The properties that pass from the limit family directly. `κ` is the norm of the response at
zero at length one (`1` along record lengths). -/
structure RowBase {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (κ : ℝ) : Prop extends MapFamily P F G where
  q_pos : ∀ r : ℝ, 0 < r → 0 < q r
  /-- The unit is small at small lengths (line 1232: `q r <= r ^ b` for `r <= 1`). -/
  q_small : ∃ e C : ℝ, 0 < e ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → q r ≤ C * r ^ e
  /-- `F` is nonincreasing in `c` and `G` in `a`. -/
  opposite : ∀ (x y : ℚ), x < y → ∀ᵐ ω ∂P,
    (∀ a, Antitone fun c => F x y a c ω) ∧ (∀ c, Antitone fun a => G x y a c ω)
  /-- Positive increases are uniformly small on compact sets. -/
  smallRise : ∀ (x y : ℚ), x < y → ∀ᵐ ω ∂P, ∀ M ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ w w' : ℝ × ℝ, |w.1| ≤ M → |w.2| ≤ M → |w'.1| ≤ M → |w'.2| ≤ M → w ≤ w' →
      w'.1 - w.1 ≤ δ → w'.2 - w.2 ≤ δ →
      F x y w'.1 w'.2 ω - F x y w.1 w.2 ω ≤ ε ∧ G x y w'.1 w'.2 ω - G x y w.1 w.2 ω ≤ ε
  /-- Continuity from below in either input, for all values of the other at once
  (lines 1297 and 1401). -/
  sepCont : ∀ (x y : ℚ), x < y → ∀ᵐ ω ∂P, ∀ a c : ℝ,
    Tendsto (fun c' => (F x y a c' ω, G x y a c' ω)) (𝓝[<] c) (𝓝 (F x y a c ω, G x y a c ω)) ∧
    Tendsto (fun a' => (F x y a' c ω, G x y a' c ω)) (𝓝[<] a) (𝓝 (F x y a c ω, G x y a c ω))
  contAt : ∀ (x y : ℚ), x < y → ∀ a c : ℝ, ∀ᵐ ω ∂P,
    ContinuousAt (fun w : ℝ × ℝ => (F x y w.1 w.2 ω, G x y w.1 w.2 ω)) (a, c)
  /-- The cut rule with the continuity of both pieces at the cut, lines 895 to 903. -/
  cutCont : ∀ (x w y : ℚ), x < w → w < y → ∀ a c : ℝ, ∀ᵐ ω ∂P, ∃ r : ℝ,
    IsGLB {s : ℝ | 0 ≤ G x w a s ω + F w y s c ω} r ∧ G x w a r ω + F w y r c ω = 0 ∧
    F x y a c ω = F x w a r ω ∧ G x y a c ω = G w y r c ω ∧
    ContinuousAt (fun s => F x w a s ω) r ∧ ContinuousAt (fun s => G w y s c ω) r
  /-- Joint invariance under rational translation. -/
  shift : ∀ (r : ℚ) (k : ℕ) (x y : Fin k → ℚ), (∀ i, x i < y i) → ∀ a c : Fin k → ℝ,
    P.map (fun ω i => (F (x i + r) (y i + r) (a i) (c i) ω, G (x i + r) (y i + r) (a i) (c i) ω))
      = P.map (fun ω i => (F (x i) (y i) (a i) (c i) ω, G (x i) (y i) (a i) (c i) ω))
  /-- The residual field is invariant under all translations of the inputs, line 969. -/
  inputShift : ∀ (x y : ℚ), x < y → ∀ α γ : ℝ,
    P.map (fun ω (w : ℝ × ℝ) => resid F G x y (w.1 + α) (w.2 + γ) ω)
      = P.map (fun ω (w : ℝ × ℝ) => resid F G x y w.1 w.2 ω)
  moment : ∀ (x y : ℚ), x < y → ∀ a c : ℝ,
    ∫⁻ ω, ENNReal.ofReal (Real.exp (bigger (resid F G x y a c ω) / q (y - x))) ∂P ≤ 2
  allMoments : ∀ M : ℝ, ∃ C : ℝ≥0, ∀ (x y : ℚ), x < y → ∀ a c : ℝ,
    ∫⁻ ω, ENNReal.ofReal (Real.exp (M * bigger (resid F G x y a c ω) / q (y - x))) ∂P ≤ C
  boxTail : BoxTail P F G q
  lengthOne : normExp P (fun ω => bigger (F 0 1 0 0 ω, G 0 1 0 0 ω)) = κ
  random : 0 < κ → ∃ (x y : ℚ) (a c : ℝ), x < y ∧
    ¬ ∃ v : ℝ × ℝ, ∀ᵐ ω ∂P, (F x y a c ω, G x y a c ω) = v

/-- With the bound at all inputs, the paths and the gluing: all that line 1232 uses. -/
structure RowPaths {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (κ : ℝ) : Prop extends RowBase P F G q κ where
  tail : TailBound P F G q
  path : PathProp P F G q
  glueUp : GlueProp P F G

/-- Everything sections 8 and 9 use of a limit family. -/
structure RowFamily {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (κ : ℝ) : Prop extends RowPaths P F G q κ where
  sep : SepProp P F G q

/-! ### Exchanging left and right (lines 1313 and 1596) -/

/-- A response of the reflected interval with the inputs exchanged. The reflected family is
`(reflect G, reflect F)`: its first response is the second response of the original family. -/
def reflect {Ω : Type} (T : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) : ℚ → ℚ → ℝ → ℝ → Ω → ℝ :=
  fun x y a c ω => T (-y) (-x) c a ω

namespace Paths

/-- The reflected family has all the properties too. -/
def ReflectStmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (κ : ℝ),
    RowFamily P F G q κ → RowFamily P (reflect G) (reflect F) q κ

/-- `paths:eq:pulse`: at every input of every interval of length `l`, both residuals are at least
`u`, `v` with probability at least `p₀`. -/
def Pulse {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ)
    (l : ℚ) (u v p₀ : ℝ) : Prop :=
  ∀ (x : ℚ) (a c : ℝ), ENNReal.ofReal p₀
    ≤ P {ω | u ≤ (resid F G x (x + l) a c ω).1 ∧ v ≤ (resid F G x (x + l) a c ω).2}

/-- `paths:co:high`, lines 1130 to 1135, for any length that carries a pulse. -/
def HighStmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (κ : ℝ), RowPaths P F G q κ →
    ∀ (l : ℚ) (u v p₀ : ℝ), 0 < l → 0 < u + v → 0 < p₀ → Pulse P F G l u v p₀ →
    ∀ k : ℕ, 1 ≤ k → Pulse P F G (k * l) (u + ((k : ℝ) - 1) * (u + v) / 4)
      (v + ((k : ℝ) - 1) * (u + v) / 4) (p₀ ^ k)

/-- `paths:th:positive`, lines 1102 to 1106. The condition on `q` is `B < 2/3` of line 1232. -/
def PositiveStmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (κ : ℝ), RowPaths P F G q κ → 0 < κ →
    (∃ e C : ℝ, e < 2 / 3 ∧ ∀ r : ℝ, 1 ≤ r → q r ≤ C * r ^ e) →
    ∃ (l : ℚ) (u v p₀ : ℝ), 0 < l ∧ 0 < u + v ∧ 0 < p₀ ∧ Pulse P F G l u v p₀

end Paths

end ArwHyper
