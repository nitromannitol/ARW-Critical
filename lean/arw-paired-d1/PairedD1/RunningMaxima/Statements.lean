/-
Activated random walk in dimension one: section 8 of the source, conditional bounds for running
maxima (lines 1286 to 1551), stated on the structure of section 6.

Definitions and statements.

Coordinates. `(F, G)` is a family of section 6 and the common end is `0`. The right interval is
`(0, T]`, its near response is `F`. The left interval is `(-T, 0]`; read away from the common end
it is the interval `(0, T]` of the reflected family `(reflect G, reflect F)`. So every statement
about one side is made for a family read away from the common end, and is applied twice.
-/

import PairedD1.LimitFamily.Family
import PairedD1.Variance.Statements

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

/-! ### What section 8 takes from section 7 -/

/-- `lengths:th:freq`, lines 1155 to 1178, with `b = 9/20`, `B = 11/20` of line 1146: the unit
function `q` of a family, as section 8 uses it. -/
structure Units {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (κ : ℝ) : Prop where
  family : RowFamily P F G q κ
  one : q 1 = 1
  le_sqrt : ∀ s : ℝ, 0 < s → q s ≤ Real.sqrt s
  ratio : ∀ s t : ℝ, 0 < s → s ≤ t →
    (s / t) ^ (11 / 20 : ℝ) ≤ q s / q t ∧ q s / q t ≤ (s / t) ^ (9 / 20 : ℝ)
  /-- Part 2, lines 1171 to 1178. -/
  pulses : ∃ Lc p₀ η : ℝ, 1 < Lc ∧ 0 < p₀ ∧ 0 < η ∧ ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
    ∃ K : Finset ℕ, K ⊆ Finset.Icc 1 J ∧ (J : ℝ) / 2 - 2 ≤ K.card ∧
      ∀ j ∈ K, ∃ (s : ℚ) (u v : ℝ), 0 < s ∧ (2 : ℝ) ^ (-(j : ℤ)) / Lc ≤ s ∧
        (s : ℝ) ≤ Lc * (2 : ℝ) ^ (-(j : ℤ)) ∧ η ≤ u + v ∧ |u| + |v| ≤ Lc ∧
        Pulse P F G s (u * q s) (v * q s) p₀

/-- Named hypothesis, section 7: the limit family at record scales has a unit function. -/
def NeedUnits (𝓜 : Set Model) : Prop :=
  Variance.ForRecords 𝓜 fun _ _ P F G => ∃ (q : ℝ → ℝ) (κ : ℝ), Units P F G q κ

/-- A statement about every family with a unit function. -/
def ForUnits (X : (Ω : Type) → [MeasurableSpace Ω] → Measure Ω →
    (ℚ → ℚ → ℝ → ℝ → Ω → ℝ) → (ℚ → ℚ → ℝ → ℝ → Ω → ℝ) → (ℝ → ℝ) → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (κ : ℝ), Units P F G q κ → X Ω P F G q

/-! ### The conclusions for a family -/

/-- `records:th:main`, lines 1297 to 1311: the left realization `ω`, an independent right
realization `ω'`, the common end at `0`. -/
def FamilyRecords {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) : Prop :=
  ∀ M : ℕ, ∃ (C c : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ L : ℕ, L₀ ≤ L → ∀ T₁ T₂ : ℚ,
    0 < T₁ → 0 < T₂ → (T₁ : ℝ) ≤ (L : ℝ) ^ M → (T₁ : ℝ)⁻¹ ≤ (L : ℝ) ^ M →
    (T₂ : ℝ) ≤ (L : ℝ) ^ M → (T₂ : ℝ)⁻¹ ≤ (L : ℝ) ^ M →
    P {ω | ¬ ∀ a b s : ℝ, |a| ≤ (L : ℝ) ^ M → |b| ≤ (L : ℝ) ^ M → |s| ≤ (L : ℝ) ^ M →
        P {ω' | ∃ z ∈ Icc s (s + (2 : ℝ) ^ (-(L : ℤ))),
            Variance.RunMax (fun y => G (-T₁) 0 a y ω + F 0 T₂ y b ω') z}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * L / Real.log (2 + L))))}
      ≤ ENNReal.ofReal (C * Real.exp (-(c * L)))

/-- `records:le:up`, lines 1317 to 1327, the increase of the near response, with
`q r <= sqrt r`. -/
def FamilyIncrease {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) : Prop :=
  ∀ M : ℕ, ∃ (C : ℝ) (L₀ : ℕ), 0 < C ∧ ∀ L : ℕ, L₀ ≤ L → ∀ T : ℚ, 0 < T →
    (T : ℝ) ≤ (L : ℝ) ^ M → (T : ℝ)⁻¹ ≤ (L : ℝ) ^ M → ∀ r : ℚ, 0 < r → r < T / 2 →
    P {ω | ∃ a c a' c' : ℝ, |a| ≤ (L : ℝ) ^ M + 2 ∧ |c| ≤ (L : ℝ) ^ M + 2 ∧
        |a'| ≤ (L : ℝ) ^ M + 2 ∧ |c'| ≤ (L : ℝ) ^ M + 2 ∧ a ≤ a' ∧ c ≤ c' ∧
        (a' - a) / r + C * Real.sqrt r * (L + Real.log (2 + 1 / (r : ℝ)))
          < F 0 T a' c' ω - F 0 T a c ω}
      ≤ ENNReal.ofReal (C * Real.exp (-(L : ℝ)))

/-- `records:le:up`, lines 1322 to 1324: the size of the near response. -/
def FamilySize {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) : Prop :=
  ∀ M : ℕ, ∃ (C : ℝ) (m' L₀ : ℕ), 0 < C ∧ ∀ L : ℕ, L₀ ≤ L → ∀ T : ℚ, 0 < T →
    (T : ℝ) ≤ (L : ℝ) ^ M → (T : ℝ)⁻¹ ≤ (L : ℝ) ^ M →
    P {ω | ∃ a c : ℝ, |a| ≤ (L : ℝ) ^ M + 2 ∧ |c| ≤ (L : ℝ) ^ M + 2 ∧
        (L : ℝ) ^ m' < |F 0 T a c ω|}
      ≤ ENNReal.ofReal (C * Real.exp (-(L : ℝ)))

/-! ### Scales and regularity at the common end (lines 1345 to 1356) -/

/-- `R_i = 2^(-i)`. -/
def dyad (i : ℕ) : ℚ := (1 / 2) ^ i

/-- `D(r) = r q(r)`. -/
noncomputable def Dq (q : ℝ → ℝ) (r : ℝ) : ℝ := r * q r

/-- The indices of line 1364. -/
noncomputable def scales (L : ℕ) : Finset ℕ := Finset.Icc ⌈(L : ℝ) / 200⌉₊ (L / 16)

/-- `K` is a constant of `paths:eq:tail` for the family. -/
def TailAt {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ (x y : ℚ), x < y → ∀ α γ t : ℝ, 1 ≤ t →
  P {ω | ∃ a c : ℝ, K * q (y - x) *
      (t + Real.log (2 + (|a - α| + |c - γ|) / (((y : ℝ) - x) * q (y - x))))
        < bigger (resid F G x y a c ω)} ≤ ENNReal.ofReal (K * Real.exp (-t))

/-- `records:eq:bound` with confidence `t` on `I_i = (R_(i+1), R_i]`, for the line
`u ↦ α + β u`. The length of `I_i` is `R_(i+1)`. -/
def BoundOn {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (K α β : ℝ) (i : ℕ) (t : ℝ)
    (ω : Ω) : Prop :=
  ∀ a c : ℝ, bigger (resid F G (dyad (i + 1)) (dyad i) a c ω)
    ≤ K * q (dyad (i + 1)) * (t + Real.log (2 +
        (|a - (α + β * dyad (i + 1))| + |c - (α + β * dyad i)|) / Dq q (dyad (i + 1))))

/-- `W_j(A) <= C₀`, lines 1346 to 1350: the `z i` are admissible confidences on the `I_i`. -/
def Regular {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (K α β C₀ : ℝ) (j : ℕ)
    (ω : Ω) : Prop :=
  ∃ z : ℕ → ℝ, (∀ i, j ≤ i → 1 ≤ z i ∧ BoundOn F G q K α β i (z i) ω) ∧
    Summable (fun n : ℕ => (2 : ℝ) ^ (-(9 / 20 : ℝ) * n) * z (j + n)) ∧
    ∑' n : ℕ, (2 : ℝ) ^ (-(9 / 20 : ℝ) * n) * z (j + n) ≤ C₀

/-! ### The farther portion of the right side (lines 1400 to 1420) -/

/-- `x₀`, the first crossing of `x + R J_t(x)` at the level `s - A₀ D(R)`, where
`J_t(x) = F (R, T] (x, b)`. -/
noncomputable def x0 {Ω : Type} (F : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (A₀ : ℝ) (R T : ℚ)
    (s b : ℝ) (ω : Ω) : ℝ :=
  sInf {x : ℝ | s - A₀ * Dq q R ≤ x + R * F R T x b ω}

/-- `h₀ = (s - x₀) / R`. -/
noncomputable def h0 {Ω : Type} (F : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (A₀ : ℝ) (R T : ℚ)
    (s b : ℝ) (ω : Ω) : ℝ :=
  (s - x0 F q A₀ R T s b ω) / R

/-- `records:eq:tailcond`, lines 1416 to 1419. -/
def TailCond {Ω : Type} (F : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (A₀ c₀ C₄ : ℝ) (R T : ℚ)
    (s b : ℝ) (ω : Ω) : Prop :=
  let Jhat : ℝ → ℝ := fun X =>
    (F R T (x0 F q A₀ R T s b ω + X * Dq q R) b ω - h0 F q A₀ R T s b ω) / q R
  Jhat 0 = -A₀ ∧ ∀ X : ℝ, X ≤ -C₄ → X + Jhat X ≤ -c₀ * Real.log (2 + |X|) ^ 2

/-! ### The three pieces and their events (lines 1440 to 1489) -/

/-- `(U / r, V / r)` of `(x, y]` at normalized inputs `u`, `v`: inputs are counted from
the line `w ↦ s - w h` in units `D`. -/
noncomputable def nres {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (D r h s : ℝ) (x y : ℚ)
    (u v : ℝ) (ω : Ω) : ℝ × ℝ :=
  ((resid F G x y (s - x * h + u * D) (s - y * h + v * D) ω).1 / r,
    (resid F G x y (s - x * h + u * D) (s - y * h + v * D) ω).2 / r)

/-- `Λ(y) = 1 + log(2 + |y|)`. -/
noncomputable def Lam (y : ℝ) : ℝ := 1 + Real.log (2 + |y|)

/-- `records:eq:outer`. -/
def Outer {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (D r h s C : ℝ) (x y : ℚ) (ω : Ω) : Prop :=
  ∀ u v : ℝ, |(nres F G D r h s x y u v ω).1| + |(nres F G D r h s x y u v ω).2|
    ≤ C * Lam (|u| + |v|)

/-- `records:eq:crude`. -/
def Crude {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (D r h s C θ : ℝ) (k : ℕ) (x y : ℚ)
    (ω : Ω) : Prop :=
  ∀ u v : ℝ, |(nres F G D r h s x y u v ω).1| + |(nres F G D r h s x y u v ω).2|
    ≤ C * θ ^ (9 / 20 : ℝ) * (k + Real.log (2 + (|u| + |v|) / θ ^ (31 / 20 : ℝ)))

/-- `records:eq:small`. -/
def Small {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (D r h s C : ℝ) (x y : ℚ) (ω : Ω) : Prop :=
  ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
    |(nres F G D r h s x y u v ω).1| + |(nres F G D r h s x y u v ω).2| ≤ C

/-- `records:eq:large`, at `ζ`. -/
def Large {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (D r h s M ζ : ℝ) (x y : ℚ) (ω : Ω) : Prop :=
  2 * M ≤ (nres F G D r h s x y ζ ζ ω).1 ∧ 2 * M ≤ (nres F G D r h s x y ζ ζ ω).2

/-- `ε R`, `ε = L^(-10)`. -/
def cut1 (L j : ℕ) : ℚ := dyad j / (L : ℚ) ^ 10

/-- `ζ = -W - ε M`. -/
noncomputable def zeta (L : ℕ) (W M : ℝ) : ℝ := -W - ((L : ℝ) ^ 10)⁻¹ * M

/-- `k = ⌈θ^(-4/3)⌉`. -/
noncomputable def kOf (θ : ℝ) : ℕ := ⌈θ ^ (-(4 / 3) : ℝ)⌉₊

/-- The event of the first piece, at the slope `h`. -/
def First {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (C₆ : ℝ) (L j : ℕ) (h s : ℝ)
    (ω : Ω) : Prop :=
  Outer F G (Dq q (dyad j)) (q (dyad j)) h s C₆ 0 (cut1 L j) ω

/-- The event of the third piece; `r` is the length of the second. -/
def Third {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (C₆ : ℝ) (L j : ℕ) (r : ℚ)
    (h s : ℝ) (ω : Ω) : Prop :=
  Outer F G (Dq q (dyad j)) (q (dyad j)) h s C₆ (cut1 L j + r) (dyad j) ω

/-- The second event of `records:le:trial`: the second and third pieces. -/
def Success {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (C₆ C₇ W M θ : ℝ)
    (L j : ℕ) (r : ℚ) (h s : ℝ) (ω : Ω) : Prop :=
  Crude F G (Dq q (dyad j)) (q (dyad j)) h s C₇ θ (kOf θ) (cut1 L j) (cut1 L j + r) ω ∧
  Small F G (Dq q (dyad j)) (q (dyad j)) h s C₇ (cut1 L j) (cut1 L j + r) ω ∧
  Large F G (Dq q (dyad j)) (q (dyad j)) h s M (zeta L W M) (cut1 L j) (cut1 L j + r) ω ∧
  Third F G q C₆ L j r h s ω

/-- The number of residue classes, line 1547. -/
noncomputable def classes (L : ℕ) : ℕ := ⌈12 * Real.logb 2 (2 + L)⌉₊

/-! ### The steps -/

/-- The reflected family has the same unit function. -/
def ReflectPiece : Prop :=
  Paths.ReflectStmt → ForUnits fun _ _ P F G q =>
    ∃ κ : ℝ, Units P (reflect G) (reflect F) q κ

/-- `records:le:up`, lines 1317 to 1343. -/
def UpPiece : Prop := ForUnits fun _ _ P F _ _ => FamilyIncrease P F ∧ FamilySize P F

/-- `records:eq:tiny`, lines 1393 to 1398: the arithmetic. -/
def TinyPiece : Prop :=
  ForUnits fun _ _ _ _ _ q => ∀ C : ℝ, 0 < C → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ j ∈ scales L,
    (2 : ℝ) ^ (-(L : ℤ)) / (dyad ((L + 1) / 2) : ℝ) + C * Real.sqrt (dyad ((L + 1) / 2)) *
        (L + Real.log (2 + 1 / (dyad ((L + 1) / 2) : ℝ))) ≤ q (dyad j) ∧
    (2 : ℝ) ^ (-(L : ℤ)) ≤ Dq q (dyad j)

/-- `records:le:many`, lines 1357 to 1386. -/
def ManyPiece : Prop :=
  ForUnits fun _ _ P F G q => ∀ K : ℝ, 0 < K → TailAt P F G q K →
    ∀ (m' : ℕ) (ξ : ℝ), 0 < ξ → ∃ (C c C₀ : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ L : ℕ, L₀ ≤ L →
      P {ω | ∃ α β : ℝ, |α| + |β| ≤ (L : ℝ) ^ m' ∧
          ξ * L < ({j : ℕ | j ∈ scales L ∧ ¬ Regular F G q K α β C₀ j ω}.ncard : ℝ)}
        ≤ ENNReal.ofReal (C * Real.exp (-(c * L)))

/-- `records:le:along`, lines 1357 to 1391. -/
def AlongPiece : Prop :=
  ForUnits fun _ _ P F G q => ∀ K : ℝ, 0 < K → ∀ C₀ : ℝ,
    ∃ C₂ C₃ W₀ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧ 1 ≤ W₀ ∧ ∀ᵐ ω ∂P, ∀ (α β : ℝ) (j : ℕ),
    Regular F G q K α β C₀ j ω →
      (∀ a c : ℝ, bigger (resid F G 0 (dyad j) a c ω) ≤ C₂ * q (dyad j) *
          (1 + Real.log (2 + (|a - α| + |c - (α + β * dyad j)|) / Dq q (dyad j)))) ∧
      ∀ (T : ℚ) (c : ℝ), dyad j < T → β = -F 0 T α c ω →
        (∀ p p' : ℝ → ℝ, IsPath F G ω 0 T α c p p' →
          |p (dyad j) - (α + β * dyad j)| ≤ C₂ * Dq q (dyad j) ∧
          |p' (dyad j) - β| ≤ C₂ * q (dyad j)) ∧
        ∀ w : ℝ, W₀ ≤ w →
          F 0 T α c ω - C₃ * (1 + w) * q (dyad j) ≤ F 0 T (α - w * Dq q (dyad j)) c ω

/-- The first crossing: it is attained, and it is a measurable function of the data of the
farther portion (lines 1408 to 1413 and 1455). -/
def CrossStmt : Prop :=
  ForUnits fun _ _ P F G q => ∀ R T : ℚ, 0 < R → R < T → ∀ A₀ : ℝ,
    (∀ᵐ ω ∂P, ∀ s b : ℝ,
      {x : ℝ | s - A₀ * Dq q R ≤ x + R * F R T x b ω}.Nonempty ∧
      BddBelow {x : ℝ | s - A₀ * Dq q R ≤ x + R * F R T x b ω} ∧
      x0 F q A₀ R T s b ω + R * F R T (x0 F q A₀ R T s b ω) b ω = s - A₀ * Dq q R) ∧
    ∃ X : ℝ × ℝ × MapData → ℝ, Measurable X ∧
      ∀ᵐ ω ∂P, ∀ s b : ℝ, X (s, b, dataOf F G R T ω) = x0 F q A₀ R T s b ω

/-- The first crossing, from the two statements on maps. -/
def CrossPiece : Prop := EvMeasurableStmt → DataStmt → CrossStmt

/-- `records:le:tailcond`, lines 1426 to 1452. `ω` is the left side, `ω'` the right side.
`records:le:along` is used on both sides (on the left for `eq:loss`), so the reflected family
needs its units too. -/
def TailCondPiece : Prop :=
  AlongPiece → CrossStmt → ForUnits fun _ _ P F G q =>
    (∃ κ' : ℝ, Units P (reflect G) (reflect F) q κ') → ∀ K₁ K₂ : ℝ, 0 < K₁ → 0 < K₂ → ∀ C₀ : ℝ,
    ∃ A₀ C₄ c₀ : ℝ, 0 < A₀ ∧ 1 ≤ C₄ ∧ 0 < c₀ ∧ ∀ᵐ ω ∂P, ∀ᵐ ω' ∂P,
    ∀ (j : ℕ) (T₁ T₂ : ℚ) (a b s z : ℝ), dyad j < T₁ → dyad j < T₂ →
      s ≤ z → z - s ≤ Dq q (dyad j) →
      G (-T₁) 0 a z ω ≤ G (-T₁) 0 a s ω + q (dyad j) →
      Variance.RunMax (fun y => G (-T₁) 0 a y ω + F 0 T₂ y b ω') z →
      Regular (reflect G) (reflect F) q K₁ s (-G (-T₁) 0 a s ω) C₀ j ω →
      Regular F G q K₂ z (-F 0 T₂ z b ω') C₀ j ω' →
      TailCond F q A₀ c₀ C₄ (dyad j) T₂ s b ω'

/-- The indices `J` of lines 1455 to 1475. `κs` does not depend on `θ`. -/
def JsetPiece : Prop :=
  ForUnits fun _ _ P F G q => ∃ κs p₀ η Cs : ℝ, 0 < κs ∧ 0 < p₀ ∧ p₀ ≤ 1 ∧ 0 < η ∧ 0 < Cs ∧
    ∀ θ : ℚ, 0 < θ → θ ≤ 1 / 4 → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ J : Finset ℕ, J ⊆ scales L ∧ κs * L ≤ J.card ∧ ∀ j ∈ J, ∃ (l : ℚ) (u v : ℝ), 0 < l ∧
        θ / 2 ≤ kOf θ * l / dyad j ∧ (kOf θ : ℚ) * l / dyad j ≤ θ ∧ η ≤ u + v ∧
        |u| + |v| ≤ Cs ∧ Pulse P F G l (u * q l) (v * q l) p₀

/-- `records:eq:outer`, lines 1482 to 1485: the first piece, conditionally on the farther
portion, and the third piece. The two map statements make the event at the random slope a
function of the two independent spatial portions. -/
def OuterPiece : Prop :=
  EvMeasurableStmt → DataStmt → CrossStmt → ForUnits fun _ _ P F G q =>
    ∃ C₆ C : ℝ, 0 < C₆ ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ j ∈ scales L,
    (∀ (T : ℚ) (A₀ s b : ℝ), dyad j < T →
      P {ω | ¬ First F G q C₆ L j (h0 F q A₀ (dyad j) T s b ω) s ω}
        ≤ ENNReal.ofReal (C * Real.exp (-(L : ℝ) ^ 2))) ∧
    ∀ (r : ℚ) (h s : ℝ), 0 < r → r ≤ dyad j / 4 →
      ENNReal.ofReal (9 / 10) ≤ P {ω | Third F G q C₆ L j r h s ω}

/-- The second event of `records:le:trial`, lines 1490 to 1509. -/
def SuccessPiece : Prop :=
  Paths.HighStmt → ForUnits fun _ _ P F G q => ∀ C₆ p₀ η Cs : ℝ,
    0 < C₆ → 0 < p₀ → p₀ ≤ 1 → 0 < η → 0 < Cs →
    (∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ j ∈ scales L, ∀ (r : ℚ) (h s : ℝ), 0 < r → r ≤ dyad j / 4 →
      ENNReal.ofReal (9 / 10) ≤ P {ω | Third F G q C₆ L j r h s ω}) →
    ∃ C₇ Wsep : ℝ, 0 < C₇ ∧ ∀ W M : ℝ, Wsep ≤ W → 0 < M → ∃ θ₀ : ℝ, 0 < θ₀ ∧
    ∀ θ : ℚ, 0 < θ → (θ : ℝ) ≤ θ₀ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ j ∈ scales L,
    ∀ (l : ℚ) (u v h s : ℝ), 0 < l → θ / 2 ≤ kOf θ * l / dyad j →
      (kOf θ : ℚ) * l / dyad j ≤ θ → η ≤ u + v → |u| + |v| ≤ Cs →
      Pulse P F G l (u * q l) (v * q l) p₀ →
      ENNReal.ofReal (p₀ ^ kOf θ / 3)
        ≤ P {ω | Success F G q C₆ C₇ W M θ L j (kOf θ * l) h s ω}

/-- Step 1 of `records:le:trial`, lines 1512 to 1530. `C₉` does not depend on `W`, `M`, `θ`. -/
def UpperPiece : Prop :=
  ForUnits fun _ _ P F G q => ∀ A₀ c₀ C₄ C₆ C₇ : ℝ, 0 < A₀ → 0 < c₀ → 1 ≤ C₄ → 0 < C₆ → 0 < C₇ →
    ∃ C₉ : ℝ, 0 < C₉ ∧ ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℚ, 0 < θ → (θ : ℝ) ≤ θ₀ →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ j ∈ scales L, ∀ᵐ ω ∂P, ∀ (r T : ℚ) (s b : ℝ),
      θ / 2 ≤ r / dyad j → r / dyad j ≤ θ → dyad j < T →
      let h := h0 F q A₀ (dyad j) T s b ω
      First F G q C₆ L j h s ω →
      Crude F G (Dq q (dyad j)) (q (dyad j)) h s C₇ θ (kOf θ) (cut1 L j) (cut1 L j + r) ω →
      Small F G (Dq q (dyad j)) (q (dyad j)) h s C₇ (cut1 L j) (cut1 L j + r) ω →
      Third F G q C₆ L j r h s ω →
      TailCond F q A₀ c₀ C₄ (dyad j) T s b ω →
      ∀ e : ℝ, 0 ≤ e → e ≤ (2 : ℝ) ^ (-(L : ℤ)) / Dq q (dyad j) →
        (F 0 T (s + e * Dq q (dyad j)) b ω - h) / q (dyad j) ≤ C₉

/-- Step 2 of `records:le:trial`, lines 1532 to 1545. -/
def LowerPiece : Prop :=
  ForUnits fun _ _ P F G q => ∀ A₀ c₀ C₄ C₆ C₉ C₃ Wmin : ℝ,
    0 < A₀ → 0 < c₀ → 1 ≤ C₄ → 0 < C₆ → 0 < C₉ → 0 < C₃ →
    ∃ W M : ℝ, Wmin ≤ W ∧ 0 < W ∧ 0 < M ∧ ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℚ, 0 < θ → (θ : ℝ) ≤ θ₀ →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ j ∈ scales L, ∀ᵐ ω ∂P, ∀ (r T : ℚ) (s b : ℝ),
      θ / 2 ≤ r / dyad j → r / dyad j ≤ θ → dyad j < T →
      let h := h0 F q A₀ (dyad j) T s b ω
      First F G q C₆ L j h s ω →
      Large F G (Dq q (dyad j)) (q (dyad j)) h s M (zeta L W M) (cut1 L j) (cut1 L j + r) ω →
      Third F G q C₆ L j r h s ω →
      TailCond F q A₀ c₀ C₄ (dyad j) T s b ω →
      C₉ + 1 + C₃ * (1 + W) < (F 0 T (s - W * Dq q (dyad j)) b ω - h) / q (dyad j)

/-- The repeated trials, lines 1547 to 1549: independence of the pieces at separated scales. -/
def CountPiece : Prop :=
  EvMeasurableStmt → DataStmt → CrossStmt → ForUnits fun _ _ P F G q =>
    ∀ A₀ c₀ C₄ C₆ C₇ W M θ p : ℝ,
    0 < θ → θ ≤ 1 / 4 → 0 < p → p ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ (J : Finset ℕ), J ⊆ scales L →
    ∀ (r : ℕ → ℚ), (∀ j ∈ J, 0 < r j ∧ r j ≤ dyad j / 4) →
    ∀ (T : ℚ) (s b : ℝ), (∀ j ∈ J, dyad j < T) →
    (∀ j ∈ J, ∀ h : ℝ,
      ENNReal.ofReal p ≤ P {ω | Success F G q C₆ C₇ W M θ L j (r j) h s ω}) →
    ∀ n : ℕ, P {ω | n ≤ {j : ℕ | j ∈ J ∧ TailCond F q A₀ c₀ C₄ (dyad j) T s b ω}.ncard ∧
        ∀ j ∈ J, TailCond F q A₀ c₀ C₄ (dyad j) T s b ω →
          ¬ Success F G q C₆ C₇ W M θ L j (r j) (h0 F q A₀ (dyad j) T s b ω) s ω}
      ≤ ENNReal.ofReal (classes L * (1 - p) ^ ((n : ℝ) / classes L))

/-- The sum of the errors, lines 1546 to 1550: the arithmetic. -/
def EndPiece : Prop :=
  ∀ κs p C c₁ : ℝ, 0 < κs → 0 < p → p ≤ 1 → 0 < C → 0 < c₁ →
    ∃ (c C' : ℝ) (L₀ : ℕ), 0 < c ∧ 0 < C' ∧ ∀ L : ℕ, L₀ ≤ L →
      classes L * (1 - p) ^ ((⌈3 * κs * L / 4⌉₊ : ℝ) / classes L)
        + C * L * Real.exp (-(L : ℝ) ^ 2) + C * Real.exp (-(c₁ * L))
      ≤ C' * Real.exp (-(c * L / Real.log (2 + L)))

/-- Analytic sets are measurable for every finite measure. -/
def AnalyticPiece : Prop :=
  ∀ (α : Type) [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A : Set α), AnalyticSet A → NullMeasurableSet A μ

/-- From the family to the law of one map: the increase. -/
def TransferIncreasePiece : Prop :=
  AnalyticPiece → EvMeasurableStmt → DataStmt → ForUnits fun _ _ P F G _ =>
    FamilyIncrease P F → Variance.NeedNearIncrease (mapLaw P F G)

/-- From the family to the laws of two maps: the running maxima (line 1295, and line 1312,
"conditioning here is implemented by product measure"). -/
def TransferRecordsPiece : Prop :=
  AnalyticPiece → EvMeasurableStmt → DataStmt → ForUnits fun _ _ P F G _ =>
    FamilyRecords P F G → Variance.NeedRecords (mapLaw P F G)

/-! ### The theorem of section 8 -/

/-- `records:th:main` and `records:le:up` for every family with a unit function. -/
def FamilyStmt : Prop := ForUnits fun _ _ P F G _ => FamilyRecords P F G

/-- What section 8 gives to section 9: both orientations. -/
def MainStmt (𝓜 : Set Model) : Prop :=
  Variance.ForBoth 𝓜 Variance.NeedNearIncrease ∧ Variance.ForBoth 𝓜 Variance.NeedRecords

end ArwHyper.RunningMaxima
