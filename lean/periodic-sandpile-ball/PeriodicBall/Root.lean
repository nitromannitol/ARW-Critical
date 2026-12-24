import PeriodicBall.Statements
import LaplacianGrowth.Potential.GreenAsymptotics
import LaplacianGrowth.Potential.GreenAsymptoticsPlane
import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Potential.PotentialKernel

/-!
# Periodic sandpiles with a ball as limit: the rows and the root

Each row of the plan is a proposition `RowNN`. No row is proved here. The two theorems at the end
show that the rows give the main statement and the cell bounds. Row 5 follows from rows 8, 12, 13, 24
and 25 and is proved here, which also tests their types. Line numbers are lines of
`supplementary/abelian-sandpile/spherical.tex` (commit fe0363d; AI-generated text, unverified);
"log lines" are lines of the refinement with the logarithmic error (AI-generated text, unverified).
The square-root bounds (rows 12 and 13) are only a first crude step.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

noncomputable section

variable {d : ℕ}

/-! ## The auxiliary rule (lines 310-327) -/

/-- `b_i` for a cell that has sent `p` particles. -/
def bitR (p : ℤ) (i : Dir d) : ℤ := if (idx i : ℤ) < p % (2 * d : ℤ) then 1 else 0

/-- `q`, the number of full cycles. -/
def full (F : Cell d → ℤ) (x : Cell d) : ℤ := F x / (2 * d : ℤ)

/-- `v_i = q + b_i`, the number of particles sent in direction `i`. -/
def sent (p : ℤ) (i : Dir d) : ℤ := p / (2 * d : ℤ) + bitR p i

/-- The current height `h = a + J - F` for the input `a` (eq:counts). -/
def height (a F : Cell d → ℤ) (x : Cell d) : ℤ :=
  a x + (∑ i : Dir d, sent (F (x + step i)) (opp i)) - F x

/-- A finite run: a cell with more than `K` particles may send one. -/
inductive Run (a : Cell d → ℤ) : (Cell d → ℤ) → Prop
  | zero : Run a 0
  | send {F : Cell d → ℤ} (r : Run a F) (x : Cell d) (h : (bigK d : ℤ) < height a F x) :
      Run a (F + Pi.single x 1)

/-- A finished run. -/
structure Done (a F : Cell d → ℤ) : Prop where
  run : Run a F
  stop : ∀ x, height a F x ≤ bigK d

/-- The divergence error `E` of (eq:div). -/
def errE (F : Cell d → ℤ) (x : Cell d) : ℤ :=
  ∑ i : Dir d, (bitR (F x) i - bitR (F (x - step i)) i)

/-! ## The graph: inputs, odometers, Laplacian (lines 329-349 and 511-534) -/

/-- The counts of (eq:encode); `t` is the number of initial topplings of the hubs. -/
def encode (t F : Cell d → ℤ) : Vertex d → ℤ
  | (x, .H) => t x + full F x
  | (x, .A i _) => sent (F x) i
  | (x, .B i _ _) => sent (F x) i

/-- `[a]`: `a x` chips on each ordinary vertex of the cell `x`, none on hubs. -/
def cellInput (a : Cell d → ℤ) : Vertex d → ℤ := fun v => if v.2 = .H then 0 else a v.1

/-- `n δ₀` on the cells. -/
def point (n : ℕ) : Cell d → ℤ := Pi.single 0 (n : ℤ)

/-- `c` on the cells of `E_ℓ`, zero elsewhere. -/
def onBall (ℓ : ℕ) (c : ℤ) : Cell d → ℤ := fun x => if ‖cellPoint x‖ ≤ ℓ then c else 0

/-- `L f(v) = Σ_{w ∼ v} (f w - f v)`. -/
def lapG (Γ : DetectorGraphs d) (f : Vertex d → ℤ) (v : Vertex d) : ℤ :=
  (∑ᶠ w ∈ (graph Γ).neighborSet v, f w) - (deg Γ v : ℤ) * f v

/-- The outer neighbours of a set of vertices. -/
def outer (Γ : DetectorGraphs d) (A : Set (Vertex d)) : Set (Vertex d) :=
  {w | w ∉ A ∧ ∃ v ∈ A, (graph Γ).Adj v w}

/-- The signed inputs `n δ₀ + p` of lines 536-550: `|p| ≤ (D + 1) 1_{E_ℓ}`, `ℓ ≤ A log n`. -/
def Signed (A : ℝ) (n ℓ : ℕ) (p : Cell d → ℤ) : Prop :=
  1 ≤ ℓ ∧ (ℓ : ℝ) ≤ A * Real.log n ∧ ∀ x, |p x| ≤ onBall ℓ ((bigD d : ℤ) + 1) x

/-! ## The lattice side (lines 392-444) -/

/-- The Green function of the text, with `L g = -δ₀` for the mean-value Laplacian. -/
def gfun (d : ℕ) (x : Cell d) : ℝ := 2 * d * zdGreen d x

/-- `g * f` for `f` of finite support. -/
def conv (f : Cell d → ℤ) (x : Cell d) : ℝ := ∑ᶠ y, gfun d (x - y) * (f y : ℝ)

/-- `R = (n / (K ω_d))^(1/d)`. -/
def rn (d n : ℕ) : ℝ := ((n : ℝ) / bigK d / unitBallVolume d) ^ (1 / (d : ℝ))

/-- The cell `s e_0`. -/
def axisCell (d : ℕ) (s : ℤ) : Cell d := fun i => if i.val = 0 then s else 0

/-- `γ(x) = |x|² + m g(x) - c_R`, zero at `⌊R⌋ e_0`, with `m = n/K`. -/
def gam (d n : ℕ) (x : Cell d) : ℝ :=
  ‖cellPoint x‖ ^ 2 + (n : ℝ) / bigK d * gfun d x -
    (‖cellPoint (axisCell d ⌊rn d n⌋)‖ ^ 2 +
      (n : ℝ) / bigK d * gfun d (axisCell d ⌊rn d n⌋))

/-- The radial main part of `γ` (lines 436-439), with `m = ω_d R^d`. -/
def profile (d : ℕ) (R s : ℝ) : ℝ :=
  if d = 2 then s ^ 2 - 2 * R ^ 2 * Real.log s
  else s ^ 2 + 2 * R ^ d * s ^ (2 - (d : ℝ)) / ((d : ℝ) - 2)

/-- `R_N = (N / (D K ω_d))^(1/d)`, the radius of S4. -/
def cellRad (d N : ℕ) : ℝ :=
  ((N : ℝ) / ((bigD d * bigK d : ℕ) * unitBallVolume d)) ^ (1 / (d : ℝ))

/-- The conclusion of S4 for one odometer of a source in the cell zero. -/
def CellBound (C : ℝ) (N : ℕ) (u : Vertex d → ℤ) : Prop :=
  ∀ (x : Cell d) (k' : Kind d),
    (‖cellPoint x‖ < cellRad d N - C * Real.log (2 + cellRad d N) → 0 < u (x, k')) ∧
    (0 < u (x, k') → ‖cellPoint x‖ ≤ cellRad d N + C * Real.log (2 + cellRad d N))

/-- `G_A(x, y)`, the Green function killed outside `A`, with `-L G_A(x, ·) = δ_x` in `A`. -/
def gkill (d : ℕ) (A : Set (Cell d)) (x y : Cell d) : ℝ := 2 * d * (zdKilledGreen d A x y).toReal

/-- The translation of a finished sandpile (lines 295-298 and 365-369). -/
def ShiftPile : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Γ : DetectorGraphs d, ∀ (z : Cell d) (s : Vertex d) (N : ℕ)
    (u : Vertex d → ℤ),
    Pile Γ (source s N) u → Pile Γ (source (shift z s) N) (fun v => u (shift (-z) v))

/-! ## The rows -/

/-- Row 1 (lines 416-424, 551-563): the two convolutions. Uses rows 6, 8. -/
def Row01 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ A : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (∀ F : Cell d → ℤ, (Function.support F).Finite →
      ((Function.support F).ncard : ℝ) ≤ A * ((n : ℝ) / bigK d) → ∀ x,
        |conv (errE F) x| ≤ C * rn d n ∧
        (zd d).laplacian (conv (errE F)) x = -(2 * d * (errE F x : ℝ))) ∧
    (∀ (ℓ : ℕ) (p : Cell d → ℤ), Signed A n ℓ p → ∀ x,
      (zd d).laplacian (conv p) x = -(2 * d * (p x : ℝ)) ∧
      (‖cellPoint x‖ ≤ A * n → |conv p x| ≤ C * (ℓ : ℝ) ^ d * Real.log (2 + n)))

/-- Row 2 (lines 436-439): the radial profile grows at least and at most quadratically at `R`. -/
def Row02 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R →
    (∀ s : ℝ, 0 < s → (s - R) ^ 2 ≤ profile d R s - profile d R R) ∧
    (∀ s ∈ Set.Icc (R - 1) (R + 1), profile d R s - profile d R R ≤ C * (s - R) ^ 2)

/-- Row 3 (lines 427-443): the bounds (eq:rad) and the inner ball. Uses rows 2, 6, 18. -/
def Row03 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C c : ℝ, ∃ n₀ : ℕ, 0 < c ∧ ∀ n ≥ n₀, ∀ x : Cell d,
    (zd d).laplacian (gam d n) x = 2 * d * (1 - (n : ℝ) / bigK d * (if x = 0 then 1 else 0)) ∧
    -C ≤ gam d n x ∧
    (|‖cellPoint x‖ - rn d n| ≤ 1 → |gam d n x| ≤ C) ∧
    (‖cellPoint x‖ ≤ rn d n → c * (rn d n - ‖cellPoint x‖) ^ 2 - C ≤ gam d n x) ∧
    (‖cellPoint x‖ < rn d n / 3 → rn d n ^ 2 / 4 ≤ gam d n x)

/-- Row 4 (lines 574-603): redistribution, (eq:move). Uses row 7, and of `Γ` that it is a simple
graph (the internal edges cancel in the sum over a cell). -/
def Row04 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ A : ℝ, ∃ n₀ : ℕ, ∀ Γ : DetectorGraphs d, ∀ n ≥ n₀,
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ (ℓ : ℝ) ≤ A * Real.log n ∧
    ∀ κ : Kind d, κ ≠ .H → ∃ fp fm : Vertex d → ℤ,
      (∀ v : Vertex d, (ℓ : ℝ) < ‖cellPoint v.1‖ → fp v = 0 ∧ fm v = 0) ∧
      (∀ v, source (0, κ) (bigD d * n) v + lapG Γ fp v ≤
        cellInput (point n + onBall ℓ ((bigD d : ℤ) + 1)) v) ∧
      (∀ v, cellInput (point n + onBall ℓ (-((bigD d : ℤ) + 1))) v + lapG Γ fm v ≤
        source (0, κ) (bigD d * n) v)

/-- Row 5 (lines 536-550, 565-568; log lines 49-50): (eq:uniform) with the logarithmic error. Proved
below from rows 8, 12, 13, 24, 25. -/
def Row05 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ A : ℝ, ∃ c C : ℝ, ∃ n₀ : ℕ, 0 < c ∧ ∀ n ≥ n₀, ∀ ℓ : ℕ, 1 ≤ ℓ →
    (ℓ : ℝ) ≤ A * Real.log n → ∀ s : ℤ, |s| = 1 → ∀ F : Cell d → ℤ,
      Done (point n + onBall ℓ (s * ((bigD d : ℤ) + 1))) F → ∀ (x : Cell d) (k' : Kind d),
        (‖cellPoint x‖ ≤ rn d n / 3 → c * rn d n ^ 2 ≤ (encode 0 F (x, k') : ℝ)) ∧
        (‖cellPoint x‖ < rn d n - C * Real.log (2 + rn d n) → 1 ≤ encode 0 F (x, k')) ∧
        (rn d n + C * Real.log (2 + rn d n) < ‖cellPoint x‖ → encode 0 F (x, k') = 0)

/-- Row 6 (lines 407-416): the Green function, from the library's `zdGreen`. Uses row 18. -/
def Row06 : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∀ x : Cell d,
    (zd d).laplacian (gfun d) x = -(if x = 0 then 2 * (d : ℝ) else 0)) ∧
  (∃ c C : ℝ, ∀ x : Cell 2, x ≠ 0 →
    |gfun 2 x + 2 / Real.pi * Real.log ‖cellPoint x‖ - c| ≤ C * ‖cellPoint x‖ ^ (-(2 : ℝ))) ∧
  (∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, ∀ x : Cell d, x ≠ 0 →
    |gfun d x - 2 * ‖cellPoint x‖ ^ (2 - (d : ℝ)) / (((d : ℝ) - 2) * unitBallVolume d)| ≤
      C * ‖cellPoint x‖ ^ (-(d : ℝ))) ∧
  (∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ (z : Cell d) (i : Dir d),
    |gfun d z - gfun d (z - step i)| ≤ C * (1 + ‖cellPoint z‖) ^ (1 - (d : ℝ))) ∧
  (∃ C : ℝ, ∀ x : Cell 2, |gfun 2 x| ≤ C * Real.log (2 + ‖cellPoint x‖)) ∧
  (∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, ∀ x : Cell d, |gfun d x| ≤ C)

/-- Row 7 (lines 229-298): S1, the hub, and one outer neighbour of an ordinary vertex in each
direction. Of `Γ` it uses the degrees and that it is the same in every cell. -/
def Row07 : Prop :=
  GraphFacts ∧ ∀ d : ℕ, 2 ≤ d → ∀ Γ : DetectorGraphs d,
    (∀ v w : Vertex d, (graph Γ).Adj v w → w.1 = v.1 ∨ ∃ s : Dir d, w.1 = v.1 + step s) ∧
    (∀ (x : Cell d) (w : Vertex d), (graph Γ).Adj (x, .H) w ↔ w.1 = x ∧ w.2 ≠ .H) ∧
    (∀ v : Vertex d, v.2 ≠ .H → ∀ s : Dir d, ∃! w, (graph Γ).Adj v w ∧ w.1 = v.1 + step s)

/-- Row 8 (lines 310-327, 399-405, 525-527, 551-555): the rule for any input. -/
def Row08 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ a F : Cell d → ℤ, Run a F → ∀ x, 0 ≤ F x) ∧
    (∀ a : Cell d → ℤ, (Function.support a).Finite →
      (∃ F, Done a F) ∧ ∀ F, Run a F →
        (∀ x, 0 < F x → (bigK d : ℤ) ≤ height a F x) ∧
        {x | 0 < F x}.Finite ∧
        (bigK d : ℤ) * {x | 0 < F x}.ncard ≤ ∑ᶠ x, max (a x) 0 ∧
        (∀ x, 0 < F x → ∃ y, 0 < a y ∧ ‖cellPoint (x - y)‖ ≤ ({z | 0 < F z}.ncard : ℝ))) ∧
    (∀ (a F : Cell d → ℤ) (x : Cell d),
      (zd d).laplacian (fun y => (full F y : ℝ)) x = (height a F x - a x + errE F x : ℤ) ∧
      |errE F x| ≤ 2 * d)

/-- Row 9 (lines 329-349, 361-363, 528-534): the heights of (eq:encode) at every stage, and the
stability of a finished run. Uses rows 7, 8. -/
def Row09 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Γ : DetectorGraphs d, ∀ a F : Cell d → ℤ,
    (∀ x, chips Γ (cellInput a) (encode 0 F) (x, .H) =
      6 * d * (2 * d + 1) * (F x % (2 * d : ℤ))) ∧
    (∀ (x : Cell d) (i : Dir d) (l : Label d), chips Γ (cellInput a) (encode 0 F) (x, .A i l) =
      height a F x + F x % (2 * d : ℤ) - (2 * d + 1) * bitR (F x) i) ∧
    (∀ (x : Cell d) (i : Dir d) (l : Label d) (j : Dir d),
      |chips Γ (cellInput a) (encode 0 F) (x, .B i l j) -
        (height a F x + F x % (2 * d : ℤ) - (2 * d + 1) * bitR (F x) i)| ≤ 2 * d) ∧
    (∀ n : ℕ, chips Γ (source (0, .H) (bigD d * n)) (encode (point n) F) =
      chips Γ (cellInput (point n)) (encode 0 F)) ∧
    (Done a F → Stable Γ (cellInput a) (encode 0 F))

/-- Row 10 (lines 351-359): one send is simulated by legal topplings. Uses rows 9, 11. -/
def Row10 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Γ : DetectorGraphs d,
    (∀ a F : Cell d → ℤ, Run a F → Legal Γ (cellInput a) (encode 0 F)) ∧
    (∀ (n : ℕ) (F : Cell d → ℤ), Run (point n) F →
      Legal Γ (source (0, .H) (bigD d * n)) (encode (point n) F))

/-- Row 11 (lines 365-368, 486-488, 620, 624, 628): least action for chips of either sign, with a
test function of any support. -/
def Row11 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Γ : DetectorGraphs d,
    (∀ σ u : Vertex d → ℤ, Legal Γ σ u → ∀ v, 0 ≤ u v) ∧
    (∀ σ u w : Vertex d → ℤ, Legal Γ σ u → (∀ v, 0 ≤ w v) → Stable Γ σ w → ∀ v, u v ≤ w v) ∧
    (∀ σ w : Vertex d → ℤ, (Function.support w).Finite → (∀ v, 0 ≤ w v) → Stable Γ σ w →
      ∃ u, Pile Γ σ u ∧ ∀ v, u v ≤ w v) ∧
    (∀ σ u u' : Vertex d → ℤ, Pile Γ σ u → Pile Γ σ u' → u = u') ∧
    (∀ σ σ' u u' : Vertex d → ℤ, (∀ v, σ v ≤ σ' v) → Pile Γ σ u → Pile Γ σ' u' →
      ∀ v, u v ≤ u' v)

/-- Row 12 (lines 445-466, 554-566): the crude bound on the shell and beyond, for signed inputs.
Uses rows 1, 3, 8, 18. -/
def Row12 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ A : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ℓ : ℕ) (p : Cell d → ℤ), Signed A n ℓ p → ∀ F, Done (point n + p) F → ∀ x,
      rn d n - 1 ≤ ‖cellPoint x‖ → (full F x : ℝ) ≤ C * rn d n

/-- Row 13 (lines 468-478, 567-568): partial cycles. Uses row 8. -/
def Row13 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ A C₁ : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ℓ : ℕ) (p : Cell d → ℤ), Signed A n ℓ p → ∀ F, Done (point n + p) F →
      (∀ x, rn d n - 1 ≤ ‖cellPoint x‖ → (full F x : ℝ) ≤ C₁ * rn d n) →
      ∀ x, 0 < F x → ‖cellPoint x‖ < rn d n + C * √(rn d n)

/-- Row 14 (lines 370-371, 480-494; log line 77): the cell bounds for a source at the hub, large `N`.
Uses rows 8, 9, 10, 11, 12, 13, 24, 25. -/
def Row14 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ Γ : DetectorGraphs d,
    ∀ N ≥ N₀, ∀ u : Vertex d → ℤ, Pile Γ (source (0, .H) N) u → CellBound C N u

/-- Row 15 (lines 606-632; log line 77): a source at an ordinary vertex: a finite stabilizer at the
multiples of `D`, and the cell bounds for large `N`. Uses rows 4, 5, 7, 8, 9, 10, 11, 19. -/
def Row15 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ Γ : DetectorGraphs d,
    (∀ κ : Kind d, κ ≠ .H → ∀ n ≥ N₀, ∃ w : Vertex d → ℤ, (Function.support w).Finite ∧
      (∀ v, 0 ≤ w v) ∧ Stable Γ (source (0, κ) (bigD d * n)) w) ∧
    (∀ κ : Kind d, κ ≠ .H → ∀ N ≥ N₀, ∀ u : Vertex d → ℤ, Pile Γ (source (0, κ) N) u →
      CellBound C N u)

/-- Row 16 (lines 490-495): from the cells to the Hausdorff distance. -/
def Row16 : Prop := CellBounds → BallLimit

/-- Row 17 (lines 107-109, 301-303, 495-497): the limit set and the numbers for `d = 2`. Uses
row 7. -/
def Row17 : Prop := LimitSet ∧ RankTwo

/-- Row 18 (line 440): the library's minimum principle on `ℤ^d`, as rows 3 and 12 use it. -/
def Row18 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ A : Set (Cell d), A.Finite → A.Nonempty → ∀ f : Cell d → ℝ,
    (∀ x ∈ A, (zd d).laplacian f x ≤ 0) → ∀ x ∈ A, ∃ y ∈ (zd d).outerBoundary A, f y ≤ f x

/-- Row 19 (lines 607-615): the minimum principle on the graph. Uses rows 7, 18, and of `Γ` that it
is a simple graph. -/
def Row19 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Γ : DetectorGraphs d, ∀ A : Set (Vertex d), A.Finite → A.Nonempty →
    ∀ W : Vertex d → ℤ, (∀ v ∈ A, lapG Γ W v ≤ 0) → ∀ x ∈ A, ∃ y ∈ outer Γ A, W y ≤ W x

/-- Row 20 (lines 365-369, 485-488, 620): S2 and the translation. Uses rows 7, 8, 9, 10, 11, 15.
The translation uses that `Γ` is the same in every cell. -/
def Row20 : Prop := PileExistsUnique ∧ ShiftPile

/-- Row 21 (log line 11): the killed Green function, from the library's `zdKilledGreen`. -/
def Row21 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ A : Set (Cell d), A.Finite →
    (∀ x y, gkill d A x y = gkill d A y x) ∧
    (∀ x y, y ∉ A → gkill d A x y = 0) ∧
    (∀ x ∈ A, ∀ y ∈ A, (zd d).laplacian (gkill d A x) y = -(if y = x then 2 * (d : ℝ) else 0))

/-- Row 22 (log lines 18-38, (2) and (3)): the pointwise bounds by the image charge. `A` lies in the
ball of radius `L`, and `t = 1 + L - |x|`, `r = |y - x|`. Uses rows 6, 18, 21, and on the way
`g > 0` everywhere for `d ≥ 3` (log line 28), which follows from rows 6 and 18. -/
def Row22 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ L : ℝ, 2 ≤ L → ∀ A : Set (Cell d), A.Finite →
    (∀ y ∈ A, ‖cellPoint y‖ < L) → ∀ x ∈ A, ∀ y : Cell d,
      let t : ℝ := 1 + L - ‖cellPoint x‖
      let r : ℝ := ‖cellPoint (y - x)‖
      (t ≤ r → gkill d A x y ≤ C * t * r ^ (1 - (d : ℝ))) ∧
      (r < t → 3 ≤ d → gkill d A x y ≤ C * (1 + r) ^ (2 - (d : ℝ))) ∧
      (r < t → d = 2 → gkill d A x y ≤ C * (1 + Real.log (2 * t / (1 + r))))

/-- Row 23 (log lines 12-16 and 40-47, (1)): the summed first differences. Uses rows 21, 22. -/
def Row23 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ L : ℝ, 2 ≤ L → ∀ A : Set (Cell d), A.Finite →
    (∀ y ∈ A, ‖cellPoint y‖ < L) → ∀ x ∈ A,
      let t : ℝ := 1 + L - ‖cellPoint x‖
      ∑ᶠ y, ∑ i : Dir d, |gkill d A x (y + step i) - gkill d A x y| ≤ C * t * Real.log (2 + L / t)

/-- Row 24 (log lines 51-69): the first application, the inner bounds. The text has `|x| < R / 2`.
Uses rows 3, 8, 18, 21-23. -/
def Row24 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ A : ℝ, ∃ c C : ℝ, ∃ n₀ : ℕ, 0 < c ∧ ∀ n ≥ n₀,
    ∀ (ℓ : ℕ) (p : Cell d → ℤ), Signed A n ℓ p → ∀ F, Done (point n + p) F → ∀ x,
      (‖cellPoint x‖ ≤ rn d n / 2 → c * rn d n ^ 2 ≤ (full F x : ℝ)) ∧
      (‖cellPoint x‖ < rn d n - C * Real.log (2 + rn d n) → 0 < full F x)

/-- Row 25 (log lines 71-75): the second application, the outer bound from the crude one. Uses rows
3, 8, 13, 18, 21-23. -/
def Row25 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ A C₁ : ℝ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ℓ : ℕ) (p : Cell d → ℤ), Signed A n ℓ p → ∀ F, Done (point n + p) F →
      (∀ x, 0 < F x → ‖cellPoint x‖ < rn d n + C₁ * √(rn d n)) →
      ∀ x, 0 < F x → ‖cellPoint x‖ < rn d n + C * Real.log (2 + rn d n)

/-- Row 26 (log line 5, the small `N`): finitely many `N`, kinds and choices of `Γ`, so a larger `C`
serves. Uses row 11. -/
def Row26 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ N₀ : ℕ, ∃ C : ℝ, ∀ Γ : DetectorGraphs d, ∀ k : Kind d, ∀ N < N₀,
    ∀ u : Vertex d → ℤ, Pile Γ (source (0, k) N) u → CellBound C N u

/-- Row 27 (lines 243-245): the example of the detector graphs is `i`-regular. -/
def Row27 : Prop := ExampleRegular

/-! The library statements that rows 6, 18 and 19 rest on. -/

example := @GreenAsymptotics.greenasymp_ge_three
example := @GreenAsymptotics.greenasymp_two
example := @KilledGreen.laplacian_zdGreen_all
example := @zd_discreteMP
example := @Digraph.outerBoundary_nonempty_and_exists_le

/-! ## The joining -/

theorem row05_of (h8 : Row08) (h12 : Row12) (h13 : Row13) (h24 : Row24) (h25 : Row25) : Row05 := by
  intro d hd A
  obtain ⟨C₁, n₁, h₁⟩ := h12 d hd A
  obtain ⟨C₂, n₂, h₂⟩ := h13 d hd A C₁
  obtain ⟨C₃, n₃, h₃⟩ := h25 d hd A C₂
  obtain ⟨c, C₄, n₄, hc, h₄⟩ := h24 d hd A
  refine ⟨c, max C₃ C₄, max (max n₁ n₂) (max n₃ n₄), hc, fun n hn ℓ hℓ hℓA s hs F hF x k' => ?_⟩
  have hn₁ : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn₃ : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn₄ : n₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hp : Signed A n ℓ (onBall (d := d) ℓ (s * ((bigD d : ℤ) + 1))) := by
    refine ⟨hℓ, hℓA, fun y => ?_⟩
    unfold onBall
    split
    · rw [abs_mul, hs, one_mul, abs_of_nonneg (by positivity)]
    · simp
  have crude := h₂ n hn₂ ℓ _ hp F hF (h₁ n hn₁ ℓ _ hp F hF)
  have outside := h₃ n hn₃ ℓ _ hp F hF crude
  have H := h₄ n hn₄ ℓ _ hp F hF
  have hr : 0 ≤ rn d n := by unfold rn unitBallVolume; positivity
  have hlog : 0 ≤ Real.log (2 + rn d n) := Real.log_nonneg (by linarith)
  have hge : full F x ≤ encode 0 F (x, k') := by
    have hb : ∀ i : Dir d, full F x ≤ sent (F x) i := fun i => by
      unfold full sent bitR
      split <;> omega
    cases k' with
    | H => simp [encode]
    | A i l => exact hb i
    | B i l j => exact hb i
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · have hx' : ‖cellPoint x‖ ≤ rn d n / 2 := by linarith
    exact ((H x).1 hx').trans (by exact_mod_cast hge)
  · have hx' : ‖cellPoint x‖ < rn d n - C₄ * Real.log (2 + rn d n) := by
      have := mul_le_mul_of_nonneg_right (le_max_right C₃ C₄) hlog
      linarith
    have := (H x).2 hx'
    omega
  · have h0 : F x = 0 := by
      have hpos := (h8 d hd).1 _ _ hF.run x
      by_contra hne
      have := outside x (by omega)
      have := mul_le_mul_of_nonneg_right (le_max_left C₃ C₄) hlog
      linarith
    have hfull : full F x = 0 := by simp [full, h0]
    have hsent : ∀ i : Dir d, sent (F x) i = 0 := fun i => by simp [sent, bitR, h0]
    cases k' with
    | H => simp [encode, hfull]
    | A i l => exact hsent i
    | B i l j => exact hsent i

/-- A larger constant keeps the cell bounds. -/
theorem CellBound.mono {c C : ℝ} {N : ℕ} {u : Vertex d → ℤ} (h : CellBound c N u) (hc : c ≤ C) :
    CellBound C N u := by
  intro x k'
  have hr : 0 ≤ cellRad d N := by unfold cellRad unitBallVolume; positivity
  have hm := mul_le_mul_of_nonneg_right hc
    (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + cellRad d N))
  refine ⟨fun hx => (h x k').1 (by linarith), fun hx => ?_⟩
  have := (h x k').2 hx
  linarith

/-- S4 from rows 14, 15, 26, and the translation of row 20. -/
theorem cellBounds_of_rows (h14 : Row14) (h15 : Row15) (h20 : Row20) (h26 : Row26) :
    CellBounds := by
  intro d hd
  obtain ⟨C, N₁, -, h₁⟩ := h14 d hd
  obtain ⟨C', N₂, -, h₂'⟩ := h15 d hd
  obtain ⟨C'', h₃⟩ := h26 d hd (max N₁ N₂)
  refine ⟨max (max C C') C'', fun Γ z k N u hu x k' => ?_⟩
  have h₂ := (h₂' Γ).2
  have hu0 : Pile Γ (source (0, k) N) (fun v => u (shift z v)) := by
    have := h20.2 d hd Γ (-z) (z, k) N u hu
    simpa [shift] using this
  have hb : CellBound (max (max C C') C'') N (fun v => u (shift z v)) := by
    by_cases hN : max N₁ N₂ ≤ N
    · by_cases hk : k = .H
      · subst hk
        exact (h₁ Γ N (le_trans (le_max_left _ _) hN) _ hu0).mono
          (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact (h₂ k hk N (le_trans (le_max_right _ _) hN) _ hu0).mono
          (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact (h₃ Γ k N (not_le.1 hN) _ hu0).mono (le_max_right _ _)
  have hs : shift z (x - z, k') = (x, k') := by simp [shift]
  have := hb (x - z) k'
  simp only [hs] at this
  exact this

/-- The main statement from the rows. Rows 7, 14, 15, 16, 17, 20, 26 and 27 are used here; the others
are inputs of the proofs of these. -/
theorem mainTheorem_of_rows (h7 : Row07) (h14 : Row14) (h15 : Row15) (h16 : Row16)
    (h17 : Row17) (h20 : Row20) (h26 : Row26) (h27 : Row27) : MainTheorem :=
  ⟨h27, h7.1, h20.1, h16 (cellBounds_of_rows h14 h15 h20 h26), h17.1, h17.2⟩

end

end LaplacianGrowth.PeriodicBall
