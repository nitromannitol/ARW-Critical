/-
The divisible sandpile on cones in `ℤ²`.

Definitions and statements only, as `def ... : Prop`; they are proved in `Main.lean`.

Text: `supplementary/abelian-sandpile/cone-stabilizability.tex` (below: the text), SHA256
14d0982baf9e0bcc17548399005c67a6e4d20744ce5c41a24ffc1695d364f214. Its Theorem 1 has the label
`thm:main`. Toppling procedures are those of Levine, Murugan, Peres and Ugurcan, "The divisible sandpile at critical
density", arXiv:1501.07258v2 (below: LMPU), Definitions 2.1 and 2.4.
-/
import Mathlib

open Filter Topology

namespace ConeSandpile

/-- The sites of `ℤ²`. -/
abbrev Site := ℤ × ℤ

/-- Section 1 of the text: the sum over the four neighbours `w` of `z` of `f w - f z`; not divided by 4.
This is also the Laplacian of LMPU. -/
def lap (f : Site → ℝ) (z : Site) : ℝ :=
  (f (z.1 + 1, z.2) - f z) + (f (z.1 - 1, z.2) - f z) +
    (f (z.1, z.2 + 1) - f z) + (f (z.1, z.2 - 1) - f z)

/-- LMPU Definition 2.1. `times` is their set `T` and `u t x` their `u_t(x)`; only the values at
`t ∈ times` are read. That `u t x ≥ 0` follows from `u_zero`, `mono` and `times_nonneg`. -/
structure TopplingProcedure where
  times : Set ℝ
  times_nonneg : times ⊆ Set.Ici 0
  /-- `times` is well-ordered. -/
  times_wf : times.IsWF
  times_closed : IsClosed times
  zero_mem : (0 : ℝ) ∈ times
  u : ℝ → Site → ℝ
  u_zero : ∀ x, u 0 x = 0
  mono : ∀ x, MonotoneOn (fun t => u t x) times
  /-- If `t n` increases to `l` inside `times`, then `u (t n) x` tends to `u l x`. -/
  leftCont : ∀ (x : Site) (t : ℕ → ℝ) (l : ℝ), (∀ n, t n ∈ times) → Monotone t → l ∈ times →
    Tendsto t atTop (𝓝 l) → Tendsto (fun n => u (t n) x) atTop (𝓝 (u l x))

namespace TopplingProcedure

variable (P : TopplingProcedure)

/-- The limit of `u t x` as `t` tends to `sup times` is finite, at every site. -/
def IsFinite : Prop := ∀ x, BddAbove ((fun t => P.u t x) '' P.times)

/-- LMPU's `u_∞`. It is the limit because `u · x` is monotone; it has this meaning only when
`P.IsFinite`. -/
noncomputable def final (x : Site) : ℝ := sSup ((fun t => P.u t x) '' P.times)

/-- LMPU's `u_{t-}`, for `t > 0`. -/
noncomputable def before (t : ℝ) (x : Site) : ℝ :=
  sSup ((fun r => P.u r x) '' (P.times ∩ Set.Iio t))

/-- LMPU: a toppling at time `t` emits at most the excess, divided among the four neighbours. -/
def Legal (s : Site → ℝ) : Prop :=
  ∀ t ∈ P.times, 0 < t → ∀ x,
    P.u t x - P.before t x ≤ max (s x + lap (P.before t) x - 1) 0 / 4

/-- LMPU Definition 2.4: finite, and the final configuration is at most 1. Legality is not asked. -/
def Stabilizing (s : Site → ℝ) : Prop := P.IsFinite ∧ ∀ x, s x + lap P.final x ≤ 1

end TopplingProcedure

/-- LMPU Definition 2.4: `s` stabilizes. -/
def Stabilizes (s : Site → ℝ) : Prop := ∃ P : TopplingProcedure, P.Stabilizing s

/-- Section 1 of the text: the definition used there. -/
def Supersolution (s u : Site → ℝ) : Prop := (∀ x, 0 ≤ u x) ∧ ∀ x, s x + lap u x ≤ 1

/-- The odometer after `n` rounds of parallel toppling: in each round every site emits its whole
excess. -/
noncomputable def par (s : Site → ℝ) : ℕ → Site → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x => par s n x + max (s x + lap (par s n) x - 1) 0 / 4

/-- The odometer of parallel toppling stays bounded at every site. -/
def ParallelFinite (s : Site → ℝ) : Prop := ∀ x, BddAbove (Set.range fun n => par s n x)

/-- Theorem 1 of the text: mass `m` on `C_a = {y ≥ a |x|}` and 0 elsewhere. -/
noncomputable def coneConfig (a m : ℝ) : Site → ℝ :=
  fun z => if a * |(z.1 : ℝ)| ≤ (z.2 : ℝ) then m else 0

/-- LMPU section 6: mass `m` on `{x ≥ 0, |y| ≤ b x}` and 0 elsewhere. -/
noncomputable def paperConeConfig (b m : ℝ) : Site → ℝ :=
  fun z => if 0 ≤ z.1 ∧ |(z.2 : ℝ)| ≤ b * (z.1 : ℝ) then m else 0

/-! ### Statements -/

/-- The two definitions of "stabilizable" agree (LMPU remark this after Definition 2.4). -/
def SupersolutionCriterion : Prop :=
  ∀ s : Site → ℝ, Stabilizes s ↔ ∃ u, Supersolution s u

/-- Stabilizing is the same as a finite odometer of parallel toppling. -/
def ParallelCriterion : Prop := ∀ s : Site → ℝ, Stabilizes s ↔ ParallelFinite s

/-- Asking the procedure to be legal does not change which configurations stabilize. -/
def LegalCriterion : Prop :=
  ∀ s : Site → ℝ, Stabilizes s ↔ ∃ P : TopplingProcedure, P.Legal s ∧ P.Stabilizing s

/-- Theorem 1 of the text (`thm:main`), with LMPU's definition of "stabilizes". -/
def ConeTheorem : Prop :=
  ∀ a m : ℝ, 0 < a → 0 < m →
    (Stabilizes (coneConfig a m) ↔ m ≤ 1 ∨ (1 < m ∧ m + Real.sqrt (m ^ 2 - 1) ≤ a))

/-- The last sentence of Theorem 1: the threshold for mass 2. -/
def ConeTheoremTwo : Prop :=
  ∀ a : ℝ, 0 < a → (Stabilizes (coneConfig a 2) ↔ 2 + Real.sqrt 3 ≤ a)

/-- The cone half of LMPU Conjecture 6.4, which contains the cone part of their Lemma 6.3. The half of the conjecture on the line source is not stated here and not proved. -/
def PaperConeHalf : Prop :=
  ∀ b m : ℝ, 0 < b → b ≤ 1 → 0 < m →
    (Stabilizes (paperConeConfig b m) ↔ 2 * m * b / (1 + b ^ 2) ≤ 1)

end ConeSandpile
