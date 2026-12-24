import Mathlib

/-!
Particles on `ℤ^d` with bounded storage: the definitions and the density theorem, over Mathlib only.

A site holds a height in `{0, ..., B}`. When a particle arrives at a site of height `h`, the new
height `k` is drawn from the row `K h`, and the other `h + 1 - k` particles jump, each to a uniform
nearest neighbour, independently. On a finite set `V` a particle that leaves `V` is lost.

"S l." is a line of the text `stored-chips.tex`. The file states Proposition `rho` (S l.158-160) for
every `d ≥ 1`, with the unique stationary law of S l.101. The number `ρ` here is the density of the
stationary laws; nothing is said about any other description of it.
-/

open scoped ENNReal

namespace StoredChips

/-! ### The rule (S l.42-46) -/

/-- A rule: the largest height `B ≥ 1` and an irreducible stochastic matrix `K` on `{0, ..., B}`
with `K h k = 0` for `k > h + 1`. The matrix may be periodic. -/
structure Rule where
  B : ℕ
  one_le : 1 ≤ B
  K : Fin (B + 1) → PMF (Fin (B + 1))
  jump : ∀ h k, K h k ≠ 0 → (k : ℕ) ≤ h + 1
  irreducible : ∀ h k, Relation.ReflTransGen (fun a b => K a b ≠ 0) h k

/-! ### Stabilization on a finite set (S l.46, 98-100) -/

/-- A site of `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- The neighbour of `x` in the direction `a`: the coordinate `a.1` changes by `1` or by `-1`. -/
def neighbour {d : ℕ} (x : Site d) (a : Fin d × Bool) : Site d :=
  Function.update x a.1 (x a.1 + if a.2 then 1 else -1)

variable (R : Rule) {d : ℕ}

/-- Heights on `V`. -/
abbrev Heights (V : Finset (Site d)) := V → Fin (R.B + 1)

/-- The heights, and the number of particles that wait at every site. -/
abbrev State (V : Finset (Site d)) := Heights R V × (V → ℕ)

variable {R} {V : Finset (Site d)}

/-- One waiting particle at `i` is taken in: the height becomes `k`, and one particle jumps in each
of the directions `e 0, e 1, ...`. A particle that leaves `V` is lost. -/
def receive (s : State R V) (i : V) (k : Fin (R.B + 1)) {j : ℕ} (e : Fin j → Fin d × Bool) :
    State R V :=
  (Function.update s.1 i k,
    fun x => Function.update s.2 i (s.2 i - 1) x
      + (Finset.univ.filter fun t : Fin j => neighbour (i : Site d) (e t) = (x : Site d)).card)

/-- One step of stabilization: a site with a waiting particle takes in one of them. The site is a
fixed function of the state. A state in which no particle waits does not change. -/
noncomputable def step [NeZero d] (s : State R V) : PMF (State R V) :=
  open Classical in
  if h : ∃ i, 1 ≤ s.2 i then
    (R.K (s.1 h.choose)).bind fun k =>
      (PMF.uniformOfFintype (Fin ((s.1 h.choose : ℕ) + 1 - k) → Fin d × Bool)).map fun e =>
        receive s h.choose k e
  else PMF.pure s

/-- The state after `t` steps of stabilization. -/
noncomputable def run [NeZero d] : ℕ → State R V → PMF (State R V)
  | 0, s => PMF.pure s
  | t + 1, s => (step s).bind (run t)

/-- The probability that the stabilization from `s` ends with the heights `y` and no waiting
particle. The probabilities under the supremum increase with `t`. If the stabilization did not end
with a positive probability, the sum over `y` would be less than `1`. -/
noncomputable def ends [NeZero d] (s : State R V) (y : Heights R V) : ℝ :=
  ⨆ t : ℕ, (run t s (y, 0)).toReal

/-! ### The driven chain (S l.46) -/

/-- One step of the driven chain, on weights of heights: a particle is added at a uniform site of
`V` and the configuration is stabilized. -/
noncomputable def driven [NeZero d] (p : Heights R V → ℝ) : Heights R V → ℝ :=
  fun y => (∑ i : V, ∑ x, p x * ends (x, Pi.single i 1) y) / (V.card : ℝ)

/-- `p` is a stationary law of the driven chain on `V`. -/
def IsStationary [NeZero d] (p : Heights R V → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ driven p = p

/-! ### The average height on a cube -/

/-- The cube of side `m` with the smallest corner `z`. -/
def cube (z : Site d) (m : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Ico (z i) (z i + m)

/-- The average height. -/
noncomputable def average (y : Heights R V) : ℝ := (∑ i, ((y i : ℕ) : ℝ)) / (V.card : ℝ)

open Classical in
/-- The probability of the event `E` under the weights `p`. -/
noncomputable def prob (p : Heights R V → ℝ) (E : Set (Heights R V)) : ℝ :=
  ∑ y, E.indicator p y

/-! ### The theorem -/

/-- On every nonempty finite set the driven chain has exactly one stationary law (S l.101). -/
def ExistsUniqueStationary (R : Rule) (d : ℕ) [NeZero d] : Prop :=
  ∀ V : Finset (Site d), V.Nonempty → ∃! p : Heights R V → ℝ, IsStationary p

/-- For every `δ > 0`, on every cube of side `m ≥ 1` the average height is within `δ` of `ρ`, except
with probability at most `C exp (-c m^d)` (S l.57-61 with `ρ`). The constants depend on the rule, on
`d` and on `δ`, not on the cube. -/
def Concentration (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (z : Site d) (m : ℕ), 1 ≤ m →
    ∀ p : Heights R (cube z m) → ℝ, IsStationary p →
      prob p {y | δ < |average y - ρ|} ≤ C * Real.exp (-c * (m : ℝ) ^ d)

/-- **The density theorem** (S l.158-160 and l.101). For every rule and every `d ≥ 1` the driven
chain has exactly one stationary law on every nonempty finite set, and there is a number `ρ` with
`K(0,1) / (1 + K(0,1)) ≤ ρ ≤ B` at which the average height on cubes concentrates. -/
def DensityTheorem : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d], ExistsUniqueStationary R d ∧
    ∃ ρ : ℝ, (R.K 0 1).toReal / (1 + (R.K 0 1).toReal) ≤ ρ ∧ ρ ≤ R.B ∧ Concentration R d ρ

end StoredChips
