/-
STATEMENTS ONLY: the reversal of one projection step (lower.tex, l.433-467) over the
definitions of ArwStacks/Sampler.lean.
-/
import ArwStacks.Sampler

open MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- Directions and bits at indices `≤ 0` (l.445). -/
def past (ω : Env A) : (∀ i, ℕ → A i) × (V → ℕ → Bool) :=
  (fun i k => ω.1 i (-(k : ℤ)), fun i k => ω.2 i (-(k : ℤ)))

/-- The current bits. -/
def bits0 (ω : Env A) : V → Bool := fun i => ω.2 i 0

namespace Net

variable (net : Net V A)

/-- The indicator of the site, other than `i`, to which the letter `a` at `i` leads. It is zero
if `a` leads to the sink (or to `i`). -/
def dest (i : V) (a : A i) : ↥(Finset.univ.erase i) → ℤ :=
  fun k => if net.head i a = some k.1 then 1 else 0

/-- Counts on `V \ {i}`, extended by zero at `i`. -/
def ext0 (i : V) (z : ↥(Finset.univ.erase i) → ℤ) : V → ℤ :=
  fun k => if h : k ∈ Finset.univ.erase i then z ⟨k, h⟩ else 0

/-- The counts after the letter `a` leaves `i` and `V \ {i}` is stabilized with `i` a sink. -/
noncomputable def forward (i : V) (a : A i) (ω : Env A) : V → ℤ :=
  ext0 i ((net.restrict (Finset.univ.erase i)).zL (restrictEnv (Finset.univ.erase i) ω)
    (net.dest i a))

/-- The greatest reverse response on `V \ {i}` (counts `≤ 0`) to the reverse jump `e_i(0)`. -/
noncomputable def backward (i : V) (ω : Env A) : V → ℤ :=
  ext0 i ((net.restrict (Finset.univ.erase i)).zL (restrictEnv (Finset.univ.erase i) ω)
    (-(net.dest i (ω.1 i 0))))

/-- The operation of Lemma `le:undo` when it acts: the reverse response on `V \ {i}`, then at
`i` the direction origin moves back by one and the bit at zero is changed. -/
noncomputable def act (i : V) (ω : Env A) : Env A :=
  flipBit i (shift (-(Pi.single i 1)) 0 (T ω (net.backward i ω)))

/-- The coin is `true` for "do nothing". -/
noncomputable def undo (i : V) (x : Env A × Bool) : Env A :=
  if x.1.2 i 0 = false ∧ x.2 = false then net.act i x.1 else x.1

/-- Marked exits among the jumps counted by `z` (negative for `z ≤ 0`). -/
noncomputable def marked (mark : ∀ i, Finset (A i)) (ω : Env A) (z : V → ℤ) : ℤ :=
  ∑ k, ∑ a ∈ mark k, outCount ω z k a

/-- Marked exits of the whole reverse operation. -/
noncomputable def undoCount (mark : ∀ i, Finset (A i)) (i : V) (x : Env A × Bool) : ℤ :=
  if x.1.2 i 0 = false ∧ x.2 = false then
    (if x.1.1 i 0 ∈ mark i then 1 else 0) - marked mark x.1 (net.backward i x.1)
  else 0

/-- The forward experiment of l.453 from a state with a sleeper at `i`: force it to jump with
`e_i(1)`, stabilize the rest with `i` a sink, keep the outcomes with no return to `i`, end with
bits `η` and `l` marked exits. -/
def Forced (mark : ∀ i, Finset (A i)) (i : V) (η : V → Bool) (l : ℤ) (ω : Env A) : Prop :=
  let z := net.forward i (ω.1 i 1) ω
  (∀ k, k ≠ i → ω.2 k (z k) = η k) ∧ η i = false ∧
    (∀ k a, net.head k a = some i → outCount ω z k a = 0) ∧
    (if ω.1 i 1 ∈ mark i then 1 else 0) + marked mark ω z = l

/-- The weight of `z^l` in `M_i(z)` from the state `ξ` to the state `η` (l.434-440). -/
noncomputable def weight (s : V → ℝ) (mark : ∀ i, Finset (A i)) (i : V)
    (ξ : V → Bool) (l : ℤ) (η : V → Bool) : ℝ≥0∞ :=
  if η = ξ ∧ l = 0 then
    (if ξ i = true then 1 else ENNReal.ofReal (1 - s i))
  else if ξ i = true then
    ENNReal.ofReal (1 - s i) *
      (net.lawG (iidBits s) {ω | bits0 ω = ξ ∧ net.Forced mark i η l ω}
        / net.lawG (iidBits s) {ω | bits0 ω = ξ})
  else 0

end Net

/-- Lemma `le:undo` (l.447-466). The reverse kernel from `η` picks `(ξ, l)` with probability
`π(ξ)/π(η)` times the weight; so the joint law of new past, new bits `ξ`, old bits `η` and count
`l` is the stationary law of the past on `{bits = ξ}` times the weight. This holds the claim of
the last sentence: given the new bits, the new past keeps its law also given `η` and `l`.
The first part is "there is no return to `i`". -/
def UndoStep : Prop :=
  ∀ (net : Net V A), net.Transient → (∀ i, net.P i i = 0) →
  ∀ s : V → ℝ, (∀ i, 0 < s i ∧ s i < 1) →
  ∀ mark : ∀ i, Finset (A i), (∀ i, ∀ a ∈ mark i, net.head i a = none) →
  ∀ i : V,
    (∀ᵐ ω ∂net.lawG (iidBits s), ω.2 i 0 = false →
      ∀ k a, net.head k a = some i → outCount ω (net.backward i ω) k a = 0) ∧
    ∀ E : Set ((∀ i, ℕ → A i) × (V → ℕ → Bool)), MeasurableSet E →
    ∀ (ξ η : V → Bool) (l : ℤ),
      ((net.lawG (iidBits s)).prod (coin (1 - s i)).toMeasure)
          {x | past (net.undo i x) ∈ E ∧ bits0 (net.undo i x) = ξ ∧ bits0 x.1 = η ∧
            net.undoCount mark i x = l}
        = net.lawG (iidBits s) {ω | past ω ∈ E ∧ bits0 ω = ξ} * net.weight s mark i ξ l η

end ArwStacks
