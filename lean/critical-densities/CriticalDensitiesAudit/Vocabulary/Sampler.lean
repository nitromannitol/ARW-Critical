/-
The definitions of the module `ArwStacks/Sampler.lean` of arw-stacks that the statement on the driven sandpile
uses, restated under their library names.
-/
import CriticalDensitiesAudit.Vocabulary.Density

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

namespace ArwStacks

universe u v

/-! ### Network and environment -/

/-- A finite killed network with labelled edges. -/
structure Net (V : Type u) (A : V → Type v) where
  p : ∀ i, PMF (A i)
  head : ∀ i, A i → Option V

abbrev Dirs {V : Type u} (A : V → Type v) := ∀ i, ℤ → A i
abbrev Bits (V : Type u) := V → ℤ → Bool
abbrev Env {V : Type u} (A : V → Type v) := Dirs A × Bits V

/-- Signed number of letters of `s` in `S` up to `ℓ`: those at `1, ..., ℓ` if `ℓ ≥ 0`,
minus those at `ℓ+1, ..., 0` if `ℓ < 0`. One of the two sums is empty. -/
noncomputable def count {α : Type*} (s : ℤ → α) (S : Set α) (ℓ : ℤ) : ℤ :=
  (∑ k ∈ Finset.Ioc 0 ℓ, if s k ∈ S then 1 else 0)
    - ∑ k ∈ Finset.Ioc ℓ 0, if s k ∈ S then 1 else 0

/-- A coin showing `true` with probability `s` (cut off at `1`; `s < 0` counts as `0`). -/
noncomputable def coin (s : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => cond b (min (ENNReal.ofReal s) 1) (1 - min (ENNReal.ofReal s) 1))
    (by simp [add_tsub_cancel_of_le])

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- Alternating bits with a fair random phase at each site: stochastic sandpile. -/
noncomputable def parityBits : Measure (Bits V) :=
  Measure.map (fun h : V → Bool => fun i (k : ℤ) => xor (h i) (decide (Odd k)))
    (Measure.infinitePi fun _ : V => (coin (1 / 2)).toMeasure)

namespace Net

variable (net : Net V A)

noncomputable def dirLaw : Measure (Dirs A) :=
  Measure.infinitePi fun i => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure

/-- The unconditioned product law. -/
noncomputable def law (ν : Measure (Bits V)) : Measure (Env A) := net.dirLaw.prod ν

/-- Arrivals at `j` produced by the signed numbers of jumps `y`. -/
noncomputable def arr (e : Dirs A) (y : V → ℤ) (j : V) : ℤ :=
  ∑ i, count (e i) {a | net.head i a = some j} (y i)

end Net

def bit (b : Bits V) (z : V → ℤ) : V → ℤ := fun i => if b i (z i) then 1 else 0

def dep (b : Bits V) (z : V → ℤ) : V → ℤ := z - bit b z

/-- The least element of `S`, and `0` if there is none. -/
noncomputable def least (S : Set (V → ℤ)) : V → ℤ :=
  if h : ∃ z, IsLeast S z then h.choose else 0

namespace Net

variable (net : Net V A)

/-- Supersolution of `z = t + arr (z - b(z))`. -/
def Super (ω : Env A) (t z : V → ℤ) : Prop := ∀ j, t j + net.arr ω.1 (dep ω.2 z) j ≤ z j

noncomputable def zsol (ω : Env A) (t : V → ℤ) : V → ℤ := least {z | net.Super ω t z}

/-- The terminal occupation. -/
noncomputable def eta (ω : Env A) (t : V → ℤ) : V → Bool := fun i => ω.2 i (net.zsol ω t i)

/-- The chosen letters have no directed cycle: every nonempty set of sites has a site whose
letter leaves the set. -/
def Acyclic (a : ∀ i, A i) : Prop :=
  ∀ C : Finset V, C.Nonempty → ∃ i ∈ C, ∀ j ∈ C, net.head i (a i) ≠ some j

/-- No directed cycle among the letters at index zero. -/
def Fev : Set (Env A) := {ω | net.Acyclic fun i => ω.1 i 0}

noncomputable def lawF (ν : Measure (Bits V)) : Measure (Env A) := (net.law ν)[|net.Fev]

end Net

namespace Net

variable (net : Net V A)

/-- The law of the terminal occupation. -/
noncomputable def stat (ν : Measure (Bits V)) : Measure (V → Bool) :=
  Measure.map (fun ω => net.eta ω 1) (net.lawF ν)

end Net

end ArwStacks
