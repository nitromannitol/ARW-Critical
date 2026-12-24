import StoredChips.Defs

/-!
The statements of `ArwStacks/Sampler.lean`, `Statements.lean` and `B5.lean` on one network, for
states with heights. Each has the name and the argument order of its bit form. Only two differ
in substance: in `MeanJumps` the probability of a one becomes the mean height, and in
`InverseEstimate` the value of the bit becomes the height.

These are definitions of propositions.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwStacks ArwMonotonicity ArwDensity

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

section
variable (Ht) (net : Net V A)

/-! ### Measurability -/

def AllMeasurable : Prop :=
  MeasurableSet (net.Fev (Ht := Ht)) ∧ MeasurableSet (net.Gev (Ht := Ht)) ∧
  (∀ t, Measurable fun ω : Env Ht A => net.zsol ω t) ∧
  (∀ t, Measurable fun ω : Env Ht A => net.zL ω t) ∧
  (∀ s, Measurable fun e => net.qsol e s) ∧ Measurable net.kappa ∧
  Measurable (net.popped (Ht := Ht))

def PopMeasurable : Prop :=
  MeasurableSet (net.Fev (Ht := Ht)) ∧ Measurable net.kappa ∧ Measurable (net.popped (Ht := Ht))

/-! ### Least solutions, for every environment -/

/-- A least supersolution is a solution. -/
def LeastSolves : Prop :=
  ∀ (ω : Env Ht A) (t z : V → ℤ),
    (IsLeast {z | net.Super ω t z} z → ∀ j, t j + net.arr ω.1 (dep ω.2 z) j = z j) ∧
    (IsLeast {q | net.Super0 ω.1 t q} z → ∀ j, t j + net.arr ω.1 z j = z j) ∧
    (IsLeast {z | t ≤ net.H ω z} z → net.H ω z = t)

def LeastMonotone : Prop :=
  ∀ (ω : Env Ht A) (t t' z z' : V → ℤ), t ≤ t' →
    (IsLeast {z | net.Super ω t z} z → IsLeast {z | net.Super ω t' z} z' →
      z ≤ z' ∧ dep ω.2 z ≤ dep ω.2 z') ∧
    (IsLeast {q | net.Super0 ω.1 t q} z → IsLeast {q | net.Super0 ω.1 t' q} z' → z ≤ z') ∧
    (IsLeast {z | t ≤ net.H ω z} z → IsLeast {z | t' ≤ net.H ω z} z' → z ≤ z')

def LeastRestrict : Prop :=
  ∀ (S : Finset V) (ω : Env Ht A) (t z : V → ℤ), IsLeast {z | net.Super ω t z} z →
    IsLeast
      {w | (net.restrict S).Super (restrictEnv S ω)
        (fun j : S => t j.1 +
          ∑ i ∈ Sᶜ, count (ω.1 i) {a | net.head i a = some j.1} (dep ω.2 z i)) w}
      (fun j : S => z j.1)

def OrdinaryTranslate : Prop :=
  ∀ (ω : Env Ht A) (s t q z : V → ℤ), IsLeast {x | net.Super0 ω.1 s x} q →
    IsLeast {x | net.Super (net.R s ω) t x} z →
    net.zsol ω (t + s) = q + z ∧ net.ysol ω (t + s) = q + net.ysol (net.R s ω) t

def Heredity : Prop :=
  ∀ (S : Finset V), ∀ ω ∈ net.Gev (Ht := Ht), restrictEnv S ω ∈ (net.restrict S).Gev

/-- `ω` is the raw environment, `net.popped ω` the conditioned one. -/
def PopCompare : Prop :=
  ∀ (ω : Env Ht A) (t z z' : V → ℤ), (∃ k, net.PopsTo ω.1 k) →
    IsLeast {x | net.Super ω t x} z → IsLeast {x | net.Super (net.popped ω) t x} z' →
    let y := dep ω.2 z
    let y' := dep (net.popped ω).2 z'
    let κ : V → ℤ := fun i => (net.kappa ω.1 i : ℤ)
    (y' ≤ 0 →
      y = y' - κ ∧ (∀ i, ω.2 i (z i) = (net.popped ω).2 i (z' i)) ∧
      ∀ (i : V) (S : Set (A i)),
        |count (ω.1 i) S (y i) - count ((net.popped ω).1 i) S (y' i)| ≤ κ i) ∧
    (y + κ ≤ 0 → y' ≤ y + κ)

end

section
variable (net : Net V A) (ν : Measure (Bits Ht V))

/-! ### One network and one stationary law of the heights -/

def ShiftsPreserve : Prop :=
  Stationary ν →
    (∀ m n : V → ℤ, MeasurePreserving (shift m n) (net.law ν) (net.law ν)) ∧
    (∀ z : V → ℤ, MeasurePreserving (fun ω : Env Ht A => T ω z) (net.law ν) (net.law ν))

def LeastExists : Prop :=
  Stationary ν → net.Transient → ∀ᵐ ω ∂net.law ν, ∀ t : V → ℤ,
    (∃ z, IsLeast {z | net.Super ω t z} z) ∧
    (∃ q, IsLeast {q | net.Super0 ω.1 t q} q) ∧
    (∃ z, IsLeast {z | t ≤ net.H ω z} z)

def InverseEquation : Prop :=
  Stationary ν → net.Transient → ∀ᵐ ω ∂net.lawF ν, ∀ t : V → ℤ,
    IsLeast {q | net.Super0 (net.Phi t ω).1 (bit ω.2 (net.zsol ω t) - t) q} (-(net.ysol ω t))

/-- Addition of particles to the walk without storage preserves the first conditioned law. -/
def OrdinaryAction : Prop :=
  Stationary ν → net.Transient → ∀ s : V → ℤ,
    Measure.map (fun ω => shift (net.qsol ω.1 s) (net.qsol ω.1 s) ω) (net.lawF ν) = net.lawF ν

def PopSelection : Prop :=
  Stationary ν → net.Transient →
    0 < (1 - net.P).det ∧ net.law ν net.Fev = ENNReal.ofReal (1 - net.P).det

def SelectionProb : Prop :=
  Stationary ν → net.Transient →
    0 < (1 - net.P).det ∧
    net.law ν net.Fev = ENNReal.ofReal (1 - net.P).det ∧
    net.law ν net.Gev = ENNReal.ofReal (1 - net.P).det

def ShiftBijection : Prop :=
  Stationary ν → net.Transient → ∀ t : V → ℤ,
    Measure.map (net.Phi t) (net.lawF ν) = net.lawG ν

def TerminalLawSourceFree : Prop :=
  Stationary ν → net.Transient → ∀ t : V → ℤ,
    Measure.map (fun ω => net.eta ω t) (net.lawF ν) = net.stat ν

/-- Under either conditioning the positive directions stay fresh. -/
def FreshDirections : Prop :=
  Stationary ν → net.Transient →
    let future : Env Ht A → ∀ i, ℕ → A i := fun ω i k => ω.1 i (k + 1)
    let past : Env Ht A → (∀ i, ℕ → A i) × Bits Ht V := fun ω => (fun i k => ω.1 i (-(k : ℤ)), ω.2)
    ∀ E ∈ [net.Fev, net.Gev],
      IndepFun future past ((net.law ν)[|E]) ∧
      Measure.map future ((net.law ν)[|E]) = Measure.map future (net.law ν)

/-- The popped environment has the conditioned law and is independent of the counts. -/
def PopLaw : Prop :=
  Stationary ν → net.Transient →
    Measure.map (fun ω => (net.kappa ω.1, net.popped ω)) (net.law ν)
      = (Measure.map (fun ω => net.kappa ω.1) (net.law ν)).prod (net.lawF ν)

/-- The mean identity. -/
def MeanJumps : Prop :=
  Stationary ν → net.Transient → ∀ (t : V → ℤ) (i : V),
    Integrable (fun ω => (net.ysol ω t i : ℝ)) (net.lawF ν) ∧
    ∫ ω, (net.ysol ω t i : ℝ) ∂net.lawF ν
      = ∑ j, net.green j i * ((t j : ℝ) - ∫ x, bitReal (x j) ∂net.stat ν)

def DeleteSites : Prop :=
  Stationary ν → net.Transient → ∀ (S : Finset V) (E : Set (S → Ht)),
    net.stat ν {x | (fun i : S => x i.1) ∈ E}
      ≤ ENNReal.ofReal ((1 - (net.restrict S).P).det / (1 - net.P).det)
          * (net.restrict S).stat (restrictBits S ν) E

end

section
variable (Ht)

def RestrictStationary (V : Type u) [Fintype V] [DecidableEq V] : Prop :=
  ∀ ν : Measure (Bits Ht V), Stationary ν → ∀ S : Finset V, Stationary (restrictBits S ν)

/-- Forgetting the sites outside `S` sends the law to the law of the restricted network. -/
def RestrictLaw (net : Net V A) : Prop :=
  ∀ ν : Measure (Bits Ht V), Stationary ν → ∀ S : Finset V,
    MeasurePreserving (restrictEnv S : Env Ht A → _) (net.law ν)
      ((net.restrict S).law (restrictBits S ν))

/-- The inverse estimate. The constant may depend on the alphabet, on nothing else. -/
def InverseEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (W : Type u) [Fintype W] [DecidableEq W] (L : W → Type v) [∀ i, Fintype (L i)]
      [∀ i, MeasurableSpace (L i)] [∀ i, MeasurableSingletonClass (L i)]
      (net : Net W L) (ν : Measure (Bits Ht W)), Stationary ν → net.Transient →
      (∀ i j, net.P i j = net.P j i) →
    ∀ g : ℝ, 1 ≤ g → (∀ x, net.green x x ≤ g) →
    ∀ (t : W → ℤ) (x : W → Ht) (M v : ℝ), 1 ≤ v →
      let h : W → ℝ := fun i => ∑ j, net.green i j * (bitReal (x j) - (t j : ℝ))
      let Λ : ℝ := C * (Real.sqrt (M * g * v) + g * v)
      (∀ i, M / 2 ≤ h i ∧ h i ≤ 2 * M) → Λ ≤ M / 4 →
      net.lawF ν {ω | net.eta ω t = x ∧
          ¬ ∀ i, |(net.ysol ω t i : ℝ) + h i| ≤ Λ ∧
            ∀ a : L i, |(count (ω.1 i) {a} (net.ysol ω t i) : ℝ)
              - (net.p i a).toReal * (net.ysol ω t i : ℝ)| ≤ Λ}
        ≤ ENNReal.ofReal
              (C * ((Fintype.card W : ℝ) + ∑ i, (Fintype.card (L i) : ℝ)) * Real.exp (-v))
            * net.lawF ν {ω | net.eta ω t = x}

end

end HeightStacks
