/-
Two-sided instruction stacks on a finite killed network.

Definitions and statements `def ... : Prop`.
The statements are labelled B0 to B17.

At every site there is a finite alphabet of letters, a law of the letters and the head of each
letter (`none` is the sink, so sink edges keep their labels). Directions are two-sided sequences
of letters, independent. Bits are two-sided sequences in `Bool` whose joint law `ν` is a
parameter, invariant under every shift of every site, independent of the directions. Since the
bits are in `Bool`, `k ↦ k - b(k)` is automatically nondecreasing.
Activated random walk: `ν = iidBits s`. Stochastic sandpile: `ν = parityBits`.

`z` counts the particles that have arrived at a site (source and jumps), `dep b z = z - b(z)`
the jumps out of it, and `b(z)` is the final occupation (`true` for one particle left).
-/
import ArwMonotonicity.Statements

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

/-- Signed number of letters of `s` in `S` among the first `ℓ`: those at `1, ..., ℓ` if `ℓ ≥ 0`,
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

/-! ### Bit laws and shifts -/

/-- Independent bits: activated random walk, `s i = λ_i / (1 + λ_i)`. -/
noncomputable def iidBits (s : V → ℝ) : Measure (Bits V) :=
  Measure.infinitePi fun i => Measure.infinitePi fun _ : ℤ => (coin (s i)).toMeasure

/-- Alternating bits with a fair random phase at each site: stochastic sandpile. -/
noncomputable def parityBits : Measure (Bits V) :=
  Measure.map (fun h : V → Bool => fun i (k : ℤ) => xor (h i) (decide (Odd k)))
    (Measure.infinitePi fun _ : V => (coin (1 / 2)).toMeasure)

def shiftBits (n : V → ℤ) (b : Bits V) : Bits V := fun i k => b i (n i + k)

/-- The hypothesis on the law of the bits. -/
structure Stationary (ν : Measure (Bits V)) : Prop where
  prob : IsProbabilityMeasure ν
  shift : ∀ n : V → ℤ, MeasurePreserving (shiftBits n) ν ν

/-- Directions shifted by `m`, bits by `n`. -/
def shift (m n : V → ℤ) (ω : Env A) : Env A := (fun i k => ω.1 i (m i + k), shiftBits n ω.2)

namespace Net

variable (net : Net V A)

noncomputable def P : Matrix V V ℝ :=
  Matrix.of fun i j => ∑ a, if net.head i a = some j then (net.p i a).toReal else 0

def Transient : Prop := Tendsto (fun n : ℕ => net.P ^ n) atTop (𝓝 0)

/-- `G = (I - P)⁻¹`. -/
noncomputable def green : Matrix V V ℝ := (1 - net.P)⁻¹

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

noncomputable def ysol (ω : Env A) (t : V → ℤ) : V → ℤ := dep ω.2 (net.zsol ω t)

/-- The terminal occupation. -/
noncomputable def eta (ω : Env A) (t : V → ℤ) : V → Bool := fun i => ω.2 i (net.zsol ω t i)

/-- Supersolution of the equation without bits, `q = s + arr q`. -/
def Super0 (e : Dirs A) (s q : V → ℤ) : Prop := ∀ j, s j + net.arr e q j ≤ q j

noncomputable def qsol (e : Dirs A) (s : V → ℤ) : V → ℤ := least {q | net.Super0 e s q}

/-- The chosen letters have no directed cycle: every nonempty set of sites has a site whose
letter leaves the set. -/
def Acyclic (a : ∀ i, A i) : Prop :=
  ∀ C : Finset V, C.Nonempty → ∃ i ∈ C, ∀ j ∈ C, net.head i (a i) ≠ some j

/-- No directed cycle among the letters at index zero. -/
def Fev : Set (Env A) := {ω | net.Acyclic fun i => ω.1 i 0}

/-- No nonzero `w ≥ 0` can be taken back. -/
def Gev : Set (Env A) :=
  {ω | ∀ w : V → ℕ, w ≠ 0 →
    ∃ j, -net.arr ω.1 (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) j < w j}

noncomputable def lawF (ν : Measure (Bits V)) : Measure (Env A) := (net.law ν)[|net.Fev]

noncomputable def lawG (ν : Measure (Bits V)) : Measure (Env A) := (net.law ν)[|net.Gev]

end Net

/-! ### Coordinates that start from the current state (`b(0)` is the present occupation) -/

/-- Jumps out after `z` further arrivals. -/
def dL (b : Bits V) (z : V → ℤ) : V → ℤ := dep b z - dep b 0

def T (ω : Env A) (z : V → ℤ) : Env A := shift (dL ω.2 z) z ω

/-- Signed number of jumps from `i` through the letter `a` after `z` further arrivals. -/
noncomputable def outCount (ω : Env A) (z : V → ℤ) (i : V) (a : A i) : ℤ :=
  count (ω.1 i) {a} (dL ω.2 z i)

namespace Net

variable (net : Net V A)

noncomputable def H (ω : Env A) (z : V → ℤ) : V → ℤ := z - net.arr ω.1 (dL ω.2 z)

noncomputable def zL (ω : Env A) (t : V → ℤ) : V → ℤ := least {z | t ≤ net.H ω z}

/-- Addition of `t` to the current state. -/
noncomputable def U (t : V → ℤ) (ω : Env A) : Env A := T ω (net.zL ω t)

/-- The shift by the solution of `z = t + arr (z - b(z))`. -/
noncomputable def Phi (t : V → ℤ) (ω : Env A) : Env A := shift (net.ysol ω t) (net.zsol ω t) ω

/-- The law of the terminal occupation. -/
noncomputable def stat (ν : Measure (Bits V)) : Measure (V → Bool) :=
  Measure.map (fun ω => net.eta ω 1) (net.lawF ν)

/-! ### Restriction to a set of sites: letters leaving the set go to the sink -/

def restrict (S : Finset V) : Net S (fun i => A i.1) :=
  ⟨fun i => net.p i.1,
    fun i a => (net.head i.1 a).bind fun j => if h : j ∈ S then some ⟨j, h⟩ else none⟩

end Net

def restrictEnv (S : Finset V) (ω : Env A) : Env (fun i : S => A i.1) :=
  (fun i => ω.1 i.1, fun i => ω.2 i.1)

noncomputable def restrictBits (S : Finset V) (ν : Measure (Bits V)) : Measure (Bits S) :=
  Measure.map (fun b (i : S) => b i.1) ν

/-! ### Cycle popping on the letters at indices `≤ 0` -/

namespace Net

variable (net : Net V A)

/-- Step back by one at every site of a set on which the exposed letters are a permutation
(a disjoint union of cycles). -/
def PopStep (e : Dirs A) (k l : V → ℕ) : Prop :=
  ∃ C : Finset V, C.Nonempty ∧
    (∃ σ : Equiv.Perm C, ∀ i : C, net.head i.1 (e i.1 (-(k i.1 : ℤ))) = some (σ i).1) ∧
    l = fun i => if i ∈ C then k i + 1 else k i

def PopsTo (e : Dirs A) (k : V → ℕ) : Prop :=
  Relation.ReflTransGen (net.PopStep e) 0 k ∧ net.Acyclic fun i => e i (-(k i : ℤ))

/-- The numbers of popped letters, and `0` if popping does not stop. -/
noncomputable def kappa (e : Dirs A) : V → ℕ :=
  if h : ∃ k, net.PopsTo e k then h.choose else 0

/-- The environment after popping. Positive directions are kept. -/
noncomputable def popped (ω : Env A) : Env A :=
  (fun i l => if l ≤ 0 then ω.1 i (l - net.kappa ω.1 i) else ω.1 i l,
    fun i l => ω.2 i (l - net.kappa ω.1 i))

end Net

/-! ## Statements -/

variable (net : Net V A) (ν : Measure (Bits V))

/-! ### B0: the two bit laws and measurability -/

def BitLawsStationary : Prop :=
  (∀ s : V → ℝ, Stationary (iidBits s)) ∧ Stationary (parityBits (V := V))

/-- Without these, images of measures below would be zero. -/
def AllMeasurable : Prop :=
  MeasurableSet net.Fev ∧ MeasurableSet net.Gev ∧
  (∀ t, Measurable fun ω => net.zsol ω t) ∧ (∀ t, Measurable fun ω => net.zL ω t) ∧
  (∀ s, Measurable fun e => net.qsol e s) ∧ Measurable net.kappa ∧ Measurable net.popped

/-! ### B1: signed counts and shifts -/

def CountCocycle : Prop :=
  ∀ {α : Type v} (s : ℤ → α) (S : Set α) (a b : ℤ),
    count s S (a + b) = count s S a + count (fun k => s (a + k)) S b

def ShiftsPreserve : Prop :=
  Stationary ν →
    (∀ m n : V → ℤ, MeasurePreserving (shift m n) (net.law ν) (net.law ν)) ∧
    (∀ z : V → ℤ, MeasurePreserving (fun ω : Env A => T ω z) (net.law ν) (net.law ν))

def ShiftAction : Prop :=
  ∀ (ω : Env A) (z z' : V → ℤ),
    T (T ω z) z' = T ω (z + z') ∧ net.H (T ω z) z' = net.H ω (z + z') - net.H ω z

/-! ### B2: least solutions -/

def LeastExists : Prop :=
  Stationary ν → net.Transient → ∀ᵐ ω ∂net.law ν, ∀ t : V → ℤ,
    (∃ z, IsLeast {z | net.Super ω t z} z) ∧
    (∃ q, IsLeast {q | net.Super0 ω.1 t q} q) ∧
    (∃ z, IsLeast {z | t ≤ net.H ω z} z)

/-- A least supersolution is a solution. -/
def LeastSolves : Prop :=
  ∀ (ω : Env A) (t z : V → ℤ),
    (IsLeast {z | net.Super ω t z} z → ∀ j, t j + net.arr ω.1 (dep ω.2 z) j = z j) ∧
    (IsLeast {q | net.Super0 ω.1 t q} z → ∀ j, t j + net.arr ω.1 z j = z j) ∧
    (IsLeast {z | t ≤ net.H ω z} z → net.H ω z = t)

def LeastMonotone : Prop :=
  ∀ (ω : Env A) (t t' z z' : V → ℤ), t ≤ t' →
    (IsLeast {z | net.Super ω t z} z → IsLeast {z | net.Super ω t' z} z' →
      z ≤ z' ∧ dep ω.2 z ≤ dep ω.2 z') ∧
    (IsLeast {q | net.Super0 ω.1 t q} z → IsLeast {q | net.Super0 ω.1 t' q} z' → z ≤ z') ∧
    (IsLeast {z | t ≤ net.H ω z} z → IsLeast {z | t' ≤ net.H ω z} z' → z ≤ z')

def LeastRestrict : Prop :=
  ∀ (S : Finset V) (ω : Env A) (t z : V → ℤ), IsLeast {z | net.Super ω t z} z →
    IsLeast
      {w | (net.restrict S).Super (restrictEnv S ω)
        (fun j : S => t j.1 +
          ∑ i ∈ Sᶜ, count (ω.1 i) {a | net.head i a = some j.1} (dep ω.2 z i)) w}
      (fun j : S => z j.1)

/-- Without bits, a solution is least iff the letters at its final indices have no cycle. -/
def ZeroBitTest : Prop :=
  ∀ (e : Dirs A) (s q : V → ℤ), (∀ j, q j = s j + net.arr e q j) →
    (IsLeast {q | net.Super0 e s q} q ↔ net.Acyclic fun i => e i (q i))

/-! ### B3: probability of selection -/

def SelectionProb : Prop :=
  Stationary ν → net.Transient →
    0 < (1 - net.P).det ∧
    net.law ν net.Fev = ENNReal.ofReal (1 - net.P).det ∧
    net.law ν net.Gev = ENNReal.ofReal (1 - net.P).det

def Heredity : Prop :=
  ∀ (S : Finset V), ∀ ω ∈ net.Gev, restrictEnv S ω ∈ (net.restrict S).Gev

/-- The interval of `n` sites with fair steps left (`false`) and right (`true`). -/
def LineProb (n : ℕ) : Prop :=
  ∀ (line : Net (Fin n) fun _ => Bool) (ν : Measure (Bits (Fin n))), Stationary ν →
    (∀ i b, line.p i b = 2⁻¹) →
    (∀ i, line.head i true = if h : i.1 + 1 < n then some ⟨i.1 + 1, h⟩ else none) →
    (∀ i, line.head i false =
      if i.1 = 0 then none else some ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) →
    line.law ν line.Fev = ((n : ℝ≥0∞) + 1) / 2 ^ n

/-! ### B4: the shift bijection -/

def ShiftBijection : Prop :=
  Stationary ν → net.Transient → ∀ t : V → ℤ,
    Measure.map (net.Phi t) (net.lawF ν) = net.lawG ν

def InverseEquation : Prop :=
  Stationary ν → net.Transient → ∀ᵐ ω ∂net.lawF ν, ∀ t : V → ℤ,
    IsLeast {q | net.Super0 (net.Phi t ω).1 (bit ω.2 (net.zsol ω t) - t) q} (-(net.ysol ω t))

def TerminalLawSourceFree : Prop :=
  Stationary ν → net.Transient → ∀ t : V → ℤ,
    Measure.map (fun ω => net.eta ω t) (net.lawF ν) = net.stat ν

/-- For activated random walk the terminal law is the one of the finite chain. -/
def TerminalLawARW : Prop :=
  ∀ N : ArwMonotonicity.Data V, ArwMonotonicity.Admissible N → net.P = N.P →
    ∀ (t : V → ℤ) (x : V → Bool),
      net.lawF (iidBits fun i => N.lam i / (1 + N.lam i)) {ω | net.eta ω t = x}
        = ENNReal.ofReal (ArwMonotonicity.law N (fun _ => 1) x)

/-- Under either conditioning the positive directions stay fresh. -/
def FreshDirections : Prop :=
  Stationary ν → net.Transient →
    let future : Env A → ∀ i, ℕ → A i := fun ω i k => ω.1 i (k + 1)
    let past : Env A → (∀ i, ℕ → A i) × Bits V := fun ω => (fun i k => ω.1 i (-(k : ℤ)), ω.2)
    ∀ E ∈ [net.Fev, net.Gev],
      IndepFun future past ((net.law ν)[|E]) ∧
      Measure.map future ((net.law ν)[|E]) = Measure.map future (net.law ν)

/-- With independent bits, positive directions and bits are independent of the past. -/
def FreshFutureIID : Prop :=
  net.Transient → ∀ s : V → ℝ,
    let future : Env A → (∀ i, ℕ → A i) × (V → ℕ → Bool) :=
      fun ω => (fun i k => ω.1 i (k + 1), fun i k => ω.2 i (k + 1))
    let past : Env A → (∀ i, ℕ → A i) × (V → ℕ → Bool) :=
      fun ω => (fun i k => ω.1 i (-(k : ℤ)), fun i k => ω.2 i (-(k : ℤ)))
    IndepFun future past (net.lawG (iidBits s)) ∧
      Measure.map future (net.lawG (iidBits s)) = Measure.map future (net.law (iidBits s))

/-- Addition of particles without bits preserves the first conditioned law. -/
def OrdinaryAction : Prop :=
  Stationary ν → net.Transient → ∀ s : V → ℤ,
    Measure.map (fun ω => shift (net.qsol ω.1 s) (net.qsol ω.1 s) ω) (net.lawF ν) = net.lawF ν

/-- Selected environments are those at which `z` is least for its own source. -/
def Selection : Prop :=
  Stationary ν → net.Transient → ∀ᵐ ω ∂net.law ν, ∀ z : V → ℤ,
    (T ω z ∈ net.Gev ↔ IsLeast {x | net.H ω z ≤ net.H ω x} z)

def ZeroAtZero : Prop := ∀ ω ∈ net.Gev, IsLeast {z | 0 ≤ net.H ω z} 0

/-! ### B5: backward cycle popping -/

def PopStops : Prop :=
  net.Transient → ∀ᵐ e ∂net.dirLaw, ∃ k, net.PopsTo e k

def PopUnique : Prop :=
  ∀ (e : Dirs A) (k k' : V → ℕ), net.PopsTo e k → net.PopsTo e k' → k = k'

/-- The popped environment has the conditioned law and is independent of the counts. -/
def PopLaw : Prop :=
  Stationary ν → net.Transient →
    Measure.map (fun ω => (net.kappa ω.1, net.popped ω)) (net.law ν)
      = (Measure.map (fun ω => net.kappa ω.1) (net.law ν)).prod (net.lawF ν)

def PopTail : Prop :=
  net.Transient → ∀ (i : V) (m : ℕ),
    net.dirLaw {e | m ≤ net.kappa e i} = ENNReal.ofReal ((1 - 1 / net.green i i) ^ m)

/-- `ω` is the raw environment, `net.popped ω` the conditioned one. -/
def PopCompare : Prop :=
  ∀ (ω : Env A) (t z z' : V → ℤ), (∃ k, net.PopsTo ω.1 k) →
    IsLeast {x | net.Super ω t x} z → IsLeast {x | net.Super (net.popped ω) t x} z' →
    let y := dep ω.2 z
    let y' := dep (net.popped ω).2 z'
    let κ : V → ℤ := fun i => (net.kappa ω.1 i : ℤ)
    (y' ≤ 0 →
      y = y' - κ ∧ (∀ i, ω.2 i (z i) = (net.popped ω).2 i (z' i)) ∧
      ∀ (i : V) (S : Set (A i)),
        |count (ω.1 i) S (y i) - count ((net.popped ω).1 i) S (y' i)| ≤ κ i) ∧
    (y + κ ≤ 0 → y' ≤ y + κ)

/-! ### B6: mean number of jumps -/

def MeanJumps : Prop :=
  Stationary ν → net.Transient → ∀ (t : V → ℤ) (i : V),
    Integrable (fun ω => (net.ysol ω t i : ℝ)) (net.lawF ν) ∧
    ∫ ω, (net.ysol ω t i : ℝ) ∂net.lawF ν
      = ∑ j, net.green j i * ((t j : ℝ) - (net.stat ν {x | x j = true}).toReal)

/-- The same from a stationary start. -/
def MeanJumpsStationary : Prop :=
  Stationary ν → net.Transient → ∀ (t : V → ℤ) (i : V),
    Integrable (fun ω => (dL ω.2 (net.zL ω t) i : ℝ)) (net.lawG ν) ∧
    ∫ ω, (dL ω.2 (net.zL ω t) i : ℝ) ∂net.lawG ν = ∑ j, net.green j i * (t j : ℝ)

/-! ### B7: the jumps given the terminal state (symmetric `P`) -/

def InverseEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (W : Type u) [Fintype W] [DecidableEq W] (L : W → Type v) [∀ i, Fintype (L i)]
      [∀ i, MeasurableSpace (L i)] [∀ i, MeasurableSingletonClass (L i)]
      (net : Net W L) (ν : Measure (Bits W)), Stationary ν → net.Transient →
      (∀ i j, net.P i j = net.P j i) →
    ∀ g : ℝ, 1 ≤ g → (∀ x, net.green x x ≤ g) →
    ∀ (t : W → ℤ) (x : W → Bool) (B v : ℝ), 1 ≤ v →
      let h : W → ℝ := fun i => ∑ j, net.green i j * ((if x j then 1 else 0) - (t j : ℝ))
      let Λ : ℝ := C * (Real.sqrt (B * g * v) + g * v)
      (∀ i, B / 2 ≤ h i ∧ h i ≤ 2 * B) → Λ ≤ B / 4 →
      net.lawF ν {ω | net.eta ω t = x ∧
          ¬ ∀ i, |(net.ysol ω t i : ℝ) + h i| ≤ Λ ∧
            ∀ a : L i, |(count (ω.1 i) {a} (net.ysol ω t i) : ℝ)
              - (net.p i a).toReal * (net.ysol ω t i : ℝ)| ≤ Λ}
        ≤ ENNReal.ofReal
              (C * ((Fintype.card W : ℝ) + ∑ i, (Fintype.card (L i) : ℝ)) * Real.exp (-v))
            * net.lawF ν {ω | net.eta ω t = x}

/-! ### B8: additions to a selected environment -/

def AdditionsPreserve : Prop :=
  Stationary ν → net.Transient → ∀ t : V → ℤ,
    Measure.map (net.U t) (net.lawG ν) = net.lawG ν

/-! ### B9: deleting sites -/

def DeleteSites : Prop :=
  Stationary ν → net.Transient → ∀ (S : Finset V) (E : Set (S → Bool)),
    net.stat ν {x | (fun i : S => x i.1) ∈ E}
      ≤ ENNReal.ofReal ((1 - (net.restrict S).P).det / (1 - net.P).det)
          * (net.restrict S).stat (restrictBits S ν) E

def Cofactor : Prop :=
  net.Transient → ∀ x : V,
    (1 - (net.restrict (Finset.univ.erase x)).P).det / (1 - net.P).det = net.green x x

/-! ### B10: forward and backward addition -/

def AdditionCocycle : Prop :=
  Stationary ν → net.Transient → ∀ᵐ ω ∂net.lawG ν, ∀ t h : V → ℤ,
    net.U t ω ∈ net.Gev ∧ net.zL ω (t + h) = net.zL ω t + net.zL (net.U t ω) h

def ForwardBackward : Prop :=
  Stationary ν → net.Transient → ∀ t : V → ℤ,
    Measure.map (fun ω => (fun i => ω.2 i (net.zL ω t i), outCount ω (net.zL ω t))) (net.lawG ν)
      = Measure.map (fun ω => (fun i => ω.2 i 0, -(outCount ω (net.zL ω (-t))))) (net.lawG ν)

/-- `-zL(-t)` is the greatest `a ≥ 0` with `a ≤ t +` (arrivals of the backward jumps). -/
def GreatestBackward : Prop :=
  Stationary ν → net.Transient → ∀ᵐ ω ∂net.lawG ν, ∀ t : V → ℕ,
    let z := net.zL ω (fun i => -(t i : ℤ))
    z ≤ 0 ∧
      IsGreatest
        {a : V → ℕ | ∀ j, (a j : ℤ) ≤ t j - net.arr ω.1 (dL ω.2 fun i => -(a i : ℤ)) j}
        (fun i => (-(z i)).toNat)

/-! ### B11: changing one bit at time zero -/

def flipBit (i : V) (ω : Env A) : Env A :=
  (ω.1, Function.update ω.2 i (Function.update (ω.2 i) 0 (!(ω.2 i 0))))

def FlipOneBit : Prop :=
  ∀ s : V → ℝ, (∀ i, 0 < s i ∧ s i < 1) → ∀ (i : V) (E : Set (Env A)), MeasurableSet E →
    E ⊆ {ω | ω.2 i 0 = true} →
    net.law (iidBits s) (flipBit i ⁻¹' E)
      = ENNReal.ofReal ((1 - s i) / s i) * net.law (iidBits s) E

end ArwStacks

/-! ### Ordinary translations, monotonicity of `Gev`, and the arrows on the line -/

namespace ArwStacks

universe u' v'
variable {W : Type u'} [Fintype W] [DecidableEq W] {L : W → Type v'} [∀ i, Fintype (L i)]
  [∀ i, MeasurableSpace (L i)] [∀ i, MeasurableSingletonClass (L i)]
  (net : Net W L) (ν : Measure (Bits W))

/-- The translation by the ordinary walk solution with source `s`. -/
noncomputable def Net.R (s : W → ℤ) (ω : Env L) : Env L :=
  shift (net.qsol ω.1 s) (net.qsol ω.1 s) ω

def OrdinaryCompose : Prop :=
  Stationary ν → net.Transient → ∀ᵐ ω ∂net.law ν, ∀ s s' : W → ℤ,
    net.R s' (net.R s ω) = net.R (s + s') ω

def OrdinaryTranslate : Prop :=
  ∀ (ω : Env L) (s t q z : W → ℤ), IsLeast {x | net.Super0 ω.1 s x} q →
    IsLeast {x | net.Super (net.R s ω) t x} z →
    net.zsol ω (t + s) = q + z ∧ net.ysol ω (t + s) = q + net.ysol (net.R s ω) t

/-! Two facts about the sampler that the file does not state. -/

/-- The event `Gev` is increasing in the bits at time zero; every network. -/
def GevMonoZeroBits : Prop :=
  ∀ (ω : Env L) (b : Bits W), (∀ i, ω.2 i 0 ≤ b i 0) → (∀ i k, k ≠ 0 → b i k = ω.2 i k) →
    ω ∈ net.Gev → (ω.1, b) ∈ net.Gev

/-- On the line the arrows of `Fev` step left below some `B ≤ n` and right from `B` on, and `B`
is uniform under `lawF`. -/
def LineTree (n : ℕ) : Prop :=
  ∀ (line : Net (Fin n) fun _ => Bool) (ν : Measure (Bits (Fin n))), Stationary ν →
    (∀ i b, line.p i b = 2⁻¹) →
    (∀ i, line.head i true = if h : i.1 + 1 < n then some ⟨i.1 + 1, h⟩ else none) →
    (∀ i, line.head i false =
      if i.1 = 0 then none else some ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) →
    (∀ ω : Env (fun _ : Fin n => Bool),
      ω ∈ line.Fev ↔ ∃ B ≤ n, ∀ i : Fin n, ω.1 i 0 = decide (B ≤ i.1)) ∧
    (∀ B ≤ n, line.lawF ν {ω | ∀ i : Fin n, ω.1 i 0 = decide (B ≤ i.1)} = ((n : ℝ≥0∞) + 1)⁻¹)

end ArwStacks

/-! ### The finite chain on the stacks, single letters, restriction (B15 to B17) -/

namespace ArwStacks

universe u₂ v₂

variable {V : Type u₂} [Fintype V] [DecidableEq V] {A : V → Type v₂}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- B15. Adding `t` to the current bits `x` (the bits at index zero) on the stacks ends in the
pattern `y` with the probability `ArwMonotonicity.lawFrom` of the finite chain started with `t`
active particles on top of `x`. -/
def ForwardRealizes : Prop :=
  ∀ (net : Net V A) (N : ArwMonotonicity.Data V), ArwMonotonicity.Admissible N → net.P = N.P →
  ∀ (x y : V → Bool) (t : V → ℕ),
    let μ := net.lawG (iidBits fun i => N.lam i / (1 + N.lam i))
    μ {ω | (fun i => ω.2 i 0) = x ∧ ∀ i, ω.2 i (net.zL ω (fun j => (t j : ℤ)) i) = y i}
      = μ {ω | (fun i => ω.2 i 0) = x} * ENNReal.ofReal (ArwMonotonicity.lawFrom N
          (fun i => if t i = 0 then (if x i then none else some 0)
            else some (t i + if x i then 1 else 0)) y)

/-- B16. The mean number of jumps through one letter. -/
def MeanLetterJumps : Prop :=
  ∀ (net : Net V A) (ν : Measure (Bits V)), Stationary ν → net.Transient →
  ∀ (t : V → ℤ) (i : V) (a : A i),
    Integrable (fun ω => (outCount ω (net.zL ω t) i a : ℝ)) (net.lawG ν) ∧
    ∫ ω, (outCount ω (net.zL ω t) i a : ℝ) ∂net.lawG ν
      = (net.p i a).toReal * ∑ j, net.green j i * (t j : ℝ)

/-- B17. Forgetting the sites outside `S` sends the law to the law of the restricted network. -/
def RestrictLaw : Prop :=
  ∀ (net : Net V A) (ν : Measure (Bits V)), Stationary ν → ∀ S : Finset V,
    MeasurePreserving (restrictEnv S : Env A → _) (net.law ν)
      ((net.restrict S).law (restrictBits S ν))

end ArwStacks
