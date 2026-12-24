/-
Activated random walk: lower bounds on number fluctuations. The inner statements.

STATEMENTS ONLY: definitions and `def ... : Prop`. Nothing here is proved.

Line numbers are lines of lower.tex (SHA256 2adb6dc1...). The stacks are those of ArwStacks/Sampler.lean,
the walk network of a finite set of `ℤ^d` is that of ArwStacks/Thermo.lean, the four theorems are stated in
LowerStatements.lean, the statements of the library used below are in ArwStacks/Statements.lean and the
operation of Lemma `le:undo` is in Undo.lean.

All statements about a finite network are read under `lawG`, the stationary stacks: the bits at index
zero have the law `π_V` (`TimeZeroLaw`), and a drive of `h` particles is `zL ω h`.
-/
import Hyperuniformity.LowerStatements
import ArwStacks.Statements
import Hyperuniformity.Undo
import ArwStacks.Thermo

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

/-! ## A finite network with sleep probabilities (l.268-283) -/

/-- A finite killed network which is transient and has no jump from a site to itself, with a sleep
probability `s i ∈ (0, 1)` at every site. -/
structure Sys where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  A : V → Type
  [finA : ∀ i, Fintype (A i)]
  [msA : ∀ i, MeasurableSpace (A i)]
  [mscA : ∀ i, MeasurableSingletonClass (A i)]
  net : Net V A
  s : V → ℝ
  transient : net.Transient
  zeroDiag : ∀ i, net.P i i = 0
  s_pos : ∀ i, 0 < s i
  s_lt : ∀ i, s i < 1

attribute [instance] Sys.fin Sys.dec Sys.finA Sys.msA Sys.mscA

namespace Sys

variable (S : Sys)

/-- The stationary two-sided stacks. -/
noncomputable def law : Measure (Env S.A) := S.net.lawG (iidBits S.s)

/-- Numbers of particles as integers. -/
def int (h : S.V → ℕ) : S.V → ℤ := fun i => (h i : ℤ)

/-- The numbers of arrivals `n_i` when `h` particles are added and stabilized (l.505). -/
noncomputable def arrivals (h : S.V → ℕ) (ω : Env S.A) : S.V → ℤ := S.net.zL ω (S.int h)

/-- The bits after the drive `h`. -/
noncomputable def finalBits (h : S.V → ℕ) (ω : Env S.A) : S.V → Bool :=
  fun i => ω.2 i (S.arrivals h ω i)

/-- The stacks seen after the drive `h`. -/
noncomputable def after (h : S.V → ℕ) (ω : Env S.A) : Env S.A := S.net.U (S.int h) ω

/-- One particle at `x`. -/
def unit (x : S.V) : S.V → ℕ := Pi.single x 1

/-! ### Marked sink exits (l.374) -/

/-- Only exits to the sink are marked. -/
def SinkMarks (mark : ∀ i, Finset (S.A i)) : Prop := ∀ i, ∀ a ∈ mark i, S.net.head i a = none

/-- The number `L_h` of marked exits of the drive `h`. -/
noncomputable def exits (mark : ∀ i, Finset (S.A i)) (h : S.V → ℕ) (ω : Env S.A) : ℕ :=
  (Net.marked mark ω (S.arrivals h ω)).toNat

/-- `S_h(z) = E z^{L_h}` (l.374). -/
noncomputable def gen (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (h : S.V → ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, z ^ S.exits mark h ω ∂S.law

/-- The column `A_h(z) π_V`, by the final bits. -/
noncomputable def vec (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (h : S.V → ℕ)
    (ξ : S.V → Bool) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | S.finalBits h ω = ξ}, z ^ S.exits mark h ω ∂S.law

/-- `M_i(z)` applied to a column; its entries are those of Undo.lean, `weight`. -/
noncomputable def Mop (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (i : S.V)
    (μ : (S.V → Bool) → ℝ≥0∞) (η : S.V → Bool) : ℝ≥0∞ :=
  ∑ ξ, (∑' l : ℕ, S.net.weight S.s mark i ξ (l : ℤ) η * z ^ l) * μ ξ

/-- `M_γ = M_{i_m} ⋯ M_{i_1}` applied to a column (l.418-421). -/
noncomputable def Mpath (mark : ∀ i, Finset (S.A i)) (z : ℝ≥0∞) (γ : List S.V)
    (μ : (S.V → Bool) → ℝ≥0∞) : (S.V → Bool) → ℝ≥0∞ :=
  γ.foldl (fun ν i => S.Mop mark z i ν) μ

/-- The sum of the entries of a column. -/
noncomputable def mass (μ : (S.V → Bool) → ℝ≥0∞) : ℝ≥0∞ := ∑ η, μ η

/-! ### The ordinary walk (l.376-380, l.418-424) -/

/-- `p_i^1`, the probability of a marked exit in one jump from `i`. -/
noncomputable def p1 (mark : ∀ i, Finset (S.A i)) (i : S.V) : ℝ≥0∞ := ∑ a ∈ mark i, S.net.p i a

/-- `p_j`, the probability that the walk from `j` ends with a marked exit. -/
noncomputable def pm (mark : ∀ i, Finset (S.A i)) (j : S.V) : ℝ :=
  ∑ i, S.net.green j i * (S.p1 mark i).toReal

/-- `H_x = p_x⁻¹ ∑_j G_{xj} p_j^2`. -/
noncomputable def Hx (mark : ∀ i, Finset (S.A i)) (x : S.V) : ℝ :=
  (∑ j, S.net.green x j * S.pm mark j ^ 2) / S.pm mark x

/-- The probability that the walk visits exactly the sites of the list, in this order, and then
leaves by a marked exit. -/
noncomputable def walkW (mark : ∀ i, Finset (S.A i)) : List S.V → ℝ≥0∞
  | [] => 0
  | [i] => S.p1 mark i
  | i :: j :: l => ENNReal.ofReal (S.net.P i j) * walkW mark (j :: l)

/-- `E_x [1{marked exit} F(γ)]`. -/
noncomputable def markedMean (mark : ∀ i, Finset (S.A i)) (x : S.V) (F : List S.V → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∑' l : List S.V, S.walkW mark (x :: l) * F (x :: l)

/-! ### Forcing a sleeper to jump (l.505) -/

/-- The sleeper at `i` leaves: the site becomes empty and the direction origin moves by one. -/
def forcedEnv (i : S.V) (ω : Env S.A) : Env S.A := ArwStacks.shift (Pi.single i 1) 0 (flipBit i ω)

/-- The particle which the forced jump from `i` delivers. -/
noncomputable def delivered (i : S.V) (ω : Env S.A) : S.V → ℤ :=
  fun k => if S.net.head i (ω.1 i 1) = some k then 1 else 0

/-- The arrivals while the forced jump is stabilized. -/
noncomputable def forcedZ (i : S.V) (ω : Env S.A) : S.V → ℤ :=
  S.net.zL (S.forcedEnv i ω) (S.delivered i ω)

/-- `η^{(i)}` as a function of the current stacks. -/
noncomputable def forcedBits (i : S.V) (ω : Env S.A) : S.V → Bool :=
  if ω.2 i 0 = true then fun k => (S.forcedEnv i ω).2 k (S.forcedZ i ω k) else bits0 ω

/-- `W_{ij}`, the jumps at `j` in the forced operation, the forced jump included. -/
noncomputable def W (i j : S.V) (ω : Env S.A) : ℤ :=
  if ω.2 i 0 = true then
    (if j = i then 1 else 0) + dL (S.forcedEnv i ω).2 (S.forcedZ i ω) j
  else 0

/-- A bit as a number. -/
def num (b : Bool) : ℝ := if b then 1 else 0

/-! ### Edge rewards (l.554-557) -/

/-- The total reward of the jumps counted by `z ≥ 0`. -/
noncomputable def reward (v : ∀ k, S.A k → ℝ≥0) (ω : Env S.A) (z : S.V → ℤ) : ℝ≥0∞ :=
  ∑ k, ∑ a, (v k a : ℝ≥0∞) * ((outCount ω z k a).toNat : ℝ≥0∞)

/-- The mean total reward of a walk from `j`. -/
noncomputable def walkReward (v : ∀ k, S.A k → ℝ≥0) (j : S.V) : ℝ :=
  ∑ k, S.net.green j k * ∑ a, (S.net.p k a).toReal * (v k a : ℝ)

/-- The reward of one further particle at `x`, from the current stacks. -/
noncomputable def addReward (v : ∀ k, S.A k → ℝ≥0) (x : S.V) (ω : Env S.A) : ℝ≥0∞ :=
  S.reward v ω (S.arrivals (S.unit x) ω)

/-! ### The weighted finite chain, over the states of `ArwMonotonicity` -/

/-- One weighted instruction at a chosen active site: a sleep attempt with probability `s i`,
else a jump through the letter `a`, of weight `r i a`. A stable state is left alone. -/
noncomputable def wstep (r : ∀ i, S.A i → ℝ≥0∞) (f : Conf S.V → ℝ≥0∞) (η : Conf S.V) : ℝ≥0∞ :=
  if h : ∃ i, 0 < actives (η i) then
    ENNReal.ofReal (S.s h.choose) * f (attempt η h.choose)
      + ENNReal.ofReal (1 - S.s h.choose) *
        ∑ a, S.net.p h.choose a * r h.choose a *
          f (match S.net.head h.choose a with
             | some j => jump η h.choose j
             | none => leave η h.choose)
  else f η

/-- The weighted probability of ending in the stable pattern `y` from the state `η`. -/
noncomputable def wlaw (r : ∀ i, S.A i → ℝ≥0∞) (η : Conf S.V) (y : S.V → Bool) : ℝ≥0∞ :=
  ⨆ n : ℕ, (S.wstep r)^[n] (fun ζ => if Stable ζ ∧ pattern ζ = y then 1 else 0) η

/-- The sleepers `x` with `t` active particles added. -/
def start (x : S.V → Bool) (t : S.V → ℕ) : Conf S.V :=
  fun i => if t i = 0 then (if x i then none else some 0)
    else some (t i + if x i then 1 else 0)

end Sys

open Sys

/-! ## The statements of the library that are used -/

/-- Statements of ArwStacks/Statements.lean. They are proved in that library. -/
def SharedUsed : Prop :=
  (∀ (S : Sys) (ν : Measure (Bits S.V)),
    AllMeasurable S.net ∧ CountCocycle.{0} ∧ ShiftsPreserve S.net ν ∧ ShiftAction S.net ∧
    LeastExists S.net ν ∧ LeastSolves S.net ∧ LeastMonotone S.net ∧ Heredity S.net ∧
    SelectionProb S.net ν ∧ ShiftBijection S.net ν ∧ InverseEquation S.net ν ∧
    TerminalLawSourceFree S.net ν ∧ TerminalLawARW S.net ∧ Selection S.net ν ∧
    FreshDirections S.net ν ∧ ChainFromOnes S.net ∧ BackwardPopping S.net ν ∧
    BitLawsStationary (V := S.V) ∧ RestrictLaw (V := S.V) (A := S.A) ∧
    RestrictTransient (V := S.V) (A := S.A)) ∧
  GridNetWalk ∧
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), (gridNet d V).Transient

/-- The statements in `PartBRest`. All are theorems of `ArwStacks`; see SharedInputs.lean. -/
def RestUsed : Prop :=
  ∀ (S : Sys) (ν : Measure (Bits S.V)),
    FreshFutureIID S.net ∧ ZeroAtZero S.net ∧ MeanJumpsStationary S.net ν ∧
    AdditionsPreserve S.net ν ∧ AdditionCocycle S.net ν ∧ ForwardBackward S.net ν ∧
    GreatestBackward S.net ν ∧ FlipOneBit S.net ∧
    ForwardRealizes (V := S.V) (A := S.A) ∧ MeanLetterJumps (V := S.V) (A := S.A)

/-! ## Finite networks -/

/-- `rev:main`, second assertion (l.294): the bits at index zero have the terminal law `π_V`. -/
def TimeZeroLaw : Prop :=
  ∀ S : Sys, Measure.map bits0 S.law = S.net.stat (iidBits S.s)

/-- The weighted form of `ForwardRealizes`: the stacks and the chain agree jointly with a weight
for every jump through every letter. At `r = 1` it is `ForwardRealizes`. It carries the
operators of Section 2 at weight `z` and at return weight `0` to the stacks. -/
def LabelledRealizes : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) →
  ∀ (x y : S.V → Bool) (t : S.V → ℕ),
    ∫⁻ ω in {ω | bits0 ω = x ∧ S.finalBits t ω = y},
        ∏ i, ∏ a, r i a ^ (outCount ω (S.arrivals t ω) i a).toNat ∂S.law
      = S.law {ω | bits0 ω = x} * S.wlaw r (S.start x t) y

/-- The identity `π^0 = a_i B(1) π^1` on the stacks (l.459-463): the states with `i` empty are
reached by forcing the sleeper at `i` to jump, without return to `i`. -/
def ForcedIdentity : Prop :=
  ∀ (S : Sys) (i : S.V) (η : S.V → Bool), η i = false →
    S.law {ω | bits0 ω = η}
      = ENNReal.ofReal ((1 - S.s i) / S.s i) *
        S.law {ω | ω.2 i 0 = true ∧ S.net.Forced (fun _ => ∅) i η 0 ω}

/-- `eq:iter` (l.424-427), with the term `(1 - z) E_x[...]` on the left. -/
def EqIter : Prop :=
  ∀ (S : Sys) (mark : ∀ i, Finset (S.A i)), S.SinkMarks mark →
  ∀ z : ℝ≥0∞, 0 < z → z ≤ 1 → ∀ (h : S.V → ℕ) (x : S.V),
    S.gen mark z (h + S.unit x)
        + (1 - z) * S.markedMean mark x
            (fun γ => S.mass (S.Mpath mark z γ (S.vec mark z h)))
      = S.gen mark z h

/-- `eq:ratio` (l.429-431). -/
def EqRatio : Prop :=
  ∀ (S : Sys) (mark : ∀ i, Finset (S.A i)), S.SinkMarks mark →
  ∀ z : ℝ≥0∞, 0 < z → z ≤ 1 → ∀ h g : S.V → ℕ,
    S.gen mark z h * ∏ j, (1 - (1 - z) * ENNReal.ofReal (S.pm mark j)) ^ g j
      ≤ S.gen mark z (h + g)

/-- The operators `M_i(z)` do not increase the mass of the column `A_h(z) π_V` (l.409, the cone
at weight `z`). -/
def MassBound : Prop :=
  ∀ (S : Sys) (mark : ∀ i, Finset (S.A i)), S.SinkMarks mark →
  ∀ z : ℝ≥0∞, 0 < z → z ≤ 1 → ∀ (h : S.V → ℕ) (γ : List S.V),
    S.mass (S.Mpath mark z γ (S.vec mark z h)) ≤ S.gen mark z h

/-- `le:path`, `eq:compare` (l.470-473). -/
def LePath : Prop :=
  ∀ (S : Sys) (mark : ∀ i, Finset (S.A i)), S.SinkMarks mark →
  ∀ z : ℝ≥0∞, 0 < z → z ≤ 1 → ∀ (h : S.V → ℕ) (γ : List S.V),
    S.gen mark z (h + fun i => if i ∈ γ then 2 else 0)
      ≤ S.mass (S.Mpath mark z γ (S.vec mark z h))

/-- `th:exit`, the lower bound of `eq:step` (l.381-385). The upper bound and `eq:noexit` are not
used by the four theorems. -/
def ExitStep : Prop :=
  ∀ (S : Sys) (mark : ∀ i, Finset (S.A i)), S.SinkMarks mark →
  ∀ (h : S.V → ℕ) (x : S.V), 0 < S.pm mark x → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 →
    S.gen mark (ENNReal.ofReal (1 - θ)) (h + S.unit x)
        + ENNReal.ofReal (θ * S.pm mark x * Real.exp (-4 * θ * S.Hx mark x))
          * S.gen mark (ENNReal.ofReal (1 - θ)) h
      ≤ S.gen mark (ENNReal.ofReal (1 - θ)) h

/-- `le:cov` (l.510-515). `Z_B` is the sum of the centred bits used by the drive. -/
def LeCov : Prop :=
  ∀ (S : Sys) (h : S.V → ℕ) (B : Finset S.V) (f : (S.V → Bool) → ℝ),
    let Z : Env S.A → ℝ := fun ω =>
      ∑ i ∈ B, ∑ k ∈ Finset.range (S.arrivals h ω i).toNat,
        (num (ω.2 i ((k : ℤ) + 1)) - S.s i)
    MemLp Z 2 S.law ∧
    ∫ ω, Z ω ∂S.law = 0 ∧
    ∫ ω, Z ω ^ 2 ∂S.law
      = ∑ i ∈ B, S.s i * (1 - S.s i) * ∑ x, (h x : ℝ) * S.net.green x i ∧
    ∫ ω, Z ω * f (S.finalBits h ω) ∂S.law
      = ∑ i ∈ B, (1 - S.s i) *
          ∫ ω, (if 0 < S.arrivals h ω i then
            f (S.finalBits h ω) - f (S.forcedBits i (S.after h ω)) else 0) ∂S.law

/-- `le:mean` (l.531-538): the two bounds of `eq:W` and the identity `eq:mean`. -/
def LeMean : Prop :=
  ∀ S : Sys,
    (∀ i j, Integrable (fun ω => (S.W i j ω : ℝ)) S.law ∧
      S.s i / S.net.green i i * S.net.green i j ≤ ∫ ω, (S.W i j ω : ℝ) ∂S.law ∧
      ∫ ω, (S.W i j ω : ℝ) ∂S.law ≤ S.net.green i j) ∧
    ∀ (i : S.V) (v : S.V → ℝ),
      ∫ ω, (∑ j, v j * num (bits0 ω j)) - (∑ j, v j * num (S.forcedBits i ω j)) ∂S.law
        = ∑ j, (∫ ω, (S.W i j ω : ℝ) ∂S.law) * (v j - ∑ k, S.net.P j k * v k)

/-- `pr:penalty` (l.564-570). The mean of `e^{-tJ} R_x^v(η)` is written as the joint mean of
`e^{-tJ}` and the reward of one further particle after the drive; this uses fresh stacks. -/
def PrPenalty : Prop :=
  ∀ (S : Sys) (w v : ∀ k, S.A k → ℝ≥0) (A0 : Finset S.V) (x : A0) (h : S.V → ℕ) (t : ℝ≥0),
    let J : Env S.A → ℝ := fun ω => (S.reward w ω (S.arrivals h ω)).toReal
    let damp : Env S.A → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(t : ℝ) * J ω))
    let G : A0 → A0 → ℝ := (S.net.restrict A0).green
    ∫⁻ ω, damp ω * S.addReward v x (S.after h ω) ∂S.law
      ≤ ENNReal.ofReal (S.walkReward v x) * ∫⁻ ω, damp ω ∂S.law
        + ENNReal.ofReal
            (∑ j : A0, G x j * ∑ k ∈ A0ᶜ, S.net.P j k * S.walkReward v k)
        + ENNReal.ofReal
            ((t : ℝ) * ∑ j : A0, G x j * (1 - S.s j) * S.walkReward w j * S.walkReward v j)

/-! ## The lattice (Section `sec:lattice`, l.613-716) -/

/-- The sleep probability `λ / (1 + λ)`. -/
noncomputable def sleep (lam : ℝ) : ℝ := lam / (1 + lam)

/-- The stationary stacks of the walk on `V`. -/
noncomputable def gridLaw (d : ℕ) [NeZero d] (V : Finset (Site d)) (lam : ℝ) :
    Measure (Env fun _ : V => Fin d × Bool) :=
  (gridNet d V).lawG (iidBits fun _ => sleep lam)

/-- The far site `(4L, 0, ..., 0)` (l.631). -/
def far (d L : ℕ) : Site d := fun k => if k.val = 0 then 4 * (L : ℤ) else 0

/-- The drive of `k` particles at the far site. -/
def drive (d L : ℕ) (V : Finset (Site d)) (k : ℕ) : V → ℤ :=
  fun j => if (j : Site d) = far d L then (k : ℤ) else 0

/-- The reward `L^{-2}` on every jump from a site of `B + y` (l.638). -/
noncomputable def cubeReward (d L : ℕ) (V : Finset (Site d)) (y : Site d) :
    V → Fin d × Bool → ℝ≥0 :=
  fun j _ => if (j : Site d) - y ∈ cube d L then ((L : ℝ≥0) ^ 2)⁻¹ else 0

/-- The total reward of the jumps counted by `z`. -/
noncomputable def gridReward (d : ℕ) (V : Finset (Site d)) (v : V → Fin d × Bool → ℝ≥0)
    (ω : Env fun _ : V => Fin d × Bool) (z : V → ℤ) : ℝ≥0∞ :=
  ∑ k, ∑ a, (v k a : ℝ≥0∞) * ((outCount ω z k a).toNat : ℝ≥0∞)

/-- `φ = L^{-2} G_D 1_B` on `D = [-KL, KL]^d`, and `0` off `D` (l.683-685). -/
noncomputable def phi (d K L : ℕ) (x : Site d) : ℝ :=
  (∑ z ∈ cube d L, greenAt d (box d (K * L)) x z) / (L : ℝ) ^ 2

/-- `v(j) = L^{-d} ∑_{y ∈ B} φ(j - y)`. -/
noncomputable def testWeight (d K L : ℕ) (j : Site d) : ℝ :=
  (∑ y ∈ cube d L, phi d K L (j - y)) / (L : ℝ) ^ d

/-- The test `f_v` on the lattice. Its weight vanishes outside the box of radius `(K+1)L`. -/
noncomputable def fTest (d K L : ℕ) (ω : Site d → Bool) : ℝ :=
  ∑ j ∈ box d ((K + 1) * L), testWeight d K L j * Sys.num (ω j)

/-- The test `f_v` on `V`. -/
noncomputable def fV (d K L : ℕ) (V : Finset (Site d)) (η : V → Bool) : ℝ :=
  ∑ j : V, testWeight d K L j * Sys.num (η j)

/-- The single translate `f_{φ(· - y)}` on `V`. -/
noncomputable def fShift (d K L : ℕ) (V : Finset (Site d)) (y : Site d) (η : V → Bool) : ℝ :=
  ∑ j : V, phi d K L ((j : Site d) - y) * Sys.num (η j)

/-- `η^{(i)}` for the walk on `V`. -/
noncomputable def gridForced (d : ℕ) [NeZero d] (V : Finset (Site d)) (i : V)
    (ω : Env fun _ : V => Fin d × Bool) : V → Bool :=
  if ω.2 i 0 = true then
    let ω' : Env fun _ : V => Fin d × Bool := ArwStacks.shift (Pi.single i 1) 0 (flipBit i ω)
    let z := (gridNet d V).zL ω'
      (fun k => if (gridNet d V).head i (ω.1 i 1) = some k then 1 else 0)
    fun k => ω'.2 k (z k)
  else bits0 ω

/-- The three lattice sums of l.657-672. -/
def LatticeSums : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    (∀ M : ℕ, 1 ≤ M → ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ i ∈ cube d L,
      ∑ j ∈ box d (M * L), (1 + (supNorm (far d L - j) : ℝ)) ^ ((2 : ℤ) - d)
          * (1 + (supNorm (j - i) : ℝ)) ^ (4 - 2 * (d : ℤ))
        ≤ C * (L : ℝ) ^ ((2 : ℤ) - d) * loss d L) ∧
    (∀ K : ℕ, ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ i ∈ cube d L,
      ∑ j ∈ box d (K * L), (1 + (supNorm (j - i) : ℝ)) ^ (4 - 2 * (d : ℤ)) ≤ C * loss d L) ∧
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ y ∈ cube d L, ∀ j : Site d,
      ∑ z ∈ cube d L, (1 + (supNorm (j - (z + y)) : ℝ)) ^ ((2 : ℤ) - d) ≤ C * (L : ℝ) ^ 2

/-- `eq:transform` (l.648-651) under the drive of `k` particles. -/
def TransformBound : Prop :=
  ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ L : ℕ, 2 ≤ L → ∃ V0 : Finset (Site d), ∀ V : Finset (Site d), V0 ⊆ V →
      ∀ i : V, (i : Site d) ∈ cube d L → ∀ (k : ℕ) (t : ℝ), 0 < t → t ≤ 1 / 2 →
        ∫⁻ ω, ENNReal.ofReal
            (Real.exp (-t * ((gridNet d V).zL ω (drive d L V k) i : ℝ))) ∂gridLaw d V lam
          ≤ ENNReal.ofReal (Real.exp (-c * k * t * (L : ℝ) ^ ((2 : ℤ) - d)
              * Real.exp (-C * t * loss d L)))

/-- `le:miss` (l.640-646). -/
def LeMiss : Prop :=
  ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε →
    ∃ Ce C' : ℝ, 0 < Ce ∧ 0 < C' ∧ ∀ L : ℕ, 2 ≤ L → ∃ V0 : Finset (Site d),
      ∀ V : Finset (Site d), V0 ⊆ V → ∀ i : V, (i : Site d) ∈ cube d L →
        let k := ⌈Ce * (L : ℝ) ^ (d - 2) * loss d L⌉₊
        let h := drive d L V k
        (∀ y ∈ cube d L,
          ∫⁻ ω in {ω | (gridNet d V).zL ω h i = 0},
              gridReward d V (cubeReward d L V y) ((gridNet d V).U h ω)
                ((gridNet d V).zL ((gridNet d V).U h ω) (Pi.single i 1)) ∂gridLaw d V lam
            ≤ ENNReal.ofReal ε) ∧
        ∫ ω, ((gridNet d V).zL ω h i : ℝ) ∂gridLaw d V lam ≤ C' * loss d L ∧
        (k : ℝ) * greenAt d V (far d L) i ≤ C' * loss d L

/-- `eq:response` (l.701-703). -/
def Response : Prop :=
  ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ c0 : ℝ, 0 < c0 ∧ ∃ K : ℕ, 10 ≤ K ∧
    ∀ L : ℕ, 2 ≤ L → ∃ V0 : Finset (Site d), ∀ V : Finset (Site d), V0 ⊆ V →
      ∀ i : V, (i : Site d) ∈ cube d L →
        c0 / 2 ≤ ∫ ω, fV d K L V (bits0 ω) - fV d K L V (gridForced d V i ω) ∂gridLaw d V lam

/-- l.709: on a set of histories of the drive, the mean change of one translate of the test under
the forced jump is at most the mean reward of one further particle. -/
def ResponseByReward : Prop :=
  ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ K : ℕ, 10 ≤ K → ∀ L : ℕ, 2 ≤ L →
    ∃ V0 : Finset (Site d), ∀ V : Finset (Site d), V0 ⊆ V →
      ∀ i : V, (i : Site d) ∈ cube d L → ∀ y ∈ cube d L, ∀ k : ℕ,
        let h := drive d L V k
        ∫ ω in {ω | (gridNet d V).zL ω h i = 0},
            fShift d K L V y (bits0 ((gridNet d V).U h ω))
              - fShift d K L V y (gridForced d V i ((gridNet d V).U h ω)) ∂gridLaw d V lam
          ≤ (∫⁻ ω in {ω | (gridNet d V).zL ω h i = 0},
              gridReward d V (cubeReward d L V y) ((gridNet d V).U h ω)
                ((gridNet d V).zL ((gridNet d V).U h ω) (Pi.single i 1)) ∂gridLaw d V lam).toReal

/-- l.705-714: the variance bound in finite volume. -/
def VarFinite : Prop :=
  ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, 10 ≤ K ∧
    ∀ L : ℕ, 2 ≤ L → ∃ V0 : Finset (Site d), ∀ V : Finset (Site d), V0 ⊆ V →
      c * (L : ℝ) ^ d / loss d L
        ≤ variance (fV d K L V) ((gridNet d V).stat (iidBits fun _ => sleep lam))

/-- l.715: a test of finite support passes to the limit. -/
def LimitTransfer : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ K L : ℕ, 2 ≤ L →
      Tendsto (fun V : Finset (Site d) =>
          variance (fV d K L V) ((gridNet d V).stat (iidBits fun _ => sleep lam)))
        atTop (𝓝 (variance (fTest d K L) μ))

/-- l.715: translation invariance and the triangle inequality. -/
def CubeTransfer : Prop :=
  ∀ (d : ℕ) [NeZero d], 3 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ K : ℕ, 10 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ L : ℕ, 2 ≤ L →
      variance (fTest d K L) μ ≤ C * variance (count (cube d L)) μ

/-! ## The intermediate statements: what each takes and what it gives

The statements of `ArwMonotonicity` (Section 2 of the text) and of `ArwStacks` are used inside their
proofs. -/

/-- `le:undo` on every finite network. `UndoStep` itself takes the sites and the letters as
parameters. -/
def UndoAll : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → Type) [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)],
    ArwStacks.UndoStep (V := V) (A := A)

def PieceTimeZero : Prop := SharedUsed → TimeZeroLaw
def PieceLink : Prop := SharedUsed → RestUsed → LabelledRealizes
def PieceForced : Prop := SharedUsed → RestUsed → LabelledRealizes → ForcedIdentity
def PieceUndo : Prop := SharedUsed → RestUsed → ForcedIdentity → UndoAll
def PieceIter : Prop :=
  SharedUsed → RestUsed → TimeZeroLaw → LabelledRealizes → EqIter ∧ MassBound
def PieceRatio : Prop := SharedUsed → EqIter → MassBound → EqRatio
def PiecePath : Prop :=
  SharedUsed → RestUsed → TimeZeroLaw → UndoAll → LePath
def PieceExit : Prop := SharedUsed → EqIter → EqRatio → LePath → ExitStep
def PieceCov : Prop := SharedUsed → RestUsed → LeCov
def PieceMean : Prop := SharedUsed → RestUsed → TimeZeroLaw → LeMean
def PiecePenalty : Prop := SharedUsed → RestUsed → TimeZeroLaw → LabelledRealizes → PrPenalty
def PieceSums : Prop := GreenFree → LatticeSums
def PieceTransform : Prop :=
  SharedUsed → RestUsed → TimeZeroLaw → GreenFree → LatticeSums → ExitStep → TransformBound
def PieceMiss : Prop :=
  SharedUsed → RestUsed → GreenFree → LatticeSums → TransformBound → PrPenalty → LeMiss
def PieceResponse : Prop :=
  SharedUsed → RestUsed → GreenBasic → GreenFree → LeMean → Response
def PieceReward : Prop := SharedUsed → RestUsed → LeMean → ResponseByReward
def PieceFinal : Prop :=
  SharedUsed → RestUsed → TimeZeroLaw → GreenFree → LeCov → LeMiss → Response → ResponseByReward →
    VarFinite
def PieceLimit : Prop := SharedUsed → TimeZeroLaw → LimitTransfer
def PieceCubes : Prop := GreenFree → CubeTransfer

end ArwLower
