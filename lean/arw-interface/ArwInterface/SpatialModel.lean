/-
The spatial limit: the statements on a `Process`, and the proof that they give the convergence.

Every statement is a `def ... : Prop`: its premises and what it concludes. The one theorem at the
end combines them and proves nothing about the model.

`L = n + 1`, the nodes are `i / L`, and `interp n y` is the interpolation of the values `y i`.
-/
import ArwInterface.Facts
import ArwInterface.Limit
import ArwInterface.Shared
import ArwInterface.VarPieces
import ArwInterface.VarModel

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace ArwInterface

open Process

/-! ### The random functions -/

/-- The odometer as a function of the site. -/
def Process.uR (Φ : Process) : ∀ n, Φ.Ω n → ℕ → ℝ := fun n ω i => (Φ.u n i ω : ℝ)

/-- The node values of `S_n`. -/
noncomputable def sNode (Φ : Process) (n i : ℕ) (ω : Φ.Ω n) : ℝ :=
  (∑ j ∈ Finset.Icc 1 (min i n), (Φ.M n j ω : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)

/-- The node values of `S_n` with the deterministic numbers of signs `m_j`. -/
noncomputable def sStar (Φ : Process) (n i : ℕ) (ω : Φ.Ω n) : ℝ :=
  (∑ j ∈ Finset.Icc 1 (min i n), (Φ.Mstar n j ω : ℝ)) / (n : ℝ) ^ ((3 : ℝ) / 2)

/-- The node values of `B_n`. -/
noncomputable def bNode (Φ : Process) (n i : ℕ) (ω : Φ.Ω n) : ℝ :=
  (∑ j ∈ Finset.Icc 1 (min i n), ((Φ.H n j ω : ℝ) - 1)) / Real.sqrt n

noncomputable def sPath (Φ : Process) (n : ℕ) (ω : Φ.Ω n) : C(I, ℝ) :=
  interp n fun i => sNode Φ n i ω

noncomputable def bPath (Φ : Process) (n : ℕ) (ω : Φ.Ω n) : C(I, ℝ) :=
  interp n fun i => bNode Φ n i ω

/-- `I_n`. -/
noncomputable def iPath (Φ : Process) (n : ℕ) (ω : Φ.Ω n) : C(I, ℝ) :=
  interp n fun i => (∑ k ∈ Finset.range i, bNode Φ n k ω) / (n : ℝ)

/-- The interpolation of `M_i / n ^ (3/2)`, the first correction term. -/
noncomputable def mErr (Φ : Process) (n : ℕ) (ω : Φ.Ω n) : C(I, ℝ) :=
  interp n fun i =>
    if i ∈ Finset.Icc 1 n then (Φ.M n i ω : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) else 0

/-- The interpolation of `R_i / n ^ (3/2)`. -/
noncomputable def rErr (Φ : Process) (n : ℕ) (ω : Φ.Ω n) : C(I, ℝ) :=
  interp n fun i =>
    if i ∈ Finset.Icc 1 n then Φ.R n i ω / (n : ℝ) ^ ((3 : ℝ) / 2) else 0

/-- `x ↦ ∫_0^x f`. -/
noncomputable def primitive (f : C(I, ℝ)) : C(I, ℝ) :=
  ⟨fun x => ∫ t in (0 : ℝ)..(x : ℝ), Set.IccExtend zero_le_one f t,
    (intervalIntegral.continuous_primitive
      (fun _ _ => (f.continuous.comp continuous_projIcc).intervalIntegrable _ _) 0).comp
      continuous_subtype_val⟩

/-- `G` of the limit. -/
noncomputable def Driver.gPath (D : Driver) (ω : D.Ω) : C(I, ℝ) :=
  ⟨fun x => D.W₁ (clock x) ω, by
    have hc : Continuous clock := by
      unfold clock
      exact continuous_real_toNNReal.comp (by fun_prop)
    exact (D.continuous₁ ω).comp hc⟩

/-- The Brownian bridge of the limit. -/
noncomputable def Driver.bPath (D : Driver) (ω : D.Ω) : C(I, ℝ) :=
  ⟨fun x => D.bridge x ω, by
    unfold Driver.bridge
    exact ((D.continuous₂ ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)).sub
      (continuous_subtype_val.mul continuous_const)⟩

/-! ### What the statements conclude -/

/-- The increments of `S_n` at the nodes. -/
def SnBound (Φ : Process) : Prop :=
  ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ k l : ℕ, k < l → l ≤ n + 1 →
    MemLp (fun ω => sNode Φ n l ω - sNode Φ n k ω) (ENNReal.ofReal p) (Φ.P n) ∧
      eLpNorm (fun ω => sNode Φ n l ω - sNode Φ n k ω) (ENNReal.ofReal p) (Φ.P n)
        ≤ ENNReal.ofReal (C * (((l : ℝ) - k) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ))

/-- The increments of `B_n` at the nodes. -/
def BnBound (Φ : Process) : Prop :=
  ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ k l : ℕ, k < l → l ≤ n + 1 →
    MemLp (fun ω => bNode Φ n l ω - bNode Φ n k ω) (ENNReal.ofReal p) (Φ.P n) ∧
      eLpNorm (fun ω => bNode Φ n l ω - bNode Φ n k ω) (ENNReal.ofReal p) (Φ.P n)
        ≤ ENNReal.ofReal (C * (((l : ℝ) - k) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ))

/-- `S_n` at `x` is close to `S*_n` at the node left of `x`, and the same for `B_n`. -/
def NodeClose (Φ : Process) : Prop :=
  ∀ x : I,
    Tendsto (fun n => eLpNorm
      (fun ω => sPath Φ n ω x - sStar Φ n ⌊((n : ℝ) + 1) * x⌋₊ ω) 2 (Φ.P n)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm
      (fun ω => bPath Φ n ω x - bNode Φ n ⌊((n : ℝ) + 1) * x⌋₊ ω) 2 (Φ.P n)) atTop (𝓝 0)

/-- Convergence of the finite dimensional distributions of `(S_n, B_n)`. -/
def FddConv (Φ : Process) [∀ n, IsProbabilityMeasure (Φ.P n)] : Prop :=
  ∀ (D : Driver) (r : ℕ) (x : Fin r → I),
    TendstoInDistribution (fun n ω l => (sPath Φ n ω (x l), bPath Φ n ω (x l))) atTop
      (fun ω l => (D.gPath ω (x l), D.bPath ω (x l))) Φ.P D.P

/-- `(S_n, B_n)` converges in law in the square of the little Hölder space. -/
def PairLaw (Φ : Process) [∀ n, IsProbabilityMeasure (Φ.P n)] : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∀ D : Driver,
    (∀ᵐ ω ∂D.P, IsLittleHolder γ (D.gPath ω) ∧ IsLittleHolder γ (D.bPath ω)) ∧
    TendstoInDistribution
      (fun n ω => (toLittleHolder γ (sPath Φ n ω), toLittleHolder γ (bPath Φ n ω))) atTop
      (fun ω => (toLittleHolder γ (D.gPath ω), toLittleHolder γ (D.bPath ω))) Φ.P D.P

/-- The functions `f n` are little Hölder and their norms go to `0` in probability. -/
def HolderSmall (Φ : Process) (γ : ℝ) (f : ∀ n, Φ.Ω n → C(I, ℝ)) : Prop :=
  (∀ n ω, IsLittleHolder γ (f n ω)) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => Φ.P n {ω | ε ≤ ‖toLittleHolder γ (f n ω)‖}) atTop (𝓝 0)

/-- The corrections made by the interpolation of `M` and of `R` vanish. -/
def ErrorsSmall (Φ : Process) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → HolderSmall Φ γ (mErr Φ) ∧ HolderSmall Φ γ (rErr Φ)

/-- `I_n` is close to the integral of `B_n`. -/
def InputClose (Φ : Process) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
    HolderSmall Φ γ (fun n ω => iPath Φ n ω - primitive (bPath Φ n ω))

/-! ### The statements -/

/-- The little Hölder space is closed in the product, hence complete. -/
def LittleHolderClosed : Prop :=
  ∀ γ : ℝ, 0 < γ → IsClosed (littleHolder γ : Set (C(I, ℝ) × C(I × I, ℝ)))

/-- Functions that vanish at `0` with a bounded Hölder constant of a larger exponent are a compact
set of the little Hölder space. -/
def HolderCompact : Prop :=
  ∀ γ γ₁ K : ℝ, 0 < γ → γ < γ₁ → γ₁ < 1 → 0 ≤ K →
    IsCompact {h : LittleHolder γ | h.1.1 0 = 0 ∧
      ∀ x y : I, |h.1.1 x - h.1.1 y| ≤ K * |(x : ℝ) - y| ^ γ₁}

def SnIncrement : Prop :=
  ∀ Φ : Process, Basic Φ → SignMoments Φ → SnBound Φ

def BnIncrement : Prop :=
  ∀ Φ : Process, Basic Φ → Independence Φ → BnBound Φ

def NodeReplacement : Prop :=
  ∀ Φ : Process, Basic Φ → Replacement Φ → AbsDev Φ → SnBound Φ → BnBound Φ → NodeClose Φ

def FddLimit : Prop :=
  BoundedCLT → SlutskyAcross →
    ∀ (Φ : Process) [∀ n, IsProbabilityMeasure (Φ.P n)],
      Basic Φ → Independence Φ → NodeClose Φ → FddConv Φ

def LawFromTightAndFdd : Prop :=
  LittleHolderClosed → HolderCompact →
    ∀ (Φ : Process) [∀ n, IsProbabilityMeasure (Φ.P n)],
      Basic Φ → SnBound Φ → BnBound Φ → FddConv Φ → PairLaw Φ

/-- The decomposition of the rescaled odometer. It holds for every sample, by the definition of `R_i`. -/
def NodeIdentities : Prop :=
  ∀ (Φ : Process) (n : ℕ), 1 ≤ n → ∀ ω : Φ.Ω n,
    Yproc n (Φ.uR n ω)
      = (2 : ℝ) • pinEnd (sPath Φ n ω) - (2 : ℝ) • pinEnd (iPath Φ n ω) - mErr Φ n ω + rErr Φ n ω

def ErrorsVanish : Prop :=
  ∀ (Φ : Process) (β : ℝ), 0 < β → β < 1 / 2 →
    Basic Φ → SignMoments Φ → LpBounds Φ β → ErrorsSmall Φ

def InputIntegral : Prop :=
  ∀ Φ : Process, Basic Φ → BnBound Φ → InputClose Φ

/-- The last step: the continuous map `(f, g) ↦ 2 P (f - ∫ g)`, Slutsky, and the
inclusion into the continuous functions. -/
def SpatialAssembly : Prop :=
  SlutskyAcross → NodeIdentities →
    ∀ (Φ : Process) [∀ n, IsProbabilityMeasure (Φ.P n)],
      Basic Φ → PairLaw Φ → ErrorsSmall Φ → InputClose Φ →
        ConvUniform Φ.P Φ.uR ∧ ConvHolder Φ.P Φ.uR

/-! ### These statements are enough -/

theorem conv_of_rows
    (clt : BoundedCLT) (slutsky : SlutskyAcross)
    (closed : LittleHolderClosed) (compact : HolderCompact)
    (sn : SnIncrement) (bn : BnIncrement) (node : NodeReplacement) (fdd : FddLimit)
    (law : LawFromTightAndFdd) (ids : NodeIdentities) (errors : ErrorsVanish)
    (input : InputIntegral) (assembly : SpatialAssembly)
    (Φ : Process) [∀ n, IsProbabilityMeasure (Φ.P n)] (β : ℝ) (hβ : 0 < β) (hβ' : β < 1 / 2)
    (basic : Basic Φ) (signs : SignMoments Φ) (indep : Independence Φ)
    (repl : Replacement Φ) (dev : AbsDev Φ) (bounds : LpBounds Φ β) :
    ConvUniform Φ.P Φ.uR ∧ ConvHolder Φ.P Φ.uR := by
  have hS : SnBound Φ := sn Φ basic signs
  have hB : BnBound Φ := bn Φ basic indep
  have hN : NodeClose Φ := node Φ basic repl dev hS hB
  have hF : FddConv Φ := fdd clt slutsky Φ basic indep hN
  have hP : PairLaw Φ := law closed compact Φ basic hS hB hF
  exact assembly slutsky ids Φ basic hP (errors Φ β hβ hβ' basic signs bounds) (input Φ basic hB)

end ArwInterface
