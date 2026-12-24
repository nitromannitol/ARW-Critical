/-
Survival below density one by repeated boxes: the scales, the marks, and the trials of a box.
Definitions only.

A jump is built from the top level down. At level `m` a category is drawn: local, a long jump
between boxes of the level (`cat = 1`), or anything else. A trial of a box reads the marks of its own
sites up to its own level, so the jumps which it hands up are still undetermined above that level.
-/
import LongRange.Walk

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

variable {d : ℕ}

/-! ## Constants -/

/-- The density `r = (1 + s) / 2` at which survival is proved. -/
noncomputable def rOf (lam : ℝ) : ℝ := (1 + sOf lam) / 2

/-- `g = r - s`. -/
noncomputable def gOf (lam : ℝ) : ℝ := uOf lam / 2

/-- The survival probability `a` of a box trial. -/
noncomputable def aOf (lam : ℝ) : ℝ := uOf lam * (1 - Real.exp (-(gOf lam / 2))) / 2

/-- `q = a / 2`. -/
noncomputable def qOf (lam : ℝ) : ℝ := aOf lam / 2

/-- The number `k` of jumps used by a box which is not the root box. -/
noncomputable def kOf (lam : ℝ) : ℕ := ⌈2 / qOf lam⌉₊

/-- `κ = c₀ 8^(-d) (1 + √d)^(-d-1)`. -/
noncomputable def kappaOf (d : ℕ) (c₀ : ℝ) : ℝ :=
  c₀ * (8 : ℝ) ^ (-(d : ℝ)) * (1 + Real.sqrt d) ^ (-((d : ℝ) + 1))

/-- `η`. -/
noncomputable def etaOf (lam c₀ : ℝ) : ℝ :=
  min (gOf lam / 16) (min (c₀ / (8 * ((kOf lam : ℝ) + 2))) 1)

/-- `K = ⌊η / ε⌋`, the number of arrivals of a trial at level one. -/
noncomputable def bigK (d : ℕ) (lam c₀ α : ℝ) : ℕ := ⌊etaOf lam c₀ / eps d α⌋₊

/-- `Θ = κ η ε^(-1/2) / 16`. -/
noncomputable def bigTheta (d : ℕ) (lam c₀ α : ℝ) : ℝ :=
  kappaOf d c₀ * etaOf lam c₀ * eps d α ^ (-(1 / 2 : ℝ)) / 16

/-- `J_*`. -/
noncomputable def jStar (d : ℕ) (lam c₀ α : ℝ) : ℕ :=
  min (⌈bigTheta d lam c₀ α / 4⌉₊ / 2) (bigK d lam c₀ α)

/-- The mass of the step law outside the ball of radius `ρ`. -/
noncomputable def tailMass (d : ℕ) (α ρ : ℝ) : ℝ := (stepLaw d α).real {y | ρ < euclNorm y}

/-- The constants of the walk (Lemma 1). -/
def WalkConst (d : ℕ) (c₀ C₀ : ℝ) : Prop :=
  0 < c₀ ∧ c₀ ≤ 1 ∧ 1 ≤ C₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
    (Summable fun x : Site d => weight α x) ∧ HasSum (fun x : Site d => stepP α x) 1 ∧
    c₀ * α ≤ eps d α ∧ eps d α ≤ C₀ * α ∧
    (∀ y : Site d, 0 ≤ stepP α y ∧ stepP α y ≤ eps d α) ∧
    ∀ ρ : ℝ, 1 ≤ ρ → c₀ * ρ ^ (-α) ≤ tailMass d α ρ ∧ tailMass d α ρ ≤ C₀ * ρ ^ (-α)

/-- How small `α` is taken. Nothing here depends on the level. -/
def Small (d : ℕ) (lam c₀ C₀ α : ℝ) : Prop :=
  α ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧ eps d α ≤ 1 / 2 ∧
  max 2 (kOf lam : ℝ) ≤ etaOf lam c₀ / eps d α ∧
  C₀ * (1 + 1 / c₀) * eps d α ^ (1 / 2 : ℝ) ≤ gOf lam / 8 ∧
  1 / 2 ≤ eps d α ^ α ∧ α * (1 + 2 / (d : ℝ)) ≤ 1 / 2 ∧
  1 / 2 ≤ (102 : ℝ) ^ (-α) * (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-(α / d)) ∧
  8 * ((kOf lam : ℝ) + 1) ≤ bigTheta d lam c₀ α ∧
  Real.exp (-(bigTheta d lam c₀ α / 16)) ≤ 3 * aOf lam / 8 ∧
  3 * ∑' n : ℕ, Real.exp (-(qOf lam * jStar d lam c₀ α * (n + 1) / 8)) ≤ 1 / 3

/-- The standing hypotheses. -/
def Setting (d : ℕ) (lam c₀ C₀ α : ℝ) : Prop :=
  1 ≤ d ∧ 0 < lam ∧ WalkConst d c₀ C₀ ∧ Small d lam c₀ C₀ α

/-- What the scales depend on. -/
structure Scale where
  /-- The exponent. -/
  α : ℝ
  /-- The number of arrivals at level one. -/
  K : ℕ
  /-- The number of jumps used by a box which is not the root box. -/
  k : ℕ
  /-- The constant of the long-jump component. -/
  κ : ℝ

/-- The scale data for given constants. -/
noncomputable def scaleOf (d : ℕ) (lam c₀ α : ℝ) : Scale :=
  ⟨α, bigK d lam c₀ α, kOf lam, kappaOf d c₀⟩

/-! ## Scales -/

/-- `ρ₀ = 0`, `ρ_n = 2^(n/d)`. -/
noncomputable def rho (d n : ℕ) : ℝ := if n = 0 then 0 else (2 : ℝ) ^ ((n : ℝ) / d)

/-- `Λ = ⌈ε^(-1/(2α))⌉`. -/
noncomputable def lamBox (d : ℕ) (α : ℝ) : ℕ := ⌈eps d α ^ (-(1 / (2 * α)))⌉₊

/-- `K_n = 2^(n-1) K`, the number of boxes of level `n - 1` in a trial of level `n`. -/
def kn (sc : Scale) (n : ℕ) : ℕ := 2 ^ (n - 1) * sc.K

/-- `M_n`, the least odd integer which is at least `100 K_n max(1, ρ_{n-1}) Λ`. -/
noncomputable def side (d : ℕ) (sc : Scale) (n : ℕ) : ℕ :=
  2 * (⌈100 * (kn sc n : ℝ) * max 1 (rho d (n - 1)) * (lamBox d sc.α : ℝ)⌉₊ / 2) + 1

/-- The longest step which counts as local at level `n`. -/
noncomputable def cut (d : ℕ) (sc : Scale) (n : ℕ) : ℝ := (side d sc n : ℝ) / (100 * (kn sc n : ℝ))

/-- `ω_n = κ M_n^(-α) ρ_n^(-α)`. -/
noncomputable def omegaN (d : ℕ) (sc : Scale) (n : ℕ) : ℝ :=
  sc.κ * (side d sc n : ℝ) ^ (-sc.α) * rho d n ^ (-sc.α)

/-- The offsets `|z|_∞ ≤ M_n / 8`. -/
def zBox (d : ℕ) (sc : Scale) (n : ℕ) : Set (Site d) := {z | ∀ i, 8 * |z i| ≤ (side d sc n : ℤ)}

/-- The offsets `|w|_∞ ≤ M_n / 4`. -/
def wBox (d : ℕ) (sc : Scale) (n : ℕ) : Set (Site d) := {z | ∀ i, 4 * |z i| ≤ (side d sc n : ℤ)}

/-- The number of long jumps which a successful trial of level `n` hands up (`m_0` is not used). -/
noncomputable def mOut (d : ℕ) (sc : Scale) : ℕ → ℕ
  | 0 => 0
  | 1 => ⌈(sc.K : ℝ) * omegaN d sc 1 / 4⌉₊
  | n + 2 => ⌈(kn sc (n + 2) : ℝ) * (mOut d sc (n + 1) : ℝ) * omegaN d sc (n + 2) / 4⌉₊

/-! ## The laws of the parts of a jump -/

/-- `D_n`: the step law conditioned on `|y| > ρ_n`; `D_0` is the step law. -/
noncomputable def dLaw (d : ℕ) (sc : Scale) (n : ℕ) : Measure (Site d) :=
  cond (stepLaw d sc.α) {y | rho d n < euclNorm y}

/-- The local steps of level `n`. -/
def locSet (d : ℕ) (sc : Scale) (n : ℕ) : Set (Site d) := {y | euclNorm y ≤ cut d sc n}

/-- The local part of `D_{n-1}`. -/
noncomputable def vLaw (d : ℕ) (sc : Scale) (n : ℕ) : Measure (Site d) :=
  cond (dLaw d sc (n - 1)) (locSet d sc n)

/-- `p_n`. -/
noncomputable def pN (d : ℕ) (sc : Scale) (n : ℕ) : ℝ := (dLaw d sc (n - 1)).real (locSet d sc n)

/-- The uniform offset. -/
noncomputable def zLaw (d : ℕ) (sc : Scale) (n : ℕ) : Measure (Site d) := uniformOn (zBox d sc n)

/-- The long-jump component: the law of `M_n J + z - w`. -/
noncomputable def compLaw (d : ℕ) (sc : Scale) (n : ℕ) (w : Site d) : Measure (Site d) :=
  ((dLaw d sc n).prod (zLaw d sc n)).map fun p => (side d sc n : ℤ) • p.1 + p.2 - w

/-- What is left of `D_{n-1}`, normalised. -/
noncomputable def resLaw (d : ℕ) (sc : Scale) (n : ℕ) (w : Site d) : Measure (Site d) :=
  open Classical in
  if w ∈ wBox d sc n then
    (ENNReal.ofReal (1 - pN d sc n - omegaN d sc n))⁻¹ •
      ((dLaw d sc (n - 1)).restrict (locSet d sc n)ᶜ
        - ENNReal.ofReal (omegaN d sc n) • compLaw d sc n w)
  else cond (dLaw d sc (n - 1)) (locSet d sc n)ᶜ

/-- The category: `0` local, `1` the long-jump component, `2` the rest. -/
noncomputable def catLaw (d : ℕ) (sc : Scale) (n : ℕ) : Measure (Fin 3) :=
  ENNReal.ofReal (pN d sc n) • Measure.dirac 0 + ENNReal.ofReal (omegaN d sc n) • Measure.dirac 1
    + ENNReal.ofReal (1 - pN d sc n - omegaN d sc n) • Measure.dirac 2

end Short
end ArwLongrange
