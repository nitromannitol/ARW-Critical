/-
Identification of the driven density of the stochastic sandpile on `ℤ^d`, `d ≥ 2`, with the fixation
threshold (`sd:prop:ident`), and what it gives for `t:strict`: definitions and statements only,
proved in the other files of this folder.

Line numbers "l." are those of driven.tex (SHA256 802fbba52fdb). The identification itself is
`ArwHighDim.IdentSSM`, stated in `HighDim/Statements.lean` and used unchanged.

Where the statements say more or less than the text:
* fixation is finiteness of the odometer of `ℤ^d` built from stacks of directions; continuous time
  is not formalised;
* `t:strict` is stated here for `d ≥ 2` only.
-/
import HighDim.Statements
import ArwPoint.StatementsInner2

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwHighDim

/-! ### The targets -/

/-- `StrictFixation` for `d ≥ 2`. -/
def StrictFixationTwo : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ℝ≥0, (r : ℝ) < lowerBound d → SFixates d r

/-- `StrictBound` for `d ≥ 2`. -/
def StrictBoundTwo : Prop := ∀ d : ℕ, 2 ≤ d → lowerBound d ≤ (rhoCS d : ℝ)

/-- l.220, Step 3: below the driven density the sandpile fixates. -/
def SubFix : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
    Concentrates d (fun _ => parityBits) ρ → ∀ r : ℝ≥0, (r : ℝ) < ρ → SFixates d r

/-- l.220, Step 3: above the driven density it does not fixate. -/
def SuperNoFix : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
    Concentrates d (fun _ => parityBits) ρ → ∀ r : ℝ≥0, ρ < (r : ℝ) → ¬ SFixates d r

/-! ### The finite-volume odometer of the sandpile, every dimension `d ≥ 1` -/

/-- The configuration read from the site `z`. -/
def shiftCfg {d : ℕ} {β : Type*} (z : Site d) (f : Site d → β) : Site d → β := fun y => f (y + z)

/-- Monotonicity in the volume and in the particles, exhaustion by cubes, restriction, translation,
measurability, finiteness, support and the particle balance of a stabilized finite set. -/
structure SOdoFacts (d : ℕ) [NeZero d] : Prop where
  mono_set : ∀ (V W : Finset (Site d)) (ω : SStacks d), V ⊆ W → ∀ x, sOdoV d V ω x ≤ sOdoV d W ω x
  cubes : ∀ (ω : SStacks d) (x : Site d), sOdometer d ω x = ⨆ n : ℕ, sOdoV d (nbox 0 n) ω x
  mono_input : ∀ (V : Finset (Site d)) (h h' : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool),
    h ≤ h' → ∀ x, sOdoV d V (h, a) x ≤ sOdoV d V (h', a) x
  restrict : ∀ (A V : Finset (Site d)) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool), A ⊆ V →
    (∀ y, sOdoV d V (h, a) y ≠ ⊤) → ∀ x ∈ A,
    sOdoV d V (h, a) x
      = sOdoV d A (fun z => h z
          + arrivals a (fun y => (sOdoV d V (h, a) y).toNat) (V \ A) z, a) x
  translate : ∀ (z : Site d) (W : Finset (Site d)) (h : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool) (y : Site d),
    sOdoV d (W.image fun w => w - z) (shiftCfg z h, shiftCfg z a) y = sOdoV d W (h, a) (y + z)
  law_shift : ∀ z : Site d, MeasurePreserving (shiftCfg z) (arrowMeasure d) (arrowMeasure d)
  meas : ∀ (V : Finset (Site d)) (x : Site d), Measurable fun ω : SStacks d => sOdoV d V ω x
  finite : ∀ (V : Finset (Site d)) (h : Site d → ℕ),
    ∀ᵐ a ∂arrowMeasure d, ∀ x, sOdoV d V (h, a) x ≠ ⊤
  outside : ∀ (V : Finset (Site d)) (ω : SStacks d) (x : Site d), x ∉ V → sOdoV d V ω x = 0
  balance : ∀ (V : Finset (Site d)) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool),
    (∀ y, sOdoV d V (h, a) y ≠ ⊤) →
    let u : Site d → ℕ := fun y => (sOdoV d V (h, a) y).toNat
    ∀ x, u x ≤ h x + arrivals a u V x ∧ (x ∈ V → h x + arrivals a u V x - u x ≤ 1)

def SOdoBasics : Prop := ∀ (d : ℕ) [NeZero d], SOdoFacts d

/-! ### The sandpile inside activated random walk

With parity `0` a site is stable with one particle and, from two on, emits a jump, after which it
emits with one. This is activated random walk whose lists read sleep, jump, jump, sleep, jump, jump.
With parity `1` they read jump, sleep, jump, jump, sleep. -/

/-- A sleep attempt at the index `i` when `(i + 2b) % 3 = 0`, the directions of `a` in order at the
other indices. -/
def weaveSite {d : ℕ} (b : Bool) (a : ℕ → Fin d × Bool) (i : ℕ) : Instr d :=
  if (i + if b then 2 else 0) % 3 = 0 then none
  else some (a ((Finset.range i).filter fun j => (j + if b then 2 else 0) % 3 ≠ 0).card)

/-- The instruction lists which play the sandpile with initial parities `π`. -/
def weave {d : ℕ} (π : Site d → Bool) (a : Site d → ℕ → Fin d × Bool) : Site d → ℕ → Instr d :=
  fun y => weaveSite (π y) (a y)

end ArwHighDim
