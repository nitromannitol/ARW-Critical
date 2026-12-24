/-
The definitions of the module `ArwInterface/Facts.lean` (library `ArwInterface` of this folder) that the statement of the
challenge uses, restated under their library names. The code is copied from that module, and the
comparator rejects the solution if a definition used by the statement differs.
-/
import ArwInterfaceAudit.Vocabulary.Model
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

/-- For each `n` a space and the variables of the model on it. -/
structure Process where
  Ω : ℕ → Type
  mΩ : ∀ n, MeasurableSpace (Ω n)
  P : ∀ n, Measure (Ω n)
  /-- `u_j`: the number of jumps emitted from `j`. -/
  u : ∀ n, ℕ → Ω n → ℕ
  /-- The site of the addition number `r < n`. -/
  X : ∀ n, ℕ → Ω n → ℕ
  /-- `σ_j(k)`: the sign number `k` of the direction stack at `j`, counted from `0`. -/
  sig : ∀ n, ℕ → ℕ → Ω n → ℤ
  /-- The first stable state. -/
  xi : ∀ n, ℕ → Ω n → ℕ
  /-- The final stable state. -/
  eta : ∀ n, ℕ → Ω n → ℕ

attribute [instance] Process.mΩ

/-- The model as a process. -/
noncomputable def modelProcess (lam : ℝ) : Process where
  Ω := Sample
  mΩ := fun _ => inferInstance
  P := sampleLaw lam
  u := modelU
  X := modelX
  sig := modelSig
  xi := modelXi
  eta := modelEta

/-! ### Numbers which depend on `n` and the site only -/

/-- `m_i = i (n + 1 - i)` as a natural number (`i ≤ n + 1`). -/
def mNat (n i : ℕ) : ℕ := i * (n + 1 - i)

/-- `m_i = i (L - i)`, `L = n + 1`. -/
def m (n i : ℕ) : ℝ := (i : ℝ) * ((n : ℝ) + 1 - i)

/-- `s_i = min (i, L - i)`. -/
def s (n i : ℕ) : ℝ := min (i : ℝ) ((n : ℝ) + 1 - i)

/-- `G_ij = 2 min (i,j) (L - max (i,j)) / L`. -/
noncomputable def G (n i j : ℕ) : ℝ :=
  2 * min (i : ℝ) j * ((n : ℝ) + 1 - max (i : ℝ) j) / ((n : ℝ) + 1)

/-- `a_ij = 2·1{j<i} + 1{j=i} - 2i/L`. -/
noncomputable def a (n i j : ℕ) : ℝ :=
  2 * (if j < i then 1 else 0) + (if j = i then 1 else 0) - 2 * (i : ℝ) / ((n : ℝ) + 1)

/-! ### The variables made from a process -/

namespace Process

variable (Φ : Process) (n : ℕ)

/-- `H_j`: the number of additions at `j`. -/
def H (j : ℕ) (ω : Φ.Ω n) : ℕ := ((Finset.range n).filter fun r => Φ.X n r ω = j).card

/-- `M_j`: the sum of the first `u_j` signs at `j`, that is, jumps to the right minus jumps to
the left. -/
def M (j : ℕ) (ω : Φ.Ω n) : ℤ := ∑ k ∈ Finset.range (Φ.u n j ω), Φ.sig n j k ω

/-- `M*_j`: the sum of the first `m_j` signs at `j`. -/
def Mstar (j : ℕ) (ω : Φ.Ω n) : ℤ := ∑ k ∈ Finset.range (mNat n j), Φ.sig n j k ω

/-- `Y_i = u_i - m_i`. -/
def Y (i : ℕ) (ω : Φ.Ω n) : ℝ := (Φ.u n i ω : ℝ) - m n i

/-- The remainder `R_i` of `eq:rem`. -/
noncomputable def R (i : ℕ) (ω : Φ.Ω n) : ℝ :=
  Φ.Y n i ω - ∑ j ∈ Finset.Icc 1 n, G n i j * ((Φ.H n j ω : ℝ) - 1)
    - ∑ j ∈ Finset.Icc 1 n, a n i j * (Φ.M n j ω : ℝ)

/-- The slope `D_k = R_{k+1} - R_k`, for `k ≤ n`. -/
noncomputable def D (k : ℕ) (ω : Φ.Ω n) : ℝ := Φ.R n (k + 1) ω - Φ.R n k ω

end Process

/-! ### The exponent of the number fluctuations -/

/-- `β` is an exponent of Theorem `intro:variance` at the sleep rate `lam`. The conditions are
those inside `ArwHyper.Fluctuations`, which says that such a `β` exists for every `lam > 0`. -/
def Exponent (lam β : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
    ArwHyper.TailAt lam β c C ∧
    (∀ (V : Finset (Site 1)) (x : ℤ) (n : ℕ), 1 ≤ n → ArwHyper.seg x n ⊆ V →
      ArwHyper.varV lam V (ArwHyper.seg x n) ≤ C * (n : ℝ) ^ (2 * β)) ∧
    ∀ μ : Measure (Site 1 → Bool), IsWiredLimit 1 lam μ → ∀ (x : ℤ) (n : ℕ), 1 ≤ n →
      ArwHyper.varZ μ (ArwHyper.seg x n) ≤ C * (n : ℝ) ^ (2 * β)

end ArwInterface
