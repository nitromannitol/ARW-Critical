/-
The definitions of `ArwHockey/Statements.lean` that the statements of the challenge use, restated under their names.
Line numbers are lines of `supplementary/stationary-state/hockey.tex`. The comparator rejects the solution if a
definition used by a statement differs.
-/
import ArwHockeyAudit.Vocabulary.Density

open Filter MeasureTheory ArwMonotonicity ArwDensity ProbabilityTheory
open scoped Topology NNReal

namespace ArwHockey

/-- Line 58: `V_L = {1, ..., L}^d`. It has `L ^ d` sites. -/
def vbox (d L : ℕ) : Finset (Site d) :=
  Finset.Icc (fun _ => (1 : ℤ)) (fun _ => (L : ℤ))

/-- Lines 58-60, on any finite set: the law of the stable configuration after `k` additions at
independent uniform sites, starting from the empty set. A pattern is `true` at a sleeper.
On the empty set and `k ≥ 1` this is the zero function; no statement uses that case. -/
noncomputable def chain (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (k : ℕ) : (V → Bool) → ℝ :=
  (driven d lam V)^[k] (Pi.single (fun _ => false) 1)

/-- Line 60 and lines 76-78: the law of the whole trajectory `w_0, ..., w_K`. The factor
`driven d lam V (Pi.single x 1) y` is the probability of going from `x` to `y` in one step. -/
noncomputable def pathLaw (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (K : ℕ)
    (γ : Fin (K + 1) → (V → Bool)) : ℝ :=
  (if γ 0 = fun _ => false then 1 else 0) *
    ∏ j : Fin K, driven d lam V (Pi.single (γ j.castSucc) 1) (γ j.succ)

/-- Line 59 and line 61: `|w| / n` with `n = L ^ d`. -/
noncomputable def frac {d L : ℕ} (y : vbox d L → Bool) : ℝ :=
  (occ y : ℝ) / (L : ℝ) ^ d

/-- The limiting curve `min {t, zeta_c}` (lines 67-70 and 74), with `rhoC` for `zeta_c`. -/
noncomputable def curve (d : ℕ) (lam t : ℝ) : ℝ :=
  min t (rhoC d lam : ℝ)

end ArwHockey
