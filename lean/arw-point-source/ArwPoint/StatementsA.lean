/-
Block statements on the walks and the instruction lists: visit counts of independent walks
(`l:walk`, `l:parity`), local stationarity under large odometers (`p:high`) and the noise of the
jump directions (`l:grad_green`, the tail of `Φ_y`, `l:dir_lp`, and the failure probabilities of
`(T3)`, `(T4)`).

Definitions and `def ... : Prop` only; the proofs are in other files.
Line numbers "l." are those of results/06-point-source-shape/source.tex at commit 3a349ca743da.

Where the statements differ from the text:
* the walks of `l:walk` are realized by stacks of uniform directions (`arrowMeasure`): `walkOdo` is
  the odometer of the stacks without sleep instructions, which has the law of the visit counts;
* `l:walk` is stated for deterministic starting numbers only; its Poisson form is used in the text
  for `p:rho_eq` alone, which for activated random walk is taken from the density theorem;
* `l:parity` is used by the sandpile alone and is not proved;
* `p:high` is stated for activated random walk only;
* `l:dir_lp`(b) asks only for the cap `u ≤ M R²`, not for a whole tuple.
-/
import ArwPoint.StatementsInner2

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-! ### Visit counts (l.232-273) -/

/-- The number of jumps from `x` when the `h` particles in `V` walk along the stacks of directions
`a` until they leave `V`: the odometer of the stacks without sleep instructions. -/
noncomputable def walkOdo (d : ℕ) (V : Finset (Site d)) (h : Site d → ℕ)
    (a : Site d → ℕ → Fin d × Bool) (x : Site d) : ℕ∞ :=
  odoV d V (h, fun y k => some (a y k)) x

/-- `(G_Q h)_j`. -/
noncomputable def meanVisits (d : ℕ) (Q : Finset (Site d)) (h : Site d → ℕ) (j : Q) : ℝ :=
  pot d Q (fun i => (h i : ℝ)) j

/-- The non-sleep directions of the instruction lists are independent uniform directions. -/
def ArrowPush : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ), 0 < lam →
    Measurable ((arwModel d lam).arrow) ∧
    (instrMeasure d lam).map (arwModel d lam).arrow = arrowMeasure d

/-- Domination of the activated walk by the free walks (l.239, l.679, l.1089). -/
def JumpsLeWalk : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ) (Q : Finset (Site d)) (h : Site d → ℕ)
    (ins : Site d → ℕ → Instr d), (∀ y ∈ Q, {j | ins y j ≠ none}.Infinite) →
      ∀ x, (arwModel d lam).jumps Q h ins x ≤ walkOdo d Q h ((arwModel d lam).arrow ins) x

/-- Lemma `walk` (l.234-240). The value `⊤` counts as a deviation. -/
def WalkConc : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ c : ℝ, 0 < c ∧
    ∀ m : ℕ, 1 ≤ m → ∀ (z : Site d) (h : Site d → ℕ) (j : ArwDensity.shift d z (cube d m))
      (t : ℝ), 0 < t →
      let w := meanVisits d (ArwDensity.shift d z (cube d m)) h j
      arrowMeasure d {a | ∀ n : ℕ, walkOdo d (ArwDensity.shift d z (cube d m)) h a j = n →
          t ≤ |(n : ℝ) - w|}
        ≤ ENNReal.ofReal (2 * Real.exp (-c * t ^ 2 / (Real.log (2 * m) * (w + t))))

/-- Lemma `parity` (l.253-257). -/
def WalkParity : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ c : ℝ, 0 < c ∧
    ∀ m : ℕ, 1 ≤ m → ∀ (z : Site d) (h : Site d → ℕ) (b : ℝ), 0 < b →
      let Q := ArwDensity.shift d z (cube d m)
      (∀ j : Q, b ≤ meanVisits d Q h j) → ∀ β : Q → Bool,
      arrowMeasure d {a | ∀ j : Q, (walkOdo d Q h a j).toNat % 2 = (β j).toNat}
        ≤ ENNReal.ofReal ((1 / 2) ^ Q.card *
            (2 + 2 ^ Q.card * Real.exp (-c * b / Real.log (2 * m))))

/-! ### `p:high` (l.667-676) -/

/-- Proposition `high` for activated random walk. -/
def HighARW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ c : ℝ, 0 < c ∧ ∃ C4 C5 : ℝ,
    ∀ lam : ℝ, 0 < lam → ∀ m : ℕ, 1 ≤ m → ∀ (z : Site d) (h : Site d → ℕ),
      let Q := ArwDensity.shift d z (cube d m)
      ∀ (E : Set (Q → Bool)) (k : ℕ),
        C4 * ((m : ℝ) ^ 2 + Real.log (2 * m) * Q.card) ≤ k →
        instrMeasure d lam {ins | (∀ j : Q, (k : ℕ∞) ≤ (arwModel d lam).jumps Q h ins j) ∧
            (fun j : Q => (arwModel d lam).occ Q h ins j) ∈ E}
          ≤ 3 * (gridNet d Q).stat (iidBits fun _ => lam / (1 + lam)) E
            + ENNReal.ofReal (C5 * Q.card * Real.exp (-c * k / Real.log (2 * m)))

/-! ### Direction noise (l.722-793, l.800-810) -/

/-- `Q ∪ ∂Q`. -/
def nbhd (Q : Finset (Site d)) : Finset (Site d) :=
  Q ∪ Q.biUnion fun q => Finset.univ.image (nbr q)

/-- Lemma `grad_green` (l.722-727), with `α₁ = 2d / (2d - 1)`. -/
def GradGreen : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ z : Site d,
    ∀ x ∈ ArwDensity.shift d z (cube d s),
      let Q := ArwDensity.shift d z (cube d s)
      let α₁ : ℝ := 2 * d / (2 * d - 1)
      (∑ y ∈ nbhd Q, ∑ e : Fin d × Bool,
          |greenAt d Q x (nbr y e) - greenAt d Q x y| ^ α₁) ^ α₁⁻¹
        ≤ C * (s : ℝ) ^ ((1 : ℝ) / 2)

/-- The tail of `Φ_y` (l.750-755). -/
def PhiTail : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ M : ℝ, 1 ≤ M → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ,
    ∀ R : ℕ, 1 ≤ R → ∀ (y : Site d) (t : ℝ), 0 < t →
      arrowMeasure d {a | t < phiDir a M R y} ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ 2))

/-- Lemma `dir_lp`, first part (l.757-762): `(T1)` fails with exponentially small probability. -/
def DirLpProb : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ A M : ℝ, 0 < A → 1 ≤ M →
    ∃ c : ℝ, 0 < c ∧ ∃ C C1 : ℝ, ∀ R : ℕ, 1 ≤ R →
      arrowMeasure d {a | ¬ T1 a ⌈A * R⌉₊ M R C1} ≤ ENNReal.ofReal (C * Real.exp (-c * R))

/-- Lemma `dir_lp`, second part (l.763-766). -/
def DirLpBound : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ M C1 : ℝ, 1 ≤ M → ∃ C : ℝ,
    ∀ (a : Site d → ℕ → Fin d × Bool) (N R : ℕ), 1 ≤ R → ∀ u : Site d → ℕ,
      (∀ x ∈ nbox (0 : Site d) (N + 1), (u x : ℝ) ≤ M * (R : ℝ) ^ 2) → T1 a N M R C1 →
      ∀ s : ℕ, 1 ≤ s → ∀ z : Site d,
        let Q := ArwDensity.shift d z (cube d s)
        Q ⊆ nbox (0 : Site d) N → ∀ x : Q,
          |pot d Q (fun i => divE a u i) x| ≤ C * (R : ℝ) ^ ((3 : ℝ) / 2) * (s : ℝ) ^ ((1 : ℝ) / 2)

/-- `(T3)` fails with exponentially small probability (l.800-803). -/
def StepDirProb : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ A M : ℝ, 0 < A → 1 ≤ M → ∀ n : ℕ, 1 ≤ n →
    ∀ φ : E d → ℝ, IsTest A φ → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ,
      ∀ lev : Site d → ℚ, (∀ b, 0 ≤ lev b ∧ (lev b : ℝ) ≤ M) → ∀ R : ℕ, 1 ≤ R →
        arrowMeasure d {a | δ < |stepSum a ⌈A * R⌉₊ R (stepLevel n lev R) φ|}
          ≤ ENNReal.ofReal (C * Real.exp (-c * (R : ℝ) ^ d))

/-- `(T4)` fails with exponentially small probability (l.805-810). The constant `C6` does not depend
on the step `h`. -/
def FluctDirProb : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ A M : ℝ, 0 < A → 1 ≤ M → ∃ C6 : ℝ,
    ∀ h : ℝ, 0 < h → ∀ n : ℕ, 1 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ,
      ∀ lev : Site d → ℚ, (∀ b, 0 ≤ lev b ∧ (lev b : ℝ) ≤ M) → ∀ R : ℕ, 1 ≤ R →
        arrowMeasure d {a | C6 * Real.sqrt h * (R : ℝ) ^ d <
            ∑ y ∈ nbox (0 : Site d) ⌈A * R⌉₊, psiDir a M h R (stepLevel n lev R y) y}
          ≤ ENNReal.ofReal (C * Real.exp (-c * (R : ℝ) ^ d))

end ArwPoint
