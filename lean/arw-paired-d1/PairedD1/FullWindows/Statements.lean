/-
The stochastic sandpile in dimension one: a window of `g` sites is rarely full. `partJ0_of` takes
this from the single statements. Line numbers "l." are those of `paired.tex`.

l.1945 takes this from the density being below one (cited there) and the concentration of the
density. Here it comes from two sites and the product bound over blocks (l.174). Nothing is said
about the density.
-/
import PairedD1.Pile.Statements

open MeasureTheory ArwStacks ArwDensity ArwHyper

namespace ArwPaired

/-- Two sites, both occupied in the stationary law. The value is `5 / 16`: with both phases equal
to one, the two arrows of index `-1` and `0` at each site pointing at the other site give a
reverse input `(2, 2)`, and the chance of this is `1 / 16`. -/
def PairFull : Prop :=
  ((lineZ 2).stat parityBits).real {x | ∀ i, x i = true} ≤ 5 / 16

/-- All `g` sites occupied, in blocks of two: `3 * (5 / 16) = 15 / 16` for each block. -/
def FullWindow : Prop :=
  ∀ g : ℕ, ((lineZ g).stat parityBits).real {x | ∀ i, x i = true} ≤ (15 / 16 : ℝ) ^ (g / 2)

/-- From two sites to `g` sites by `eq:prod` with blocks of length two, and a last block of
length one when `g` is odd. -/
def FullFromPair : Prop := PairFull → BlockProduct → ModelsExist → FullWindow

/-- l.1945: "`π_g` assigns probability at most `C e^{-cg}` to full occupation". -/
def FullExp : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : ℕ,
    ((lineZ g).stat parityBits).real {x | ∀ i, x i = true} ≤ C * Real.exp (-(c * g))

theorem partJ0_of (pPair : PairFull) (pProd : BlockProduct) (pModels : ModelsExist)
    (pFrom : FullFromPair) : FullExp := by
  have h := pFrom pPair pProd pModels
  set c : ℝ := Real.log (16 / 15) / 2 with hc
  have hc0 : 0 < c := by
    have := Real.log_pos (show (1 : ℝ) < 16 / 15 by norm_num)
    positivity
  refine ⟨c, Real.exp c, hc0, Real.exp_pos _, fun g => le_trans (h g) ?_⟩
  have hq : (15 / 16 : ℝ) = Real.exp (-(2 * c)) := by
    have h2 : 2 * c = Real.log (16 / 15) := by rw [hc]; ring
    rw [h2, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hg : (g : ℝ) ≤ 2 * ((g / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show g ≤ 2 * (g / 2) + 1 by omega)
  have h3 := mul_le_mul_of_nonneg_left hg hc0.le
  linarith

end ArwPaired
