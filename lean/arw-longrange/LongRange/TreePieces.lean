/-
Two one-sided bounds for the truncated-history process at the density `r = (1 + s) / 2`: the mean
operator increases the number of pending visits, and a root which reads the bit `0` has at least
`p u` of them in the mean. They replace the rank identities where only the survival of the tree is
needed. Statement only.
-/
import LongRange.Tree

open ArwMonotonicity

namespace ArwLongrange

/-- **The supercritical drift of the number `W` of pending visits**, in place of the rank identities
(lines 107 to 112) for the lower bound of lines 146 to 157: `M W ≥ (1 + u / 8) W` at every state,
also where `W = 0`, and `ν₀ W ≥ p u`. Here `r = (1 + s) / 2`, the step law `Q` is any one with
masses at most `κ`, and the retention `p` is near `1`.

Route: the weights of a visit are nonnegative and sum to `1`. A visit which finds no earlier vertex
at its site has `p (u + r) = p (1 + u / 2)` retained children in the mean, and one which finds a
stored bit has at least `p u`. A vertex `m < 2 ^ (h + 1)` has fewer than `2 ^ (h + 1)` earlier
vertices, so it finds one with probability at most `2 ^ (h + 1) κ`. Hence every visit, whatever the
earlier ones did, has in the mean at least `p (1 + u / 2) (1 - 2 ^ (h + 1) κ)`, which is at least
`1 + u / 8`. Which vertices of depth `h` are there is fixed by the state, there are `W` of them, and
the numbers of pending visits of the child states add up to the number of their retained children.
For `ν₀`: the root has `p u` children in the mean, and each later generation has in the mean at
least as many as the one before. -/
def FrontierDriftPiece : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h →
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (Q : G → ℝ) (κ p : ℝ), IsStepLaw Q κ →
      (1 + uOf lam / 4) / (1 + uOf lam / 2) ≤ p → p ≤ 1 →
      2 ^ (h + 1) * κ * p * (1 + uOf lam / 2) ≤ uOf lam / 8 →
        (∀ t : TState G h, (1 + uOf lam / 8) * Wfun t
            ≤ meanOp Q (sOf lam) ((1 + sOf lam) / 2) p Wfun t) ∧
        p * uOf lam ≤ nuZero (h := h) Q (sOf lam) ((1 + sOf lam) / 2) p Wfun

end ArwLongrange
