module

public import Mathlib
public import DimRed.Later.SelfSimilarityClosed
public import DimRedAudit.SelfSimilarityGeneral.SolutionBasic
public import DimRedAudit.Support.SelfSimilarityGeneralBridge

@[expose] public section

/-!
# Solution: SelfSimilarityGeneral

`DimRedAudit/SelfSimilarityGeneral/Challenge.lean` imports only Mathlib and states the theorems with
one intentional `sorry` each. This solution imports the repository and the copy of the challenge's
vocabulary, and proves the same statements from the theorems of `DimRed/Later/` through the bridges
in `DimRedAudit/Support/SelfSimilarityGeneralBridge.lean`.
-/

namespace DimRed.StatementAudit.SelfSimilarityGeneral

/-- With `h = M - j`. Every `d ≥ 1` and `k ≥ 0`; Problem 1.2 of the paper asks for `d > k + 1`
and asks for dimensional reduction too, which is not claimed. -/
theorem self_similarity_all :
    ∀ d : ℕ, 1 ≤ d → ∀ k N j : ℕ, 1 ≤ j → j < sideHalf N →
      ∀ t : ℕ, (t : ℕ∞) ≤ tau d j k →
      ∀ x : Site d, Folded N x → (∀ i, (sideHalf N : ℤ) - (j : ℤ) < x i) →
        odo d N (chips d k) t x
          = odo d (2 * j) (chips d k) t (fun i => x i - ((sideHalf N : ℤ) - (j : ℤ))) := by
  rw [Bridge.tau_eq, Bridge.odo_eq]
  exact DimRed.Later.selfSimilarityAll_closed

end DimRed.StatementAudit.SelfSimilarityGeneral
