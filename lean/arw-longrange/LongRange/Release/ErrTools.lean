/-
A fact which both error rows of one release step use (line 215 of the text): the function of a
release does not read the bit of the released site.
-/
import LongRange.StageBReleaseBasic

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

/-- The function of a release does not read the bit of the released site. -/
lemma phiRel_update {V : Type} [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p r : ℝ) (D : ℕ)
    (H F : Finset V) (j : V) (g : (V → Bool) → ℝ) (x : V → Bool) (b : Bool) (hF : F ⊆ H)
    (hj : j ∉ H) :
    phiRel P s p r D H F j g (Function.update x j b) = phiRel P s p r D H F j g x := by
  unfold phiRel
  refine Finset.sum_congr rfl fun z _ => congrArg _ (Finset.sum_congr rfl fun E hE => ?_)
  have hprod : (∏ i ∈ E, if Function.update x j b i then (0 : ℝ) else 1) =
      ∏ i ∈ E, if x i then (0 : ℝ) else 1 := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne]
    rintro rfl
    exact hj (hF (Finset.mem_powerset.1 hE hi))
  have hheld : heldBits H (Function.update x j b) z = Function.update (heldBits H x z) j b := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [heldBits, hj]
    · simp [heldBits, hi]
  have htr : relTrunc P s p D H E j g (Function.update (heldBits H x z) j b) =
      relTrunc P s p D H E j g (heldBits H x z) := by
    simp only [relTrunc, Function.update_idem]
  rw [hprod, hheld, htr]

end Release
end StageB
end ArwLongrange
