/-
The entrance of a box: it lies in the box with the index asked for, its offsets are those of the
jump, and it is the only site with these two properties.
-/
import LongRange.BoxTools

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

theorem EntrancePiece_holds : EntrancePiece := by
  intro d sc ξ q n I
  refine ⟨fun hz => ?_, ?_⟩
  · rw [BoxTools.entrance_eq]
    exact BoxTools.ent_spec sc (fun i => zz ξ i q) n I hz
  · induction n generalizing I with
    | zero => exact fun x hI _ => hI
    | succ n ih =>
      intro x hI ho
      refine ih _ x ?_ fun i h1 h2 => ho i h1 (by omega)
      have h := ho (n + 1) (by omega) le_rfl
      unfold offset at h
      rw [Nat.add_sub_cancel, hI] at h
      exact sub_eq_iff_eq_add'.1 h

end Short
end ArwLongrange
