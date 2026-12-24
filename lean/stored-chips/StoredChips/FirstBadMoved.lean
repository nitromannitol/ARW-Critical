import StoredChips.Network
import StoredChips.FirstCut
import ArwStacks.GreenDiag

/-
Taken from `lean/arw-stacks/ArwStacks/FirstBadMoved.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
The bound `e:bad_conc` moves with the cube: the terminal law on a translate is the translated
terminal law, and `D_A` does not change under translation because the walk matrix is translated.
-/

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

open ArwStacks

namespace HeightStacks

namespace Fi

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

/-- `D_A` does not change when the set and the values are translated together. -/
private lemma dAbs_translate {d : ℕ} (r : ℕ) (V : Finset (Site d)) (z : Site d)
    (e : V ≃ ArwDensity.shift d z V) (he : ∀ i, (e i : Site d) = (i : Site d) + z) (v : V → ℝ) :
    dAbs r (ArwDensity.shift d z V) (fun x => v (e.symm x)) = dAbs r V v := by
  have hg : ∀ i j, greenMat d (ArwDensity.shift d z V) (e i) (e j) = greenMat d V i j := by
    intro i j
    have h : ∀ k : V, e k = ⟨(k : Site d) + z,
        Finset.mem_map_of_mem (Equiv.addRight z).toEmbedding k.2⟩ := fun k => Subtype.ext (he k)
    rw [h i, h j]
    exact GreenBound.greenMat_translate V z i j
  have hp : ∀ i, pot d (ArwDensity.shift d z V) (fun x => v (e.symm x)) (e i) = pot d V v i := by
    intro i
    unfold pot Matrix.mulVec dotProduct
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun j _ => by simp only [Equiv.symm_apply_apply, hg]
  unfold dAbs
  rw [← Equiv.sum_comp e]
  simp only [hp]

/-- `e:bad_conc` moves with the cube. -/
theorem BadMoved_of : BadMoved Ht := by
  intro d _ ν hinv b p r1 hbad r hr z c
  obtain ⟨e, he, hlaw⟩ := hinv (cube d r) z
  have hset : relabel e ⁻¹' close (Ht := Ht) d r (ArwDensity.shift d z (cube d r)) c (2 * b)
      = close (Ht := Ht) d r (cube d r) c (2 * b) := by
    ext ζ
    have h := dAbs_translate r (cube d r) z e he fun x => bitReal (ζ x) - c
    change dAbs r _ (fun x => bitReal (ζ (e.symm x)) - c) ≤ 2 * b ↔ _ ≤ 2 * b
    rw [h]
  rw [hlaw, Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet, hset]
  exact hbad r hr c

end Fi

end HeightStacks
