import ArwDensity.ReachMono
import ArwDensity.SquareEffect
/-
Every Poisson mean below the threshold fixates.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

lemma reachX_le_one {V : Type} [Fintype V] [DecidableEq V] {N : Data V} (hN : Admissible N)
    (x : V) (U : Finset V) (k : ℕ) (η : Conf V) : reachX N x U k η ≤ 1 := by
  induction k generalizing η with
  | zero => exact le_rfl
  | succ k ih =>
    have h : stab N U (fun ζ => if 0 < actives (ζ x) then topple N x (reachX N x U k) ζ else 0) η
        ≤ stab N U (fun _ => 1) η := by
      refine stab_mono hN (fun ζ _ => ?_) η
      split
      · have h := topple_mono_of hN x (f := reachX N x U k) (g := fun _ => 1) (η := ζ)
          (ih _) (fun _ => ih _) (ih _)
        rwa [topple_const] at h
      · exact zero_le_one
    rwa [stab_const hN] at h

variable {d : ℕ} {lam : ℝ}

/-- The probability of at least `K` instructions at the origin increases with the mean. -/
lemma reachProb_mono (hd : 1 ≤ d) (hlam : 0 < lam) {r r' : ℝ≥0} (h : r ≤ r') (n K : ℕ) :
    reachProb d lam r n K ≤ reachProb d lam r' n K := by
  have hN : Admissible (grid d lam (box d n)) := gridAdmissible d hd lam hlam _
  refine input_mono h _ (fun a b hab => ?_) (fun a => ?_)
  · exact reachMono_holds _ _ hN (origin d n) K a b hab
  · exact abs_le.mpr ⟨le_trans (by norm_num) (reachX_nonneg hN _ _ _ _),
      reachX_le_one hN _ _ _ _⟩

/-- A mean smaller than a fixating mean fixates. -/
lemma fixates_mono (hd : 1 ≤ d) (hlam : 0 < lam) {r r' : ℝ≥0} (h : r ≤ r')
    (hr : Fixates d lam r') : Fixates d lam r := fun ε hε => by
  obtain ⟨K, hK⟩ := hr ε hε
  exact ⟨K, fun n => (reachProb_mono hd hlam h n K).trans_lt (hK n)⟩

theorem fixBelow_holds (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) : FixBelow d lam := by
  intro r hr
  obtain ⟨r', hr', hlt⟩ := exists_lt_of_lt_csSup' hr
  exact fixates_mono hd hlam hlt.le hr'

end ArwDensity
