import ArwDensity.MissPieces

/-
The origin has no particle exactly when it is not active: stabilizing the other sites it never
becomes a sleeper. So the probability of a miss and the probability of at least one use add to one.
-/

open MeasureTheory ArwMonotonicity
open scoped NNReal

namespace ArwDensity

section Network

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V}

lemma missAt_add_reachX (hN : Admissible N) (x : V) (η : Conf V) (hη : η x ≠ none) :
    stab N (Finset.univ.erase x) (fun ζ => if ζ x = some 0 then 1 else 0) η +
      reachX N x (Finset.univ.erase x) 1 η = 1 := by
  have e : reachX N x (Finset.univ.erase x) 1 =
      stab N (Finset.univ.erase x) (fun ζ => if 0 < actives (ζ x) then 1 else 0) := by
    have h1 : ∀ ζ : Conf V, topple N x (fun _ => (1 : ℝ)) ζ = 1 := fun ζ => by
      unfold topple
      simp only [mul_one]
      ring
    simp only [reachX, h1]
  rw [e, ← stab_add hN]
  refine (stab_congr_on (g := fun _ => (1 : ℝ)) (fun ζ => ζ x ≠ none)
    (fun ζ hζ k hk _ m => ?_) (fun ζ hζ _ => ?_) hη).trans (stab_const hN _ _)
  · have hne : x ≠ k := (Finset.ne_of_mem_erase hk).symm
    rcases move_apply_of_ne m hne ζ with h | h <;> rw [h]
    exacts [hζ, arrive_ne_sleeper _]
  · cases h : ζ x with
    | none => exact absurd h hζ
    | some j =>
      cases j <;> simp [actives]

end Network

theorem missReach_holds : MissReach := by
  intro d lam r n hd hlam
  have hN : Admissible (grid d lam (box d n)) := gridAdmissible d hd lam hlam _
  have : IsProbabilityMeasure (input (V := box d n) r) := by
    unfold input
    infer_instance
  have hsum : ∀ h : box d n → ℕ, missAt d lam (box d n) (origin d n) h +
      reachX (grid d lam (box d n)) (origin d n) (Finset.univ.erase (origin d n)) 1
        (fun v => some (h v)) = 1 := fun h =>
    missAt_add_reachX hN _ _ (by simp)
  have hint : Integrable (fun h => missAt d lam (box d n) (origin d n) h) (input r) := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun h => ?_)
    have h0 := stab_mono (W := Finset.univ.erase (origin d n)) hN (f := fun _ => (0 : ℝ))
      (g := fun ζ => if ζ (origin d n) = some 0 then 1 else 0)
      (fun ζ _ => by split <;> norm_num) (fun v => some (h v))
    have h1 := stab_mono (W := Finset.univ.erase (origin d n)) hN
      (f := fun ζ => if ζ (origin d n) = some 0 then 1 else 0) (g := fun _ => (1 : ℝ))
      (fun ζ _ => by split <;> norm_num) (fun v => some (h v))
    rw [stab_const hN] at h0 h1
    rw [Real.norm_eq_abs, abs_le]
    unfold missAt
    exact ⟨by linarith, h1⟩
  have hint' : Integrable (fun h : box d n → ℕ => reachX (grid d lam (box d n)) (origin d n)
      (Finset.univ.erase (origin d n)) 1 (fun v => some (h v))) (input r) := by
    refine ((integrable_const (1 : ℝ)).sub hint).congr (ae_of_all _ fun h => ?_)
    simp only [Pi.sub_apply]
    linarith [hsum h]
  unfold missBox missProb reachProb
  rw [← integral_add hint hint', integral_congr_ae (ae_of_all _ hsum)]
  simp

end ArwDensity
