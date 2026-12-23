import ArwHockey.Root

/-!
One addition adds at most one particle: after stabilization there are at most as many sleepers as
there were particles.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology NNReal

namespace ArwHockey

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V}

omit [DecidableEq V] in
lemma occ_pattern_le (ζ : Conf V) : occ (pattern ζ) ≤ mass ζ := by
  unfold occ mass
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  unfold pattern
  cases h : ζ v <;> simp [count]

lemma occ_le_mass_of_lawFrom_ne_zero (hN : Admissible N) (η : Conf V) (y : V → Bool)
    (h : lawFrom N η y ≠ 0) : occ y ≤ mass η := by
  by_contra hlt
  apply h
  have h1 : ∑ z, (if occ z ≤ mass η then (0 : ℝ) else 1) * lawFrom N η z
      = stab N Finset.univ (fun ζ => if occ (pattern ζ) ≤ mass η then (0 : ℝ) else 1) η :=
    (stab_pattern hN (fun z => if occ z ≤ mass η then (0 : ℝ) else 1) η).symm
  have h2 : stab N Finset.univ (fun ζ => if occ (pattern ζ) ≤ mass η then (0 : ℝ) else 1) η
      ≤ stab N Finset.univ (fun _ => (0 : ℝ)) η :=
    stab_mono_mass hN (m := mass η)
      (fun ζ hζ _ => by rw [ite_eq_left ((occ_pattern_le ζ).trans hζ)]) le_rfl
  rw [stab_const hN, ← h1] at h2
  have h3 : (if occ y ≤ mass η then (0 : ℝ) else 1) * lawFrom N η y
      ≤ ∑ z, (if occ z ≤ mass η then (0 : ℝ) else 1) * lawFrom N η z :=
    Finset.single_le_sum
      (f := fun z => (if occ z ≤ mass η then (0 : ℝ) else 1) * lawFrom N η z)
      (fun z _ => mul_nonneg (by split_ifs <;> norm_num) (lawFrom_nonneg hN _ _))
      (Finset.mem_univ y)
  rw [ite_eq_right hlt, one_mul] at h3
  exact le_antisymm (h3.trans h2) (lawFrom_nonneg hN _ _)

omit [DecidableEq V] in
lemma mass_ofPattern (x : V → Bool) : mass (ofPattern x) = occ x := by
  unfold mass occ
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold ofPattern
  cases x v <;> simp [count]

lemma mass_addParticle_ofPattern (x : V → Bool) (i : V) :
    mass (addParticle (ofPattern x) i) = occ x + 1 := by
  have h := mass_update (ofPattern x) i (arrive (ofPattern x i))
  rw [count_arrive', mass_ofPattern] at h
  unfold addParticle
  omega

/-- The one-step kernel is the law from the state with one particle added. -/
lemma addAt_single (i : V) (x y : V → Bool) :
    addAt N i (Pi.single x 1) y = lawFrom N (addParticle (ofPattern x) i) y := by
  unfold addAt addParticle
  rw [Finset.sum_eq_single x]
  · rw [Pi.single_eq_same, one_mul]
  · intro z _ hz
    rw [Pi.single_eq_of_ne hz, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem stepSupport : StepSupport := by
  intro d lam hd hlam V x y h
  have hN := gridAdmissible d hd lam hlam V
  by_contra hlt
  apply h
  unfold driven
  rw [Finset.sum_eq_zero, zero_div]
  intro i _
  rw [addAt_single]
  by_contra hne
  have := occ_le_mass_of_lawFrom_ne_zero hN _ _ hne
  rw [mass_addParticle_ofPattern] at this
  exact hlt this

#print axioms stepSupport

end ArwHockey
