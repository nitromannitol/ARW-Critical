import ArwHockey.Root
import ArwDensity.MuDensity
import ArwDensity.DensityConjectureFinal

/-!
The probability that a site is occupied after stabilization is at most the threshold, whatever the
finite set and the numbers of particles.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology NNReal

namespace ArwHockey

/-- The wired laws have all their one-site probabilities below the threshold. -/
lemma oneSite_wired_le (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (U : Finset (Site d))
    (z : U) : oneSite d (wired d lam) U z ≤ (rhoC d lam : ℝ) := by
  have hfam : Family d (wired d lam) := family_wired hd hlam
  obtain ⟨ρ, _, _, hle, ht⟩ := MuDensityAux.exists_density hfam
  obtain ⟨_, _, _, μ, hμ, hdens⟩ := density_conjecture_holds d lam hd hlam
  have ht' := mean_box (wired d lam) hfam μ hμ hd
  have h : ρ = (rhoC d lam : ℝ) := (tendsto_nhds_unique ht ht').trans hdens
  exact (hle U z).trans_eq h

theorem oneSiteBound : OneSiteBound := by
  intro d lam hd hlam U z h
  have hN := gridAdmissible d hd lam hlam U
  set f : (U → Bool) → ℝ := fun y => if y z = true then 1 else 0 with hf
  have hmono : Monotone f := by
    intro a b hab
    have hz := hab z
    simp only [hf]
    by_cases ha : a z = true
    · have hb : b z = true := by
        rw [ha] at hz
        exact le_antisymm le_top hz
      simp [ha, hb]
    · rw [ite_eq_right ha]
      split_ifs <;> norm_num
  have hst := inputMonotonicity U (grid d lam U) hN h (fun i => h i + 1)
    (fun i => Nat.le_succ _) f hmono
  have hw : ∀ y, law (grid d lam U) (fun i => h i + 1) y = wired d lam U y := fun y => by
    refine lawFrom_allOccupied hN (η := fun i => some (h i + 1)) (fun i => ?_) y
    exact Nat.succ_pos _
  have hsum : ∀ p : (U → Bool) → ℝ,
      ∑ y, f y * p y = ∑ y ∈ Finset.univ.filter (fun y : U → Bool => y z = true), p y := by
    intro p
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ => by simp only [hf, ite_mul, one_mul, zero_mul]
  have hR : ∑ y, f y * law (grid d lam U) (fun i => h i + 1) y = oneSite d (wired d lam) U z := by
    unfold ArwDensity.oneSite
    exact Finset.sum_congr rfl fun y _ => by simp only [hf, hw, ite_mul, one_mul, zero_mul]
  rw [hsum, hR] at hst
  exact hst.trans (oneSite_wired_le d lam hd hlam U z)

#print axioms oneSiteBound

end ArwHockey
