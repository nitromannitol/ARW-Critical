import LongRange.StageBReleaseHeld
import LongRange.StageBStepOneEndRoot
import LongRange.StepOne.StabSpecAt
import LongRange.StepOne.StabUniqueAt
import LongRange.StepOne.StabMonoAt

/-!
# Means over the initial patterns, and the mean of the truncated release

The mean over the patterns reads its function on stable states only, it is linear and monotone,
and the mean of the truncated release of `j` is the mean, with `j` held, of the release read off
the state.
-/

set_option autoImplicit false

open ArwMonotonicity ArwLongrange.StepOne

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V} {r : ℝ} {β θ : V → ℕ}

/-- The mean over the patterns reads its function on stable states only. -/
lemma pmean_congr_stable (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) {f g : Conf V → ℝ}
    (h : ∀ ζ, StableAt θ Finset.univ ζ → f ζ = g ζ) :
    pmean N r β θ Finset.univ f = pmean N r β θ Finset.univ g := by
  unfold pmean
  rw [stabAt_congr_stable StabSpecAt_holds StabUniqueAt_holds hN hθ h]

/-- The mean over the patterns is linear. -/
lemma pmean_sum_mul (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) {ι : Type} (t : Finset ι)
    (c : ι → ℝ) (f : ι → Conf V → ℝ) :
    pmean N r β θ Finset.univ (fun ζ => ∑ k ∈ t, c k * f k ζ) =
      ∑ k ∈ t, c k * pmean N r β θ Finset.univ (f k) := by
  have hs : ∀ η : Conf V, stabAt N θ Finset.univ (fun ζ => ∑ k ∈ t, c k * f k ζ) η =
      ∑ k ∈ t, c k * stabAt N θ Finset.univ (f k) η := by
    intro η
    rw [stabAt_sum StabSpecAt_holds StabUniqueAt_holds hN hθ t (fun k ζ => c k * f k ζ)]
    exact Finset.sum_congr rfl fun k _ =>
      stabAt_smul StabSpecAt_holds StabUniqueAt_holds hN hθ (c k) (f k) η
  unfold pmean
  simp only [hs, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

/-- A bound on stable states bounds the means. -/
lemma abs_pmean_le (hN : Admissible N) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hθ : ∀ i, 1 ≤ θ i)
    {f g : Conf V → ℝ} (h : ∀ ζ, StableAt θ Finset.univ ζ → |f ζ| ≤ g ζ) :
    |pmean N r β θ Finset.univ f| ≤ pmean N r β θ Finset.univ g := by
  classical
  set f' : Conf V → ℝ := fun ζ => if StableAt θ Finset.univ ζ then f ζ else 0 with hf'
  set g' : Conf V → ℝ := fun ζ => if StableAt θ Finset.univ ζ then g ζ else 0 with hg'
  have hf : pmean N r β θ Finset.univ f = pmean N r β θ Finset.univ f' :=
    pmean_congr_stable hN hθ fun ζ hζ => (ite_eq_left hζ).symm
  have hg : pmean N r β θ Finset.univ g = pmean N r β θ Finset.univ g' :=
    pmean_congr_stable hN hθ fun ζ hζ => (ite_eq_left hζ).symm
  have hle : ∀ ζ, |f' ζ| ≤ g' ζ := by
    intro ζ
    simp only [hf', hg']
    split
    · exact h ζ (by assumption)
    · simp
  have hw : ∀ a : V → Bool, 0 ≤ patWeight r a := fun a =>
    Finset.prod_nonneg fun x _ => by split <;> linarith
  have habs : ∀ η, |stabAt N θ Finset.univ f' η| ≤ stabAt N θ Finset.univ g' η := by
    intro η
    have h1 := StabMonoAt_holds V N hN θ hθ Finset.univ f' g'
      (fun ζ => (le_abs_self _).trans (hle ζ)) η
    have h2 := StabMonoAt_holds V N hN θ hθ Finset.univ (fun ζ => (-1) * f' ζ) g'
      (fun ζ => by rw [neg_one_mul]; exact (neg_le_abs _).trans (hle ζ)) η
    rw [stabAt_smul StabSpecAt_holds StabUniqueAt_holds hN hθ, neg_one_mul] at h2
    exact abs_le.2 ⟨by linarith, h1⟩
  rw [hf, hg]
  unfold pmean
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw a)]
  exact mul_le_mul_of_nonneg_left (habs _) (hw a)

/-- **The mean of the truncated release**: the mean over the coordinates of `phiRel` is the mean,
with `j` held, of the release read off the state. -/
lemma relMean_phiRel (hM : HeldMeanPiece) {P : V → V → ℝ} {p lam : ℝ} (hC : HeldChain P p lam)
    (D : ℕ) {S F : Finset V} {j : V} (g : (V → Bool) → ℝ) (_hjS : j ∉ S) (hF : F ⊆ S) :
    relMean (chain P p lam) r β S j (phiRel P (sOf lam) p r D S F j g) =
      pmean (chain P p lam) r β (two (insert j S)) Finset.univ
        (fun ζ => if actives (ζ j) = 1 then relSum P (sOf lam) p D S F j g ζ else 0) := by
  have hN : Admissible (chain P p lam) := hC.2.2.2.2.2
  have hθ : ∀ i, 1 ≤ two (insert j S) i := two_pos (insert j S)
  obtain ⟨-, -, hfresh, -⟩ := hM V (chain P p lam) hN
  rw [hfresh r β S (insert j S) (fun ζ => if actives (ζ j) = 1 then
    relSum P (sOf lam) p D S F j g ζ else 0) (Finset.subset_insert _ _)]
  unfold relMean
  refine pmean_congr_stable hN hθ fun ζ hζ => ?_
  set ξ : (V → Bool) → Conf V := fun z i =>
    if i ∈ S ∧ actives (ζ i) = 0 then (if z i then none else some 0) else ζ i with hξ
  have hact : ∀ z i, actives (ξ z i) = actives (ζ i) := by
    intro z i
    simp only [hξ]
    split
    · rename_i h
      rw [h.2]
      split <;> rfl
    · rfl
  have hbits : ∀ z, heldBits S (coordOf S ζ) z = bitsHeld S (ξ z) := by
    intro z
    funext i
    by_cases hi : i ∈ S
    · have hle : actives (ζ i) < 2 := by
        have h1 := hζ i (Finset.mem_univ i)
        rwa [two, ite_eq_left (Finset.mem_insert_of_mem hi)] at h1
      rcases Nat.lt_or_ge (actives (ζ i)) 1 with h0 | h1
      · have h0' : actives (ζ i) = 0 := by omega
        have h0'' : (ζ i).getD 0 = 0 := h0'
        cases hz : z i <;> simp [heldBits, coordOf, bitsHeld, hξ, hi, hz, actives, h0'']
      · have h1' : actives (ζ i) = 1 := by omega
        simp [heldBits, coordOf, bitsHeld, hξ, hi, h1']
    · cases h : ζ i <;> simp [heldBits, coordOf, bitsHeld, hξ, hi, h]
  have hsum : ∀ z, (if actives (ξ z j) = 1 then relSum P (sOf lam) p D S F j g (ξ z) else 0) =
      if actives (ζ j) = 1 then
        ∑ E ∈ F.powerset, (-1 : ℝ) ^ E.card *
          (∏ i ∈ E, if coordOf S ζ i then (0 : ℝ) else 1) *
            relTrunc P (sOf lam) p D S E j g (heldBits S (coordOf S ζ) z)
      else 0 := by
    intro z
    rw [hact]
    refine if_congr Iff.rfl ?_ rfl
    unfold relSum
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [hbits]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i hi => ?_)) rfl
    have hiS : i ∈ S := hF (Finset.mem_powerset.1 hE hi)
    simp [hact, coordOf, hiS]
  change (if actives (ζ j) = 1 then phiRel P (sOf lam) p r D S F j g (coordOf S ζ) else 0)
    = ∑ z : V → Bool, patWeight r z *
      (if actives (ξ z j) = 1 then relSum P (sOf lam) p D S F j g (ξ z) else 0)
  simp only [hsum]
  unfold phiRel
  split
  · rfl
  · simp

end Release
end StageB
end ArwLongrange

#print axioms ArwLongrange.StageB.Release.abs_pmean_le
#print axioms ArwLongrange.StageB.Release.pmean_sum_mul
#print axioms ArwLongrange.StageB.Release.relMean_phiRel
