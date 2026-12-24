import LongRange.Release.RelMeanLemmas
import LongRange.StepOne.StabNest

/-!
# The bound for rule (1)

The value of the term is the mean, with `j` also held, over the states in which `j` is reached;
the states in which it is not reached give nothing. There the core bound compares it with the
truncated release, and its right side averages to the sum of the quantities `Z`.
-/

set_option autoImplicit false

open ArwMonotonicity ArwLongrange.StepOne

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V} {r : ℝ} {β θ : V → ℕ}

lemma pmean_sub (hN : Admissible N) (hθ : ∀ i, 1 ≤ θ i) (f g : Conf V → ℝ) :
    pmean N r β θ Finset.univ (fun ζ => f ζ - g ζ) =
      pmean N r β θ Finset.univ f - pmean N r β θ Finset.univ g := by
  have h : (fun ζ => f ζ - g ζ) = fun ζ => 1 * f ζ + (-1) * g ζ := by funext ζ; ring
  unfold pmean
  rw [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [stabAt_lin StabSpecAt_holds StabUniqueAt_holds hN hθ]
  ring

/-- The value of a term is a mean, with `j` also held, over the states in which `j` is reached. -/
lemma bigD_eq_reached (hM : HeldMeanPiece) (hN : Admissible N) {S F C : Finset V} {j : V}
    (hF : F ⊆ S) (hj : j ∈ C) (hjS : j ∉ S) :
    bigD N r β S F C = pmean N r β (two (insert j S)) Finset.univ
      (fun ζ => if actives (ζ j) = 1 then
        stabAt N (two S) Finset.univ (obs r F C) ζ else 0) := by
  have hθ : ∀ i, 1 ≤ two (insert j S) i := two_pos (insert j S)
  set g : Conf V → ℝ := stabAt N (two S) Finset.univ (obs r F C) with hg
  have hle : ∀ i, two S i ≤ two (insert j S) i := by
    intro i
    unfold two
    by_cases h : i ∈ S
    · rw [ite_eq_left h, ite_eq_left (Finset.mem_insert_of_mem h)]
    · rw [ite_eq_right h]
      split <;> omega
  have hnest : bigD N r β S F C = pmean N r β (two (insert j S)) Finset.univ g := by
    unfold bigD pmean
    refine Finset.sum_congr rfl fun a _ => congrArg (patWeight r a * ·) ?_
    exact congrFun (StabNest_holds V N hN Finset.univ Finset.univ (two S) (two (insert j S))
      (Finset.Subset.refl _) (two_pos S) hle (obs r F C)) (initConf β a)
  have hzero : pmean N r β (two (insert j S)) Finset.univ
      (fun ζ => if actives (ζ j) = 0 then g ζ else 0) = 0 := by
    refine Eq.trans ?_ ((hM V N hN).2.2.2 r β S F C j hF hj hjS)
    refine pmean_congr_stable hN hθ fun ζ hζ => ?_
    by_cases h0 : actives (ζ j) = 0
    · have hstab : StableAt (two S) Finset.univ ζ := by
        intro i hi
        by_cases hij : i = j
        · subst hij
          rw [h0]
          exact two_pos S i
        · have h1 := hζ i hi
          have h2 : two (insert j S) i = two S i := by
            unfold two
            simp [Finset.mem_insert, hij]
          rwa [h2] at h1
      rw [ite_eq_left h0, ite_eq_left h0, hg]
      exact (StabSpecAt_holds V N hN (two S) (two_pos S) Finset.univ (obs r F C)).2 ζ hstab
    · rw [ite_eq_right h0, ite_eq_right h0]
  have hsplit : pmean N r β (two (insert j S)) Finset.univ
        (fun ζ => if actives (ζ j) = 1 then g ζ else 0) =
      pmean N r β (two (insert j S)) Finset.univ
        (fun ζ => g ζ - if actives (ζ j) = 0 then g ζ else 0) := by
    refine pmean_congr_stable hN hθ fun ζ hζ => ?_
    have h1 : actives (ζ j) < 2 := by
      have := hζ j (Finset.mem_univ j)
      rwa [two, ite_eq_left (Finset.mem_insert_self j S)] at this
    by_cases h0 : actives (ζ j) = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega), sub_self]
    · rw [ite_eq_right h0, ite_eq_left (by omega), sub_zero]
  rw [hnest, hsplit, pmean_sub hN hθ, hzero, sub_zero]

theorem RelOneAsmPiece_holds : RelOneAsmPiece := by
  intro hM hcore lam hlam q
  refine ⟨2 ^ (q + 1), by positivity, ?_⟩
  intro V _ _ P p r β hNet hp hr S F C hF hSC hSq _ j hj
  have hC : HeldChain P p lam :=
    ⟨hNet.1, hNet.2.1, lt_of_lt_of_le (by norm_num) hp.1, hp.2, hlam, hNet.2.2.2⟩
  have hN : Admissible (chain P p lam) := hNet.2.2.2
  have hjS : j ∉ S := Finset.disjoint_right.1 hSC hj
  have hθ : ∀ i, 1 ≤ two (insert j S) i := two_pos (insert j S)
  set h : V → Conf V → ℝ := fun x ζ => if actives (ζ j) = 1 then
    (1 - sOf lam) * p * val P (sOf lam) p (2 * q) (wHeld (sOf lam) S)
      (gAt (chain P p lam) (two S) P x) (2 ^ (2 * q) - 1)
      (Function.update (bitsHeld S ζ) j false) [(j, 1)]
    else 0 with hh
  have hZ : ∀ x, pmean (chain P p lam) r β (two (insert j S)) Finset.univ (h x) =
      bigZ P p lam (2 * q) r β j S x := fun x => rfl
  have hmain : |bigD (chain P p lam) r β S F C -
        relMean (chain P p lam) r β S j (phiOne P (sOf lam) p r (2 * q) S F C j)| ≤
      2 ^ (F.card + 1) * ∑ x ∈ F ∪ C, bigZ P p lam (2 * q) r β j S x := by
    rw [bigD_eq_reached hM hN hF hj hjS, phiOne,
      relMean_phiRel hM hC (2 * q) (bitsProd r C) hjS hF, ← pmean_sub hN hθ]
    have hsum : pmean (chain P p lam) r β (two (insert j S)) Finset.univ
          (fun ζ => ∑ x ∈ F ∪ C, (2 : ℝ) ^ (F.card + 1) * h x ζ) =
        2 ^ (F.card + 1) * ∑ x ∈ F ∪ C, bigZ P p lam (2 * q) r β j S x := by
      rw [pmean_sum_mul hN hθ (F ∪ C) (fun _ => (2 : ℝ) ^ (F.card + 1)) h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hZ]
    rw [← hsum]
    refine abs_pmean_le hN hr.1 hr.2 hθ fun ζ hζ => ?_
    by_cases h1 : actives (ζ j) = 1
    · simp only [hh, ite_eq_left h1]
      rw [← Finset.mul_sum]
      exact hcore V P p lam hC r hr.1 hr.2 S F C j hjS hF hSC ζ hζ h1 (2 * q)
    · simp [hh, ite_eq_right h1]
  have h0 : 0 ≤ ∑ x ∈ F ∪ C, bigZ P p lam (2 * q) r β j S x :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hmain) (by positivity)
  rw [Finset.insert_eq_of_mem (Finset.mem_union_right F hj)]
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ h0)
  have hcard : F.card ≤ S.card := Finset.card_le_card hF
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Release
end StageB
end ArwLongrange

#print axioms ArwLongrange.StageB.Release.RelOneAsmPiece_holds
