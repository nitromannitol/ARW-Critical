/-
Rule (2) with the truncated release (line 213): the gain upon releasing `j ∈ E` is the mean, with
`j` held, of the comparison at one configuration.
-/
import LongRange.Release.ReleaseCorePiece
import LongRange.Release.RelMeanLemmas
import LongRange.StepOne.StabNest

open ArwMonotonicity ArwLongrange.StepOne

namespace ArwLongrange
namespace StageB
namespace Release

theorem RelGainAsmPiece_holds : RelGainAsmPiece := by
  intro hMean hCore lam hlam q
  refine ⟨2 ^ (q + 1), by positivity, ?_⟩
  intro V _ _ P p r β hNet hp hr E F j hj hFS hq
  obtain ⟨h0, h1, -, hN⟩ := hNet
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hC : HeldChain P p lam := ⟨h0, h1, hp0, hp.2, hlam, hN⟩
  have hs1 : sOf lam ≤ 1 := by
    unfold sOf; rw [div_le_one (by linarith)]; linarith
  have hu : 0 ≤ (1 - sOf lam) * p := mul_nonneg (by linarith) hp0.le
  set S : Finset V := E.erase j with hS
  have hjS : j ∉ S := Finset.notMem_erase j E
  have hE : insert j S = E := Finset.insert_erase hj
  have hθ : ∀ i, 1 ≤ two E i := two_pos E
  have hFcard : F.card + 1 ≤ q + 1 := by
    have h2 := Finset.card_le_card (hFS.trans (Finset.erase_subset j E))
    omega
  set N := chain P p lam with hNdef
  set A : Conf V → ℝ := stabAt N (two S) Finset.univ (obs r F ∅) with hA
  set R : Conf V → ℝ := fun ζ => if actives (ζ j) = 1 then
    relSum P (sOf lam) p (2 * q) S F j (fun _ => 1) ζ else 0 with hR
  set O : Conf V → ℝ := fun ζ => if actives (ζ j) = 1 then obs r F ∅ ζ else 0 with hO
  set B : V → Conf V → ℝ := fun x ζ => if actives (ζ j) = 1 then
    (1 - sOf lam) * p * val P (sOf lam) p (2 * q) (wHeld (sOf lam) S)
      (gAt N (two S) P x) (2 ^ (2 * q) - 1)
      (Function.update (bitsHeld S ζ) j false) [(j, 1)] else 0 with hB
  have hsub : ∀ f g : Conf V → ℝ, pmean N r β (two E) Finset.univ f -
      pmean N r β (two E) Finset.univ g =
      pmean N r β (two E) Finset.univ (fun ζ => f ζ - g ζ) := by
    intro f g
    have h := pmean_sum_mul (r := r) (β := β) hN hθ (Finset.univ : Finset Bool)
      (fun k => if k then 1 else -1) (fun k => if k then f else g)
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_mul,
      neg_one_mul, ← sub_eq_add_neg] at h
    exact h.symm
  have hbigS : bigD N r β S F ∅ = pmean N r β (two E) Finset.univ A := by
    have hle : ∀ i, two S i ≤ two E i := fun i => by
      unfold two
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi, ite_eq_left (Finset.mem_of_mem_erase hi)]
      · rw [ite_eq_right hi]; split <;> omega
    have hnest := StabNest_holds V N hN Finset.univ Finset.univ (two S) (two E)
      (Finset.Subset.refl _) (two_pos S) hle (obs r F ∅)
    unfold bigD pmean
    exact Finset.sum_congr rfl fun a _ => congrArg _ (congrFun hnest _)
  have hrel : relMean N r β S j (phiGain P (sOf lam) p r (2 * q) E j F) =
      pmean N r β (two E) Finset.univ R - pmean N r β (two E) Finset.univ O := by
    have h1' := relMean_phiRel (r := r) (β := β) hMean hC (2 * q) (fun _ => (1 : ℝ)) hjS hFS
    rw [hE] at h1'
    rw [← h1']
    unfold relMean
    rw [hE, hsub]
    refine pmean_congr_stable hN hθ fun ζ _ => ?_
    have hflag : (∏ i ∈ F, if coordOf S ζ i then (1 : ℝ) else 0) = obs r F ∅ ζ := by
      unfold obs
      rw [Finset.prod_empty, mul_one]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [coordOf, hFS hi]
    simp only [hO, phiGain, ← hS]
    split
    · rw [hflag]
    · simp
  have hdiff : bigD N r β S F ∅ - bigD N r β E F ∅ -
      relMean N r β S j (phiGain P (sOf lam) p r (2 * q) E j F) =
      pmean N r β (two E) Finset.univ
        (fun ζ => if actives (ζ j) = 1 then A ζ - relSum P (sOf lam) p (2 * q) S F j
          (fun _ => 1) ζ else 0) := by
    have hbigE : bigD N r β E F ∅ = pmean N r β (two E) Finset.univ (obs r F ∅) := rfl
    rw [hbigS, hbigE, hrel, hsub, hsub, hsub]
    refine pmean_congr_stable hN hθ fun ζ hζ => ?_
    have hj2 : actives (ζ j) < 2 := by
      simpa [two, hj] using hζ j (Finset.mem_univ j)
    by_cases ha : actives (ζ j) = 1
    · simp only [hR, hO, ite_eq_left ha]
      ring
    · have hst : StableAt (two S) Finset.univ ζ := fun i _ => by
        rcases eq_or_ne i j with rfl | hi
        · have : two S i = 1 := by simp [two, hjS]
          omega
        · have h2 := hζ i (Finset.mem_univ i)
          have : two S i = two E i := by simp [two, hS, hi]
          omega
      have hAζ : A ζ = obs r F ∅ ζ :=
        (StabSpecAt_holds V N hN (two S) (two_pos S) Finset.univ (obs r F ∅)).2 ζ hst
      simp only [hR, hO, ite_eq_right ha, hAζ]
      ring
  have hcore : ∀ ζ, StableAt (two E) Finset.univ ζ →
      |(if actives (ζ j) = 1 then A ζ - relSum P (sOf lam) p (2 * q) S F j (fun _ => 1) ζ
        else 0)| ≤ ∑ x ∈ F, 2 ^ (F.card + 1) * B x ζ := by
    intro ζ hζ
    by_cases ha : actives (ζ j) = 1
    · have h := hCore V P p lam hC r hr.1 hr.2 S F ∅ j hjS hFS
        (Finset.disjoint_empty_right S) ζ (hE.symm ▸ hζ) ha (2 * q)
      have hprod : bitsProd r (∅ : Finset V) = fun _ => 1 := by
        funext b; simp [bitsProd]
      rw [hprod, Finset.union_empty, Finset.mul_sum] at h
      simpa only [hB, ite_eq_left ha] using h
    · simp [hB, ha]
  have hZ : ∀ x, bigZ P p lam (2 * q) r β j S x = pmean N r β (two E) Finset.univ (B x) := by
    intro x
    rw [← hE]
    rfl
  have hZ0 : ∀ x, 0 ≤ bigZ P p lam (2 * q) r β j S x := by
    intro x
    rw [hZ]
    refine (abs_nonneg _).trans (abs_pmean_le (f := fun _ => 0) hN hr.1 hr.2 hθ fun ζ _ => ?_)
    rw [abs_zero]
    simp only [hB]
    split
    · exact mul_nonneg hu (core_val_nonneg hC S x _ _ _ _)
    · exact le_rfl
  rw [hdiff]
  calc |pmean N r β (two E) Finset.univ
        (fun ζ => if actives (ζ j) = 1 then A ζ - relSum P (sOf lam) p (2 * q) S F j
          (fun _ => 1) ζ else 0)|
      ≤ pmean N r β (two E) Finset.univ (fun ζ => ∑ x ∈ F, 2 ^ (F.card + 1) * B x ζ) :=
        abs_pmean_le hN hr.1 hr.2 hθ hcore
    _ = 2 ^ (F.card + 1) * ∑ x ∈ F, bigZ P p lam (2 * q) r β j S x := by
        rw [pmean_sum_mul hN hθ F (fun _ => 2 ^ (F.card + 1)) B, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [hZ]
    _ ≤ 2 ^ (q + 1) * ∑ x ∈ insert j F, bigZ P p lam (2 * q) r β j S x :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hFcard)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert j F)
            fun x _ _ => hZ0 x)
          (Finset.sum_nonneg fun x _ => hZ0 x) (by positivity)

end Release
end StageB
end ArwLongrange
