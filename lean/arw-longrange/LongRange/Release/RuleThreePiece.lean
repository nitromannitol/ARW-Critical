/-
Rule (3) of the release expansion (line 213 of the text). The probability that some site of `E` is
reached is the same with `E` held and with `E` not held, so inclusion and exclusion may be taken
on both sides, and Möbius inversion over the subsets of `F` gives the displayed sum.
-/
import LongRange.StageBReleaseBasic
import LongRange.Release.PatMean

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V] {N : Data V}

omit [Fintype V] in
/-- Möbius inversion on the subsets of `F`, with signs. -/
theorem sum_powerset_mobius (F : Finset V) : ∀ a : Finset V → ℝ,
    ∑ E ∈ F.powerset, (-1 : ℝ) ^ E.card * ∑ E' ∈ E.powerset, (-1 : ℝ) ^ E'.card * a E' = a F := by
  induction F using Finset.induction_on with
  | empty => intro a; simp
  | insert i F hi ih =>
    intro a
    rw [Finset.sum_powerset_insert hi, ← ih (fun E => a (insert i E)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun E hE => ?_
    have hiE : i ∉ E := fun h => hi (Finset.mem_powerset.1 hE h)
    have hins : ∑ E' ∈ (insert i E).powerset, (-1 : ℝ) ^ E'.card * a E' =
        ∑ E' ∈ E.powerset, (-1 : ℝ) ^ E'.card * a E' -
          ∑ E' ∈ E.powerset, (-1 : ℝ) ^ E'.card * a (insert i E') := by
      rw [Finset.sum_powerset_insert hiE, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun E' hE' => ?_)
      rw [Finset.card_insert_of_notMem fun h => hiE (Finset.mem_powerset.1 hE' h), pow_succ]
      ring
    rw [hins, Finset.card_insert_of_notMem hiE, pow_succ]
    ring

/-- If a site of `E` is occupied and `E` is never toppled, some site of `E` stays occupied. -/
theorem held_zero (hN : Admissible N) (E : Finset V) {η : Conf V}
    (h : ∃ i ∈ E, 0 < actives (η i)) :
    StepOne.stabAt N (fun _ => 1) (Finset.univ \ E) (noneActive E) η = 0 := by
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  obtain ⟨i, hiE, hi⟩ := h
  rw [← StepOne.stabAt_zero StepOne.StabSpecAt_holds StepOne.StabUniqueAt_holds hN hθ
    (W := Finset.univ \ E) η]
  refine StepOne.stabAt_congr_closed (fun ζ => 0 < actives (ζ i)) (fun ζ j hj _ h m => ?_)
    (fun ζ h => ?_) hi
  · have hij : i ≠ j := fun e => (Finset.mem_sdiff.1 hj).2 (e ▸ hiE)
    exact active_move hij h m
  · exact ite_eq_right fun hall => h.ne' (hall i hiE)

/-- Whether no site of `E` is reached has the same probability with `E` held and not held. -/
theorem union_held (hN : Admissible N) (E : Finset V) (η : Conf V) :
    StepOne.stabAt N (StepOne.two E) Finset.univ (noneActive E) η =
      StepOne.stabAt N (fun _ => 1) (Finset.univ \ E) (noneActive E) η := by
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  have hsp := StepOne.StabSpecAt_holds V N hN _ hθ (Finset.univ \ E) (noneActive E)
  refine (congrFun (StepOne.StabUniqueAt_holds V N hN _ (StepOne.two_pos E) Finset.univ
    (StepOne.stabAt N (fun _ => 1) (Finset.univ \ E) (noneActive E)) (noneActive E)
    (fun ζ i _ hi => ?_) (fun ζ hζ => ?_)) η).symm
  · by_cases hiE : i ∈ E
    · have h2 : 2 ≤ actives (ζ i) := by simpa [StepOne.two, hiE] using hi
      rw [held_zero hN E ⟨i, hiE, by omega⟩]
      rw [StepOne.topple_move_congr (N := N) i (g := fun _ => 0)
        fun m => held_zero hN E ⟨i, hiE, StepOne.active_of_two h2 m⟩]
      simp [ArwMonotonicity.topple]
    · have h1 : 1 ≤ actives (ζ i) := by simpa [StepOne.two, hiE] using hi
      exact hsp.1 ζ i (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hiE⟩) h1
  · by_cases h : ∃ i ∈ E, 0 < actives (ζ i)
    · rw [held_zero hN E h]
      obtain ⟨i, hiE, hi⟩ := h
      exact (ite_eq_right fun hall => hi.ne' (hall i hiE)).symm
    · refine hsp.2 ζ fun i hi => ?_
      have := hζ i (Finset.mem_univ i)
      simpa [StepOne.two, (Finset.mem_sdiff.1 hi).2] using this

/-- On a state which is stable with `E` held, "no site of `E` is reached" expands in the flags. -/
theorem none_incl (r : ℝ) (E : Finset V) {ζ : Conf V}
    (hζ : StepOne.StableAt (StepOne.two E) Finset.univ ζ) :
    noneActive E ζ = ∑ E' ∈ E.powerset, (-1 : ℝ) ^ E'.card * obs r E' ∅ ζ := by
  have hflag : ∀ i ∈ E, 1 + -(if actives (ζ i) = 1 then (1 : ℝ) else 0) =
      if actives (ζ i) = 0 then 1 else 0 := by
    intro i hi
    have h2 : actives (ζ i) < 2 := by
      simpa [StepOne.two, hi] using hζ i (Finset.mem_univ i)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 h2) with h | h <;> simp [h]
  unfold noneActive
  rw [← Finset.prod_boole, ← Finset.prod_congr rfl hflag, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun E' _ => ?_
  rw [Finset.prod_neg]
  simp [obs]

/-- Inclusion and exclusion with `E` held. -/
theorem mean_union (hN : Admissible N) (r : ℝ) (β : V → ℕ) (E : Finset V) :
    ∑ E' ∈ E.powerset, (-1 : ℝ) ^ E'.card * bigD N r β E E' ∅ =
      pmean N r β (fun _ => 1) (Finset.univ \ E) (noneActive E) := by
  unfold bigD
  rw [← pmean_sum hN r β (StepOne.two_pos E)]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  rw [← union_held hN E]
  exact congrFun (StepOne.stabAt_congr_stable StepOne.StabSpecAt_holds StepOne.StabUniqueAt_holds
    hN (StepOne.two_pos E) fun ζ hζ => (none_incl r E hζ).symm) _

/-- With no flag and no bit the mean is one. -/
theorem bigD_empty (hN : Admissible N) (r : ℝ) (β : V → ℕ) (E : Finset V) :
    bigD N r β E ∅ ∅ = 1 := by
  have h : obs r (∅ : Finset V) ∅ = fun _ => 1 := by
    funext ζ
    simp [obs]
  unfold bigD pmean
  simp only [h, StepOne.stabAt_const_one hN (StepOne.two_pos E), mul_one]
  exact sum_patWeight r

theorem RuleThreePiece_holds : RuleThreePiece := by
  intro V _ _ P p lam r β hNet _ _ _ _ F _
  have hN : Admissible (StepOne.chain P p lam) := hNet.2.2.2
  generalize StepOne.chain P p lam = N at hN ⊢
  have hmob := sum_powerset_mobius F (fun E => bigD N r β E E ∅ - reach N r β E)
  rw [eq_comm, sub_eq_iff_eq_add'] at hmob
  refine hmob.trans (congrArg _ (Finset.sum_congr rfl fun E _ => ?_))
  have hinner : ∑ E' ∈ E.powerset, (-1 : ℝ) ^ E'.card * (bigD N r β E' E' ∅ - reach N r β E') =
      ∑ E' ∈ E.powerset, (-1 : ℝ) ^ E'.card * (bigD N r β E' E' ∅ - bigD N r β E E' ∅) := by
    have hreach : ∑ E' ∈ E.powerset, (-1 : ℝ) ^ E'.card * reach N r β E' =
        pmean N r β (fun _ => 1) (Finset.univ \ E) (noneActive E) :=
      sum_powerset_mobius E fun E' => pmean N r β (fun _ => 1) (Finset.univ \ E') (noneActive E')
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hreach, mean_union hN]
  have hsub : E.ssubsets.erase ∅ ⊆ E.powerset := fun E' h =>
    Finset.mem_powerset.2 (Finset.mem_ssubsets.1 (Finset.mem_of_mem_erase h)).subset
  rw [hinner, ← Finset.sum_subset hsub, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun E' _ => by rw [pow_add]; ring
  · intro E' hE' hnot
    rcases eq_or_ne E' ∅ with h0 | h0
    · rw [h0, bigD_empty hN, bigD_empty hN]
      ring
    · have hE : E' = E := by
        by_contra hne
        exact hnot (Finset.mem_erase.2 ⟨h0, Finset.mem_ssubsets.2
          (lt_of_le_of_ne (Finset.mem_powerset.1 hE') hne)⟩)
      rw [hE]
      ring

end Release
end StageB
end ArwLongrange
