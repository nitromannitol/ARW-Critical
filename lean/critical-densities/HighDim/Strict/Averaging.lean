/-
The averaging step of the gain of the marked edges (l.225): an increasing set of states without two
empty ends on the pairs of a matching has mean occupation at least `1/2` at a site and at least
`4/3` on a pair of the matching.
-/
import HighDim.Strict.Pieces

open ArwDensity ArwStacks

namespace ArwHighDim.Strict

/-- **S4** (l.225). -/
theorem Averaging_holds : Averaging := by
  intro V _ _ U M hup hne hdisj hpair
  set n : V → ℝ := fun i => ∑ h ∈ U, bitReal (h i) with hn
  have hcount : ∀ i, n i = ((U.filter fun h => h i = true).card : ℝ) := by
    intro i
    simp only [hn, bitReal]
    rw [Finset.sum_boole]
  -- filling the site `i` is injective on the states where it is empty
  have hflip : ∀ (i : V) (P : (V → Bool) → Prop) [DecidablePred P],
      (∀ h, P h → P (Function.update h i true)) →
      (U.filter fun h => P h ∧ h i = false).card
        ≤ (U.filter fun h => P h ∧ h i = true).card := by
    intro i P _ hP
    refine Finset.card_le_card_of_injOn (fun h => Function.update h i true) ?_ ?_
    · intro h hh
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hh ⊢
      refine ⟨hup h hh.1 _ fun k hk => ?_, hP h hh.2.1, by simp⟩
      by_cases hki : k = i
      · subst hki; simp
      · rwa [Function.update_of_ne hki]
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      funext k
      by_cases hki : k = i
      · subst hki; rw [ha.2.2, hb.2.2]
      · have := congrFun hab k
        simpa [Function.update_of_ne hki] using this
  -- a site is occupied in at least half of the states
  have hA : ∀ i, (U.card : ℝ) ≤ 2 * n i := by
    intro i
    have h1 := hflip i (fun _ => True) (fun _ _ => trivial)
    simp only [true_and] at h1
    have h2 := Finset.card_filter_add_card_filter_not (s := U) (fun h => h i = true)
    simp only [Bool.not_eq_true] at h2
    rw [hcount]
    exact_mod_cast (by omega : U.card ≤ 2 * (U.filter fun h => h i = true).card)
  -- the two ends of a pair are occupied `4/3` times in the mean
  have hB : ∀ p ∈ M, 4 * (U.card : ℝ) ≤ 3 * (n p.1 + n p.2) := by
    intro p hp
    set i := p.1
    set j := p.2
    have hij : i ≠ j := hne p hp
    have h10 := hflip j (fun h => h i = true)
      (fun h hh => by rwa [Function.update_of_ne hij])
    have h01 := hflip i (fun h => h j = true)
      (fun h hh => by rwa [Function.update_of_ne hij.symm])
    have hsplit : ∀ a b : V, (U.filter fun h => h a = true ∧ h b = true).card
        + (U.filter fun h => h a = true ∧ h b = false).card
          = (U.filter fun h => h a = true).card := by
      intro a b
      have h := Finset.card_filter_add_card_filter_not
        (s := U.filter fun h => h a = true) (fun h => h b = true)
      simpa only [Finset.filter_filter, Bool.not_eq_true] using h
    have hsw : (U.filter fun h => h j = true ∧ h i = true)
        = U.filter fun h => h i = true ∧ h j = true :=
      Finset.filter_congr fun h _ => and_comm
    have hrest : (U.filter fun h => ¬ h i = true)
        = U.filter fun h => h j = true ∧ h i = false := by
      refine Finset.filter_congr fun h hh => ?_
      rw [Bool.not_eq_true]
      exact ⟨fun hi => ⟨(hpair p hp h hh).resolve_left (by simp [i, hi]), hi⟩, fun h => h.2⟩
    have htot := Finset.card_filter_add_card_filter_not (s := U) (fun h => h i = true)
    rw [hrest] at htot
    have h1 := hsplit i j
    have h2 := hsplit j i
    rw [hsw] at h2 h01
    have key : 4 * U.card ≤ 3 * ((U.filter fun h => h i = true).card
        + (U.filter fun h => h j = true).card) := by omega
    rw [hcount, hcount]
    exact_mod_cast key
  -- add up over the pairs and the remaining sites
  set S := M.biUnion fun p => ({p.1, p.2} : Finset V) with hS
  have hpd : (↑M : Set (V × V)).PairwiseDisjoint fun p => ({p.1, p.2} : Finset V) := by
    intro p hp q hq hpq
    obtain ⟨h1, h2, h3, h4⟩ := hdisj p hp q hq hpq
    simp [Function.onFun, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]
  have hScard : S.card = 2 * M.card := by
    rw [hS, Finset.card_biUnion hpd, Finset.sum_congr rfl fun p hp => Finset.card_pair (hne p hp),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hSsum : (M.card : ℝ) * (4 / 3 * U.card) ≤ ∑ i ∈ S, n i := by
    rw [hS, Finset.sum_biUnion hpd, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.sum_pair (hne p hp)]
    linarith [hB p hp]
  have hCsum : (Sᶜ.card : ℝ) * (U.card / 2) ≤ ∑ i ∈ Sᶜ, n i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => by linarith [hA i]
  have hCcard : (Sᶜ.card : ℝ) = Fintype.card V - 2 * M.card := by
    have h := Finset.card_add_card_compl S
    rw [hScard] at h
    have : ((2 * M.card + Sᶜ.card : ℕ) : ℝ) = (Fintype.card V : ℝ) := by rw [h]
    push_cast at this
    linarith
  have htot := Finset.sum_add_sum_compl S n
  rw [Finset.sum_comm, show (∑ i, ∑ h ∈ U, bitReal (h i)) = ∑ i, n i from rfl, ← htot]
  rw [hCcard] at hCsum
  linarith

end ArwHighDim.Strict
