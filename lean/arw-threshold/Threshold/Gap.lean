import Threshold.GapCut

/-!
Two facts on one stack: it has infinitely many jumps, and what a first letter does to the jumps and
to the letter after `c` jumps.
-/

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ}

/-- A first letter moves every jump time by one, and adds the time `0` if it is a jump. -/
private lemma nth_consSeq (a : Instr d) (w : ℕ → Instr d) (hw : {j : ℕ | w j ≠ none}.Infinite)
    (j c : ℕ) [Decidable (a ≠ none)] (hc : c = if a ≠ none then 1 else 0) :
    open Classical in
    Nat.nth (fun i => consSeq a w i ≠ none) (j + c)
      = Nat.nth (fun i => w i ≠ none) j + 1 := by
  classical
  have hm : w (Nat.nth (fun i => w i ≠ none) j) ≠ none := Nat.nth_mem_of_infinite hw j
  have hn : Nat.count (fun i => consSeq a w i ≠ none) (Nat.nth (fun i => w i ≠ none) j + 1)
      = j + c := by
    rw [Nat.count_succ', hc]
    exact congrArg₂ (· + ·) (Nat.count_nth_of_infinite (p := fun i => w i ≠ none) hw j)
      (by congr 1)
  rw [← hn]
  exact Nat.nth_count (p := fun i => consSeq a w i ≠ none) hm

theorem StackConsPiece_holds : StackConsPiece := by
  classical
  intro d w hw
  refine ⟨?_, fun p => ?_⟩
  · have h : ∀ j, Nat.nth (fun i => consSeq none w i ≠ none) j
        = Nat.nth (fun i => w i ≠ none) j + 1 := fun j =>
      nth_consSeq none w hw j 0 (by simp)
    refine ⟨funext fun j => ?_, rfl, fun c => ?_⟩
    · unfold stackJumps
      rw [h]
      rfl
    · unfold stackAfter
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [h]
      rfl
  · have h : ∀ j, Nat.nth (fun i => consSeq (some p) w i ≠ none) (j + 1)
        = Nat.nth (fun i => w i ≠ none) j + 1 := fun j =>
      nth_consSeq (some p) w hw j 1 (by simp)
    have h0 : Nat.nth (fun i => consSeq (some p) w i ≠ none) 0 = 0 := by
      have := Nat.nth_count (p := fun i => consSeq (some p) w i ≠ none) (n := 0)
        (by simp [consSeq])
      rwa [Nat.count_zero] at this
    refine ⟨funext fun j => ?_, rfl, fun c => ?_⟩
    · cases j with
      | zero =>
        unfold stackJumps
        rw [h0]
        rfl
      | succ j =>
        unfold stackJumps
        rw [h]
        rfl
    · unfold stackAfter
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      cases c with
      | zero =>
        rw [h0]
        rfl
      | succ c =>
        simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [h]
        rfl

theorem StackJumpsPiece_holds : StackJumpsPiece := by
  intro d lam hd hlam
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hsing : ∀ s : Set (Instr d), MeasurableSet s := fun _ => trivial
  have hc : instrLaw d lam {none} < 1 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hle : ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) ≤ instrLaw d lam {none}ᶜ := by
      unfold instrLaw
      simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply]
      refine le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ (⟨0, hd⟩, true))))
      simp [Measure.smul_apply, Measure.dirac_apply' _ (hsing _)]
    have hpos : instrLaw d lam {none}ᶜ ≠ 0 :=
      ((ENNReal.ofReal_pos.2 (by positivity)).trans_le hle).ne'
    exact lt_of_le_of_ne prob_le_one (mt (prob_compl_eq_zero_iff (hsing _)).2 hpos)
  have h : ∀ n : ℕ, ∀ᵐ a ∂stackLaw d lam, ∃ j, n ≤ j ∧ a j ≠ none := by
    intro n
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc)
      fun m => ?_) zero_le
    have hbox : stackLaw d lam (Set.pi ((Finset.range m).image (n + ·) : Set ℕ) fun _ => {none})
        = instrLaw d lam {none} ^ m := by
      rw [stackLaw, Measure.infinitePi_pi _ (fun _ _ => hsing _), Finset.prod_const,
        Finset.card_image_of_injective _ (add_right_injective n), Finset.card_range]
    rw [← hbox]
    refine measure_mono fun a ha j hj => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj)
    by_contra hne
    exact ha ⟨n + i, Nat.le_add_right n i, hne⟩
  filter_upwards [ae_all_iff.2 h] with a ha
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  obtain ⟨j, hj, hj'⟩ := ha (n + 1)
  exact ⟨j, hj', hj⟩

end ArwThreshold
