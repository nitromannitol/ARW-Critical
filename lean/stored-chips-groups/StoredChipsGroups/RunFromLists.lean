import StoredChipsGroups.Claims
import StoredChips.LetterSplitting

/-!
A run of the groups has the law of the run read from independent lists of uniform directions.
One step splits the lists at the toppled site into the `a` directions which are used and the
remaining ones.
-/

open MeasureTheory
open scoped ENNReal Classical
open HeightStacks

namespace StoredChips.Groups

variable {d q a : ℕ} {V : Finset (Site d)}

private lemma gfwd_succ (t : ℕ) (m : V → ℕ) (e : V → ℕ → Fin d × Bool) (h : ∃ i, q * a ≤ m i) :
    gfwd q a (t + 1) m e = gfwd q a t (topple q a m h.choose fun k => e h.choose (k : ℕ))
      (dropAt h.choose a e) := by
  rw [gfwd, dite_eq_left h]
  unfold dropAt
  congr!

private lemma gfwd_stuck (t : ℕ) (m : V → ℕ) (e : V → ℕ → Fin d × Bool)
    (h : ¬∃ i, q * a ≤ m i) : gfwd q a t m e = m := by
  cases t with
  | zero => rfl
  | succ t => rw [gfwd, dite_eq_right h]

private lemma meas_gfwd (t : ℕ) (m y : V → ℕ) :
    MeasurableSet {e : V → ℕ → Fin d × Bool | gfwd q a t m e = y} := by
  induction t generalizing m with
  | zero => exact MeasurableSet.const (m = y)
  | succ t ih =>
    by_cases h : ∃ i, q * a ≤ m i
    swap
    · simp only [gfwd_stuck _ _ _ h]
      exact MeasurableSet.const (m = y)
    have e1 : {e : V → ℕ → Fin d × Bool | gfwd q a (t + 1) m e = y}
        = ⋃ b : Fin a → Fin d × Bool, {e | ∀ k : Fin a, e h.choose (k : ℕ) = b k}
          ∩ dropAt h.choose a ⁻¹' {e | gfwd q a t (topple q a m h.choose b) e = y} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        gfwd_succ _ _ _ h]
      refine ⟨fun he => ⟨_, fun _ => rfl, he⟩, ?_⟩
      rintro ⟨b, hb, he⟩
      rwa [funext hb]
    rw [e1]
    refine MeasurableSet.iUnion fun b => MeasurableSet.inter ?_ (measurable_dropAt _ _ (ih _))
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => (measurableSet_singleton (b k)).preimage
      ((measurable_pi_apply (k : ℕ)).comp (measurable_pi_apply h.choose))

/-- **RunFromLists.** A run of the groups has the law of the run read from independent lists. -/
theorem runFromLists : RunFromLists := by
  intro q a d _ V t m y
  set μ : Measure (Fin d × Bool) := (PMF.uniformOfFintype (Fin d × Bool)).toMeasure with hμ
  have hdir : dirStack (gridNet d V)
      = Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => μ := rfl
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  rw [hdir]
  induction t generalizing m with
  | zero =>
    rw [run, PMF.pure_apply]
    by_cases h : y = m
    · subst h
      simp [gfwd]
    · simp [gfwd, h, Ne.symm h]
  | succ t ih =>
    by_cases h : ∃ i, q * a ≤ m i
    swap
    · have hrun : ∀ n, run q a n m = PMF.pure m := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn => rw [run, step, dite_eq_right h, PMF.pure_bind, ihn]
      rw [hrun, PMF.pure_apply]
      simp only [gfwd_stuck _ _ _ h]
      by_cases hy : y = m
      · subst hy
        simp
      · simp [hy, Ne.symm hy]
    have hs : {e : V → ℕ → Fin d × Bool | gfwd q a (t + 1) m e = y}
        = {e | dropAt h.choose a e ∈ (fun b : Fin a → Fin d × Bool =>
            {e' | gfwd q a t (topple q a m h.choose b) e' = y}) fun k => e h.choose (k : ℕ)} := by
      ext e
      simp only [Set.mem_ofPred_eq, gfwd_succ _ _ _ h]
    rw [hs, infinitePi_split μ h.choose a _ fun b => meas_gfwd t _ y, run, step, dite_eq_left h,
      PMF.bind_map, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun b _ => congrArg₂ _ ?_ (ih _)
    simp only [hμ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]

end StoredChips.Groups
