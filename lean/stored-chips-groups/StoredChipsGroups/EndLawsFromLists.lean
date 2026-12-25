import StoredChipsGroups.Claims
import StoredChips.StackReadingLaw

/-!
The run of the groups read from lists and the correspondence along the lists give the equality
of the end laws. The chains of the cyclic rule are not random, and both suprema over the number of
steps are the probabilities of increasing unions of events of the directions.
-/

open MeasureTheory
open scoped ENNReal Classical
open HeightStacks

namespace StoredChips.Groups

variable {d q a : ℕ} {V : Finset (Site d)}

private lemma add_ofNat_succ (B : ℕ) (x : Fin (B + 1)) (j : ℕ) :
    x + Fin.ofNat (B + 1) (j + 1) = x + Fin.ofNat (B + 1) j + 1 := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one']
  generalize (x : ℕ) = k
  generalize B + 1 = N
  show k + (j + 1) % N ≡ (k + j % N) % N + 1 % N [MOD N]
  calc k + (j + 1) % N ≡ k + (j + 1) [MOD N] := (Nat.mod_modEq _ _).add_left _
    _ = k + j + 1 := (Nat.add_assoc _ _ _).symm
    _ ≡ (k + j % N) % N + 1 % N [MOD N] :=
      (((Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).add_left _)).add
        (Nat.mod_modEq _ _)).symm

/-- A rule which always goes to the next height has determined chains. -/
private lemma ae_next (R : Rule) (hR : ∀ x, R.K x = PMF.pure (x + 1)) (h : V → Fin (R.B + 1)) :
    ∀ᵐ b ∂heightStack R h, ∀ i n, b i n = h i + Fin.ofNat (R.B + 1) n := by
  have h1 : ∀ i : V, ∀ᵐ c ∂chainLaw R (h i), ∀ n, c n = h i + Fin.ofNat (R.B + 1) n := by
    intro i
    set v : ℕ → Fin (R.B + 1) := fun n => h i + Fin.ofNat (R.B + 1) n with hv
    have hn : ∀ n, ∀ᵐ c ∂chainLaw R (h i), c ∈ initialCylinder n v := by
      intro n
      have hm : MeasurableSet (initialCylinder n v) := by
        simp only [initialCylinder, Set.ofPred_forall]
        exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          (measurableSet_singleton (v j)).preimage (measurable_pi_apply j)
      have h0 : v 0 = h i := by
        apply Fin.ext
        simp only [hv, Fin.val_add, Fin.val_ofNat, Nat.zero_mod, Nat.add_zero]
        exact Nat.mod_eq_of_lt (h i).isLt
      have hK : ∀ j, R.K (v j) (v (j + 1)) = 1 := by
        intro j
        have e : v (j + 1) = v j + 1 := add_ofNat_succ R.B (h i) j
        rw [hR, e, PMF.pure_apply, ite_eq_left rfl]
      refine (mem_ae_iff_prob_eq_one hm).2 ?_
      rw [chainLaw_initialCylinder, ite_eq_left h0, one_mul]
      exact Finset.prod_eq_one fun j _ => hK j
    filter_upwards [ae_all_iff.2 hn] with c hc n
    exact hc n n le_rfl
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval_infinitePi (fun l => chainLaw R (h l))
    i).quasiMeasurePreserving.ae (h1 i)

/-- The chains of the cyclic rule are determined by their first heights. -/
private lemma ae_cycSeq (ha : 2 ≤ a) (h : V → Fin (a - 1 + 1)) :
    ∀ᵐ b ∂heightStack (cyc a ha) h, b = cycSeq h := by
  refine (ae_next (cyc a ha) (fun _ => rfl) h).mono fun b hb => ?_
  funext i n
  exact hb i n

private lemma gfwd_mono (y : V → ℕ) (hy : ∀ i, y i < q * a) (e : V → ℕ → Fin d × Bool) (m : V → ℕ) :
    Monotone fun t => gfwd q a t m e = y := by
  have hs : ¬∃ i, q * a ≤ y i := fun ⟨i, hi⟩ => absurd (hy i) (Nat.not_lt.2 hi)
  refine monotone_nat_of_le_succ fun t => ?_
  show gfwd q a t m e = y → gfwd q a (t + 1) m e = y
  induction t generalizing m e with
  | zero =>
    intro h
    change m = y at h
    subst h
    rw [gfwd, dite_eq_right hs]
  | succ t ih =>
    intro h
    by_cases hm : ∃ i, q * a ≤ m i
    · rw [gfwd, dite_eq_left hm] at h ⊢
      exact ih _ _ h
    · rw [gfwd, dite_eq_right hm] at h ⊢
      exact h

private lemma fwd_mono {R : Rule} (s : State R V) (e : V → ℕ → Fin d × Bool)
    (b : V → ℕ → Fin (R.B + 1)) (η : Heights R V) :
    Monotone fun t => fwd t s e b = (η, 0) := by
  refine monotone_nat_of_le_succ fun t => ?_
  show fwd t s e b = (η, 0) → fwd (t + 1) s e b = (η, 0)
  induction t generalizing s e b with
  | zero =>
    intro h
    change s = (η, 0) at h
    have hs : ¬∃ i, 1 ≤ s.2 i := by
      rw [h]
      simp
    rw [fwd_stuck _ _ _ _ hs, h]
  | succ t ih =>
    intro h
    by_cases hs : ∃ i, 1 ≤ s.2 i
    · rw [fwd_succ _ _ _ _ hs] at h ⊢
      exact ih _ _ _ h
    · rw [fwd_stuck _ _ _ _ hs] at h ⊢
      exact h

/-- The cyclic rule ends at `η` with the probability that the directions lead there. -/
private lemma ends_cyc [NeZero d] (ha : 2 ≤ a) (s : State (cyc a ha) V)
    (η : Heights (cyc a ha) V) :
    StoredChips.ends s η = (dirStack (gridNet d V)
      (⋃ t, {e | fwd t s e (cycSeq s.1) = (η, 0)})).toReal := by
  have hH : IsProbabilityMeasure (heightStack (cyc a ha) s.1) := by
    unfold heightStack
    infer_instance
  have hD : IsProbabilityMeasure (dirStack (gridNet d V)) := by
    unfold dirStack
    infer_instance
  have hrun : ∀ t, StoredChips.run t s (η, 0)
      = dirStack (gridNet d V) {e | fwd t s e (cycSeq s.1) = (η, 0)} := by
    intro t
    rw [← fwd_law t s (η, 0), Measure.prod_apply_symm (measurableSet_fwd t s (η, 0))]
    have hae : ∀ᵐ b ∂heightStack (cyc a ha) s.1,
        dirStack (gridNet d V) ((fun e => (e, b)) ⁻¹' {p | fwd t s p.1 p.2 = (η, 0)})
          = dirStack (gridNet d V) {e | fwd t s e (cycSeq s.1) = (η, 0)} := by
      filter_upwards [ae_cycSeq ha s.1] with b hb
      rw [hb]
      rfl
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hmono : Monotone fun t => {e : V → ℕ → Fin d × Bool | fwd t s e (cycSeq s.1) = (η, 0)} :=
    fun t u htu e he => fwd_mono s e (cycSeq s.1) η htu he
  rw [hmono.measure_iUnion, ENNReal.toReal_iSup fun t => measure_ne_top _ _]
  unfold StoredChips.ends
  exact iSup_congr fun t => by rw [hrun]

/-- **EndLawsFromLists.** The last step of the bridge to the cyclic rule. -/
theorem endLawsFromLists : EndLawsFromLists := by
  intro h2a h2c q a ha d _ hq V s r η ξ
  set m : V → ℕ := fun i => q * ((s.1 i : ℕ) + s.2 i) + (r i : ℕ) with hm
  set y : V → ℕ := val (join ha η ξ) with hydef
  have hy : ∀ i, y i < q * a := fun i => (join ha η ξ i).isLt
  have hends : ends q a m y
      = (dirStack (gridNet d V) (⋃ t, {e | gfwd q a t m e = y})).toReal := by
    have hmono : Monotone fun t => {e : V → ℕ → Fin d × Bool | gfwd q a t m e = y} :=
      fun t u htu e he => gfwd_mono y hy e m htu he
    have hfin : ∀ t, dirStack (gridNet d V) {e | gfwd q a t m e = y} ≠ ∞ := fun t => by
      rw [h2a]
      exact PMF.apply_ne_top _ _
    rw [hmono.measure_iUnion, ENNReal.toReal_iSup hfin]
    unfold ends
    exact iSup_congr fun t => by rw [h2a]
  have hc : ∀ e, (∃ t, gfwd q a t m e = y) ↔ ξ = r ∧ ∃ t, fwd t s e (cycSeq s.1) = (η, 0) :=
    fun e => h2c q a ha d hq V e s r η ξ
  rw [hends]
  split_ifs with hξ
  · rw [ends_cyc ha s η]
    congr 2
    ext e
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact (hc e).trans (and_iff_right hξ)
  · have h0 : (⋃ t, {e : V → ℕ → Fin d × Bool | gfwd q a t m e = y}) = ∅ :=
      Set.eq_empty_of_forall_notMem fun e he => by
        rw [Set.mem_iUnion] at he
        exact hξ ((hc e).1 he).1
    rw [h0, measure_empty, ENNReal.toReal_zero]

end StoredChips.Groups
