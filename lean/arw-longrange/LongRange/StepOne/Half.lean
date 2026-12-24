/-
Step 1 of the proposition on the exploration, claim (b): with one particle held at `j`, the
probability of ending asleep there lies between `s` times the probability of a visit and that
probability.
-/
import LongRange.StepOne.VisHyp
import LongRange.StepOne.StabSpecAt
import LongRange.StepOne.StabUniqueAt
import LongRange.StepOne.StabMonoAt

open ArwMonotonicity

namespace ArwLongrange.StepOne

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma landing_le {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) {H K : Conf V → ℝ}
    (h : ∀ η, H η ≤ K η) (q : List (V × ℕ)) : ∀ η, landing P H q η ≤ landing P K q η := by
  induction q with
  | nil => exact h
  | cons e q ih =>
    exact fun η => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _) (hP _ _)

private lemma landing_smul (P : V → V → ℝ) (c : ℝ) (H : Conf V → ℝ) (q : List (V × ℕ)) :
    ∀ η, landing P (fun ζ => c * H ζ) q η = c * landing P H q η := by
  induction q with
  | nil => exact fun _ => rfl
  | cons e q ih =>
    intro η
    simp only [landing, ih, Finset.mul_sum, mul_left_comm]

/-- One active particle at `j` and none elsewhere sleeps at once with probability `s`. -/
private lemma asleep_bounds {N : Data V} (hN : Admissible N) (j : V) (ζ : Conf V)
    (hj : actives (ζ j) = 1) (ho : ∀ i ≠ j, actives (ζ i) = 0) :
    sleepProb N j ≤ asleep N j ζ ∧ asleep N j ζ ≤ 1 := by
  set F : Conf V → ℝ := fun ξ => if (ξ j).isNone then 1 else 0 with hF
  have ha : asleep N j = stab N Finset.univ F := by
    funext η
    exact congrFun (stabAt_one_eq N _ F) η
  rw [ha]
  have h0 : ∀ η, 0 ≤ stab N Finset.univ F η := by
    intro η
    have h := stab_mono_stable (N := N) hN Finset.univ (f := fun _ => 0 * 1) (g := F)
      (fun ξ _ => by simp only [hF]; split <;> norm_num) η
    have e : stab N Finset.univ (fun _ => 0 * 1) η = 0 := by
      refine (congrFun (eq_stab_of_harmonic (W := Finset.univ) (f := fun _ => (0 : ℝ) * 1) hN
        (H := fun _ => 0) (fun ξ i _ _ => topple_const i 0 ξ) (fun _ _ => by simp)) η).symm
    rwa [e] at h
  constructor
  · have hζ : ζ j = some 1 := by
      cases h : ζ j with
      | none => simp [h, actives] at hj
      | some k => simpa [h, actives] using hj
    have hat : attempt ζ j j = none := by
      rw [attempt, Function.update_self, hζ]
      rfl
    have hst : StableOn Finset.univ (attempt ζ j) := by
      intro i _
      rcases eq_or_ne i j with rfl | hi
      · rw [hat]; rfl
      · rw [attempt, Function.update_of_ne hi]; exact ho i hi
    have hone : stab N Finset.univ F (attempt ζ j) = 1 := by
      rw [stab_of_stable hst]
      simp [hF, hat]
    rw [← harmonic_stab hN F ζ j (Finset.mem_univ j) (by omega), topple, hone, mul_one]
    refine le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 (sleepProb_lt_one hN j).le) ?_)
    exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hN.nonneg _ _) (h0 _))
      (mul_nonneg (sink_nonneg hN j) (h0 _))
  · rw [← stab_one hN Finset.univ ζ]
    exact stab_mono_stable hN _ (fun ξ _ => by simp only [hF]; split <;> norm_num) ζ

/-- Holding one particle at `j` does not change the probability of a visit. -/
private lemma vis_harmonic_two {N : Data V} (hN : Admissible N) (j : V) :
    HarmonicAt N (two {j}) Finset.univ (stab N (Finset.univ.erase j) (visOcc j)) := by
  intro η i _ hi
  unfold two at hi
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left (Finset.mem_singleton_self i)] at hi
    obtain ⟨k, hk⟩ : ∃ k, η i = some (k + 2) := by
      cases h : η i with
      | none => simp [h, actives] at hi
      | some n =>
        simp only [h, actives, Option.getD_some] at hi
        exact ⟨n - 2, by congr 1; omega⟩
    have h1 : ∀ ξ : Conf V, 0 < actives (ξ i) →
        stab N (Finset.univ.erase i) (visOcc i) ξ = 1 := fun ξ h => vis_occupied hN i h
    have hl : leave η i i = some (k + 1) := by
      rw [leave, Function.update_self, hk]
      rfl
    have ha : attempt η i i = some (k + 2) := by
      rw [attempt, Function.update_self, hk]
      rfl
    have e1 := h1 (attempt η i) (by rw [ha]; simp [actives])
    have e2 := h1 (leave η i) (by rw [hl]; simp [actives])
    have e3 : ∀ m, stab N (Finset.univ.erase i) (visOcc i) (jump η i m) = 1 := by
      intro m
      refine h1 _ ?_
      unfold jump
      rcases eq_or_ne i m with rfl | hm
      · rw [Function.update_self]; exact actives_arrive_pos _
      · rw [Function.update_of_ne hm, hl]; simp [actives]
    rw [h1 η (by omega), ← topple_const (N := N) i 1 η]
    simp only [topple, e1, e2, e3]
  · rw [ite_eq_right (by simpa using hij)] at hi
    exact harmonic_stab hN _ η i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩) hi

theorem Half_holds : Half.{u} := by
  have hS : StabSpecAt.{u} := StabSpecAt_holds
  have hU : StabUniqueAt.{u} := StabUniqueAt_holds
  have hM : StabMonoAt.{u} := StabMonoAt_holds
  intro V _ _ P p lam j hP _ _ _ hlam hN a q
  simp only
  set N := chain P p lam with hNdef
  have hθ : ∀ i, 1 ≤ two {j} i := fun i => by unfold two; split <;> omega
  set H := stab N (Finset.univ.erase j) (visOcc j) with hH
  have hvis : visAt N (fun _ => 1) j = H := by
    funext η
    exact congrFun (stabAt_one_eq _ _ _) η
  have hst : ∀ η, StableAt (two {j}) Finset.univ η →
      (∀ i ≠ j, actives (η i) = 0) ∧ actives (η j) ≤ 1 := by
    intro η h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h i (Finset.mem_univ i)
      rw [two, ite_eq_right (by simpa using hi)] at this
      omega
    · have := h j (Finset.mem_univ j)
      rw [two, ite_eq_left (Finset.mem_singleton_self j)] at this
      omega
  have hHocc : ∀ η, StableAt (two {j}) Finset.univ η → H η = visOcc j η := fun η h =>
    stab_of_stable (fun i hi => (hst η h).1 i (Finset.ne_of_mem_erase hi)) _
  set s := lam / (1 + lam) with hs
  set F : Conf V → ℝ := fun ζ => if actives (ζ j) = 1 then asleep N j ζ else 0 with hF
  have hcongr : ∀ G : Conf V → ℝ, (∀ η, StableAt (two {j}) Finset.univ η → F η = G η) →
      stabAt N (two {j}) Finset.univ F = stabAt N (two {j}) Finset.univ G := fun G h =>
    hU V N hN _ hθ _ _ _ (hS V N hN _ hθ _ F).1
      (fun η hη => ((hS V N hN _ hθ _ F).2 η hη).trans (h η hη))
  have hb : ∀ η, StableAt (two {j}) Finset.univ η →
      s * visOcc j η ≤ F η ∧ F η ≤ visOcc j η := by
    intro η h
    obtain ⟨ho, h1⟩ := hst η h
    by_cases hj : actives (η j) = 1
    · have hsp : sleepProb N j = s := rfl
      have hpos : 0 < actives (η j) := by omega
      have := asleep_bounds hN j η hj ho
      rw [hsp] at this
      simpa only [hF, visOcc, ite_eq_left hj, ite_eq_left hpos, mul_one] using this
    · have h0 : ¬ 0 < actives (η j) := by omega
      simp only [hF, visOcc, ite_eq_right hj, ite_eq_right h0, mul_zero, le_refl, and_self]
  have hlow : ∀ η, s * H η ≤ heldAsleep N j η := by
    intro η
    have e : (fun ζ => s * H ζ) = stabAt N (two {j}) Finset.univ (fun ζ => s * visOcc j ζ) := by
      refine hU V N hN _ hθ _ _ _ (fun ζ i hi h => ?_) (fun ζ h => by rw [hHocc ζ h])
      rw [topple_smul, vis_harmonic_two hN j ζ i hi h]
    change _ ≤ stabAt N (two {j}) Finset.univ F η
    rw [congrFun e η, hcongr (fun ζ => if StableAt (two {j}) Finset.univ ζ then F ζ
      else s * visOcc j ζ) (fun ζ h => (ite_eq_left h).symm)]
    refine hM V N hN _ hθ _ _ _ (fun ζ => ?_) η
    split
    exacts [(hb ζ ‹_›).1, le_rfl]
  have hup : ∀ η, heldAsleep N j η ≤ H η := by
    intro η
    have e : H = stabAt N (two {j}) Finset.univ (visOcc j) :=
      hU V N hN _ hθ _ _ _ (vis_harmonic_two hN j) hHocc
    change stabAt N (two {j}) Finset.univ F η ≤ _
    rw [congrFun e η, hcongr (fun ζ => if StableAt (two {j}) Finset.univ ζ then F ζ
      else visOcc j ζ) (fun ζ h => (ite_eq_left h).symm)]
    refine hM V N hN _ hθ _ _ _ (fun ζ => ?_) η
    split
    exacts [(hb ζ ‹_›).2, le_rfl]
  unfold gAt
  rw [hvis, ← landing_smul]
  exact ⟨landing_le hP hlow q _, landing_le hP hup q _⟩

end ArwLongrange.StepOne
