/-
Step 1 of the proposition on the exploration, the end value of the visits: the probability that
the pending jumps reach `j` does not see the bit at `j`, and one more particle cannot lower it.
-/
import LongRange.StageBStepOne

open Filter ArwMonotonicity
open scoped Topology

namespace ArwLongrange.StepOne

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma choose_eq_of_eq {p q : V → Prop} (e : p = q) (hp : ∃ x, p x) (hq : ∃ x, q x) :
    hp.choose = hq.choose := by
  subst e; rfl

/-- Two starts which the moves of `W` keep related, with equal end values, have the same mean. -/
private lemma stab_related {N : Data V} (hN : Admissible N) (W : Finset V)
    (R : Conf V → Conf V → Prop) (hW : ∀ η η', R η η' → ∀ i ∈ W, η i = η' i)
    (hmove : ∀ η η', R η η' → ∀ c ∈ W, ∀ m : Move V, R (move c m η) (move c m η'))
    (f g : Conf V → ℝ) (hfg : ∀ η η', R η η' → f η = g η') {η η' : Conf V} (h : R η η') :
    stab N W f η = stab N W g η' := by
  have key : ∀ n η η', R η η' →
      (ostep N W)^[n] (onStable W f) η = (ostep N W)^[n] (onStable W g) η' := by
    intro n
    induction n with
    | zero =>
      intro η η' h
      have e : StableOn W η ↔ StableOn W η' :=
        forall₂_congr fun i hi => by rw [hW η η' h i hi]
      simp only [Function.iterate_zero, id_eq, onStable]
      by_cases hs : StableOn W η
      · rw [ite_eq_left hs, ite_eq_left (e.1 hs), hfg η η' h]
      · rw [ite_eq_right hs, ite_eq_right (mt e.2 hs)]
    | succ n ih =>
      intro η η' h
      have e : (fun i => i ∈ W ∧ 0 < actives (η i)) = fun i => i ∈ W ∧ 0 < actives (η' i) :=
        funext fun i => propext (and_congr_right fun hi => by rw [hW η η' h i hi])
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      generalize (ostep N W)^[n] (onStable W f) = F,
        (ostep N W)^[n] (onStable W g) = G at ih ⊢
      unfold ostep
      by_cases hp : ∃ i, i ∈ W ∧ 0 < actives (η i)
      · have hq : ∃ i, i ∈ W ∧ 0 < actives (η' i) := by
          obtain ⟨i, hi⟩ := hp
          exact ⟨i, (congrFun e i).mp hi⟩
        rw [dite_eq_left hp, dite_eq_left hq, ← choose_eq_of_eq e hp hq]
        have hm : ∀ m : Move V, F (move hp.choose m η) = G (move hp.choose m η') :=
          fun m => ih _ _ (hmove η η' h _ hp.choose_spec.1 m)
        have ea := hm none
        have el := hm (some none)
        have ej := fun k => hm (some (some k))
        simp only [move] at ea el ej
        simp only [topple, ea, el, ej]
      · have hq : ¬ ∃ i, i ∈ W ∧ 0 < actives (η' i) := by
          rintro ⟨i, hi⟩
          exact hp ⟨i, (congrFun e i).mpr hi⟩
        rw [dite_eq_right hp, dite_eq_right hq]
        exact ih η η' h
  exact tendsto_nhds_unique (tendsto_stab hN f η)
    ((tendsto_stab hN g η').congr fun n => (key n η η' h).symm)

lemma stab_mono_stable {N : Data V} (hN : Admissible N) (W : Finset V) {f g : Conf V → ℝ}
    (h : ∀ ζ, StableOn W ζ → f ζ ≤ g ζ) (η : Conf V) : stab N W f η ≤ stab N W g η := by
  refine le_of_tendsto_of_tendsto' (tendsto_stab hN f η) (tendsto_stab hN g η) fun n => ?_
  refine iterate_ostep_mono_on hN (m := mass η) (fun ζ _ => ?_) n η le_rfl
  unfold onStable
  split
  exacts [h ζ ‹_›, le_rfl]

lemma stabAt_one_eq (N : Data V) (W : Finset V) (f : Conf V → ℝ) :
    stabAt N (fun _ => 1) W f = stab N W f := by
  have e1 : ostepAt N (fun _ => 1) W = ostep N W := rfl
  have e2 : onStableAt (fun _ => 1) W f = onStable W f := by
    funext ζ
    exact if_congr (forall₂_congr fun _ _ => Nat.lt_one_iff) rfl rfl
  funext η
  unfold stabAt stab
  rw [e1, e2]

/-- The indicator that `j` holds an active particle. -/
noncomputable def visOcc (j : V) : Conf V → ℝ := fun ζ => if 0 < actives (ζ j) then 1 else 0

private lemma move_other {c i : V} (m : Move V) {η η' : Conf V} (hc : η c = η' c)
    (hi : η i = η' i) : move c m η i = move c m η' i := by
  have hs : site c (localMap m) η i = site c (localMap m) η' i := by
    unfold site
    rcases eq_or_ne i c with rfl | h
    · simp only [Function.update_self, hc]
    · simp only [Function.update_of_ne h, hi]
  rw [move_eq, move_eq]
  cases target m with
  | none => exact hs
  | some l =>
    change site l arrive (site c (localMap m) η) i = site l arrive (site c (localMap m) η') i
    rcases eq_or_ne i l with rfl | h
    · simp only [site, Function.update_self] at hs ⊢
      rw [hs]
    · rwa [site_apply_ne h, site_apply_ne h]

private lemma move_occupied {c j : V} (h : j ≠ c) (m : Move V) {η η' : Conf V}
    (hj : 0 < actives (η j) ↔ 0 < actives (η' j)) :
    0 < actives (move c m η j) ↔ 0 < actives (move c m η' j) := by
  rw [move_eq, move_eq]
  cases target m with
  | none =>
    change 0 < actives (site c (localMap m) η j) ↔ 0 < actives (site c (localMap m) η' j)
    rwa [site_apply_ne h, site_apply_ne h]
  | some l =>
    change 0 < actives (site l arrive (site c (localMap m) η) j) ↔
      0 < actives (site l arrive (site c (localMap m) η') j)
    rcases eq_or_ne j l with rfl | hl
    · simp only [site, Function.update_self, actives_arrive_pos]
    · rwa [site_apply_ne hl, site_apply_ne hl, site_apply_ne h, site_apply_ne h]

/-- The visit does not see a sleeper at `j`. -/
private lemma vis_bit {N : Data V} (hN : Admissible N) (j : V) {η η' : Conf V}
    (h : ∀ i ≠ j, η i = η' i) (hj : 0 < actives (η j) ↔ 0 < actives (η' j)) :
    stab N (Finset.univ.erase j) (visOcc j) η = stab N (Finset.univ.erase j) (visOcc j) η' := by
  refine stab_related hN _ (fun η η' => (∀ i ≠ j, η i = η' i) ∧
    (0 < actives (η j) ↔ 0 < actives (η' j))) (fun _ _ h i hi => h.1 i (Finset.ne_of_mem_erase hi))
    (fun η η' h c hc m => ?_) _ _ (fun _ _ h => if_congr h.2 rfl rfl) ⟨h, hj⟩
  have hcj := Finset.ne_of_mem_erase hc
  exact ⟨fun i hi => move_other m (h.1 c hcj) (h.1 i hi), move_occupied hcj.symm m h.2⟩

lemma vis_occupied {N : Data V} (hN : Admissible N) (j : V) {η : Conf V}
    (hj : 0 < actives (η j)) : stab N (Finset.univ.erase j) (visOcc j) η = 1 := by
  rw [← stab_one hN (Finset.univ.erase j) η]
  refine stab_related hN _ (fun ζ ζ' => ζ = ζ' ∧ 0 < actives (ζ j)) (fun _ _ h _ _ => by rw [h.1])
    (fun ζ ζ' h c hc m => ?_) _ _ (fun _ _ h => ite_eq_left h.2) ⟨rfl, hj⟩
  exact ⟨by rw [h.1], active_move (Finset.ne_of_mem_erase hc).symm h.2 m⟩

private lemma vis_nonneg {N : Data V} (hN : Admissible N) (j : V) (η : Conf V) :
    0 ≤ stab N (Finset.univ.erase j) (visOcc j) η := by
  refine ge_of_tendsto' (tendsto_stab hN _ η) fun n => ?_
  have h := iterate_ostep_mono_on (N := N) (W := Finset.univ.erase j) hN (m := mass η)
    (f := fun _ => 0) (g := onStable (Finset.univ.erase j) (visOcc j))
    (fun ζ _ => by unfold onStable visOcc; split_ifs <;> norm_num) n η le_rfl
  rwa [iterate_ostep_const] at h

/-- One more particle cannot lower the probability of a visit. -/
private lemma vis_add {N : Data V} (hN : Admissible N) (j y : V) (η : Conf V) :
    stab N (Finset.univ.erase j) (visOcc j) η ≤
      stab N (Finset.univ.erase j) (visOcc j) (addParticle η y) := by
  rw [congrFun (stab_addParticle hN y (visOcc j)) η]
  refine stab_mono_stable hN _ (fun ζ _ => ?_) η
  by_cases hj : 0 < actives (ζ j)
  · rw [vis_occupied hN j]
    · exact (ite_eq_left hj).le
    · unfold addParticle
      rcases eq_or_ne j y with rfl | h
      · rw [Function.update_self]; exact actives_arrive_pos _
      · rwa [Function.update_of_ne h]
  · rw [visOcc, ite_eq_right hj]
    exact vis_nonneg hN j _

private lemma addParticle_comm (η : Conf V) (x y : V) :
    addParticle (addParticle η x) y = addParticle (addParticle η y) x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · exact (site_comm_ne h arrive arrive η).symm

private lemma landing_nonneg {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) {H : Conf V → ℝ}
    (hH : ∀ η, 0 ≤ H η) (q : List (V × ℕ)) : ∀ η, 0 ≤ landing P H q η := by
  induction q with
  | nil => exact hH
  | cons e q ih =>
    intro η
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hP _ _) (ih _)

private lemma landing_add {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) {H : Conf V → ℝ}
    (hH : ∀ η y, H η ≤ H (addParticle η y)) (q : List (V × ℕ)) :
    ∀ η y, landing P H q η ≤ landing P H q (addParticle η y) := by
  induction q with
  | nil => exact hH
  | cons e q ih =>
    intro η y
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hP _ _)
    rw [addParticle_comm η y z]
    exact ih _ _

private lemma landing_more {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y = 1)
    {H : Conf V → ℝ} (hH : ∀ η y, H η ≤ H (addParticle η y)) (e : V × ℕ) (q₂ q₁ : List (V × ℕ)) :
    ∀ η, landing P H (q₁ ++ q₂) η ≤ landing P H (q₁ ++ e :: q₂) η := by
  induction q₁ with
  | nil =>
    intro η
    calc landing P H q₂ η = ∑ y, P e.1 y * landing P H q₂ η := by
          rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (landing_add hP hH q₂ η y) (hP _ _)
  | cons d q₁ ih =>
    intro η
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _) (hP _ _)

theorem VisHyp_holds : VisHyp.{u} := by
  intro V _ _ P p lam j hP h1 hp hp1 hlam hN
  have hvis : visAt (chain P p lam) (fun _ => 1) j =
      stab (chain P p lam) (Finset.univ.erase j) (visOcc j) := by
    funext η
    exact congrFun (stabAt_one_eq _ _ _) η
  refine ⟨hP, h1, by positivity, (div_lt_one (by positivity)).2 (by linarith), hp, hp1.le,
    fun a q => ?_, fun a b q => ?_, fun a q₁ e q₂ => ?_⟩
  · unfold gAt
    rw [hvis]
    exact landing_nonneg hP (vis_nonneg hN j) q _
  · unfold gAt
    rw [hvis]
    have hland : ∀ (q : List (V × ℕ)) (η η' : Conf V), (∀ i ≠ j, η i = η' i) →
        (0 < actives (η j) ↔ 0 < actives (η' j)) →
        landing P (stab (chain P p lam) (Finset.univ.erase j) (visOcc j)) q η =
          landing P (stab (chain P p lam) (Finset.univ.erase j) (visOcc j)) q η' := by
      intro q
      induction q with
      | nil => exact fun η η' h hj => vis_bit hN j h hj
      | cons e q ih =>
        intro η η' h hj
        refine Finset.sum_congr rfl fun y _ => congrArg _ (ih _ _ (fun i hi => ?_) ?_)
        · unfold addParticle
          rcases eq_or_ne i y with rfl | hy
          · simp only [Function.update_self, h i hi]
          · simp only [Function.update_of_ne hy, h i hi]
        · unfold addParticle
          rcases eq_or_ne j y with rfl | hy
          · simp only [Function.update_self, actives_arrive_pos]
          · simpa only [Function.update_of_ne hy] using hj
    refine hland q _ _ (fun i hi => ?_) ?_
    · simp only [ofPattern, Function.update_of_ne hi]
    · have h0 : ∀ a : V → Bool, ¬ 0 < actives (ofPattern a j) := by
        intro a
        unfold ofPattern
        split <;> simp [actives]
      exact iff_of_false (h0 _) (h0 _)
  · unfold gAt
    rw [hvis]
    exact landing_more hP h1 (fun η y => vis_add hN j y η) e q₂ q₁ _

end ArwLongrange.StepOne
