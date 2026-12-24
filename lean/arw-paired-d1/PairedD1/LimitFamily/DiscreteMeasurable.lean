/-
Line 922: the countable family of discrete quantities is measurable. The responses are
measurable by `LineShiftStmt`; the cut also reads the least solution, whose measurability is in the
shared library, at a letter count that depends on the environment.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import ArwStacks.AllMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

private lemma L5a_restr (u : ℤ) (m : ℕ) : Measurable (restr u m) := by
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval fun i => Measurable.of_eval fun k =>
      (measurable_pi_apply k).comp ((measurable_pi_apply _).comp measurable_fst)
  · exact Measurable.of_eval fun i => Measurable.of_eval fun k =>
      (measurable_pi_apply k).comp ((measurable_pi_apply _).comp measurable_snd)

private lemma L5a_sol (lam : Model) (θ : ℝ) (u : ℤ) (m : ℕ) (a c : ℤ) :
    Measurable fun ω => sol lam θ ω u m a c := by
  have hy : ∀ t : Fin m → ℤ, Measurable fun e : Env (fun _ : Fin m => Bool) =>
      (lineZ m).ysol e t := by
    intro t
    have hF : Measurable fun p : (Fin m → ℤ) × Env (fun _ : Fin m => Bool) => dep p.2.2 p.1 :=
      measurable_from_prod_countable_right fun z => AllMeas.measurable_dep z
    exact hF.comp ((AllMeas.measurable_zsol (lineZ m) t).prodMk measurable_id)
  exact (hy _).comp (L5a_restr u m)

attribute [local irreducible] ArwStacks.count in
/-- A signed count of the letters of a stack, up to a measurable height. -/
private lemma L5a_count {α : Type*} [MeasurableSpace α] (s : α → ℤ → Bool)
    (hs : ∀ k, Measurable fun a => s a k) (S : Set Bool) (l : α → ℤ) (hl : Measurable l) :
    Measurable fun a => count (s a) S (l a) := by
  have hS : MeasurableSet S := S.toFinite.measurableSet
  have hn : ∀ n : ℤ, Measurable fun a => count (s a) S n := fun n =>
    AllMeas.measurable_count s hs S hS n
  refine measurable_to_countable' fun z => ?_
  have e : (fun a => count (s a) S (l a)) ⁻¹' {z}
      = ⋃ n : ℤ, l ⁻¹' {n} ∩ (fun a => count (s a) S n) ⁻¹' {z} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      exists_eq_left']
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (hl (measurableSet_singleton n)).inter (hn n (measurableSet_singleton z))

/-- The same for the arrows of one site of the line. -/
private lemma L5a_arrows (i : ℤ) (S : Set Bool) (l : LineEnv → ℤ) (hl : Measurable l) :
    Measurable fun ω : LineEnv => count (ω.1 i) S (l ω) :=
  L5a_count (fun ω : LineEnv => ω.1 i)
    (fun k => (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)) S l hl

private lemma L5a_fold {ι : Type*} (s : Finset ι) (f : ι → LineEnv → ℝ)
    (hf : ∀ i, Measurable (f i)) : Measurable fun ω => s.fold max 0 fun i => f i ω := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.fold_cons]
    exact (hf a).max ih

theorem L5a_holds (𝓜 : Set Model) : L5a 𝓜 := by
  intro shift lam S hlam j
  have hresp := (shift lam hlam).1
  have hdisc : ∀ (θ : ℝ) (x y : ℚ) (a c : ℤ),
      Measurable fun ω => discAt lam θ S j x y a c ω := by
    intro θ x y a c
    exact (((measurable_fst.comp (hresp θ _ _ a c)).div_const _)).prodMk
      ((measurable_snd.comp (hresp θ _ _ a c)).div_const _)
  refine Measurable.of_eval fun i => ?_
  rcases i with ⟨x, y, a, c, s⟩ | ⟨x, y, K, k⟩ | ⟨x, w, y, a, c, s⟩
  · change Measurable fun ω => if x < y then
      pick s (discAt lam (S.θ j) S j x y ⌊S.inUnit j * a⌋ ⌊S.inUnit j * c⌋ ω) else 0
    split_ifs
    · cases s
      · exact measurable_fst.comp (hdisc _ _ _ _ _)
      · exact measurable_snd.comp (hdisc _ _ _ _ _)
    · exact measurable_const
  · change Measurable fun ω => if x < y then riseSup lam (S.θ j) S j x y K k ω else 0
    split_ifs
    · refine L5a_fold _ _ fun p => ?_
      split_ifs
      · exact ((measurable_fst.comp (hdisc _ _ _ _ _)).sub
            (measurable_fst.comp (hdisc _ _ _ _ _))).max
          ((measurable_snd.comp (hdisc _ _ _ _ _)).sub
            (measurable_snd.comp (hdisc _ _ _ _ _)))
      · exact measurable_const
    · exact measurable_const
  · change Measurable fun ω => if h : x < w ∧ w < y then
      pick s (discCut lam (S.θ j) S j ⟨x, w, y, h.1, h.2, a, c⟩ ω) else 0
    split_ifs with h
    · have hcut : Measurable fun ω =>
          discCut lam (S.θ j) S j ⟨x, w, y, h.1, h.2, a, c⟩ ω := by
        unfold discCut
        dsimp only
        split_ifs with hk
        · have hy := L5a_sol lam (S.θ j) ⌊(S.n j : ℚ) * x⌋
            (⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋).toNat ⌊S.inUnit j * a⌋ ⌊S.inUnit j * c⌋
          have hs := L5a_arrows
            (⌊(S.n j : ℚ) * x⌋ + ((⌊(S.n j : ℚ) * w⌋ - ⌊(S.n j : ℚ) * x⌋).toNat : ℕ) + 1) {false}
            _ ((measurable_pi_apply (⟨_, hk.2⟩ : Fin _)).comp hy)
          have hr := L5a_arrows
            (⌊(S.n j : ℚ) * x⌋ + ((⌊(S.n j : ℚ) * w⌋ - ⌊(S.n j : ℚ) * x⌋).toNat : ℕ)) {true}
            _ ((measurable_pi_apply (⟨_, lt_of_le_of_lt (Nat.sub_le _ 1) hk.2⟩ : Fin _)).comp hy)
          refine Measurable.prodMk ?_ ?_
          · exact ((measurable_of_countable fun z : ℤ => (z : ℝ)).comp hs).div_const _
          · exact ((measurable_of_countable fun z : ℤ => (z : ℝ)).comp (hs.sub hr)).div_const _
        · exact measurable_const
      cases s
      · exact measurable_fst.comp hcut
      · exact measurable_snd.comp hcut
    · exact measurable_const

#print axioms L5a_holds

end ArwHyper
