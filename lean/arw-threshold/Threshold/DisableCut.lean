/-
`DisablePiece` from four statements, which are proved in other files.
-/
import Threshold.WeakRun
import Threshold.Shared

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

/-! ## The statements -/

/-- One neighbour `w` of `v` is switched from "sleeps kept" to "sleeps deleted". Here `η` has the
sleeps deleted on `W`, `ξ` also at `w`, and `ξ0` is `ξ` without a sleeper at `w` at the start.

If `w` ends empty in the run of `η` which topples `v` only with two particles, then the same run
is available in `ξ`, and either `w` ends with a particle in the run which holds both `v` and `w`,
and the letter of `ω` after the jumps used there is a jump, or `w` had no sleeper at the start.

If `w` ends without a particle in the run of `ξ0` which holds `v` and `w`, then the sleeper at `w`
makes no difference. -/
def DisableStep : Prop :=
  LeastActionPiece → BoxStablePiece → TransferPiece →
    ∀ (d : ℕ), 1 ≤ d → ∀ (K : Finset (Site d)) (v : Site d), v ∈ K →
    ∀ (W : Finset (Site d)) (w : Site d), w ∈ nbrsK K v → w ∉ W → ∀ ω : Env d, Good ω →
      (final (thr K {v}) (noSleep W ω) w = some 0 →
        (v ∈ visK K (noSleep W ω) → v ∈ visK K (noSleep (insert w W) ω)) ∧
        final (thr K {v}) (noSleep (insert w W) ω) = final (thr K {v}) (noSleep W ω) ∧
        (final (thr K {v, w}) (noSleep (insert w W) ω) w = some 1 →
          afterJump ω w ((stabList (thr K {v, w}) (noSleep (insert w W) ω)).count w) ≠ none) ∧
        (final (thr K {v, w}) (noSleep (insert w W) ω) w ≠ some 1 → ω.1 w = false)) ∧
      (final (thr K {v, w}) (noSleep (insert w W) (Function.update ω.1 w false, ω.2)) w
          ≠ some 1 →
        (v ∈ visK K (noSleep (insert w W) (Function.update ω.1 w false, ω.2)) →
          v ∈ visK K (noSleep (insert w W) ω)) ∧
        (∀ x, x ≠ w → final (thr K {v}) (noSleep (insert w W) ω) x
          = final (thr K {v}) (noSleep (insert w W) (Function.update ω.1 w false, ω.2)) x) ∧
        final (thr K {v, w}) (noSleep (insert w W) ω) w ≠ some 1)

/-- An event which does not read the initial bit at `x` is independent of it. -/
def DisableBit : Prop :=
  ∀ (d : ℕ) (lam ρ : ℝ), 1 ≤ d → 0 < lam → ρ ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (x : Site d) (E : Set (Env d)), MeasurableSet E →
      (∀ (ω : Env d) b, (Function.update ω.1 x b, ω.2) ∈ E ↔ ω ∈ E) →
      Pr d lam ρ (E ∩ {ω | ω.1 x = false}) = (1 - ρ) * Pr d lam ρ E

/-! ## `DisablePiece` from them -/

theorem DisablePiece_of_parts (hStep : DisableStep) (hBit : DisableBit)
    (hWM : WeakMeasurablePiece) (hNS : NoSleepMeasurable) : DisablePiece := by
  classical
  intro hM hLA hBS hGood hGap hT d lam ρ hd hlam hρ K v hv W hW
  have hs0 : 0 ≤ sOf lam := div_nonneg hlam.le (by linarith)
  have hs1 : sOf lam ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hu0 : 0 ≤ uOf lam := sub_nonneg.2 hs1
  have hρ' : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.trans hρ.1, hρ.2⟩
  have hρu : 1 - ρ ≤ uOf lam := by
    unfold uOf
    linarith [hρ.1]
  have := (hM d lam ρ hd hlam hρ').1
  have hthr : ∀ (H : Finset (Site d)) x, 1 ≤ thr K H x := by
    intro H x
    unfold thr
    split_ifs <;> simp
  have hfin : ∀ (H : Finset (Site d)) x o, MeasurableSet {ω : Env d | final (thr K H) ω x = o} :=
    fun H x o => hWM.1 hM hLA d hd _ (hthr H) x o
  have hvis : MeasurableSet {ω : Env d | v ∈ visK K ω} := hWM.2.2.1 hM d hd K v
  -- the event with the sleeps deleted on `W'` and the sites of `S` empty
  let F : Finset (Site d) → Set (Env d) := fun S =>
    {ξ | v ∈ visK K ξ ∧ ∀ x ∈ S, final (thr K {v}) ξ x = some 0}
  let E : Finset (Site d) → Finset (Site d) → Set (Env d) := fun W' S =>
    {ω | noSleep W' ω ∈ F S}
  have hF : ∀ S, MeasurableSet (F S) := by
    intro S
    have h : F S = {ξ | v ∈ visK K ξ} ∩ ⋂ x ∈ S, {ξ | final (thr K {v}) ξ x = some 0} := by
      ext ξ
      simp [F]
    rw [h]
    exact hvis.inter (S.measurableSet_biInter fun x _ => hfin _ x _)
  have step : ∀ (W' S : Finset (Site d)) (w : Site d), w ∈ nbrsK K v → w ∉ W' → w ∉ S →
      Pr d lam ρ (E W' (insert w S)) ≤ uOf lam * Pr d lam ρ (E (insert w W') S) := by
    intro W' S w hw hwW hwS
    set W'' := insert w W' with hW''
    set A : Set (Env d) := {ξ | final (thr K {v, w}) ξ w = some 1} with hAdef
    have hA : MeasurableSet A := hfin _ w _
    set upd : Env d → Env d := fun ω => (Function.update ω.1 w false, ω.2) with hupd
    have hupdm : Measurable upd :=
      (measurable_update'.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
    have hns : Measurable (noSleep W'' : Env d → Env d) := (hNS d).2 W''
    set c : Env d → ℕ := fun ξ => (stabList (thr K {v, w}) ξ).count w with hc
    have hcm : Measurable c := hWM.2.1 hM hLA d hd _ (hthr _) w
    set X : Set (Env d) :=
      {ω | noSleep W'' ω ∈ F S ∩ A ∧ afterJump ω w (c (noSleep W'' ω)) ≠ none} with hX
    set Y : Set (Env d) := {ω | noSleep W'' (upd ω) ∈ F S \ A} with hY
    have hXm : Pr d lam ρ X = uOf lam * Pr d lam ρ {ω | noSleep W'' ω ∈ F S ∩ A} :=
      hGap d lam ρ hd hlam hρ' W'' w (Finset.mem_insert_self _ _) (F S ∩ A) c
        ((hF S).inter hA) hcm
    have hYm : MeasurableSet Y := (hns.comp hupdm) ((hF S).diff hA)
    have hbit : Pr d lam ρ (Y ∩ {ω | ω.1 w = false}) = (1 - ρ) * Pr d lam ρ Y := by
      refine hBit d lam ρ hd hlam hρ' w Y hYm fun ω b => ?_
      simp only [hY, hupd, Set.mem_ofPred_eq, Function.update_idem]
    have hcover : ∀ᵐ ω ∂law d lam ρ,
        ω ∈ E W' (insert w S) → ω ∈ X ∪ (Y ∩ {ω | ω.1 w = false}) := by
      filter_upwards [hGood d lam ρ hd hlam hρ'] with ω hω hE
      obtain ⟨hvη, hS⟩ := hE
      have hw0 := hS w (Finset.mem_insert_self _ _)
      obtain ⟨h1, h2, h3, h4⟩ :=
        (hStep hLA hBS hT d hd K v hv W' w hw hwW ω hω).1 hw0
      have hξ : noSleep W'' ω ∈ F S := by
        refine ⟨h1 hvη, fun x hx => ?_⟩
        rw [h2]
        exact hS x (Finset.mem_insert_of_mem hx)
      by_cases hAω : noSleep W'' ω ∈ A
      · exact Or.inl ⟨⟨hξ, hAω⟩, h3 hAω⟩
      · have hb : ω.1 w = false := h4 hAω
        have hu : upd ω = ω := by
          simp only [hupd, ← hb, Function.update_eq_self]
        refine Or.inr ⟨?_, hb⟩
        show noSleep W'' (upd ω) ∈ F S \ A
        rw [hu]
        exact ⟨hξ, hAω⟩
    have hYsub : ∀ᵐ ω ∂law d lam ρ, ω ∈ Y → ω ∈ {ω | noSleep W'' ω ∈ F S \ A} := by
      filter_upwards [hGood d lam ρ hd hlam hρ'] with ω hω hYω
      obtain ⟨⟨hv0, hS0⟩, hA0⟩ := hYω
      obtain ⟨h1, h2, h3⟩ :=
        (hStep hLA hBS hT d hd K v hv W' w hw hwW ω hω).2 hA0
      refine ⟨⟨h1 hv0, fun x hx => ?_⟩, h3⟩
      rw [h2 x (ne_of_mem_of_not_mem hx hwS)]
      exact hS0 x hx
    have hmono : ∀ s t : Set (Env d), (∀ᵐ ω ∂law d lam ρ, ω ∈ s → ω ∈ t) →
        Pr d lam ρ s ≤ Pr d lam ρ t := fun s t h =>
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
    have hsplit : Pr d lam ρ {ω | noSleep W'' ω ∈ F S ∩ A}
        + Pr d lam ρ {ω | noSleep W'' ω ∈ F S \ A} = Pr d lam ρ (E W'' S) :=
      measureReal_inter_add_sdiff (s := noSleep W'' ⁻¹' F S) (hns hA)
    calc Pr d lam ρ (E W' (insert w S))
        ≤ Pr d lam ρ (X ∪ (Y ∩ {ω | ω.1 w = false})) := hmono _ _ hcover
      _ ≤ Pr d lam ρ X + Pr d lam ρ (Y ∩ {ω | ω.1 w = false}) := measureReal_union_le _ _
      _ = uOf lam * Pr d lam ρ {ω | noSleep W'' ω ∈ F S ∩ A} + (1 - ρ) * Pr d lam ρ Y := by
          rw [hXm, hbit]
      _ ≤ uOf lam * Pr d lam ρ {ω | noSleep W'' ω ∈ F S ∩ A}
          + uOf lam * Pr d lam ρ {ω | noSleep W'' ω ∈ F S \ A} :=
          add_le_add le_rfl (mul_le_mul hρu (hmono _ _ hYsub) measureReal_nonneg hu0)
      _ = uOf lam * Pr d lam ρ (E W'' S) := by rw [← mul_add, hsplit]
  have induct : ∀ (S W' : Finset (Site d)), S ⊆ nbrsK K v → Disjoint S W' →
      Pr d lam ρ (E W' S) ≤ uOf lam ^ S.card * Pr d lam ρ (E (W' ∪ S) ∅) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert w S hwS ih =>
      intro W' hsub hdis
      rw [Finset.insert_subset_iff] at hsub
      rw [Finset.disjoint_insert_left] at hdis
      have h1 := step W' S w hsub.1 hdis.1 hwS
      have h2 := ih (insert w W') hsub.2 (Finset.disjoint_insert_right.2 ⟨hwS, hdis.2⟩)
      rw [Finset.insert_union, ← Finset.union_insert] at h2
      rw [Finset.card_insert_of_notMem hwS, pow_succ', mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hu0)
  have h0 : ∀ ω : Env d, noSleep ∅ ω = ω := fun ω => by simp [noSleep]
  have h := induct W ∅ hW (Finset.disjoint_empty_right _)
  have hl : E ∅ W = {ω | v ∈ visK K ω ∧ ∀ w ∈ W, final (thr K {v}) ω w = some 0} := by
    ext ω
    simp [E, F, h0]
  have hr : E (∅ ∪ W) ∅ = {ω | v ∈ visK K (noSleep W ω)} := by
    ext ω
    simp [E, F]
  rwa [hl, hr] at h

end ArwThreshold
