/-
A visited site of a finite set ends with a sleeper with probability at least `s`.

The site `v` is first toppled only with two particles, and the others as usual. It is visited
exactly if it then holds one active particle, and if its next instruction is a sleep it ends with
a sleeper. That next instruction is above the counts of the run, so it is fresh.
-/
import Threshold.WeakRunMeas
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

open Weak

variable {d : ℕ}

/-- The next instruction at a site is a sleep with probability `s`. -/
private lemma stacksLaw_sleep {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (v : Site d) :
    (stacksLaw d lam).real {ξ | ξ v 0 = none} = sOf lam := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have h : MeasurePreserving (fun ξ : Site d → ℕ → Instr d => ξ v 0) (stacksLaw d lam)
      (instrLaw d lam) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => instrLaw d lam) 0).comp
      (measurePreserving_eval_infinitePi
        (fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam) v)
  have hs : MeasurableSet ({none} : Set (Instr d)) := MeasurableSpace.measurableSet_top
  have e : {ξ : Site d → ℕ → Instr d | ξ v 0 = none} = (fun ξ => ξ v 0) ⁻¹' {none} := rfl
  have h1 : instrLaw d lam {none} = ENNReal.ofReal (sOf lam) := by
    simp [instrLaw, sOf]
  rw [e, measureReal_def, h.measure_preimage hs.nullMeasurableSet, h1,
    ENNReal.toReal_ofReal]
  unfold sOf
  positivity

/-- A sleep at `v` after a legal stable run in which `v` holds one active particle. -/
private lemma append_sleep (hLA : LeastActionPiece) {K : Finset (Site d)} {ω : Env d}
    {v : Site d} (hv : v ∈ K) {l : List (Site d)} (hl : LegalFor (thr K {v}) ω l)
    (hs : StableFor (thr K {v}) ω l) (h1 : actives ((runList ω l).1 v) = 1)
    (hz : ω.2 v (l.count v) = none) : final (thr K ∅) ω v = none := by
  have e1 : (runList ω l).1 v = some 1 := by
    cases e : (runList ω l).1 v with
    | none => simp [e, actives] at h1
    | some k =>
      simp [e, actives] at h1
      rw [h1]
  have e2 : (runList ω (l ++ [v])).1 = Function.update (runList ω l).1 v none := by
    rw [state_append_one, hz]
    simp [useInstr, e1, sleepTry]
  have hlegal : LegalFor (thr K ∅) ω (l ++ [v]) := by
    refine (legalFor_append_one _ _ _ _).2
      ⟨legalFor_mono (thr_empty_le K {v}) hl, ?_⟩
    simp [thr, hv, h1]
  have hstable : StableFor (thr K ∅) ω (l ++ [v]) := by
    intro x
    rw [e2]
    rcases eq_or_ne x v with rfl | hx
    · simp [actives, thr, hv]
    · have e : thr K ∅ x = thr K {v} x := by simp [thr, hx]
      rw [Function.update_of_ne hx, e]
      exact hs x
  rw [(final_eq hLA (one_le_thr K ∅) hlegal hstable).1, e2, Function.update_self]

/-- Some legal and stable list with the counts `H` leaves one active particle at `v`. It is not
written with `stabList`, which is a choice. -/
private def heldAt (K : Finset (Site d)) (v : Site d) (H : Site d → ℕ) : Set (Env d) :=
  {ω | ∃ l : List (Site d), (∀ x, l.count x = H x) ∧ LegalFor (thr K {v}) ω l ∧
    StableFor (thr K {v}) ω l ∧ actives ((runList ω l).1 v) = 1}

private lemma measurableSet_heldAt (hM : MeasurePiece) (hd : 1 ≤ d) (K : Finset (Site d))
    (v : Site d) (H : Site d → ℕ) : MeasurableSet (heldAt K v H) := by
  have e : heldAt K v H
      = ⋃ l, {_ω : Env d | ∀ x, l.count x = H x} ∩ ({ω | LegalFor (thr K {v}) ω l}
          ∩ ({ω | StableFor (thr K {v}) ω l} ∩ {ω | actives ((runList ω l).1 v) = 1})) := by
    ext ω
    simp [heldAt]
  rw [e]
  exact MeasurableSet.iUnion fun l => (MeasurableSet.const _).inter
    ((meas_legal hM hd _ l).inter ((meas_stable hM hd _ l).inter
      (meas_run hM hd l v fun o => actives o = 1)))

/-- The event reads only the instructions below the counts. -/
private lemma heldAt_reads {K : Finset (Site d)} {v : Site d} {H : Site d → ℕ} {ω ω' : Env d}
    (h1 : ω.1 = ω'.1) (h2 : ∀ x j, j < H x → ω.2 x j = ω'.2 x j) (h : ω ∈ heldAt K v H) :
    ω' ∈ heldAt K v H := by
  obtain ⟨-, -, -, -, -, -, -, hread, -⟩ := WeakRunPiece_holds
  obtain ⟨l, hc, hl, hs, ha⟩ := h
  obtain ⟨hrun, hleg⟩ := hread d ω ω' l h1 fun x j hj => h2 x j (hc x ▸ hj)
  exact ⟨l, hc, hleg _ hl, fun x => by rw [hrun]; exact hs x, by rw [hrun]; exact ha⟩

theorem HoldPiece_holds : HoldPiece := by
  intro hM hLA hBS hG hF d lam ρ hd hlam hρ K v hv
  classical
  obtain ⟨-, hstab, hfin, -, -, hvis, -, -, -⟩ := WeakRunPiece_holds
  have := (hM d lam ρ hd hlam hρ).1
  set μ := law d lam ρ with hμ
  have hs0 : 0 ≤ sOf lam := by
    unfold sOf
    positivity
  -- the counts of a run which topples only in `K`
  let ext0 : (K → ℕ) → Site d → ℕ := fun h x => if hx : x ∈ K then h ⟨x, hx⟩ else 0
  let B : (K → ℕ) → Set (Env d) := fun h => heldAt K v (ext0 h)
  let S : (K → ℕ) → Set (Env d) := fun h => {ω | ω.2 v (ext0 h v) = none}
  have hBm : ∀ h, MeasurableSet (B h) := fun h => measurableSet_heldAt hM hd K v _
  have hSm : ∀ h, MeasurableSet (S h) := fun h => by
    have hm : Measurable fun ω : Env d => ω.2 v (ext0 h v) :=
      (measurable_pi_apply _).comp ((measurable_pi_apply v).comp measurable_snd)
    exact hm (MeasurableSpace.measurableSet_top (s := {none}))
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro h h' hne
    refine Set.disjoint_left.2 fun ω hω hω' => hne ?_
    obtain ⟨l, hc, hl, hs, -⟩ := hω
    obtain ⟨m, hc', hm, hms, -⟩ := hω'
    funext x
    have e := ((hfin hLA d _ ω (one_le_thr K {v}) l hl hs).2 x).symm.trans
      ((hfin hLA d _ ω (one_le_thr K {v}) m hm hms).2 x)
    rw [hc, hc'] at e
    simpa [ext0, x.2] using e
  -- a sleep on top of the run is independent of it
  have hfresh : ∀ h, μ (B h ∩ S h) = μ (B h) * ENNReal.ofReal (sOf lam) := by
    intro h
    have hA : MeasurableSet {ξ : Site d → ℕ → Instr d | ξ v 0 = none} := by
      have hm : Measurable fun ξ : Site d → ℕ → Instr d => ξ v 0 :=
        (measurable_pi_apply 0).comp (measurable_pi_apply v)
      exact hm (MeasurableSpace.measurableSet_top (s := {none}))
    have e := hF d lam ρ hd hlam hρ (ext0 h) (B h) _ (hBm h) hA fun ω ω' h1 h2 =>
      ⟨heldAt_reads h1 h2, heldAt_reads h1.symm fun x j hj => (h2 x j hj).symm⟩
    rw [stacksLaw_sleep hd hlam] at e
    have e' : μ.real (B h ∩ S h) = μ.real (B h) * sOf lam := e
    rw [← ofReal_measureReal (μ := μ) (s := B h ∩ S h), e',
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  have hcover : μ {ω | v ∈ visK K ω} ≤ μ (⋃ h, B h) := by
    refine measure_mono_ae ?_
    filter_upwards [hG d lam ρ hd hlam hρ] with ω hg hmem
    obtain ⟨hl, hs⟩ := hstab hBS d hd K {v} ω hg
    set m := stabList (thr K {v}) ω with hmdef
    have h1 : final (thr K {v}) ω v = some 1 := (hvis hLA hBS d hd K ω v hg hv).1 hmem
    refine Set.mem_iUnion.2 ⟨fun x => m.count x.1, m, fun x => ?_, hl, hs, ?_⟩
    · by_cases hx : x ∈ K
      · simp [ext0, hx]
      · simp only [ext0, hx, dite_false]
        refine List.count_eq_zero.2 fun hmm => hx ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hmm
        exact mem_of_legal_thr (hl k hk)
    · change actives (final (thr K {v}) ω v) = 1
      rw [h1]
      rfl
  have htarget : (⋃ h, B h ∩ S h) ⊆ {ω | v ∈ visK K ω ∧ final (thr K ∅) ω v = none} := by
    refine Set.iUnion_subset fun h ω hω => ?_
    obtain ⟨⟨l, hc, hl, hs, ha⟩, hz⟩ := hω
    have hz' : ω.2 v (l.count v) = none := by
      rw [hc v]
      exact hz
    refine ⟨?_, append_sleep hLA hv hl hs ha hz'⟩
    exact Finset.mem_filter.2
      ⟨hv, l, legalFor_mono (thr_empty_le K {v}) hl, by omega⟩
  have main : ENNReal.ofReal (sOf lam) * μ {ω | v ∈ visK K ω}
      ≤ μ {ω | v ∈ visK K ω ∧ final (thr K ∅) ω v = none} := by
    calc ENNReal.ofReal (sOf lam) * μ {ω | v ∈ visK K ω}
        ≤ ENNReal.ofReal (sOf lam) * μ (⋃ h, B h) := by gcongr
      _ = ∑' h, μ (B h ∩ S h) := by
          rw [measure_iUnion hdisj hBm, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun h => by rw [hfresh, mul_comm]
      _ = μ (⋃ h, B h ∩ S h) :=
          (measure_iUnion (hdisj.mono fun _ _ hh =>
            hh.mono Set.inter_subset_left Set.inter_subset_left)
            fun h => (hBm h).inter (hSm h)).symm
      _ ≤ _ := measure_mono htarget
  have := ENNReal.toReal_mono (measure_ne_top _ _) main
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs0] at this

end ArwThreshold
