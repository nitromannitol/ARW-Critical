/-
The probability of the first unused letter at the particle held back, and of its return from a
neighbour.
-/
import Threshold.ReleaseFresh

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ}

/-- The first unused letter at `v` is independent of the event that `v` is visited. -/
theorem release_first (hW : WeakRunPiece) (hM : MeasurePiece)
    (hLA : LeastActionPiece) (hBS : BoxStablePiece) (hGood : GoodPiece)
    (hFresh : FreshPiece) {lam ρ : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {K : Finset (Site d)} {v : Site d} (hv : v ∈ K) (i : Instr d) :
    Pr d lam ρ ({ω | v ∈ visK K ω} ∩ {ω | ω.2 v ((stabList (thr K {v}) ω).count v) = i})
      = Pr d lam ρ {ω | v ∈ visK K ω}
        * (Measure.infinitePi fun _ : ℕ => instrLaw d lam).real {a | a 0 = i} := by
  classical
  have := (hM d lam ρ hd hlam hρ).1
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set μ := law d lam ρ with hμ
  set ν := Measure.infinitePi fun _ : ℕ => instrLaw d lam with hν
  set th := thr K {v} with hth
  have hthr : ∀ x, 1 ≤ th x := hW.1 d K {v}
  have hgood : ∀ᵐ ω ∂μ, Good ω := hGood d lam ρ hd hlam hρ
  set V : Set (Env d) := {ω | v ∈ visK K ω} with hV
  have hcoord : ∀ i : Instr d, MeasurableSet {a : ℕ → Instr d | a 0 = i} :=
    fun i => (measurableSet_singleton i).preimage (measurable_pi_apply 0)
  have hVone : (V ∩ {ω | final th ω v = some 1} : Set (Env d)) =ᵐ[μ] V := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hgood] with ω hω
    exact ⟨fun h => h.1, fun h => ⟨h, (hW.2.2.2.2.2.1 hLA hBS d hd K ω v hω hv).1 h⟩⟩
  have h := release_fresh hW hM hLA hBS hGood hFresh hd hlam hρ hv v (some 1)
    {a | a v ∈ {b : ℕ → Instr d | b 0 = i}} ((hcoord i).preimage (measurable_pi_apply v))
  rw [release_stacksLaw_one lam hd hlam v _ (hcoord i)] at h
  have e : (V ∩ {ω | final th ω v = some 1}
        ∩ {ω | (fun x j => ω.2 x ((stabList th ω).count x + j))
            ∈ {a : Site d → ℕ → Instr d | a v ∈ {b : ℕ → Instr d | b 0 = i}}} : Set (Env d))
      =ᵐ[μ] (V ∩ {ω | ω.2 v ((stabList th ω).count v) = i} : Set (Env d)) :=
    hVone.inter (Filter.EventuallyEq.refl _ _)
  unfold Pr at h ⊢
  rw [measureReal_congr e, measureReal_congr hVone] at h
  exact h

/-- The probability that the particle at `v` jumps in the direction `p` and comes back. -/
theorem release_return (hStack : ReleaseStack) (hW : WeakRunPiece) (hWM : WeakMeasurablePiece)
    (hM : MeasurePiece) (hLA : LeastActionPiece) (hBS : BoxStablePiece) (hGood : GoodPiece)
    (hFresh : FreshPiece) {lam ρ : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {K : Finset (Site d)} {v : Site d} (hv : v ∈ K)
    (p : Fin d × Bool) (hp : nbr v p ∈ K) :
    Pr d lam ρ (releaseReturnSet K v p)
      = uOf lam / (2 * d) * (Pr d lam ρ {ω | v ∈ visK K ω} * (uOf lam / (2 * d))
        + Pr d lam ρ ({ω | v ∈ visK K ω} ∩ {ω | final (thr K {v}) ω (nbr v p) = none})
          * (1 / (2 * d) + (1 - 1 / (2 * d)) * (uOf lam / (2 * d)) - uOf lam / (2 * d))) := by
  classical
  have := (hM d lam ρ hd hlam hρ).1
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set μ := law d lam ρ with hμ
  set ν := Measure.infinitePi fun _ : ℕ => instrLaw d lam with hν
  set th := thr K {v} with hth
  have hthr : ∀ x, 1 ≤ th x := hW.1 d K {v}
  have hgood : ∀ᵐ ω ∂μ, Good ω := hGood d lam ρ hd hlam hρ
  set V : Set (Env d) := {ω | v ∈ visK K ω} with hV
  have hVm : MeasurableSet V := hWM.2.2.1 hM d hd K v
  have hfin : ∀ x o, MeasurableSet {ω : Env d | final th ω x = o} :=
    fun x o => hWM.1 hM hLA d hd th hthr x o
  have hcount : ∀ x, Measurable fun ω : Env d => (stabList th ω).count x :=
    fun x => hWM.2.1 hM hLA d hd th hthr x
  have hcoord : ∀ i : Instr d, MeasurableSet {a : ℕ → Instr d | a 0 = i} :=
    fun i => (measurableSet_singleton i).preimage (measurable_pi_apply 0)
  set r : ℝ := 1 / (2 * d) + (1 - 1 / (2 * d)) * (uOf lam / (2 * d)) with hr
  set w := nbr v p with hw
  set q : Fin d × Bool := (p.1, !p.2) with hq
  obtain ⟨hbm, -, hq1, hqr⟩ := hStack d lam hd hlam q
  obtain ⟨-, -, hp1, -⟩ := hStack d lam hd hlam p
  have hb0 : {a : ℕ → Instr d | releaseBack q (some 0) a} = {a | a 0 = some q} := by
    ext a
    simp [releaseBack]
  have hbm' : ∀ o ∈ ({some 0, none} : Finset (Option ℕ)),
      MeasurableSet {a : ℕ → Instr d | releaseBack q o a} := by
    intro o ho
    rcases Finset.mem_insert.1 ho with rfl | ho
    · rw [hb0]
      exact hcoord _
    · rw [Finset.mem_singleton.1 ho]
      exact hbm
  let A : Option ℕ → Set (Site d → ℕ → Instr d) := fun o =>
    {a | a v ∈ {b : ℕ → Instr d | b 0 = some p} ∧ a w ∈ {b | releaseBack q o b}}
  have hAm : ∀ o ∈ ({some 0, none} : Finset (Option ℕ)), MeasurableSet (A o) := fun o ho =>
    ((hcoord _).preimage (measurable_pi_apply v)).inter
      ((hbm' o ho).preimage (measurable_pi_apply w))
  let C : Option ℕ → Set (Env d) := fun o => V ∩ {ω | final th ω w = o}
    ∩ {ω | (fun x j => ω.2 x ((stabList th ω).count x + j)) ∈ A o}
  have hC : ∀ o ∈ ({some 0, none} : Finset (Option ℕ)), Pr d lam ρ (C o)
      = Pr d lam ρ (V ∩ {ω | final th ω w = o})
        * (uOf lam / (2 * d) * ν.real {a | releaseBack q o a}) := by
    intro o ho
    rw [show Pr d lam ρ (C o) = _ from
          release_fresh hW hM hLA hBS hGood hFresh hd hlam hρ hv w o (A o) (hAm o ho),
      release_stacksLaw_two lam hd hlam (release_nbr_ne v p) _ _ (hcoord _) (hbm' o ho), hp1]
  have hCm : ∀ o ∈ ({some 0, none} : Finset (Option ℕ)), MeasurableSet (C o) := by
    intro o ho
    refine (hVm.inter (hfin w o)).inter ?_
    have e : {ω : Env d | (fun x j => ω.2 x ((stabList th ω).count x + j)) ∈ A o}
        = ⋃ n : ℕ, ⋃ m : ℕ, {ω | (stabList th ω).count v = n} ∩
          {ω | (stabList th ω).count w = m} ∩ {ω | ω.2 v (n + 0) = some p} ∩
          {ω | (fun j => ω.2 w (m + j)) ∈ {b | releaseBack q o b}} := by
      ext ω
      simp [A, and_assoc]
    rw [e]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m =>
      (((hcount v (measurableSet_singleton n)).inter
        (hcount w (measurableSet_singleton m))).inter ?_).inter ?_
    · exact (measurableSet_singleton (some p)).preimage
        ((measurable_pi_apply (n + 0)).comp ((measurable_pi_apply v).comp measurable_snd))
    · exact (hbm' o ho).preimage (Measurable.of_eval fun j =>
        (measurable_pi_apply (m + j)).comp ((measurable_pi_apply w).comp measurable_snd))
  have hsplit : releaseReturnSet K v p = C (some 0) ∪ C none := by
    ext ω
    simp only [releaseReturnSet, C, A, V, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      releaseBack, add_zero, ← hth, ← hw, ← hq]
    constructor
    · rintro ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
      · exact Or.inl ⟨⟨h1, h3⟩, h2, Or.inl ⟨trivial, h4⟩⟩
      · exact Or.inr ⟨⟨h1, h3⟩, h2, Or.inr ⟨trivial, h4⟩⟩
    · rintro (⟨⟨h1, h3⟩, h2, ⟨-, h4⟩ | ⟨h5, -⟩⟩ | ⟨⟨h1, h3⟩, h2, ⟨h5, -⟩ | ⟨-, h4⟩⟩)
      · exact ⟨h1, h2, Or.inl ⟨h3, h4⟩⟩
      · exact absurd h5 (by simp)
      · exact absurd h5 (by simp)
      · exact ⟨h1, h2, Or.inr ⟨h3, h4⟩⟩
  have hsum : Pr d lam ρ V = Pr d lam ρ (V ∩ {ω | final th ω w = some 0})
      + Pr d lam ρ (V ∩ {ω | final th ω w = none}) := by
    have e : V =ᵐ[μ] ((V ∩ {ω | final th ω w = some 0}) ∪ (V ∩ {ω | final th ω w = none})
        : Set (Env d)) := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [hgood] with ω hω
      refine ⟨fun h => ?_, fun h => h.elim (·.1) (·.1)⟩
      have hs := (hW.2.1 hBS d hd K {v} ω hω).2 w
      have hw1 : thr K {v} w = 1 := by
        simp only [thr, Finset.mem_singleton]
        rw [ite_eq_left hp, ite_eq_right (release_nbr_ne v p)]
      rw [hw1] at hs
      have h0 : actives (final th ω w) = 0 := by
        have : actives (final th ω w) < 1 := by exact_mod_cast hs
        omega
      rcases hf : final th ω w with _ | n
      · exact Or.inr ⟨h, hf⟩
      · rw [hf] at h0
        refine Or.inl ⟨h, ?_⟩
        show final th ω w = some 0
        rw [hf]
        exact congrArg some h0
    unfold Pr
    rw [measureReal_congr e]
    refine measureReal_union ?_ (hVm.inter (hfin w none))
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    exact Option.some_ne_none 0 (h1.2.symm.trans h2.2)
  have hU : Pr d lam ρ (releaseReturnSet K v p)
      = Pr d lam ρ (C (some 0)) + Pr d lam ρ (C none) := by
    rw [hsplit]
    refine measureReal_union ?_ (hCm none (by simp))
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    exact Option.some_ne_none 0 (h1.1.2.symm.trans h2.1.2)
  rw [hU, hC _ (by simp), hC _ (by simp), hb0, hq1, hqr, hsum, ← hr]
  ring

end ArwThreshold
