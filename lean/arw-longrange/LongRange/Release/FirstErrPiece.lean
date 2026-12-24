import LongRange.Release.FirstErrRows
import LongRange.Release.SubPiece

/-!
**The first release from a root** (lines 207-209): it misses exactly the mean change of the
probability of a sleeper between the network and the network with the truncated release.

The step from one root is the mean, with `v` held, of a function of the other coordinates, by the
interpolation row. What is left is the event that `v` is never reached, where a sleeper at `v` is
there with probability `r` independently of the rest.
-/

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release
namespace ErrRows

open StepOne

variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

lemma freeObs_harmonic {N : Data V} (hN : Admissible N) (r : ℝ) (v : V) :
    HarmonicAt N (two {v}) Finset.univ (freeObs N r v) := by
  intro ζ i _ ha
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  set vis := visAt N (fun _ => 1) v with hvis
  have hV : HarmonicAt N (fun _ => 1) (Finset.univ.erase v) vis :=
    (StabSpecAt_holds V N hN _ hθ _ _).1
  by_cases h0 : actives (ζ v) = 0
  · have hiv : i ≠ v := by
      intro e
      rw [e, two_self] at ha
      omega
    rw [two_ne hiv] at ha
    set c : ℝ := (if ζ v = none then 1 else 0) - r with hc
    have h1 : ArwMonotonicity.topple N i (freeObs N r v) ζ =
        ArwMonotonicity.topple N i (fun ξ => c + (-c) * vis ξ) ζ := by
      refine topple_move_congr i fun m => ?_
      by_cases hm : m = some (some v)
      · have e : vis (move i m ζ) = 1 := by
          rw [hm]
          exact visAt_of_active StabMassAt_holds hN (active_jump ζ i v)
        simp only [freeObs, ← hvis, e]
        ring
      · have e : move i m ζ v = ζ v := isSome_move hiv hm
        simp only [freeObs, ← hvis, e, h0, ite_true, ← hc]
        ring
    rw [h1, topple_add, topple_const, topple_smul,
      hV ζ i (Finset.mem_erase.2 ⟨hiv, Finset.mem_univ i⟩) ha]
    simp only [freeObs, ← hvis, h0, ite_true, ← hc]
    ring
  · have hpos : ∀ m : Move V, actives (move i m ζ v) ≠ 0 := by
      intro m
      by_cases hiv : i = v
      · rw [hiv, two_self] at ha
        rw [hiv]
        exact (active_of_two ha m).ne'
      · by_cases hm : m = some (some v)
        · rw [hm]
          exact (active_jump ζ i v).ne'
        · rw [isSome_move hiv hm]
          exact h0
    have h1 : ArwMonotonicity.topple N i (freeObs N r v) ζ =
        ArwMonotonicity.topple N i (fun _ => (0 : ℝ)) ζ :=
      topple_move_congr i fun m => by simp [freeObs, hpos m]
    rw [h1, topple_const]
    simp [freeObs, h0]

/-- Over the initial pattern the centred sleeper at a site never reached has mean zero. -/
lemma sum_freeObs {N : Data V} (hN : Admissible N) (r : ℝ) (β : V → ℕ) (v : V) :
    ∑ a : V → Bool, patWeight r a * freeObs N r v (initConf β a) = 0 := by
  by_cases hβ : β v = 0
  swap
  · refine Finset.sum_eq_zero fun a _ => ?_
    have : actives (initConf β a v) ≠ 0 := by
      simp only [initConf, hβ, ite_false]
      change β v + _ ≠ 0
      omega
    simp [freeObs, this]
  obtain ⟨flip, hflip⟩ : ∃ flip : (V → Bool) → (V → Bool),
      flip = fun a => Function.update a v (!a v) := ⟨_, rfl⟩
  have hinv : Function.Involutive flip := fun a => by
    funext u
    rcases eq_or_ne u v with rfl | hu
    · simp [hflip]
    · simp [hflip, Function.update_of_ne hu]
  have hat : ∀ b : V → Bool, initConf β b v = if b v then none else some 0 := fun b => by
    simp [initConf, hβ]
  have hwake : ∀ b : V → Bool,
      wakeAt v (initConf β b) = initConf β (Function.update b v false) := by
    intro b
    funext u
    rcases eq_or_ne u v with rfl | hu
    · unfold wakeAt
      rw [hat, hat, Function.update_self]
      cases h : b u <;> simp [hat, h]
    · have e : initConf β (Function.update b v false) u = initConf β b u := by
        simp [initConf, Function.update_of_ne hu]
      rw [e]
      unfold wakeAt
      split_ifs
      · exact Function.update_of_ne hu _ _
      · rfl
  have hw : ∀ b : V → Bool, patWeight r b = (if b v then r else 1 - r) *
      ∏ x ∈ Finset.univ.erase v, (if b x then r else 1 - r) := fun b =>
    (Finset.mul_prod_erase Finset.univ (fun x => if b x then r else 1 - r)
      (Finset.mem_univ v)).symm
  obtain ⟨F, hF⟩ : ∃ F : (V → Bool) → ℝ,
      F = fun a => patWeight r a * freeObs N r v (initConf β a) := ⟨_, rfl⟩
  have hpair : ∀ a, F a + F (flip a) = 0 := by
    intro a
    have hfv : flip a v = !a v := by simp [hflip]
    have hv : visAt N (fun _ => 1) v (initConf β (flip a)) =
        visAt N (fun _ => 1) v (initConf β a) := by
      rw [← visAt_wake hN v (initConf β (flip a)), ← visAt_wake hN v (initConf β a), hwake,
        hwake]
      simp [hflip]
    have hprod : ∏ x ∈ Finset.univ.erase v, (if flip a x then r else 1 - r) =
        ∏ x ∈ Finset.univ.erase v, (if a x then r else 1 - r) :=
      Finset.prod_congr rfl fun x hx => by
        simp only [hflip, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    simp only [hF, freeObs, hv, hw a, hw (flip a), hprod, hat, hfv]
    cases a v <;> simp [actives] <;> ring
  have h := Equiv.sum_comp (hinv.toPerm flip) F
  change ∑ a, F (flip a) = ∑ a, F a at h
  have h2 : ∑ a, (F a + F (flip a)) = 0 := Finset.sum_eq_zero fun a _ => hpair a
  rw [Finset.sum_add_distrib, h] at h2
  have h3 : ∑ a, F a = 0 := by linarith
  simpa only [hF] using h3

end ErrRows

open StepOne ErrRows in
theorem FirstErrPiece_holds : FirstErrPiece := by
  intro hI lam hlam D V _ _ P p r β hNet hp hp1 hr v
  obtain ⟨hP0, hP1, hsym, hN⟩ := hNet
  have hNet : Net P p lam := ⟨hP0, hP1, hsym, hN⟩
  set N := StepOne.chain P p lam with hNdef
  have hθ : ∀ i : V, 1 ≤ (fun _ : V => 1) i := fun _ => le_rfl
  have h2 := two_pos ({v} : Finset V)
  obtain ⟨f, hf⟩ : ∃ f, f = phiOne P (sOf lam) p r D ∅ ∅ {v} v := ⟨_, rfl⟩
  have hff : ∀ x, f x = sOf lam + (1 - sOf lam) * p * relVal P (sOf lam) p D v x - r :=
    fun x => by rw [hf]; exact phiOne_root P _ p r D hP1 v x
  have hfree : ∀ x b, f (Function.update x v b) = f x := fun x b => by
    rw [hff, hff]
    simp [relVal]
  have hstep : ∑ τ' : Term V, step P (sOf lam) p r D (∅, ∅, {v}) τ' * dval N r β τ' =
      relMean N r β ∅ v f := by
    rw [hNdef, hI V P p lam r β hNet hp hp1 hlam hr ∅ v (Finset.notMem_empty v) f hfree]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    have e : step P (sOf lam) p r D (∅, ∅, {v}) τ' = put r ∅ v f τ' := by
      unfold step
      rw [ite_eq_right (Finset.singleton_ne_empty v)]
      simp [stepOne, hf]
    rw [e]
  have hkept : kept N r β (∅, ∅, {v}) = 0 := by simp [kept]
  have hD : dval N r β (∅, ∅, {v}) =
      ∑ a : V → Bool, patWeight r a * (asleep N v (initConf β a) - r) := by
    have ha : asleep N v = stabAt N (fun _ => 1) Finset.univ (asleepAt v) := by
      unfold asleep
      congr 1
      funext ζ
      simp [asleepAt, Option.isNone_iff_eq_none]
    rw [ha]
    exact SubPiece_holds V N hN r β v
  have hG : freeObs N r v = stabAt N (two {v}) Finset.univ (freeObs N r v) :=
    StabUniqueAt_holds V N hN _ h2 _ _ _ (freeObs_harmonic hN r v) fun _ _ => rfl
  have hmain : ∀ η : Conf V, hatAsleep P p lam D v η - r -
      stabAt N (two {v}) Finset.univ
        (fun ζ => if actives (ζ v) = 1 then f (coordOf ∅ ζ) else 0) η = freeObs N r v η := by
    intro η
    obtain ⟨H, hH⟩ : ∃ H : Conf V → ℝ, H = fun ζ => if actives (ζ v) = 1 then
        sOf lam + (1 - sOf lam) * p * relVal P (sOf lam) p D v (bitsHeld ∅ ζ)
        else if (ζ v).isNone then 1 else 0 := ⟨_, rfl⟩
    have hhat : hatAsleep P p lam D v η = stabAt N (two {v}) Finset.univ H η := by
      rw [hH]
      rfl
    obtain ⟨g, hg⟩ : ∃ g : Conf V → ℝ,
        g = fun ζ => if actives (ζ v) = 1 then f (coordOf ∅ ζ) else 0 := ⟨_, rfl⟩
    have e : stabAt N (two {v}) Finset.univ (freeObs N r v) =
        stabAt N (two {v}) Finset.univ
          (fun ζ => 1 * H ζ + (-1) * (1 * g ζ + r * (fun _ => (1 : ℝ)) ζ)) := by
      refine stabAt_congr_stable StabSpecAt_holds StabUniqueAt_holds hN h2 fun ζ hζ => ?_
      have hlt : actives (ζ v) < 2 := by simpa [two_self] using hζ v (Finset.mem_univ v)
      have hbits : coordOf ∅ ζ = bitsHeld ∅ ζ := by
        funext i
        cases h : ζ i <;> simp [coordOf, bitsHeld, h]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
      · have h0 : actives (ζ v) = 0 := by omega
        have hst := stableAt_one_of_held hζ h0
        have hv : visAt N (fun _ => 1) v ζ = 0 := by
          have hst' : StableAt (fun _ => 1) (Finset.univ.erase v) ζ :=
            fun i _ => hst i (Finset.mem_univ i)
          unfold visAt
          rw [(StabSpecAt_holds V N hN _ hθ _ _).2 ζ hst']
          simp [h0]
        simp [freeObs, hH, hg, h0, hv, Option.isNone_iff_eq_none]
        ring
      · simp only [freeObs, hH, hg, h, one_ne_zero, ite_true, ite_false, hff, hbits]
        ring
    rw [hhat, ← hg, congrFun hG η, e,
      stabAt_lin StabSpecAt_holds StabUniqueAt_holds hN h2,
      stabAt_lin StabSpecAt_holds StabUniqueAt_holds hN h2, stabAt_const_one hN h2]
    ring
  unfold err
  rw [← hNdef, hD, hkept, sub_zero, hstep]
  unfold relMean pmean
  simp only [insert_empty_eq]
  calc _ = ∑ a : V → Bool, (patWeight r a * (asleep N v (initConf β a) -
          hatAsleep P p lam D v (initConf β a)) +
        patWeight r a * freeObs N r v (initConf β a)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hmain]
        ring
    _ = _ := by rw [Finset.sum_add_distrib, sum_freeObs hN, add_zero]

end Release
end StageB
end ArwLongrange
