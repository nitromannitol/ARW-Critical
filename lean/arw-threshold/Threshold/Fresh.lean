/-
The instructions above fixed heights are fresh: they have the law of the stacks and are independent
of every event which reads only the instructions below those heights.

The lemmas `map_uncurry_stacksLaw`, `iIndepFun_entries`, `shiftIns_preserving` and `fresh_indep`
are adapted from `lean/arw-point-source/ArwPoint/FillShift.lean` of ARW-Critical (Apache 2.0).
-/
import Threshold.Pieces
import ArwDensity.StackProb
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ} {lam : ℝ}

/-- The instructions from the heights `u` on. -/
private def shiftIns (u : Site d → ℕ) (ins : Site d → ℕ → Instr d) : Site d → ℕ → Instr d :=
  fun y k => ins y (u y + k)

private lemma isProbabilityMeasure_stacksLaw [NeZero d] (hlam : 0 < lam) :
    IsProbabilityMeasure (stacksLaw d lam) := by
  have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
  unfold stacksLaw
  infer_instance

private lemma map_uncurry_stacksLaw [NeZero d] (hlam : 0 < lam) :
    (stacksLaw d lam).map (fun ins (p : Site d × ℕ) => ins p.1 p.2)
      = Measure.infinitePi fun _ : Site d × ℕ => instrLaw d lam := by
  have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
  exact Measure.infinitePi_map_curry_symm fun (_ : Site d) (_ : ℕ) => instrLaw d lam

private lemma iIndepFun_entries [NeZero d] (hlam : 0 < lam) :
    iIndepFun (fun (p : Site d × ℕ) (ins : Site d → ℕ → Instr d) => ins p.1 p.2)
      (stacksLaw d lam) := by
  have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
  have := isProbabilityMeasure_stacksLaw (d := d) hlam
  have hm : ∀ p : Site d × ℕ, Measurable fun ins : Site d → ℕ → Instr d => ins p.1 p.2 :=
    fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have law : ∀ p : Site d × ℕ,
      (stacksLaw d lam).map (fun ins => ins p.1 p.2) = instrLaw d lam := by
    intro p
    have e : (fun ins : Site d → ℕ → Instr d => ins p.1 p.2)
        = (fun f : Site d × ℕ → Instr d => f p) ∘ fun ins p => ins p.1 p.2 := rfl
    rw [e, ← Measure.map_map (measurable_pi_apply p) (Measurable.of_eval hm),
      map_uncurry_stacksLaw hlam, Measure.infinitePi_map_eval]
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map hm).2 ?_
  rw [map_uncurry_stacksLaw hlam]
  exact congrArg _ (funext fun p => (law p).symm)

/-- Removing a fixed number of instructions at every site does not change their law. -/
private lemma shiftIns_preserving [NeZero d] (hlam : 0 < lam) (u : Site d → ℕ) :
    MeasurePreserving (shiftIns u) (stacksLaw d lam) (stacksLaw d lam) := by
  have := isProbabilityMeasure_stacksLaw (d := d) hlam
  have hT : Measurable (shiftIns u) := Measurable.of_eval fun y => Measurable.of_eval fun k =>
    (measurable_pi_apply (u y + k)).comp (measurable_pi_apply y)
  refine ⟨hT, ?_⟩
  set g : Site d × ℕ → Site d × ℕ := fun p => (p.1, u p.1 + p.2) with hg
  have ginj : Function.Injective g := by
    rintro ⟨y, k⟩ ⟨z, j⟩ e
    simp only [hg, Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    exact Prod.ext rfl (by simpa using e)
  have ind := iIndepFun_entries (d := d) hlam
  have hm : ∀ p : Site d × ℕ, Measurable fun ins : Site d → ℕ → Instr d => ins p.1 p.2 :=
    fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have h1 := (ind.precomp ginj).map_fun_eq_infinitePi_map fun p => hm (g p)
  have h2 := ind.map_fun_eq_infinitePi_map hm
  refine (MeasurableEquiv.curry (Site d) ℕ (Instr d)).symm.map_measurableEquiv_injective ?_
  change ((stacksLaw d lam).map (shiftIns u)).map
      (fun (ins : Site d → ℕ → Instr d) (p : Site d × ℕ) => ins p.1 p.2)
    = (stacksLaw d lam).map
      (fun (ins : Site d → ℕ → Instr d) (p : Site d × ℕ) => ins p.1 p.2)
  rw [Measure.map_map (Measurable.of_eval hm) hT]
  change (stacksLaw d lam).map
    (fun (ins : Site d → ℕ → Instr d) (p : Site d × ℕ) => ins (g p).1 (g p).2) = _
  rw [h1, h2]
  refine congrArg _ (funext fun p => ?_)
  have law : ∀ q : Site d × ℕ,
      (stacksLaw d lam).map (fun ins => ins q.1 q.2) = instrLaw d lam := by
    intro q
    have e : (fun ins : Site d → ℕ → Instr d => ins q.1 q.2)
        = (fun f : Site d × ℕ → Instr d => f q) ∘ fun ins p => ins p.1 p.2 := rfl
    have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
    rw [e, ← Measure.map_map (measurable_pi_apply q) (Measurable.of_eval hm),
      map_uncurry_stacksLaw hlam, Measure.infinitePi_map_eval]
  rw [law, law]

/-- An event which reads only the instructions below `u` is independent of the instructions from
`u` on. -/
private lemma fresh_indep [NeZero d] (hlam : 0 < lam) (u : Site d → ℕ)
    (A B : Set (Site d → ℕ → Instr d)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hloc : ∀ ins ins', (∀ y k, k < u y → ins y k = ins' y k) → ins ∈ A → ins' ∈ A) :
    stacksLaw d lam (A ∩ shiftIns u ⁻¹' B)
      = stacksLaw d lam A * stacksLaw d lam (shiftIns u ⁻¹' B) := by
  set m : Site d × ℕ → MeasurableSpace (Site d → ℕ → Instr d) := fun p =>
    MeasurableSpace.comap (fun ins => ins p.1 p.2) inferInstance with hm
  have hle : ∀ p, m p ≤ MeasurableSpace.pi := fun p =>
    Measurable.comap_le (show Measurable fun ins : Site d → ℕ → Instr d => ins p.1 p.2 from
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  have hind : iIndep m (stacksLaw d lam) :=
    (iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_entries hlam)
  set S : Set (Site d × ℕ) := {p | p.2 < u p.1} with hS
  have key := indep_iSup_of_disjoint hle hind (disjoint_compl_right (a := S))
  have entry : ∀ (T : Set (Site d × ℕ)) (p : Site d × ℕ), p ∈ T →
      Measurable[⨆ q ∈ T, m q] fun ins : Site d → ℕ → Instr d => ins p.1 p.2 := fun T p hp =>
    Measurable.of_comap_le (le_iSup₂ (f := fun q (_ : q ∈ T) => m q) p hp)
  set e : (Site d → ℕ → Instr d) → Site d → ℕ → Instr d :=
    fun ins y k => if k < u y then ins y k else none with he
  have hem : Measurable[⨆ q ∈ S, m q] e := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ S, m q) _ _ fun y =>
      @Measurable.of_eval _ _ _ (⨆ q ∈ S, m q) _ _ fun k => ?_
    by_cases hk : k < u y
    · have : (fun ins => e ins y k) = fun ins => ins y k := funext fun _ => ite_eq_left hk
      rw [this]
      exact entry S (y, k) hk
    · have : (fun ins => e ins y k) = fun _ => none := funext fun _ => ite_eq_right hk
      rw [this]
      exact measurable_const
  have hsm : Measurable[⨆ q ∈ Sᶜ, m q] (shiftIns u) := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun y =>
      @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun k => ?_
    refine entry Sᶜ (y, u y + k) ?_
    change ¬ u y + k < u y
    omega
  have eA : A = e ⁻¹' A := by
    ext ins
    have h1 : ∀ y k, k < u y → ins y k = e ins y k := fun y k hk => (ite_eq_left hk).symm
    exact ⟨hloc ins (e ins) h1, hloc (e ins) ins fun y k hk => (h1 y k hk).symm⟩
  have mA : MeasurableSet[⨆ q ∈ S, m q] A := by
    rw [eA]
    exact hem hA
  exact (Indep_iff _ _ _).1 key A _ mA (hsm hB)

theorem FreshPiece_holds : FreshPiece := by
  intro d lam ρ hd hlam _ h B A hB hA hloc
  have : NeZero d := ⟨by omega⟩
  have := isProbabilityMeasure_stacksLaw (d := d) hlam
  have hsm := shiftIns_preserving (d := d) hlam h
  -- the event for fixed sleepers
  have key : ∀ a : Site d → Bool,
      stacksLaw d lam (Prod.mk a ⁻¹' (B ∩ {ω | (fun x j => ω.2 x (h x + j)) ∈ A}))
        = stacksLaw d lam (Prod.mk a ⁻¹' B) * stacksLaw d lam A := by
    intro a
    have e : Prod.mk a ⁻¹' (B ∩ {ω : Env d | (fun x j => ω.2 x (h x + j)) ∈ A})
        = Prod.mk a ⁻¹' B ∩ shiftIns h ⁻¹' A := rfl
    rw [e, fresh_indep hlam h _ A (measurable_prodMk_left hB) hA
      (fun ins ins' hi => (hloc (a, ins) (a, ins') rfl hi).1),
      hsm.measure_preimage hA.nullMeasurableSet]
  have hS : MeasurableSet {ω : Env d | (fun x j => ω.2 x (h x + j)) ∈ A} :=
    (hsm.measurable.comp measurable_snd) hA
  have main : law d lam ρ (B ∩ {ω | (fun x j => ω.2 x (h x + j)) ∈ A})
      = law d lam ρ B * stacksLaw d lam A := by
    change ((Measure.infinitePi fun _ : Site d => coin ρ).prod (stacksLaw d lam)) _
      = ((Measure.infinitePi fun _ : Site d => coin ρ).prod (stacksLaw d lam)) B * _
    rw [Measure.prod_apply (hB.inter hS), Measure.prod_apply hB]
    simp_rw [key]
    exact lintegral_mul_const _ (measurable_measure_prodMk_left hB)
  simp only [Pr, measureReal_def]
  rw [main, ENNReal.toReal_mul]

end ArwThreshold
