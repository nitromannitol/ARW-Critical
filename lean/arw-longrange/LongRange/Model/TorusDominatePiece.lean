/-
Line 305: on a large odd torus the visited sites dominate those of the lattice with killing outside
a fixed finite set. Both systems are read on the finite set, where the moves are independent and the
law on the torus is the larger one; a coupling of two moves then gives the monotonicity.
-/
import LongRange.Model.SetRead
import LongRange.Model.LawOrder
import LongRange.StepLaw

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace TorusDominate

open SetRead LawOrder
open Short.MarkLaws (coin_prob sOf_nonneg sOf_lt_one)

/-! ## The two laws of a move -/

lemma sleepLaw_prob {G : Type*} [MeasurableSpace G] [MeasurableSpace (Option G)]
    (P : Measure G) [IsProbabilityMeasure P] (hs : Measurable (some : G → Option G)) {lam : ℝ}
    (hlam : 0 < lam) : IsProbabilityMeasure (sleepLaw P lam) := by
  have : IsProbabilityMeasure (P.map some) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  refine ⟨?_⟩
  have h0 := sOf_nonneg hlam
  have h1 := sOf_lt_one hlam
  simp only [sleepLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add h0 (by unfold uOf; linarith)]
  simp [uOf]

lemma sleepLaw_none {G : Type*} [MeasurableSpace G] [MeasurableSpace (Option G)]
    [MeasurableSingletonClass (Option G)] (P : Measure G) (hs : Measurable (some : G → Option G))
    (lam : ℝ) : sleepLaw P lam {none} = ENNReal.ofReal (sOf lam) := by
  have h : (some : G → Option G) ⁻¹' {none} = ∅ := by ext; simp
  simp [sleepLaw, Measure.map_apply hs (measurableSet_singleton _), h]

lemma sleepLaw_some {G : Type*} [MeasurableSpace G] [MeasurableSpace (Option G)]
    [MeasurableSingletonClass (Option G)] (P : Measure G) (hs : Measurable (some : G → Option G))
    (lam : ℝ) (g : G) : sleepLaw P lam {some g} = ENNReal.ofReal (uOf lam) * P {g} := by
  have h : (some : G → Option G) ⁻¹' {some g} = {g} := by ext; simp
  simp [sleepLaw, Measure.map_apply hs (measurableSet_singleton _), h]

section Moves

variable {V G : Type} [DecidableEq V] [AddCommGroup G] {e : V → G}

/-- The move which the instruction `o` and the mark `b` give at `e v`. -/
noncomputable def moveAt (e : V → G) (v : V) (q : Option G × Bool) : Move V :=
  pull e (if q.2 then q.1.map (fun y => some (e v + y)) else q.1.map fun _ => none)

omit [DecidableEq V] in
lemma moveAt_sleep (v : V) : moveAt e v ⁻¹' {none} = {none} ×ˢ Set.univ := by
  ext ⟨o, b⟩
  cases o <;> cases b <;> simp [moveAt, pull_eq_sleep]

omit [DecidableEq V] in
lemma moveAt_jump (he : Function.Injective e) (v z : V) :
    moveAt e v ⁻¹' {some (some z)} = {some (e z - e v)} ×ˢ {true} := by
  ext ⟨o, b⟩
  cases o <;> cases b <;> simp [moveAt, pull_eq_jump he, eq_sub_iff_add_eq']

end Moves

/-! ## The torus and the lattice -/

variable {d : ℕ}

lemma lift_injective (N : ℕ) : Function.Injective (torusLift : Torus d N → Site d) := by
  intro x y h
  funext i
  have := congrArg (fun z : Site d => ((z i : ℤ) : ZMod N)) h
  simpa [torusLift, ZMod.coe_valMinAbs] using this

lemma lift_cast {N : ℕ} [NeZero N] (x : Site d) (h : ∀ i, 2 * (x i).natAbs < N) :
    torusLift (fun i => ((x i : ℤ) : ZMod N)) = x := by
  funext i
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  have := h i
  constructor <;> omega

lemma stepP_le_torusStep (hW : WalkMassPiece) (hd : 1 ≤ d) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4))
    {N : ℕ} [NeZero N] (x : Torus d N) : stepP α (torusLift x) ≤ torusStep α x := by
  have hsum := (hW d hd).1 α hα.1
  have hw : ∀ y : Site d, 0 ≤ weight α y := by
    intro y
    unfold weight
    split
    · exact le_rfl
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  unfold stepP torusStep torusWeight eps torusEps
  rcases (hw (torusLift x)).eq_or_lt with h | h
  · rw [← h, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right (inv_anti₀ ?_ ?_) h.le
  · exact h.trans_le (Finset.single_le_sum (f := fun y : Torus d N => weight α (torusLift y))
      (fun _ _ => hw _) (Finset.mem_univ x))
  · have := Finset.sum_image (s := Finset.univ) (f := weight α)
      (g := (torusLift : Torus d N → Site d)) (lift_injective N).injOn
    unfold torusWeight
    rw [← this]
    exact hsum.sum_le_tsum _ fun _ _ => hw _

lemma torusStepLaw_single {N : ℕ} [NeZero N] (α : ℝ) (t : Torus d N) :
    torusStepLaw d N α {t} = ENNReal.ofReal (torusStep α t) := by
  classical
  rw [torusStepLaw, Measure.finsetSum_apply]
  simp [Set.indicator_apply]

end TorusDominate

open TorusDominate SetRead LawOrder Short.MarkLaws in
theorem TorusDominatePiece_holds : TorusDominatePiece := by
  intro hR hC hE hM hMeas hW hT d lam α r p hd hlam hα hr hp Λ β hβ
  set B : ℕ := ∑ x ∈ Λ, ∑ i, (x i).natAbs with hB
  refine ⟨4 * B + 2, fun N _ hN _ k => ?_⟩
  have hbound : ∀ x ∈ Λ, ∀ i, (x i).natAbs ≤ B := fun x hx i =>
    (Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun x : Site d => ∑ i, (x i).natAbs) (fun _ _ => Nat.zero_le _) hx)
  -- the finite set and its two embeddings
  set e₁ : Λ → Site d := Subtype.val with he₁
  set e₂ : Λ → Torus d N := fun v i => ((v.1 i : ℤ) : ZMod N) with he₂
  have hi₁ : Function.Injective e₁ := Subtype.val_injective
  have hlift : ∀ v : Λ, torusLift (e₂ v) = v.1 := fun v =>
    lift_cast _ fun i => by have := hbound v.1 v.2 i; omega
  have hi₂ : Function.Injective e₂ := fun v w h =>
    Subtype.ext (by rw [← hlift v, ← hlift w, h])
  have hdiff : ∀ v z : Λ, torusLift (e₂ z - e₂ v) = z.1 - v.1 := by
    intro v z
    have h : e₂ z - e₂ v = fun i => (((z.1 - v.1) i : ℤ) : ZMod N) := by
      funext i
      simp [he₂]
    rw [h]
    refine lift_cast _ fun i => ?_
    have h1 := hbound v.1 v.2 i
    have h2 := hbound z.1 z.2 i
    have h3 := Int.natAbs_sub_le (z.1 i) (v.1 i)
    simp only [Pi.sub_apply]
    omega
  -- the laws of the instructions
  have hstep := (hW d hd).2
  obtain ⟨_, _, _, _, hstep⟩ := hstep
  have hst := hstep α hα
  have : IsProbabilityMeasure (stepLaw d α) :=
    Short.StepLawFacts.prob α (fun y => (hst.2.2.1 y).1) hst.2.2.2
  have htor := hT d N lam α r p hd (by omega) hlam hα.1 hr hp
  have : IsProbabilityMeasure (torusStepLaw d N α) := htor.1
  have hs₁ : Measurable (some : Site d → Option (Site d)) := .of_discrete
  have hs₂ : Measurable (some : Torus d N → Option (Torus d N)) := .of_discrete
  have : IsProbabilityMeasure (instrLawP d lam α) := sleepLaw_prob (stepLaw d α) hs₁ hlam
  have : IsProbabilityMeasure (sleepLaw (torusStepLaw d N α) lam) := sleepLaw_prob _ hs₂ hlam
  have : IsProbabilityMeasure (coin r) := coin_prob hr.1 hr.2
  have : IsProbabilityMeasure (coin p) := coin_prob hp.1 hp.2
  have hF₁ : ∀ v, Measurable (moveAt e₁ v) := fun _ => .of_discrete
  have hF₂ : ∀ v, Measurable (moveAt e₂ v) := fun _ => .of_discrete
  set μ : Λ → Measure (Move Λ) := fun v => ((instrLawP d lam α).prod (coin p)).map (moveAt e₁ v)
    with hμ
  set ν : Λ → Measure (Move Λ) := fun v =>
    ((sleepLaw (torusStepLaw d N α) lam).prod (coin p)).map (moveAt e₂ v) with hν
  have : ∀ v, IsProbabilityMeasure (μ v) := fun v =>
    (Measure.isProbabilityMeasure_map_iff (hF₁ v).aemeasurable).2 inferInstance
  have : ∀ v, IsProbabilityMeasure (ν v) := fun v =>
    (Measure.isProbabilityMeasure_map_iff (hF₂ v).aemeasurable).2 inferInstance
  have h0 : ∀ v, μ v {none} = ν v {none} := by
    intro v
    simp only [hμ, hν]
    rw [Measure.map_apply (hF₁ v) .of_discrete, Measure.map_apply (hF₂ v) .of_discrete,
      moveAt_sleep, moveAt_sleep, Measure.prod_prod, Measure.prod_prod]
    exact congrArg (· * _) ((sleepLaw_none (stepLaw d α) hs₁ lam).trans
      (sleepLaw_none (torusStepLaw d N α) hs₂ lam).symm)
  have h1 : ∀ v z, μ v {some (some z)} ≤ ν v {some (some z)} := by
    intro v z
    simp only [hμ, hν]
    rw [Measure.map_apply (hF₁ v) .of_discrete, Measure.map_apply (hF₂ v) .of_discrete,
      moveAt_jump hi₁, moveAt_jump hi₂, Measure.prod_prod, Measure.prod_prod]
    refine mul_le_mul' ?_ le_rfl
    rw [instrLawP]
    change sleepLaw (stepLaw d α) lam _ ≤ _
    rw [sleepLaw_some _ hs₁, sleepLaw_some _ hs₂, Short.StepLawFacts.single,
      torusStepLaw_single]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have := stepP_le_torusStep hW hd hα (e₂ z - e₂ v)
    rwa [hdiff] at this
  -- the sleepers
  set ρ : Measure (Λ → Bool) := Measure.infinitePi fun _ : Λ => coin r with hρ
  set β' : Λ → ℕ := fun v => β v.1 with hβ'
  have key := dominate hR hC hE hM hMeas ρ β' μ ν h0 h1 k
  refine le_trans ?_ (key.trans ?_)
  · -- the lattice
    set Φ : Env d × (Site d → ℕ → Bool) → (Λ → Bool) × MStacks Λ :=
      Prod.map (fun a v => a (e₁ v)) (fun q v j => moveAt e₁ v (q.1 (e₁ v) j, q.2 (e₁ v) j))
        ∘ MeasurableEquiv.prodAssoc with hΦ
    have hm₁ : Measurable fun (a : Site d → Bool) (v : Λ) => a (e₁ v) := by fun_prop
    have hm₂ : Measurable fun (q : (Site d → ℕ → Step d) × (Site d → ℕ → Bool)) (v : Λ) (j : ℕ) =>
        moveAt e₁ v (q.1 (e₁ v) j, q.2 (e₁ v) j) := by fun_prop
    have hmap : (keptLaw d lam α r p).map Φ
        = ρ.prod (Measure.infinitePi fun v => Measure.infinitePi fun _ : ℕ => μ v) := by
      rw [hΦ, ← Measure.map_map (hm₁.prodMap hm₂) MeasurableEquiv.prodAssoc.measurable]
      unfold keptLaw law keepLaw
      rw [(measurePreserving_prodAssoc _ _ _).map_eq, ← Measure.map_prod_map _ _ hm₁ hm₂,
        map_comp_injective _ hi₁, map_moves _ _ hi₁ _ hF₁]
    have hΦm : Measurable Φ := (hm₁.prodMap hm₂).comp MeasurableEquiv.prodAssoc.measurable
    rw [← hmap]
    refine le_trans (measure_mono fun ω hω => ?_) (Measure.le_map_apply hΦm.aemeasurable _)
    have hω₀ : (k : ℕ∞) ≤ (boxVisited Λ β ω).encard := hω
    refine le_trans hω₀ ?_
    have h := visited_box hi₁ hR (keptMoves ω) (initConf (⇑β) ω.1.1) (W := ↑Λ)
      (by rw [he₁, Subtype.range_coe_subtype]; rfl)
    have hmv : (Φ ω).2 = fun v j => pull e₁ (keptMoves ω (e₁ v) j) := by
      funext v j
      show moveAt e₁ v (ω.1.2 (e₁ v) j, ω.2 (e₁ v) j) = pull e₁ (keptMoves ω (e₁ v) j)
      unfold moveAt keptMoves thin ofSteps
      dsimp only
      split <;> cases ω.1.2 (e₁ v) j <;> rfl
    have hinit : initConf β' (Φ ω).1 = initConf (⇑β) ω.1.1 ∘ e₁ := rfl
    rw [hmv, hinit, ← hi₁.encard_image]
    exact Set.encard_le_encard h
  · -- the torus
    set Ψ : TorusEnv d N → (Λ → Bool) × MStacks Λ :=
      Prod.map (fun a v => a (e₂ v)) (fun q v j => moveAt e₂ v (q.1 (e₂ v) j, q.2 (e₂ v) j))
      with hΨ
    have hm₁ : Measurable fun (a : Torus d N → Bool) (v : Λ) => a (e₂ v) := by fun_prop
    have hm₂ : Measurable fun (q : (Torus d N → ℕ → TorusInstr d N) × (Torus d N → ℕ → Bool))
        (v : Λ) (j : ℕ) => moveAt e₂ v (q.1 (e₂ v) j, q.2 (e₂ v) j) := by fun_prop
    have hmap : (torusLaw d N lam α r p).map Ψ
        = ρ.prod (Measure.infinitePi fun v => Measure.infinitePi fun _ : ℕ => ν v) := by
      unfold torusLaw keepLaw
      rw [hΨ, ← Measure.map_prod_map _ _ hm₁ hm₂, map_comp_injective _ hi₂,
        map_moves _ _ hi₂ _ hF₂]
    have hΨm : Measurable Ψ := hm₁.prodMap hm₂
    rw [← hmap]
    have hEm : MeasurableSet {q : (Λ → Bool) × MStacks Λ |
        (k : ℕ∞) ≤ (visitedSites (fun _ => 1) q.2 (initConf β' q.1)).encard} := by
      have h := (hMeas.1 Λ ((Λ → Bool) × MStacks Λ) (fun q => q.2) (fun q => initConf β' q.1)
        (fun x j m => ?_) (fun x o => ?_) (fun _ => 1)).2 Set.univ
      · simp only [Set.inter_univ] at h
        exact h (.of_discrete (s := Set.Ici (k : ℕ∞)))
      · exact (show Measurable fun q : (Λ → Bool) × MStacks Λ => q.2 x j by fun_prop)
          (.of_discrete (s := {m}))
      · exact (show Measurable fun q : (Λ → Bool) × MStacks Λ => q.1 x by fun_prop)
          (.of_discrete (s := {b | (if β' x = 0 then (if b then none else some 0)
            else some (β' x + if b then 1 else 0)) = o}))
    rw [Measure.map_apply hΨm hEm]
    refine measure_mono fun ω hω => ?_
    have hω' : (k : ℕ∞) ≤ (visitedSites (fun _ => 1) (Ψ ω).2 (initConf β' (Ψ ω).1)).encard := hω
    refine le_trans hω' ?_
    have hinit : initConf β' (Ψ ω).1 = initConf (torusArrivals β) ω.1 ∘ e₂ := by
      funext v
      simp only [initConf, Function.comp, torusArrivals, hlift]
      rfl
    have h := visited_pull hi₂ hR (torusMoves ω) (initConf (torusArrivals β) ω.1)
      (θ := fun _ => 1) (fun _ => rfl)
    have hmv : (Ψ ω).2 = fun v j => pull e₂ (torusMoves ω (e₂ v) j) := by
      funext v j
      show moveAt e₂ v (ω.2.1 (e₂ v) j, ω.2.2 (e₂ v) j) = pull e₂ (torusMoves ω (e₂ v) j)
      unfold moveAt torusMoves thin ofSteps
      dsimp only
      split <;> cases ω.2.1 (e₂ v) j <;> rfl
    rw [hmv, hinit, ← hi₂.encard_image]
    exact Set.encard_le_encard h

end ArwLongrange
