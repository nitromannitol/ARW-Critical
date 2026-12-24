/-
After the weak stabilization the bits at the held sites which were not visited are fresh, and so are
the unused instructions and coins (o.337-340).
-/
import HighDimSeeded.Lower.Cuts.Interp
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

/-- Bits taken from a second independent field on a set `T` have the same law. -/
private lemma mix_bits {V : Type} [Fintype V] (ν : Measure Bool) [IsProbabilityMeasure ν]
    (T : Set V) [DecidablePred (· ∈ T)] :
    Measure.map (fun q : (V → Bool) × (V → Bool) => T.piecewise q.1 q.2)
        ((Measure.pi fun _ : V => ν).prod (Measure.pi fun _ : V => ν))
      = Measure.pi fun _ : V => ν := by
  have hm : Measurable fun q : (V → Bool) × (V → Bool) => T.piecewise q.1 q.2 :=
    .of_discrete
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : (fun q : (V → Bool) × (V → Bool) => T.piecewise q.1 q.2) ⁻¹' Set.univ.pi s
      = (Set.univ.pi fun x => if x ∈ T then s x else Set.univ) ×ˢ
        (Set.univ.pi fun x => if x ∈ T then Set.univ else s x) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ← forall_and]
    refine forall_congr' fun x => ?_
    by_cases hx : x ∈ T <;> simp [hx]
  rw [Measure.map_apply hm (.univ_pi fun x => .of_discrete), e, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hx : x ∈ T
  · rw [ite_eq_left hx, ite_eq_left hx, measure_univ, mul_one]
  · rw [ite_eq_right hx, ite_eq_right hx, measure_univ, one_mul]

theorem FreshHeldStmt_holds : FreshHeldStmt := by
  classical
  intro meas fresh unread d n lam r p hd hlam hr hp α S f hf
  set vis : KEnvV (Torus d n) d → Torus d n → Bool := fun κ x => decide (κ ∈ visT α S x)
    with hvis
  have hv : ∀ κ x, vis κ x = true ↔ κ ∈ visT α S x := fun κ x => by simp [hvis]
  have hE : ∀ κ, S.filter (fun i => vis κ i = true) = hitE α S κ := fun κ => by
    unfold hitE
    exact Finset.filter_congr fun i _ => hv κ i
  set ν : Measure (Torus d n → Bool) := Measure.pi fun _ => coin r with hν
  set ι : Measure (Ins d n) :=
    (Measure.infinitePi fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => instrLaw d lam).prod
      (Measure.infinitePi fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => coin01 p) with hι
  have : IsProbabilityMeasure (coin r) := by
    constructor
    simp only [coin, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hr.1 (by linarith [hr.2])]
    simp
  have : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  -- the integral of a function of the bits and of the instructions and coins
  have hlaw : ∀ g : (Torus d n → Bool) → Ins d n → ℝ≥0∞, (∀ b, Measurable (g b)) →
      ∫⁻ κ, g κ.1.1 (κ.1.2, κ.2) ∂lawT d n lam r p = ∫⁻ a, ∫⁻ i, g a i ∂ι ∂ν := by
    intro g hg
    have hg' : Measurable fun q : (Torus d n → Bool) × Ins d n => g q.1 q.2 :=
      measurable_from_prod_countable_right hg
    have h1 := (measurePreserving_prodAssoc ν
      (Measure.infinitePi fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => instrLaw d lam)
      (Measure.infinitePi fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => coin01 p)
      ).lintegral_comp hg'
    unfold lawT lawKV
    rw [Measure.infinitePi_eq_pi, ← hν, ← lintegral_prod _ hg'.aemeasurable]
    exact h1
  have hins : ∀ g : Ins d n → ℝ≥0∞, Measurable g →
      ∫⁻ κ, g (κ.1.2, κ.2) ∂lawT d n lam r p = ∫⁻ i, g i ∂ι := by
    intro g hg
    have : IsProbabilityMeasure ν := by
      rw [hν]
      infer_instance
    rw [hlaw (fun _ => g) fun _ => hg, lintegral_const, measure_univ, mul_one]
  have hI : ∀ E : Finset (Torus d n), Measurable fun b : Torus d n → Bool =>
      ∫⁻ i, f E b i ∂ι := fun E => .of_discrete
  -- the unused instructions and coins are fresh
  have h1 : ∫⁻ κ, f (hitE α S κ) (sleepB α S κ) (shiftK κ (holdT α S κ).2) ∂lawT d n lam r p
      = ∫⁻ κ, ∫⁻ i, f (hitE α S κ) (sleepB α S κ) i ∂ι ∂lawT d n lam r p := by
    have h := fresh d n lam r p hd hlam hr hp α S
      (fun c v i => f (S.filter fun x => v x = true) (fun x => decide (c x = none)) i)
      (fun c v => hf _ _) vis hv
    simp only [hE] at h
    refine h.trans (lintegral_congr fun κ => ?_)
    exact hins _ (hf _ _)
  have h2 : ∫⁻ κ, ∫⁻ κ', f (hitE α S κ)
          (fun x => if x ∈ S \ hitE α S κ then κ'.1.1 x else sleepB α S κ x) (κ'.1.2, κ'.2)
          ∂lawT d n lam r p ∂lawT d n lam r p
      = ∫⁻ κ, ∫⁻ a, ∫⁻ i, f (hitE α S κ)
          (fun x => if x ∈ S \ hitE α S κ then a x else sleepB α S κ x) i ∂ι ∂ν
          ∂lawT d n lam r p := by
    refine lintegral_congr fun κ => ?_
    exact hlaw (fun a i => f (hitE α S κ)
      (fun x => if x ∈ S \ hitE α S κ then a x else sleepB α S κ x) i) fun a => hf _ _
  -- the bits at the sites which were not visited are drawn again
  have key : ∀ g : Finset (Torus d n) → (Torus d n → Bool) → ℝ≥0∞,
      ∫⁻ κ, g (hitE α S κ) (sleepB α S κ) ∂lawT d n lam r p
        = ∫⁻ κ, ∫⁻ a, g (hitE α S κ) (fun x => if vis κ x = true then sleepB α S κ x else a x)
            ∂ν ∂lawT d n lam r p := by
    intro g
    have h := unread d n lam r p hd hlam hr hp α S vis hv
      (fun c v => g (S.filter fun x => v x = true) fun x => decide (c x = none))
    simp only [hE] at h
    refine h.trans (lintegral_congr fun κ => ?_)
    have e : ∀ κ' : KEnvV (Torus d n) d, (fun x => decide ((if vis κ x = true then
          (holdT α S κ).1 x else if κ'.1.1 x = true then none else some 0) = none))
        = fun x => if vis κ x = true then sleepB α S κ x else κ'.1.1 x := by
      intro κ'
      funext x
      unfold sleepB
      by_cases h : vis κ x = true
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h]
        cases κ'.1.1 x <;> simp
    simp only [e]
    have := hlaw (fun a _ => g (hitE α S κ)
      fun x => if vis κ x = true then sleepB α S κ x else a x) fun _ => measurable_const
    have hι1 : IsProbabilityMeasure ι := by
      rw [hι]
      infer_instance
    simpa only [lintegral_const, measure_univ, mul_one] using this
  rw [h1, h2, key fun E b => ∫⁻ i, f E b i ∂ι,
    key fun E b => ∫⁻ a, ∫⁻ i, f E (fun x => if x ∈ S \ E then a x else b x) i ∂ι ∂ν]
  refine lintegral_congr fun κ => ?_
  set E := hitE α S κ with hEκ
  set b := sleepB α S κ
  set T : Set (Torus d n) := ↑(S \ E) with hT
  have hmix := mix_bits (coin r) T
  rw [← hν] at hmix
  have hνp : IsProbabilityMeasure ν := by
    rw [hν]
    infer_instance
  have hTv : ∀ x ∈ T, ¬ vis κ x = true := by
    intro x hx h
    rw [hT, Finset.coe_sdiff] at hx
    refine hx.2 ?_
    rw [Finset.mem_coe, hEκ, mem_hitE]
    exact ⟨hx.1, (hv κ x).1 h⟩
  set F : (Torus d n → Bool) → ℝ≥0∞ :=
    fun c => ∫⁻ i, f E (fun x => if vis κ x = true then b x else c x) i ∂ι with hF
  have e : ∀ a c : Torus d n → Bool,
      (∫⁻ i, f E (fun x => if x ∈ S \ E then a x
          else if vis κ x = true then b x else c x) i ∂ι) = F (T.piecewise a c) := by
    intro a c
    have : (fun x => if x ∈ S \ E then a x else if vis κ x = true then b x else c x)
        = fun x => if vis κ x = true then b x else T.piecewise a c x := by
      funext x
      by_cases hx : x ∈ S \ E
      · have hxT : x ∈ T := Finset.mem_coe.2 hx
        rw [ite_eq_left hx, ite_eq_right (hTv x hxT), Set.piecewise_eq_of_mem _ _ _ hxT]
      · have hxT : x ∉ T := mt Finset.mem_coe.1 hx
        rw [ite_eq_right hx, Set.piecewise_eq_of_notMem _ _ _ hxT]
    rw [this]
  simp only [e]
  have hFm : Measurable F := .of_discrete
  have hpm : Measurable fun q : (Torus d n → Bool) × (Torus d n → Bool) =>
      T.piecewise q.1 q.2 := .of_discrete
  change ∫⁻ c, F c ∂ν = ∫⁻ c, ∫⁻ a, F (T.piecewise a c) ∂ν ∂ν
  conv_lhs => rw [← hmix]
  rw [lintegral_map hFm hpm]
  exact lintegral_prod_symm' (fun q => F (T.piecewise q.1 q.2)) (hFm.comp hpm)

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.FreshHeldStmt_holds
