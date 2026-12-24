/-
The row `HeldInterpStmt` (o.336-343): the terms with the coefficients `coefM G` sum to the
expectation of `G` at the visited set and at the environment left by the weak stabilization.

The cube interpolation is applied to the average of `G` over fresh bits at the held sites and over
fresh instructions and coins. The bits at the held sites which were not visited are fresh, and `G`
does not read the bits at the visited ones, so the expectation of `G` is that of the average.
-/
import HighDimSeeded.Lower.Cuts.Interp
import HighDimSeeded.Lower.Proofs.Shared.TruncErr

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace HeldInterp

variable {d n : ℕ}

/-! ## Resampling the bits at the held sites -/

/-- The bits of `a` on `S` and of `b` elsewhere. -/
def mix (S : Finset (Torus d n)) (a b : Torus d n → Bool) : Torus d n → Bool :=
  fun x => if x ∈ S then a x else b x

lemma mix_preserving (m : Measure Bool) [IsProbabilityMeasure m] (S : Finset (Torus d n)) :
    MeasurePreserving (fun q : (Torus d n → Bool) × (Torus d n → Bool) => mix S q.1 q.2)
      ((Measure.pi fun _ : Torus d n => m).prod (Measure.pi fun _ : Torus d n => m))
      (Measure.pi fun _ : Torus d n => m) := by
  refine ⟨measurable_of_finite _, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.univ_pi hs)]
  have e : (fun q : (Torus d n → Bool) × (Torus d n → Bool) => mix S q.1 q.2) ⁻¹' Set.pi Set.univ s
      = (Set.pi Set.univ fun x => if x ∈ S then s x else Set.univ) ×ˢ
        (Set.pi Set.univ fun x => if x ∈ S then Set.univ else s x) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, mix]
    constructor
    · intro h
      refine ⟨fun x => ?_, fun x => ?_⟩ <;> have := h x <;> split_ifs at this ⊢ <;> trivial
    · rintro ⟨h1, h2⟩ x
      have a := h1 x
      have b := h2 x
      split_ifs at a b ⊢ <;> assumption
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  split_ifs <;> simp only [measure_univ, mul_one, one_mul]

lemma integrable_of_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using hb x)

lemma abs_integral_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hb : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂μ| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := 1)
    (ae_of_all _ fun x => by simpa using hb x)
  simpa using h

/-- The environment with the bits `b` outside `S` and its own bits on `S`. -/
def resample (S : Finset (Torus d n)) (b : Torus d n → Bool) (κ : KEnvV (Torus d n) d) :
    KEnvV (Torus d n) d :=
  ((mix S κ.1.1 b, κ.1.2), κ.2)

lemma resample_meas (S : Finset (Torus d n)) (b : Torus d n → Bool) :
    Measurable (resample (d := d) S b) :=
  (((measurable_of_finite fun a => mix S a b).comp
    (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk
    measurable_snd

/-- Averaging over the outside bits `b` as well gives back the law. -/
lemma integral_resample (β : Measure (Torus d n → Bool)) [IsProbabilityMeasure β]
    (ν : Measure (Torus d n → ℕ → Instr d)) [IsProbabilityMeasure ν]
    (ρ : Measure (Torus d n → ℕ → Bool)) [IsProbabilityMeasure ρ] (S : Finset (Torus d n))
    (hmix : MeasurePreserving
      (fun q : (Torus d n → Bool) × (Torus d n → Bool) => mix S q.1 q.2) (β.prod β) β)
    (f : KEnvV (Torus d n) d → ℝ) (hf : Measurable f) (hb : ∀ κ, |f κ| ≤ 1) :
    ∫ b, ∫ κ, f (resample S b κ) ∂(β.prod ν).prod ρ ∂β = ∫ κ, f κ ∂(β.prod ν).prod ρ := by
  have split : ∀ h : KEnvV (Torus d n) d → ℝ, Measurable h → (∀ κ, |h κ| ≤ 1) →
      ∫ κ, h κ ∂(β.prod ν).prod ρ = ∫ a, ∫ i, ∫ c, h ((a, i), c) ∂ρ ∂ν ∂β := by
    intro h hh hhb
    have int : Integrable h ((β.prod ν).prod ρ) := integrable_of_le_one hh hhb
    rw [integral_prod _ int, integral_prod _ int.integral_prod_left]
  set g : (Torus d n → Bool) → ℝ := fun a => ∫ i, ∫ c, f ((a, i), c) ∂ρ ∂ν with hg
  have hgm : Measurable g := measurable_of_finite _
  have hgb : ∀ a, |g a| ≤ 1 := fun a =>
    abs_integral_le_one fun i => abs_integral_le_one fun c => hb _
  have h1 : ∀ b, ∫ κ, f (resample S b κ) ∂(β.prod ν).prod ρ = ∫ a, g (mix S a b) ∂β :=
    fun b => split _ (hf.comp (resample_meas S b)) fun κ => hb _
  have int2 : Integrable (fun q : (Torus d n → Bool) × (Torus d n → Bool) => g (mix S q.2 q.1))
      (β.prod β) := integrable_of_le_one (measurable_of_finite _) fun q => hgb _
  rw [split f hf hb]
  simp only [h1]
  rw [integral_integral (f := fun b a => g (mix S a b)) int2]
  refine (integral_prod_swap
    (fun q : (Torus d n → Bool) × (Torus d n → Bool) => g (mix S q.1 q.2))).trans ?_
  change _ = ∫ a, g a ∂β
  conv_rhs => rw [← hmix.map_eq]
  rw [integral_map hmix.aemeasurable hgm.aestronglyMeasurable]

/-- A function which picks a measurable function by a countably valued index is measurable. -/
lemma meas_pick {Ω ι γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ] [Countable ι]
    (v : Ω → ι) (hv : ∀ c, MeasurableSet {ω | v ω = c}) (F : ι → Ω → γ)
    (hF : ∀ c, Measurable (F c)) : Measurable fun ω => F (v ω) ω := by
  intro s hs
  have e : (fun ω => F (v ω) ω) ⁻¹' s = ⋃ c, {ω | v ω = c} ∩ F c ⁻¹' s := by
    ext ω
    simp
  rw [e]
  exact .iUnion fun c => (hv c).inter (hF c hs)

lemma lintegral_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : Ω → ℝ} (hm : Measurable h) (hb : ∀ x, |h x| ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (h x + 1) ∂μ = ENNReal.ofReal (∫ x, h x ∂μ + 1) := by
  have int : Integrable h μ := integrable_of_le_one hm hb
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => h x + 1) (int.add (integrable_const 1))
    (ae_of_all _ fun x => by
      have := (abs_le.1 (hb x)).1
      simp only [Pi.zero_apply]
      linarith),
    integral_add int (integrable_const 1)]
  simp

/-- The sum over the terms is the sum over the parts of `S` and of its complement. -/
lemma sum_interpK (lam r p : ℝ) (G : Finset (Torus d n) → KEnvV (Torus d n) d → ℝ)
    (S : Finset (Torus d n)) (L : Term d n → ℝ) :
    ∑ t' : Term d n, interpK lam r p G S t' * L t'
      = ∑ F' ∈ S.powerset, ∑ C' ∈ Sᶜ.powerset, coefM lam r p G F' C' * L (S, F', C') := by
  classical
  have hsub : ∀ C' : Finset (Torus d n), C' ∈ Sᶜ.powerset ↔ Disjoint C' S := fun C' => by
    rw [Finset.mem_powerset]
    exact le_compl_iff_disjoint_right
  rw [Fintype.sum_prod_type, Finset.sum_eq_single S]
  · rw [Fintype.sum_prod_type]
    symm
    refine (Finset.sum_congr rfl fun F' hF' => ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) fun F' _ hF' => ?_)
    · refine (Finset.sum_congr rfl fun C' hC' => ?_).trans
        (Finset.sum_subset (Finset.subset_univ _) fun C' _ hC' => ?_)
      · unfold interpK
        rw [ite_eq_left ⟨rfl, Finset.mem_powerset.1 hF', (hsub C').1 hC'⟩]
      · unfold interpK
        rw [ite_eq_right fun h => hC' ((hsub C').2 h.2.2), zero_mul]
    · refine Finset.sum_eq_zero fun C' _ => ?_
      unfold interpK
      rw [ite_eq_right fun h => hF' (Finset.mem_powerset.2 h.2.1), zero_mul]
  · intro S' _ hS'
    refine Finset.sum_eq_zero fun q _ => ?_
    unfold interpK
    rw [ite_eq_right fun h => hS' h.1, zero_mul]
  · exact fun h => absurd (Finset.mem_univ S) h

end HeldInterp

open HeldInterp in
theorem HeldInterpStmt_holds : HeldInterpStmt := by
  classical
  intro least meas state freshH fresh unread cube d n lam r p hd hlam hr hp α S G hGb hGm hGbits
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have hP : IsProbabilityMeasure (lawT d n lam r p) :=
    TruncErr.isProbabilityMeasure_lawT hd hlam hrI
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hcoin : coin r = coin01 r := by
    unfold coin01
    rw [min_eq_left hr.2.le, max_eq_right hr.1.le]
  set β : Measure (Torus d n → Bool) := Measure.pi fun _ : Torus d n => coin01 r with hβ
  have hlaw : lawT d n lam r p = (β.prod (Measure.infinitePi fun _ : Torus d n =>
        Measure.infinitePi fun _ : ℕ => instrLaw d lam)).prod
      (Measure.infinitePi fun _ : Torus d n => Measure.infinitePi fun _ : ℕ => coin01 p) := by
    unfold lawT lawKV
    rw [hcoin, Measure.infinitePi_eq_pi]
  -- the average of `G` over the bits at `S`, the instructions and the coins
  set H : Finset (Torus d n) → (Torus d n → Bool) → ℝ := fun E b =>
    ∫ κ, G E (resample S b κ) ∂lawT d n lam r p with hH
  have hRm : ∀ E b, Measurable fun κ => G E (resample S b κ) := fun E b =>
    (hGm E).comp (resample_meas S b)
  have hHb : ∀ E b, |H E b| ≤ 1 := fun E b => abs_integral_le_one fun κ => hGb _ _
  have hHS : ∀ E (a b : Torus d n → Bool), (∀ x, x ∉ S → a x = b x) → H E a = H E b := by
    intro E a b hab
    have e : ∀ κ : KEnvV (Torus d n) d, resample S a κ = resample S b κ := by
      intro κ
      have : mix S κ.1.1 a = mix S κ.1.1 b := by
        funext x
        unfold mix
        split_ifs with hx
        · rfl
        · exact hab x hx
      unfold resample
      rw [this]
    simp only [hH, e]
  -- measurability
  have hvis : ∀ x, MeasurableSet (visT α S x : Set (KEnvV (Torus d n) d)) :=
    fun x => (meas d n α 0 S x x).1
  have hocc : ∀ x, MeasurableSet (occT α S x : Set (KEnvV (Torus d n) d)) :=
    fun x => (meas d n α 0 S x x).2.1
  have hhitE : ∀ E, MeasurableSet {κ : KEnvV (Torus d n) d | hitE α S κ = E} := by
    intro E
    have e : {κ : KEnvV (Torus d n) d | hitE α S κ = E}
        = ⋂ x, {κ | (x ∈ S ∧ κ ∈ visT α S x) ↔ x ∈ E} := by
      ext κ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, mem_hitE]
    rw [e]
    refine .iInter fun x => measurableSet_setOfPred.2 (Measurable.iff ?_ measurable_const)
    exact measurable_const.and (measurableSet_setOfPred.1 (hvis x))
  set v : KEnvV (Torus d n) d →
      (Conf (Torus d n) × (Torus d n → ℕ)) × Finset (Torus d n) :=
    fun κ => (holdT α S κ, hitE α S κ) with hv
  have hvm : ∀ c, MeasurableSet {κ | v κ = c} := by
    intro c
    have e : {κ | v κ = c}
        = {κ | holdT α S κ = (c.1.1, c.1.2)} ∩ {κ | hitE α S κ = c.2} := by
      ext κ
      simp [hv, Prod.ext_iff]
    rw [e]
    exact ((meas d n α 0 S 0 0).2.2.2.2.2 c.1.1 c.1.2).inter (hhitE c.2)
  have hGR : Measurable fun κ => G (hitE α S κ) (restartK α S κ) := by
    refine meas_pick v hvm (fun c κ => G c.2
      ((fun x => decide (c.1.1 x = none), (shiftK κ c.1.2).1), (shiftK κ c.1.2).2)) fun c => ?_
    have h1 : Measurable fun κ : KEnvV (Torus d n) d => (shiftK κ c.1.2).1 :=
      Measurable.of_eval fun x => Measurable.of_eval fun i =>
        (measurable_pi_apply (c.1.2 x + i)).comp
          ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst))
    have h2 : Measurable fun κ : KEnvV (Torus d n) d => (shiftK κ c.1.2).2 :=
      Measurable.of_eval fun x => Measurable.of_eval fun i =>
        (measurable_pi_apply (c.1.2 x + i)).comp ((measurable_pi_apply x).comp measurable_snd)
    exact (hGm c.2).comp ((measurable_const.prodMk h1).prodMk h2)
  have hHm : Measurable fun κ => H (hitE α S κ) (sleepB α S κ) :=
    meas_pick v hvm (fun c _ => H c.2 fun x => decide (c.1.1 x = none)) fun _ => measurable_const
  -- the expectation of `G` is that of the average
  have key : ∫ κ, G (hitE α S κ) (restartK α S κ) ∂lawT d n lam r p
      = ∫ κ, H (hitE α S κ) (sleepB α S κ) ∂lawT d n lam r p := by
    have hf := freshH meas fresh unread d n lam r p hd hlam hrI hp α S
      (fun E b i => ENNReal.ofReal (G E ((b, i.1), i.2) + 1)) fun E b =>
        (((hGm E).comp ((measurable_const.prodMk measurable_fst).prodMk
          measurable_snd)).add_const 1).ennreal_ofReal
    have hin : ∀ κ : KEnvV (Torus d n) d,
        ∫⁻ κ', ENNReal.ofReal (G (hitE α S κ)
            ((fun x => if x ∈ S \ hitE α S κ then κ'.1.1 x else sleepB α S κ x, κ'.1.2), κ'.2) + 1)
              ∂lawT d n lam r p
          = ENNReal.ofReal (H (hitE α S κ) (sleepB α S κ) + 1) := by
      intro κ
      rw [hH]
      dsimp only
      rw [← lintegral_shift (hRm _ _) fun _ => hGb _ _]
      refine lintegral_congr fun κ' => ?_
      unfold resample
      rw [hGbits (hitE α S κ) _ (mix S κ'.1.1 (sleepB α S κ)) (κ'.1.2, κ'.2)]
      intro x hx
      unfold mix
      by_cases hxS : x ∈ S
      · rw [ite_eq_left (Finset.mem_sdiff.2 ⟨hxS, hx⟩), ite_eq_left hxS]
      · rw [ite_eq_right fun h => hxS (Finset.mem_sdiff.1 h).1, ite_eq_right hxS]
    simp only [hin] at hf
    have e : ∫⁻ κ, ENNReal.ofReal (G (hitE α S κ) (restartK α S κ) + 1) ∂lawT d n lam r p
        = ∫⁻ κ, ENNReal.ofReal (H (hitE α S κ) (sleepB α S κ) + 1) ∂lawT d n lam r p := hf
    rw [lintegral_shift hGR fun κ => hGb _ _, lintegral_shift hHm fun κ => hHb _ _] at e
    have pos : ∀ {h : KEnvV (Torus d n) d → ℝ}, (∀ κ, |h κ| ≤ 1) →
        0 ≤ ∫ κ, h κ ∂lawT d n lam r p + 1 := fun hb => by
      have := (abs_le.1 (abs_integral_le_one (μ := lawT d n lam r p) hb)).1
      linarith
    exact add_right_cancel ((ENNReal.ofReal_eq_ofReal_iff (pos fun κ => hGb _ _)
      (pos fun κ => hHb _ _)).1 e)
  -- the coefficients of the average are those of `G`
  have hcoef : ∀ F' C' : Finset (Torus d n), C' ⊆ Sᶜ →
      (∑ E ∈ F'.powerset, (-1 : ℝ) ^ (F'.card - E.card) *
          ∫ b, H E b * ∏ x ∈ C', ((if b x then 1 else 0) - r) ∂β) / (r * (1 - r)) ^ C'.card
        = coefM lam r p G F' C' := by
    intro F' C' hC'
    unfold coefM
    congr 1
    refine Finset.sum_congr rfl fun E _ => ?_
    congr 1
    set W : (Torus d n → Bool) → ℝ := fun b => ∏ x ∈ C', ((if b x then 1 else 0) - r) with hW
    have hWb : ∀ b, |W b| ≤ 1 := by
      intro b
      rw [hW]
      dsimp only
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun x _ => ?_
      rw [abs_le]
      have h0 := hr.1
      have h1 := hr.2
      split <;> constructor <;> linarith
    have hWmix : ∀ (b : Torus d n → Bool) (κ : KEnvV (Torus d n) d),
        W (resample S b κ).1.1 = W b := by
      intro b κ
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxS : x ∉ S := Finset.mem_compl.1 (hC' hx)
      simp [resample, mix, hxS]
    have h1 : ∀ b, H E b * W b
        = ∫ κ, G E (resample S b κ) * W (resample S b κ).1.1 ∂lawT d n lam r p := by
      intro b
      simp only [hWmix]
      rw [integral_mul_const]
    have hfm : Measurable fun κ : KEnvV (Torus d n) d => G E κ * W κ.1.1 :=
      (hGm E).mul ((measurable_of_finite W).comp (measurable_fst.comp measurable_fst))
    have hfb : ∀ κ : KEnvV (Torus d n) d, |G E κ * W κ.1.1| ≤ 1 := fun κ => by
      rw [abs_mul]
      exact (mul_le_mul (hGb _ _) (hWb _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    change ∫ b, H E b * W b ∂β = ∫ κ, G E κ * W κ.1.1 ∂lawT d n lam r p
    simp only [h1]
    rw [hlaw]
    exact integral_resample β _ _ S (mix_preserving (coin01 r) S) (fun κ => G E κ * W κ.1.1)
      hfm hfb
  -- the integrands of the terms
  set T : Finset (Torus d n) → Finset (Torus d n) → KEnvV (Torus d n) d → ℝ := fun F' C' κ =>
    (∏ i ∈ F', ind (visT α S i) κ) * ∏ x ∈ C', (ind (occT α S x) κ - r) with hT
  have hTint : ∀ F' C', Integrable (T F' C') (lawT d n lam r p) := by
    intro F' C'
    have hind : ∀ A : Set (KEnvV (Torus d n) d), MeasurableSet A → Measurable (ind A) :=
      fun A hA => measurable_const.indicator hA
    refine integrable_of_le_one ((Finset.measurable_prod _ fun i _ => hind _ (hvis i)).mul
      (Finset.measurable_prod _ fun x _ => (hind _ (hocc x)).sub_const r)) fun κ => ?_
    have h1 := TruncErr.prod_ind_mem_Icc F' (fun i => visT α S i) κ
    rw [hT]
    dsimp only
    rw [abs_mul, abs_of_nonneg h1.1]
    refine (mul_le_mul h1.2 ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun x _ => ?_
    have h := TruncErr.ind_mem_Icc (occT α S x : Set (KEnvV (Torus d n) d)) κ
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, hr.1, hr.2]
  -- the interpolation at the visited set and the sleepers left
  have hae : ∀ᵐ κ ∂lawT d n lam r p, H (hitE α S κ) (sleepB α S κ)
      = ∑ F' ∈ S.powerset, ∑ C' ∈ Sᶜ.powerset, coefM lam r p G F' C' * T F' C' κ := by
    filter_upwards [state least d n lam r p hd hlam hrI hp α S] with κ hκ
    have hsub : hitE α S κ ⊆ S := fun i hi => ((mem_hitE α S κ i).1 hi).1
    rw [cube (Torus d n) r hr S H hHS _ hsub (sleepB α S κ)]
    refine Finset.sum_congr rfl fun F' hF' => Finset.sum_congr rfl fun C' hC' => ?_
    have hF'S := Finset.mem_powerset.1 hF'
    have hC'S := Finset.mem_powerset.1 hC'
    rw [hcoef F' C' hC'S, hT]
    congr 2
    · split_ifs with h
      · refine (Finset.prod_eq_one fun i hi => ?_).symm
        exact Set.indicator_of_mem ((mem_hitE α S κ i).1 (h hi)).2 _
      · obtain ⟨i, hi, hiE⟩ := Finset.not_subset.1 h
        refine (Finset.prod_eq_zero hi ?_).symm
        exact Set.indicator_of_notMem (fun hv => hiE ((mem_hitE α S κ i).2 ⟨hF'S hi, hv⟩)) _
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hxS : x ∉ S := Finset.mem_compl.1 (hC'S hx)
      have hocc' : κ ∈ occT α S x ↔ sleepB α S κ x = true := by
        unfold occT occW
        rw [Set.mem_ofPred_eq, hκ]
        unfold hitState
        rw [ite_eq_right fun h => hxS (hsub h)]
        cases sleepB α S κ x <;> simp
      unfold ind
      by_cases hs : sleepB α S κ x = true
      · rw [ite_eq_left hs, Set.indicator_of_mem (hocc'.2 hs)]
      · rw [ite_eq_right hs, Set.indicator_of_notMem (mt hocc'.1 hs)]
  rw [sum_interpK, key, integral_congr_ae hae,
    integral_finsetSum _ fun F' _ => integrable_finsetSum _ fun C' _ => (hTint F' C').const_mul _]
  refine Finset.sum_congr rfl fun F' _ => ?_
  rw [integral_finsetSum _ fun C' _ => (hTint F' C').const_mul _]
  refine Finset.sum_congr rfl fun C' _ => ?_
  rw [integral_const_mul]
  rfl

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.HeldInterpStmt_holds
