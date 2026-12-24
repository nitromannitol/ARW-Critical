import D4.Proofs.Shared.S14_coupling_Space

/-!
# The law of the limit of the grid data, and transfer of the defining properties
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {χ : 𝓢(ℝ, ℝ)} {B C : ℝ} {Nk : ℕ → ℝ}

/-- The grid data of the continuum fields. -/
noncomputable def S14_coupling_Zc {Ω : Type} (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ) (ω : Ω) :
    S14_coupling_I → ℝ :=
  fun i => bif i.1 then F (S14_coupling_ptR (Fin.tail i.2)) ω
    else X (Real.toNNReal (i.2 0)) (S14_coupling_ptR (Fin.tail i.2)) ω

/-- The limit covariance of the grid data. -/
noncomputable def S14_coupling_Gam (χ : 𝓢(ℝ, ℝ)) (i j : S14_coupling_I) : ℝ :=
  bif i.1 then
    (bif j.1 then pinnedCov χ (S14_coupling_ptR (Fin.tail i.2)) (S14_coupling_ptR (Fin.tail j.2))
      else 0)
  else
    (bif j.1 then 0
      else ∫ r in (0 : ℝ)..(max 0 (min (i.2 0 : ℝ) (j.2 0))),
        kappa χ (Real.exp r • (S14_coupling_ptR (Fin.tail i.2) - S14_coupling_ptR (Fin.tail j.2))))

lemma S14_coupling_cov_lim (K : S14_coupling_K χ B C) (h1 : ∀ k, 1 ≤ Nk k)
    (hN : Tendsto Nk atTop atTop) (D : ∀ k, S14_coupling_D χ (Nk k)) (i j : S14_coupling_I) :
    Tendsto (fun k => ∫ ω, S14_coupling_Z (Nk k) (D k).h (D k).Fl ω i
        * S14_coupling_Z (Nk k) (D k).h (D k).Fl ω j ∂(D k).P) atTop
      (𝓝 (S14_coupling_Gam χ i j)) := by
  obtain ⟨b, d⟩ := i
  obtain ⟨b', d'⟩ := j
  set a := S14_coupling_ptR (Fin.tail d) with ha
  set a' := S14_coupling_ptR (Fin.tail d') with ha'
  cases b <;> cases b'
  · set μ : ℝ := max 0 (min (d 0 : ℝ) (d' 0)) with hμ
    have μ0 : 0 ≤ μ := le_max_left _ _
    have hz : Tendsto (fun k => (Nk k)⁻¹ • toE (cell (Nk k) a - cell (Nk k) a')) atTop
        (𝓝 (a - a')) := by
      simpa [S14_coupling_toE_sub, smul_sub] using
        (S14_coupling_cell hN a).sub (S14_coupling_cell hN a')
    have lim := S14_coupling_covH_lim K hN hz μ0
    change Tendsto _ atTop (𝓝 (∫ r in (0 : ℝ)..μ, kappa χ (Real.exp r • (a - a'))))
    refine lim.congr' ?_
    set S : ℝ := |(d 0 : ℝ)| + |(d' 0 : ℝ)| with hS
    obtain ⟨c, N0, -, -, hbig⟩ := S14_coupling_taubig K S (by positivity)
    filter_upwards [hN.eventually_ge_atTop N0] with k hk
    have Npos : 0 < Nk k := one_pos.trans_le (h1 k)
    have VS : S ≤ Vsc χ (Nk k) := by
      have := (hbig _ hk S (by positivity) le_rfl).1
      linarith
    have cl : ∀ t : ℝ, |t| ≤ S → S14_coupling_cl χ (Nk k) t = max 0 t := fun t ht => by
      unfold S14_coupling_cl
      rw [min_eq_left ((le_abs_self t).trans (ht.trans VS))]
    change _ = ∫ ω, (D k).h (d 0) (cell (Nk k) a) ω * (D k).h (d' 0) (cell (Nk k) a') ω ∂(D k).P
    rw [S14_coupling_prod_h K (D k).H Npos.le,
      cl _ (le_add_of_nonneg_right (abs_nonneg _)), cl _ (le_add_of_nonneg_left (abs_nonneg _))]
    unfold covH
    rw [hμ, max_min_distrib_left]
  · change Tendsto _ atTop (𝓝 0)
    refine tendsto_const_nhds.congr fun k => ?_
    exact ((D k).H.cov_hF _ _ _).symm
  · change Tendsto _ atTop (𝓝 0)
    refine tendsto_const_nhds.congr fun k => ?_
    change _ = ∫ ω, (D k).Fl (cell (Nk k) a) ω * (D k).h (d' 0) (cell (Nk k) a') ω ∂(D k).P
    simp_rw [mul_comm ((D k).Fl _ _)]
    exact ((D k).H.cov_hF _ _ _).symm
  · change Tendsto _ atTop (𝓝 (pinnedCov χ a a'))
    refine (S14_coupling_covF_lim K hN a a').congr fun k => ?_
    exact ((D k).H.cov_F _ _).symm

section continuum

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → E4 → Ω → ℝ}
  {F : E4 → Ω → ℝ}

lemma S14_coupling_measurable_Zc (H : IsInput χ P X F) :
    Measurable (S14_coupling_Zc X F) := by
  refine Measurable.of_eval fun i => ?_
  obtain ⟨b, d⟩ := i
  cases b
  · exact H.scale.measurable _ _
  · exact H.pinned.measurable _

lemma S14_coupling_gX (H : IsInput χ P X F) (l : ℝ≥0) (x : E4) : HasGaussianLaw (X l x) P := by
  have := S14_coupling_gsum H.scale.gaussian (fun _ : Unit => (l, x)) (fun _ => 1)
  simpa using this

lemma S14_coupling_gFc (H : IsInput χ P X F) (x : E4) : HasGaussianLaw (F x) P := by
  have := S14_coupling_gsum H.pinned.gaussian (fun _ : Unit => x) (fun _ => 1)
  simpa using this

lemma S14_coupling_memZc (H : IsInput χ P X F) (i : S14_coupling_I) :
    MemLp (fun ω => S14_coupling_Zc X F ω i) 2 P := by
  obtain ⟨b, d⟩ := i
  cases b
  · exact (S14_coupling_gX H _ _).memLp_two
  · exact (S14_coupling_gFc H _).memLp_two

lemma S14_coupling_centZc (H : IsInput χ P X F) (i : S14_coupling_I) :
    ∫ ω, S14_coupling_Zc X F ω i ∂P = 0 := by
  obtain ⟨b, d⟩ := i
  cases b
  · exact H.scale.centred _ _
  · exact H.pinned.centred _

lemma S14_coupling_covZc [IsProbabilityMeasure P] (H : IsInput χ P X F) (i j : S14_coupling_I) :
    ∫ ω, S14_coupling_Zc X F ω i * S14_coupling_Zc X F ω j ∂P = S14_coupling_Gam χ i j := by
  obtain ⟨b, d⟩ := i
  obtain ⟨b', d'⟩ := j
  set a := S14_coupling_ptR (Fin.tail d) with ha
  set a' := S14_coupling_ptR (Fin.tail d') with ha'
  have cross : ∀ (l : ℝ≥0) (x y : E4), ∫ ω, X l x ω * F y ω ∂P = 0 := by
    intro l x y
    have ind : IndepFun (X l x) (F y) P :=
      H.indep.comp (measurable_pi_apply (l, x)) (measurable_pi_apply y)
    rw [ind.integral_fun_mul_eq_mul_integral
      (H.scale.measurable l x).aestronglyMeasurable (H.pinned.measurable y).aestronglyMeasurable,
      H.scale.centred, zero_mul]
  cases b <;> cases b'
  · change ∫ ω, X (Real.toNNReal (d 0)) a ω * X (Real.toNNReal (d' 0)) a' ω ∂P
      = ∫ r in (0 : ℝ)..(max 0 (min (d 0 : ℝ) (d' 0))), kappa χ (Real.exp r • (a - a'))
    rw [H.scale.covariance]
    congr 1
    rw [NNReal.coe_min, Real.coe_toNNReal', Real.coe_toNNReal', max_comm (0 : ℝ),
      max_min_distrib_right]
  · exact cross _ _ _
  · change ∫ ω, F a ω * X (Real.toNNReal (d' 0)) a' ω ∂P = 0
    simp_rw [mul_comm (F _ _)]
    exact cross _ _ _
  · exact H.pinned.covariance _ _

lemma S14_coupling_gsumZc (H : IsInput χ P X F) {σ : Type*} [Fintype σ]
    (m : σ → S14_coupling_I) (c : σ → ℝ) :
    HasGaussianLaw (fun ω => ∑ a, c a * S14_coupling_Zc X F ω (m a)) P := by
  set cX : σ → ℝ := fun a => bif (m a).1 then 0 else c a with hcX
  set cF : σ → ℝ := fun a => bif (m a).1 then c a else 0 with hcF
  set U := fun ω => ∑ a, cX a * X (Real.toNNReal ((m a).2 0))
    (S14_coupling_ptR (Fin.tail (m a).2)) ω with hU
  set W := fun ω => ∑ a, cF a * F (S14_coupling_ptR (Fin.tail (m a).2)) ω with hW
  have gU : HasGaussianLaw U P := S14_coupling_gsum H.scale.gaussian
    (fun a => (Real.toNNReal ((m a).2 0), S14_coupling_ptR (Fin.tail (m a).2))) cX
  have gW : HasGaussianLaw W P := S14_coupling_gsum H.pinned.gaussian
    (fun a => S14_coupling_ptR (Fin.tail (m a).2)) cF
  have ind : IndepFun U W P := by
    have mU : Measurable fun f : ℝ≥0 × E4 → ℝ => ∑ a, cX a * f (Real.toNNReal ((m a).2 0),
        S14_coupling_ptR (Fin.tail (m a).2)) :=
      Finset.measurable_sum _ fun a _ => (measurable_pi_apply _).const_mul _
    have mW : Measurable fun f : E4 → ℝ => ∑ a, cF a * f (S14_coupling_ptR (Fin.tail (m a).2)) :=
      Finset.measurable_sum _ fun a _ => (measurable_pi_apply _).const_mul _
    exact H.indep.comp mU mW
  have h := (ind.hasGaussianLaw gU gW).map_fun
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine h.congr (ae_of_all _ fun ω => ?_)
  change U ω + W ω = _
  simp only [hU, hW, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hcX, hcF, S14_coupling_Zc]
  cases (m a).1 <;> simp

end continuum

/-- The variance of a linear combination from the covariances. -/
lemma S14_coupling_varsum {Ω σ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype σ]
    (Z : σ → Ω → ℝ) (hZ : ∀ a, MemLp (Z a) 2 P) (c : σ → ℝ) :
    ∫ ω, (∑ a, c a * Z a ω) ^ 2 ∂P
      = ∑ a, ∑ a', c a * c a' * ∫ ω, Z a ω * Z a' ω ∂P := by
  have hint : ∀ a a', Integrable (fun ω => c a * c a' * (Z a ω * Z a' ω)) P := fun a a' =>
    ((hZ a).integrable_mul (hZ a')).const_mul _
  have e : (fun ω => (∑ a, c a * Z a ω) ^ 2)
      = fun ω => ∑ a, ∑ a', c a * c a' * (Z a ω * Z a' ω) := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
  rw [e, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ => hint a a']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun a' _ => hint a a']
  exact Finset.sum_congr rfl fun a' _ => integral_const_mul _ _

lemma S14_coupling_law_eq (K : S14_coupling_K χ B C) (h1 : ∀ k, 1 ≤ Nk k)
    (hN : Tendsto Nk atTop atTop) (D : ∀ k, S14_coupling_D χ (Nk k))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → S14_coupling_St} {Y₀ : Ω → S14_coupling_St} (Ym : ∀ n, Measurable (Y n))
    (Y0m : Measurable Y₀)
    (Ylaw : ∀ n, P.map (Y n) = (S14_coupling_nu D n : Measure S14_coupling_St))
    (Yae : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Y₀ ω)))
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → E4 → Ω' → ℝ} {F : E4 → Ω' → ℝ} (H : IsInput χ P' X F) :
    P.map (fun ω => (Y₀ ω).1) = P'.map (S14_coupling_Zc X F) := by
  have mZ := S14_coupling_measurable_Zc H
  have mY0 : Measurable fun ω => (Y₀ ω).1 := measurable_fst.comp Y0m
  have p1 : IsProbabilityMeasure (P.map fun ω => (Y₀ ω).1) :=
    inferInstance
  have p2 : IsProbabilityMeasure (P'.map (S14_coupling_Zc X F)) :=
    inferInstance
  refine IsProjectiveLimit.unique (ι := S14_coupling_I) (α := fun _ => ℝ)
    (P := fun I : Finset S14_coupling_I => (P'.map (S14_coupling_Zc X F)).map I.restrict)
    (fun I => ?_) (fun I => rfl)
  have mr : Measurable (I.restrict : (S14_coupling_I → ℝ) → I → ℝ) :=
    Finset.measurable_restrict I
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set c : I → ℝ := fun a => L (Pi.single a 1) with hc
  have hL : ∀ x : I → ℝ, L x = ∑ a, c a * x a := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : Pi.single a (x a) = x a • (Pi.single a (1 : ℝ) : I → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  set G : (S14_coupling_I → ℝ) → ℂ := fun z =>
    Complex.exp (((∑ a : I, c a * z a.1 : ℝ) : ℂ) * Complex.I) with hG
  have Gc : Continuous G := by
    have : Continuous fun z : S14_coupling_I → ℝ => ∑ a : I, c a * z a.1 :=
      continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_apply _)
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp this).mul continuous_const)
  have cf : ∀ (ν : Measure (S14_coupling_I → ℝ)), charFunDual (ν.map I.restrict) L
      = ∫ z, G z ∂ν := by
    intro ν
    rw [charFunDual_apply, integral_map mr.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hG, hL]
    rfl
  rw [cf, cf]
  -- both sides are Gaussian characteristic functions
  set v : ℝ := ∑ a : I, ∑ a' : I, c a * c a' * S14_coupling_Gam χ a.1 a'.1 with hv
  have rhs : ∫ z, G z ∂(P'.map (S14_coupling_Zc X F)) = Complex.exp (-(v : ℂ) / 2) := by
    rw [integral_map mZ.aemeasurable Gc.aestronglyMeasurable]
    have g := S14_coupling_gsumZc H (fun a : I => a.1) c
    have c0 : ∫ ω, (∑ a : I, c a * S14_coupling_Zc X F ω a.1) ∂P' = 0 := by
      rw [integral_finsetSum _ fun a _ =>
        ((S14_coupling_memZc H a.1).integrable one_le_two).const_mul _]
      exact Finset.sum_eq_zero fun a _ => by
        rw [integral_const_mul, S14_coupling_centZc H, mul_zero]
    have e := S14_coupling_cexp g c0
    rw [S14_coupling_varsum (fun a : I => fun ω => S14_coupling_Zc X F ω a.1)
      (fun a => S14_coupling_memZc H a.1) c] at e
    simp only [S14_coupling_covZc H, ← hv] at e
    exact e
  have lat : ∀ n, ∫ ω, G (Y n ω).1 ∂P = Complex.exp (-((∑ a : I, ∑ a' : I, c a * c a'
      * ∫ ω, S14_coupling_Z (Nk n) (D n).h (D n).Fl ω a.1
        * S14_coupling_Z (Nk n) (D n).h (D n).Fl ω a'.1 ∂(D n).P : ℝ) : ℂ) / 2) := by
    intro n
    have H' := (D n).H
    have Npos : 0 < Nk n := one_pos.trans_le (h1 n)
    have e1 : ∫ ω, G (Y n ω).1 ∂P
        = ∫ ω, G (S14_coupling_Z (Nk n) (D n).h (D n).Fl ω) ∂(D n).P := by
      have l : ∫ ω, G (Y n ω).1 ∂P = ∫ y : S14_coupling_St, G y.1 ∂(P.map (Y n)) :=
        (integral_map (Ym n).aemeasurable
          (Gc.comp continuous_fst).aestronglyMeasurable).symm
      rw [l, Ylaw n]
      change ∫ y : S14_coupling_St, G y.1
        ∂((D n).P.map (S14_coupling_Phi (Nk n) (D n).h (D n).Fl)) = _
      exact integral_map (S14_coupling_measurable_Phi H').aemeasurable
        (Gc.comp continuous_fst).aestronglyMeasurable
    rw [e1]
    have mem : ∀ i, MemLp (fun ω => S14_coupling_Z (Nk n) (D n).h (D n).Fl ω i) 2 (D n).P := by
      intro i
      obtain ⟨β, -, hβ⟩ := S14_coupling_Zsq (χ := χ) K i
      exact (hβ _ (h1 n) _ (D n).P _ _ H').1
    set m : I → (ℝ × Z4) ⊕ Z4 := fun a =>
      bif a.1.1 then Sum.inr (cell (Nk n) (S14_coupling_ptR (Fin.tail a.1.2)))
      else Sum.inl ((a.1.2 0 : ℝ), cell (Nk n) (S14_coupling_ptR (Fin.tail a.1.2))) with hm
    have eZ : ∀ ω (a : I), S14_coupling_Z (Nk n) (D n).h (D n).Fl ω a.1
        = Sum.elim (fun p : ℝ × Z4 => (D n).h p.1 p.2) (D n).Fl (m a) ω := by
      intro ω a
      obtain ⟨⟨b, d⟩, -⟩ := a
      cases b <;> rfl
    have g : HasGaussianLaw
        (fun ω => ∑ a : I, c a * S14_coupling_Z (Nk n) (D n).h (D n).Fl ω a.1) (D n).P := by
      simp only [eZ]
      exact S14_coupling_gsum H'.gaussian m c
    have c0 : ∫ ω, (∑ a : I, c a * S14_coupling_Z (Nk n) (D n).h (D n).Fl ω a.1) ∂(D n).P = 0 := by
      rw [integral_finsetSum _ fun a _ => ((mem a.1).integrable one_le_two).const_mul _]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [integral_const_mul]
      have : ∫ ω, S14_coupling_Z (Nk n) (D n).h (D n).Fl ω a.1 ∂(D n).P = 0 := by
        obtain ⟨⟨b, d⟩, -⟩ := a
        cases b
        · exact H'.centred_h _ _
        · exact H'.centred_F _
      rw [this, mul_zero]
    have e := S14_coupling_cexp g c0
    rw [S14_coupling_varsum (fun a : I => fun ω => S14_coupling_Z (Nk n) (D n).h (D n).Fl ω a.1)
      (fun a => mem a.1) c] at e
    exact e
  have lim1 : Tendsto (fun n => ∫ ω, G (Y n ω).1 ∂P) atTop (𝓝 (∫ ω, G (Y₀ ω).1 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (Gc.measurable.comp (measurable_fst.comp (Ym n))).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
    · simp only [hG]
      rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [Yae] with ω hω
      exact (Gc.tendsto _).comp ((continuous_fst.tendsto _).comp hω)
  have lim2 : Tendsto (fun n => ∫ ω, G (Y n ω).1 ∂P) atTop (𝓝 (Complex.exp (-(v : ℂ) / 2))) := by
    simp only [lat]
    have t : Tendsto (fun n => ∑ a : I, ∑ a' : I, c a * c a'
        * ∫ ω, S14_coupling_Z (Nk n) (D n).h (D n).Fl ω a.1
          * S14_coupling_Z (Nk n) (D n).h (D n).Fl ω a'.1 ∂(D n).P) atTop (𝓝 v) :=
      tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun a' _ =>
        (S14_coupling_cov_lim K h1 hN D a.1 a'.1).const_mul _
    exact (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp t).neg.div_const 2)
  have lhs : ∫ z, G z ∂(P.map fun ω => (Y₀ ω).1) = ∫ ω, G (Y₀ ω).1 ∂P :=
    integral_map mY0.aemeasurable Gc.aestronglyMeasurable
  rw [lhs, rhs]
  exact tendsto_nhds_unique lim1 lim2

/-! ### Transfer of the defining properties along equality of laws -/

lemma S14_coupling_gauss_transfer {Ω Ω' T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {f : Ω → T → ℝ} {g : Ω' → T → ℝ}
    (h : IdentDistrib f g P P') (hg : IsGaussianProcess (fun t ω => g ω t) P') :
    IsGaussianProcess (fun t ω => f ω t) P := by
  refine ⟨fun I => ?_⟩
  have e := h.comp (Finset.measurable_restrict (X := fun _ : T => ℝ) I)
  refine ⟨e.aemeasurable_fst, ?_⟩
  have := (hg.hasGaussianLaw I).isGaussian_map
  change IsGaussian (P.map (I.restrict ∘ f))
  rw [e.map_eq]
  exact this

lemma S14_coupling_transfer_lattice {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {N : ℝ} {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}
    {h' : ℝ → Z4 → Ω' → ℝ} {Fl' : Z4 → Ω' → ℝ} (H : IsLatticeInput χ N P' h' Fl')
    (id : IdentDistrib (fun ω => ((fun p : ℝ × Z4 => h p.1 p.2 ω), fun x => Fl x ω))
      (fun ω => ((fun p : ℝ × Z4 => h' p.1 p.2 ω), fun x => Fl' x ω)) P P')
    (mh : ∀ s x, Measurable (h s x)) (mF : ∀ x, Measurable (Fl x))
    (ch : ∀ x ω, Continuous fun s => h s x ω)
    (clamp : ∀ s x ω, h s x ω = h (max 0 (min s (Vsc χ N))) x ω)
    (F0 : ∀ ω, Fl 0 ω = 0) : IsLatticeInput χ N P h Fl := by
  have mh1 : ∀ (s : ℝ) (x : Z4), Measurable fun w : (ℝ × Z4 → ℝ) × (Z4 → ℝ) => w.1 (s, x) :=
    fun s x => (measurable_pi_apply (s, x)).comp measurable_fst
  have mF1 : ∀ x : Z4, Measurable fun w : (ℝ × Z4 → ℝ) × (Z4 → ℝ) => w.2 x :=
    fun x => (measurable_pi_apply x).comp measurable_snd
  refine ⟨mh, mF, ch, clamp, ?_, ?_, ?_, ?_, ?_, ?_, F0⟩
  · have mJ : Measurable fun w : (ℝ × Z4 → ℝ) × (Z4 → ℝ) =>
        fun t : (ℝ × Z4) ⊕ Z4 => Sum.elim w.1 w.2 t := by
      refine Measurable.of_eval fun t => ?_
      cases t with
      | inl p => exact mh1 p.1 p.2
      | inr x => exact mF1 x
    have e : ∀ {Ω₀ : Type} (a : ℝ → Z4 → Ω₀ → ℝ) (b : Z4 → Ω₀ → ℝ),
        (Sum.elim (fun p : ℝ × Z4 => a p.1 p.2) b)
          = fun t ω => Sum.elim (fun p : ℝ × Z4 => a p.1 p.2 ω) (fun x => b x ω) t := by
      intro Ω₀ a b
      funext t ω
      cases t <;> rfl
    rw [e h Fl]
    refine S14_coupling_gauss_transfer (id.comp mJ) ?_
    have := H.gaussian
    rw [e h' Fl'] at this
    exact this
  · intro s x
    exact ((id.comp (mh1 s x)).integral_eq).trans (H.centred_h s x)
  · intro x
    exact ((id.comp (mF1 x)).integral_eq).trans (H.centred_F x)
  · intro s hs s' hs' x y
    exact ((id.comp ((mh1 s x).mul (mh1 s' y))).integral_eq).trans (H.cov_h s hs s' hs' x y)
  · intro x y
    exact ((id.comp ((mF1 x).mul (mF1 y))).integral_eq).trans (H.cov_F x y)
  · intro s x y
    exact ((id.comp ((mh1 s x).mul (mF1 y))).integral_eq).trans (H.cov_hF s x y)

lemma S14_coupling_transfer_input {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ} {X' : ℝ≥0 → E4 → Ω' → ℝ} {F' : E4 → Ω' → ℝ}
    (H : IsInput χ P' X' F')
    (id : IdentDistrib (fun ω => ((fun p : ℝ≥0 × E4 => X p.1 p.2 ω), fun x => F x ω))
      (fun ω => ((fun p : ℝ≥0 × E4 => X' p.1 p.2 ω), fun x => F' x ω)) P P')
    (mX : ∀ l x, Measurable (X l x)) (mF : ∀ x, Measurable (F x))
    (cX : ∀ ω, Continuous fun p : ℝ≥0 × E4 => X p.1 p.2 ω)
    (cF : ∀ ω, Continuous fun x => F x ω) (F0 : ∀ ω, F 0 ω = 0) : IsInput χ P X F := by
  have mX1 : ∀ (l : ℝ≥0) (x : E4),
      Measurable fun w : (ℝ≥0 × E4 → ℝ) × (E4 → ℝ) => w.1 (l, x) :=
    fun l x => (measurable_pi_apply (l, x)).comp measurable_fst
  have mF1 : ∀ x : E4, Measurable fun w : (ℝ≥0 × E4 → ℝ) × (E4 → ℝ) => w.2 x :=
    fun x => (measurable_pi_apply x).comp measurable_snd
  refine ⟨⟨mX, cX, ?_, ?_, ?_⟩, ⟨mF, cF, ?_, ?_, F0, ?_⟩, ?_⟩
  · exact S14_coupling_gauss_transfer (id.comp measurable_fst) H.scale.gaussian
  · intro l x
    exact ((id.comp (mX1 l x)).integral_eq).trans (H.scale.centred l x)
  · intro l x k y
    exact ((id.comp ((mX1 l x).mul (mX1 k y))).integral_eq).trans (H.scale.covariance l x k y)
  · exact S14_coupling_gauss_transfer (id.comp measurable_snd) H.pinned.gaussian
  · intro x
    exact ((id.comp (mF1 x)).integral_eq).trans (H.pinned.centred x)
  · intro x y
    exact ((id.comp ((mF1 x).mul (mF1 y))).integral_eq).trans (H.pinned.covariance x y)
  · have i1 := id.comp (measurable_fst (α := ℝ≥0 × E4 → ℝ) (β := E4 → ℝ))
    have i2 := id.comp (measurable_snd (α := ℝ≥0 × E4 → ℝ) (β := E4 → ℝ))
    have mXp : Measurable fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω :=
      Measurable.of_eval fun p => mX _ _
    have mFp : Measurable fun ω (x : E4) => F x ω := Measurable.of_eval fun x => mF _
    have mXp' : Measurable fun ω (p : ℝ≥0 × E4) => X' p.1 p.2 ω :=
      Measurable.of_eval fun p => H.scale.measurable _ _
    have mFp' : Measurable fun ω (x : E4) => F' x ω :=
      Measurable.of_eval fun x => H.pinned.measurable _
    have h' := (indepFun_iff_map_prod_eq_prod_map_map mXp'.aemeasurable mFp'.aemeasurable).1 H.indep
    refine (indepFun_iff_map_prod_eq_prod_map_map mXp.aemeasurable mFp.aemeasurable).2 ?_
    refine (id.map_eq).trans (h'.trans ?_)
    exact congrArg₂ Measure.prod i1.map_eq.symm i2.map_eq.symm

end D4
