/-
A continuous solution of `-½ U'' = g` in the weak sense, with `g` bounded and measurable, is an
affine function minus the second primitive of `2 g`.
-/
import PairedD1.Density.LimitStatements
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

private lemma margin {a b : ℝ} (hab : a < b) {K : Set ℝ} (hK : IsCompact K)
    (h : K ⊆ Set.Ioo a b) : ∃ c d, a < c ∧ c ≤ d ∧ d < b ∧ K ⊆ Set.Ioo c d := by
  rcases K.eq_empty_or_nonempty with h0 | h0
  · exact ⟨(a + b) / 2, (a + b) / 2, by linarith, le_rfl, by linarith, by simp [h0]⟩
  obtain ⟨l, hl, hmin⟩ := hK.exists_isLeast h0
  obtain ⟨u, hu, hmax⟩ := hK.exists_isGreatest h0
  have h1 := h hl
  have h2 := h hu
  have h3 : l ≤ u := hmax hl
  refine ⟨(a + l) / 2, (u + b) / 2, by linarith [h1.1], by linarith, by linarith [h2.2],
    fun x hx => ?_⟩
  have h4 : l ≤ x := hmin hx
  have h5 : x ≤ u := hmax hx
  exact ⟨by linarith [h1.1], by linarith [h2.2]⟩

private lemma integrable_mul {a b : ℝ} {V ψ : ℝ → ℝ} (hV : ContinuousOn V (Set.Ioo a b))
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Set.Ioo a b) :
    Integrable (fun x => V x * ψ x) := by
  have h : IntegrableOn (fun x => V x * ψ x) (tsupport ψ) :=
    ((hV.mono hs).mul hψ.continuousOn).integrableOn_compact hc
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h
  exact subset_tsupport ψ (right_ne_zero_of_mul hx)

/-- A function with vanishing zeroth and first moments is a second derivative. -/
private lemma second_primitive {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Set.Ioo a b) (h0 : ∫ x, φ x = 0)
    (h1 : ∫ x, x * φ x = 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioo a b ∧
      deriv (deriv f) = φ := by
  obtain ⟨c, d, hac, hcd, hdb, hsub⟩ := margin hab hc hs
  have hz : ∀ t, t ≤ c ∨ d ≤ t → φ t = 0 := by
    intro t ht
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hsub h
    rcases ht with ht | ht
    · exact absurd this.1 (not_lt.2 ht)
    · exact absurd this.2 (not_lt.2 ht)
  have hsupp : Function.support φ ⊆ Set.Ioc c d := fun t ht =>
    Set.Ioo_subset_Ioc_self (hsub (subset_tsupport φ ht))
  set F : ℝ → ℝ := fun x => ∫ t in c..x, φ t with hF
  have hFd : ∀ x, HasDerivAt F (φ x) x := fun x => (hφ.integral_hasStrictDerivAt c x).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hFd x).continuousAt
  have hF0 : ∀ x, x ≤ c → F x = 0 := by
    intro x hx
    refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans (by simp)
    rw [Set.uIcc_of_ge hx] at ht
    exact hz t (Or.inl ht.2)
  have hsupp' : ∀ x, d ≤ x → Function.support φ ⊆ Set.Ioc c x := fun x hx =>
    hsupp.trans (Set.Ioc_subset_Ioc_right hx)
  have hF1 : ∀ x, d ≤ x → F x = 0 := fun x hx =>
    (intervalIntegral.integral_eq_integral_of_support_subset (hsupp' x hx)).trans h0
  set f : ℝ → ℝ := fun x => ∫ t in c..x, F t with hf
  have hfd : ∀ x, HasDerivAt f (F x) x := fun x => (hFc.integral_hasStrictDerivAt c x).hasDerivAt
  have hf0 : ∀ x, x ≤ c → f x = 0 := by
    intro x hx
    refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans (by simp)
    rw [Set.uIcc_of_ge hx] at ht
    exact hF0 t ht.2
  have hfcd : ∫ t in c..d, F t = 0 := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := c) (b := d) (u := F)
      (v := fun t => t) (u' := φ) (v' := fun _ => 1) (fun x _ => hFd x)
      (fun x _ => hasDerivAt_id x) (hφ.intervalIntegrable _ _) intervalIntegrable_const
    have h2 : ∫ t in c..d, φ t * t = 0 := by
      rw [intervalIntegral.integral_eq_integral_of_support_subset]
      · simp_rw [mul_comm (φ _)]
        exact h1
      · exact (Function.support_mul_subset_left _ _).trans hsupp
    simpa [hF1 d le_rfl, hF0 c le_rfl, h2] using h
  have hf1 : ∀ x, d ≤ x → f x = 0 := by
    intro x hx
    show ∫ t in c..x, F t = 0
    rw [← intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable c d)
      (hFc.intervalIntegrable d x), hfcd, zero_add]
    refine (intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_).trans (by simp)
    rw [Set.uIcc_of_le hx] at ht
    exact hF1 t ht.1
  have hfsupp : Function.support f ⊆ Set.Icc c d := by
    intro x hx
    constructor
    · by_contra h
      exact hx (hf0 x (le_of_not_ge h))
    · by_contra h
      exact hx (hf1 x (le_of_not_ge h))
  have hfts : tsupport f ⊆ Set.Icc c d := closure_minimal hfsupp isClosed_Icc
  have e1 : deriv f = F := funext fun x => (hfd x).deriv
  have e2 : deriv F = φ := funext fun x => (hFd x).deriv
  refine ⟨f, ?_, HasCompactSupport.of_support_subset_isCompact isCompact_Icc hfsupp,
    hfts.trans (Set.Icc_subset_Ioo hac hdb), by rw [e1, e2]⟩
  have hF2 : ContDiff ℝ 1 F :=
    contDiff_one_iff_deriv.2 ⟨fun x => (hFd x).differentiableAt, e2 ▸ hφ⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x => (hfd x).differentiableAt, by simp, e1 ▸ hF2⟩

/-- A continuous function with `V'' = 0` in the weak sense is affine. -/
private lemma affine_of_weak {a b : ℝ} (hab : a < b) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Set.Ioo a b))
    (h : ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ Set.Ioo a b →
      ∫ x, V x * deriv (deriv f) x = 0) :
    ∃ p q : ℝ, ∀ x ∈ Set.Ioo a b, V x = p + q * x := by
  let B : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  set φ₀ : ℝ → ℝ := B.normed volume with hφ₀
  have h0d : ContDiff ℝ (⊤ : ℕ∞) φ₀ := B.contDiff_normed
  have h0c : HasCompactSupport φ₀ := B.hasCompactSupport_normed
  have h0s : tsupport φ₀ ⊆ Set.Ioo a b := by
    rw [hφ₀, B.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    have h2 := abs_le.1 hx
    change -((b - a) / 4) ≤ x - (a + b) / 2 ∧ x - (a + b) / 2 ≤ (b - a) / 4 at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have h0i : ∫ x, φ₀ x = 1 := B.integral_normed
  set φ₁ : ℝ → ℝ := fun x => -deriv φ₀ x with hφ₁
  have h0c1 : Continuous (deriv φ₀) := h0d.continuous_deriv (by simp)
  have h0diff : ∀ x, HasDerivAt φ₀ (deriv φ₀ x) x := fun x =>
    (h0d.differentiable (by simp) x).hasDerivAt
  have h1c : HasCompactSupport φ₁ := h0c.deriv.neg
  have h1cont : Continuous φ₁ := h0c1.neg
  have h1s : tsupport φ₁ ⊆ Set.Ioo a b := by
    have : tsupport φ₁ = tsupport (deriv φ₀) := tsupport_neg _
    rw [this]
    exact tsupport_deriv_subset.trans h0s
  have i0 : Integrable φ₀ := h0d.continuous.integrable_of_hasCompactSupport h0c
  have i0' : Integrable (deriv φ₀) := h0c1.integrable_of_hasCompactSupport h0c.deriv
  have it0 : Integrable (fun x => x * φ₀ x) :=
    (continuous_id.mul h0d.continuous).integrable_of_hasCompactSupport h0c.mul_left
  have it0' : Integrable (fun x => x * deriv φ₀ x) :=
    (continuous_id.mul h0c1).integrable_of_hasCompactSupport h0c.deriv.mul_left
  have h1i : ∫ x, φ₁ x = 0 := by
    simp only [hφ₁, integral_neg, neg_eq_zero]
    exact integral_eq_zero_of_hasDerivAt_of_integrable h0diff i0' i0
  have h1m : ∫ x, x * φ₁ x = 1 := by
    have h2 : ∫ x, (φ₀ x + x * deriv φ₀ x) = 0 := by
      refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => x * φ₀ x)
        (fun x => ?_) (i0.add it0') it0
      have h3 := (hasDerivAt_id x).mul (h0diff x)
      rwa [one_mul] at h3
    rw [integral_add i0 it0', h0i] at h2
    simp only [hφ₁, mul_neg, integral_neg]
    linarith
  set m : ℝ := ∫ x, x * φ₀ x with hm
  set I₀ : ℝ := ∫ x, V x * φ₀ x with hI₀
  set I₁ : ℝ := ∫ x, V x * φ₁ x with hI₁
  refine ⟨I₀ - m * I₁, I₁, ?_⟩
  set W : ℝ → ℝ := fun x => V x - (I₀ - m * I₁ + I₁ * x) with hW
  have hWc : ContinuousOn W (Set.Ioo a b) :=
    hV.sub (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Set.Ioo a b → ∫ x, g x • W x = 0 := by
    intro g hgd hgc hgs
    have hg : Continuous g := hgd.continuous
    have ig : Integrable g := hg.integrable_of_hasCompactSupport hgc
    have itg : Integrable (fun x => x * g x) :=
      (continuous_id.mul hg).integrable_of_hasCompactSupport hgc.mul_left
    set α : ℝ := ∫ x, g x with hα
    set β : ℝ := (∫ x, x * g x) - α * m with hβ
    set ψ : ℝ → ℝ := fun x => g x - α * φ₀ x - β * φ₁ x with hψ
    have i1 : Integrable φ₁ := h1cont.integrable_of_hasCompactSupport h1c
    have it1 : Integrable (fun x => x * φ₁ x) :=
      (continuous_id.mul h1cont).integrable_of_hasCompactSupport h1c.mul_left
    have hψc : Continuous ψ :=
      (hg.sub (continuous_const.mul h0d.continuous)).sub (continuous_const.mul h1cont)
    have hK : IsCompact (tsupport g ∪ tsupport φ₀ ∪ tsupport φ₁) :=
      (IsCompact.union hgc h0c).union h1c
    have hψsupp : Function.support ψ ⊆ tsupport g ∪ tsupport φ₀ ∪ tsupport φ₁ := by
      intro x hx
      by_contra hn
      simp only [Set.mem_union, not_or] at hn
      apply hx
      simp [hψ, image_eq_zero_of_notMem_tsupport hn.1.1,
        image_eq_zero_of_notMem_tsupport hn.1.2, image_eq_zero_of_notMem_tsupport hn.2]
    have hψK : tsupport ψ ⊆ tsupport g ∪ tsupport φ₀ ∪ tsupport φ₁ :=
      closure_minimal hψsupp hK.isClosed
    have hψcs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact hK hψsupp
    have hψs : tsupport ψ ⊆ Set.Ioo a b :=
      hψK.trans (Set.union_subset (Set.union_subset hgs h0s) h1s)
    have hψ0 : ∫ x, ψ x = 0 := by
      simp only [hψ]
      rw [integral_sub (by exact ig.sub (i0.const_mul α)) (i1.const_mul β),
        integral_sub ig (i0.const_mul α), integral_const_mul, integral_const_mul, h0i, h1i, ← hα]
      ring
    have hψ1 : ∫ x, x * ψ x = 0 := by
      have e : (fun x => x * ψ x)
          = fun x => x * g x - α * (x * φ₀ x) - β * (x * φ₁ x) := by
        funext x
        simp only [hψ]
        ring
      rw [e, integral_sub (by exact itg.sub (it0.const_mul α)) (it1.const_mul β),
        integral_sub itg (it0.const_mul α), integral_const_mul, integral_const_mul, h1m, ← hm, hβ]
      ring
    obtain ⟨f, hf2, hfc, hfs, hfe⟩ := second_primitive hab hψc hψcs hψs hψ0 hψ1
    have hVψ := h f hf2 hfc hfs
    rw [hfe] at hVψ
    have jg := integrable_mul hV hg hgc hgs
    have j0 := integrable_mul hV h0d.continuous h0c h0s
    have j1 := integrable_mul hV h1cont h1c h1s
    have e : (fun x => V x * ψ x)
        = fun x => V x * g x - α * (V x * φ₀ x) - β * (V x * φ₁ x) := by
      funext x
      simp only [hψ]
      ring
    rw [e, integral_sub (by exact jg.sub (j0.const_mul α)) (j1.const_mul β),
      integral_sub jg (j0.const_mul α), integral_const_mul, integral_const_mul, ← hI₀,
      ← hI₁] at hVψ
    have e' : (fun x => g x • W x)
        = fun x => V x * g x - (I₀ - m * I₁) * g x - I₁ * (x * g x) := by
      funext x
      simp only [hW, smul_eq_mul]
      ring
    rw [e', integral_sub (by exact jg.sub (ig.const_mul _)) (itg.const_mul I₁),
      integral_sub jg (ig.const_mul _), integral_const_mul, integral_const_mul, ← hα]
    have e3 : ∫ x, x * g x = β + α * m := by rw [hβ]; ring
    rw [e3]
    linear_combination hVψ
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hWc.locallyIntegrableOn (μ := volume) measurableSet_Ioo) key
  have heq : Set.EqOn W (fun _ => 0) (Set.Ioo a b) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo hWc continuousOn_const
    exact (ae_restrict_iff' measurableSet_Ioo).2 hae
  intro x hx
  have := heq hx
  simp only [hW] at this
  linarith

/-- A bounded measurable function is locally integrable. -/
lemma WeakConvex_locInt {g : ℝ → ℝ} {K : ℝ} (hg : Measurable g) (hK : ∀ x, |g x| ≤ K) :
    LocallyIntegrable g volume :=
  (locallyIntegrable_const K).mono hg.aestronglyMeasurable
    (ae_of_all _ fun x => (hK x).trans (le_abs_self K))

/-- A bounded measurable function is integrable on every interval. -/
lemma WeakConvex_intble {g : ℝ → ℝ} {K : ℝ} (hg : Measurable g) (hK : ∀ x, |g x| ≤ K)
    (u v : ℝ) : IntervalIntegrable g volume u v :=
  ((WeakConvex_locInt hg hK).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/-- The representation of a weak solution of `-½ U'' = g`. -/
theorem WeakConvex_repr {a b K : ℝ} (hab : a < b) {U g : ℝ → ℝ}
    (hU : ContinuousOn U (Set.Ioo a b)) (hg : Measurable g) (hK : ∀ x, |g x| ≤ K)
    (hw : WeakEq a b U g) (m : ℝ) :
    ∃ p q : ℝ, ∀ x ∈ Set.Ioo a b, U x = p + q * x - ∫ t in m..x, 2 * ∫ s in m..t, g s := by
  have hgl := WeakConvex_locInt hg hK
  have hgi := WeakConvex_intble hg hK
  set G : ℝ → ℝ := fun t => ∫ s in m..t, g s with hG
  have hGc : Continuous G := intervalIntegral.continuous_primitive hgi m
  have hGc2 : Continuous (fun t => 2 * G t) := continuous_const.mul hGc
  set H : ℝ → ℝ := fun x => ∫ t in m..x, 2 * G t with hH
  have hHd : ∀ x, HasDerivAt H (2 * G x) x := fun x =>
    (hGc2.integral_hasStrictDerivAt m x).hasDerivAt
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun x => (hHd x).continuousAt
  suffices h : ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ Set.Ioo a b →
      ∫ x, (U x + H x) * deriv (deriv f) x = 0 by
    obtain ⟨p, q, hpq⟩ := affine_of_weak (V := fun x => U x + H x) hab
      (hU.add hHc.continuousOn) h
    refine ⟨p, q, fun x hx => ?_⟩
    change U x = p + q * x - H x
    linarith [hpq x hx]
  intro f hf hfc hfs
  obtain ⟨c, d, hac, hcd, hdb, hsub⟩ := margin hab hfc hfs
  have hf' : ContDiff ℝ 1 (deriv f) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hf
    exact hf.2.2
  have hfdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hf'c : Continuous (deriv f) := hf'.continuous
  have hf''c : Continuous (deriv (deriv f)) := hf'.continuous_deriv le_rfl
  have ts1 : tsupport (deriv f) ⊆ tsupport f := tsupport_deriv_subset
  have ts2 : tsupport (deriv (deriv f)) ⊆ tsupport f := tsupport_deriv_subset.trans ts1
  have vanish : ∀ φ : ℝ → ℝ, tsupport φ ⊆ tsupport f → ∀ t, t ≤ c ∨ d ≤ t → φ t = 0 := by
    intro φ hφ t ht
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hsub (hφ h)
    rcases ht with ht | ht
    · exact absurd this.1 (not_lt.2 ht)
    · exact absurd this.2 (not_lt.2 ht)
  have f0 := vanish f subset_rfl
  have f1 := vanish (deriv f) ts1
  have hint : ∫ x, H x * deriv (deriv f) x = 2 * ∫ x, g x * f x := by
    have s1 : Function.support (fun x => H x * deriv (deriv f) x) ⊆ Set.Ioc c d := fun x hx =>
      Set.Ioo_subset_Ioc_self (hsub (ts2 (subset_tsupport _ (right_ne_zero_of_mul hx))))
    have s2 : Function.support (fun x => g x * f x) ⊆ Set.Ioc c d := fun x hx =>
      Set.Ioo_subset_Ioc_self (hsub (subset_tsupport _ (right_ne_zero_of_mul hx)))
    rw [← intervalIntegral.integral_eq_integral_of_support_subset s1,
      ← intervalIntegral.integral_eq_integral_of_support_subset s2]
    have p1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := c) (b := d) (u := H)
      (v := deriv f) (u' := fun t => 2 * G t) (v' := deriv (deriv f)) (fun x _ => hHd x)
      (fun x _ => (hf'.differentiable (by simp) x).hasDerivAt) (hGc2.intervalIntegrable _ _)
      (hf''c.intervalIntegrable _ _)
    rw [f1 c (Or.inl le_rfl), f1 d (Or.inr le_rfl), mul_zero, mul_zero, sub_zero,
      zero_sub] at p1
    set Gc : ℝ → ℝ := fun t => ∫ s in c..t, g s with hGcdef
    have hsplit : ∀ t, G t = G c + Gc t := fun t =>
      (intervalIntegral.integral_add_adjacent_intervals (hgi m c) (hgi c t)).symm
    have acG : AbsolutelyContinuousOnInterval Gc c d :=
      (hgi c d).absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
    have acf : AbsolutelyContinuousOnInterval f c d :=
      (hf.of_le one_le_two).contDiffOn.absolutelyContinuousOnInterval
    have p2 := acG.integral_mul_deriv_eq_deriv_mul acf
    rw [f0 c (Or.inl le_rfl), f0 d (Or.inr le_rfl), mul_zero, mul_zero, sub_zero,
      zero_sub] at p2
    have p3 : ∫ x in c..d, deriv Gc x * f x = ∫ x in c..d, g x * f x := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hgl] with x hx _
      rw [show deriv Gc x = g x from (hx c).deriv]
    have p4 : ∫ x in c..d, deriv f x = 0 := by
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hfdiff x)
        (hf'c.intervalIntegrable _ _), f0 c (Or.inl le_rfl), f0 d (Or.inr le_rfl), sub_zero]
    have hGcc : Continuous Gc := intervalIntegral.continuous_primitive hgi c
    have p5 : ∫ x in c..d, 2 * G x * deriv f x = 2 * ∫ x in c..d, Gc x * deriv f x := by
      have e : (fun x => 2 * G x * deriv f x)
          = fun x => 2 * G c * deriv f x + 2 * (Gc x * deriv f x) := by
        funext x
        rw [hsplit x]
        ring
      have j1 : IntervalIntegrable (fun x => 2 * G c * deriv f x) volume c d :=
        (continuous_const.mul hf'c).intervalIntegrable _ _
      have j2 : IntervalIntegrable (fun x => 2 * (Gc x * deriv f x)) volume c d :=
        (continuous_const.mul (hGcc.mul hf'c)).intervalIntegrable _ _
      rw [e, intervalIntegral.integral_add j1 j2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, p4, mul_zero, zero_add]
    rw [p1, p5, p2, p3]
    ring
  have j1 := integrable_mul hU hf''c hfc.deriv.deriv (ts2.trans hfs)
  have j2 := integrable_mul (a := a) (b := b) hHc.continuousOn hf''c hfc.deriv.deriv
    (ts2.trans hfs)
  have e : (fun x => (U x + H x) * deriv (deriv f) x)
      = fun x => U x * deriv (deriv f) x + H x * deriv (deriv f) x := by
    funext x
    ring
  rw [e, integral_add j1 j2, hint]
  linarith [hw f hf hfc hfs]

end ArwPaired
