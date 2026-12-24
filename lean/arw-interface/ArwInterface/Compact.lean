/-
Two facts about the little Hoelder space: it is closed in the product, and the functions which
vanish at `0` and have a bounded Hoelder constant of a larger exponent are a compact set of it.
-/
import ArwInterface.SpatialModel

open Filter
open scoped Topology unitInterval BoundedContinuousFunction

namespace ArwInterface

/-- The functions which vanish at `0` with Hoelder constant `K` of exponent `γ₁`. -/
private def holderSet (γ₁ K : ℝ) : Set C(I, ℝ) :=
  {f | f 0 = 0 ∧ ∀ x y : I, |f x - f y| ≤ K * |(x : ℝ) - y| ^ γ₁}

private lemma isCompact_holderSet {γ₁ K : ℝ} (hγ : 0 < γ₁) (hK : 0 ≤ K) :
    IsCompact (holderSet γ₁ K) := by
  set e := ContinuousMap.isometryEquivBoundedOfCompact I ℝ with he
  set T : Set (I →ᵇ ℝ) := {g | g 0 = 0 ∧ ∀ x y : I, |g x - g y| ≤ K * |(x : ℝ) - y| ^ γ₁} with hT
  have hTe : holderSet γ₁ K = e.symm '' T := by
    ext f
    constructor
    · intro hf
      exact ⟨e f, hf, e.symm_apply_apply f⟩
    · rintro ⟨g, hg, rfl⟩
      exact hg
  rw [hTe]
  refine IsCompact.image ?_ e.symm.continuous
  have hclosed : IsClosed T := by
    simp only [hT, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq (continuous_eval_const (0 : I))
      continuous_const).inter (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
    exact isClosed_le (((continuous_eval_const x).sub (continuous_eval_const y)).abs) continuous_const
  refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-K) K) isCompact_Icc T hclosed
    (fun g x hg => ?_) ?_
  · have h := hg.2 x 0
    rw [hg.1, sub_zero] at h
    have h1 : |(x : ℝ) - ((0 : I) : ℝ)| ^ γ₁ ≤ 1 := by
      refine Real.rpow_le_one (abs_nonneg _) ?_ hγ.le
      rw [Set.Icc.coe_zero, sub_zero, abs_of_nonneg x.2.1]
      exact x.2.2
    exact abs_le.1 (h.trans (mul_le_of_le_one_right hK h1))
  · refine Metric.equicontinuous_of_continuity_modulus (fun d => K * d ^ γ₁) ?_ _ fun x y g => ?_
    · exact (continuous_const.mul (Real.continuous_rpow_const hγ.le)).tendsto' 0 0
        (by simp [Real.zero_rpow hγ.ne'])
    · rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
      exact g.2.2 x y

private lemma abs_coe_sub_pos {x y : I} (h : x ≠ y) : 0 < |(x : ℝ) - y| :=
  abs_pos.2 (sub_ne_zero.2 (Subtype.coe_injective.ne h))

private lemma abs_holderQuot_le {γ γ₁ K : ℝ} (hK : 0 ≤ K) (f : C(I, ℝ))
    (hf : ∀ x y : I, |f x - f y| ≤ K * |(x : ℝ) - y| ^ γ₁) (z : I × I) :
    |holderQuot γ f z| ≤ K * |(z.1 : ℝ) - z.2| ^ (γ₁ - γ) := by
  by_cases h : z.1 = z.2
  · have h0 : holderQuot γ f z = 0 := by simp [holderQuot, h]
    rw [h0, abs_zero]
    exact mul_nonneg hK (Real.rpow_nonneg (abs_nonneg _) _)
  · have hd := abs_coe_sub_pos h
    have hp := Real.rpow_pos_of_pos hd γ
    rw [holderQuot, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_assoc, ← Real.rpow_add hd,
      sub_add_cancel]
    exact hf _ _

lemma isLittleHolder_of_holder {γ γ₁ K : ℝ} (hγ : 0 < γ) (hγ₁ : γ < γ₁) (hK : 0 ≤ K)
    (f : C(I, ℝ)) (hf : ∀ x y : I, |f x - f y| ≤ K * |(x : ℝ) - y| ^ γ₁) :
    IsLittleHolder γ f := by
  unfold IsLittleHolder
  rw [continuous_iff_continuousAt]
  rintro ⟨x, y⟩
  by_cases h : x = y
  · subst h
    have h0 : holderQuot γ f (x, x) = 0 := by simp [holderQuot]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun z => ?_) (?_ : Tendsto
      (fun z : I × I => K * |(z.1 : ℝ) - z.2| ^ (γ₁ - γ)) (𝓝 (x, x)) (𝓝 0))
    · rw [Real.norm_eq_abs]
      exact abs_holderQuot_le hK f hf z
    · have hc : Continuous fun z : I × I => K * |(z.1 : ℝ) - z.2| ^ (γ₁ - γ) :=
        continuous_const.mul ((Real.continuous_rpow_const (sub_pos.2 hγ₁).le).comp (by fun_prop))
      exact hc.tendsto' (x, x) 0 (by simp [Real.zero_rpow (sub_pos.2 hγ₁).ne'])
  · have hn : Continuous fun p : I × I => f p.1 - f p.2 := by fun_prop
    have hd : Continuous fun p : I × I => |(p.1 : ℝ) - p.2| ^ γ :=
      (Real.continuous_rpow_const hγ.le).comp (by fun_prop)
    exact hn.continuousAt.div hd.continuousAt (Real.rpow_pos_of_pos (abs_coe_sub_pos h) γ).ne'

private lemma le_rpow_mul_rpow {z a b t : ℝ} (hz : 0 ≤ z) (ha : z ≤ a) (hb : z ≤ b) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) : z ≤ a ^ t * b ^ (1 - t) := by
  calc z = z ^ t * z ^ (1 - t) := by
        rw [← Real.rpow_add_of_nonneg hz ht (sub_nonneg.2 ht1), add_sub_cancel, Real.rpow_one]
    _ ≤ a ^ t * b ^ (1 - t) :=
        mul_le_mul (Real.rpow_le_rpow hz ha ht) (Real.rpow_le_rpow hz hb (sub_nonneg.2 ht1))
          (Real.rpow_nonneg hz _) (Real.rpow_nonneg (hz.trans ha) _)

private lemma abs_holderQuot_sub_le {γ γ₁ K e : ℝ} (hγ : 0 < γ) (hγ₁ : γ < γ₁) (hK : 0 ≤ K)
    (he : 0 ≤ e) (f g : C(I, ℝ))
    (hf : ∀ x y : I, |f x - f y| ≤ K * |(x : ℝ) - y| ^ γ₁)
    (hg : ∀ x y : I, |g x - g y| ≤ K * |(x : ℝ) - y| ^ γ₁)
    (hfg : ∀ x : I, |f x - g x| ≤ e) (z : I × I) :
    |holderQuot γ f z - holderQuot γ g z| ≤ (2 * K) ^ (γ / γ₁) * (2 * e) ^ (1 - γ / γ₁) := by
  by_cases h : z.1 = z.2
  · have h0 : ∀ w : C(I, ℝ), holderQuot γ w z = 0 := fun w => by simp [holderQuot, h]
    rw [h0, h0, sub_zero, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  · have hd := abs_coe_sub_pos h
    have hp := Real.rpow_pos_of_pos hd γ
    have hγ₁0 : 0 < γ₁ := hγ.trans hγ₁
    have ha : |(f z.1 - f z.2) - (g z.1 - g z.2)| ≤ 2 * K * |(z.1 : ℝ) - z.2| ^ γ₁ := by
      refine (abs_sub _ _).trans ?_
      have h1 := hf z.1 z.2
      have h2 := hg z.1 z.2
      linarith
    have hb : |(f z.1 - f z.2) - (g z.1 - g z.2)| ≤ 2 * e := by
      have e1 : (f z.1 - f z.2) - (g z.1 - g z.2) = (f z.1 - g z.1) - (f z.2 - g z.2) := by ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      have h1 := hfg z.1
      have h2 := hfg z.2
      linarith
    have key := le_rpow_mul_rpow (abs_nonneg _) ha hb (div_nonneg hγ.le hγ₁0.le)
      ((div_le_one hγ₁0).2 hγ₁.le)
    rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le,
      mul_div_cancel₀ γ hγ₁0.ne'] at key
    rw [holderQuot, holderQuot, div_sub_div_same, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact key.trans_eq (by ring)

theorem littleHolderClosed_holds : LittleHolderClosed := by
  intro γ _
  have h : (littleHolder γ : Set (C(I, ℝ) × C(I × I, ℝ)))
      = ⋂ z, {p | p.2 z = holderQuot γ p.1 z} := by
    ext p
    rw [Set.mem_iInter]
    rfl
  rw [h]
  refine isClosed_iInter fun z => isClosed_eq ((continuous_eval_const z).comp continuous_snd) ?_
  unfold holderQuot
  exact (((continuous_eval_const z.1).comp continuous_fst).sub
    ((continuous_eval_const z.2).comp continuous_fst)).div_const _

theorem holderCompact_holds : HolderCompact := by
  intro γ γ₁ K hγ hγγ₁ _ hK
  have hγ₁ : 0 < γ₁ := hγ.trans hγγ₁
  have hlh : ∀ f ∈ holderSet γ₁ K, IsLittleHolder γ f := fun f hf =>
    isLittleHolder_of_holder hγ hγγ₁ hK f hf.2
  have hval : ∀ f ∈ holderSet γ₁ K, ((toLittleHolder γ f).1.1 = f ∧
      ∀ z, (toLittleHolder γ f).1.2 z = holderQuot γ f z) := by
    intro f hf
    unfold toLittleHolder
    rw [dite_eq_left (hlh f hf)]
    exact ⟨rfl, fun _ => rfl⟩
  have heq : {h : LittleHolder γ | h.1.1 0 = 0 ∧
        ∀ x y : I, |h.1.1 x - h.1.1 y| ≤ K * |(x : ℝ) - y| ^ γ₁}
      = toLittleHolder γ '' holderSet γ₁ K := by
    ext h
    constructor
    · intro hh
      have hm : h.1.1 ∈ holderSet γ₁ K := hh
      refine ⟨h.1.1, hm, Subtype.ext (Prod.ext (hval _ hm).1 (ContinuousMap.ext fun z => ?_))⟩
      rw [(hval _ hm).2 z, h.2 z]
    · rintro ⟨f, hf, rfl⟩
      rw [Set.mem_ofPred_eq, (hval f hf).1]
      exact hf
  rw [heq]
  refine (isCompact_holderSet hγ₁ hK).image_of_continuousOn fun f hf => ?_
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have ht1 : γ / γ₁ < 1 := (div_lt_one hγ₁).2 hγγ₁
  have hlim : Tendsto (fun g : C(I, ℝ) =>
      max (dist g f) ((2 * K) ^ (γ / γ₁) * (2 * dist g f) ^ (1 - γ / γ₁)))
      (𝓝[holderSet γ₁ K] f) (𝓝 0) := by
    have hdist : Continuous fun g : C(I, ℝ) => dist g f := continuous_id.dist continuous_const
    have hc : Continuous fun g : C(I, ℝ) =>
        max (dist g f) ((2 * K) ^ (γ / γ₁) * (2 * dist g f) ^ (1 - γ / γ₁)) :=
      hdist.max (continuous_const.mul
        ((Real.continuous_rpow_const (sub_pos.2 ht1).le).comp (continuous_const.mul hdist)))
    exact (hc.tendsto' f 0 (by simp [Real.zero_rpow (sub_pos.2 ht1).ne'])).mono_left
      nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (eventually_mem_nhdsWithin.mono fun g hg => ?_) hlim
  rw [Subtype.dist_eq, Prod.dist_eq, (hval g hg).1, (hval f hf).1]
  refine max_le_max le_rfl ((ContinuousMap.dist_le (mul_nonneg
    (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (mul_nonneg zero_le_two dist_nonneg) _))).2 fun z => ?_)
  rw [Real.dist_eq, (hval g hg).2 z, (hval f hf).2 z]
  refine abs_holderQuot_sub_le hγ hγγ₁ hK dist_nonneg g f hg.2 hf.2 (fun x => ?_) z
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist x

end ArwInterface
