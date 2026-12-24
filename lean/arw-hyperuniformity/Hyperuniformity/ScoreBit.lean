/-
Facts for `eq:score` (lower.tex l.520-527): the drive and the forced jump are measurable, a site
whose last bit is zero is not forced, and the mean is split by a new draw of one bit.
-/
import Hyperuniformity.CovMoments
import Hyperuniformity.ForcedIdentity
import Hyperuniformity.PushMeasure

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys)

/-! ### Measurability -/

lemma score_measurable_newBit (i : S.V) (m : ℤ) (g : Env S.A → Bool) (hg : Measurable g) :
    Measurable fun ω : Env S.A =>
      ((ω.1, Function.update ω.2 i (Function.update (ω.2 i) m (g ω))) : Env S.A) := by
  refine measurable_fst.prodMk
    (measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun k => ?_)
  simp only [Function.update_apply]
  split_ifs with hj
  · simp only [Function.update_apply]
    split_ifs
    · exact hg
    · exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd)
  · exact (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_snd)

lemma score_measurable_bit (i : S.V) (m : ℤ) : Measurable fun ω : Env S.A => ω.2 i m :=
  (measurable_pi_apply m).comp ((measurable_pi_apply i).comp measurable_snd)

lemma score_measurable_after (h : S.V → ℕ) : Measurable (S.after h) := by
  have hz : Measurable fun ω => S.net.zL ω (S.int h) :=
    (AllMeasurable_holds S.net).2.2.2.1 _
  have hshift : Measurable fun p : ((S.V → ℤ) × (S.V → ℤ)) × Env S.A =>
      shift p.1.1 p.1.2 p.2 :=
    measurable_from_prod_countable_right fun q => S.measurable_shift q.1 q.2
  have hdL : Measurable fun p : (S.V → ℤ) × Env S.A => dL p.2.2 p.1 :=
    measurable_from_prod_countable_right fun z => AllMeas.measurable_dL z
  exact hshift.comp (((hdL.comp (hz.prodMk measurable_id)).prodMk hz).prodMk measurable_id)

lemma score_measurable_forcedBits (i : S.V) : Measurable (S.forcedBits i) := by
  have hflip : Measurable (flipBit (A := S.A) i) :=
    S.score_measurable_newBit i 0 _
      ((measurable_of_finite fun b : Bool => !b).comp (S.score_measurable_bit i 0))
  have he : Measurable (S.forcedEnv i) := (S.measurable_shift _ _).comp hflip
  have hz : Measurable (S.forcedZ i) := by
    have h1 : Measurable fun p : (S.V → ℤ) × Env S.A => S.net.zL (S.forcedEnv i p.2) p.1 :=
      measurable_from_prod_countable_right fun t =>
        ((AllMeasurable_holds S.net).2.2.2.1 t).comp he
    have hd : Measurable (S.delivered i) :=
      (measurable_of_finite fun a : S.A i => fun k : S.V =>
        if S.net.head i a = some k then (1 : ℤ) else 0).comp
        ((measurable_pi_apply 1).comp ((measurable_pi_apply i).comp measurable_fst))
    have e : S.forcedZ i = (fun p : (S.V → ℤ) × Env S.A => S.net.zL (S.forcedEnv i p.2) p.1)
        ∘ fun ω => (S.delivered i ω, ω) := rfl
    rw [e]
    exact h1.comp (hd.prodMk measurable_id)
  have hev : Measurable fun p : (ℤ → Bool) × ℤ => p.1 p.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  unfold forcedBits
  refine Measurable.ite ((measurableSet_singleton true).preimage (S.score_measurable_bit i 0))
    (measurable_pi_iff.2 fun k => ?_) S.measurable_bits0
  exact hev.comp (((measurable_pi_apply k).comp (measurable_snd.comp he)).prodMk
    ((measurable_pi_apply k).comp hz))

/-! ### A site which has read a zero -/

lemma score_bits0_after (h : S.V → ℕ) (ω : Env S.A) :
    bits0 (S.after h ω) = S.finalBits h ω := by
  funext k
  change ω.2 k (S.arrivals h ω k + 0) = ω.2 k (S.arrivals h ω k)
  rw [add_zero]

/-- If the last bit read at `i` is zero, there is no sleeper to force. -/
lemma score_forced_after_of_false (h : S.V → ℕ) (i : S.V) (ω : Env S.A)
    (hb : ω.2 i (S.arrivals h ω i) = false) :
    S.forcedBits i (S.after h ω) = S.finalBits h ω := by
  have h0 : (S.after h ω).2 i 0 = false := (congrFun (S.score_bits0_after h ω) i).trans hb
  unfold forcedBits
  rw [ite_eq_right (by rw [h0]; simp), S.score_bits0_after]

/-! ### Drawing the bit again -/

lemma score_integral_split [IsProbabilityMeasure S.law] (hGm : MeasurableSet S.net.Gev)
    (i : S.V) (m : ℕ) (hm : 1 ≤ m) (H : Env S.A → ℝ) (hH : Measurable H) (C : ℝ)
    (hC : ∀ ω, |H ω| ≤ C) :
    ∫ ω, H ω ∂S.law = S.s i * ∫ ω, H (S.setBit i m true ω) ∂S.law
      + (1 - S.s i) * ∫ ω, H (S.setBit i m false ω) ∂S.law := by
  have hset : ∀ c, Measurable (S.setBit i m c) := fun c =>
    S.score_measurable_newBit i m _ measurable_const
  have key : ∀ c : Bool, ∫ ω, H ω * (if ω.2 i m = c then 1 else 0) ∂S.law
      = (if c then S.s i else 1 - S.s i) * ∫ ω, H (S.setBit i m c ω) ∂S.law := by
    intro c
    have h1 := S.integral_redraw hGm i m hm (fun ω => H (S.setBit i m c ω))
      (hH.comp (hset c)) (fun c' ω => by simp [setBit]) (fun b => if b = c then 1 else 0)
    have e : (fun ω => H (S.setBit i m c ω) * (if ω.2 i m = c then (1 : ℝ) else 0))
        = fun ω => H ω * (if ω.2 i m = c then 1 else 0) := by
      funext ω
      split_ifs with hc
      · rw [← hc, show S.setBit i m (ω.2 i m) ω = ω by simp [setBit]]
      · simp
    rw [e] at h1
    rw [h1, mul_comm]
    cases c <;> simp
  have hint : ∀ c : Bool,
      Integrable (fun ω => H ω * (if ω.2 i m = c then (1 : ℝ) else 0)) S.law := by
    intro c
    refine Integrable.of_bound (hH.mul ((measurable_of_finite fun b : Bool =>
      if b = c then (1 : ℝ) else 0).comp (S.score_measurable_bit i m))).aestronglyMeasurable C
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hC ω)
    split_ifs <;> simp
  have e : (fun ω => H ω) = fun ω => H ω * (if ω.2 i m = true then 1 else 0)
      + H ω * (if ω.2 i m = false then 1 else 0) := by
    funext ω
    cases ω.2 i m <;> simp
  conv_lhs => rw [e]
  rw [integral_add (hint true) (hint false), key true, key false]
  rfl

end Sys

end ArwLower
