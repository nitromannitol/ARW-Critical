/-
The unit function. Let `dz` be continuous and nonnegative on the positive reals, with `dz 1 = 1`
and `dz r ≤ √r`. Then `q s = sup_{r > 0} P (s, r) dz r` equals one at one, is positive, lies
between `dz` and the square root, satisfies the two ratio bounds with the exponents `9/20` and
`11/20`, is continuous, and each supremum is attained at a point `r` where `dz r = q r`.

The proof rests on the inequality `P (s, t) P (t, r) ≤ P (s, r)` and on the bound
`P (s, r) √r ≤ √s`, which makes the product small near zero and near infinity.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Lengths.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Lengths

/-- The profile `x ↦ min (x ^ (9/20)) (x ^ (11/20))` is continuous; `P (s, r)` is its value
at `s / r`. -/
private lemma contF : Continuous fun x : ℝ => min (x ^ (9 / 20 : ℝ)) (x ^ (11 / 20 : ℝ)) :=
  (Real.continuous_rpow_const (by norm_num)).min (Real.continuous_rpow_const (by norm_num))

/-- `P` is positive at positive arguments. -/
private lemma pfun_pos {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : 0 < Pfun s r := by
  have hx : 0 < s / r := div_pos hs hr
  exact lt_min (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _)

/-- `P (s, s) = 1`. -/
private lemma pfun_self {s : ℝ} (hs : 0 < s) : Pfun s s = 1 := by
  simp [Pfun, div_self hs.ne']

/-- The profile is supermultiplicative: `P (s, t) P (t, r) ≤ P (s, r)`. -/
private lemma pfun_mul_le {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    Pfun s t * Pfun t r ≤ Pfun s r := by
  have hx : 0 ≤ s / t := (div_pos hs ht).le
  have hy : 0 ≤ t / r := (div_pos ht hr).le
  have hxy : s / r = s / t * (t / r) := by
    rw [div_mul_div_comm, mul_comm s t, mul_div_mul_left _ _ ht.ne']
  have hm : 0 ≤ min ((t / r) ^ (9 / 20 : ℝ)) ((t / r) ^ (11 / 20 : ℝ)) :=
    le_min (Real.rpow_nonneg hy _) (Real.rpow_nonneg hy _)
  unfold Pfun
  rw [hxy, Real.mul_rpow hx hy, Real.mul_rpow hx hy]
  exact le_min (mul_le_mul (min_le_left _ _) (min_le_left _ _) hm (Real.rpow_nonneg hx _))
    (mul_le_mul (min_le_right _ _) (min_le_right _ _) hm (Real.rpow_nonneg hx _))

/-- With `x = s / r`, one has `P (s, r) √r = √s min (x ^ (-1/20)) (x ^ (1/20))`. -/
private lemma pfun_mul_sqrt {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Pfun s r * √r = √s * min ((s / r) ^ (-(1 / 20) : ℝ)) ((s / r) ^ (1 / 20 : ℝ)) := by
  have hx : 0 < s / r := div_pos hs hr
  have hs' : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hsq : √r = √s * (s / r) ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg_eq_inv_rpow, inv_div, ← Real.sqrt_eq_rpow, Real.sqrt_div hr.le]
    field_simp
  rw [hsq, Pfun, mul_left_comm, min_mul_of_nonneg _ _ (Real.rpow_nonneg hx.le _),
    ← Real.rpow_add hx, ← Real.rpow_add hx]
  norm_num

/-- `P (s, r) √r ≤ √s`. -/
private lemma pfun_mul_sqrt_le {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : Pfun s r * √r ≤ √s := by
  rw [pfun_mul_sqrt hs hr]
  have hx : 0 < s / r := div_pos hs hr
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
  rcases le_total (s / r) 1 with h | h
  · exact (min_le_right _ _).trans (Real.rpow_le_one hx.le h (by norm_num))
  · exact (min_le_left _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num))

/-- If `P (s, r) √r ≥ c > 0`, then `r` lies in a compact interval of positive reals that
depends only on `s` and `c`. -/
private lemma mem_Icc_of_le {s r c : ℝ} (hs : 0 < s) (hr : 0 < r) (hc : 0 < c)
    (h : c ≤ Pfun s r * √r) :
    r ∈ Icc (s * (c / √s) ^ (20 : ℝ)) (s / (c / √s) ^ (20 : ℝ)) := by
  have hx : 0 < s / r := div_pos hs hr
  have hss : 0 < √s := Real.sqrt_pos.2 hs
  have ha : 0 < c / √s := div_pos hc hss
  have hb : 0 < (c / √s) ^ (20 : ℝ) := Real.rpow_pos_of_pos ha _
  rw [pfun_mul_sqrt hs hr] at h
  have h' : c / √s ≤ min ((s / r) ^ (-(1 / 20) : ℝ)) ((s / r) ^ (1 / 20 : ℝ)) := by
    rw [div_le_iff₀ hss, mul_comm]
    exact h
  have h1 := Real.rpow_le_rpow ha.le (h'.trans (min_le_left _ _)) (by norm_num : (0 : ℝ) ≤ 20)
  have h2 := Real.rpow_le_rpow ha.le (h'.trans (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 20)
  rw [← Real.rpow_mul hx.le, show (-(1 / 20) : ℝ) * 20 = -1 by norm_num, Real.rpow_neg_one,
    inv_div, le_div_iff₀ hs] at h1
  rw [← Real.rpow_mul hx.le, show (1 / 20 : ℝ) * 20 = 1 by norm_num, Real.rpow_one,
    le_div_iff₀ hr] at h2
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ hb]
  linarith

/-- The set in the supremum defining `q s` is bounded above by `√s`. -/
private lemma bdd {dz : ℝ → ℝ} (hle : ∀ s : ℝ, 0 < s → dz s ≤ √s) {s : ℝ} (hs : 0 < s) :
    BddAbove ((fun r => Pfun s r * dz r) '' Ioi 0) := by
  refine ⟨√s, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact (mul_le_mul_of_nonneg_left (hle r hr) (pfun_pos hs hr).le).trans
    (pfun_mul_sqrt_le hs hr)

private lemma le_qOf {dz : ℝ → ℝ} (hle : ∀ s : ℝ, 0 < s → dz s ≤ √s) {s r : ℝ} (hs : 0 < s)
    (hr : 0 < r) : Pfun s r * dz r ≤ qOf dz s :=
  le_csSup (bdd hle hs) (mem_image_of_mem _ hr)

private lemma qOf_le {dz : ℝ → ℝ} {s M : ℝ} (h : ∀ r : ℝ, 0 < r → Pfun s r * dz r ≤ M) :
    qOf dz s ≤ M := by
  refine csSup_le (nonempty_Ioi.image _) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr

/-- `P (s, t) q t ≤ q s`. -/
private lemma pfun_mul_qOf_le {dz : ℝ → ℝ} (hnn : ∀ s : ℝ, 0 < s → 0 ≤ dz s)
    (hle : ∀ s : ℝ, 0 < s → dz s ≤ √s) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Pfun s t * qOf dz t ≤ qOf dz s := by
  have hp := pfun_pos hs ht
  rw [← le_div_iff₀' hp]
  refine qOf_le fun r hr => ?_
  rw [le_div_iff₀' hp, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (pfun_mul_le hs ht hr) (hnn r hr)).trans (le_qOf hle hs hr)

/-- `q` is continuous: near `t` it lies between `P (s, t) q t` and `q t / P (t, s)`. -/
private lemma cont_qOf {dz : ℝ → ℝ} (hnn : ∀ s : ℝ, 0 < s → 0 ≤ dz s)
    (hle : ∀ s : ℝ, 0 < s → dz s ≤ √s) : ContinuousOn (qOf dz) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  have hlo : Tendsto (fun s => Pfun s t * qOf dz t) (𝓝 t) (𝓝 (Pfun t t * qOf dz t)) :=
    ((contF.tendsto _).comp (tendsto_id.div_const t)).mul_const _
  have hup : Tendsto (fun s => qOf dz t / Pfun t s) (𝓝 t) (𝓝 (qOf dz t / Pfun t t)) := by
    have hg : ContinuousAt (fun s : ℝ => t / s) t :=
      continuousAt_const.div continuousAt_id ht'.ne'
    exact (continuousAt_const.div (contF.continuousAt.comp hg) (pfun_pos ht' ht').ne').tendsto
  rw [pfun_self ht', one_mul] at hlo
  rw [pfun_self ht', div_one] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.mono_left nhdsWithin_le_nhds)
    (hup.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun s hs => ?_)
    (eventually_nhdsWithin_of_forall fun s hs => ?_)
  · exact pfun_mul_qOf_le hnn hle hs ht'
  · exact (le_div_iff₀' (pfun_pos ht' hs)).2 (pfun_mul_qOf_le hnn hle ht' hs)

/-- The supremum defining `q s` is attained: the product tends to zero at both ends, so it is
maximised on a compact interval of positive reals. -/
private lemma exists_max {dz : ℝ → ℝ} (hc : ContinuousOn dz (Ioi 0)) (h1 : dz 1 = 1)
    (hle : ∀ s : ℝ, 0 < s → dz s ≤ √s) {s : ℝ} (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : ℝ, 0 < u → Pfun s u * dz u ≤ Pfun s r * dz r := by
  have hc0 : 0 < Pfun s 1 := pfun_pos hs one_pos
  have hss : 0 < √s := Real.sqrt_pos.2 hs
  have ha : 0 < (Pfun s 1 / √s) ^ (20 : ℝ) := Real.rpow_pos_of_pos (div_pos hc0 hss) _
  have key : ∀ u : ℝ, 0 < u → Pfun s 1 ≤ Pfun s u * dz u →
      u ∈ Icc (s * (Pfun s 1 / √s) ^ (20 : ℝ)) (s / (Pfun s 1 / √s) ^ (20 : ℝ)) :=
    fun u hu h => mem_Icc_of_le hs hu hc0
      (h.trans (mul_le_mul_of_nonneg_left (hle u hu) (pfun_pos hs hu).le))
  have h1mem := key 1 one_pos (le_of_eq (by rw [h1, mul_one]))
  have hsub : Icc (s * (Pfun s 1 / √s) ^ (20 : ℝ)) (s / (Pfun s 1 / √s) ^ (20 : ℝ)) ⊆ Ioi 0 :=
    fun u hu => lt_of_lt_of_le (mul_pos hs ha) hu.1
  have hdiv : ContinuousOn (fun u : ℝ => s / u) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun u hu => (mem_Ioi.1 hu).ne'
  have hP : ContinuousOn (fun u => Pfun s u) (Ioi 0) := contF.comp_continuousOn hdiv
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, h1mem⟩ ((hP.mul hc).mono hsub)
  refine ⟨r, hsub hr, fun u hu => ?_⟩
  by_cases h : Pfun s 1 ≤ Pfun s u * dz u
  · exact isMaxOn_iff.1 hmax u (key u hu h)
  · have h1r : Pfun s 1 * dz 1 ≤ Pfun s r * dz r := isMaxOn_iff.1 hmax 1 h1mem
    rw [h1, mul_one] at h1r
    exact (not_le.1 h).le.trans h1r

/-- The function `q` built from `dz` has all the properties of a unit function. -/
theorem UnitFunStmt_holds : UnitFunStmt := by
  intro dz hc hnn h1 hle
  have hpos : ∀ s : ℝ, 0 < s → 0 < qOf dz s := fun s hs =>
    (pfun_pos hs one_pos).trans_le (by have := le_qOf hle hs one_pos; rwa [h1, mul_one] at this)
  have hdz : ∀ s : ℝ, 0 < s → dz s ≤ qOf dz s := fun s hs => by
    have := le_qOf hle hs hs
    rwa [pfun_self hs, one_mul] at this
  have hsq : ∀ s : ℝ, 0 < s → qOf dz s ≤ √s := fun s hs =>
    qOf_le fun r hr => (mul_le_mul_of_nonneg_left (hle r hr) (pfun_pos hs hr).le).trans
      (pfun_mul_sqrt_le hs hr)
  have hone : 1 ≤ qOf dz 1 := by
    have := hdz 1 one_pos
    rwa [h1] at this
  refine ⟨le_antisymm ((hsq 1 one_pos).trans_eq Real.sqrt_one) hone, hpos, hdz,
    hsq, fun s t hs hst => ?_, cont_qOf hnn hle, fun s hs => ?_⟩
  · have ht := hs.trans_le hst
    have hx : 0 < s / t := div_pos hs ht
    have hx1 : s / t ≤ 1 := (div_le_one₀ ht).2 hst
    have hy1 : 1 ≤ t / s := (one_le_div₀ hs).2 hst
    have hlo : Pfun s t = (s / t) ^ (11 / 20 : ℝ) :=
      min_eq_right (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num))
    have hhi : Pfun t s = (t / s) ^ (9 / 20 : ℝ) :=
      min_eq_left (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num))
    have e : (s / t) ^ (9 / 20 : ℝ) * (t / s) ^ (9 / 20 : ℝ) = 1 := by
      rw [← Real.mul_rpow hx.le (div_pos ht hs).le, div_mul_div_comm, mul_comm s t,
        div_self (mul_pos ht hs).ne', Real.one_rpow]
    have hup := pfun_mul_qOf_le hnn hle ht hs
    rw [hhi] at hup
    constructor
    · rw [le_div_iff₀ (hpos t ht), ← hlo]
      exact pfun_mul_qOf_le hnn hle hs ht
    · rw [div_le_iff₀ (hpos t ht)]
      calc qOf dz s = (s / t) ^ (9 / 20 : ℝ) * ((t / s) ^ (9 / 20 : ℝ) * qOf dz s) := by
            rw [← mul_assoc, e, one_mul]
        _ ≤ (s / t) ^ (9 / 20 : ℝ) * qOf dz t :=
            mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg hx.le _)
  · obtain ⟨r, hr, hmax⟩ := exists_max hc h1 hle hs
    have hq : qOf dz s = Pfun s r * dz r := le_antisymm (qOf_le hmax) (le_qOf hle hs hr)
    have hdr : dz r = qOf dz r := by
      refine le_antisymm (hdz r hr) (qOf_le fun u hu => ?_)
      refine le_of_mul_le_mul_left ?_ (pfun_pos hs hr)
      calc Pfun s r * (Pfun r u * dz u) = Pfun s r * Pfun r u * dz u := (mul_assoc _ _ _).symm
        _ ≤ Pfun s u * dz u := mul_le_mul_of_nonneg_right (pfun_mul_le hs hr hu) (hnn u hu)
        _ ≤ qOf dz s := le_qOf hle hs hu
        _ = Pfun s r * dz r := hq
    exact ⟨r, hr, hdr, by rw [hq, hdr]⟩

end ArwHyper.Lengths
