/-
The oscillation of the direction discrepancies near the step profile: the sum over a box of the
local suprema exceeds a multiple of `sqrt h R^d` with exponentially small probability.
-/
import ArwPoint.PieceDirLp
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwPoint

open private dirLp_arrowLaw_prob lintegral_exp_sq_le from ArwPoint.PieceDirLp

variable (d : ℕ) [NeZero d]

/-- The local supremum at one site, as a function of the instructions at that site. -/
private noncomputable def siteFluct (M h : ℝ) (R m : ℕ) (b : ℕ → Fin d × Bool) : ℝ :=
  psiDir (fun _ : Site d => b) M h R m 0

omit [NeZero d] in
private lemma siteFluct_nonneg (M h : ℝ) (R m : ℕ) (b : ℕ → Fin d × Bool) :
    0 ≤ siteFluct d M h R m b :=
  div_nonneg (Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _) (Nat.cast_nonneg _)

omit [NeZero d] in
private lemma siteFluct_measurable (M h : ℝ) (R m : ℕ) : Measurable (siteFluct d M h R m) := by
  have hd : ∀ (e : Fin d × Bool) (l : ℕ),
      Measurable fun b : ℕ → Fin d × Bool => disc (fun _ : Site d => b) 0 e l := by
    intro e l
    have h1 : (fun b : ℕ → Fin d × Bool => (((Finset.range l).filter fun k => b k = e).card : ℝ))
        = fun b => ∑ k ∈ Finset.range l, if b k = e then (1 : ℝ) else 0 := by
      funext b
      rw [Finset.sum_boole]
    have h2 : Measurable fun b : ℕ → Fin d × Bool =>
        (((Finset.range l).filter fun k => b k = e).card : ℝ) := by
      rw [h1]
      exact Finset.measurable_sum _ fun k _ =>
        (measurable_of_finite fun p : Fin d × Bool => if p = e then (1 : ℝ) else 0).comp
          (measurable_pi_apply k)
    exact h2.sub_const _
  unfold siteFluct psiDir
  refine Measurable.div_const ?_ _
  refine Measurable.iSup fun e => Measurable.iSup fun l => ?_
  exact continuous_abs.measurable.comp ((hd e l.1).sub (hd e m))

/-- The Gaussian tail of the local supremum, on the scale `sqrt h`. -/
private lemma fluct_tail (hmax : ArrowMax) (M h : ℝ) (hh : 0 < h) (R m : ℕ) (hR : 1 ≤ R)
    (y : Site d) (t : ℝ) (ht : 0 < t) :
    arrowMeasure d {a | t * Real.sqrt h < psiDir a M h R m y}
      ≤ ENNReal.ofReal (8 * d * Real.exp (-2 * t ^ 2)) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set s := t * Real.sqrt h * R with hs
  have hs0 : 0 < s := mul_pos (mul_pos ht (Real.sqrt_pos.2 hh)) hR0
  set n := ⌊h * (R : ℝ) ^ 2⌋₊ with hn
  have near : ∀ l : ℕ, |(l : ℝ) - m| ≤ h * (R : ℝ) ^ 2 → l ≤ m + n ∧ m ≤ l + n := by
    intro l hl
    obtain ⟨h1, h2⟩ := abs_le.1 hl
    have key : ∀ j k : ℕ, (j : ℝ) - k ≤ h * (R : ℝ) ^ 2 → j ≤ k + n := by
      intro j k hjk
      have : j - k ≤ n := by
        refine Nat.le_floor ?_
        rcases le_total k j with hkj | hkj
        · rwa [Nat.cast_sub hkj]
        · rw [Nat.sub_eq_zero_of_le hkj, Nat.cast_zero]
          positivity
      omega
    exact ⟨key l m h2, key m l (by linarith)⟩
  have sub : {a : Site d → ℕ → Fin d × Bool | t * Real.sqrt h < psiDir a M h R m y} ⊆
      ⋃ e : Fin d × Bool, {a | 1 ≤ n ∧ ∃ l : ℕ, l ≤ m + n ∧ m ≤ l + n ∧
        s ≤ |disc a y e l - disc a y e m|} := by
    intro a ha
    by_contra hc
    refine absurd ((lt_div_iff₀ hR0).1 ha) (not_lt.2 ?_)
    refine Real.iSup_le (fun e => Real.iSup_le (fun l => ?_) hs0.le) hs0.le
    by_contra hlt
    obtain ⟨hl1, hl2⟩ := near l.1 l.2.2
    have hn1 : 1 ≤ n := by
      by_contra h0
      have : (l : ℕ) = m := by omega
      rw [this, sub_self, abs_zero] at hlt
      exact hlt hs0.le
    exact hc (Set.mem_iUnion.2 ⟨e, hn1, l.1, hl1, hl2, (not_le.1 hlt).le⟩)
  have each : ∀ e : Fin d × Bool,
      arrowMeasure d {a | 1 ≤ n ∧ ∃ l : ℕ, l ≤ m + n ∧ m ≤ l + n ∧
        s ≤ |disc a y e l - disc a y e m|}
        ≤ ENNReal.ofReal (4 * Real.exp (-2 * t ^ 2)) := by
    intro e
    by_cases hn1 : 1 ≤ n
    swap
    · simp [hn1]
    refine (measure_mono fun a ha => ha.2).trans ((hmax d y e m n s hn1 hs0).trans
      (ENNReal.ofReal_le_ofReal ?_))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnh : (n : ℝ) ≤ h * (R : ℝ) ^ 2 := Nat.floor_le (by positivity)
    have h2 : s ^ 2 = t ^ 2 * (h * (R : ℝ) ^ 2) := by
      rw [hs, mul_pow, mul_pow, Real.sq_sqrt hh.le]
      ring
    rw [div_le_iff₀ hn0, h2]
    nlinarith [mul_le_mul_of_nonneg_left hnh (sq_nonneg t)]
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun e _ => each e).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

omit [NeZero d] in
/-- The box of radius `ceil (A R)` has at most `(2 A + 3)^d R^d` sites. -/
private lemma card_box_le (A : ℝ) (hA : 0 < A) (R : ℕ) (hR : 1 ≤ R) :
    ((nbox (0 : Site d) ⌈A * R⌉₊).card : ℝ) ≤ (2 * A + 3) ^ d * (R : ℝ) ^ d := by
  set N := ⌈A * R⌉₊ with hN
  have h1 : (nbox (0 : Site d) N).card = (2 * N + 1) ^ d := by
    have h : ∀ i : Fin d, (Finset.Icc ((0 : Site d) i - (N : ℕ))
        ((0 : Site d) i + (N : ℕ))).card = 2 * N + 1 := by
      intro i
      rw [Int.card_Icc, Pi.zero_apply]
      omega
    rw [nbox, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => h i, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have h2 : (N : ℝ) < A * R + 1 := Nat.ceil_lt_add_one (by positivity)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h3 : (2 * N + 1 : ℝ) ≤ (2 * A + 3) * R := by nlinarith
  rw [h1, ← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (by positivity) h3 d

theorem PieceFluct_holds : PieceFluct := by
  intro hmax d _ _ A M hA _
  set Mx := Real.exp (2 / 2) * (1 + 8 * d * ∑' k : ℕ, Real.exp (-(2 / 2)) ^ k) with hMx
  have hMx1 : 1 ≤ Mx := by
    refine one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num))
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)))
  set K := Real.exp (1 / 4) * Mx with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hMx1
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  set L := Real.log K with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hK1
  set B := (2 * A + 3) ^ d with hB
  refine ⟨B * L + 1, fun h hh n _ => ⟨1, one_pos, 1, fun lev _ R hR => ?_⟩⟩
  have := dirLp_arrowLaw_prob d
  set ν : Measure (ℕ → Fin d × Bool) := Measure.infinitePi fun _ : ℕ => arrowLaw d with hν
  have hνp : IsProbabilityMeasure ν := by
    rw [hν]
    infer_instance
  have hμp : IsProbabilityMeasure (arrowMeasure d) := by
    unfold arrowMeasure
    infer_instance
  have hev : ∀ y : Site d, MeasurePreserving (fun a : Site d → ℕ → Fin d × Bool => a y)
      (arrowMeasure d) ν :=
    fun y => measurePreserving_eval_infinitePi (fun _ : Site d => ν) y
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  set m := stepLevel n lev R with hm
  set g : Site d → (ℕ → Fin d × Bool) → ℝ :=
    fun y b => siteFluct d M h R (m y) b / Real.sqrt h with hg
  have hgm : ∀ y, Measurable (g y) := fun y => (siteFluct_measurable d M h R (m y)).div_const _
  have hg0 : ∀ y b, 0 ≤ g y b := fun y b =>
    div_nonneg (siteFluct_nonneg d M h R (m y) b) hsh.le
  set X : Site d → (Site d → ℕ → Fin d × Bool) → ℝ := fun y a => g y (a y) with hX
  have hXm : ∀ y, Measurable (X y) := fun y => (hgm y).comp (measurable_pi_apply y)
  have hind : iIndepFun X (arrowMeasure d) :=
    iIndepFun_infinitePi (P := fun _ : Site d => ν) (X := g) hgm
  -- the exponential moment at one site
  have hmom : ∀ y, ∫⁻ a, ENNReal.ofReal (Real.exp (X y a)) ∂arrowMeasure d
      ≤ ENNReal.ofReal K := by
    intro y
    have htail : ∀ t : ℝ, 0 < t → ν {b | t < g y b}
        ≤ ENNReal.ofReal (8 * d * Real.exp (-2 * t ^ 2)) := by
      intro t ht
      rw [← (hev y).measure_preimage
        (measurableSet_lt measurable_const (hgm y)).nullMeasurableSet]
      refine (measure_mono fun a ha => ?_).trans (fluct_tail d hmax M h hh R (m y) hR y t ht)
      exact (lt_div_iff₀ hsh).1 ha
    have hsq := lintegral_exp_sq_le ν (g y) (hgm y) (hg0 y) 2 (8 * d) two_pos (by positivity) htail
    rw [← hMx] at hsq
    have h1 : ∫⁻ b, ENNReal.ofReal (Real.exp (g y b)) ∂ν
        ≤ ∫⁻ b, ENNReal.ofReal (Real.exp (1 / 4)) *
          ENNReal.ofReal (Real.exp (2 / 2 * g y b ^ 2)) ∂ν := by
      refine lintegral_mono fun b => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      nlinarith [sq_nonneg (g y b - 1 / 2)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    have h2 := h1.trans (mul_le_mul_right hsq _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← hK] at h2
    have h3 := (hev y).lintegral_comp
      (f := fun b => ENNReal.ofReal (Real.exp (g y b))) (hgm y).exp.ennreal_ofReal
    exact h3.trans_le h2
  have hint : ∀ y, Integrable (fun a => Real.exp (1 * X y a)) (arrowMeasure d) := by
    intro y
    simp only [one_mul]
    refine (lintegral_ofReal_ne_top_iff_integrable (hXm y).exp.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).1 ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmom y)
  have hmgf : ∀ y, mgf (X y) (arrowMeasure d) 1 ≤ K := by
    intro y
    unfold mgf
    simp only [one_mul]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (hXm y).exp.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK0.le (hmom y)
  set box := nbox (0 : Site d) ⌈A * R⌉₊ with hbox
  have hcard : (box.card : ℝ) ≤ B * (R : ℝ) ^ d := card_box_le d A hA R hR
  have hsub : {a : Site d → ℕ → Fin d × Bool | (B * L + 1) * Real.sqrt h * (R : ℝ) ^ d <
      ∑ y ∈ box, psiDir a M h R (m y) y}
      ⊆ {a | (B * L + 1) * (R : ℝ) ^ d ≤ (∑ y ∈ box, X y) a} := by
    intro a ha
    have hs : (∑ y ∈ box, X y) a = (∑ y ∈ box, psiDir a M h R (m y) y) / Real.sqrt h := by
      rw [Finset.sum_apply, Finset.sum_div]
      rfl
    change (B * L + 1) * (R : ℝ) ^ d ≤ (∑ y ∈ box, X y) a
    rw [hs, le_div_iff₀ hsh]
    refine le_of_lt (lt_of_eq_of_lt ?_ ha)
    ring
  have hchern : (arrowMeasure d).real {a | (B * L + 1) * (R : ℝ) ^ d ≤ (∑ y ∈ box, X y) a}
      ≤ Real.exp (-1 * (R : ℝ) ^ d) := by
    refine (measure_ge_le_exp_mul_mgf _ zero_le_one
      (hind.integrable_exp_mul_sum hXm fun y _ => hint y)).trans ?_
    rw [hind.mgf_sum hXm]
    refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg)
      fun y _ => hmgf y) (Real.exp_pos _).le).trans ?_
    rw [Finset.prod_const, ← Real.exp_log hK0, ← hL, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_right hcard hL0]
  refine (measure_mono hsub).trans ?_
  rw [one_mul, ← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hchern

end ArwPoint
