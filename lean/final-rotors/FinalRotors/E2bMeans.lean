/-
The weighted spatial means and the covariance identity.

The unsmoothed rule has one of the two indices determined by the point, and the other one has a two-point
law with a prescribed mean. So every sum of the weights against a function of one coordinate of the pair
is a one-dimensional integral of the centred rounding error against the marginal of the kernel. The
means of the weighted displacements are a smoothed rounding error, and the cross term of the
covariance integrates to zero over a period.
-/
import FinalRotors.E2b
import FinalRotors.E2a
import FinalRotors.G1a0

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex MeasureTheory

namespace E2bMeans

open M0 E2a

/-! ### Coordinates and the rounding error -/

/-- The two coordinates of a point. -/
def co (j : Fin 2) (u : ℂ) : ℝ := ![u.re, u.im] j

theorem co_zero (u : ℂ) : co 0 u = u.re := rfl

theorem co_one (u : ℂ) : co 1 u = u.im := rfl

theorem co_sub (j : Fin 2) (a b : ℂ) : co j (a - b) = co j a - co j b := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact Complex.sub_re a b
  · exact Complex.sub_im a b

theorem abs_co_le (j : Fin 2) (u : ℂ) : |co j u| ≤ ‖u‖ := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact abs_re_le_norm u
  · exact abs_im_le_norm u

theorem measurable_co (j : Fin 2) : Measurable (co j) := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact Complex.measurable_re
  · exact Complex.measurable_im

theorem normSq_co (u : ℂ) : ‖u‖ ^ 2 = co 0 u ^ 2 + co 1 u ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, co_zero, co_one]; ring

/-- The centred rounding error. -/
noncomputable def rnd (t : ℝ) : ℝ := t - round t

theorem abs_rnd (t : ℝ) : |rnd t| ≤ 1 / 2 := abs_sub_round t

theorem rnd_add_one (t : ℝ) : rnd (t + 1) = rnd t := by
  unfold rnd; rw [round_add_one]; push_cast; ring

theorem measurable_rnd : Measurable rnd := by
  have e : rnd = fun t : ℝ => t - ((⌊t + 1 / 2⌋ : ℤ) : ℝ) := by
    funext t; unfold rnd; rw [round_eq]
  rw [e]
  exact measurable_id.sub
    ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (measurable_id.add_const _).floor)

theorem rnd_half (t : ℝ) : rnd (t + 1 / 2) = t - ⌊t⌋ - 1 / 2 := by
  unfold rnd
  rw [round_eq, show t + 1 / 2 + 1 / 2 = t + 1 by ring, Int.floor_add_one]
  push_cast; ring

theorem integral_rnd (c : ℝ) : ∫ x in (0 : ℝ)..1, rnd (x + c) = 0 := by
  rw [intervalIntegral.integral_comp_add_right rnd c, zero_add, add_comm 1 c]
  have hp : Function.Periodic rnd 1 := rnd_add_one
  rw [hp.intervalIntegral_add_eq c (-(1 / 2)), show -(1 / 2) + (1 : ℝ) = 1 / 2 by norm_num]
  have e : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), rnd x = ∫ x in (-(1 / 2) : ℝ)..(1 / 2), x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ)] with x hx hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    have h0 : round x = 0 := by
      rw [round_eq, Int.floor_eq_iff]
      have := lt_of_le_of_ne hmem.2 hx
      push_cast
      constructor <;> linarith [hmem.1]
    unfold rnd
    rw [h0, Int.cast_zero, sub_zero]
  rw [e, integral_id]
  norm_num

/-! ### The unsmoothed rule in one coordinate -/

/-- The expectation of a function of one coordinate of the pair. -/
noncomputable def cm (one : Bool) (t : ℝ) (f : ℤ → ℤ → ℝ) : ℝ :=
  if one then
    (t - round t + 1 / 2) * f (round t) (round t) + (1 / 2 - (t - round t)) * f (round t) (round t - 1)
  else (t - ⌊t⌋) * f (⌊t⌋ + 1) ⌊t⌋ + (1 - (t - ⌊t⌋)) * f ⌊t⌋ ⌊t⌋

theorem prod_mean (t : Fin 2 → Finset ℤ) (p : Fin 2 → ℤ → ℝ) (h1 : ∀ i, ∑ x ∈ t i, p i x = 1)
    (j : Fin 2) (f : ℤ → ℝ) :
    ∑ a ∈ Fintype.piFinset t, (∏ i, p i (a i)) * f (a j) = ∑ x ∈ t j, p j x * f x := by
  have e : ∀ a : Fin 2 → ℤ,
      (∏ i, p i (a i)) * f (a j) = ∏ i, p i (a i) * (if i = j then f (a i) else 1) := by
    intro a
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j (fun i => f (a i)),
      if_pos (Finset.mem_univ j)]
  simp only [e]
  rw [← Finset.prod_univ_sum t (fun i x => p i x * (if i = j then f x else 1)),
    Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [hi, h1]
  · simp

/-- The pairs on which the rule at `y` can be nonzero. -/
noncomputable def box (one : Bool) (y : ℂ) : Finset (Z2 × Z2) :=
  if one then {fun i => round (co i y)} ×ˢ partL (fun i => round (co i y))
  else partK (fun i => ⌊co i y⌋) ×ˢ {fun i => ⌊co i y⌋}

theorem w0_out (one : Bool) (y : ℂ) (a : Z2 × Z2) (ha : a ∉ box one y) : w0 one y a.1 a.2 = 0 := by
  by_contra hne
  apply ha
  have hc := ((w0_facts one y a.1 a.2).2.2 hne).1
  cases one
  · have h1 : ∀ i, a.2 i = ⌊co i y⌋ := by
      by_contra h
      apply hne
      unfold w0
      simp only [Bool.false_eq_true, if_false]
      exact if_neg h
    have h2 : a.2 = fun i => ⌊co i y⌋ := funext h1
    unfold box
    rw [if_neg Bool.false_ne_true, Finset.mem_product, Finset.mem_singleton, mem_partK, ← h2]
    exact ⟨hc, rfl⟩
  · have h1 : ∀ i, a.1 i = round (co i y) := by
      by_contra h
      apply hne
      unfold w0
      simp only [if_true]
      exact if_neg h
    have h2 : a.1 = fun i => round (co i y) := funext h1
    unfold box
    rw [if_pos rfl, Finset.mem_product, Finset.mem_singleton, mem_partL, ← h2]
    exact ⟨rfl, hc⟩

theorem summable_w0_mul (one : Bool) (y : ℂ) (g : Z2 × Z2 → ℝ) :
    Summable (fun a : Z2 × Z2 => w0 one y a.1 a.2 * g a) :=
  summable_of_ne_finset_zero (s := box one y) fun a ha => by rw [w0_out one y a ha, zero_mul]

theorem hasSum_w0_coord (one : Bool) (y : ℂ) (j : Fin 2) (f : ℤ → ℤ → ℝ) :
    HasSum (fun a : Z2 × Z2 => w0 one y a.1 a.2 * f (a.1 j) (a.2 j)) (cm one (co j y) f) := by
  have total : ∑ a ∈ box one y, w0 one y a.1 a.2 * f (a.1 j) (a.2 j) = cm one (co j y) f := by
    cases one
    · set l : Z2 := fun i => ⌊co i y⌋ with hl
      have e : ∀ k : Z2, w0 false y k l = ∏ i, (if k i = l i + 1 then co i y - l i
          else if k i = l i then 1 - (co i y - l i) else 0) := by
        intro k
        unfold w0
        simp only [Bool.false_eq_true, if_false]
        exact if_pos fun i => rfl
      unfold box
      rw [if_neg Bool.false_ne_true, ← hl, Finset.sum_product]
      simp only [Finset.sum_singleton, e]
      unfold partK
      rw [prod_mean (fun i => {l i + 1, l i})
        (fun i x => if x = l i + 1 then co i y - l i else if x = l i then 1 - (co i y - l i) else 0)
        (fun i => by
          rw [Finset.sum_pair (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]; ring)
        j (fun x => f x (l j))]
      rw [Finset.sum_pair (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]
      rfl
    · set r : Z2 := fun i => round (co i y) with hr
      have e : ∀ ℓ : Z2, w0 true y r ℓ = ∏ i, (if ℓ i = r i then co i y - r i + 1 / 2
          else if ℓ i = r i - 1 then 1 / 2 - (co i y - r i) else 0) := by
        intro ℓ
        unfold w0
        simp only [if_true]
        exact if_pos fun i => rfl
      unfold box
      rw [if_pos rfl, ← hr, Finset.sum_product]
      simp only [Finset.sum_singleton, e]
      unfold partL
      rw [prod_mean (fun i => {r i, r i - 1})
        (fun i x => if x = r i then co i y - r i + 1 / 2
          else if x = r i - 1 then 1 / 2 - (co i y - r i) else 0)
        (fun i => by
          rw [Finset.sum_pair (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]; ring)
        j (fun x => f (r j) x)]
      rw [Finset.sum_pair (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]
      rfl
  rw [← total]
  exact hasSum_sum_of_ne_finset_zero fun a ha => by rw [w0_out one y a ha, zero_mul]

theorem near {one : Bool} {y : ℂ} {a : Z2 × Z2} (h : w0 one y a.1 a.2 ≠ 0) (j : Fin 2) :
    |co j y - a.1 j| ≤ 1 ∧ |(a.2 j : ℝ) - a.1 j| ≤ 1 := by
  obtain ⟨hc, h0, h1⟩ := (w0_facts one y a.1 a.2).2.2 h
  constructor
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [h0, h1]
  · have e : (a.2 j : ℝ) - a.1 j = ((a.2 j - a.1 j : ℤ) : ℝ) := by push_cast; ring
    rw [e]
    rcases hc j with h | h <;> rw [h] <;> norm_num

/-! ### The kernels in one coordinate -/

/-- The mixture of scales of `kern`. -/
noncomputable def av (Cst σ : ℝ) : Scale → (ℝ → ℝ) → ℝ
  | .sharp, Φ => (1 - Cst * σ ^ 2) * Φ σ + Cst * σ ^ 2 * Φ 1
  | .one, Φ => Φ 1
  | .thirtytwo, Φ => Φ 32

theorem moment {s : ℝ} (hs : 0 < s) {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hb : ∀ t, |h t| ≤ C * (1 + t ^ 2)) : Integrable (fun t => h t * kern1 s t) := by
  refine (((integrable_kern1 hs).add (integrable_sq_kern1 hs)).const_mul C).mono'
    (hm.mul (continuous_kern1 s).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kern1_pos hs t)]
  refine (mul_le_mul_of_nonneg_right (hb t) (kern1_pos hs t).le).trans (le_of_eq ?_)
  simp only [Pi.add_apply]; ring

theorem coord0 {s : ℝ} (hs : 0 < s) (j : Fin 2) {h : ℝ → ℝ}
    (hi : Integrable (fun t => h t * kern1 s t)) :
    Integrable (fun u => h (co j u) * kern0 s u) ∧
      ∫ u, h (co j u) * kern0 s u = ∫ t, h t * kern1 s t := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · have e : (fun u : ℂ => h (co 0 u) * kern0 s u)
        = fun u => (h u.re * kern1 s u.re) * kern1 s u.im := by
      funext u; rw [co_zero]; unfold kern0; ring
    rw [e]
    refine ⟨integrable_re_im hi (integrable_kern1 hs), ?_⟩
    rw [integral_re_im (fun t => h t * kern1 s t) (kern1 s), integral_kern1 hs, mul_one]
  · have e : (fun u : ℂ => h (co 1 u) * kern0 s u)
        = fun u => kern1 s u.re * (h u.im * kern1 s u.im) := by
      funext u; rw [co_one]; unfold kern0; ring
    rw [e]
    refine ⟨integrable_re_im (integrable_kern1 hs) hi, ?_⟩
    rw [integral_re_im (kern1 s) fun t => h t * kern1 s t, integral_kern1 hs, one_mul]

section Kern

variable {Cst σ : ℝ} (hC : 0 ≤ Cst) (hσ : 0 < σ) (hh : Cst * σ ^ 2 ≤ 1 / 2)

include hσ in
theorem av_congr (sc : Scale) {Φ Ψ : ℝ → ℝ} (h : ∀ s, 0 < s → Φ s = Ψ s) :
    av Cst σ sc Φ = av Cst σ sc Ψ := by
  cases sc
  · simp only [av, h σ hσ, h 1 one_pos]
  · exact h 1 one_pos
  · exact h 32 (by norm_num)

theorem av_const (sc : Scale) (a : ℝ) : av Cst σ sc (fun _ => a) = a := by
  cases sc <;> simp only [av]; ring

theorem av_neg (sc : Scale) (Φ : ℝ → ℝ) : av Cst σ sc (fun s => -Φ s) = -av Cst σ sc Φ := by
  cases sc <;> simp only [av]; ring

theorem av_sub (sc : Scale) (Φ Ψ : ℝ → ℝ) :
    av Cst σ sc (fun s => Φ s - Ψ s) = av Cst σ sc Φ - av Cst σ sc Ψ := by
  cases sc <;> simp only [av]; ring

include hC hσ hh in
theorem abs_av_le (sc : Scale) {Φ : ℝ → ℝ} {B : ℝ} (h : ∀ s, 0 < s → |Φ s| ≤ B) :
    |av Cst σ sc Φ| ≤ B := by
  cases sc
  · have a : (0 : ℝ) ≤ 1 - Cst * σ ^ 2 := by linarith
    have b : 0 ≤ Cst * σ ^ 2 := mul_nonneg hC (sq_nonneg σ)
    simp only [av]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a, abs_of_nonneg b]
    have h1 := mul_le_mul_of_nonneg_left (h σ hσ) a
    have h2 := mul_le_mul_of_nonneg_left (h 1 one_pos) b
    linarith
  · exact h 1 one_pos
  · exact h 32 (by norm_num)

include hσ in
theorem coord (sc : Scale) (j : Fin 2) {h : ℝ → ℝ}
    (hi : ∀ s, 0 < s → Integrable (fun t => h t * kern1 s t)) :
    Integrable (fun u => h (co j u) * kern Cst σ sc u) ∧
      ∫ u, h (co j u) * kern Cst σ sc u = av Cst σ sc (fun s => ∫ t, h t * kern1 s t) := by
  cases sc
  · have a := coord0 hσ j (hi σ hσ)
    have b := coord0 one_pos j (hi 1 one_pos)
    have e : (fun u => h (co j u) * kern Cst σ .sharp u)
        = fun u => (1 - Cst * σ ^ 2) * (h (co j u) * kern0 σ u)
            + Cst * σ ^ 2 * (h (co j u) * kern0 1 u) := by
      funext u; simp only [kern]; ring
    rw [e]
    refine ⟨(a.1.const_mul _).add (b.1.const_mul _), ?_⟩
    rw [integral_add (a.1.const_mul _) (b.1.const_mul _), integral_const_mul, integral_const_mul,
      a.2, b.2]
    rfl
  · exact coord0 one_pos j (hi 1 one_pos)
  · exact coord0 (by norm_num : (0 : ℝ) < 32) j (hi 32 (by norm_num))

include hσ in
theorem integrable_quad (sc : Scale) :
    Integrable (fun u : ℂ => (1 + ‖u‖ ^ 2) * kern Cst σ sc u) := by
  have m : Measurable (fun t : ℝ => t ^ 2) := measurable_id.pow_const 2
  have i : ∀ s, 0 < s → Integrable (fun t => t ^ 2 * kern1 s t) := fun s hs =>
    integrable_sq_kern1 hs
  have e : (fun u : ℂ => (1 + ‖u‖ ^ 2) * kern Cst σ sc u)
      = fun u => kern Cst σ sc u + (co 0 u ^ 2 * kern Cst σ sc u + co 1 u ^ 2 * kern Cst σ sc u) := by
    funext u; rw [normSq_co]; ring
  rw [e]
  exact (integrable_kern hσ sc).add
    ((coord (Cst := Cst) hσ sc 0 (h := fun t => t ^ 2) i).1.add
      (coord (Cst := Cst) hσ sc 1 (h := fun t => t ^ 2) i).1)

include hC hσ hh in
/-- The weights are summed against a function of quadratic growth under the integral. -/
theorem hasSum_wt (sc : Scale) (one : Bool) (ζ : ℂ) (g : Z2 × Z2 → ℝ) (C : ℝ)
    (hg : ∀ (u : ℂ) (a : Z2 × Z2), w0 one (ζ - u) a.1 a.2 ≠ 0 → |g a| ≤ C * (1 + ‖u‖ ^ 2))
    (G : ℂ → ℝ) (hG : ∀ u, HasSum (fun a : Z2 × Z2 => w0 one (ζ - u) a.1 a.2 * g a) (G u)) :
    HasSum (fun a : Z2 × Z2 => wt_a Cst σ sc one ζ a.1 a.2 * g a) (∫ u, G u * kern Cst σ sc u) := by
  have K0 : ∀ u, 0 ≤ kern Cst σ sc u := kern_nonneg hC hσ hh sc
  have w01 : ∀ u (a : Z2 × Z2), 0 ≤ w0 one (ζ - u) a.1 a.2 := fun u a => (w0_facts one _ _ _).1
  have e : ∀ a : Z2 × Z2, wt_a Cst σ sc one ζ a.1 a.2 * g a
      = ∫ u, w0 one (ζ - u) a.1 a.2 * g a * kern Cst σ sc u := by
    intro a
    unfold wt_a
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
  simp only [e]
  have bsum : ∀ u, HasSum
      (fun a : Z2 × Z2 => w0 one (ζ - u) a.1 a.2 * (C * (1 + ‖u‖ ^ 2) * kern Cst σ sc u))
      (C * ((1 + ‖u‖ ^ 2) * kern Cst σ sc u)) := by
    intro u
    have h := (hasSum_w0 one (ζ - u)).mul_right (C * (1 + ‖u‖ ^ 2) * kern Cst σ sc u)
    rw [one_mul] at h
    simpa only [mul_assoc] using h
  refine hasSum_integral_of_dominated_convergence
    (fun (a : Z2 × Z2) u => w0 one (ζ - u) a.1 a.2 * (C * (1 + ‖u‖ ^ 2) * kern Cst σ sc u))
    (fun a => ?_) (fun a => Filter.Eventually.of_forall fun u => ?_)
    (Filter.Eventually.of_forall fun u => (bsum u).summable) ?_
    (Filter.Eventually.of_forall fun u => (hG u).mul_right _)
  · exact ((((measurable_w0 one a.1 a.2).comp (measurable_const.sub measurable_id)).mul_const
      (g a)).mul (continuous_kern sc).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (w01 u a), abs_of_nonneg (K0 u),
      mul_assoc]
    by_cases h0 : w0 one (ζ - u) a.1 a.2 = 0
    · rw [h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg u a h0) (K0 u)) (w01 u a)
  · have t : (fun u => ∑' a : Z2 × Z2,
          w0 one (ζ - u) a.1 a.2 * (C * (1 + ‖u‖ ^ 2) * kern Cst σ sc u))
        = fun u => C * ((1 + ‖u‖ ^ 2) * kern Cst σ sc u) := funext fun u => (bsum u).tsum_eq
    rw [t]
    exact (integrable_quad hσ sc).const_mul C

end Kern

/-! ### The smoothed rounding error -/

/-- The rounding error smoothed against `h` times the kernel at scale `s`. -/
noncomputable def sm (δ : ℝ) (h : ℝ → ℝ) (s x : ℝ) : ℝ := ∫ t, rnd (x + δ - t) * (h t * kern1 s t)

theorem integrable_rnd_mul (c : ℝ) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun t => rnd (c - t) * f t) :=
  hf.bdd_mul (c := 1 / 2)
    (measurable_rnd.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact abs_rnd _)

theorem sm_period {s : ℝ} (hs : 0 < s) (δ : ℝ) {h : ℝ → ℝ} (hm : Measurable h)
    (hi : Integrable (fun t => h t * kern1 s t)) :
    IntegrableOn (sm δ h s) (Set.Ico 0 1) ∧ ∫ x in Set.Ico (0 : ℝ) 1, sm δ h s x = 0 := by
  have prod : Integrable (Function.uncurry fun x t : ℝ => rnd (x + δ - t) * (h t * kern1 s t))
      ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod volume) := by
    refine ((hi.norm.const_mul (1 / 2)).comp_snd (volume.restrict (Set.Ico (0 : ℝ) 1))).mono' ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · exact ((measurable_rnd.comp ((measurable_fst.add_const δ).sub measurable_snd)).mul
        ((hm.comp measurable_snd).mul
          ((continuous_kern1 s).measurable.comp measurable_snd))).aestronglyMeasurable
    · simp only [Function.uncurry]
      rw [norm_mul, Real.norm_eq_abs (rnd _)]
      exact mul_le_mul_of_nonneg_right (abs_rnd _) (norm_nonneg _)
  refine ⟨prod.integral_prod_left, ?_⟩
  unfold sm
  rw [integral_integral_swap prod]
  have z : ∀ t, ∫ x in Set.Ico (0 : ℝ) 1, rnd (x + δ - t) * (h t * kern1 s t) = 0 := by
    intro t
    rw [integral_mul_const, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp only [add_sub_assoc]
    rw [integral_rnd, zero_mul]
  simp only [z, integral_zero]

theorem av_period (Cst σ : ℝ) (hσ : 0 < σ) (sc : Scale) (Φ : ℝ → ℝ → ℝ) (S : Set ℝ)
    (h : ∀ s, 0 < s → IntegrableOn (Φ s) S ∧ ∫ x in S, Φ s x = 0) :
    IntegrableOn (fun x => av Cst σ sc (fun s => Φ s x)) S ∧
      ∫ x in S, av Cst σ sc (fun s => Φ s x) = 0 := by
  cases sc
  · have a := h σ hσ
    have b := h 1 one_pos
    refine ⟨(Integrable.const_mul a.1 _).add (Integrable.const_mul b.1 _), ?_⟩
    simp only [av]
    rw [integral_add (Integrable.const_mul a.1 _) (Integrable.const_mul b.1 _), integral_const_mul,
      integral_const_mul, a.2, b.2, mul_zero, mul_zero, add_zero]
  · exact h 1 one_pos
  · exact h 32 (by norm_num)

theorem int_one {s : ℝ} (hs : 0 < s) : Integrable (fun t => (fun _ : ℝ => (1 : ℝ)) t * kern1 s t) := by
  simpa only [one_mul] using integrable_kern1 hs

theorem int_id {s : ℝ} (hs : 0 < s) : Integrable (fun t => t * kern1 s t) :=
  moment hs measurable_id (C := 1) fun t => by
    rw [one_mul, abs_le]
    constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]

theorem integral_id_kern {s : ℝ} : ∫ t, t * kern1 s t = 0 := by
  have h := integral_neg_eq_self (fun t => t * kern1 s t) volume
  simp only [kern1_neg, neg_mul, integral_neg] at h
  linarith

theorem continuous_sm {s : ℝ} (hs : 0 < s) : Continuous (sm 0 (fun _ => 1) s) := by
  have swap : sm 0 (fun _ => 1) s = fun x => ∫ v, rnd v * kern1 s (x - v) := by
    funext x
    unfold sm
    simp only [add_zero, one_mul]
    have h := integral_sub_left_eq_self (fun t => rnd (x - t) * kern1 s t) volume x
    simp only [sub_sub_cancel] at h
    exact h.symm
  have shift : ∀ x v : ℝ, kern1 s (x - v) ≤ Real.exp (|x| / s) * kern1 s v := by
    intro x v
    have key : Real.sqrt (1 + (v / s) ^ 2) ≤ Real.sqrt (1 + ((x - v) / s) ^ 2) + |x| / s := by
      set a := (x - v) / s with ha
      set d := |x| / s with hd
      have d0 : 0 ≤ d := div_nonneg (abs_nonneg x) hs.le
      have hb : |v / s| ≤ |a| + d := by
        have e : v / s = x / s - a := by rw [ha]; ring
        rw [e, hd, add_comm]
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_div, abs_of_pos hs]
      have r0 := Real.sqrt_nonneg (1 + a ^ 2)
      have ra : |a| ≤ Real.sqrt (1 + a ^ 2) := Real.abs_le_sqrt (by linarith)
      have rs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + a ^ 2 by positivity)
      rw [Real.sqrt_le_left (by positivity)]
      have h2 : (v / s) ^ 2 ≤ (|a| + d) ^ 2 := by
        rw [← sq_abs (v / s)]
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have h3 := mul_le_mul_of_nonneg_right ra d0
      nlinarith [sq_abs a]
    rw [kern1_eq, kern1_eq, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (integral_bump_pos hs).le
    unfold M0.bump
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [swap, continuous_iff_continuousAt]
  intro x0
  refine continuousAt_of_dominated
    (bound := fun v => 1 / 2 * (Real.exp ((|x0| + 1) / s) * kern1 s v))
    (Filter.Eventually.of_forall fun x => ?_) ?_
    (((integrable_kern1 hs).const_mul _).const_mul _)
    (Filter.Eventually.of_forall fun v => ?_)
  · exact (measurable_rnd.mul ((continuous_kern1 s).measurable.comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x0 one_pos] with x hx
    refine Filter.Eventually.of_forall fun v => ?_
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hx' : |x| ≤ |x0| + 1 := by
      have := abs_sub_abs_le_abs_sub x x0
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kern1_pos hs _)]
    refine mul_le_mul (abs_rnd v) ((shift x v).trans ?_) (kern1_pos hs _).le (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx' hs.le)) (kern1_pos hs v).le
  · exact (continuous_const.mul ((continuous_kern1 s).comp
      (continuous_id.sub continuous_const))).continuousAt

/-- The function `φ` of the text. -/
noncomputable def phi (Cst σ : ℝ) (sc : Scale) (x : ℝ) : ℝ := av Cst σ sc (fun s => sm 0 (fun _ => 1) s x)

theorem phi_periodic (Cst σ : ℝ) (sc : Scale) : Function.Periodic (phi Cst σ sc) 1 := by
  intro x
  have e : ∀ s, sm 0 (fun _ => 1) s (x + 1) = sm 0 (fun _ => 1) s x := by
    intro s
    unfold sm
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [show x + 1 + 0 - t = x + 0 - t + 1 by ring, rnd_add_one]
  unfold phi
  simp only [e]

theorem continuous_phi (Cst σ : ℝ) (hσ : 0 < σ) (sc : Scale) : Continuous (phi Cst σ sc) := by
  unfold phi
  cases sc
  · exact ((continuous_sm hσ).const_mul _).add ((continuous_sm one_pos).const_mul _)
  · exact continuous_sm one_pos
  · exact continuous_sm (by norm_num : (0 : ℝ) < 32)

theorem abs_phi {Cst σ : ℝ} (hC : 0 ≤ Cst) (hσ : 0 < σ) (hh : Cst * σ ^ 2 ≤ 1 / 2) (sc : Scale)
    (x : ℝ) : |phi Cst σ sc x| ≤ 1 / 2 := by
  refine abs_av_le hC hσ hh sc fun s hs => ?_
  unfold sm
  rw [← Real.norm_eq_abs]
  have i : Integrable (fun t => 1 / 2 * kern1 s t) := (integrable_kern1 hs).const_mul _
  refine (norm_integral_le_of_norm_le i (Filter.Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · rw [one_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (kern1_pos hs t).le]
    exact mul_le_mul_of_nonneg_right (abs_rnd _) (kern1_pos hs t).le
  · rw [integral_const_mul, integral_kern1 hs, mul_one]

theorem integral_phi (Cst σ : ℝ) (hσ : 0 < σ) (sc : Scale) :
    ∫ t in (0 : ℝ)..1, phi Cst σ sc t = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
  exact (av_period Cst σ hσ sc (sm 0 fun _ => 1) _ fun s hs =>
    sm_period hs 0 measurable_const (int_one hs)).2

/-! ### The means of the displacements -/

theorem toC_split (a : Z2) : toC a = ((a 0 : ℝ) : ℂ) + ((a 1 : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [toC]

theorem hhalf_split : hhalf = ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I := by
  unfold hhalf; push_cast; ring

theorem split_co (z : ℂ) : z = ((co 0 z : ℝ) : ℂ) + ((co 1 z : ℝ) : ℂ) * I := by
  rw [co_zero, co_one, re_add_im]

theorem termK (w : ℝ) (ζ : ℂ) (a : Z2) :
    (w : ℂ) * (ζ - toC a)
      = ((w * (co 0 ζ - a 0) : ℝ) : ℂ) + ((w * (co 1 ζ - a 1) : ℝ) : ℂ) * I := by
  conv_lhs => rw [split_co ζ, toC_split a]
  push_cast; ring

theorem termL (w : ℝ) (ζ : ℂ) (a : Z2) :
    (w : ℂ) * (toC a + hhalf - ζ)
      = ((w * ((a 0 : ℝ) + 1 / 2 - co 0 ζ) : ℝ) : ℂ)
        + ((w * ((a 1 : ℝ) + 1 / 2 - co 1 ζ) : ℝ) : ℂ) * I := by
  conv_lhs => rw [split_co ζ, toC_split a, hhalf_split]
  push_cast; ring

theorem sizes {one : Bool} {ζ u : ℂ} {a : Z2 × Z2} (h : w0 one (ζ - u) a.1 a.2 ≠ 0) (j : Fin 2) :
    |co j ζ - a.1 j| ≤ 1 + ‖u‖ ∧ |(a.2 j : ℝ) + 1 / 2 - co j ζ| ≤ 5 / 2 + ‖u‖ := by
  obtain ⟨h1, h2⟩ := near h j
  rw [co_sub] at h1
  have hu := abs_co_le j u
  rw [abs_le] at h1 h2 hu
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hu.1, hu.2]

theorem lin_le_quad {t : ℝ} : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]

section Means

variable {Cst σ : ℝ} (hC : 0 ≤ Cst) (hσ : 0 < σ) (hh : Cst * σ ^ 2 ≤ 1 / 2)

include hC hσ hh in
theorem sumK (sc : Scale) (one : Bool) (ζ : ℂ) (j : Fin 2) :
    HasSum (fun a : Z2 × Z2 => wt_a Cst σ sc one ζ a.1 a.2 * (co j ζ - a.1 j))
      (if one then phi Cst σ sc (co j ζ) else 0) := by
  set h : ℝ → ℝ := fun t => if one then rnd (co j ζ - t) + t else t with hdef
  have hG : ∀ u : ℂ, HasSum (fun a : Z2 × Z2 => w0 one (ζ - u) a.1 a.2 * (co j ζ - a.1 j))
      (h (co j u)) := by
    intro u
    have H := hasSum_w0_coord one (ζ - u) j (fun k _ => co j ζ - k)
    have e : cm one (co j (ζ - u)) (fun k _ => co j ζ - k) = h (co j u) := by
      rw [co_sub, hdef]
      cases one
      · simp only [cm, Bool.false_eq_true, if_false]; push_cast; ring
      · simp only [cm, if_true, rnd]; ring
    rwa [e] at H
  have H := hasSum_wt hC hσ hh sc one ζ (fun a => co j ζ - a.1 j) 2
    (fun u a ha => (sizes ha j).1.trans (by nlinarith [sq_nonneg (‖u‖ - 1 / 2)])) _ hG
  have val : ∫ u, h (co j u) * kern Cst σ sc u = if one then phi Cst σ sc (co j ζ) else 0 := by
    have i : ∀ s, 0 < s → Integrable (fun t => h t * kern1 s t) := by
      intro s hs
      rw [hdef]
      cases one
      · simpa only [Bool.false_eq_true, if_false] using int_id hs
      · simp only [if_true, add_mul]
        exact (integrable_rnd_mul _ (integrable_kern1 hs)).add (int_id hs)
    rw [(coord hσ sc j i).2]
    cases one
    · rw [if_neg Bool.false_ne_true]
      refine (av_congr hσ sc (Ψ := fun _ => 0) fun s _ => ?_).trans (av_const sc 0)
      simp only [hdef, Bool.false_eq_true, if_false, integral_id_kern]
    · rw [if_pos rfl]
      refine av_congr hσ sc fun s hs => ?_
      simp only [hdef, if_true, add_mul]
      rw [integral_add (integrable_rnd_mul _ (integrable_kern1 hs)) (int_id hs), integral_id_kern,
        add_zero]
      unfold sm
      simp only [add_zero, one_mul]
  rwa [val] at H

include hC hσ hh in
theorem sumL (sc : Scale) (one : Bool) (ζ : ℂ) (j : Fin 2) :
    HasSum (fun a : Z2 × Z2 => wt_a Cst σ sc one ζ a.1 a.2 * ((a.2 j : ℝ) + 1 / 2 - co j ζ))
      (if one then 0 else -phi Cst σ sc (co j ζ + 1 / 2)) := by
  set h : ℝ → ℝ := fun t => if one then -t else -(rnd (co j ζ + 1 / 2 - t)) - t with hdef
  have hG : ∀ u : ℂ, HasSum
      (fun a : Z2 × Z2 => w0 one (ζ - u) a.1 a.2 * ((a.2 j : ℝ) + 1 / 2 - co j ζ)) (h (co j u)) := by
    intro u
    have H := hasSum_w0_coord one (ζ - u) j (fun _ l => (l : ℝ) + 1 / 2 - co j ζ)
    have e : cm one (co j (ζ - u)) (fun _ l => (l : ℝ) + 1 / 2 - co j ζ) = h (co j u) := by
      rw [co_sub, hdef]
      cases one
      · simp only [cm, Bool.false_eq_true, if_false]
        rw [show co j ζ + 1 / 2 - co j u = co j ζ - co j u + 1 / 2 by ring, rnd_half]
        ring
      · simp only [cm, if_true]; push_cast; ring
    rwa [e] at H
  have H := hasSum_wt hC hσ hh sc one ζ (fun a => (a.2 j : ℝ) + 1 / 2 - co j ζ) 4
    (fun u a ha => (sizes ha j).2.trans (by nlinarith [sq_nonneg (‖u‖ - 1 / 2)])) _ hG
  have val : ∫ u, h (co j u) * kern Cst σ sc u
      = if one then 0 else -phi Cst σ sc (co j ζ + 1 / 2) := by
    have i : ∀ s, 0 < s → Integrable (fun t => h t * kern1 s t) := by
      intro s hs
      rw [hdef]
      cases one
      · simp only [Bool.false_eq_true, if_false, sub_mul, neg_mul]
        exact (integrable_rnd_mul _ (integrable_kern1 hs)).neg.sub (int_id hs)
      · simp only [if_true, neg_mul]
        exact (int_id hs).neg
    rw [(coord hσ sc j i).2]
    cases one
    · rw [if_neg Bool.false_ne_true]
      unfold phi
      rw [← av_neg]
      refine av_congr hσ sc fun s hs => ?_
      have i1 : Integrable (fun t => -(rnd (co j ζ + 1 / 2 - t) * kern1 s t)) :=
        (integrable_rnd_mul _ (integrable_kern1 hs)).neg
      simp only [hdef, Bool.false_eq_true, if_false, sub_mul, neg_mul]
      rw [integral_sub i1 (int_id hs), integral_neg, integral_id_kern, sub_zero]
      unfold sm
      simp only [add_zero, one_mul]
    · rw [if_pos rfl]
      refine (av_congr hσ sc (Ψ := fun _ => 0) fun s _ => ?_).trans (av_const sc 0)
      simp only [hdef, if_true, neg_mul, integral_neg, integral_id_kern, neg_zero]
  rwa [val] at H

include hC hσ hh in
theorem csumK (sc : Scale) (one : Bool) (ζ : ℂ) :
    HasSum (fun a : Z2 × Z2 => (wt_a Cst σ sc one ζ a.1 a.2 : ℂ) * (ζ - toC a.1))
      (((if one then phi Cst σ sc (co 0 ζ) else 0 : ℝ) : ℂ)
        + ((if one then phi Cst σ sc (co 1 ζ) else 0 : ℝ) : ℂ) * I) := by
  simp only [termK]
  exact (Complex.hasSum_ofReal.mpr (sumK hC hσ hh sc one ζ 0)).add
    ((Complex.hasSum_ofReal.mpr (sumK hC hσ hh sc one ζ 1)).mul_right I)

include hC hσ hh in
theorem csumL (sc : Scale) (one : Bool) (ζ : ℂ) :
    HasSum (fun a : Z2 × Z2 => (wt_a Cst σ sc one ζ a.1 a.2 : ℂ) * (toC a.2 + hhalf - ζ))
      (((if one then 0 else -phi Cst σ sc (co 0 ζ + 1 / 2) : ℝ) : ℂ)
        + ((if one then 0 else -phi Cst σ sc (co 1 ζ + 1 / 2) : ℝ) : ℂ) * I) := by
  simp only [termL]
  exact (Complex.hasSum_ofReal.mpr (sumL hC hσ hh sc one ζ 0)).add
    ((Complex.hasSum_ofReal.mpr (sumL hC hσ hh sc one ζ 1)).mul_right I)

end Means

end E2bMeans

open E2bMeans M0 E2a

theorem weightMeans_holds : weightMeans := by
  intro Cst σ hC hσ _ hh sc
  refine ⟨phi Cst σ sc, continuous_phi Cst σ hσ sc, phi_periodic Cst σ sc, integral_phi Cst σ hσ sc,
    abs_phi hC hσ hh sc, fun ζ => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := csumK hC hσ hh sc true ζ
    simpa only [if_true, co_zero, co_one] using h
  · have h := csumL hC hσ hh sc true ζ
    simpa only [if_true, ofReal_zero, zero_mul, add_zero] using h
  · have h := csumK hC hσ hh sc false ζ
    simpa only [Bool.false_eq_true, if_false, ofReal_zero, zero_mul, add_zero] using h
  · have h := csumL hC hσ hh sc false ζ
    simp only [Bool.false_eq_true, if_false, co_zero, co_one, ofReal_neg, neg_mul] at h
    rwa [← sub_eq_add_neg] at h

/-! ### The covariance identity -/

namespace E2bMeans

/-- The half-open unit square. -/
def Q : Set ℂ := {ζ : ℂ | ζ.re ∈ Set.Ico (0 : ℝ) 1 ∧ ζ.im ∈ Set.Ico (0 : ℝ) 1}

theorem measurableSet_Q : MeasurableSet Q :=
  (Complex.measurable_re measurableSet_Ico).inter (Complex.measurable_im measurableSet_Ico)

theorem square (j : Fin 2) {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ico 0 1)) :
    IntegrableOn (fun ζ => f (co j ζ)) Q ∧
      ∫ ζ in Q, f (co j ζ) = ∫ x in Set.Ico (0 : ℝ) 1, f x := by
  set F : ℝ → ℝ := (Set.Ico (0 : ℝ) 1).indicator f with hF
  set J : ℝ → ℝ := (Set.Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) with hJ
  have iF : Integrable F := hf.integrable_indicator measurableSet_Ico
  have i1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ico 0 1) :=
    integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have iJ : Integrable J := i1.integrable_indicator measurableSet_Ico
  have vF : ∫ x, F x = ∫ x in Set.Ico (0 : ℝ) 1, f x := integral_indicator measurableSet_Ico
  have vJ : ∫ x, J x = 1 := by
    rw [hJ, integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico]
    simp
  have key : ∀ ζ : ℂ, Q.indicator (fun ζ => f (co j ζ)) ζ
      = F (co j ζ) * J (co (1 - j) ζ) := by
    intro ζ
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [show (1 : Fin 2) - 0 = 1 from rfl, co_zero, co_one, hF, hJ]
      by_cases a : ζ.re ∈ Set.Ico (0 : ℝ) 1 <;> by_cases b : ζ.im ∈ Set.Ico (0 : ℝ) 1
      · rw [Set.indicator_of_mem (show ζ ∈ Q from ⟨a, b⟩), Set.indicator_of_mem a,
          Set.indicator_of_mem b, mul_one, co_zero]
      · rw [Set.indicator_of_notMem (show ζ ∉ Q from fun h => b h.2), Set.indicator_of_notMem b,
          mul_zero]
      · rw [Set.indicator_of_notMem (show ζ ∉ Q from fun h => a h.1), Set.indicator_of_notMem a,
          zero_mul]
      · rw [Set.indicator_of_notMem (show ζ ∉ Q from fun h => a h.1), Set.indicator_of_notMem a,
          zero_mul]
    · rw [show (1 : Fin 2) - 1 = 0 from rfl, co_zero, co_one, hF, hJ]
      by_cases a : ζ.re ∈ Set.Ico (0 : ℝ) 1 <;> by_cases b : ζ.im ∈ Set.Ico (0 : ℝ) 1
      · rw [Set.indicator_of_mem (show ζ ∈ Q from ⟨a, b⟩), Set.indicator_of_mem a,
          Set.indicator_of_mem b, mul_one, co_one]
      · rw [Set.indicator_of_notMem (show ζ ∉ Q from fun h => b h.2), Set.indicator_of_notMem b,
          zero_mul]
      · rw [Set.indicator_of_notMem (show ζ ∉ Q from fun h => a h.1), Set.indicator_of_notMem a,
          mul_zero]
      · rw [Set.indicator_of_notMem (show ζ ∉ Q from fun h => a h.1), Set.indicator_of_notMem a,
          mul_zero]
  have pr : Integrable (fun ζ : ℂ => F (co j ζ) * J (co (1 - j) ζ)) ∧
      ∫ ζ : ℂ, F (co j ζ) * J (co (1 - j) ζ) = (∫ x, F x) * ∫ x, J x := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact ⟨integrable_re_im iF iJ, integral_re_im F J⟩
    · have e : (fun ζ : ℂ => F (co 1 ζ) * J (co (1 - 1) ζ)) = fun ζ => J ζ.re * F ζ.im := by
        funext ζ; rw [show (1 : Fin 2) - 1 = 0 from rfl, co_zero, co_one, mul_comm]
      rw [e, mul_comm]
      exact ⟨integrable_re_im iJ iF, integral_re_im J F⟩
  constructor
  · rw [← integrable_indicator_iff measurableSet_Q, funext key]
    exact pr.1
  · rw [← integral_indicator measurableSet_Q, funext key, pr.2, vF, vJ, mul_one]

end E2bMeans

theorem eqCov_holds : eqCov := by
  intro Cst σ hC hσ _ hh sc one
  set δ : ℝ := if one then 0 else 1 / 2 with hδ
  set ψ : ℝ → ℝ := fun x => av Cst σ sc (fun s => sm δ (fun t => t) s x) with hψ
  set m2 : ℝ := av Cst σ sc (fun s => ∫ t, t ^ 2 * kern1 s t) with hm2
  have i2 : ∀ s, 0 < s → Integrable (fun t : ℝ => t ^ 2 * kern1 s t) := fun s hs =>
    integrable_sq_kern1 hs
  have main : ∀ ζ : ℂ, HasSum (fun a : Z2 × Z2 => wt_a Cst σ sc one ζ a.1 a.2 * offDot ζ a)
      (-(m2 + m2) - ψ (co 0 ζ) - ψ (co 1 ζ)) := by
    intro ζ
    set h : Fin 2 → ℝ → ℝ := fun j t => -(t ^ 2) - rnd (co j ζ + δ - t) * t with hdef
    have hG : ∀ u : ℂ, HasSum (fun a : Z2 × Z2 => w0 one (ζ - u) a.1 a.2 * offDot ζ a)
        (h 0 (co 0 u) + h 1 (co 1 u)) := by
      intro u
      have one_coord : ∀ j : Fin 2, HasSum (fun a : Z2 × Z2 => w0 one (ζ - u) a.1 a.2
          * ((co j ζ - a.1 j) * ((a.2 j : ℝ) + 1 / 2 - co j ζ))) (h j (co j u)) := by
        intro j
        have H := hasSum_w0_coord one (ζ - u) j
          (fun k l => (co j ζ - k) * ((l : ℝ) + 1 / 2 - co j ζ))
        have e : cm one (co j (ζ - u)) (fun k l => (co j ζ - k) * ((l : ℝ) + 1 / 2 - co j ζ))
            = h j (co j u) := by
          simp only [hdef, co_sub, hδ]
          cases one
          · simp only [cm, Bool.false_eq_true, if_false]
            rw [show co j ζ + 1 / 2 - co j u = co j ζ - co j u + 1 / 2 by ring, rnd_half]
            push_cast; ring
          · simp only [cm, if_true, add_zero, rnd]; push_cast; ring
        rwa [e] at H
      have split : (fun a : Z2 × Z2 => w0 one (ζ - u) a.1 a.2 * offDot ζ a)
          = fun a => w0 one (ζ - u) a.1 a.2
                * ((co 0 ζ - a.1 0) * ((a.2 0 : ℝ) + 1 / 2 - co 0 ζ))
              + w0 one (ζ - u) a.1 a.2
                * ((co 1 ζ - a.1 1) * ((a.2 1 : ℝ) + 1 / 2 - co 1 ζ)) := by
        funext a
        have o : offDot ζ a = (co 0 ζ - a.1 0) * ((a.2 0 : ℝ) + 1 / 2 - co 0 ζ)
            + (co 1 ζ - a.1 1) * ((a.2 1 : ℝ) + 1 / 2 - co 1 ζ) := by
          unfold offDot
          rw [toC_split a.1, toC_split a.2, hhalf_split, co_zero, co_one]
          simp [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
            Complex.mul_im]
        rw [o, mul_add]
      rw [split]
      exact (one_coord 0).add (one_coord 1)
    have bound : ∀ (u : ℂ) (a : Z2 × Z2), w0 one (ζ - u) a.1 a.2 ≠ 0 →
        |offDot ζ a| ≤ 10 * (1 + ‖u‖ ^ 2) := by
      intro u a ha
      have b : ∀ j : Fin 2, |(co j ζ - a.1 j) * ((a.2 j : ℝ) + 1 / 2 - co j ζ)|
          ≤ (1 + ‖u‖) * (5 / 2 + ‖u‖) := by
        intro j
        rw [abs_mul]
        exact mul_le_mul (sizes ha j).1 (sizes ha j).2 (abs_nonneg _) (by positivity)
      have o : offDot ζ a = (co 0 ζ - a.1 0) * ((a.2 0 : ℝ) + 1 / 2 - co 0 ζ)
          + (co 1 ζ - a.1 1) * ((a.2 1 : ℝ) + 1 / 2 - co 1 ζ) := by
        unfold offDot
        rw [toC_split a.1, toC_split a.2, hhalf_split, co_zero, co_one]
        simp [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
          Complex.mul_im]
      rw [o]
      refine (abs_add_le _ _).trans ((add_le_add (b 0) (b 1)).trans ?_)
      nlinarith [sq_nonneg (‖u‖ - 1), norm_nonneg u]
    have H := hasSum_wt hC hσ hh sc one ζ (offDot ζ) 10 bound _ hG
    have i : ∀ j s, 0 < s → Integrable (fun t => h j t * kern1 s t) := by
      intro j s hs
      simp only [hdef, sub_mul, neg_mul, mul_assoc]
      exact (i2 s hs).neg.sub (integrable_rnd_mul _ (int_id hs))
    have val : ∀ j, ∫ u, h j (co j u) * kern Cst σ sc u = -m2 - ψ (co j ζ) := by
      intro j
      rw [(coord hσ sc j (i j)).2, hm2, hψ]
      dsimp only
      rw [← av_neg, ← av_sub]
      refine av_congr hσ sc fun s hs => ?_
      have a : Integrable (fun t : ℝ => -(t ^ 2 * kern1 s t)) := (i2 s hs).neg
      simp only [hdef, sub_mul, neg_mul, mul_assoc]
      rw [integral_sub a (integrable_rnd_mul _ (int_id hs)), integral_neg]
      rfl
    have total : ∫ u, (h 0 (co 0 u) + h 1 (co 1 u)) * kern Cst σ sc u
        = -(m2 + m2) - ψ (co 0 ζ) - ψ (co 1 ζ) := by
      simp only [add_mul]
      rw [integral_add (coord hσ sc 0 (i 0)).1 (coord hσ sc 1 (i 1)).1, val 0, val 1]
      ring
    rwa [total] at H
  refine ⟨fun ζ => (main ζ).summable, ?_⟩
  have msec : mSec Cst σ sc = m2 + m2 := by
    unfold mSec
    have e : (fun u : ℂ => ‖u‖ ^ 2 * kern Cst σ sc u)
        = fun u => co 0 u ^ 2 * kern Cst σ sc u + co 1 u ^ 2 * kern Cst σ sc u := by
      funext u; rw [normSq_co, add_mul]
    have c0 := coord (Cst := Cst) hσ sc 0 (h := fun t => t ^ 2) i2
    have c1 := coord (Cst := Cst) hσ sc 1 (h := fun t => t ^ 2) i2
    rw [e, integral_add c0.1 c1.1, c0.2, c1.2]
  have per := av_period Cst σ hσ sc (sm δ fun t => t) (Set.Ico 0 1) fun s hs =>
    sm_period hs δ measurable_id (int_id hs)
  have ψi : IntegrableOn ψ (Set.Ico 0 1) := per.1
  have ψ0 : ∫ x in Set.Ico (0 : ℝ) 1, ψ x = 0 := per.2
  have vQ : volume Q ≠ ⊤ ∧ ∫ _ in Q, (-(m2 + m2)) = -(m2 + m2) := by
    have one1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ico 0 1) :=
      integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    have s := square 0 one1
    have fin : volume Q ≠ ⊤ := by
      have := (integrableOn_const_iff (C := (1 : ℝ))).mp s.1
      rcases this with h | h
      · simp at h
      · exact h.ne
    have v : volume.real Q = 1 := by
      have := s.2
      rw [setIntegral_const, setIntegral_const, Real.volume_real_Ico] at this
      simpa using this
    exact ⟨fin, by rw [setIntegral_const, v, one_smul]⟩
  change ∫ ζ in Q, ∑' a : Z2 × Z2, wt_a Cst σ sc one ζ a.1 a.2 * offDot ζ a = -mSec Cst σ sc
  have f : (fun ζ : ℂ => ∑' a : Z2 × Z2, wt_a Cst σ sc one ζ a.1 a.2 * offDot ζ a)
      = fun ζ => -(m2 + m2) - ψ (co 0 ζ) - ψ (co 1 ζ) := funext fun ζ => (main ζ).tsum_eq
  have c : IntegrableOn (fun _ : ℂ => -(m2 + m2)) Q := integrableOn_const vQ.1
  have s0 := square 0 ψi
  have s1 := square 1 ψi
  have c0 : IntegrableOn (fun ζ => -(m2 + m2) - ψ (co 0 ζ)) Q := Integrable.sub c s0.1
  rw [f, integral_sub c0 s1.1, integral_sub c s0.1, vQ.2, s0.2, s1.2, ψ0, msec, sub_zero, sub_zero]

/-! ### The means of the reference fields -/

namespace E2bMeans

theorem int_walk {f : ℤ → ℝ} {B : ℝ} (h : ∀ n, |f (n + 1) - f n| ≤ B) (n : ℤ) :
    |f n - f 0| ≤ B * |(n : ℝ)| := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (h 0)
  induction n with
  | zero => simp
  | succ i ih =>
    have t := abs_sub_le (f ((i : ℤ) + 1)) (f i) (f 0)
    have e : |(((i : ℤ) + 1 : ℤ) : ℝ)| = |((i : ℤ) : ℝ)| + 1 := by
      push_cast
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ))]
    rw [e, mul_add, mul_one]
    linarith [h i]
  | pred i ih =>
    have t := abs_sub_le (f (-(i : ℤ) - 1)) (f (-(i : ℤ))) (f 0)
    have s := h (-(i : ℤ) - 1)
    rw [sub_add_cancel, abs_sub_comm] at s
    have e : |((-(i : ℤ) - 1 : ℤ) : ℝ)| = |((-(i : ℤ) : ℤ) : ℝ)| + 1 := by
      push_cast
      rw [show -(i : ℝ) - 1 = -((i : ℝ) + 1) by ring, abs_neg, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ))]
    rw [e, mul_add, mul_one]
    linarith

theorem norm_toC_le_sum (a : Z2) : ‖toC a‖ ≤ |(a 0 : ℝ)| + |(a 1 : ℝ)| := by
  rw [toC_split]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- The reference fields grow at most linearly in the index. -/
theorem growth {q m : Z2} (T : TorusFields q m) (i : Fin 2) (x : Z2) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ k : Z2, |T.E0 k i x| ≤ A + B * (|(k 0 : ℝ)| + |(k 1 : ℝ)|)) ∧
      (∀ k : Z2, |T.al0 k i x| ≤ A + B * (|(k 0 : ℝ)| + |(k 1 : ℝ)|)) := by
  set c : Z2 → ℝ := fun d => constField ((toC d + hhalf) / (starRingEnd ℂ) (toC q)) i x with hc
  have half : ∀ k ℓ : Z2, Compatible k ℓ → |T.E0 k i x + T.al0 ℓ i x + c (ℓ - k)| ≤ 1 / 2 := by
    intro k ℓ h
    have e : constField ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)) i x = c (ℓ - k) := by
      have : toC (ℓ - k) = toC ℓ - toC k := by
        apply Complex.ext <;> simp [toC]
      simp only [hc, this]
      ring_nf
    rcases T.half k ℓ h i x with h1 | h1 <;> rw [e] at h1 <;> rw [h1] <;> norm_num
  set S : ℝ := |c 0| + |c (-(Pi.single 0 1))| + |c (-(Pi.single 1 1))| with hS
  set B : ℝ := 1 + 2 * S with hB
  have S0 : 0 ≤ S := by positivity
  have B0 : 0 ≤ B := by positivity
  have cS : ∀ j : Fin 2, |c (-(Pi.single j 1))| ≤ S := by
    intro j
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [hS]; linarith [abs_nonneg (c 0), abs_nonneg (c (-(Pi.single 1 1)))]
    · rw [hS]; linarith [abs_nonneg (c 0), abs_nonneg (c (-(Pi.single 0 1)))]
  have c0S : |c 0| ≤ S := by
    rw [hS]; linarith [abs_nonneg (c (-(Pi.single 0 1))), abs_nonneg (c (-(Pi.single 1 1)))]
  have self : ∀ k : Z2, Compatible k k := fun k j => Or.inl (sub_self _)
  have step : ∀ (k : Z2) (j : Fin 2), |T.E0 (k + Pi.single j 1) i x - T.E0 k i x| ≤ B := by
    intro k j
    have comp : Compatible (k + Pi.single j 1) k := by
      intro n
      have e : k n - (k + Pi.single j 1 : Z2) n = -(Pi.single j 1 : Z2) n := by
        rw [Pi.add_apply]; ring
      rw [e, Pi.single_apply]
      split_ifs <;> simp
    have h1 := half _ _ comp
    have h2 := half _ _ (self k)
    rw [show k - (k + Pi.single j 1) = -(Pi.single j 1 : Z2) by abel] at h1
    rw [sub_self] at h2
    have a := cS j
    rw [abs_le] at h1 h2 a c0S ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, a.1, a.2, c0S.1, c0S.2]
  have Eb : ∀ k : Z2, |T.E0 k i x| ≤ |T.E0 ![0, 0] i x| + B * (|(k 0 : ℝ)| + |(k 1 : ℝ)|) := by
    intro k
    have w0' := int_walk (f := fun n => T.E0 ![n, 0] i x) (B := B) (fun n => by
      have e : (![n + 1, 0] : Z2) = ![n, 0] + Pi.single 0 1 := by
        funext t; fin_cases t <;> simp
      rw [e]
      exact step _ 0) (k 0)
    have w1' := int_walk (f := fun n => T.E0 ![k 0, n] i x) (B := B) (fun n => by
      have e : (![k 0, n + 1] : Z2) = ![k 0, n] + Pi.single 1 1 := by
        funext t; fin_cases t <;> simp
      rw [e]
      exact step _ 1) (k 1)
    have ek : (![k 0, k 1] : Z2) = k := by
      funext t; fin_cases t <;> rfl
    rw [ek] at w1'
    have t1 := abs_sub_abs_le_abs_sub (T.E0 k i x) (T.E0 ![k 0, 0] i x)
    have t2 := abs_sub_abs_le_abs_sub (T.E0 ![k 0, 0] i x) (T.E0 ![0, 0] i x)
    rw [mul_add]
    linarith
  refine ⟨|T.E0 ![0, 0] i x| + 1 / 2 + S, B, by positivity, B0, fun k => ?_, fun k => ?_⟩
  · linarith [Eb k]
  · have h := half _ _ (self k)
    rw [sub_self] at h
    have e := Eb k
    have a := c0S
    rw [abs_le] at h a e ⊢
    constructor <;> linarith [h.1, h.2, a.1, a.2, e.1, e.2]

section Fields

variable {Cst σ : ℝ} (hC : 0 ≤ Cst) (hσ : 0 < σ) (hh : Cst * σ ^ 2 ≤ 1 / 2)

include hC hσ hh in
/-- A function of linear growth in the first index is summable against the weights. -/
theorem summable_lin (sc : Scale) (one : Bool) (ζ : ℂ) (g : Z2 × Z2 → ℝ) (A B : ℝ) (hA : 0 ≤ A)
    (hB : 0 ≤ B)
    (hg : ∀ a : Z2 × Z2, Compatible a.1 a.2 → |g a| ≤ A + B * (|(a.1 0 : ℝ)| + |(a.1 1 : ℝ)|)) :
    Summable (fun a : Z2 × Z2 => wt_a Cst σ sc one ζ a.1 a.2 * g a) := by
  set D : ℝ := |co 0 ζ| + |co 1 ζ| + 2 with hD
  have D0 : 0 ≤ D := by positivity
  refine (hasSum_wt hC hσ hh sc one ζ g (A + B * (D + 4)) (fun u a ha => ?_) _
    (fun u => (summable_w0_mul one (ζ - u) g).hasSum)).summable
  have k : ∀ j : Fin 2, |(a.1 j : ℝ)| ≤ |co j ζ| + 1 + ‖u‖ := by
    intro j
    have h := (sizes ha j).1
    have t := abs_sub_abs_le_abs_sub (a.1 j : ℝ) (co j ζ)
    rw [abs_sub_comm] at t
    linarith
  have h1 := hg a ((w0_facts one (ζ - u) a.1 a.2).2.2 ha).1
  have h2 : |(a.1 0 : ℝ)| + |(a.1 1 : ℝ)| ≤ D + 2 * ‖u‖ := by
    rw [hD]; linarith [k 0, k 1]
  have h3 : D + 2 * ‖u‖ ≤ (D + 4) * (1 + ‖u‖ ^ 2) := by
    have := mul_nonneg D0 (sq_nonneg ‖u‖)
    nlinarith [sq_nonneg (‖u‖ - 1 / 2)]
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hB
  have h5 := mul_nonneg hA (sq_nonneg ‖u‖)
  nlinarith [h1, h4, h5]

end Fields

theorem mean_hasSum {q : Z2} (hq : q ≠ 0) (w : Z2 × Z2 → ℝ) (F : Z2 × Z2 → Fin 2 → Z2 → ℝ)
    (h : ∀ i x, Summable fun a => w a * F a i x) :
    HasSum (fun a => (w a : ℂ) * mean q (F a)) (mean q (fun i x => ∑' a, w a * F a i x)) := by
  have hfin := G1a0.fund_finite hq
  unfold mean
  simp only [finsum_mem_eq_finite_toFinset_sum _ hfin, ← mul_div_assoc, Finset.mul_sum]
  refine HasSum.div_const (hasSum_sum fun x _ => ?_) _
  have h0 := Complex.hasSum_ofReal.mpr (h 0 x).hasSum
  have h1 := (Complex.hasSum_ofReal.mpr (h 1 x).hasSum).mul_right I
  have e : (fun a => (w a : ℂ) * ((F a 0 x : ℂ) + (F a 1 x : ℂ) * I))
      = fun a => ((w a * F a 0 x : ℝ) : ℂ) + ((w a * F a 1 x : ℝ) : ℂ) * I := by
    funext a; push_cast; ring
  rw [e]
  exact h0.add h1

theorem mean_shift {q : Z2} (hq : q ≠ 0) (F : Fin 2 → Z2 → ℝ) (hF : mean q F = 0) (c : ℂ) :
    mean q (fun i x => F i x + constField c i x) = c := by
  have hfin := G1a0.fund_finite hq
  have N0 : (NN q : ℂ) ≠ 0 := by
    have : NN q ≠ 0 := by
      unfold NN
      rw [Ne, Complex.normSq_eq_zero]
      intro h
      apply hq
      have h0 := congrArg Complex.re h
      have h1 := congrArg Complex.im h
      simp [toC] at h0 h1
      funext t; fin_cases t
      exacts [h0, h1]
    exact_mod_cast this
  have card : (hfin.toFinset.card : ℂ) = (NN q : ℂ) := by
    have h := G1a0.fund_ncard hq
    rw [Set.ncard_eq_toFinset_card _ hfin] at h
    exact_mod_cast h
  unfold mean at hF ⊢
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hF ⊢
  have s0 : ∑ x ∈ hfin.toFinset, ((F 0 x : ℂ) + (F 1 x : ℂ) * I) = 0 :=
    (div_eq_zero_iff.mp hF).resolve_right N0
  have e : ∀ x : Z2, (((F 0 x + constField c 0 x : ℝ) : ℂ)
        + ((F 1 x + constField c 1 x : ℝ) : ℂ) * I) = ((F 0 x : ℂ) + (F 1 x : ℂ) * I) + c := by
    intro x
    have c0 : constField c 0 x = c.re := rfl
    have c1 : constField c 1 x = c.im := rfl
    rw [c0, c1]
    conv_rhs => rw [← re_add_im c]
    push_cast; ring
  simp only [e]
  rw [Finset.sum_add_distrib, s0, zero_add, Finset.sum_const, nsmul_eq_mul, card,
    mul_div_cancel_left₀ c N0]

end E2bMeans

theorem fieldMeans_holds : fieldMeans := by
  intro q m hq T Cst σ hC hσ _ hh sc one ζ
  have sE : ∀ i x, Summable fun a : Z2 × Z2 => wt_a Cst σ sc one ζ a.1 a.2 * T.E ζ a.1 i x := by
    intro i x
    obtain ⟨A, B, hA, hB, hE, _⟩ := growth T i x
    set N : ℝ := ‖(starRingEnd ℂ) (toC q)‖ with hN
    have N0 : 0 ≤ N := norm_nonneg _
    refine summable_lin hC hσ hh sc one ζ (fun a => T.E ζ a.1 i x) (A + ‖ζ‖ / N) (B + 1 / N)
      (by positivity) (by positivity) fun a _ => ?_
    unfold TorusFields.E
    have c : |constField ((ζ - toC a.1) / (starRingEnd ℂ) (toC q)) i x|
        ≤ (‖ζ‖ + (|(a.1 0 : ℝ)| + |(a.1 1 : ℝ)|)) / N := by
      refine (abs_constField_le _ _ _).trans ?_
      rw [norm_div]
      exact div_le_div_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_toC_le_sum _))) N0
    refine (abs_add_le _ _).trans ((add_le_add (hE a.1) c).trans (le_of_eq ?_))
    ring
  have sA : ∀ i x, Summable fun a : Z2 × Z2 => wt_a Cst σ sc one ζ a.1 a.2 * T.al ζ a.2 i x := by
    intro i x
    obtain ⟨A, B, hA, hB, _, hal⟩ := growth T i x
    set N : ℝ := ‖(starRingEnd ℂ) (toC q)‖ with hN
    have N0 : 0 ≤ N := norm_nonneg _
    refine summable_lin hC hσ hh sc one ζ (fun a => T.al ζ a.2 i x)
      (A + 2 * B + (‖ζ‖ + ‖hhalf‖ + 2) / N) (B + 1 / N) (by positivity) (by positivity)
      fun a ha => ?_
    have l : ∀ j : Fin 2, |(a.2 j : ℝ)| ≤ |(a.1 j : ℝ)| + 1 := by
      intro j
      have d : |(a.2 j : ℝ) - a.1 j| ≤ 1 := by
        have e : (a.2 j : ℝ) - a.1 j = ((a.2 j - a.1 j : ℤ) : ℝ) := by push_cast; ring
        rw [e]
        rcases ha j with h | h <;> rw [h] <;> norm_num
      have t := abs_sub_abs_le_abs_sub (a.2 j : ℝ) (a.1 j)
      linarith
    have l2 : |(a.2 0 : ℝ)| + |(a.2 1 : ℝ)| ≤ |(a.1 0 : ℝ)| + |(a.1 1 : ℝ)| + 2 := by
      linarith [l 0, l 1]
    unfold TorusFields.al
    have c : |constField ((toC a.2 + hhalf - ζ) / (starRingEnd ℂ) (toC q)) i x|
        ≤ (|(a.1 0 : ℝ)| + |(a.1 1 : ℝ)| + 2 + ‖hhalf‖ + ‖ζ‖) / N := by
      refine (abs_constField_le _ _ _).trans ?_
      rw [norm_div]
      refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) N0
      exact (norm_add_le _ _).trans (add_le_add ((norm_toC_le_sum _).trans l2) le_rfl)
    have e0 := (hal a.2).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left l2 hB))
    refine (abs_add_le _ _).trans ((add_le_add e0 c).trans (le_of_eq ?_))
    ring
  refine ⟨sE, sA, ?_, ?_⟩
  · have H := mean_hasSum hq (fun a => wt_a Cst σ sc one ζ a.1 a.2) (fun a => T.E ζ a.1) sE
    have e : ∀ a : Z2 × Z2, mean q (T.E ζ a.1) = (ζ - toC a.1) / (starRingEnd ℂ) (toC q) :=
      fun a => mean_shift hq (T.E0 a.1) (T.E0_mean a.1) _
    simp only [e, ← mul_div_assoc] at H
    have K : HasSum (fun a : Z2 × Z2 => (wt_a Cst σ sc one ζ a.1 a.2 : ℂ) * (ζ - toC a.1))
        (meanK Cst σ sc one ζ) := (csumK hC hσ hh sc one ζ).summable.hasSum
    exact H.unique (K.div_const _)
  · have H := mean_hasSum hq (fun a => wt_a Cst σ sc one ζ a.1 a.2) (fun a => T.al ζ a.2) sA
    have e : ∀ a : Z2 × Z2,
        mean q (T.al ζ a.2) = (toC a.2 + hhalf - ζ) / (starRingEnd ℂ) (toC q) :=
      fun a => mean_shift hq (T.al0 a.2) (T.al0_mean a.2) _
    simp only [e, ← mul_div_assoc] at H
    have L : HasSum (fun a : Z2 × Z2 => (wt_a Cst σ sc one ζ a.1 a.2 : ℂ) * (toC a.2 + hhalf - ζ))
        (meanL Cst σ sc one ζ) := (csumL hC hσ hh sc one ζ).summable.hasSum
    exact H.unique (L.div_const _)

theorem covIdentity_holds : covIdentity := ⟨weightMeans_holds, eqCov_holds, fieldMeans_holds⟩

end FinalRotors

#print axioms FinalRotors.weightMeans_holds
#print axioms FinalRotors.eqCov_holds
#print axioms FinalRotors.fieldMeans_holds
#print axioms FinalRotors.covIdentity_holds
