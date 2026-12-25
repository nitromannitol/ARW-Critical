/-
The concentration of the visits of the walks in a cube when the starts are random: an independent
number of particles at every site, with a finite exponential moment, and particles which come in
from the exterior boundary.
-/
import StoredChipsThreshold.VisitTails
import StoredChipsThreshold.InputLaw

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks ArwPoint

namespace HeightStacks.Threshold

variable {d : ℕ}

/-! ### Independence and product measures -/

/-- The integral of a product of functions of distinct coordinates. -/
private lemma lintegral_prod_coords {ι X : Type*} [MeasurableSpace X] (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (s : Finset ι) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ ω, ∏ i ∈ s, f i (ω i) ∂Measure.infinitePi μ = ∏ i ∈ s, ∫⁻ x, f i x ∂μ i := by
  exact (lintegral_prod_eq_prod_lintegral_of_indepFun s _
    (iIndepFun_infinitePi (P := μ) (X := f) hf) fun i => (hf i).comp (measurable_pi_apply i)).trans
      (Finset.prod_congr rfl fun i _ =>
        (measurePreserving_eval_infinitePi μ i).lintegral_comp (hf i))

/-- A function on `Q` extended to all sites. -/
private def extQ (Q : Finset (Site d)) {α : Type*} [Inhabited α] (c : Q → α) (y : Site d) : α :=
  if h : y ∈ Q then c ⟨y, h⟩ else default

private lemma measurable_extQ (Q : Finset (Site d)) {α : Type*} [Inhabited α] [MeasurableSpace α] :
    Measurable (extQ Q : (Q → α) → Site d → α) := by
  refine Measurable.of_eval fun y => ?_
  by_cases h : y ∈ Q
  · simp only [extQ, dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [extQ, dite_eq_right h]
    exact measurable_const

/-- Starts read from the directions outside `Q` are independent of the directions in `Q`: a bound
for every fixed start may be used under the integral over the starts. -/
theorem lintegral_starts_le [NeZero d] (Q O : Finset (Site d)) (hQO : Disjoint Q O)
    (T : DirSt d → Q → ℕ) (hTm : Measurable T)
    (hT : ∀ e e' : DirSt d, (∀ u ∈ O, e u = e' u) → T e = T e')
    (f : (Q → ℕ) → DirSt d → ℝ≥0∞) (hfm : ∀ c, Measurable (f c))
    (hf : ∀ c, ∀ e e' : DirSt d, (∀ y ∈ Q, e y = e' y) → f c e = f c e')
    (B : (Q → ℕ) → ℝ≥0∞) (hB : ∀ c, ∫⁻ e, f c e ∂dirLaw d ≤ B c) :
    ∫⁻ e, f (T e) e ∂dirLaw d ≤ ∫⁻ e, B (T e) ∂dirLaw d := by
  have hind : IndepFun (fun (e : DirSt d) (u : O) => e u) (fun (e : DirSt d) (y : Q) => e y)
      (dirLaw d) := by
    unfold dirLaw
    exact (iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id).indepFun_finset O Q
      hQO.symm fun i => measurable_pi_apply i
  set I : (Q → ℕ) → DirSt d → ℝ≥0∞ := fun c e => if T e = c then 1 else 0 with hI
  have hIm : ∀ c, Measurable (I c) := fun c =>
    Measurable.ite (hTm (measurableSet_singleton c)) measurable_const measurable_const
  have expand : ∀ (G : (Q → ℕ) → ℝ≥0∞) (e : DirSt d), G (T e) = ∑' c, I c e * G c := by
    intro G e
    rw [tsum_eq_single (T e)]
    · simp [hI]
    · intro c hc
      simp [hI, Ne.symm hc]
  have split : ∀ c, ∫⁻ e, I c e * f c e ∂dirLaw d
      = (∫⁻ e, I c e ∂dirLaw d) * ∫⁻ e, f c e ∂dirLaw d := by
    intro c
    set φ : (O → ℕ → Fin d × Bool) → ℝ≥0∞ := fun a => I c (extQ O a) with hφ
    set ψ : (Q → ℕ → Fin d × Bool) → ℝ≥0∞ := fun a => f c (extQ Q a) with hψ
    have e1 : I c = φ ∘ fun (e : DirSt d) (u : O) => e u := by
      funext e
      have : T e = T (extQ O fun u : O => e u) := hT _ _ fun u hu => by simp [extQ, hu]
      simp only [hφ, hI, Function.comp_apply, ← this]
    have e2 : f c = ψ ∘ fun (e : DirSt d) (y : Q) => e y := by
      funext e
      exact hf c _ _ fun y hy => by simp [extQ, hy]
    have hφm : Measurable φ := (hIm c).comp (measurable_extQ O)
    have hψm : Measurable ψ := (hfm c).comp (measurable_extQ Q)
    have h := hind.comp hφm hψm
    rw [← e1, ← e2] at h
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hIm c) (hfm c) h
  calc ∫⁻ e, f (T e) e ∂dirLaw d
      = ∫⁻ e, ∑' c, I c e * f c e ∂dirLaw d :=
        lintegral_congr fun e => expand (fun c => f c e) e
    _ = ∑' c, ∫⁻ e, I c e * f c e ∂dirLaw d :=
        lintegral_tsum fun c => ((hIm c).mul (hfm c)).aemeasurable
    _ ≤ ∑' c, ∫⁻ e, I c e * B c ∂dirLaw d := by
        refine ENNReal.tsum_le_tsum fun c => ?_
        rw [split c, lintegral_mul_const _ (hIm c)]
        exact mul_le_mul_right (hB c) _
    _ = ∫⁻ e, ∑' c, I c e * B c ∂dirLaw d :=
        (lintegral_tsum fun c => ((hIm c).mul_const _).aemeasurable).symm
    _ = ∫⁻ e, B (T e) ∂dirLaw d := lintegral_congr fun e => (expand B e).symm

/-! ### The walks and the potential -/

/-- The visits read only the starts and the directions at the sites of `Q`. -/
theorem walkVisits_congr (Q : Finset (Site d)) (t t' : Site d → ℕ) (e e' : DirSt d)
    (ht : ∀ y ∈ Q, t y = t' y) (he : ∀ y ∈ Q, e y = e' y) :
    walkVisits Q t e = walkVisits Q t' e' := by
  have hreq : required Q t e (fun _ => store 0) = required Q t' e' (fun _ => store 0) := by
    funext u x
    unfold required
    split_ifs with hx
    · have : ∑ y ∈ Q, upto (sentTo e y x) (u y) = ∑ y ∈ Q, upto (sentTo e' y x) (u y) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have : sentTo e y x = sentTo e' y x := by
          funext n
          unfold sentTo
          rw [he y hy]
        rw [this]
      rw [ht x hx, this]
    · rfl
  unfold walkVisits jumps
  rw [hreq]

/-- The potential as a sum over the sites. -/
private theorem gpot_eq_sum (Q : Finset (Site d)) (f : Site d → ℝ) {x : Site d} (hx : x ∈ Q) :
    gpot Q f x = ∑ y ∈ Q, greenAt d Q x y * f y := by
  rw [gpot, ext0, dite_eq_left hx, ← Finset.sum_coe_sort Q]
  unfold pot Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [greenAt, dite_eq_left ⟨hx, y.2⟩]

private lemma measurable_odo [NeZero d] (Q : Finset (Site d)) (h : Site d → ℕ) (x : Site d) :
    Measurable fun a : DirSt d => walkOdo d Q h a x := by
  have hst : Measurable fun a : DirSt d => ((h, fun y k => some (a y k)) : Stacks d) :=
    measurable_const.prodMk (Measurable.of_eval fun y => Measurable.of_eval fun k =>
      (measurable_of_finite fun p : Fin d × Bool => (some p : Instr d)).comp
        ((measurable_pi_apply k).comp (measurable_pi_apply y)))
  exact (odoVMeas_holds d Q x).comp hst

private lemma measurable_deliver (O : Finset (Site d)) (bd : Site d → ℕ) (y : Site d) :
    Measurable fun e : DirSt d => deliver O e bd y := by
  refine Finset.measurable_sum _ fun u _ => ?_
  simp only [sentTo, Finset.card_filter]
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (measurable_of_finite fun a : Fin d × Bool => if nbr u a = y then 1 else 0).comp
    ((measurable_pi_apply k).comp (measurable_pi_apply u))

/-- A function which vanishes off `Q`, summed against the numbers of arrivals at the sites. -/
private lemma sum_mul_card (Q : Finset (Site d)) (G : Site d → ℝ) (hG : ∀ v, v ∉ Q → G v = 0)
    {α : Type*} (s : Finset α) (v : α → Site d) :
    ∑ y ∈ Q, G y * ((s.filter fun a => v a = y).card : ℝ) = ∑ a ∈ s, G (v a) := by
  simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (hG _ h).symm

/-- The mean number of entering particles, summed against a function which vanishes off `Q`. -/
private lemma sum_enter (Q : Finset (Site d)) (G : Site d → ℝ) (hG : ∀ v, v ∉ Q → G v = 0)
    (bd : Site d → ℕ) :
    ∑ y ∈ Q, G y * enterMean Q (fun u => (bd u : ℝ)) y
      = ∑ u ∈ outerBd Q, (bd u : ℝ) * ((∑ a : Fin d × Bool, G (nbr u a)) / (2 * (d : ℝ))) := by
  unfold enterMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← sum_mul_card Q G hG Finset.univ (nbr u), Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-! ### The exponential moments of the starts -/

private lemma exp_sub_one_le (g φ G : ℝ) (hG0 : 0 ≤ G) (hG : G ≤ g) (hφ : |φ| * g ≤ 1) :
    Real.exp (φ * G) - 1 ≤ (φ + g * φ ^ 2) * G := by
  have h1 : |φ * G| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hG0]
    exact (mul_le_mul_of_nonneg_left hG (abs_nonneg _)).trans hφ
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2
  have h3 : (φ * G) ^ 2 ≤ g * φ ^ 2 * G := by
    have := mul_le_mul_of_nonneg_left hG (mul_nonneg (sq_nonneg φ) hG0)
    nlinarith
  linarith

/-- An exponential moment near `0` of a law with a finite exponential moment: the factor `K`
stands for the second moment divided by the mean. -/
private lemma law_mgf (ν : Measure ℕ) (p : ℝ≥0) (hν : InputLaw ν p) :
    ∃ K t0 : ℝ, 1 ≤ K ∧ 0 < t0 ∧ ∀ t : ℝ, |t| ≤ t0 →
      ∫⁻ n : ℕ, ENNReal.ofReal (Real.exp (t * n)) ∂ν
        ≤ ENNReal.ofReal (Real.exp (p * (t + K * t ^ 2))) := by
  have := hν.prob
  obtain ⟨a, ha, hint⟩ := hν.expMoment
  have hle : ∀ (t : ℝ) (n : ℕ), t ≤ a → Real.exp (t * n) ≤ Real.exp (a * n) := fun t n ht =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n))
  have hI : ∀ t : ℝ, t ≤ a → Integrable (fun n : ℕ => Real.exp (t * n)) ν := by
    intro t ht
    refine hint.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun n => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact hle t n ht
  have h1 : Integrable (fun n : ℕ => (n : ℝ)) ν := by
    refine (hint.const_mul a⁻¹).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun n => ?_)
    rw [Real.norm_eq_abs, Nat.abs_cast, inv_mul_eq_div, le_div_iff₀ ha]
    linarith [Real.add_one_le_exp (a * (n : ℝ))]
  have toL : ∀ (t B : ℝ), t ≤ a → ∫ n : ℕ, Real.exp (t * n) ∂ν ≤ B →
      ∫⁻ n : ℕ, ENNReal.ofReal (Real.exp (t * n)) ∂ν ≤ ENNReal.ofReal B := by
    intro t B ht h
    rw [← ofReal_integral_eq_lintegral_ofReal (hI t ht) (ae_of_all _ fun n => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal h
  rcases eq_or_ne p 0 with hp | hp
  · have h0 : (fun n : ℕ => (n : ℝ)) =ᵐ[ν] 0 := by
      refine (integral_eq_zero_iff_of_nonneg (fun n => Nat.cast_nonneg n) h1).1 ?_
      rw [hν.mean, hp, NNReal.coe_zero]
    refine ⟨1, a, le_rfl, ha, fun t ht => toL t _ ((le_abs_self t).trans ht) (le_of_eq ?_)⟩
    rw [hp, NNReal.coe_zero, zero_mul, Real.exp_zero]
    have : (fun n : ℕ => Real.exp (t * n)) =ᵐ[ν] fun _ => 1 :=
      h0.mono fun n hn => by
        have hn' : (n : ℝ) = 0 := hn
        simp only [hn', mul_zero, Real.exp_zero]
    rw [integral_congr_ae this, integral_const, probReal_univ, one_smul]
  · have hp0 : (0 : ℝ) < p := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp)
    set E := ∫ n : ℕ, Real.exp (a * n) ∂ν with hE
    have hE0 : 0 ≤ E := integral_nonneg fun n => (Real.exp_pos _).le
    set C := 8 * E / a ^ 2 with hC
    refine ⟨max 1 (C / p), a / 2, le_max_left _ _, half_pos ha, fun t ht => ?_⟩
    have hta : t ≤ a := (le_abs_self t).trans (ht.trans (by linarith))
    refine toL t _ hta ?_
    have hpt : ∀ n : ℕ, Real.exp (t * n)
        ≤ 1 + t * n + t ^ 2 * (8 / a ^ 2) * Real.exp (a * n) := by
      intro n
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h2 : Real.exp (t * n) - 1 - t * n ≤ (t * n) ^ 2 * Real.exp |t * n| := by
        rcases le_or_gt |t * (n : ℝ)| 1 with h | h
        · refine ((abs_le.1 (Real.abs_exp_sub_one_sub_id_le h)).2).trans ?_
          exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (abs_nonneg _))
        · have h3 : (1 : ℝ) ≤ (t * n) ^ 2 := by
            rw [← sq_abs]
            exact one_le_pow₀ h.le
          rcases le_total 0 (t * (n : ℝ)) with h4 | h4
          · rw [abs_of_nonneg h4]
            refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le h3)
            linarith
          · have h5 : Real.exp (t * n) ≤ 1 := Real.exp_le_one_iff.2 h4
            have h6 : |t * (n : ℝ)| ≤ (t * n) ^ 2 := by
              rw [← sq_abs]
              exact le_self_pow₀ h.le two_ne_zero
            have h7 := le_mul_of_one_le_right (sq_nonneg (t * (n : ℝ)))
              (Real.one_le_exp (abs_nonneg (t * (n : ℝ))))
            rw [abs_of_nonpos h4] at h6 h7 ⊢
            linarith
      have h8 : (n : ℝ) ^ 2 ≤ 8 / a ^ 2 * Real.exp (a * n / 2) := by
        have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ a * n / 2 by positivity)
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ a * n / 2 := by positivity
        nlinarith
      have h9 : Real.exp |t * n| ≤ Real.exp (a * n / 2) := by
        refine Real.exp_le_exp.2 ?_
        rw [abs_mul, Nat.abs_cast]
        exact (mul_le_mul_of_nonneg_right ht hn).trans (le_of_eq (by ring))
      have h10 : (t * n) ^ 2 * Real.exp |t * n| ≤ t ^ 2 * (8 / a ^ 2) * Real.exp (a * n) := by
        have e : Real.exp (a * n) = Real.exp (a * n / 2) * Real.exp (a * n / 2) := by
          rw [← Real.exp_add, add_halves]
        rw [mul_pow, e]
        have := mul_le_mul h8 h9 (Real.exp_pos _).le (by positivity)
        have := mul_le_mul_of_nonneg_left this (sq_nonneg t)
        refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
      linarith
    have hi1 : Integrable (fun n : ℕ => 1 + t * n) ν := (integrable_const 1).add (h1.const_mul t)
    have hi2 : Integrable (fun n : ℕ => t ^ 2 * (8 / a ^ 2) * Real.exp (a * n)) ν :=
      hint.const_mul _
    have h11 : ∫ n : ℕ, Real.exp (t * n) ∂ν ≤ 1 + t * p + t ^ 2 * C := by
      refine (integral_mono (hI t hta) (hi1.add hi2) hpt).trans (le_of_eq ?_)
      rw [integral_add' hi1 hi2, integral_add (integrable_const 1) (h1.const_mul t),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        hν.mean, ← hE, hC]
      ring
    have h12 : t ^ 2 * C ≤ p * (max 1 (C / p) * t ^ 2) := by
      have h13 : C ≤ p * max 1 (C / p) := by
        have := mul_le_mul_of_nonneg_left (le_max_right 1 (C / (p : ℝ))) hp0.le
        rwa [mul_div_cancel₀ _ hp0.ne'] at this
      refine (mul_le_mul_of_nonneg_left h13 (sq_nonneg t)).trans (le_of_eq (by ring))
    refine h11.trans (le_trans ?_ (Real.add_one_le_exp _))
    rw [mul_add, mul_comm t (p : ℝ)]
    linarith

/-- The starts of the independent numbers. -/
private lemma lintegral_iid_starts (Q : Finset (Site d)) (G : Site d → ℝ) (g φ K t0 : ℝ)
    (hG0 : ∀ v, 0 ≤ G v) (hG : ∀ v, G v ≤ g) (hK : 1 ≤ K) (hφ : |φ| * g ≤ t0)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (p : ℝ≥0)
    (hν : ∀ t : ℝ, |t| ≤ t0 → ∫⁻ n : ℕ, ENNReal.ofReal (Real.exp (t * n)) ∂ν
      ≤ ENNReal.ofReal (Real.exp (p * (t + K * t ^ 2)))) :
    ∫⁻ N, ENNReal.ofReal (Real.exp (φ * ∑ y ∈ Q, G y * (N y : ℝ))) ∂iidInput d ν
      ≤ ENNReal.ofReal (Real.exp (p * ((φ + K * g * φ ^ 2) * ∑ y ∈ Q, G y))) := by
  have e : ∀ N : Site d → ℕ, ENNReal.ofReal (Real.exp (φ * ∑ y ∈ Q, G y * (N y : ℝ)))
      = ∏ y ∈ Q, ENNReal.ofReal (Real.exp (φ * G y * (N y : ℝ))) := by
    intro N
    rw [Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    exact Finset.prod_congr rfl fun y _ => by rw [mul_assoc]
  rw [lintegral_congr e]
  unfold iidInput
  rw [lintegral_prod_coords _ Q (fun y (n : ℕ) => ENNReal.ofReal (Real.exp (φ * G y * (n : ℝ))))
    (fun _ => measurable_of_countable _), Finset.mul_sum, Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  refine Finset.prod_le_prod fun y _ => ?_
  have h1 : |φ * G y| ≤ t0 := by
    rw [abs_mul, abs_of_nonneg (hG0 y)]
    exact (mul_le_mul_of_nonneg_left (hG y) (abs_nonneg _)).trans hφ
  refine (hν _ h1).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left ?_ p.coe_nonneg)))
  have h2 : (φ * G y) ^ 2 ≤ g * φ ^ 2 * G y := by
    have := mul_le_mul_of_nonneg_left (hG y) (mul_nonneg (sq_nonneg φ) (hG0 y))
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one hK)
  linarith

/-- One entering particle. -/
private lemma lintegral_arrow [NeZero d] (G : Site d → ℝ) (g φ : ℝ) (hG0 : ∀ v, 0 ≤ G v)
    (hG : ∀ v, G v ≤ g) (hφ : |φ| * g ≤ 1) (u : Site d) :
    ∫⁻ a, ENNReal.ofReal (Real.exp (φ * G (nbr u a)))
        ∂(PMF.uniformOfFintype (Fin d × Bool)).toMeasure
      ≤ ENNReal.ofReal (Real.exp ((φ + g * φ ^ 2)
          * ((∑ a : Fin d × Bool, G (nbr u a)) / (2 * (d : ℝ))))) := by
  have hd : (0 : ℝ) < 2 * (d : ℝ) := by
    have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  have hc : (Fintype.card (Fin d × Bool) : ℝ) = 2 * (d : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring
  have hμ : ∀ a, (PMF.uniformOfFintype (Fin d × Bool)).toMeasure {a}
      = ENNReal.ofReal (2 * (d : ℝ))⁻¹ := fun a => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), PMF.uniformOfFintype_apply,
      ← hc, ENNReal.ofReal_inv_of_pos (hc.symm ▸ hd), ENNReal.ofReal_natCast]
  rw [lintegral_fintype]
  simp_rw [hμ]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∑ a : Fin d × Bool, Real.exp (φ * G (nbr u a))
      ≤ ∑ a : Fin d × Bool, (1 + (φ + g * φ ^ 2) * G (nbr u a)) :=
    Finset.sum_le_sum fun a _ => by
      have := exp_sub_one_le g φ _ (hG0 (nbr u a)) (hG (nbr u a)) hφ
      linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hc,
    ← Finset.mul_sum] at h1
  refine (mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hd.le)).trans ?_
  have : (2 * (d : ℝ) + (φ + g * φ ^ 2) * ∑ a : Fin d × Bool, G (nbr u a)) * (2 * (d : ℝ))⁻¹
      = (φ + g * φ ^ 2) * ((∑ a : Fin d × Bool, G (nbr u a)) / (2 * (d : ℝ))) + 1 := by
    rw [add_mul, mul_inv_cancel₀ hd.ne', add_comm, mul_assoc, ← div_eq_mul_inv]
  rw [this]
  exact Real.add_one_le_exp _

/-- The entering particles. -/
private lemma lintegral_enter [NeZero d] (Q O : Finset (Site d)) (G : Site d → ℝ)
    (hout : ∀ v, v ∉ Q → G v = 0) (g φ : ℝ) (hG0 : ∀ v, 0 ≤ G v) (hG : ∀ v, G v ≤ g)
    (hφ : |φ| * g ≤ 1) (bd : Site d → ℕ) :
    ∫⁻ e, ENNReal.ofReal (Real.exp (φ * ∑ y ∈ Q, G y * (deliver O e bd y : ℝ))) ∂dirLaw d
      ≤ ENNReal.ofReal (Real.exp ((φ + g * φ ^ 2) * ∑ u ∈ O,
          (bd u : ℝ) * ((∑ a : Fin d × Bool, G (nbr u a)) / (2 * (d : ℝ))))) := by
  have hsum : ∀ e : DirSt d, ∑ y ∈ Q, G y * (deliver O e bd y : ℝ)
      = ∑ u ∈ O, ∑ k ∈ Finset.range (bd u), G (nbr u (e u k)) := by
    intro e
    simp_rw [deliver, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => sum_mul_card Q G hout _ _
  have hexp : ∀ e : DirSt d,
      ENNReal.ofReal (Real.exp (φ * ∑ y ∈ Q, G y * (deliver O e bd y : ℝ)))
        = ∏ u ∈ O, ∏ k ∈ Finset.range (bd u),
            ENNReal.ofReal (Real.exp (φ * G (nbr u (e u k)))) := by
    intro e
    rw [hsum, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  have hm : ∀ u : Site d,
      Measurable fun a : Fin d × Bool => ENNReal.ofReal (Real.exp (φ * G (nbr u a))) :=
    fun _ => measurable_of_finite _
  rw [lintegral_congr hexp]
  unfold dirLaw
  rw [lintegral_prod_coords _ O (fun u (v : ℕ → Fin d × Bool) => ∏ k ∈ Finset.range (bd u),
      ENNReal.ofReal (Real.exp (φ * G (nbr u (v k)))))
    (fun u => Finset.measurable_prod _ fun k _ => (hm u).comp (measurable_pi_apply k)),
    Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  refine Finset.prod_le_prod fun u _ => ?_
  have e : (φ + g * φ ^ 2) * ((bd u : ℝ) * ((∑ a : Fin d × Bool, G (nbr u a)) / (2 * (d : ℝ))))
      = ∑ _k ∈ Finset.range (bd u),
          (φ + g * φ ^ 2) * ((∑ a : Fin d × Bool, G (nbr u a)) / (2 * (d : ℝ))) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [lintegral_prod_coords _ (Finset.range (bd u))
      (fun _ a => ENNReal.ofReal (Real.exp (φ * G (nbr u a)))) (fun _ => hm u),
    e, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  exact Finset.prod_le_prod fun _ _ => lintegral_arrow G g φ hG0 hG hφ u

/-! ### Random starts -/

/-- The starts in `Q`: the particles there, the Poisson particles and those which come in. -/
private def starts (Q : Finset (Site d)) (h bd N : Site d → ℕ) (e : DirSt d) (y : Q) : ℕ :=
  h y + N y + deliver (outerBd Q) e bd y

private lemma measurable_starts (Q : Finset (Site d)) (h bd : Site d → ℕ) :
    Measurable fun ω : (Site d → ℕ) × DirSt d => starts Q h bd ω.1 ω.2 :=
  Measurable.of_eval fun y => (measurable_const.add
    ((measurable_pi_apply (y : Site d)).comp measurable_fst)).add
      ((measurable_deliver (outerBd Q) bd y).comp measurable_snd)

/-- A bound for every fixed start gives a bound for the random starts. -/
private lemma lintegral_prod_starts_le [NeZero d] (Q : Finset (Site d)) (h bd : Site d → ℕ)
    (μ : Measure (Site d → ℕ)) [SFinite μ]
    (H : (Q → ℕ) → DirSt d → ℝ≥0∞) (hHm : ∀ c, Measurable (H c))
    (hHQ : ∀ c, ∀ e e' : DirSt d, (∀ y ∈ Q, e y = e' y) → H c e = H c e')
    (B : (Q → ℕ) → ℝ≥0∞) (hB : ∀ c, ∫⁻ e, H c e ∂dirLaw d ≤ B c) :
    ∫⁻ ω, H (starts Q h bd ω.1 ω.2) ω.2 ∂μ.prod (dirLaw d)
      ≤ ∫⁻ N, ∫⁻ e, B (starts Q h bd N e) ∂dirLaw d ∂μ := by
  have : IsProbabilityMeasure (dirLaw d) := by
    unfold dirLaw
    infer_instance
  have hm : Measurable fun ω : (Site d → ℕ) × DirSt d => H (starts Q h bd ω.1 ω.2) ω.2 :=
    (measurable_from_prod_countable_right (f := fun q : (Q → ℕ) × DirSt d => H q.1 q.2) hHm).comp
      ((measurable_starts Q h bd).prodMk measurable_snd)
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_mono fun N => ?_
  refine lintegral_starts_le Q (outerBd Q) Finset.disjoint_sdiff (starts Q h bd N)
    ((measurable_starts Q h bd).comp measurable_prodMk_left) (fun e e' he => ?_) H hHm hHQ B hB
  funext y
  have : deliver (outerBd Q) e bd y = deliver (outerBd Q) e' bd y := by
    refine Finset.sum_congr rfl fun u hu => ?_
    unfold sentTo
    rw [he u hu]
  simp only [starts, this]

/-- The exponential moment of the potential of the random starts. -/
private lemma lintegral_exp_starts [NeZero d] (Q : Finset (Site d)) (h bd : Site d → ℕ)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (p : ℝ≥0)
    (G : Site d → ℝ) (hout : ∀ v, v ∉ Q → G v = 0) (g φ K t0 : ℝ) (hG0 : ∀ v, 0 ≤ G v)
    (hG : ∀ v, G v ≤ g) (hK : 1 ≤ K) (hφ : |φ| * g ≤ 1) (hφ0 : |φ| * g ≤ t0)
    (hν : ∀ t : ℝ, |t| ≤ t0 → ∫⁻ n : ℕ, ENNReal.ofReal (Real.exp (t * n)) ∂ν
      ≤ ENNReal.ofReal (Real.exp (p * (t + K * t ^ 2)))) :
    ∫⁻ N, ∫⁻ e, ENNReal.ofReal (Real.exp (φ * ∑ y ∈ Q, G y
          * ((extQ Q (starts Q h bd N e) y : ℕ) : ℝ))) ∂dirLaw d ∂iidInput d ν
      ≤ ENNReal.ofReal (Real.exp (φ * (∑ y ∈ Q, G y * (h y : ℝ))
          + p * ((φ + K * g * φ ^ 2) * ∑ y ∈ Q, G y)
          + (φ + g * φ ^ 2) * ∑ y ∈ Q, G y * enterMean Q (fun u => (bd u : ℝ)) y)) := by
  set A0 := ENNReal.ofReal (Real.exp (φ * ∑ y ∈ Q, G y * (h y : ℝ))) with hA0
  set A1 : (Site d → ℕ) → ℝ≥0∞ :=
    fun N => ENNReal.ofReal (Real.exp (φ * ∑ y ∈ Q, G y * (N y : ℝ))) with hA1
  set A2 : DirSt d → ℝ≥0∞ := fun e => ENNReal.ofReal
    (Real.exp (φ * ∑ y ∈ Q, G y * (deliver (outerBd Q) e bd y : ℝ))) with hA2
  have hprod : ∀ N e, ENNReal.ofReal (Real.exp (φ * ∑ y ∈ Q, G y
      * ((extQ Q (starts Q h bd N e) y : ℕ) : ℝ))) = A0 * A1 N * A2 e := by
    intro N e
    have e1 : ∑ y ∈ Q, G y * ((extQ Q (starts Q h bd N e) y : ℕ) : ℝ)
        = (∑ y ∈ Q, G y * (h y : ℝ)) + (∑ y ∈ Q, G y * (N y : ℝ))
          + ∑ y ∈ Q, G y * (deliver (outerBd Q) e bd y : ℝ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [extQ, dite_eq_left hy, starts, Nat.cast_add, mul_add]
    simp only [hA0, hA1, hA2]
    rw [e1, mul_add, mul_add, Real.exp_add, Real.exp_add,
      ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hA1m : Measurable A1 :=
    (Real.measurable_exp.comp ((Finset.measurable_sum _ fun y _ =>
      ((measurable_of_countable fun n : ℕ => (n : ℝ)).comp
        (measurable_pi_apply y)).const_mul (G y)).const_mul φ)).ennreal_ofReal
  have hA2m : Measurable A2 :=
    (Real.measurable_exp.comp ((Finset.measurable_sum _ fun y _ =>
      ((measurable_of_countable fun n : ℕ => (n : ℝ)).comp
        (measurable_deliver (outerBd Q) bd y)).const_mul (G y)).const_mul φ)).ennreal_ofReal
  have h2 : ∫⁻ N, ∫⁻ e, A0 * A1 N * A2 e ∂dirLaw d ∂iidInput d ν
      = A0 * (∫⁻ N, A1 N ∂iidInput d ν) * ∫⁻ e, A2 e ∂dirLaw d := by
    rw [← lintegral_const_mul _ hA1m, ← lintegral_mul_const _ (hA1m.const_mul _)]
    exact lintegral_congr fun N => lintegral_const_mul _ hA2m
  rw [lintegral_congr fun N => lintegral_congr fun e => hprod N e, h2]
  refine (mul_le_mul' (mul_le_mul_right
    (lintegral_iid_starts Q G g φ K t0 hG0 hG hK hφ0 ν p hν) _)
    (lintegral_enter Q (outerBd Q) G hout g φ hG0 hG hφ bd)).trans (le_of_eq ?_)
  rw [hA0, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le), ← Real.exp_add,
    ← Real.exp_add, ← sum_enter Q G hout bd]

/-- The argument of the exponential moment of the starts for a small argument of the visits. -/
private lemma arg_bounds (g k θ K τ : ℝ) (hg : 1 ≤ g) (hk : |k| ≤ g) (hK : 1 ≤ K) (hτ : τ ≤ 1)
    (hθ : |θ| ≤ τ / (4 * g)) :
    |(Real.exp θ - 1) / (1 - k * (Real.exp θ - 1))| * g ≤ τ ∧
      (Real.exp θ - 1) / (1 - k * (Real.exp θ - 1))
          + K * g * ((Real.exp θ - 1) / (1 - k * (Real.exp θ - 1))) ^ 2
        ≤ θ + 25 * (K * g) * θ ^ 2 := by
  have hg0 : 0 ≤ g := le_trans zero_le_one hg
  have hθg : 4 * g * |θ| ≤ τ := by
    rw [le_div_iff₀ (by positivity)] at hθ
    linarith
  have hθ' : |θ| ≤ 1 / (4 * g) := hθ.trans (by gcongr)
  have hθ1 : |θ| ≤ 1 := by
    have : |θ| * 1 ≤ |θ| * (4 * g) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg θ)
    linarith
  have h1 := (exponent_le g k θ hg hk hθ').2
  set φ := (Real.exp θ - 1) / (1 - k * (Real.exp θ - 1)) with hφdef
  have h4 : |φ| ≤ 4 * |θ| := by
    have hx2 : |Real.exp θ - 1| ≤ 2 * |θ| := Real.abs_exp_sub_one_le hθ1
    have hkx : |k * (Real.exp θ - 1)| ≤ 1 / 2 := by
      rw [abs_mul]
      refine (mul_le_mul hk hx2 (abs_nonneg _) hg0).trans ?_
      linarith
    have h2 := (le_abs_self _).trans hkx
    have h3 : (0 : ℝ) < 1 - k * (Real.exp θ - 1) := by linarith
    rw [hφdef, abs_div, abs_of_pos h3, div_le_iff₀ h3]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - k * (Real.exp θ - 1) by linarith)
      (show (0 : ℝ) ≤ 4 * |θ| by positivity)
    linarith
  refine ⟨(mul_le_mul_of_nonneg_right h4 hg0).trans (by linarith), ?_⟩
  have h5 : φ ^ 2 ≤ (4 * |θ|) ^ 2 := by
    rw [← sq_abs φ]
    exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  rw [mul_pow, sq_abs] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (le_trans zero_le_one hK) hg0)
  have h7 : g * θ ^ 2 ≤ K * g * θ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hg0 hK) (sq_nonneg θ)
  linarith

/-- The visits from random starts are finite and have the exponential moments of `tail_of_mgf`. -/
private lemma random_mgf [NeZero d] (Q : Finset (Site d)) (h bd : Site d → ℕ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (p : ℝ≥0) (K t0 τ : ℝ) (hK : 1 ≤ K) (hτ1 : τ ≤ 1) (hτ0 : τ ≤ t0)
    (hν : ∀ t : ℝ, |t| ≤ t0 → ∫⁻ n : ℕ, ENNReal.ofReal (Real.exp (t * n)) ∂ν
      ≤ ENNReal.ofReal (Real.exp (p * (t + K * t ^ 2))))
    {x : Site d} (hx : x ∈ Q) (g : ℝ) (hg : 1 ≤ g) (hG0 : ∀ v, 0 ≤ greenAt d Q x v)
    (hG : ∀ v, greenAt d Q x v ≤ g) (w : ℝ)
    (hw : w = ∑ y ∈ Q, greenAt d Q x y * ((h y : ℝ) + p + enterMean Q (fun u => (bd u : ℝ)) y))
    (hw0 : 0 ≤ w) (F : (Q → ℕ) → DirSt d → ℕ∞) (hF : ∀ c e, F c e = walkOdo d Q (extQ Q c) e x)
    (hFm : ∀ c, Measurable (F c))
    (hFQ : ∀ c, ∀ e e' : DirSt d, (∀ y ∈ Q, e y = e' y) → F c e = F c e') :
    (∀ᵐ ω ∂(iidInput d ν).prod (dirLaw d),
        F (starts Q h bd ω.1 ω.2) ω.2 ≠ ⊤) ∧
      ∀ θ : ℝ, |θ| ≤ τ / (4 * g) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((F (starts Q h bd ω.1 ω.2) ω.2).toNat : ℝ)))
            ∂(iidInput d ν).prod (dirLaw d)
          ≤ ENNReal.ofReal (Real.exp ((θ + 25 * (K * g) * θ ^ 2) * w)) := by
  have : IsProbabilityMeasure (iidInput d ν) := by
    unfold iidInput
    infer_instance
  have : IsProbabilityMeasure (dirLaw d) := by
    unfold dirLaw
    infer_instance
  have hg0 : 0 ≤ g := le_trans zero_le_one hg
  set G : Site d → ℝ := fun y => greenAt d Q x y with hGdef
  have hGout : ∀ v, v ∉ Q → G v = 0 := fun v hv => by simp [hGdef, greenAt, hv]
  constructor
  · have hsm : ∀ c, MeasurableSet {e | F c e = ⊤} := fun c => hFm c (measurableSet_singleton ⊤)
    have h1 := lintegral_prod_starts_le Q h bd (iidInput d ν)
      (fun c => {e | F c e = ⊤}.indicator 1) (fun c => measurable_const.indicator (hsm c))
      (fun c e e' he => by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hFQ c e e' he, Pi.one_apply])
      (fun _ => 0) (fun c => by
        rw [lintegral_indicator_one (hsm c), nonpos_iff_eq_zero, measure_eq_zero_iff_ae_notMem]
        have h0 := (walkMgf_anyDim Q (extQ Q c) ⟨x, hx⟩ 0 (by simp)).1
        rw [← dirLaw_eq_arrowMeasure] at h0
        refine h0.mono fun e he => ?_
        rw [Set.mem_ofPred_eq, hF]
        exact he)
    simp only [lintegral_zero, nonpos_iff_eq_zero] at h1
    have hS : MeasurableSet
        {ω : (Site d → ℕ) × DirSt d | F (starts Q h bd ω.1 ω.2) ω.2 = ⊤} :=
      ((measurable_from_prod_countable_right (f := fun q : (Q → ℕ) × DirSt d => F q.1 q.2)
        hFm).comp ((measurable_starts Q h bd).prodMk measurable_snd)) (measurableSet_singleton ⊤)
    rw [ae_iff]
    simp only [ne_eq, not_not]
    refine (lintegral_indicator_one hS).symm.trans (Eq.trans (lintegral_congr fun ω => ?_) h1)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  · intro θ hθ
    have hk : |G x - 1| ≤ g := abs_le.2 ⟨by linarith [hG0 x], by linarith [hG x]⟩
    have h1 := (exponent_le g (G x - 1) θ hg hk (hθ.trans (by gcongr))).1
    obtain ⟨hφg, hM⟩ := arg_bounds g (G x - 1) θ K τ hg hk hK hτ1 hθ
    set φ := (Real.exp θ - 1) / (1 - (G x - 1) * (Real.exp θ - 1)) with hφdef
    have hKg : g ≤ K * g := le_mul_of_one_le_left hg0 hK
    have hφM : φ ≤ φ + K * g * φ ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg (hg0.trans hKg) (sq_nonneg _))
    have hMM : φ + g * φ ^ 2 ≤ φ + K * g * φ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hKg (sq_nonneg φ)
      linarith
    have hB : ∀ c, ∫⁻ e, ENNReal.ofReal (Real.exp (θ * ((F c e).toNat : ℝ))) ∂dirLaw d
        ≤ ENNReal.ofReal (Real.exp (φ * ∑ y ∈ Q, G y * ((extQ Q c y : ℕ) : ℝ))) := by
      intro c
      have e1 : meanVisits d Q (extQ Q c) ⟨x, hx⟩ = ∑ y ∈ Q, G y * ((extQ Q c y : ℕ) : ℝ) := by
        rw [← gpot_eq_meanVisits Q (extQ Q c) hx, gpot_eq_sum Q _ hx]
      have h2 := (walkMgf_anyDim Q (extQ Q c) ⟨x, hx⟩ θ h1).2
      rw [e1, ← dirLaw_eq_arrowMeasure] at h2
      simp only [hF]
      exact h2
    refine (lintegral_prod_starts_le Q h bd (iidInput d ν)
      (fun c e => ENNReal.ofReal (Real.exp (θ * ((F c e).toNat : ℝ))))
      (fun c => (Real.measurable_exp.comp
        (((measurable_of_countable fun n : ℕ∞ => (n.toNat : ℝ)).comp (hFm c)).const_mul
          θ)).ennreal_ofReal)
      (fun c e e' he => by simp only [hFQ c e e' he]) _ hB).trans ?_
    refine (lintegral_exp_starts Q h bd ν p G hGout g φ K t0 hG0 hG hK (hφg.trans hτ1)
      (hφg.trans hτ0) hν).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have hsplit : w = (∑ y ∈ Q, G y * (h y : ℝ)) + p * (∑ y ∈ Q, G y)
        + ∑ y ∈ Q, G y * enterMean Q (fun u => (bd u : ℝ)) y := by
      rw [hw, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by simp only [hGdef]; ring
    have h3 : φ * (∑ y ∈ Q, G y * (h y : ℝ))
        ≤ (φ + K * g * φ ^ 2) * ∑ y ∈ Q, G y * (h y : ℝ) :=
      mul_le_mul_of_nonneg_right hφM
        (Finset.sum_nonneg fun y _ => mul_nonneg (hG0 y) (Nat.cast_nonneg _))
    have h4 : (φ + g * φ ^ 2) * (∑ y ∈ Q, G y * enterMean Q (fun u => (bd u : ℝ)) y)
        ≤ (φ + K * g * φ ^ 2) * ∑ y ∈ Q, G y * enterMean Q (fun u => (bd u : ℝ)) y := by
      refine mul_le_mul_of_nonneg_right hMM
        (Finset.sum_nonneg fun y _ => mul_nonneg (hG0 y) ?_)
      unfold enterMean
      exact Finset.sum_nonneg fun u _ =>
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    have h5 := mul_le_mul_of_nonneg_right hM hw0
    refine le_trans ?_ h5
    conv_rhs => rw [hsplit]
    linarith

/-! ### The claim -/

-- The limit is raised: this one statement sets up the whole claim, and elaborating it did not
-- finish
-- within the default number of heartbeats.
set_option maxHeartbeats 800000 in
theorem inputVisitDeviation_holds (killedWalkGreenBounds : KilledWalkGreenBounds)
    (h8 : LegalListSupremum) : Iid.InputVisitDeviation := by
  intro d _ ν p hν
  have := hν.prob
  obtain ⟨K, t0, hK, ht0, hmom⟩ := law_mgf ν p hν
  obtain ⟨⟨C, -, hb⟩, -, -⟩ := killedWalkGreenBounds d
  set τ := min 1 t0 with hτ
  have hτ0 : 0 < τ := lt_min one_pos ht0
  have hτ1 : τ ≤ 1 := min_le_left _ _
  set C' := max C 2 with hC'
  have hC2 : (2 : ℝ) ≤ C' := le_max_right _ _
  have hC0 : 0 < C' := by linarith
  set L := K / τ with hL
  have hKL : K ≤ L := by
    rw [hL, le_div_iff₀ hτ0]
    exact mul_le_of_le_one_right (le_trans zero_le_one hK) hτ1
  have hL1 : 1 ≤ L := hK.trans hKL
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  refine ⟨1 / (100 * (L * C')), by positivity, fun m hm z => ?_⟩
  intro Q h bd x hx s hs w
  have hgb : (1 : ℝ) / 2 ≤ gBound d m := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    unfold gBound
    split
    · linarith
    · have h2 : Real.log 2 ≤ Real.log (2 * (m : ℝ)) :=
        Real.log_le_log two_pos (by linarith)
      linarith [Real.log_two_gt_d9]
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = C' * gBound d m := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by
    have := mul_le_mul hC2 hgb (by norm_num) hC0.le
    linarith
  have hg0 : 0 ≤ g := le_trans zero_le_one hg1
  have hbd := (hb m hm z Q subset_rfl).2
  have hG0 : ∀ v, 0 ≤ greenAt d Q x v := fun v => (hbd x v).1
  have hGg : ∀ v, greenAt d Q x v ≤ g := fun v =>
    ((hbd x v).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))).trans_eq hg.symm
  obtain ⟨F, hFdef⟩ : ∃ F : (Q → ℕ) → DirSt d → ℕ∞,
      F = fun c e => walkOdo d Q (extQ Q c) e x := ⟨_, rfl⟩
  have hV : ∀ ω : (Site d → ℕ) × DirSt d,
      walkVisits Q (testInput Q (fun y => h y + ω.1 y) bd ω.2) ω.2 x
        = F (starts Q h bd ω.1 ω.2) ω.2 := by
    intro ω
    simp only [hFdef, ← walkVisits_eq_walkOdo h8]
    exact congrFun (walkVisits_congr Q _ _ _ _
      (fun y hy => by simp [extQ, hy, starts, testInput]) fun _ _ => rfl) x
  have hFQ : ∀ c, ∀ e e' : DirSt d, (∀ y ∈ Q, e y = e' y) → F c e = F c e' := by
    intro c e e' he
    simp only [hFdef, ← walkVisits_eq_walkOdo h8]
    exact congrFun (walkVisits_congr Q _ _ e e' (fun _ _ => rfl) he) x
  have hFm : ∀ c, Measurable (F c) := fun c => by
    rw [hFdef]
    exact measurable_odo Q _ x
  have hw : w = ∑ y ∈ Q, greenAt d Q x y
      * ((h y : ℝ) + p + enterMean Q (fun u => (bd u : ℝ)) y) := gpot_eq_sum Q _ hx
  have hw0 : 0 ≤ w := by
    rw [hw]
    refine Finset.sum_nonneg fun y _ => mul_nonneg (hG0 y)
      (add_nonneg (add_nonneg (Nat.cast_nonneg _) p.coe_nonneg) ?_)
    unfold enterMean
    exact Finset.sum_nonneg fun u _ =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
  obtain ⟨hfin, hmgf⟩ := random_mgf Q h bd ν p K t0 τ hK hτ1 (min_le_right _ _) hmom hx g hg1
    hG0 hGg w hw hw0 F (fun c e => by rw [hFdef]) hFm hFQ
  have hVm : Measurable fun ω : (Site d → ℕ) × DirSt d =>
      ((F (starts Q h bd ω.1 ω.2) ω.2).toNat : ℝ) :=
    (measurable_of_countable fun n : ℕ∞ => (n.toNat : ℝ)).comp
      ((measurable_from_prod_countable_right (f := fun q : (Q → ℕ) × DirSt d => F q.1 q.2)
        hFm).comp ((measurable_starts Q h bd).prodMk measurable_snd))
  -- the form of `tail_of_mgf`, with `L * g` for the bound of the Green function
  have hLg : 1 ≤ L * g := one_le_mul_of_one_le_of_one_le hL1 hg1
  have hmgf' : ∀ θ : ℝ, |θ| ≤ 1 / (4 * (L * g)) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((F (starts Q h bd ω.1 ω.2) ω.2).toNat : ℝ)))
          ∂(iidInput d ν).prod (dirLaw d)
        ≤ ENNReal.ofReal (Real.exp ((θ + 25 * (L * g) * θ ^ 2) * w)) := by
    intro θ hθ
    have h1 : 1 / (4 * (L * g)) ≤ τ / (4 * g) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h2 : τ * (4 * (L * g)) = K * (4 * g) := by
        rw [hL]
        field_simp
      exact (le_mul_of_one_le_left (by positivity) hK).trans h2.ge
    refine (hmgf θ (hθ.trans h1)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right ?_ hw0)))
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKL hg0) (sq_nonneg θ)
    linarith
  have htail := tail_of_mgf _ _ hVm (L * g) w s hLg hw0 hs hmgf'
  have hexp : 1 / (100 * (L * C')) * s ^ 2 / (gBound d m * (w + s))
      = s ^ 2 / (100 * (L * g) * (w + s)) := by
    rw [hg, one_div_mul_eq_div, div_div]
    congr 1
    ring
  rw [hexp]
  refine (measure_mono_ae ?_).trans htail
  filter_upwards [hfin] with ω ha hbad
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 ha
  rw [← hr, ENat.toNat_natCast]
  by_contra hcon
  exact hbad ⟨r, (hV ω).trans hr.symm, not_lt.1 hcon⟩

end HeightStacks.Threshold
