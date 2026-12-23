import FinalRotors.W1
import FinalRotors.E2a

/-!
# The three tests keep a weight of order `σ`

Away from the wall strips the rule at a nearby point gives each of the three pairs at least `σ / 3`, and the
smoothing kernel puts a fixed share of its mass on the disc of radius `σ / 4`.
-/

namespace FinalRotors

open AlignedRotor Complex MeasureTheory Set

namespace W1W

/-- Case I, one coordinate: the likelier choice of `ℓ` keeps at least a half, the other at least `σ`. -/
theorem coordI {σ t s : ℝ} (σ0 : 0 < σ) (σs : σ ≤ 1 / 4) (off : ∀ n : ℤ, 2 * σ < |t - n / 2|)
    (hs : |s - t| ≤ σ / 2) :
    round s = round t ∧
      (let k := round t
       let ℓ := if (k : ℝ) ≤ t then k else k - 1
       1 / 2 ≤ (if ℓ = k then s - k + 1 / 2 else if ℓ = k - 1 then 1 / 2 - (s - k) else 0) ∧
       σ ≤ (if 2 * k - 1 - ℓ = k then s - k + 1 / 2
              else if 2 * k - 1 - ℓ = k - 1 then 1 / 2 - (s - k) else 0)) := by
  have hr := abs_le.1 (abs_sub_round t)
  have hs' := abs_le.1 hs
  have up : t - round t < 1 / 2 - 2 * σ := by
    have h := off (2 * round t + 1)
    have e : t - ((2 * round t + 1 : ℤ) : ℝ) / 2 = (t - round t) - 1 / 2 := by
      push_cast
      ring
    rw [e, abs_of_nonpos (by linarith [hr.2])] at h
    linarith
  have lo : -(1 / 2 - 2 * σ) < t - round t := by
    have h := off (2 * round t - 1)
    have e : t - ((2 * round t - 1 : ℤ) : ℝ) / 2 = (t - round t) + 1 / 2 := by
      push_cast
      ring
    rw [e, abs_of_nonneg (by linarith [hr.1])] at h
    linarith
  have mid : 2 * σ < |t - round t| := by
    have h := off (2 * round t)
    have e : t - ((2 * round t : ℤ) : ℝ) / 2 = t - round t := by
      push_cast
      ring
    rwa [e] at h
  refine ⟨?_, ?_⟩
  · rw [round_eq s, Int.floor_eq_iff]
    constructor <;> linarith [hs'.1, hs'.2]
  · dsimp only
    by_cases h : (round t : ℝ) ≤ t
    · rw [abs_of_nonneg (by linarith)] at mid
      rw [if_pos h, if_pos rfl, if_neg (by omega), if_pos (by omega)]
      constructor <;> linarith [hs'.1, hs'.2]
    · have h' := not_le.1 h
      rw [abs_of_neg (by linarith)] at mid
      rw [if_neg h, if_neg (by omega), if_pos rfl, if_pos (by omega)]
      constructor <;> linarith [hs'.1, hs'.2]

/-- Case II, one coordinate: the same for the choice of `k`. -/
theorem coordII {σ t s : ℝ} (σ0 : 0 < σ) (σs : σ ≤ 1 / 4) (off : ∀ n : ℤ, 2 * σ < |t - n / 2|)
    (hs : |s - t| ≤ σ / 2) :
    ⌊s⌋ = ⌊t⌋ ∧
      (let ℓ := ⌊t⌋
       let k := if (ℓ : ℝ) + 1 / 2 ≤ t then ℓ + 1 else ℓ
       1 / 2 ≤ (if k = ℓ + 1 then s - ℓ else if k = ℓ then 1 - (s - ℓ) else 0) ∧
       σ ≤ (if 2 * ℓ + 1 - k = ℓ + 1 then s - ℓ
              else if 2 * ℓ + 1 - k = ℓ then 1 - (s - ℓ) else 0)) := by
  have h0 := Int.floor_le t
  have h1 := Int.lt_floor_add_one t
  have hs' := abs_le.1 hs
  have lo : 2 * σ < t - ⌊t⌋ := by
    have h := off (2 * ⌊t⌋)
    have e : t - ((2 * ⌊t⌋ : ℤ) : ℝ) / 2 = t - ⌊t⌋ := by
      push_cast
      ring
    rwa [e, abs_of_nonneg (by linarith)] at h
  have up : t - ⌊t⌋ < 1 - 2 * σ := by
    have h := off (2 * ⌊t⌋ + 2)
    have e : t - ((2 * ⌊t⌋ + 2 : ℤ) : ℝ) / 2 = (t - ⌊t⌋) - 1 := by
      push_cast
      ring
    rw [e, abs_of_nonpos (by linarith)] at h
    linarith
  have mid : 2 * σ < |t - ⌊t⌋ - 1 / 2| := by
    have h := off (2 * ⌊t⌋ + 1)
    have e : t - ((2 * ⌊t⌋ + 1 : ℤ) : ℝ) / 2 = t - ⌊t⌋ - 1 / 2 := by
      push_cast
      ring
    rwa [e] at h
  refine ⟨?_, ?_⟩
  · rw [Int.floor_eq_iff]
    constructor <;> linarith [hs'.1, hs'.2]
  · dsimp only
    by_cases h : (⌊t⌋ : ℝ) + 1 / 2 ≤ t
    · rw [abs_of_nonneg (by linarith)] at mid
      rw [if_pos h, if_pos rfl, if_neg (by omega), if_pos (by omega)]
      constructor <;> linarith [hs'.1, hs'.2]
    · have h' := not_le.1 h
      rw [abs_of_neg (by linarith)] at mid
      rw [if_neg h, if_neg (by omega), if_pos rfl, if_pos (by omega)]
      constructor <;> linarith [hs'.1, hs'.2]

/-- Two factors, one of them at least a half and the other at least `σ` or a half. -/
theorem prod_ge {σ : ℝ} (σ0 : 0 < σ) (σs : σ ≤ 1 / 4) (f : Fin 2 → ℝ) (j : Fin 2)
    (hj : σ ≤ f j) (ho : ∀ i, i ≠ j → 1 / 2 ≤ f i) : σ / 3 ≤ ∏ i, f i := by
  rw [Fin.prod_univ_two]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · have h := mul_le_mul hj (ho 1 (by decide)) (by norm_num) (σ0.le.trans hj)
    linarith
  · have h := mul_le_mul (ho 0 (by decide)) hj σ0.le (le_trans (by norm_num) (ho 0 (by decide)))
    linarith

/-- The rule at a point near the centre gives each of the three pairs at least `σ / 3`. -/
theorem w0_ge {σ : ℝ} (σ0 : 0 < σ) (σs : σ ≤ 1 / 4) (one : Bool) (ζ y : ℂ) (hw : ¬ NearWall σ ζ)
    (hre : |y.re - ζ.re| ≤ σ / 2) (him : |y.im - ζ.im| ≤ σ / 2) (a : Option (Fin 2)) :
    σ / 3 ≤ w0 one y (testPair one ζ a).1 (testPair one ζ a).2 := by
  have off : ∀ i, ∀ n : ℤ, 2 * σ < |zco ζ i - n / 2| := by
    intro i n
    by_contra h
    refine hw ⟨n, ?_⟩
    fin_cases i
    · exact Or.inl (not_lt.1 h)
    · exact Or.inr (not_lt.1 h)
  have near : ∀ i, |(![y.re, y.im] : Fin 2 → ℝ) i - zco ζ i| ≤ σ / 2 := by
    intro i
    fin_cases i
    exacts [hre, him]
  set y' : Fin 2 → ℝ := ![y.re, y.im] with hy'
  cases one
  · have H := fun i => coordII σ0 σs (off i) (near i)
    have hℓ : ∀ i, probL false ζ i = ⌊y' i⌋ := fun i => by
      rw [(H i).1]
      rfl
    have hk : ∀ i, probK false ζ i
        = if (⌊zco ζ i⌋ : ℝ) + 1 / 2 ≤ zco ζ i then ⌊zco ζ i⌋ + 1 else ⌊zco ζ i⌋ := fun i => rfl
    have hl : ∀ i, probL false ζ i = ⌊zco ζ i⌋ := fun i => rfl
    have big : ∀ i, 1 / 2 ≤ (if probK false ζ i = probL false ζ i + 1 then y' i - probL false ζ i
        else if probK false ζ i = probL false ζ i then 1 - (y' i - probL false ζ i) else 0) := by
      intro i
      rw [hk, hl]
      exact (H i).2.1
    rcases a with _ | j
    · change σ / 3 ≤ w0 false y (probK false ζ) (probL false ζ)
      unfold w0
      simp only [← hy', Bool.false_eq_true, if_false]
      rw [if_pos hℓ]
      exact prod_ge σ0 σs _ 0 (le_trans (by linarith) (big 0)) fun i _ => big i
    · change σ / 3 ≤ w0 false y
        (Function.update (probK false ζ) j (2 * probL false ζ j + 1 - probK false ζ j)) (probL false ζ)
      unfold w0
      simp only [← hy', Bool.false_eq_true, if_false]
      rw [if_pos hℓ]
      refine prod_ge σ0 σs _ j ?_ fun i hij => ?_
      · rw [Function.update_self, hk, hl]
        exact (H j).2.2
      · rw [Function.update_of_ne hij]
        exact big i
  · have H := fun i => coordI σ0 σs (off i) (near i)
    have hkr : ∀ i, probK true ζ i = round (y' i) := fun i => by
      rw [(H i).1]
      rfl
    have hk : ∀ i, probK true ζ i = round (zco ζ i) := fun i => rfl
    have hl : ∀ i, probL true ζ i
        = if (round (zco ζ i) : ℝ) ≤ zco ζ i then round (zco ζ i) else round (zco ζ i) - 1 := fun i => rfl
    have big : ∀ i, 1 / 2 ≤ (if probL true ζ i = probK true ζ i then y' i - probK true ζ i + 1 / 2
        else if probL true ζ i = probK true ζ i - 1 then 1 / 2 - (y' i - probK true ζ i) else 0) := by
      intro i
      rw [hk, hl]
      exact (H i).2.1
    rcases a with _ | j
    · change σ / 3 ≤ w0 true y (probK true ζ) (probL true ζ)
      unfold w0
      simp only [← hy', if_true]
      rw [if_pos hkr]
      exact prod_ge σ0 σs _ 0 (le_trans (by linarith) (big 0)) fun i _ => big i
    · change σ / 3 ≤ w0 true y (probK true ζ)
        (Function.update (probL true ζ) j (2 * probK true ζ j - 1 - probL true ζ j))
      unfold w0
      simp only [← hy', if_true]
      rw [if_pos hkr]
      refine prod_ge σ0 σs _ j ?_ fun i hij => ?_
      · rw [Function.update_self, hk, hl]
        exact (H j).2.2
      · rw [Function.update_of_ne hij]
        exact big i

end W1W

open W1W E2a in
theorem w1_weight_holds : w1_weight := by
  have hZ := Z1_pos
  refine ⟨Real.exp (-4) * Real.pi / (96 * Z1 ^ 2), 1 / 4, div_pos (mul_pos (Real.exp_pos _) Real.pi_pos)
    (by positivity), by norm_num, fun Cst σ hC σ0 σs hh one ζ ζ' hw hζ a => ?_⟩
  set k := (testPair one ζ a).1 with hk
  set ℓ := (testPair one ζ a).2 with hl
  set D := Metric.closedBall (0 : ℂ) (σ / 4) with hD
  set f : ℂ → ℝ := fun u => w0 one (ζ' - u) k ℓ * kern Cst σ .sharp u with hf
  have fint : Integrable f := integrable_w0_mul one ζ' k ℓ (integrable_kern σ0 .sharp)
  have fnn : ∀ u, 0 ≤ f u := fun u =>
    mul_nonneg (M0.w0_facts one (ζ' - u) k ℓ).1 (kern_nonneg hC σ0 hh .sharp u)
  set b : ℝ := Real.exp (-2) / (σ * Z1) with hb
  have b0 : 0 ≤ b := by positivity
  have k1 : ∀ t : ℝ, |t| ≤ σ / 4 → b ≤ kern1 σ t := by
    intro t ht
    rw [kern1_formula σ0, hb]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold M0.bump
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h1 : |t / σ| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos σ0, div_le_iff₀ σ0]
      linarith
    have h2 := abs_le.1 h1
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have low : ∀ u ∈ D, σ / 3 * (b * b / 2) ≤ f u := by
    intro u hu
    have nu : ‖u‖ ≤ σ / 4 := by simpa [hD] using hu
    have ur : |u.re| ≤ σ / 4 := (Complex.abs_re_le_norm _).trans nu
    have ui : |u.im| ≤ σ / 4 := (Complex.abs_im_le_norm _).trans nu
    have re : |(ζ' - u).re - ζ.re| ≤ σ / 2 := by
      have e : (ζ' - u).re - ζ.re = (ζ' - ζ).re - u.re := by
        simp only [Complex.sub_re]
        ring
      rw [e]
      have h1 : |(ζ' - ζ).re| ≤ σ / 4 := (Complex.abs_re_le_norm _).trans hζ
      exact (abs_sub _ _).trans (by linarith)
    have im : |(ζ' - u).im - ζ.im| ≤ σ / 2 := by
      have e : (ζ' - u).im - ζ.im = (ζ' - ζ).im - u.im := by
        simp only [Complex.sub_im]
        ring
      rw [e]
      have h1 : |(ζ' - ζ).im| ≤ σ / 4 := (Complex.abs_im_le_norm _).trans hζ
      exact (abs_sub _ _).trans (by linarith)
    have hw0 := w0_ge σ0 σs one ζ (ζ' - u) hw re im a
    have hk0 : b * b / 2 ≤ kern Cst σ .sharp u := by
      have h1 : b * b ≤ kern0 σ u := mul_le_mul (k1 _ ur) (k1 _ ui) b0 (b0.trans (k1 _ ur))
      have h2 : 0 ≤ kern0 1 u := kern0_nonneg one_pos u
      change b * b / 2 ≤ (1 - Cst * σ ^ 2) * kern0 σ u + Cst * σ ^ 2 * kern0 1 u
      have h3 : 1 / 2 * (b * b) ≤ (1 - Cst * σ ^ 2) * kern0 σ u :=
        mul_le_mul (by linarith) h1 (mul_nonneg b0 b0) (by linarith)
      have h4 : 0 ≤ Cst * σ ^ 2 * kern0 1 u := mul_nonneg (mul_nonneg hC (sq_nonneg σ)) h2
      linarith
    exact mul_le_mul hw0 hk0 (by positivity) (M0.w0_facts one (ζ' - u) k ℓ).1
  have vol : volume.real D = Real.pi * (σ / 4) ^ 2 := by
    rw [measureReal_def, hD, Complex.volume_closedBall]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal,
      NNReal.coe_real_pi, mul_comm]
  have Dfin : volume D < ⊤ := measure_closedBall_lt_top
  have h1 : σ / 3 * (b * b / 2) * volume.real D ≤ ∫ u in D, f u := by
    have h := setIntegral_mono_on (integrableOn_const (C := σ / 3 * (b * b / 2)) Dfin.ne) fint.integrableOn
      (show MeasurableSet D from measurableSet_closedBall) low
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
  have h2 : ∫ u in D, f u ≤ ∫ u, f u := setIntegral_le_integral fint (Filter.Eventually.of_forall fnn)
  have e : Real.exp (-4) * Real.pi / (96 * Z1 ^ 2) * σ = σ / 3 * (b * b / 2) * volume.real D := by
    have e4 : Real.exp (-4) = Real.exp (-2) * Real.exp (-2) := by
      rw [← Real.exp_add]
      norm_num
    rw [vol, hb, e4]
    field_simp
    ring
  rw [e]
  exact h1.trans h2

end FinalRotors

#print axioms FinalRotors.w1_weight_holds
