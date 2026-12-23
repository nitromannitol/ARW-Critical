import ArwDensity.PoissonInput
/-
Poisson facts and the bound for the sum of the squared effects of one more particle.
-/

open Filter MeasureTheory ArwMonotonicity ProbabilityTheory
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

/-- Weight of `n` under the Poisson law of mean `r`. -/
noncomputable def pw (r : ℝ≥0) (n : ℕ) : ℝ := Real.exp (-r) * r ^ n / (n.factorial : ℝ)

lemma pw_nonneg (r : ℝ≥0) (n : ℕ) : 0 ≤ pw r n := by
  unfold pw
  positivity

lemma pw_succ (r : ℝ≥0) (n : ℕ) : pw r (n + 1) * ((n : ℝ) + 1) = r * pw r n := by
  have h1 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold pw
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

lemma hasSum_pw_shift (r : ℝ≥0) (g : ℕ → ℝ) (I : ℝ)
    (h : HasSum (fun n => pw r n * g (n + 1)) I) :
    HasSum (fun n => pw r n * ((n : ℝ) * g n)) (r * I) := by
  have h1 : HasSum (fun n => pw r (n + 1) * (((n + 1 : ℕ) : ℝ) * g (n + 1))) (r * I) := by
    refine (h.mul_left (r : ℝ)).congr_fun fun n => ?_
    rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, pw_succ, mul_assoc]
  have h2 := (hasSum_nat_add_iff (f := fun n => pw r n * ((n : ℝ) * g n)) 1).mp h1
  simpa using h2

lemma integrable_pw {r : ℝ≥0} {g : ℕ → ℝ} (h : Summable fun n => pw r n * |g n|) :
    Integrable g (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa only [Real.norm_eq_abs, pw] using h

lemma hasSum_pw_integral {r : ℝ≥0} {g : ℕ → ℝ} (h : Integrable g (poissonMeasure r)) :
    HasSum (fun n => pw r n * g n) (∫ n, g n ∂poissonMeasure r) := by
  simpa only [pw, smul_eq_mul] using hasSum_integral_poissonMeasure h

/-- Size biasing of a Poisson variable. -/
lemma poisson_stein (r : ℝ≥0) (g : ℕ → ℝ)
    (hg : Integrable (fun k => g (k + 1)) (poissonMeasure r)) :
    Integrable (fun k : ℕ => (k : ℝ) * g k) (poissonMeasure r) ∧
      ∫ k, (k : ℝ) * g k ∂poissonMeasure r = r * ∫ k, g (k + 1) ∂poissonMeasure r := by
  have hi : Integrable (fun k : ℕ => (k : ℝ) * g k) (poissonMeasure r) := by
    have h := hasSum_pw_integral hg.abs
    have h' := hasSum_pw_shift r (fun n => |g n|) _ h
    refine integrable_pw (h'.summable.congr fun n => ?_)
    rw [abs_mul, Nat.abs_cast]
  refine ⟨hi, ?_⟩
  exact (hasSum_pw_integral hi).unique (hasSum_pw_shift r g _ (hasSum_pw_integral hg))

lemma integrable_cast_poisson (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure r) := by
  have h := (poisson_stein r (fun _ => 1) (integrable_const _)).1
  simpa only [mul_one] using h

lemma integral_cast_poisson (r : ℝ≥0) : ∫ k, (k : ℝ) ∂poissonMeasure r = r := by
  have h := (poisson_stein r (fun _ => 1) (integrable_const _)).2
  simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul] using h

lemma integral_sub_sq_poisson (r : ℝ≥0) :
    Integrable (fun k : ℕ => ((k : ℝ) - r) ^ 2) (poissonMeasure r) ∧
      ∫ k, ((k : ℝ) - r) ^ 2 ∂poissonMeasure r = r := by
  have h1 : Integrable (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) (poissonMeasure r) := by
    simp only [Nat.cast_add, Nat.cast_one]
    exact (integrable_cast_poisson r).add (integrable_const _)
  have h2 := poisson_stein r (fun k => (k : ℝ)) h1
  have hE1 : ∫ k, ((k + 1 : ℕ) : ℝ) ∂poissonMeasure r = r + 1 := by
    simp only [Nat.cast_add, Nat.cast_one]
    rw [integral_add (integrable_cast_poisson r) (integrable_const _), integral_cast_poisson]
    simp
  have he : (fun k : ℕ => ((k : ℝ) - r) ^ 2)
      = fun k : ℕ => (k : ℝ) * k - (2 * r) * k + (r : ℝ) ^ 2 := by
    funext k
    ring
  have hi1 : Integrable (fun k : ℕ => (2 * (r : ℝ)) * k) (poissonMeasure r) :=
    (integrable_cast_poisson r).const_mul _
  have hi2 : Integrable (fun k : ℕ => (k : ℝ) * k - (2 * r) * k) (poissonMeasure r) :=
    h2.1.sub hi1
  rw [he]
  refine ⟨hi2.add (integrable_const _), ?_⟩
  rw [integral_add hi2 (integrable_const _), integral_sub h2.1 hi1, h2.2, hE1,
    integral_const_mul, integral_cast_poisson]
  simp
  ring

lemma poisson_mean_var (r : ℝ≥0) :
    (∫ k, (k : ℝ) ∂ProbabilityTheory.poissonMeasure r = r) ∧
      ∫ k, ((k : ℝ) - r) ^ 2 ∂ProbabilityTheory.poissonMeasure r = r :=
  ⟨integral_cast_poisson r, (integral_sub_sq_poisson r).2⟩

/-! ### One coordinate of the input -/

lemma input_eval {V : Type} [Fintype V] (r : ℝ≥0) (x : V) :
    MeasurePreserving (fun ξ : V → ℕ => ξ x) (input r) (poissonMeasure r) :=
  measurePreserving_eval (fun _ : V => poissonMeasure r) x

lemma input_real_singleton {V : Type} [Fintype V] (r : ℝ≥0) (ξ : V → ℕ) :
    (input r : Measure (V → ℕ)).real {ξ} = ∏ v, pw r (ξ v) := by
  unfold input
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← measureReal_def, poissonMeasure_real_singleton]
  rfl

lemma integrable_coord {V : Type} [Fintype V] (r : ℝ≥0) (x : V) :
    Integrable (fun ξ : V → ℕ => (ξ x : ℝ)) (input r) :=
  (input_eval r x).integrable_comp_of_integrable (integrable_cast_poisson r)

/-- Size biasing of one coordinate. -/
lemma poisson_shift {V : Type} [Fintype V] [DecidableEq V] (r : ℝ≥0) (x : V)
    (F : (V → ℕ) → ℝ) (hF : ∀ h, |F h| ≤ 1) :
    ∫ ξ, (ξ x : ℝ) * F ξ ∂input r = r * ∫ ξ, F (ξ + Pi.single x 1) ∂input r := by
  have hint : Integrable (fun ξ : V → ℕ => (ξ x : ℝ) * F ξ) (input r) :=
    (integrable_coord r x).mul_bdd (c := 1) (measurable_of_countable F).aestronglyMeasurable
      (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact hF ξ)
  have hint' : Integrable (fun ξ : V → ℕ => F (ξ + Pi.single x 1)) (input r) :=
    integrable_input r _ 1 fun ξ => hF _
  rw [integral_countable hint, integral_countable hint', ← tsum_mul_left]
  simp only [smul_eq_mul, input_real_singleton]
  have hinj : Function.Injective fun η : V → ℕ => η + Pi.single x 1 :=
    add_left_injective _
  have hsupp : (Function.support fun ξ : V → ℕ => (∏ v, pw r (ξ v)) * ((ξ x : ℝ) * F ξ))
      ⊆ Set.range fun η : V → ℕ => η + Pi.single x 1 := by
    intro ξ hξ
    have hx : ξ x ≠ 0 := fun h => hξ (by simp [h])
    refine ⟨Function.update ξ x (ξ x - 1), funext fun v => ?_⟩
    by_cases hv : v = x
    · subst hv
      simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]
      omega
    · simp [hv]
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun η => ?_
  have hx : (η + Pi.single x 1 : V → ℕ) x = η x + 1 := by simp
  have hrest : ∏ v ∈ ({x} : Finset V)ᶜ, pw r ((η + Pi.single x 1 : V → ℕ) v)
      = ∏ v ∈ ({x} : Finset V)ᶜ, pw r (η v) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    have hv' : v ≠ x := by simpa using hv
    simp [hv']
  rw [Fintype.prod_eq_mul_prod_compl x, Fintype.prod_eq_mul_prod_compl x (fun v => pw r (η v)),
    hrest, hx, Nat.cast_add, Nat.cast_one]
  linear_combination (F (η + Pi.single x 1) *
    ∏ v ∈ ({x} : Finset V)ᶜ, pw r (η v)) * pw_succ r (η x)

lemma integral_centred_mul {V : Type} [Fintype V] [DecidableEq V] (r : ℝ≥0) (x z : V) :
    Integrable (fun ξ : V → ℕ => ((ξ x : ℝ) - r) * ((ξ z : ℝ) - r)) (input r) ∧
      ∫ ξ, ((ξ x : ℝ) - r) * ((ξ z : ℝ) - r) ∂input r = if x = z then (r : ℝ) else 0 := by
  have := input_isProbability (V := V) r
  have hc : ∀ v : V, Integrable (fun ξ : V → ℕ => (ξ v : ℝ) - r) (input r) := fun v =>
    (integrable_coord r v).sub (integrable_const _)
  by_cases h : x = z
  · subst h
    have hs := integral_sub_sq_poisson r
    have hi : Integrable (fun ξ : V → ℕ => ((ξ x : ℝ) - r) ^ 2) (input r) :=
      (input_eval r x).integrable_comp_of_integrable hs.1
    have hv : ∫ ξ : V → ℕ, ((ξ x : ℝ) - r) ^ 2 ∂input r = r := by
      have hm := integral_map (μ := (input r : Measure (V → ℕ))) (φ := fun ξ => ξ x)
        (measurable_pi_apply x).aemeasurable (f := fun k : ℕ => ((k : ℝ) - r) ^ 2)
        (measurable_of_countable _).aestronglyMeasurable
      rw [(input_eval r x).map_eq] at hm
      exact hm.symm.trans hs.2
    simp only [← sq, ite_true]
    exact ⟨hi, hv⟩
  · have hind : iIndepFun (fun (v : V) (ξ : V → ℕ) => (ξ v : ℝ) - r) (input r) := by
      unfold input
      exact iIndepFun_pi (X := fun (_ : V) (k : ℕ) => (k : ℝ) - r)
        fun _ => (measurable_of_countable _).aemeasurable
    have hxz := hind.indepFun h
    have h0 : ∫ ξ : V → ℕ, ((ξ x : ℝ) - r) ∂input r = 0 := by
      rw [integral_sub (integrable_coord r x) (integrable_const _)]
      have hm := integral_map (μ := (input r : Measure (V → ℕ))) (φ := fun ξ => ξ x)
        (measurable_pi_apply x).aemeasurable (f := fun k : ℕ => (k : ℝ))
        (measurable_of_countable _).aestronglyMeasurable
      rw [(input_eval r x).map_eq, integral_cast_poisson] at hm
      rw [← hm]
      simp
    refine ⟨hxz.integrable_mul (hc x) (hc z), ?_⟩
    rw [ite_eq_right h, hxz.integral_fun_mul_eq_mul_integral (hc x).aestronglyMeasurable
      (hc z).aestronglyMeasurable, h0, zero_mul]

/-- Bessel's inequality for the independent coordinates of the input, applied to a function
with values in `[0, 1]`. -/
lemma sum_sq_shift_le {V : Type} [Fintype V] [DecidableEq V] (r : ℝ≥0) (hr : 0 < r)
    (g : (V → ℕ) → ℝ) (hg : ∀ h, 0 ≤ g h ∧ g h ≤ 1) :
    ∑ x, (∫ ξ, g (ξ + Pi.single x 1) ∂input r - ∫ ξ, g ξ ∂input r) ^ 2 ≤ 1 / (4 * r) := by
  have := input_isProbability (V := V) r
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set c : V → ℝ := fun x => ∫ ξ, g (ξ + Pi.single x 1) ∂input r - ∫ ξ, g ξ ∂input r with hc
  set S := ∑ x, c x ^ 2 with hS
  set G : (V → ℕ) → ℝ := fun ξ => g ξ - 1 / 2 with hG
  set L : (V → ℕ) → ℝ := fun ξ => ∑ x, c x * ((ξ x : ℝ) - r) with hL
  have hg1 : ∀ h, |g h| ≤ 1 := fun h =>
    abs_le.mpr ⟨by linarith [(hg h).1], (hg h).2⟩
  have hGb : ∀ h, |G h| ≤ 1 / 2 := fun h =>
    abs_le.mpr ⟨by simp only [hG]; linarith [(hg h).1], by simp only [hG]; linarith [(hg h).2]⟩
  have hgi : Integrable g (input r) := integrable_input r g 1 hg1
  have hGi : Integrable (fun ξ => G ξ ^ 2) (input r) :=
    integrable_input r _ (1 / 4) fun ξ => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [hGb ξ, abs_nonneg (G ξ)]
  have hcG : ∀ x : V, Integrable (fun ξ : V → ℕ => ((ξ x : ℝ) - r) * G ξ) (input r) :=
    fun x => ((integrable_coord r x).sub (integrable_const _)).mul_bdd (c := 1 / 2)
      (measurable_of_countable G).aestronglyMeasurable
      (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact hGb ξ)
  have hxG : ∀ x : V, ∫ ξ : V → ℕ, ((ξ x : ℝ) - r) * G ξ ∂input r = r * c x := by
    intro x
    have h1 : Integrable (fun ξ : V → ℕ => (ξ x : ℝ) * g ξ) (input r) :=
      (integrable_coord r x).mul_bdd (c := 1) (measurable_of_countable g).aestronglyMeasurable
        (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact hg1 ξ)
    have he : (fun ξ : V → ℕ => ((ξ x : ℝ) - r) * G ξ)
        = fun ξ : V → ℕ => ((ξ x : ℝ) * g ξ - r * g ξ) - (1 / 2) * ((ξ x : ℝ) - r) := by
      funext ξ
      simp only [hG]
      ring
    have h2 : Integrable (fun ξ : V → ℕ => (r : ℝ) * g ξ) (input r) := hgi.const_mul _
    have h3 : Integrable (fun ξ : V → ℕ => (1 / 2 : ℝ) * ((ξ x : ℝ) - r)) (input r) :=
      ((integrable_coord r x).sub (integrable_const _)).const_mul _
    have h4 : ∫ ξ : V → ℕ, (ξ x : ℝ) ∂input r = r := by
      have hm := integral_map (μ := (input r : Measure (V → ℕ))) (φ := fun ξ => ξ x)
        (measurable_pi_apply x).aemeasurable (f := fun k : ℕ => (k : ℝ))
        (measurable_of_countable _).aestronglyMeasurable
      rw [(input_eval r x).map_eq, integral_cast_poisson] at hm
      exact hm.symm
    have h5 : ∫ ξ : V → ℕ, ((ξ x : ℝ) - r) ∂input r = 0 := by
      rw [integral_sub (integrable_coord r x) (integrable_const _), h4]
      simp
    have h6 : Integrable (fun ξ : V → ℕ => (ξ x : ℝ) * g ξ - r * g ξ) (input r) := h1.sub h2
    rw [he, integral_sub h6 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul, h5,
      poisson_shift r x g hg1]
    simp only [hc]
    ring
  have hLG : Integrable (fun ξ => L ξ * G ξ) (input r) := by
    have : (fun ξ => L ξ * G ξ) = fun ξ => ∑ x, c x * (((ξ x : ℝ) - r) * G ξ) := by
      funext ξ
      simp only [hL, Finset.sum_mul, mul_assoc]
    rw [this]
    exact integrable_finsetSum _ fun x _ => (hcG x).const_mul _
  have hELG : ∫ ξ, L ξ * G ξ ∂input r = r * S := by
    have : (fun ξ => L ξ * G ξ) = fun ξ => ∑ x, c x * (((ξ x : ℝ) - r) * G ξ) := by
      funext ξ
      simp only [hL, Finset.sum_mul, mul_assoc]
    rw [this, integral_finsetSum _ (fun x _ => (hcG x).const_mul (c x)), hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, hxG]
    ring
  have hLL : (fun ξ => L ξ ^ 2)
      = fun ξ => ∑ x, ∑ z, (c x * c z) * (((ξ x : ℝ) - r) * ((ξ z : ℝ) - r)) := by
    funext ξ
    simp only [hL, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have hLLi : Integrable (fun ξ => L ξ ^ 2) (input r) := by
    rw [hLL]
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ =>
      (integral_centred_mul r x z).1.const_mul _
  have hELL : ∫ ξ, L ξ ^ 2 ∂input r = r * S := by
    rw [hLL, integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun z _ =>
      (integral_centred_mul r x z).1.const_mul _), hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ (fun z _ => (integral_centred_mul r x z).1.const_mul _)]
    simp only [integral_const_mul, (integral_centred_mul r x _).2, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have h0 : 0 ≤ ∫ ξ, (G ξ - L ξ) ^ 2 ∂input r := integral_nonneg fun ξ => sq_nonneg _
  have he : (fun ξ => (G ξ - L ξ) ^ 2) = fun ξ => (G ξ ^ 2 - 2 * (L ξ * G ξ)) + L ξ ^ 2 := by
    funext ξ
    ring
  have h2LG : Integrable (fun ξ => 2 * (L ξ * G ξ)) (input r) := hLG.const_mul _
  have hsub : Integrable (fun ξ => G ξ ^ 2 - 2 * (L ξ * G ξ)) (input r) := hGi.sub h2LG
  rw [he, integral_add hsub hLLi, integral_sub hGi h2LG, integral_const_mul, hELG, hELL] at h0
  have hGG : ∫ ξ, G ξ ^ 2 ∂input r ≤ 1 / 4 := by
    have h := integral_mono hGi (integrable_const (1 / 4 : ℝ)) fun ξ => by
      show G ξ ^ 2 ≤ 1 / 4
      rw [← sq_abs]
      nlinarith [hGb ξ, abs_nonneg (G ξ)]
    simpa using h
  show S ≤ 1 / (4 * r)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- A mean under `muAdd` as the mean over the input of a mean against the terminal law. -/
lemma sum_mul_muAdd_law (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (r : ℝ≥0)
    (a : V → ℕ) (f : (V → Bool) → ℝ) :
    ∑ y, f y * muAdd d lam V r a y
      = ∫ ξ, ∑ y, f y * law (grid d lam V) (ξ + a) y ∂input r := by
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  rw [sum_mul_muAdd hd hlam]
  exact integral_congr_ae (ae_of_all _ fun ξ => stab_pattern hN f _)

/-- The squared effects of one more particle add up to at most `1/(4r)`. -/
lemma sum_sq_effect_le (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (r : ℝ≥0)
    (hr : 0 < r) (a : V → ℕ) (f : (V → Bool) → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    ∑ x, (effect d lam V r a f x) ^ 2 ≤ 1 / (4 * r) := by
  set g : (V → ℕ) → ℝ := fun ξ => ∑ y, f y * law (grid d lam V) (ξ + a) y with hgdef
  have hp := fun h : V → ℕ =>
    lawIsProbability _ (grid d lam V) (gridAdmissible d hd lam hlam V) h
  have hg : ∀ ξ, 0 ≤ g ξ ∧ g ξ ≤ 1 := fun ξ => by
    refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg (hf y).1 ((hp _).1 y), ?_⟩
    rw [← (hp (ξ + a)).2]
    exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_left ((hp _).1 y) (hf y).2
  have he : ∀ x, effect d lam V r a f x
      = ∫ ξ, g (ξ + Pi.single x 1) ∂input r - ∫ ξ, g ξ ∂input r := by
    intro x
    unfold effect
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, sum_mul_muAdd_law hd hlam, sum_mul_muAdd_law hd hlam]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have : ξ + (a + Pi.single x 1) = ξ + Pi.single x 1 + a := by abel
    simp only [hgdef, this]
  simp only [he]
  exact sum_sq_shift_le r hr g hg

/-- A monotone bounded function of the input has a mean which increases with the Poisson
parameter. -/
lemma input_mono {V : Type} [Fintype V] [DecidableEq V] {r r' : ℝ≥0} (h : r ≤ r')
    (F : (V → ℕ) → ℝ) (hF : Monotone F) (hb : ∀ x, |F x| ≤ 1) :
    ∫ ξ, F ξ ∂input r ≤ ∫ ξ, F ξ ∂input r' := by
  have := input_isProbability (V := V) r
  have := input_isProbability (V := V) (r' - r)
  have hadd : ((input r : Measure (V → ℕ)).prod (input (r' - r))).map (fun p => p.1 + p.2)
      = input r' := by
    have h1 := measurePreserving_arrowProdEquivProdArrow ℕ ℕ V
      (fun _ => poissonMeasure r) (fun _ => poissonMeasure (r' - r))
    have h2 : MeasurePreserving (fun (ξ : V → ℕ × ℕ) (v : V) => (ξ v).1 + (ξ v).2)
        (Measure.pi fun _ => (poissonMeasure r).prod (poissonMeasure (r' - r)))
        (Measure.pi fun _ => poissonMeasure r') := by
      have h0 : MeasurePreserving (fun p : ℕ × ℕ => p.1 + p.2)
          ((poissonMeasure r).prod (poissonMeasure (r' - r))) (poissonMeasure r') := by
        refine ⟨measurable_of_countable _, ?_⟩
        have hc := poissonMeasure_conv_poissonMeasure r (r' - r)
        rw [add_tsub_cancel_of_le h] at hc
        exact hc
      exact measurePreserving_pi
        (fun _ : V => (poissonMeasure r).prod (poissonMeasure (r' - r)))
        (fun _ : V => poissonMeasure r') (fun _ => h0)
    have h3 := h2.comp (h1.symm _)
    exact h3.map_eq
  have hi : Integrable (fun p : (V → ℕ) × (V → ℕ) => F (p.1 + p.2))
      ((input r).prod (input (r' - r))) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hb _)
  have hi1 : Integrable (fun p : (V → ℕ) × (V → ℕ) => F p.1)
      ((input r).prod (input (r' - r))) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hb _)
  have hle := integral_mono hi1 hi fun p => hF (le_self_add : p.1 ≤ p.1 + p.2)
  rw [integral_fun_fst, probReal_univ, one_smul] at hle
  refine hle.trans (le_of_eq ?_)
  rw [← hadd, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]

end ArwDensity

#print axioms ArwDensity.poisson_mean_var
#print axioms ArwDensity.poisson_shift
#print axioms ArwDensity.sum_sq_effect_le
#print axioms ArwDensity.input_mono
