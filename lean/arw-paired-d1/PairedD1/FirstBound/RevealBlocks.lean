/-
Revealing the sites of a line block by block (lines 626-690), for `P1_VarRight` and
`P1_VarLeft`.

The stacks of the sites are independent under `P^L`, so the law is the image of a finite product
with one factor for each block. `Lib_Reveal_bound` is the variance inequality `RevealVar` moved to
the line: the future is compared with its image under a measure preserving map that uses the
future only.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open MeasureTheory ProbabilityTheory ArwStacks Filter
open scoped Topology ENNReal

namespace ArwHyper

/-! ### Product structure -/

theorem Lib_Reveal_prob (lam : Model) : IsProbabilityMeasure (lawLeft lam) := by
  unfold lawLeft; infer_instance

section blocks

variable {K : ℕ} (blk : ℤ → Fin K)

/-- The stacks of the block `i`, everything else erased. -/
def Lib_Reveal_mask (i : Fin K) (σ : LineEnv) : LineEnv :=
  (fun y k => if blk y = i then σ.1 y k else false,
    fun y k => if blk y = i then σ.2 y k else false)

/-- The environment that takes the stacks of each site from the copy of its block. -/
def Lib_Reveal_glue (x : Fin K → LineEnv) : LineEnv :=
  (fun y k => (x (blk y)).1 y k, fun y k => (x (blk y)).2 y k)

theorem Lib_Reveal_glue_split (σ : LineEnv) :
    Lib_Reveal_glue blk (fun i => Lib_Reveal_mask blk i σ) = σ := by
  refine Prod.ext ?_ ?_ <;> funext y k <;> simp [Lib_Reveal_glue, Lib_Reveal_mask]

theorem Lib_Reveal_mask_glue (i : Fin K) (x : Fin K → LineEnv) :
    Lib_Reveal_mask blk i (Lib_Reveal_glue blk x) = Lib_Reveal_mask blk i (x i) := by
  refine Prod.ext ?_ ?_ <;> funext y k <;> by_cases h : blk y = i <;>
    simp [Lib_Reveal_glue, Lib_Reveal_mask, h]

theorem Lib_Reveal_meas_mask (i : Fin K) : Measurable (Lib_Reveal_mask blk i) := by
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun y => Measurable.of_eval fun k => ?_
    by_cases h : blk y = i
    · simp only [h, ite_true]
      exact (measurable_pi_apply k).comp ((measurable_pi_apply y).comp measurable_fst)
    · simp only [h, ite_false]
      exact measurable_const
  · refine Measurable.of_eval fun y => Measurable.of_eval fun k => ?_
    by_cases h : blk y = i
    · simp only [h, ite_true]
      exact (measurable_pi_apply k).comp ((measurable_pi_apply y).comp measurable_snd)
    · simp only [h, ite_false]
      exact measurable_const

/-- Taking each coordinate from the factor of its block preserves the product law. -/
theorem Lib_Reveal_pick {X : ℤ → Type*} [∀ y, MeasurableSpace (X y)]
    (A : ∀ y, Measure (X y)) [∀ y, IsProbabilityMeasure (A y)] :
    MeasurePreserving (fun x : Fin K → ∀ y, X y => fun y => x (blk y) y)
      (Measure.pi fun _ : Fin K => Measure.infinitePi A) (Measure.infinitePi A) := by
  have hm : Measurable (fun x : Fin K → ∀ y, X y => fun y => x (blk y) y) :=
    Measurable.of_eval fun y => (measurable_pi_apply y).comp (measurable_pi_apply (blk y))
  refine ⟨hm, Measure.eq_infinitePi A fun t T hT => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi t.countable_toSet fun y _ => hT y)]
  have e : (fun x : Fin K → ∀ y, X y => fun y => x (blk y) y) ⁻¹' Set.pi t T
      = Set.univ.pi fun i => Set.pi (t.filter fun y => blk y = i : Finset ℤ) T := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, true_implies,
      Finset.mem_filter, and_imp]
    constructor
    · rintro h i y hy rfl
      exact h y hy
    · exact fun h y hy => h (blk y) y hy rfl
  rw [e, Measure.pi_pi]
  simp_rw [Measure.infinitePi_pi A (fun y _ => hT y)]
  exact Finset.prod_fiberwise t blk fun y => A y (T y)

theorem Lib_Reveal_glue_mp (lam : Model) :
    MeasurePreserving (Lib_Reveal_glue blk) (Measure.pi fun _ : Fin K => lawLeft lam)
      (lawLeft lam) := by
  unfold lawLeft
  set P : Measure (ℤ → ℤ → Bool) :=
    Measure.infinitePi fun _ : ℤ => Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure
    with hP
  set Q : Measure (ℤ → ℤ → Bool) :=
    Measure.infinitePi fun _ : ℤ => lam.bits with hQ
  have := lam.prob
  have h1 : MeasurePreserving (fun x : Fin K → ℤ → ℤ → Bool => fun y => x (blk y) y)
      (Measure.pi fun _ => P) P := Lib_Reveal_pick blk _
  have h2 : MeasurePreserving (fun x : Fin K → ℤ → ℤ → Bool => fun y => x (blk y) y)
      (Measure.pi fun _ => Q) Q := Lib_Reveal_pick blk _
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have : IsProbabilityMeasure Q := by rw [hQ]; infer_instance
  exact (h1.prod h2).comp (measurePreserving_arrowProdEquivProdArrow (ℤ → ℤ → Bool)
    (ℤ → ℤ → Bool) (Fin K) (fun _ => P) (fun _ => Q))

/-- The law of one block. -/
noncomputable def Lib_Reveal_law (lam : Model) (i : Fin K) : Measure LineEnv :=
  (lawLeft lam).map (Lib_Reveal_mask blk i)

theorem Lib_Reveal_law_prob (lam : Model) (i : Fin K) :
    IsProbabilityMeasure (Lib_Reveal_law blk lam i) := by
  have := Lib_Reveal_prob lam
  unfold Lib_Reveal_law
  infer_instance

theorem Lib_Reveal_meas_split :
    Measurable fun σ => fun i => Lib_Reveal_mask blk i σ :=
  Measurable.of_eval fun i => Lib_Reveal_meas_mask blk i

theorem Lib_Reveal_split_mp (lam : Model) :
    MeasurePreserving (fun σ => fun i => Lib_Reveal_mask blk i σ) (lawLeft lam)
      (Measure.pi (Lib_Reveal_law blk lam)) := by
  have := Lib_Reveal_prob lam
  have := Lib_Reveal_law_prob blk lam
  refine ⟨Lib_Reveal_meas_split blk, ?_⟩
  have hg := Lib_Reveal_glue_mp blk lam
  conv_lhs => rw [← hg.map_eq]
  rw [Measure.map_map (Lib_Reveal_meas_split blk) hg.measurable]
  have e : (fun σ => fun i => Lib_Reveal_mask blk i σ) ∘ Lib_Reveal_glue blk
      = fun x i => Lib_Reveal_mask blk i (x i) := by
    funext x i
    exact Lib_Reveal_mask_glue blk i x
  rw [e]
  exact (measurePreserving_pi (fun _ : Fin K => lawLeft lam) (Lib_Reveal_law blk lam)
    fun i => ⟨Lib_Reveal_meas_mask blk i, rfl⟩).map_eq

theorem Lib_Reveal_glue_law (lam : Model) :
    MeasurePreserving (Lib_Reveal_glue blk) (Measure.pi (Lib_Reveal_law blk lam))
      (lawLeft lam) := by
  have hm : Measurable (Lib_Reveal_glue blk) := (Lib_Reveal_glue_mp blk lam).measurable
  refine ⟨hm, ?_⟩
  have hs := Lib_Reveal_split_mp blk lam
  rw [← hs.map_eq, Measure.map_map hm hs.measurable]
  have e : Lib_Reveal_glue blk ∘ (fun σ => fun i => Lib_Reveal_mask blk i σ) = id :=
    funext fun σ => Lib_Reveal_glue_split blk σ
  rw [e, Measure.map_id]

end blocks

/-- Mixing the coordinates of two independent samples preserves a product law. -/
theorem Lib_Reveal_mix {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (P : ι → Prop) [DecidablePred P] :
    MeasurePreserving (fun w : (∀ i, X i) × (∀ i, X i) => fun j => if P j then w.1 j else w.2 j)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hm : Measurable (fun w : (∀ i, X i) × (∀ i, X i) => fun j =>
      if P j then w.1 j else w.2 j) := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : P j
    · simp only [h, ite_true]
      exact (measurable_pi_apply j).comp measurable_fst
    · simp only [h, ite_false]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun T hT => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hT)]
  have e : (fun w : (∀ i, X i) × (∀ i, X i) => fun j => if P j then w.1 j else w.2 j) ⁻¹'
        Set.univ.pi T
      = (Set.univ.pi fun j => if P j then T j else Set.univ) ×ˢ
        (Set.univ.pi fun j => if P j then Set.univ else T j) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      constructor <;> intro j <;> have := h j <;> by_cases hj : P j <;> simp_all
    · rintro ⟨h1, h2⟩ j
      have a := h1 j
      have b := h2 j
      by_cases hj : P j <;> simp_all
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : P j <;> simp [hj]

/-! ### Elementary inequalities -/

theorem Lib_Reveal_int {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α}
    {μ : Measure β} {φ : α → β} (hφ : MeasurePreserving φ ν μ) {F : β → ℝ} (hF : Measurable F) :
    ∫ w, F (φ w) ∂ν = ∫ y, F y ∂μ := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable hF.aestronglyMeasurable]

/-- Cauchy-Schwarz on a set, in the form used on the exceptional event. -/
theorem Lib_Reveal_exc {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (X : α → ℝ) (hX : Measurable X) (h4 : Integrable (fun w => X w ^ 4) ν) (M p : ℝ)
    (h4M : ∫ w, X w ^ 4 ∂ν ≤ 16 * M ^ 4) (U : Set α) (hU : MeasurableSet U)
    (hp : ν.real U ≤ p) :
    ∫ w, U.indicator (fun w => X w ^ 2) w ∂ν ≤ 4 * M ^ 2 * Real.sqrt p := by
  have h2 : Integrable (fun w => X w ^ 2) ν := by
    refine Integrable.mono' ((integrable_const 1).add h4) (hX.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (X w ^ 2 - 1)]
  rw [integral_indicator hU]
  set m : ℝ := ∫ w in U, X w ^ 2 ∂ν with hm
  set v : ℝ := ν.real U with hv
  have hp0 : 0 ≤ p := le_trans measureReal_nonneg hp
  have hm0 : 0 ≤ m := integral_nonneg fun w => sq_nonneg _
  have hF4 : ∫ w in U, X w ^ 4 ∂ν ≤ 16 * M ^ 4 :=
    le_trans (setIntegral_le_integral h4 (ae_of_all _ fun w => by positivity)) h4M
  have quad : ∀ t : ℝ, 0 ≤ (∫ w in U, X w ^ 4 ∂ν) - 2 * t * m + t ^ 2 * v := by
    intro t
    have e : ∫ w in U, (X w ^ 2 - t) ^ 2 ∂ν
        = (∫ w in U, X w ^ 4 ∂ν) - 2 * t * m + t ^ 2 * v := by
      have e1 : (fun w => (X w ^ 2 - t) ^ 2)
          = fun w => X w ^ 4 - 2 * t * X w ^ 2 + t ^ 2 := by
        funext w; ring
      have i1 : Integrable (fun w => X w ^ 4 - 2 * t * X w ^ 2) (ν.restrict U) :=
        h4.restrict.sub (h2.restrict.const_mul _)
      rw [e1, integral_add i1 (integrable_const _),
        integral_sub h4.restrict (h2.restrict.const_mul _), integral_const_mul,
        setIntegral_const, smul_eq_mul, ← hm, ← hv, mul_comm v]
    rw [← e]
    exact integral_nonneg fun w => sq_nonneg _
  have key : m ^ 2 ≤ v * (16 * M ^ 4) := by
    rcases eq_or_lt_of_le (show 0 ≤ v from measureReal_nonneg) with h | h
    · have : m = 0 := by
        rw [hm]
        have : ν U = 0 := by
          have h0 : ν.real U = 0 := by rw [← hv, ← h]
          exact (measureReal_eq_zero_iff).1 h0
        rw [Measure.restrict_eq_zero.2 this, integral_zero_measure]
      rw [this, ← h]
      simp
    · have q := quad (m / v)
      have e : (∫ w in U, X w ^ 4 ∂ν) - 2 * (m / v) * m + (m / v) ^ 2 * v
          = (∫ w in U, X w ^ 4 ∂ν) - m ^ 2 / v := by
        field_simp
        ring
      rw [e, sub_nonneg, div_le_iff₀ h] at q
      nlinarith [mul_le_mul_of_nonneg_left hF4 h.le]
  have key' : m ^ 2 ≤ (4 * M ^ 2 * Real.sqrt p) ^ 2 := by
    have : (4 * M ^ 2 * Real.sqrt p) ^ 2 = p * (16 * M ^ 4) := by
      rw [mul_pow, Real.sq_sqrt hp0]; ring
    rw [this]
    exact key.trans (mul_le_mul_of_nonneg_right hp (by positivity))
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) key'

/-- A cut of both signs at level `N`. -/
noncomputable def Lib_Reveal_clamp (N x : ℝ) : ℝ := max (-N) (min N x)

theorem Lib_Reveal_clamp_pos (N x y : ℝ) :
    max 0 (Lib_Reveal_clamp N x - Lib_Reveal_clamp N y) ≤ max 0 (x - y) := by
  refine max_le (le_max_left _ _) ?_
  unfold Lib_Reveal_clamp
  rcases le_total x y with h | h
  · refine le_trans (sub_nonpos.2 ?_) (le_max_left _ _)
    exact max_le_max le_rfl (min_le_min le_rfl h)
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : min N x - min N y ≤ x - y := by
      rcases le_total N y with hy | hy
      · rw [min_eq_left hy, min_eq_left (hy.trans h)]
        linarith
      · rw [min_eq_right hy]
        linarith [min_le_right N x]
    have h2 : min N y ≤ min N x := min_le_min le_rfl h
    rcases le_total (-N) (min N y) with hy | hy
    · rw [max_eq_right hy, max_eq_right (hy.trans h2)]
      exact h1
    · rw [max_eq_left hy]
      rcases le_total (-N) (min N x) with hx | hx
      · rw [max_eq_right hx]
        linarith
      · rw [max_eq_left hx]
        linarith

/-! ### The bound -/

theorem Lib_Reveal_bound (rv : RevealVar) (lam : Model) {K : ℕ} (blk : ℤ → Fin K)
    (f S : LineEnv → ℝ) (hf : Measurable f) (hS : Measurable S) (c0 : ℝ)
    (hfS : ∀ σ, |f σ - c0| ≤ S σ) (M : ℝ)
    (hS4 : ∫⁻ σ, ENNReal.ofReal (S σ ^ 4) ∂lawLeft lam ≤ ENNReal.ofReal (M ^ 4))
    (T : Fin K → LineEnv → LineEnv)
    (hT : ∀ i, MeasurePreserving (T i) (lawLeft lam) (lawLeft lam))
    (hloc : ∀ i σ σ', (∀ y, i < blk y → σ.1 y = σ'.1 y ∧ σ.2 y = σ'.2 y) →
      ∀ y, i < blk y → (T i σ).1 y = (T i σ').1 y ∧ (T i σ).2 y = (T i σ').2 y)
    (Good : LineEnv → Prop) (hgood : ∀ᵐ σ ∂lawLeft lam, Good σ)
    (a b : Fin K → ℝ) (Bad Bsh : Fin K → Set LineEnv) (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hBad : ∀ i, lawLeft lam (Bad i) ≤ ENNReal.ofReal q)
    (hBsh : ∀ i, lawLeft lam (Bsh i) ≤ ENNReal.ofReal r)
    (hstep : ∀ i σ σ' ω, (∀ y, blk y < i → σ.1 y = σ'.1 y ∧ σ.2 y = σ'.2 y) →
      (∀ y, i < blk y → σ'.1 y = ω.1 y ∧ σ'.2 y = ω.2 y) →
      (∀ y, i < blk y → σ.1 y = (T i ω).1 y ∧ σ.2 y = (T i ω).2 y) →
      Good ω → Good σ → Good σ' → σ ∉ Bad i → σ' ∉ Bad i → ω ∉ Bsh i →
      f σ - f σ' ≤ a i + b i * S σ') :
    ∫ σ, (f σ - ∫ τ, f τ ∂lawLeft lam) ^ 2 ∂lawLeft lam
      ≤ ∑ i, (2 * a i ^ 2 + 2 * b i ^ 2 * M ^ 2 + 4 * M ^ 2 * Real.sqrt (2 * q + r)) := by
  have := Lib_Reveal_prob lam
  have := Lib_Reveal_law_prob blk lam
  set L := lawLeft lam with hL
  have S0 : ∀ σ, 0 ≤ S σ := fun σ => (abs_nonneg _).trans (hfS σ)
  -- moments of `S`
  have i4 : Integrable (fun σ => S σ ^ 4) L :=
    (lintegral_ofReal_ne_top_iff_integrable (hS.pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun σ => by positivity)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS4)
  have m4 : ∫ σ, S σ ^ 4 ∂L ≤ M ^ 4 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun σ => by positivity)
      i4.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hS4
  have i2 : Integrable (fun σ => S σ ^ 2) L := by
    refine Integrable.mono' ((integrable_const 1).add i4) (hS.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun σ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (S σ ^ 2 - 1)]
  have i1 : Integrable S L := by
    refine Integrable.mono' ((integrable_const 1).add i2) hS.aestronglyMeasurable
      (ae_of_all _ fun σ => ?_)
    rw [Real.norm_of_nonneg (S0 σ), Pi.add_apply]
    nlinarith [sq_nonneg (S σ - 1)]
  have m2 : ∫ σ, S σ ^ 2 ∂L ≤ M ^ 2 := by
    set m := ∫ σ, S σ ^ 2 ∂L with hm
    have h0 : 0 ≤ ∫ σ, (S σ ^ 2 - m) ^ 2 ∂L := integral_nonneg fun _ => sq_nonneg _
    have e1 : (fun σ => (S σ ^ 2 - m) ^ 2) = fun σ => S σ ^ 4 - 2 * m * S σ ^ 2 + m ^ 2 := by
      funext σ; ring
    have j1 : Integrable (fun σ => S σ ^ 4 - 2 * m * S σ ^ 2) L := i4.sub (i2.const_mul _)
    rw [e1, integral_add j1 (integrable_const _), integral_sub i4 (i2.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, ← hm] at h0
    have : m ^ 2 ≤ (M ^ 2) ^ 2 := by nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (sq_nonneg M) this
  -- the difference from the centre, cut at level `N`
  set g : LineEnv → ℝ := fun σ => f σ - c0 with hg
  have gm : Measurable g := hf.sub_const _
  set gN : ℕ → LineEnv → ℝ := fun N σ => Lib_Reveal_clamp N (g σ) with hgN
  have gNm : ∀ N, Measurable (gN N) := fun N =>
    measurable_const.max (measurable_const.min gm)
  have gNle : ∀ N σ, |gN N σ| ≤ (N : ℝ) := by
    intro N σ
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have gNS : ∀ N σ, |gN N σ| ≤ S σ := by
    intro N σ
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h := abs_le.1 (hfS σ)
    refine abs_le.2 ⟨?_, max_le (by linarith [S0 σ]) ((min_le_right _ _).trans h.2)⟩
    exact le_trans (le_min (by linarith [S0 σ]) h.1) (le_max_right _ _)
  have gNt : ∀ σ, Tendsto (fun N => gN N σ) atTop (𝓝 (g σ)) := by
    intro σ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|g σ|⌉₊] with N hN
    have h : |g σ| ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h' := abs_le.1 h
    change g σ = max (-(N : ℝ)) (min (N : ℝ) (g σ))
    rw [min_eq_right h'.2, max_eq_right h'.1]
  -- the inequality for each cut function
  set B : Fin K → ℝ := fun i =>
    2 * a i ^ 2 + 2 * b i ^ 2 * M ^ 2 + 4 * M ^ 2 * Real.sqrt (2 * q + r) with hB
  have main : ∀ N, ∫ σ, (gN N σ - ∫ τ, gN N τ ∂L) ^ 2 ∂L ≤ ∑ i, B i := by
    intro N
    set μ := Lib_Reveal_law blk lam with hμ
    set G := Lib_Reveal_glue blk with hG
    set τ : Fin K → (Fin K → LineEnv) → Fin K → LineEnv :=
      fun i x j => Lib_Reveal_mask blk j (T i (G x)) with hτ
    have hGmp : MeasurePreserving G (Measure.pi μ) L := Lib_Reveal_glue_law blk lam
    have hτmp : ∀ i, MeasurePreserving (τ i) (Measure.pi μ) (Measure.pi μ) := fun i =>
      (Lib_Reveal_split_mp blk lam).comp ((hT i).comp hGmp)
    have dep : ∀ i x x', (∀ j, i < j → x j = x' j) → ∀ j, i < j → τ i x j = τ i x' j := by
      intro i x x' hx j hj
      have h1 : ∀ y, i < blk y → (G x).1 y = (G x').1 y ∧ (G x).2 y = (G x').2 y := by
        intro y hy
        have e := hx (blk y) hy
        constructor
        · change (fun k => (x (blk y)).1 y k) = fun k => (x' (blk y)).1 y k
          rw [e]
        · change (fun k => (x (blk y)).2 y k) = fun k => (x' (blk y)).2 y k
          rw [e]
      have h2 := hloc i (G x) (G x') h1
      refine Prod.ext ?_ ?_ <;> funext y k <;> by_cases h : blk y = j
      · change (if blk y = j then _ else false) = if blk y = j then _ else false
        rw [ite_eq_left h, ite_eq_left h, (h2 y (h ▸ hj)).1]
      · change (if blk y = j then _ else false) = if blk y = j then _ else false
        rw [ite_eq_right h, ite_eq_right h]
      · change (if blk y = j then _ else false) = if blk y = j then _ else false
        rw [ite_eq_left h, ite_eq_left h, (h2 y (h ▸ hj)).2]
      · change (if blk y = j then _ else false) = if blk y = j then _ else false
        rw [ite_eq_right h, ite_eq_right h]
    have main := rv K (fun _ => LineEnv) μ (fun x => gN N (G x))
      ((gNm N).comp hGmp.measurable) ⟨N, fun x => gNle N _⟩ τ hτmp dep
    have lhs : ∫ x, (gN N (G x) - ∫ y, gN N (G y) ∂Measure.pi μ) ^ 2 ∂Measure.pi μ
        = ∫ σ, (gN N σ - ∫ τ, gN N τ ∂L) ^ 2 ∂L := by
      rw [Lib_Reveal_int hGmp (gNm N)]
      exact Lib_Reveal_int hGmp (((gNm N).sub_const _).pow_const 2)
    rw [lhs] at main
    refine main.trans (Finset.sum_le_sum fun i _ => ?_)
    set ν := (Measure.pi μ).prod ((Measure.pi μ).prod (Measure.pi μ)) with hν
    set old : (Fin K → LineEnv) × (Fin K → LineEnv) × (Fin K → LineEnv) → Fin K → LineEnv :=
      fun w => splice i w.1 w.1 (τ i w.2.2) with hold
    set new : (Fin K → LineEnv) × (Fin K → LineEnv) × (Fin K → LineEnv) → Fin K → LineEnv :=
      fun w => splice i w.1 w.2.1 w.2.2 with hnew
    have h3 : MeasurePreserving (fun w : (Fin K → LineEnv) × (Fin K → LineEnv) ×
        (Fin K → LineEnv) => w.2.2) ν (Measure.pi μ) :=
      measurePreserving_snd.comp measurePreserving_snd
    have oldmp : MeasurePreserving old ν (Measure.pi μ) := by
      have p : MeasurePreserving (fun w : (Fin K → LineEnv) × (Fin K → LineEnv) ×
          (Fin K → LineEnv) => (w.1, τ i w.2.2)) ν ((Measure.pi μ).prod (Measure.pi μ)) :=
        (MeasurePreserving.id (Measure.pi μ)).prod ((hτmp i).comp measurePreserving_snd)
      have c := (Lib_Reveal_mix μ (fun j => j ≤ i)).comp p
      have e : old = (fun w : (Fin K → LineEnv) × (Fin K → LineEnv) => fun j =>
          if j ≤ i then w.1 j else w.2 j) ∘ fun w => (w.1, τ i w.2.2) := by
        funext w j
        simp only [hold, splice, Function.comp]
        rcases lt_trichotomy j i with h | h | h
        · rw [ite_eq_left h, ite_eq_left h.le]
        · rw [ite_eq_right h.not_lt, ite_eq_left h, ite_eq_left h.le]
        · rw [ite_eq_right h.not_gt, ite_eq_right h.ne', ite_eq_right h.not_ge]
      rw [e]
      exact c
    have newmp : MeasurePreserving new ν (Measure.pi μ) := by
      have p : MeasurePreserving (fun w : (Fin K → LineEnv) × (Fin K → LineEnv) ×
          (Fin K → LineEnv) => (w.1, fun j => if j = i then w.2.1 j else w.2.2 j)) ν
          ((Measure.pi μ).prod (Measure.pi μ)) :=
        (MeasurePreserving.id (Measure.pi μ)).prod (Lib_Reveal_mix μ (fun j => j = i))
      have c := (Lib_Reveal_mix μ (fun j => j < i)).comp p
      exact c
    have smp : MeasurePreserving (fun w => G (old w)) ν L := hGmp.comp oldmp
    have smp' : MeasurePreserving (fun w => G (new w)) ν L := hGmp.comp newmp
    have wmp : MeasurePreserving (fun w : (Fin K → LineEnv) × (Fin K → LineEnv) ×
        (Fin K → LineEnv) => G w.2.2) ν L := hGmp.comp h3
    set B1 := toMeasurable L (Bad i) with hB1
    set B2 := toMeasurable L (Bsh i) with hB2
    set U := (fun w => G (old w)) ⁻¹' B1 ∪ (fun w => G (new w)) ⁻¹' B1 ∪
      (fun w : (Fin K → LineEnv) × (Fin K → LineEnv) × (Fin K → LineEnv) => G w.2.2) ⁻¹' B2
      with hU
    have mB1 : MeasurableSet B1 := measurableSet_toMeasurable _ _
    have mB2 : MeasurableSet B2 := measurableSet_toMeasurable _ _
    have mU : MeasurableSet U :=
      ((smp.measurable mB1).union (smp'.measurable mB1)).union (wmp.measurable mB2)
    have pU : ν.real U ≤ 2 * q + r := by
      have e1 : ν ((fun w => G (old w)) ⁻¹' B1) ≤ ENNReal.ofReal q := by
        rw [smp.measure_preimage mB1.nullMeasurableSet, hB1, measure_toMeasurable]
        exact hBad i
      have e2 : ν ((fun w => G (new w)) ⁻¹' B1) ≤ ENNReal.ofReal q := by
        rw [smp'.measure_preimage mB1.nullMeasurableSet, hB1, measure_toMeasurable]
        exact hBad i
      have e3 : ν ((fun w : (Fin K → LineEnv) × (Fin K → LineEnv) × (Fin K → LineEnv) =>
          G w.2.2) ⁻¹' B2) ≤ ENNReal.ofReal r := by
        rw [wmp.measure_preimage mB2.nullMeasurableSet, hB2, measure_toMeasurable]
        exact hBsh i
      have : ν U ≤ ENNReal.ofReal (2 * q + r) := by
        rw [two_mul, ENNReal.ofReal_add (by positivity) hr, ENNReal.ofReal_add hq hq]
        exact (measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add e1 e2)) e3)
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
    set X : (Fin K → LineEnv) × (Fin K → LineEnv) × (Fin K → LineEnv) → ℝ :=
      fun w => S (G (old w)) + S (G (new w)) with hX
    have mX : Measurable X := (hS.comp smp.measurable).add (hS.comp smp'.measurable)
    have j4 : Integrable (fun w => 8 * (S (G (old w)) ^ 4 + S (G (new w)) ^ 4)) ν :=
      ((smp.integrable_comp_of_integrable i4).add
        (smp'.integrable_comp_of_integrable i4)).const_mul 8
    have X4 : ∀ w, X w ^ 4 ≤ 8 * (S (G (old w)) ^ 4 + S (G (new w)) ^ 4) := by
      intro w
      have key : ∀ x y : ℝ, (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
        intro x y
        have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
        have h2 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by
          nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
        calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
          _ ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
          _ = 4 * (x ^ 2 + y ^ 2) ^ 2 := by ring
          _ ≤ 8 * (x ^ 4 + y ^ 4) := by linarith
      exact key _ _
    have iX4 : Integrable (fun w => X w ^ 4) ν := by
      refine j4.mono' (mX.pow_const 4).aestronglyMeasurable (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact X4 w
    have X4M : ∫ w, X w ^ 4 ∂ν ≤ 16 * M ^ 4 := by
      refine (integral_mono iX4 j4 X4).trans ?_
      have k1 : Integrable (fun w => S (G (old w)) ^ 4) ν := smp.integrable_comp_of_integrable i4
      have k2 : Integrable (fun w => S (G (new w)) ^ 4) ν := smp'.integrable_comp_of_integrable i4
      have v1 : ∫ w, S (G (old w)) ^ 4 ∂ν = ∫ σ, S σ ^ 4 ∂L :=
        Lib_Reveal_int smp (hS.pow_const 4)
      have v2 : ∫ w, S (G (new w)) ^ 4 ∂ν = ∫ σ, S σ ^ 4 ∂L :=
        Lib_Reveal_int smp' (hS.pow_const 4)
      rw [integral_const_mul, integral_add k1 k2, v1, v2]
      linarith
    have exc := Lib_Reveal_exc ν X mX iX4 M (2 * q + r) X4M U mU pU
    set P : (Fin K → LineEnv) × (Fin K → LineEnv) × (Fin K → LineEnv) → ℝ := fun w =>
      2 * a i ^ 2 + 2 * b i ^ 2 * S (G (new w)) ^ 2 + U.indicator (fun w => X w ^ 2) w with hP
    have iX2 : Integrable (fun w => X w ^ 2) ν := by
      refine Integrable.mono' ((integrable_const 1).add iX4) (mX.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
      nlinarith [sq_nonneg (X w ^ 2 - 1)]
    have k3 : Integrable (fun w => 2 * b i ^ 2 * S (G (new w)) ^ 2) ν :=
      (smp'.integrable_comp_of_integrable i2).const_mul _
    have k4 : Integrable (fun w => 2 * a i ^ 2 + 2 * b i ^ 2 * S (G (new w)) ^ 2) ν :=
      (integrable_const _).add k3
    have iP : Integrable P ν := k4.add (iX2.indicator mU)
    have pt : ∀ᵐ w ∂ν, (max 0 (gN N (G (old w)) - gN N (G (new w)))) ^ 2 ≤ P w := by
      filter_upwards [wmp.quasiMeasurePreserving.ae hgood,
        smp.quasiMeasurePreserving.ae hgood, smp'.quasiMeasurePreserving.ae hgood]
        with w gw go gn
      have c := Lib_Reveal_clamp_pos (N : ℝ) (g (G (old w))) (g (G (new w)))
      change max 0 (gN N (G (old w)) - gN N (G (new w)))
        ≤ max 0 (g (G (old w)) - g (G (new w))) at c
      have eg : g (G (old w)) - g (G (new w)) = f (G (old w)) - f (G (new w)) := by
        simp only [hg]; ring
      rw [eg] at c
      have nn : (0 : ℝ) ≤ max 0 (gN N (G (old w)) - gN N (G (new w))) := le_max_left _ _
      have So := S0 (G (old w))
      have Sn := S0 (G (new w))
      by_cases hw : w ∈ U
      · have h1 : max 0 (f (G (old w)) - f (G (new w))) ≤ X w := by
          have p1 := abs_le.1 (hfS (G (old w)))
          have p2 := abs_le.1 (hfS (G (new w)))
          exact max_le (add_nonneg So Sn) (by simp only [hX]; linarith [p1.2, p2.1])
        have h2 := pow_le_pow_left₀ nn (c.trans h1) 2
        simp only [hP, Set.indicator_of_mem hw]
        have : 0 ≤ 2 * a i ^ 2 + 2 * b i ^ 2 * S (G (new w)) ^ 2 := by positivity
        linarith
      · simp only [hU, Set.mem_union, Set.mem_preimage, not_or] at hw
        obtain ⟨⟨b1, b2⟩, b3⟩ := hw
        have n1 : G (old w) ∉ Bad i := fun h => b1 (subset_toMeasurable _ _ h)
        have n2 : G (new w) ∉ Bad i := fun h => b2 (subset_toMeasurable _ _ h)
        have n3 : G w.2.2 ∉ Bsh i := fun h => b3 (subset_toMeasurable _ _ h)
        have past : ∀ y, blk y < i → (G (old w)).1 y = (G (new w)).1 y ∧
            (G (old w)).2 y = (G (new w)).2 y := by
          intro y hy
          have e : old w (blk y) = new w (blk y) := by
            simp only [hold, hnew, splice, ite_eq_left hy]
          constructor
          · change (fun k => (old w (blk y)).1 y k) = fun k => (new w (blk y)).1 y k
            rw [e]
          · change (fun k => (old w (blk y)).2 y k) = fun k => (new w (blk y)).2 y k
            rw [e]
        have fut : ∀ y, i < blk y → (G (new w)).1 y = (G w.2.2).1 y ∧
            (G (new w)).2 y = (G w.2.2).2 y := by
          intro y hy
          have e : new w (blk y) = w.2.2 (blk y) := by
            simp only [hnew, splice, ite_eq_right hy.not_gt, ite_eq_right hy.ne']
          constructor
          · change (fun k => (new w (blk y)).1 y k) = fun k => (w.2.2 (blk y)).1 y k
            rw [e]
          · change (fun k => (new w (blk y)).2 y k) = fun k => (w.2.2 (blk y)).2 y k
            rw [e]
        have shf : ∀ y, i < blk y → (G (old w)).1 y = (T i (G w.2.2)).1 y ∧
            (G (old w)).2 y = (T i (G w.2.2)).2 y := by
          intro y hy
          have e : old w (blk y) = τ i w.2.2 (blk y) := by
            simp only [hold, splice, ite_eq_right hy.not_gt, ite_eq_right hy.ne']
          constructor
          · funext k
            change (old w (blk y)).1 y k = (T i (G w.2.2)).1 y k
            rw [e]
            exact ite_eq_left rfl
          · funext k
            change (old w (blk y)).2 y k = (T i (G w.2.2)).2 y k
            rw [e]
            exact ite_eq_left rfl
        have s := hstep i (G (old w)) (G (new w)) (G w.2.2) past fut shf gw go gn n1 n2 n3
        have h1 : max 0 (f (G (old w)) - f (G (new w)))
            ≤ |a i + b i * S (G (new w))| :=
          max_le (abs_nonneg _) (s.trans (le_abs_self _))
        have h2 := pow_le_pow_left₀ nn (c.trans h1) 2
        rw [sq_abs] at h2
        have h3 : (a i + b i * S (G (new w))) ^ 2
            ≤ 2 * a i ^ 2 + 2 * b i ^ 2 * S (G (new w)) ^ 2 := by
          nlinarith [sq_nonneg (a i - b i * S (G (new w)))]
        have h4 : 0 ≤ U.indicator (fun w => X w ^ 2) w :=
          Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
        simp only [hP]
        linarith
    have iL : Integrable (fun w => (max 0 (gN N (G (old w)) - gN N (G (new w)))) ^ 2) ν := by
      refine iP.mono' ?_ ?_
      · exact ((measurable_const.max (((gNm N).comp smp.measurable).sub
          ((gNm N).comp smp'.measurable))).pow_const 2).aestronglyMeasurable
      · filter_upwards [pt] with w hw
        rwa [Real.norm_of_nonneg (sq_nonneg _)]
    change ∫ w, (max 0 (gN N (G (old w)) - gN N (G (new w)))) ^ 2 ∂ν ≤ B i
    refine (integral_mono_ae iL iP pt).trans ?_
    have v : ∫ w, S (G (new w)) ^ 2 ∂ν = ∫ σ, S σ ^ 2 ∂L :=
      Lib_Reveal_int smp' (hS.pow_const 2)
    simp only [hP, hB]
    rw [integral_add k4 (iX2.indicator mU), integral_add (integrable_const _) k3,
      integral_const, probReal_univ, one_smul, integral_const_mul, v]
    have := mul_le_mul_of_nonneg_left m2 (show 0 ≤ 2 * b i ^ 2 by positivity)
    linarith
  -- remove the cut
  have cen : Tendsto (fun N => ∫ τ, gN N τ ∂L) atTop (𝓝 (∫ τ, g τ ∂L)) :=
    tendsto_integral_of_dominated_convergence S (fun N => (gNm N).aestronglyMeasurable) i1
      (fun N => ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact gNS N σ)
      (ae_of_all _ gNt)
  have lim : Tendsto (fun N => ∫ σ, (gN N σ - ∫ τ, gN N τ ∂L) ^ 2 ∂L) atTop
      (𝓝 (∫ σ, (g σ - ∫ τ, g τ ∂L) ^ 2 ∂L)) := by
    set C : ℝ := ∫ σ, S σ ∂L with hC
    have cle : ∀ N, |∫ τ, gN N τ ∂L| ≤ C := fun N =>
      norm_integral_le_of_norm_le (f := gN N) i1
        (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact gNS N σ)
    refine tendsto_integral_of_dominated_convergence (fun σ => 2 * S σ ^ 2 + 2 * C ^ 2)
      (fun N => (((gNm N).sub_const _).pow_const 2).aestronglyMeasurable)
      ((i2.const_mul 2).add (integrable_const _)) (fun N => ae_of_all _ fun σ => ?_)
      (ae_of_all _ fun σ => ((gNt σ).sub cen).pow 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := abs_le.1 (gNS N σ)
    have h2 := abs_le.1 (cle N)
    have h3 : (gN N σ - ∫ τ, gN N τ ∂L) ^ 2 ≤ (S σ + C) ^ 2 :=
      sq_le_sq' (by linarith [h1.1, h2.2]) (by linarith [h1.2, h2.1])
    nlinarith [sq_nonneg (S σ - C)]
  have res : ∫ σ, (g σ - ∫ τ, g τ ∂L) ^ 2 ∂L ≤ ∑ i, B i := le_of_tendsto' lim main
  have ig : Integrable g L :=
    i1.mono' gm.aestronglyMeasurable (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs]; exact hfS σ)
  have e : (fun σ => (f σ - ∫ τ, f τ ∂L) ^ 2) = fun σ => (g σ - ∫ τ, g τ ∂L) ^ 2 := by
    have ef : f = fun σ => g σ + c0 := by funext σ; simp [hg]
    have : ∫ τ, f τ ∂L = (∫ τ, g τ ∂L) + c0 := by
      rw [ef, integral_add ig (integrable_const _), integral_const, probReal_univ, one_smul]
    funext σ
    rw [this]
    simp only [hg]
    ring
  rw [e]
  exact res

end ArwHyper
