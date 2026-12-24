-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
W06 (eq:cube, l.578-584, l.647-649): the probability that some site of a cube first
crosses the curve in `[k, k']`.  From W05 (eq:jointosc) by undoing the change of measure
and summing over `z = ⌊Z⌋`.  S08 gives `V(N) ≥ 1` for large `N` and `h_0 = 0` a.s.
-/
import D4.Pieces.Scales
import D4.Pieces.Walk

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The curve moves by at most `3` over a time step of length at most one. -/
private theorem W06_cube_curve (n B s k : ℝ) (hs : s ∈ Set.Icc 0 n) (hk : k ∈ Set.Icc 0 n)
    (h : |s - k| ≤ 1) : curve n B k - 3 ≤ curve n B s := by
  have h1 : 0 ≤ min s (n - s) := le_min hs.1 (by linarith [hs.2])
  have h2 : 0 ≤ min k (n - k) := le_min hk.1 (by linarith [hk.2])
  have h3 : min k (n - k) ≤ min s (n - s) + 1 := by
    have := abs_le.1 h
    rcases min_cases s (n - s) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)
  have h4 : Real.log (1 + min k (n - k)) ≤ Real.log 2 + Real.log (1 + min s (n - s)) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h5 : Real.log 2 < 0.75 := by
    have := Real.log_two_lt_d9; linarith
  unfold curve
  linarith

private theorem W06_cube_slope (n : ℝ) (hn : 1 ≤ n) : 0 ≤ slope n ∧ slope n ≤ 2 := by
  have hn0 : 0 < n := by linarith
  have h1 : 0 ≤ Real.log n := Real.log_nonneg hn
  have h2 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
  unfold slope mlat
  constructor
  · exact div_nonneg (by linarith) hn0.le
  · rw [div_le_iff₀ hn0]; linarith

/-- The series in `z`. -/
private theorem W06_cube_summable (p : ℕ) (c : ℝ) (hc : 0 < c) :
    Summable fun z : ℕ => (1 + (z : ℝ)) ^ p * Real.exp (2 * z - c * (z : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded_eventually_nat Real.summable_exp_neg_nat ?_
  have h : ∀ᶠ z : ℕ in atTop, ((p : ℝ) + 3) / c ≤ (z : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h] with z hz
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _))]
  have h1 : (1 + (z : ℝ)) ^ p ≤ Real.exp (p * z) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (z : ℝ)]) _
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h2 : (p : ℝ) + 3 ≤ c * z := by
    rw [div_le_iff₀ hc] at hz; linarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hz0]

/-- A set on which a measurable weight is at least `e^t` has small measure if the
integral of the weight over it is small. -/
private theorem W06_cube_markov {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Set Ω)
    (f : Ω → ℝ) (hf : Measurable f) (t : ℝ) (h : ∀ ω ∈ S, t ≤ f ω) :
    P S ≤ ENNReal.ofReal (Real.exp (-t)) * ∫⁻ ω in S, ENNReal.ofReal (Real.exp (f ω)) ∂P := by
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (f ω)) := by fun_prop
  have h1 := mul_meas_ge_le_lintegral₀ (μ := P.restrict S) hm.aemeasurable
    (ENNReal.ofReal (Real.exp t))
  have h2 : P S ≤ (P.restrict S)
      {ω | ENNReal.ofReal (Real.exp t) ≤ ENNReal.ofReal (Real.exp (f ω))} := by
    rw [Measure.restrict_apply (measurableSet_le measurable_const hm)]
    exact measure_mono fun ω hω =>
      ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (h ω hω)), hω⟩
  have h3 := (mul_le_mul_right h2 (ENNReal.ofReal (Real.exp t))).trans h1
  have h4 : ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (Real.exp t) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  calc P S = ENNReal.ofReal (Real.exp (-t)) * (ENNReal.ofReal (Real.exp t) * P S) := by
        rw [← mul_assoc, h4, one_mul]
    _ ≤ _ := mul_le_mul_right h3 _

/-- `h_0(x) = 0` almost surely. -/
private theorem W06_cube_zero (h08 : S08_variance) (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ)
    (N : ℝ) (hN : 1 ≤ N) (hV : 0 ≤ Vsc χ N) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ)
    (H : IsLatticeInput χ N P h Fl) : ∀ᵐ ω ∂P, ∀ x : Z4, h 0 x ω = 0 := by
  obtain ⟨-, -, -, -, hint, htau, -⟩ := h08 χ hχ
  refine ae_all_iff.2 fun x => ?_
  obtain ⟨ht0, htV⟩ := htau (Vsc χ N) hV
  have htN : tau χ (Vsc χ N) ≤ N :=
    csInf_le ⟨0, fun t ht => ht.1⟩ ⟨by linarith, le_rfl⟩
  have hN0 : 0 < N := by linarith
  have hsplit := setIntegral_union (μ := volume) (f := fun q => Klat χ q 0 / q)
    (Set.Ioc_disjoint_Ioc_of_le (le_refl (tau χ (Vsc χ N)))) measurableSet_Ioc
    ((hint N hN0).mono_set (Set.Ioc_subset_Ioc_right htN))
    ((hint N hN0).mono_set (Set.Ioc_subset_Ioc_left ht0))
  rw [Set.Ioc_union_Ioc_eq_Ioc ht0 htN] at hsplit
  have hVd : ∀ t : ℝ, Vsc χ t = ∫ q in Set.Ioc 0 t, Klat χ q 0 / q := fun _ => rfl
  rw [← hVd, ← hVd, htV] at hsplit
  have hcov : ∫ ω, h 0 x ω * h 0 x ω ∂P = 0 := by
    rw [H.cov_h 0 ⟨le_rfl, hV⟩ 0 ⟨le_rfl, hV⟩]
    simp only [covH, sub_self, min_self, sub_zero]
    linarith
  have hmem : MemLp (h 0 x) 2 P :=
    (H.gaussian.hasGaussianLaw_eval (Sum.inl (0, x))).memLp_two
  have hint2 : Integrable (fun ω => h 0 x ω * h 0 x ω) P := hmem.integrable_mul hmem
  have := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _) hint2).1 hcov
  filter_upwards [this] with ω hω
  exact mul_self_eq_zero.1 hω

theorem W06_cube_holds (h05 : W05_jointosc) (h08 : S08_variance) : W06_cube := by
  intro χ hχ
  obtain ⟨C, c, p, hc, hN⟩ := h05 χ hχ 4
  set S : ℝ := ∑' z : ℕ, (1 + (z : ℝ)) ^ p * Real.exp (2 * z - c * (z : ℝ) ^ 2) with hS
  have hSsum := W06_cube_summable p c hc
  have hS0 : 0 ≤ S := tsum_nonneg fun z => mul_nonneg (by positivity) (Real.exp_nonneg _)
  refine ⟨Real.exp 8 * max C 0 * S, p, ?_⟩
  have htop : Tendsto (Vsc χ) atTop atTop := (h08 χ hχ).2.2.2.1
  filter_upwards [hN, htop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with N hN5 hn1 hN1
  intro Ω _ P _ h Fl H B hB k hk q n a k'
  have hn : 1 ≤ n := hn1
  obtain ⟨ha0, ha2⟩ := W06_cube_slope n hn
  set ℓ := side N k with hℓ
  set y : Z4 := fun i => (ℓ : ℤ) * q i with hy
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hyq : y ∈ boxAt ℓ q := fun i => ⟨le_rfl, by simp only [hy]; omega⟩
  have hfin : (boxAt ℓ q).Finite := by
    refine (Set.Finite.pi fun i : Fin 4 =>
      Set.finite_Ico ((ℓ : ℤ) * q i) ((ℓ : ℤ) * q i + ℓ)).subset fun x hx => ?_
    exact Set.mem_univ_pi.2 fun i => hx i
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkn : (k : ℝ) ≤ n := hk
  have hkk' : (k : ℝ) ≤ k' := le_min (by linarith) hkn
  have hk'n : k' ≤ n := min_le_right _ _
  have hk'1 : k' ≤ (k : ℝ) + 1 := min_le_left _ _
  set g : ℝ := curve n B k with hg
  set W : Ω → ℝ := fun ω => a * h k y ω - a ^ 2 * k / 2 with hW
  have hWm : Measurable W := ((H.measurable_h _ _).const_mul _).sub_const _
  set A : ℕ → Set Ω := fun z =>
    {ω | (∀ s ∈ Set.Icc (0 : ℝ) k, h s y ω - a * s ≤ curve n B s + z + 1) ∧
      |h k y ω - a * k - curve n B k| ≤ z + 4 ∧
      (z : ℝ≥0∞) ≤ oscZ h ℓ q y k k' ω} with hA
  set E : Set Ω := {ω | ∃ x ∈ boxAt ℓ q, ∃ s ∈ Set.Icc (k : ℝ) k', curve n B s < h s x ω - a * s ∧
    ∀ u ∈ Set.Ico (0 : ℝ) k, h u x ω - a * u ≤ curve n B u} with hE
  -- the event is covered by the sets `A z`, up to a null set
  have hzero := W06_cube_zero h08 χ hχ N hN1 (le_trans zero_le_one hn) Ω P h Fl H
  have hcover : E ≤ᵐ[P] (⋃ z, A z : Set Ω) := by
    filter_upwards [hzero] with ω h0 hω
    obtain ⟨x, hx, s, hs, hcross, hbar⟩ := hω
    -- the oscillation is finite
    have hbd : ∃ M : ℝ, ∀ x' ∈ boxAt ℓ q, ∀ t ∈ Set.Icc 0 k', |h t x' ω - h t y ω| ≤ M := by
      have hM : ∀ x' ∈ boxAt ℓ q, ∃ M : ℝ, ∀ t ∈ Set.Icc 0 k', |h t x' ω - h t y ω| ≤ M := by
        intro x' _
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := k')).exists_bound_of_continuousOn
          ((H.continuous x' ω).sub (H.continuous y ω)).continuousOn
        exact ⟨M, fun t ht => by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hM t ht⟩
      choose! M hM using hM
      obtain ⟨M', hM'⟩ := (hfin.image M).bddAbove
      exact ⟨M', fun x' hx' t ht => (hM x' hx' t ht).trans (hM' ⟨x', hx', rfl⟩)⟩
    obtain ⟨M, hM⟩ := hbd
    obtain ⟨M2, hM2⟩ : ∃ M2 : ℝ, ∀ t ∈ Set.Icc (k : ℝ) k', |h t y ω - h k y ω| ≤ M2 := by
      obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (k : ℝ)) (b := k')).exists_bound_of_continuousOn
        ((H.continuous y ω).sub (continuous_const (y := h k y ω))).continuousOn
      exact ⟨M2, fun t ht => by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hM2 t ht⟩
    set Z1 := ⨆ x' ∈ boxAt ℓ q, ⨆ t ∈ Set.Icc 0 k', ENNReal.ofReal |h t x' ω - h t y ω| with hZ1
    set Z2 := ⨆ t ∈ Set.Icc (k : ℝ) k', ENNReal.ofReal |h t y ω - h k y ω| with hZ2
    have hZ : oscZ h ℓ q y k k' ω = Z1 + Z2 := rfl
    have hZ1top : Z1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup₂_le fun x' hx' => iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal (hM x' hx' t ht))
    have hZ2top : Z2 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal (hM2 t ht))
    have hZtop : Z1 + Z2 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hZ1top, hZ2top⟩
    set z := ⌊(Z1 + Z2).toReal⌋₊ with hz
    have hzle : (z : ℝ≥0∞) ≤ Z1 + Z2 := by
      rw [← ENNReal.ofReal_toReal hZtop, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
    have hzlt : Z1.toReal + Z2.toReal < z + 1 := by
      rw [← ENNReal.toReal_add hZ1top hZ2top]
      exact Nat.lt_floor_add_one _
    have h1 : ∀ x' ∈ boxAt ℓ q, ∀ t ∈ Set.Icc 0 k', |h t x' ω - h t y ω| ≤ Z1.toReal := by
      intro x' hx' t ht
      refine (ENNReal.ofReal_le_iff_le_toReal hZ1top).1 ?_
      exact le_iSup₂_of_le x' hx' (le_iSup₂_of_le t ht le_rfl)
    have h2 : ∀ t ∈ Set.Icc (k : ℝ) k', |h t y ω - h k y ω| ≤ Z2.toReal := by
      intro t ht
      refine (ENNReal.ofReal_le_iff_le_toReal hZ2top).1 ?_
      exact le_iSup₂_of_le t ht le_rfl
    have hZ10 : 0 ≤ Z1.toReal := ENNReal.toReal_nonneg
    have hZ20 : 0 ≤ Z2.toReal := ENNReal.toReal_nonneg
    -- the barrier for `x` on the closed interval
    have hbar' : ∀ u ∈ Set.Icc (0 : ℝ) k, h u x ω - a * u ≤ curve n B u := by
      intro u hu
      rcases eq_or_lt_of_le hk0 with hk00 | hk00
      · have hu0 : u = 0 := le_antisymm (hk00 ▸ hu.2) hu.1
        subst hu0
        have : curve n B 0 = B := by
          simp [curve, min_eq_left (show (0 : ℝ) ≤ n by linarith)]
        rw [h0 x, this, mul_zero, sub_zero]
        linarith
      · have hsub : Set.Ico (0 : ℝ) k ⊆
            {v | v ∈ Set.Icc (0 : ℝ) k ∧ h v x ω - a * v ≤ curve n B v} :=
          fun v hv => ⟨⟨hv.1, hv.2.le⟩, hbar v hv⟩
        have hcl : IsClosed {v | v ∈ Set.Icc (0 : ℝ) k ∧ h v x ω - a * v ≤ curve n B v} := by
          have hcont : ContinuousOn (curve n B) (Set.Icc (0 : ℝ) k) := by
            refine continuousOn_const.add (continuousOn_const.mul (ContinuousOn.log ?_ ?_))
            · exact (continuous_const.add
                (continuous_id.min (continuous_const.sub continuous_id))).continuousOn
            · intro v hv
              have : 0 ≤ min v (n - v) := le_min hv.1 (by linarith [hv.2])
              exact ne_of_gt (show (0 : ℝ) < 1 + min v (n - v) by linarith)
          exact isClosed_Icc.isClosed_le
            (((H.continuous x ω).sub (continuous_const.mul continuous_id)).continuousOn) hcont
        have := closure_minimal hsub hcl
        rw [closure_Ico hk00.ne] at this
        exact (this hu).2
    refine Set.mem_iUnion.2 ⟨z, ?_, ?_, hzle.trans_eq hZ.symm⟩
    · intro t ht
      have ht' : t ∈ Set.Icc 0 k' := ⟨ht.1, ht.2.trans hkk'⟩
      have e1 := (abs_le.1 (h1 x hx t ht')).1
      have e2 := hbar' t ht
      linarith
    · have hs' : s ∈ Set.Icc 0 k' := ⟨hk0.trans hs.1, hs.2⟩
      have hcur : curve n B k - 3 ≤ curve n B s :=
        W06_cube_curve n B s k ⟨hs'.1, hs'.2.trans hk'n⟩ ⟨hk0, hkn⟩
          (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have hkI : (k : ℝ) ∈ Set.Icc (0 : ℝ) k := ⟨hk0, le_rfl⟩
      have hkI' : (k : ℝ) ∈ Set.Icc 0 k' := ⟨hk0, hkk'⟩
      have e1 := (abs_le.1 (h1 x hx s hs')).2
      have e2 := (abs_le.1 (h2 s hs)).2
      have e3 := (abs_le.1 (h1 x hx k hkI')).1
      have e4 := hbar' k hkI
      have e5 : a * k ≤ a * s := mul_le_mul_of_nonneg_left hs.1 ha0
      rw [abs_le]
      constructor <;> linarith
  -- one set
  have hterm : ∀ z : ℕ, P (A z) ≤ ENNReal.ofReal
      (Real.exp 8 * max C 0 * ((1 + B) ^ p * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) *
        Real.exp (-a ^ 2 * k / 2 - a * g)) *
        ((1 + (z : ℝ)) ^ p * Real.exp (2 * z - c * (z : ℝ) ^ 2))) := by
    intro z
    have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
    set t : ℝ := a ^ 2 * k / 2 + a * g - a * (z + 4) with ht
    have hlow : ∀ ω ∈ A z, t ≤ W ω := by
      intro ω hω
      have e := (abs_le.1 hω.2.1).1
      have e' : a * (a * k + g - (z + 4)) ≤ a * h k y ω :=
        mul_le_mul_of_nonneg_left (by linarith) ha0
      simp only [hW, ht]
      nlinarith
    have hmk := W06_cube_markov P (A z) W hWm t hlow
    have h5 := hN5 Ω P h Fl H B (le_trans zero_le_one hB) k hk q y hyq z
    refine hmk.trans ((mul_le_mul_right h5 _).trans ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk32 : 0 ≤ (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    have hpow : (1 + B + z) ^ p ≤ (1 + B) ^ p * (1 + (z : ℝ)) ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
    have hexp : Real.exp (-t) * Real.exp (-c * (z : ℝ) ^ 2) ≤
        Real.exp 8 * Real.exp (-a ^ 2 * k / 2 - a * g) * Real.exp (2 * z - c * (z : ℝ) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have : a * (z + 4) ≤ 2 * (z + 4) := mul_le_mul_of_nonneg_right ha2 (by linarith)
      simp only [ht]
      linarith
    have hCmax : C * (1 + B + z) ^ p ≤ max C 0 * ((1 + B) ^ p * (1 + (z : ℝ)) ^ p) :=
      mul_le_mul (le_max_left _ _) hpow (pow_nonneg (by linarith) _) (le_max_right _ _)
    calc Real.exp (-t) * (C * (1 + B + z) ^ p * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) *
          Real.exp (-c * (z : ℝ) ^ 2))
        = (C * (1 + B + z) ^ p) * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) *
            (Real.exp (-t) * Real.exp (-c * (z : ℝ) ^ 2)) := by ring
      _ ≤ (max C 0 * ((1 + B) ^ p * (1 + (z : ℝ)) ^ p)) * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) *
            (Real.exp 8 * Real.exp (-a ^ 2 * k / 2 - a * g) *
              Real.exp (2 * z - c * (z : ℝ) ^ 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hCmax hk32) hexp
            (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) ?_
          exact mul_nonneg (mul_nonneg (le_max_right _ _)
            (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))) hk32
      _ = _ := by ring
  set D : ℝ := Real.exp 8 * max C 0 * ((1 + B) ^ p * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) *
    Real.exp (-a ^ 2 * k / 2 - a * g)) with hD
  have hD0 : 0 ≤ D := mul_nonneg (mul_nonneg (Real.exp_nonneg _) (le_max_right _ _))
    (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
      (Real.exp_nonneg _))
  calc P E ≤ P (⋃ z, A z) := measure_mono_ae hcover
    _ ≤ ∑' z, P (A z) := measure_iUnion_le _
    _ ≤ ∑' z : ℕ, ENNReal.ofReal
          (D * ((1 + (z : ℝ)) ^ p * Real.exp (2 * z - c * (z : ℝ) ^ 2))) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (D * S) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg hD0
          (mul_nonneg (by positivity) (Real.exp_nonneg _))) (hSsum.mul_left D), tsum_mul_left]
    _ = ENNReal.ofReal (Real.exp 8 * max C 0 * S * (1 + B) ^ p *
          (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) * Real.exp (-a ^ 2 * k / 2 - a * g)) := by
        congr 1; simp only [hD]; ring

end D4
