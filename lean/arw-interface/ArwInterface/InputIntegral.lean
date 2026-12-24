/-
`I_n` is close to the integral of `B_n` in the little Hölder space: the difference vanishes at `0`
and its Lipschitz constant is at most twice the largest increment of the nodes of `B_n`.
-/
import ArwInterface.ErrorsVanish

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace ArwInterface

open Process

lemma primitive_lipschitz (f : C(I, ℝ)) (x y : I) :
    |primitive f x - primitive f y| ≤ ‖f‖ * |(x : ℝ) - y| := by
  have hc : Continuous (Set.IccExtend zero_le_one f) := f.continuous.comp continuous_projIcc
  show |(∫ t in (0 : ℝ)..(x : ℝ), Set.IccExtend zero_le_one f t)
      - ∫ t in (0 : ℝ)..(y : ℝ), Set.IccExtend zero_le_one f t| ≤ _
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => f.norm_coe_le_norm _

/-- A bound for the right derivative of `I_n - ∫ B_n` gives its Lipschitz constant. -/
lemma iPath_sub_lipschitz (hA : InterpIsLinear) (Φ : Process) (n : ℕ) (hn : 1 ≤ n) (ω : Φ.Ω n)
    (M : ℝ) (hM : ∀ k ≤ n, |bNode Φ n (k + 1) ω - bNode Φ n k ω| ≤ M) (x y : I) :
    |(iPath Φ n ω - primitive (bPath Φ n ω)) x - (iPath Φ n ω - primitive (bPath Φ n ω)) y|
      ≤ 2 * M * |(x : ℝ) - y| := by
  wlog hxy : (x : ℝ) ≤ y generalizing x y with H
  · rw [abs_sub_comm, abs_sub_comm (x : ℝ)]
    exact H y x (le_of_not_ge hxy)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set L : ℝ := (n : ℝ) + 1 with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  set g : ℝ → ℝ := fun t => Set.IccExtend zero_le_one (iPath Φ n ω) t
    - ∫ s in (0 : ℝ)..t, Set.IccExtend zero_le_one (bPath Φ n ω) s with hg
  have hcI : Continuous (Set.IccExtend zero_le_one (iPath Φ n ω)) :=
    (iPath Φ n ω).continuous.comp continuous_projIcc
  have hcB : Continuous (Set.IccExtend zero_le_one (bPath Φ n ω)) :=
    (bPath Φ n ω).continuous.comp continuous_projIcc
  have hgZ : ∀ z : I, g z = (iPath Φ n ω - primitive (bPath Φ n ω)) z := fun z => by
    simp only [hg, Set.IccExtend_val, ContinuousMap.sub_apply]
    rfl
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le _))
  -- the node values of `B_n`
  have hb : ∀ k ≤ n, |bNode Φ n k ω| ≤ k * M := by
    intro k
    induction k with
    | zero => intro _; simp [bNode]
    | succ k ih =>
      intro hk
      have h1 := abs_sub_abs_le_abs_sub (bNode Φ n (k + 1) ω) (bNode Φ n k ω)
      have h2 := hM k (by omega)
      have h3 := ih (by omega)
      push_cast
      linarith
  have key : ∀ t ∈ Set.Ico (x : ℝ) y, ∃ d : ℝ, |d| ≤ 2 * M ∧ HasDerivWithinAt g d (Set.Ici t) t := by
    intro t ht
    have ht0 : 0 ≤ t := x.2.1.trans ht.1
    have ht1 : t < 1 := ht.2.trans_le y.2.2
    set k : ℕ := ⌊L * t⌋₊ with hk
    have hLt : 0 ≤ L * t := mul_nonneg hL0.le ht0
    have hk1 : (k : ℝ) ≤ L * t := Nat.floor_le hLt
    have hk2 : L * t < k + 1 := Nat.lt_floor_add_one _
    have hkn : k ≤ n := by
      have h1 : L * t < ((n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add_one, ← hL]
        exact mul_lt_of_lt_one_right hL0 ht1
      exact Nat.lt_succ_iff.1 ((Nat.floor_lt hLt).2 h1)
    set c : ℝ := bNode Φ n k ω / n with hc
    set yk : ℝ := (∑ i ∈ Finset.range k, bNode Φ n i ω) / (n : ℝ) with hyk
    have hcell : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (k : ℝ) ≤ L * s → L * s ≤ k + 1 →
        Set.IccExtend zero_le_one (iPath Φ n ω) s = yk + (L * s - k) * c := by
      intro s hs0 hs1 h1 h2
      rw [Set.IccExtend_of_mem zero_le_one _ ⟨hs0, hs1⟩]
      refine (hA n _ k hkn ⟨s, hs0, hs1⟩ h1 h2).trans ?_
      rw [Finset.sum_range_succ, add_div, add_sub_cancel_left]
    have htm : t < min 1 ((k + 1) / L) := by
      refine lt_min ht1 ?_
      rw [lt_div_iff₀ hL0, mul_comm]
      exact hk2
    have hev : Set.IccExtend zero_le_one (iPath Φ n ω) =ᶠ[𝓝[Set.Ici t] t]
        fun s => yk + (L * s - k) * c := by
      filter_upwards [Ico_mem_nhdsGE htm] with s hs
      have h1 : s < 1 := hs.2.trans_le (min_le_left _ _)
      have h2 : s < (k + 1) / L := hs.2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ hL0, mul_comm] at h2
      exact hcell s (ht0.trans hs.1) h1.le (hk1.trans (mul_le_mul_of_nonneg_left hs.1 hL0.le)) h2.le
    have hd1 : HasDerivWithinAt (Set.IccExtend zero_le_one (iPath Φ n ω)) (L * c)
        (Set.Ici t) t := by
      have h : HasDerivAt (fun s => yk + (L * s - k) * c) (L * c) t := by
        have h' := ((((hasDerivAt_id t).const_mul L).sub_const (k : ℝ)).mul_const c).const_add yk
        simpa using h'
      exact h.hasDerivWithinAt.congr_of_eventuallyEq hev (hcell t ht0 ht1.le hk1 hk2.le)
    have hd2 := (hcB.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := Set.Ici t)
    refine ⟨_, ?_, hd1.sub hd2⟩
    have hB : Set.IccExtend zero_le_one (bPath Φ n ω) t
        = bNode Φ n k ω + (L * t - k) * (bNode Φ n (k + 1) ω - bNode Φ n k ω) := by
      rw [Set.IccExtend_of_mem zero_le_one _ ⟨ht0, ht1.le⟩]
      exact hA n _ k hkn ⟨t, ht0, ht1.le⟩ hk1 hk2.le
    have e : L * c - Set.IccExtend zero_le_one (bPath Φ n ω) t
        = c - (L * t - k) * (bNode Φ n (k + 1) ω - bNode Φ n k ω) := by
      rw [hB, hc, hL]
      field_simp
      ring
    rw [e, two_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [hc, abs_div, Nat.abs_cast, div_le_iff₀ hn0]
      refine (hb k hkn).trans ?_
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hM0
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hk1)]
      exact (mul_le_mul (by linarith) (hM k hkn) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  choose! d hd1 hd2 using key
  have hgc : Continuous g := hcI.sub
    (intervalIntegral.continuous_primitive (fun _ _ => hcB.intervalIntegrable _ _) 0)
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment (f := g) (f' := d) (C := 2 * M)
    (a := (x : ℝ)) (b := y) hgc.continuousOn hd2 hd1 y (Set.right_mem_Icc.2 hxy)
  rw [hgZ, hgZ, Real.norm_eq_abs, abs_sub_comm] at h
  rwa [abs_sub_comm (x : ℝ), abs_of_nonneg (sub_nonneg.2 hxy)]

theorem inputIntegral_of_interp (hA : InterpIsLinear) (hI : InterpBounds) : InputIntegral := by
  intro Φ _ hBn γ hγ hγ'
  have hγ1 : γ < 1 := by linarith
  have hlh : ∀ n ω, IsLittleHolder γ (iPath Φ n ω - primitive (bPath Φ n ω)) := fun n ω => by
    obtain ⟨Λ, hΛ⟩ := interp_lipschitz hI n
      fun i => (∑ k ∈ Finset.range i, bNode Φ n k ω) / (n : ℝ)
    refine isLittleHolder_of_lipschitz (Λ := Λ + ‖bPath Φ n ω‖) hγ1 _ fun x y => ?_
    rw [add_mul, ContinuousMap.sub_apply, ContinuousMap.sub_apply, sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (hΛ x y) (primitive_lipschitz _ x y))
  refine ⟨hlh, fun ε hε => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hBn 4 (by norm_num)
  have hstep : ∀ n, 1 ≤ n → ∀ k ∈ Finset.range (n + 1),
      MemLp (fun ω => bNode Φ n (k + 1) ω - bNode Φ n k ω) (ENNReal.ofReal 4) (Φ.P n) ∧
        eLpNorm (fun ω => bNode Φ n (k + 1) ω - bNode Φ n k ω) (ENNReal.ofReal 4) (Φ.P n)
          ≤ ENNReal.ofReal (C * (1 / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) := by
    intro n hn k hk
    have h := hC n hn k (k + 1) (Nat.lt_succ_self k) (Finset.mem_range.1 hk)
    rwa [Nat.cast_add_one, add_sub_cancel_left] at h
  refine tendsto_measure_of_moments Φ.P _ (fun n => Finset.range (n + 1))
    (fun n => (Finset.card_range _).le)
    (fun n k ω => bNode Φ n (k + 1) ω - bNode Φ n k ω) (fun _ => ε / 4)
    (fun n => C * (1 / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) 4 (1 / 2) (C * 4 / ε)
    (by norm_num) (by norm_num) (div_nonneg (mul_nonneg hC0 (by norm_num)) hε.le)
    (fun _ _ => by positivity)
    (fun n _ => mul_nonneg hC0 (Real.rpow_nonneg (by positivity) _)) ?_
    (fun n hn k hk => (hstep n hn k hk).2) ?_
  · intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (1 / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg hn0.le, ← Real.inv_rpow hn0.le, one_div]
      exact Real.rpow_le_rpow (by positivity) (inv_anti₀ hn0 (by linarith)) (by norm_num)
    rw [show C * (1 / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ) / (ε / 4)
      = C * 4 / ε * (1 / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ) by field_simp]
    exact mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg hC0 (by norm_num)) hε.le)
  · intro n hn
    refine Filter.Eventually.of_forall fun ω hω => ?_
    by_contra hcon
    push Not at hcon
    have hlip := iPath_sub_lipschitz hA Φ n hn ω (ε / 4) fun k hk =>
      (hcon k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).le
    have h00 : (iPath Φ n ω - primitive (bPath Φ n ω)) 0 = 0 := by
      have h1 : iPath Φ n ω 0 = 0 := by
        refine (hA n _ 0 (Nat.zero_le _) 0 (by simp) (by simp)).trans ?_
        simp [bNode]
      have h2 : primitive (bPath Φ n ω) 0 = 0 := intervalIntegral.integral_same
      rw [ContinuousMap.sub_apply, h1, h2, sub_zero]
    have hnorm := norm_toLittleHolder_le_of_lipschitz _ (hlh n ω) hγ1.le
      (by positivity : (0 : ℝ) ≤ 2 * (ε / 4)) h00 hlip
    have : ε ≤ ‖toLittleHolder γ (iPath Φ n ω - primitive (bPath Φ n ω))‖ := hω
    linarith

end ArwInterface
