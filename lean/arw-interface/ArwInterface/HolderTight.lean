/-
A quantitative form of the continuity criterion of Kolmogorov on the unit interval. If the
increments of a process with continuous paths satisfy a moment bound of order `p > 2` with
exponent `p / 2`, then for every `γ < 1/2 - 1/p` the `γ`-Hölder seminorm of the paths is bounded
in probability, with a bound that depends only on `p`, `γ`, the constant of the moment bound and
the required probability.

The proof bounds, by Markov's inequality, the probability that some dyadic increment of level `n`
is large; these probabilities form a convergent geometric series. Outside the union of these
events, a chaining argument along the dyadic truncations gives the Hölder bound.
-/
import ArwInterface.SpatialPieces

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace ArwInterface

/-- The `k`-th dyadic point of level `n`, clamped to the unit interval. -/
private noncomputable def dpt (n k : ℕ) : I :=
  Set.projIcc 0 1 zero_le_one ((k : ℝ) / 2 ^ n)

/-- The dyadic point of level `n` just below `x`. -/
private noncomputable def dtr (n : ℕ) (x : I) : I :=
  dpt n ⌊(x : ℝ) * 2 ^ n⌋₊

private lemma coe_dpt {n k : ℕ} (hk : k ≤ 2 ^ n) : ((dpt n k : I) : ℝ) = k / 2 ^ n := by
  have h1 : (k : ℝ) / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hk
  rw [dpt, Set.coe_projIcc, min_eq_right h1, max_eq_right (by positivity)]

private lemma floor_le_pow (n : ℕ) (x : I) : ⌊(x : ℝ) * 2 ^ n⌋₊ ≤ 2 ^ n := by
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_of_le_one_left (by positivity) x.2.2

/-- The index of level `n + 1` is twice the index of level `n`, or one more. -/
private lemma floor_succ (n : ℕ) (x : I) :
    ⌊(x : ℝ) * 2 ^ (n + 1)⌋₊ = 2 * ⌊(x : ℝ) * 2 ^ n⌋₊ ∨
      ⌊(x : ℝ) * 2 ^ (n + 1)⌋₊ = 2 * ⌊(x : ℝ) * 2 ^ n⌋₊ + 1 := by
  have h0 : 0 ≤ (x : ℝ) * 2 ^ n := mul_nonneg x.2.1 (by positivity)
  have h0' : 0 ≤ (x : ℝ) * 2 ^ (n + 1) := mul_nonneg x.2.1 (by positivity)
  have hlow : (⌊(x : ℝ) * 2 ^ n⌋₊ : ℝ) ≤ x * 2 ^ n := Nat.floor_le h0
  have hhigh : (x : ℝ) * 2 ^ n < ⌊(x : ℝ) * 2 ^ n⌋₊ + 1 := Nat.lt_floor_add_one _
  have e : (x : ℝ) * 2 ^ (n + 1) = (x * 2 ^ n) * 2 := by ring
  have h1 : 2 * ⌊(x : ℝ) * 2 ^ n⌋₊ ≤ ⌊(x : ℝ) * 2 ^ (n + 1)⌋₊ := by
    apply Nat.le_floor
    rw [e]; push_cast; linarith
  have h2 : ⌊(x : ℝ) * 2 ^ (n + 1)⌋₊ < 2 * ⌊(x : ℝ) * 2 ^ n⌋₊ + 2 := by
    rw [Nat.floor_lt h0']
    rw [e]; push_cast; linarith
  omega

private lemma dpt_two_mul (n k : ℕ) : dpt (n + 1) (2 * k) = dpt n k := by
  have h : ((2 * k : ℕ) : ℝ) / 2 ^ (n + 1) = (k : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ, mul_comm ((2 : ℝ) ^ n) 2, mul_div_mul_left _ _ two_ne_zero]
  rw [dpt, dpt, h]

/-- One refinement step: the truncations of levels `n` and `n + 1` are equal or adjacent dyadic
points of level `n + 1`. -/
private lemma step_le {f : I → ℝ} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hf : ∀ n k, k < 2 ^ n → |f (dpt n (k + 1)) - f (dpt n k)| ≤ a n) (n : ℕ) (x : I) :
    |f (dtr (n + 1) x) - f (dtr n x)| ≤ a (n + 1) := by
  have hle := floor_le_pow (n + 1) x
  simp only [dtr]
  rw [← dpt_two_mul n ⌊(x : ℝ) * 2 ^ n⌋₊]
  rcases floor_succ n x with h | h
  · rw [h, sub_self, abs_zero]; exact ha _
  · rw [h] at hle ⊢; exact hf _ _ (by omega)

/-- Two points at distance at most `2^(-m)` have truncations of level `m` that are equal or
adjacent. -/
private lemma close_le {f : I → ℝ} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hf : ∀ n k, k < 2 ^ n → |f (dpt n (k + 1)) - f (dpt n k)| ≤ a n)
    {m : ℕ} {x y : I} (hxy : |(x : ℝ) - y| ≤ (1 / 2) ^ m) :
    |f (dtr m x) - f (dtr m y)| ≤ a m := by
  wlog h : (x : ℝ) ≤ y generalizing x y
  · rw [abs_sub_comm]
    exact this (x := y) (y := x) (by rwa [abs_sub_comm]) (not_le.1 h).le
  have hk : ⌊(x : ℝ) * 2 ^ m⌋₊ ≤ ⌊(y : ℝ) * 2 ^ m⌋₊ := Nat.floor_le_floor (by gcongr)
  have hl : ⌊(y : ℝ) * 2 ^ m⌋₊ < ⌊(x : ℝ) * 2 ^ m⌋₊ + 2 := by
    rw [Nat.floor_lt (mul_nonneg y.2.1 (by positivity))]
    have e : ((1 : ℝ) / 2) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
    have h1 : (y : ℝ) ≤ x + (1 / 2) ^ m := by have := (abs_le.1 hxy).1; linarith
    have h2 : (y : ℝ) * 2 ^ m ≤ x * 2 ^ m + 1 := by
      calc (y : ℝ) * 2 ^ m ≤ (x + (1 / 2) ^ m) * 2 ^ m := by gcongr
        _ = x * 2 ^ m + 1 := by rw [add_mul, e]
    have h3 := Nat.lt_floor_add_one ((x : ℝ) * 2 ^ m)
    push_cast
    linarith
  have hle := floor_le_pow m y
  simp only [dtr]
  rcases (by omega : ⌊(y : ℝ) * 2 ^ m⌋₊ = ⌊(x : ℝ) * 2 ^ m⌋₊ ∨
      ⌊(y : ℝ) * 2 ^ m⌋₊ = ⌊(x : ℝ) * 2 ^ m⌋₊ + 1) with e | e
  · rw [e, sub_self, abs_zero]; exact ha m
  · rw [e] at hle ⊢; rw [abs_sub_comm]; exact hf m _ (by omega)

/-- Telescoping along the levels, for increments bounded by a geometric sequence. -/
private lemma tele_le {f : I → ℝ} {c ρ : ℝ} (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hf : ∀ n k, k < 2 ^ n → |f (dpt n (k + 1)) - f (dpt n k)| ≤ c * (1 - ρ) * ρ ^ n)
    (x : I) (m : ℕ) : ∀ j, m ≤ j →
      |f (dtr j x) - f (dtr m x)| ≤ c * ρ ^ (m + 1) - c * ρ ^ (j + 1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hs : |f (dtr (j + 1) x) - f (dtr j x)| ≤ c * (1 - ρ) * ρ ^ (j + 1) :=
      step_le (a := fun n => c * (1 - ρ) * ρ ^ n)
        (fun n => mul_nonneg (mul_nonneg hc (sub_nonneg.2 hρ1)) (pow_nonneg hρ0 n)) hf j x
    have htri := abs_sub_le (f (dtr (j + 1) x)) (f (dtr j x)) (f (dtr m x))
    have e : c * (1 - ρ) * ρ ^ (j + 1) = c * ρ ^ (j + 1) - c * ρ ^ (j + 1 + 1) := by ring
    linarith

/-- The truncations of a point converge to it. -/
private lemma tendsto_dtr (x : I) :
    Filter.Tendsto (fun j => dtr j x) Filter.atTop (nhds x) := by
  rw [tendsto_subtype_rng]
  have hval : ∀ j : ℕ, ((dtr j x : I) : ℝ) = ⌊(x : ℝ) * 2 ^ j⌋₊ / 2 ^ j := fun j =>
    coe_dpt (floor_le_pow j x)
  have hlow : ∀ j : ℕ, (x : ℝ) - (1 / 2) ^ j ≤ ((dtr j x : I) : ℝ) := by
    intro j
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have e : ((1 : ℝ) / 2) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
    rw [hval, le_div_iff₀ h2, sub_mul, e]
    linarith [Nat.lt_floor_add_one ((x : ℝ) * 2 ^ j)]
  have hup : ∀ j : ℕ, ((dtr j x : I) : ℝ) ≤ x := by
    intro j
    rw [hval, div_le_iff₀ (by positivity)]
    exact Nat.floor_le (mul_nonneg x.2.1 (by positivity))
  have h1 : Filter.Tendsto (fun j : ℕ => (x : ℝ) - (1 / 2) ^ j) Filter.atTop (nhds x) := by
    have h0 : Filter.Tendsto (fun j : ℕ => ((1 : ℝ) / 2) ^ j) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hc : Filter.Tendsto (fun _ : ℕ => (x : ℝ)) Filter.atTop (nhds (x : ℝ)) :=
      tendsto_const_nhds
    have := hc.sub h0
    rwa [sub_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hlow hup

/-- Chaining: a continuous function whose dyadic increments of level `n` are at most
`c (1 - ρ) ρ^n` varies by at most `2 c ρ^m` between points at distance at most `2^(-m)`. -/
private lemma chain_le {f : I → ℝ} (hfc : Continuous f) {c ρ : ℝ} (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1)
    (hf : ∀ n k, k < 2 ^ n → |f (dpt n (k + 1)) - f (dpt n k)| ≤ c * (1 - ρ) * ρ ^ n)
    (m : ℕ) (x y : I) (hxy : |(x : ℝ) - y| ≤ (1 / 2) ^ m) :
    |f x - f y| ≤ 2 * c * ρ ^ m := by
  have hlim : ∀ z : I, |f z - f (dtr m z)| ≤ c * ρ ^ (m + 1) := by
    intro z
    have ht : Filter.Tendsto (fun j => f (dtr j z)) Filter.atTop (nhds (f z)) :=
      (hfc.tendsto z).comp (tendsto_dtr z)
    refine le_of_tendsto ((ht.sub_const (f (dtr m z))).abs) ?_
    filter_upwards [Filter.eventually_ge_atTop m] with j hj
    have h1 := tele_le hc hρ0 hρ1 hf z m j hj
    have h2 : 0 ≤ c * ρ ^ (j + 1) := mul_nonneg hc (pow_nonneg hρ0 _)
    linarith
  have hclose : |f (dtr m x) - f (dtr m y)| ≤ c * (1 - ρ) * ρ ^ m :=
    close_le (a := fun n => c * (1 - ρ) * ρ ^ n)
      (fun n => mul_nonneg (mul_nonneg hc (sub_nonneg.2 hρ1)) (pow_nonneg hρ0 n)) hf hxy
  have h1 := hlim x
  have h2 := hlim y
  have htri : |f x - f y|
      ≤ |f x - f (dtr m x)| + |f (dtr m x) - f (dtr m y)| + |f (dtr m y) - f y| := by
    have e : f x - f y = (f x - f (dtr m x)) + (f (dtr m x) - f (dtr m y))
        + (f (dtr m y) - f y) := by ring
    rw [e]; exact abs_add_three _ _ _
  rw [abs_sub_comm (f (dtr m y))] at htri
  have h3 : 0 ≤ c * ρ ^ m * (1 - ρ) :=
    mul_nonneg (mul_nonneg hc (pow_nonneg hρ0 m)) (sub_nonneg.2 hρ1)
  have e2 : 2 * c * ρ ^ m - (2 * (c * ρ ^ (m + 1)) + c * (1 - ρ) * ρ ^ m)
      = c * ρ ^ m * (1 - ρ) := by ring
  linarith

/-- The Hölder bound of exponent `γ` obtained from the chaining, with `ρ = 2^(-γ)`. -/
private lemma holder_le {f : I → ℝ} (hfc : Continuous f) {c γ ρ : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ)
    (hρ : ρ = (1 / 2) ^ γ)
    (hf : ∀ n k, k < 2 ^ n → |f (dpt n (k + 1)) - f (dpt n k)| ≤ c * (1 - ρ) * ρ ^ n)
    (x y : I) : |f x - f y| ≤ 2 * c / ρ * |(x : ℝ) - y| ^ γ := by
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by rw [hρ]; exact Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  rcases eq_or_lt_of_le (abs_nonneg ((x : ℝ) - y)) with hd | hd
  · have hxy : x = y := by
      apply Subtype.ext
      have h := hd.symm
      rw [abs_eq_zero, sub_eq_zero] at h
      exact h
    rw [hxy]
    simp only [sub_self, abs_zero]
    exact mul_nonneg (div_nonneg (by linarith) hρ0.le) (Real.rpow_nonneg le_rfl _)
  have hd1 : |(x : ℝ) - y| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one hd hd1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hch := chain_le hfc hc hρ0.le hρ1.le hf m x y hm2
  have hpow : ρ ^ (m + 1) < |(x : ℝ) - y| ^ γ := by
    rw [hρ, Real.rpow_pow_comm (by norm_num)]
    exact Real.rpow_lt_rpow (by positivity) hm1 hγ
  have hpow' : ρ ^ m * ρ ≤ |(x : ℝ) - y| ^ γ := by rw [← pow_succ]; exact hpow.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]
  calc |f x - f y| * ρ ≤ 2 * c * ρ ^ m * ρ := mul_le_mul_of_nonneg_right hch hρ0.le
    _ = 2 * c * (ρ ^ m * ρ) := by ring
    _ ≤ 2 * c * |(x : ℝ) - y| ^ γ := mul_le_mul_of_nonneg_left hpow' (by linarith)

/-- Markov's inequality for the `p`-th power of the absolute value. -/
private lemma markov_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {W : Ω → ℝ}
    (hW : Measurable W) {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    P {ω | a < |W ω|} ≤ (∫⁻ ω, ENNReal.ofReal (|W ω| ^ p) ∂P) / ENNReal.ofReal (a ^ p) := by
  have hsub : {ω | a < |W ω|} ⊆ {ω | ENNReal.ofReal (a ^ p) ≤ ENNReal.ofReal (|W ω| ^ p)} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ha.le (le_of_lt hω) hp.le)
  have habs : Measurable fun ω => |W ω| := by simpa only [Real.norm_eq_abs] using hW.norm
  refine (measure_mono hsub).trans (meas_ge_le_lintegral_div ?_ ?_ ENNReal.ofReal_ne_top)
  · exact (habs.pow_const p).ennreal_ofReal.aemeasurable
  · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ha p)).ne'

/-- Moment bounds of order `p > 2` for the increments, with exponent `p / 2`, give a bound in
probability on the `γ`-Hölder seminorm for every `γ < 1/2 - 1/p`, uniformly over all processes
with continuous paths that satisfy the moment bound. -/
theorem HolderTight_holds : HolderTight := by
  intro p γ C ε hp hγ hγp hC hε
  have hp0 : 0 < p := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 / 2) ^ γ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by rw [hρ]; exact Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * (1 / 2) ^ (p / 2) / ρ ^ p := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ, hρ]; positivity
  -- the ratio of the geometric series is below one because `γ < 1/2 - 1/p`
  have hθ1 : θ < 1 := by
    have hexp : 1 < p / 2 - γ * p := by
      have h1 : γ * p < (1 / 2 - 1 / p) * p := mul_lt_mul_of_pos_right hγp hp0
      rw [sub_mul, one_div_mul_cancel hp0.ne'] at h1
      linarith
    have h2 : ((1 : ℝ) / 2) ^ (p / 2 - γ * p) < (1 / 2) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hexp
    rw [Real.rpow_one] at h2
    have h3 : θ = 2 * (1 / 2) ^ (p / 2 - γ * p) := by
      rw [hθ, hρ, ← Real.rpow_mul (by norm_num), Real.rpow_sub (by norm_num), mul_div_assoc]
    rw [h3]; linarith
  have hD : 0 < ε * (1 - θ) := mul_pos hε (by linarith)
  have hX : 0 < C / (ε * (1 - θ)) + 1 := add_pos_of_nonneg_of_pos (div_nonneg hC hD.le) one_pos
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (C / (ε * (1 - θ)) + 1) ^ (1 / p) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; exact Real.rpow_pos_of_pos hX _
  have hAp : A ^ p = C / (ε * (1 - θ)) + 1 := by
    rw [hA, ← Real.rpow_mul hX.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hsmall : C / A ^ p * (1 - θ)⁻¹ ≤ ε := by
    rw [hAp, ← div_eq_mul_inv, div_div, div_le_iff₀ (mul_pos hX (by linarith))]
    have e : ε * ((C / (ε * (1 - θ)) + 1) * (1 - θ))
        = C / (ε * (1 - θ)) * (ε * (1 - θ)) + ε * (1 - θ) := by ring
    rw [e, div_mul_cancel₀ _ hD.ne']
    linarith
  have hρ1' : (1 : ℝ) - ρ ≠ 0 := (sub_pos.2 hρ1).ne'
  refine ⟨2 * (A / (1 - ρ)) / ρ,
    div_nonneg (mul_nonneg zero_le_two (div_nonneg hA0.le (by linarith))) hρ0.le, ?_⟩
  intro Ω _ P _ Z hZm hZc hZ
  -- outside the union of the events where a dyadic increment is large, the Hölder bound holds
  have hsub : {ω | ∃ x y : I, 2 * (A / (1 - ρ)) / ρ * |(x : ℝ) - y| ^ γ < |Z x ω - Z y ω|}
      ⊆ ⋃ n : ℕ, ⋃ k ∈ Finset.range (2 ^ n),
        {ω | A * ρ ^ n < |Z (dpt n (k + 1)) ω - Z (dpt n k) ω|} := by
    intro ω hω
    by_contra hB
    obtain ⟨x, y, hxy⟩ := hω
    have hf : ∀ n k, k < 2 ^ n →
        |Z (dpt n (k + 1)) ω - Z (dpt n k) ω| ≤ A / (1 - ρ) * (1 - ρ) * ρ ^ n := by
      intro n k hk
      rw [div_mul_cancel₀ _ hρ1']
      refine not_lt.1 fun h => hB ?_
      exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, h⟩⟩
    have : |Z x ω - Z y ω| ≤ 2 * (A / (1 - ρ)) / ρ * |(x : ℝ) - y| ^ γ :=
      holder_le (f := fun x => Z x ω) (hZc ω) (div_nonneg hA0.le (by linarith)) hγ hρ hf x y
    linarith
  -- Markov's inequality for one dyadic increment
  have hterm : ∀ n k, k < 2 ^ n →
      P {ω | A * ρ ^ n < |Z (dpt n (k + 1)) ω - Z (dpt n k) ω|}
        ≤ ENNReal.ofReal (C * ((1 / 2) ^ (p / 2)) ^ n / (A ^ p * (ρ ^ p) ^ n)) := by
    intro n k hk
    have hlen : |((dpt n (k + 1) : I) : ℝ) - dpt n k| = 1 / 2 ^ n := by
      rw [coe_dpt (show k + 1 ≤ 2 ^ n by omega), coe_dpt hk.le,
        show ((k + 1 : ℕ) : ℝ) / 2 ^ n - (k : ℝ) / 2 ^ n = 1 / 2 ^ n by push_cast; ring,
        abs_of_pos (by positivity)]
    have e1 : C * |((dpt n (k + 1) : I) : ℝ) - dpt n k| ^ (p / 2)
        = C * ((1 / 2) ^ (p / 2)) ^ n := by
      rw [hlen, ← one_div_pow, ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have e2 : (A * ρ ^ n) ^ p = A ^ p * (ρ ^ p) ^ n := by
      rw [Real.mul_rpow hA0.le (pow_nonneg hρ0.le n), ← Real.rpow_pow_comm hρ0.le]
    have hmeas : Measurable fun ω => Z (dpt n (k + 1)) ω - Z (dpt n k) ω :=
      (hZm _).sub (hZm _)
    refine (markov_le P hmeas hp0 (mul_pos hA0 (pow_pos hρ0 n))).trans ?_
    refine (ENNReal.div_le_div_right (hZ _ _) _).trans ?_
    rw [e1, e2, ← ENNReal.ofReal_div_of_pos
      (mul_pos (Real.rpow_pos_of_pos hA0 p) (pow_pos (Real.rpow_pos_of_pos hρ0 p) n))]
  -- the union bound over the `2^n` increments of level `n`
  have hlevel : ∀ n : ℕ, P (⋃ k ∈ Finset.range (2 ^ n),
      {ω | A * ρ ^ n < |Z (dpt n (k + 1)) ω - Z (dpt n k) ω|})
        ≤ ENNReal.ofReal (C / A ^ p * θ ^ n) := by
    intro n
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k hk => hterm n k (Finset.mem_range.1 hk)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hθ, div_pow, mul_pow]
    push_cast
    ring
  have hsum : Summable fun n : ℕ => C / A ^ p * θ ^ n :=
    (summable_geometric_of_lt_one hθ0 hθ1).mul_left _
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum hlevel).trans ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (div_nonneg hC (Real.rpow_nonneg hA0.le p)) (pow_nonneg hθ0 n)) hsum,
    tsum_mul_left, tsum_geometric_of_lt_one hθ0 hθ1]
  exact ENNReal.ofReal_le_ofReal hsmall

end ArwInterface
