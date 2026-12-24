/-
`r_h` is the root of `γ_h = 1`, and `∂_r γ_h → 1`.

The expected number of new visits is the series `∑ ν M^n f`. A positive vector which `M` shrinks
makes it finite, and one which `M` expands makes it infinite. Hence `r_h → s`, and near `s` the
series diverges exactly when `γ ≥ 1`; `γ` is continuous in `r` because its graph is compact. The
derivative follows from a left eigenvector of the matrix at `r_h`.
-/
import HighDimSeeded.Proofs.PerronZero
import HighDimSeeded.Proofs.PerronAsm

set_option autoImplicit false

open Filter Matrix MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped Topology ENNReal

namespace ArwHighDim.Seeded

/-! ## Nonnegative matrices -/

section Nonneg

variable {S : Type} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}

omit [DecidableEq S] in
lemma mulVec_mono_of_nonneg (hM : ∀ i j, 0 ≤ M i j) {u v : S → ℝ} (h : ∀ j, u j ≤ v j)
    (i : S) : (M *ᵥ u) i ≤ (M *ᵥ v) i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hM i j)

lemma pow_apply_nonneg_of_nonneg (hM : ∀ i j, 0 ≤ M i j) (n : ℕ) : ∀ i j, 0 ≤ (M ^ n) i j := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    intro i j
    rw [pow_succ, mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hM k j)

/-- A positive supersolution on the frontier states, with a nilpotent-like remaining block, makes
the series finite. -/
lemma tsum_lt_top_of_super (hM : ∀ i j, 0 ≤ M i j) {W U ν f : S → ℝ} {h : ℕ} (hh : 0 < h)
    {γ : ℝ} (hzero : ∀ t t', W t = 0 → W t' ≠ 0 → M t t' = 0) (hU0 : ∀ t, W t = 0 → U t = 0)
    (hU : ∀ t, W t ≠ 0 → 0 < U t) (hγ : γ < 1) (hMU : ∀ t, W t ≠ 0 → (M *ᵥ U) t ≤ γ * U t)
    (hZ : ∀ t, W t = 0 → (M ^ h *ᵥ (1 : S → ℝ)) t ≤ (1 / 2) ^ h) (hν : ∀ t, 0 ≤ ν t) :
    (∑' n : ℕ, ENNReal.ofReal (ν ⬝ᵥ (M ^ n) *ᵥ f)) < ⊤ := by
  set θ : ℝ := max (1 / 2) ((1 + γ) / 2) with hθ
  have hθ1 : θ < 1 := max_lt (by norm_num) (by linarith)
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hγθ : γ < θ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set y : S → ℝ := ∑ k ∈ Finset.range h, (2 : ℝ) ^ k • (M ^ k *ᵥ (1 : S → ℝ)) with hy
  have hone : ∀ (k : ℕ) (t : S), 0 ≤ (M ^ k *ᵥ (1 : S → ℝ)) t := fun k t =>
    Finset.sum_nonneg fun j _ => mul_nonneg (pow_apply_nonneg_of_nonneg hM k t j) zero_le_one
  have hy1 : ∀ t, 1 ≤ y t := by
    intro t
    simp only [hy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine le_trans ?_ (Finset.single_le_sum
      (fun k _ => mul_nonneg (pow_nonneg zero_le_two k) (hone k t)) (Finset.mem_range.2 hh))
    simp
  set z : S → ℝ := fun t => if W t = 0 then y t else 0 with hz
  have hz0 : ∀ t, 0 ≤ z t := fun t => by
    simp only [hz]
    split_ifs
    exacts [zero_le_one.trans (hy1 t), le_rfl]
  -- on the states of empty frontier `M` halves `z`
  have hMz : ∀ t, W t = 0 → (M *ᵥ z) t ≤ z t / 2 := by
    intro t ht
    have h1 : (M *ᵥ z) t = (M *ᵥ y) t := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : W j = 0
      · simp only [hz, ite_eq_left hj]
      · show M t j * z j = M t j * y j
        rw [hzero t j ht hj, zero_mul, zero_mul]
    have h2 : (2 : ℝ) • (M *ᵥ y) + (1 : S → ℝ) = y + (2 : ℝ) ^ h • (M ^ h *ᵥ (1 : S → ℝ)) := by
      have h3 : (2 : ℝ) • (M *ᵥ y)
          = ∑ k ∈ Finset.range h, (2 : ℝ) ^ (k + 1) • (M ^ (k + 1) *ᵥ (1 : S → ℝ)) := by
        rw [hy, mulVec_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mulVec_smul, smul_smul, mulVec_mulVec, ← pow_succ', ← pow_succ']
      have h4 := Finset.sum_range_succ' (fun k => (2 : ℝ) ^ k • (M ^ k *ᵥ (1 : S → ℝ))) h
      rw [Finset.sum_range_succ, pow_zero, pow_zero, one_smul, one_mulVec] at h4
      rw [h3, ← h4]
    have h5 := congrFun h2 t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at h5
    have h6 : (2 : ℝ) ^ h * (M ^ h *ᵥ (1 : S → ℝ)) t ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (hZ t ht) (pow_nonneg zero_le_two h)).trans_eq ?_
      rw [← mul_pow]
      norm_num
    rw [h1, show z t = y t from ite_eq_left ht]
    linarith
  -- a small multiple of `z` keeps the supersolution on the other states
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ t, W t ≠ 0 → c * (M *ᵥ z) t ≤ (θ - γ) * U t := by
    refine eventually_all.2 fun t => ?_
    by_cases ht : W t = 0
    · exact Eventually.of_forall fun c hc => absurd ht hc
    have h1 : Tendsto (fun c : ℝ => c * (M *ᵥ z) t) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_mul_const ((M *ᵥ z) t)).tendsto (0 : ℝ)
      simpa using this.mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually_le_const (mul_pos (sub_pos.2 hγθ) (hU t ht))] with c hc _
    exact hc
  obtain ⟨c, hc, hc0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hc0' : (0 : ℝ) < c := hc0
  set u : S → ℝ := U + c • z with hu
  have hU0' : ∀ t, 0 ≤ U t := fun t => by
    by_cases ht : W t = 0
    exacts [(hU0 t ht).ge, (hU t ht).le]
  have hupos : ∀ t, 0 < u t := by
    intro t
    simp only [hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ht : W t = 0
    · rw [hU0 t ht, zero_add, show z t = y t from ite_eq_left ht]
      exact mul_pos hc0' (zero_lt_one.trans_le (hy1 t))
    · exact add_pos_of_pos_of_nonneg (hU t ht) (mul_nonneg hc0'.le (hz0 t))
  have hMu : ∀ t, (M *ᵥ u) t ≤ θ * u t := by
    intro t
    simp only [hu, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ht : W t = 0
    · have h1 : (M *ᵥ U) t = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        show M t j * U j = 0
        by_cases hj : W j = 0
        · rw [hU0 j hj, mul_zero]
        · rw [hzero t j ht hj, zero_mul]
      have h2 := mul_le_mul_of_nonneg_left (hMz t ht) hc0'.le
      have h3 : (1 / 2) * (c * z t) ≤ θ * (c * z t) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hc0'.le (hz0 t))
      rw [h1, hU0 t ht, zero_add, zero_add]
      linarith
    · have h1 := hMU t ht
      have h2 := hc t ht
      have h3 : 0 ≤ θ * (c * z t) := mul_nonneg hθ0.le (mul_nonneg hc0'.le (hz0 t))
      linarith
  have hpow : ∀ (n : ℕ) (t : S), (M ^ n *ᵥ u) t ≤ θ ^ n * u t := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [pow_succ, ← mulVec_mulVec]
      refine (mulVec_mono_of_nonneg (pow_apply_nonneg_of_nonneg hM n)
        (v := θ • u) (fun j => hMu j) t).trans ?_
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih t) hθ0.le
  set K : ℝ := ∑ t, |f t| / u t with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun t _ => div_nonneg (abs_nonneg _) (hupos t).le
  have hf : ∀ t, f t ≤ (K • u) t := by
    intro t
    have h1 : |f t| / u t ≤ K :=
      Finset.single_le_sum (f := fun t => |f t| / u t)
        (fun t _ => div_nonneg (abs_nonneg _) (hupos t).le) (Finset.mem_univ t)
    rw [div_le_iff₀ (hupos t)] at h1
    exact (le_abs_self _).trans h1
  clear_value K
  have hterm : ∀ n : ℕ, ν ⬝ᵥ (M ^ n) *ᵥ f ≤ K * (ν ⬝ᵥ u) * θ ^ n := by
    intro n
    have h1 : ∀ t, (M ^ n *ᵥ f) t ≤ K * θ ^ n * u t := by
      intro t
      refine (mulVec_mono_of_nonneg (pow_apply_nonneg_of_nonneg hM n) hf t).trans ?_
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpow n t) hK0
    refine (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h1 t) (hν t)).trans_eq ?_
    unfold dotProduct
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hC : 0 ≤ K * (ν ⬝ᵥ u) :=
    mul_nonneg hK0 (Finset.sum_nonneg fun t _ => mul_nonneg (hν t) (hupos t).le)
  refine (ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hterm n)).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (pow_nonneg hθ0.le n))
    ((summable_geometric_of_lt_one hθ0.le hθ1).mul_left _)]
  exact ENNReal.ofReal_lt_top

/-- A subsolution which the `h`-th power of `M` puts below `f` makes the series infinite. -/
lemma tsum_eq_top_of_sub (hM : ∀ i j, 0 ≤ M i j) {U ν f : S → ℝ} {h : ℕ} {γ c : ℝ}
    (hγ : 1 ≤ γ) (hc : 0 < c) (hMU : ∀ t, γ * U t ≤ (M *ᵥ U) t) (hU : ∀ t, 0 ≤ U t)
    (hf : ∀ t, c * U t ≤ (M ^ h *ᵥ f) t) (hν : ∀ t, 0 ≤ ν t) (hνU : 0 < ν ⬝ᵥ U) :
    (∑' n : ℕ, ENNReal.ofReal (ν ⬝ᵥ (M ^ n) *ᵥ f)) = ⊤ := by
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have hpow : ∀ (n : ℕ) (t : S), γ ^ n * U t ≤ (M ^ n *ᵥ U) t := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [pow_succ M, ← mulVec_mulVec]
      refine le_trans ?_ (mulVec_mono_of_nonneg (pow_apply_nonneg_of_nonneg hM n)
        (u := γ • U) (fun j => hMU j) t)
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih t) hγ0
  have hterm : ∀ n : ℕ, c * (ν ⬝ᵥ U) ≤ ν ⬝ᵥ (M ^ (n + h)) *ᵥ f := by
    intro n
    have h1 : ∀ t, c * U t ≤ (M ^ (n + h) *ᵥ f) t := by
      intro t
      rw [pow_add, ← mulVec_mulVec]
      refine le_trans ?_ (mulVec_mono_of_nonneg (pow_apply_nonneg_of_nonneg hM n)
        (u := c • U) (fun j => hf j) t)
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hpow n t)) hc.le
      exact le_mul_of_one_le_left (hU t) (one_le_pow₀ hγ)
    refine le_trans ?_ (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h1 t) (hν t))
    unfold dotProduct
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun t _ => by ring).le
  refine top_le_iff.1 ?_
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective h)
    fun n => ENNReal.ofReal (ν ⬝ᵥ (M ^ n) *ᵥ f))
  refine le_trans ?_ (ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hterm n))
  rw [ENNReal.tsum_const_eq_top_of_ne_zero
    (ENNReal.ofReal_pos.2 (mul_pos hc hνU)).ne']

end Nonneg

/-! ## The model -/

lemma initAt_nonneg {lam r : ℝ} {h d : ℕ} (hlam : 0 < lam) (hd : 2 ^ (h + 1) ≤ d)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (t : State h) : 0 ≤ initAt lam h false r 1 (tauOf d) t :=
  initAt_seed_nonneg hlam hd hr false t

theorem RhRootStmt_holds : RhRootStmt := by
  classical
  intro hP hT hR lam hlam h hh
  have hh0 : 0 < h := by omega
  set s := sOf lam with hs
  have hs0 : 0 < s := by rw [hs]; unfold sOf; positivity
  have hs1 : s < 1 := by
    rw [hs]
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  have hus : ∀ r : ℝ, (1 : ℝ) * (uOf lam + r) = 1 - s + r := by
    intro r
    unfold uOf
    rw [← hs]
    ring
  set W : State h → ℝ := stateWidth with hW
  set f : State h → ℝ := stateFirst with hf
  set M : ℝ → ℝ → Matrix (State h) (State h) ℝ := fun r τ => matAt lam h r 1 τ with hM
  set N : ℝ → ℝ → State h → ℝ := fun r τ => initAt lam h false r 1 τ with hN
  have hW0 : ∀ t, 0 ≤ W t := stateWidth_nonneg
  have hWpos : ∀ t, W t ≠ 0 → 0 < W t := fun t ht => lt_of_le_of_ne (hW0 t) (Ne.symm ht)
  have hf0 : ∀ t, 0 ≤ f t := by
    intro t
    simp only [hf]
    unfold stateFirst
    split_ifs <;> norm_num
  -- the identities at `τ = 0`
  have hrank : ∀ r : ℝ, M r 0 ^ h = vecMulVec W (N r 0) ∧ M r 0 *ᵥ W = (1 - s + r) • W ∧
      N r 0 ⬝ᵥ W = (1 - s + r) ^ h ∧ N r 0 ⬝ᵥ f = 1 := by
    intro r
    obtain ⟨h1, h2, h3, -, h5⟩ := hR lam hlam h (by omega) r 1
    rw [hus] at h2 h3
    exact ⟨h1, h2, h3, h5⟩
  have hfix : ∀ r, M r 0 ^ h *ᵥ f = W := by
    intro r
    rw [(hrank r).1, vecMulVec_mulVec, (hrank r).2.2.2, op_smul_eq_smul, one_smul]
  have hzero : ∀ r τ t t', W t = 0 → W t' ≠ 0 → M r τ t t' = 0 := fun r τ =>
    (PerronZeroStmt_holds lam hlam h hh).2 r τ
  have hnn : ∀ d : ℕ, 2 ^ (h + 1) ≤ d → ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t t', 0 ≤ M r (tauOf d) t t' :=
    (PerronZeroStmt_holds lam hlam h hh).1
  -- continuity in `(r, τ)`
  have hMc1 : ∀ t t', ContDiff ℝ 1 fun x : ℝ × ℝ => M x.1 x.2 t t' := fun t t' =>
    contDiff_ev_first_third (stateMat lam h t t') 1
  have hNc1 : ∀ t, ContDiff ℝ 1 fun x : ℝ × ℝ => N x.1 x.2 t := fun t =>
    contDiff_ev_first_third (stateInit lam h false t) 1
  have hMc : Continuous fun x : ℝ × ℝ => M x.1 x.2 :=
    continuous_matrix fun t t' => (hMc1 t t').continuous
  have hNc : Continuous fun x : ℝ × ℝ => N x.1 x.2 := continuous_pi fun t => (hNc1 t).continuous
  have hsw : Continuous fun z : ℝ × ℝ => (z.2, z.1) := continuous_snd.prodMk continuous_fst
  have hMhv : ∀ (v : State h → ℝ) (t : State h),
      Continuous fun z : ℝ × ℝ => (M z.2 z.1 ^ h *ᵥ v) t := fun v t =>
    (continuous_apply t).comp
      (((hMc.comp hsw).pow h).matrix_mulVec continuous_const)
  have hMv : ∀ (v : State h → ℝ) (t : State h),
      Continuous fun z : ℝ × ℝ => (M z.2 z.1 *ᵥ v) t := fun v t =>
    (continuous_apply t).comp ((hMc.comp hsw).matrix_mulVec continuous_const)
  have hNv : ∀ v : State h → ℝ, Continuous fun z : ℝ × ℝ => N z.2 z.1 ⬝ᵥ v := fun v =>
    (hNc.comp hsw).dotProduct continuous_const
  -- the block of the zeros of `W`, uniformly in `r`
  have hZ : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t, W t = 0 →
      (M r τ ^ h *ᵥ (1 : State h → ℝ)) t ≤ (1 / 2) ^ h := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r _ => ?_
    refine eventually_all.2 fun t => ?_
    by_cases ht : W t = 0
    · have h0 : (M r 0 ^ h *ᵥ (1 : State h → ℝ)) t = 0 := by
        rw [(hrank r).1, vecMulVec_mulVec, Pi.smul_apply, ht]
        simp
      have h1 := ((hMhv 1 t).tendsto (0, r)).eventually_le_const (u := (1 / 2) ^ h) (by
        show (M r 0 ^ h *ᵥ (1 : State h → ℝ)) t < (1 / 2) ^ h
        rw [h0]; positivity)
      exact h1.mono fun z hz _ => hz
    · exact Eventually.of_forall fun z h0 => absurd h0 ht
  have hlarge : ∀ᶠ d : ℕ in atTop, 2 ^ (h + 1) ≤ d := eventually_ge_atTop _
  have hZd := tendsto_tauOf.eventually hZ
  -- the series
  have hmean : ∀ d : ℕ, 2 ^ (h + 1) ≤ d → ∀ r ∈ Set.Icc (0 : ℝ) 1,
      newMean d lam h r 1 = ∑' n : ℕ, ENNReal.ofReal (N r (tauOf d) ⬝ᵥ (M r (tauOf d) ^ n) *ᵥ f) :=
    fun d hd r hr => (hT lam hlam h (by omega) d hd r hr 1 ⟨zero_le_one, le_rfl⟩ false).1
  -- finite below `s`
  have hbelow : ∀ δ : ℝ, 0 < δ → ∀ᶠ d : ℕ in atTop, ∀ r ∈ Set.Icc (0 : ℝ) 1, r ≤ s - δ →
      newMean d lam h r 1 < ⊤ := by
    intro δ hδ
    have hcpt : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ r ∈ Set.Icc (0 : ℝ) (s - δ), ∀ t, W t ≠ 0 →
        (M r τ *ᵥ W) t ≤ (1 - δ / 2) * W t := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
      refine eventually_all.2 fun t => ?_
      by_cases ht : W t = 0
      · exact Eventually.of_forall fun z h0 => absurd ht h0
      have h1 : Continuous fun z : ℝ × ℝ => (M z.2 z.1 *ᵥ W) t - (1 - δ / 2) * W t :=
        (hMv W t).sub continuous_const
      have h2 := (h1.tendsto (0, r)).eventually_le_const (u := 0) (by
        show (M r 0 *ᵥ W) t - (1 - δ / 2) * W t < 0
        rw [(hrank r).2.1, Pi.smul_apply, smul_eq_mul, sub_neg]
        exact mul_lt_mul_of_pos_right (by linarith [hr.2]) (hWpos t ht))
      exact h2.mono fun z hz _ => sub_nonpos.1 hz
    filter_upwards [tendsto_tauOf.eventually hcpt, hZd, hlarge] with d h1 h2 hd r hr hrs
    rw [hmean d hd r hr]
    exact tsum_lt_top_of_super (hnn d hd r hr) (W := W) (U := W) (γ := 1 - δ / 2) hh0
      (hzero r _) (fun t ht => ht) (fun t ht => hWpos t ht) (by linarith)
      (h1 r ⟨hr.1, hrs⟩) (h2 r hr) (initAt_nonneg hlam hd hr)
  -- infinite above `s`
  have habove : ∀ δ : ℝ, 0 < δ → s + δ ≤ 1 → ∀ᶠ d : ℕ in atTop, newMean d lam h (s + δ) 1 = ⊤ := by
    intro δ hδ hδ1
    set r : ℝ := s + δ with hr
    have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hδ1⟩
    have hsec : Continuous fun τ : ℝ => (τ, r) := continuous_id.prodMk continuous_const
    have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ t, W t ≠ 0 →
        (1 + δ / 2) * W t ≤ (M r τ *ᵥ W) t ∧ 1 / 2 * W t ≤ (M r τ ^ h *ᵥ f) t := by
      refine eventually_all.2 fun t => ?_
      by_cases ht : W t = 0
      · exact Eventually.of_forall fun z h0 => absurd ht h0
      have ha := (((hMv W t).comp hsec).tendsto (0 : ℝ)).eventually_const_le
        (u := (1 + δ / 2) * W t) (by
          show (1 + δ / 2) * W t < (M r 0 *ᵥ W) t
          rw [(hrank r).2.1, Pi.smul_apply, smul_eq_mul]
          exact mul_lt_mul_of_pos_right (by rw [hr]; linarith) (hWpos t ht))
      have hb := (((hMhv f t).comp hsec).tendsto (0 : ℝ)).eventually_const_le
        (u := 1 / 2 * W t) (by
          show 1 / 2 * W t < (M r 0 ^ h *ᵥ f) t
          rw [hfix]
          linarith [hWpos t ht])
      filter_upwards [ha, hb] with τ x y _
      exact ⟨x, y⟩
    have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), 1 / 2 < N r τ ⬝ᵥ W := by
      refine (((hNv W).comp hsec).tendsto (0 : ℝ)).eventually_const_lt ?_
      show 1 / 2 < N r 0 ⬝ᵥ W
      rw [(hrank r).2.2.1]
      exact lt_of_lt_of_le (by norm_num) (one_le_pow₀ (by rw [hr]; linarith))
    filter_upwards [tendsto_tauOf.eventually h1, tendsto_tauOf.eventually h2, hlarge]
      with d h1 h2 hd
    rw [hmean d hd r hrI]
    have hMnn := hnn d hd r hrI
    refine tsum_eq_top_of_sub hMnn (U := W) (γ := 1 + δ / 2) (c := 1 / 2) (h := h)
      (by linarith) (by norm_num) (fun t => ?_) hW0 (fun t => ?_) (initAt_nonneg hlam hd hrI)
      (lt_trans (by norm_num) h2)
    · by_cases ht : W t = 0
      · rw [ht, mul_zero]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hMnn t j) (hW0 j)
      · exact (h1 t ht).1
    · by_cases ht : W t = 0
      · rw [ht, mul_zero]
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (pow_apply_nonneg_of_nonneg hMnn h t j) (hf0 j)
      · exact (h1 t ht).2
  -- `r_h → s`
  have hnear : ∀ δ : ℝ, 0 < δ → s + δ ≤ 1 → ∀ᶠ d : ℕ in atTop,
      (∃ a ∈ {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ newMean d lam h r 1 = ⊤}, a ≤ s + δ) ∧
        s - δ ≤ rh d lam h ∧ rh d lam h ≤ s + δ := by
    intro δ hδ hδ1
    filter_upwards [habove δ hδ hδ1, hbelow δ hδ] with d h1 h2
    have hmem : s + δ ∈ {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ newMean d lam h r 1 = ⊤} :=
      ⟨⟨by linarith, hδ1⟩, h1⟩
    refine ⟨⟨_, hmem, le_rfl⟩, ?_, ?_⟩
    · refine le_csInf ⟨_, hmem⟩ fun a ha => ?_
      by_contra hcon
      exact (h2 a ha.1 (not_le.1 hcon).le).ne ha.2
    · exact csInf_le ⟨0, fun a ha => ha.1.1⟩ hmem
  have hrh : Tendsto (fun d => rh d lam h) atTop (𝓝 s) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set δ : ℝ := min (ε / 2) (1 - s) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : s + δ ≤ 1 := by
      have := min_le_right (ε / 2) (1 - s)
      linarith
    filter_upwards [hnear δ hδ0 hδ1] with d hd
    have h1 : δ ≤ ε / 2 := min_le_left _ _
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hd.2.1], by linarith [hd.2.2]⟩
  -- the eigenvalue
  obtain ⟨ρ₀, d₀, hρ0, γ, V, hdata, huniq, hconv⟩ := hP lam hlam h hh
  set ρ : ℝ := min ρ₀ (min s (1 - s)) with hρ
  have hρpos : 0 < ρ := lt_min hρ0 (lt_min hs0 (by linarith))
  have hρρ : ρ ≤ ρ₀ := min_le_left _ _
  have hρs : ρ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 - s := (min_le_right _ _).trans (min_le_right _ _)
  set J : Set ℝ := Set.Icc (s - ρ) (s + ρ) with hJ
  have hJI : ∀ r ∈ J, r ∈ Set.Icc (0 : ℝ) 1 := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hJρ : ∀ r ∈ J, |r - s| ≤ ρ₀ := fun r hr =>
    (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩).trans hρρ
  -- facts of the frontier states near the base point
  have hbox : ∀ d, d₀ ≤ d → ∀ r ∈ J, (∀ t, W t = 0 → V d r t = 0) ∧
      (∀ t, W t ≠ 0 → 0 < V d r t) ∧ (∀ t, 0 ≤ V d r t) ∧ M r (tauOf d) *ᵥ V d r = γ d r • V d r := by
    intro d hd r hr
    have hD := hdata d hd r (hJρ r hr)
    have hb : ∀ t, W t / 2 ≤ V d r t ∧ V d r t ≤ 2 * W t := hD.2.2.1
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t => ?_, hD.2.1⟩
    · have := hb t
      rw [ht] at this
      linarith [this.1, this.2]
    · linarith [(hb t).1, hWpos t ht]
    · linarith [(hb t).1, hW0 t]
  have hsub : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ r ∈ J, (∀ t, W t ≠ 0 → W t / 2 ≤ (M r τ ^ h *ᵥ f) t) ∧
      (1 - ρ) ^ h / 2 < N r τ ⬝ᵥ W := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    refine Eventually.and (eventually_all.2 fun t => ?_) ?_
    · by_cases ht : W t = 0
      · exact Eventually.of_forall fun z h0 => absurd ht h0
      have ha := ((hMhv f t).tendsto (0, r)).eventually_const_le (u := W t / 2) (by
        show W t / 2 < (M r 0 ^ h *ᵥ f) t
        rw [hfix]
        linarith [hWpos t ht])
      exact ha.mono fun z hz _ => hz
    · refine ((hNv W).tendsto (0, r)).eventually_const_lt ?_
      show (1 - ρ) ^ h / 2 < N r 0 ⬝ᵥ W
      have h1 : 0 < 1 - ρ := by linarith
      have h2 : (1 - ρ) ^ h ≤ (1 - s + r) ^ h := pow_le_pow_left₀ h1.le (by linarith [hr.1]) _
      have h3 := pow_pos h1 h
      rw [(hrank r).2.2.1]
      linarith
  have hsubd := tendsto_tauOf.eventually hsub
  -- the series diverges exactly when `γ ≥ 1`
  have hiff : ∀ᶠ d : ℕ in atTop, ∀ r ∈ J, newMean d lam h r 1 = ⊤ ↔ 1 ≤ γ d r := by
    filter_upwards [hsubd, hZd, hlarge, eventually_ge_atTop d₀] with d h1 h2 hd hd0 r hr
    have hrI := hJI r hr
    obtain ⟨hV0, hVpos, hVnn, heig⟩ := hbox d hd0 r hr
    have hD := hdata d hd0 r (hJρ r hr)
    rw [hmean d hd r hrI]
    have hMnn := hnn d hd r hrI
    constructor
    · intro htop
      by_contra hcon
      refine (tsum_lt_top_of_super (hnn d hd r hrI) (W := W) (U := V d r) (γ := γ d r) hh0
        (hzero r _) hV0 hVpos (not_le.1 hcon) (fun t _ => ?_) (h2 r hrI)
        (initAt_nonneg hlam hd hrI)).ne htop
      rw [heig, Pi.smul_apply, smul_eq_mul]
    · intro hγ
      refine tsum_eq_top_of_sub hMnn (U := V d r) (γ := γ d r) (c := 1 / 4) (h := h) hγ
        (by norm_num) (fun t => ?_) hVnn (fun t => ?_) (initAt_nonneg hlam hd hrI) ?_
      · rw [heig, Pi.smul_apply, smul_eq_mul]
      · by_cases ht : W t = 0
        · rw [hV0 t ht, mul_zero]
          exact Finset.sum_nonneg fun j _ =>
            mul_nonneg (pow_apply_nonneg_of_nonneg hMnn h t j) (hf0 j)
        · have hb : V d r t ≤ 2 * W t := (hD.2.2.1 t).2
          linarith [(h1 r hr).1 t ht]
      · have h3 : N r (tauOf d) ⬝ᵥ W / 2 ≤ N r (tauOf d) ⬝ᵥ V d r := by
          unfold dotProduct
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun t _ => ?_
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (hD.2.2.1 t).1 (initAt_nonneg hlam hd hrI t)
        have h4 := (h1 r hr).2
        have h5 : 0 < (1 - ρ) ^ h := pow_pos (by linarith) _
        linarith
  -- `γ` is continuous in `r`, since its graph is compact
  have hcont : ∀ d, d₀ ≤ d → ContinuousOn (γ d) J := by
    intro d hd
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    set K : Set (ℝ × ℝ × (State h → ℝ)) :=
      (J ×ˢ (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.univ.pi fun t => Set.Icc (W t / 2) (2 * W t))) ∩
        ({x | x.2.1 ∈ C} ∩ {x | M x.1 (tauOf d) *ᵥ x.2.2 = x.2.1 • x.2.2} ∩
          {x | ∀ i, i ≤ 2 * h → x.2.1 ^ i ∈ Set.Icc (1 / 2 : ℝ) 2}) with hK
    have hKc : IsCompact K := by
      refine (isCompact_Icc.prod (isCompact_Icc.prod
        (isCompact_univ_pi fun _ => isCompact_Icc))).inter_right ?_
      have hg : Continuous fun x : ℝ × ℝ × (State h → ℝ) => x.2.1 :=
        continuous_fst.comp continuous_snd
      refine ((hC.preimage hg).inter (isClosed_eq ?_ ?_)).inter ?_
      · exact (hMc.comp (continuous_fst.prodMk continuous_const)).matrix_mulVec
          (continuous_snd.comp continuous_snd)
      · exact hg.smul (continuous_snd.comp continuous_snd)
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_Icc.preimage (hg.pow i)
    refine ⟨Prod.fst '' K, (hKc.image continuous_fst).isClosed, ?_⟩
    ext r
    constructor
    · rintro ⟨hrC, hrJ⟩
      have hD := hdata d hd r (hJρ r hrJ)
      have h1 := hD.2.2.2 1 (by omega)
      rw [pow_one] at h1
      exact ⟨⟨(r, γ d r, V d r), ⟨⟨hrJ, h1, fun t _ => hD.2.2.1 t⟩, ⟨hrC, hD.2.1⟩,
        hD.2.2.2⟩, rfl⟩, hrJ⟩
    · rintro ⟨⟨x, ⟨⟨hxJ, hx1, hxV⟩, ⟨hxC, hxeig⟩, hxp⟩, rfl⟩, hrJ⟩
      have hD : PerronData lam h d x.1 x.2.1 x.2.2 :=
        ⟨lt_of_lt_of_le (by norm_num) hx1.1, hxeig, fun t => hxV t (Set.mem_univ t), hxp⟩
      have h1 := huniq d hd x.1 (hJρ _ hxJ) _ _ hD
      refine ⟨?_, hrJ⟩
      show γ d x.1 ∈ C
      rw [← h1]
      exact hxC
  -- `γ = 1` at `r_h`
  have hone : ∀ᶠ d : ℕ in atTop, d₀ ≤ d ∧ rh d lam h ∈ J ∧ γ d (rh d lam h) = 1 := by
    have hδ0 : 0 < ρ / 2 := by linarith
    filter_upwards [hnear (ρ / 2) hδ0 (by linarith), hiff, eventually_ge_atTop d₀] with d h1 h2 hd
    obtain ⟨⟨a0, ha0, -⟩, hlo, hhi⟩ := h1
    set A : Set ℝ := {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ newMean d lam h r 1 = ⊤} with hA
    set x : ℝ := rh d lam h with hx
    have hxA : x = sInf A := rfl
    have hAbdd : BddBelow A := ⟨0, fun a ha => ha.1.1⟩
    have hxJ : x ∈ J := ⟨by linarith, by linarith⟩
    have hxint : J ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
    have hc : ContinuousAt (γ d) x := (hcont d hd).continuousAt hxint
    refine ⟨hd, hxJ, le_antisymm ?_ ?_⟩
    · have hev : ∀ᶠ r in 𝓝[<] x, γ d r ≤ 1 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hxint, self_mem_nhdsWithin] with r hrJ hrx
        by_contra hcon
        have hrA : r ∈ A := ⟨hJI r hrJ, (h2 r hrJ).2 (not_le.1 hcon).le⟩
        have := csInf_le hAbdd hrA
        rw [← hxA] at this
        exact absurd hrx (not_lt.2 this)
      exact le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hev
    · by_contra hcon
      have hev : ∀ᶠ r in 𝓝 x, γ d r < 1 ∧ r ∈ J :=
        (hc.tendsto.eventually_lt_const (not_le.1 hcon)).and hxint
      obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
      obtain ⟨a, haA, ha⟩ := exists_lt_of_csInf_lt (s := A) ⟨a0, ha0⟩
        (b := x + η) (by rw [← hxA]; linarith)
      have hxa : x ≤ a := by rw [hxA]; exact csInf_le hAbdd haA
      have hdist : dist a x < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxa)]
        linarith
      obtain ⟨hlt, haJ⟩ := hball hdist
      exact absurd ((h2 a haJ).1 haA.2) (not_le.2 hlt)
  refine ⟨hrh, ?_, ?_⟩
  · filter_upwards [hone] with d hd g U hD
    rw [huniq d hd.1 _ (hJρ _ hd.2.1) g U hD, hd.2.2]
  -- the derivative
  intro ε g U hε hgU
  set r₁ : ℕ → ℝ := fun d => rh d lam h with hr₁
  set r₂ : ℕ → ℝ := fun d => rh d lam h + ε d with hr₂
  have h2s : Tendsto r₂ atTop (𝓝 s) := by simpa using hrh.add hε
  have hx1 : Tendsto (fun d => (r₁ d, tauOf d)) atTop (𝓝 (s, (0 : ℝ))) :=
    hrh.prodMk_nhds tendsto_tauOf
  have hx2 : Tendsto (fun d => (r₂ d, tauOf d)) atTop (𝓝 (s, (0 : ℝ))) :=
    h2s.prodMk_nhds tendsto_tauOf
  set ν : State h → ℝ := N s 0 with hν
  have h1s : 1 - s + s = 1 := by ring
  have hνW : ν ⬝ᵥ W = 1 := by rw [hν, (hrank s).2.2.1, h1s, one_pow]
  -- left eigenvectors at `r_h`
  set e : ℕ → ℝ := fun d => ∑ t, ∑ t', |(M (r₁ d) (tauOf d) ^ h) t t' - W t * ν t'| with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 : ∀ t t', Tendsto (fun d => |(M (r₁ d) (tauOf d) ^ h) t t' - W t * ν t'|) atTop
        (𝓝 0) := by
      intro t t'
      have h2 : Continuous fun x : ℝ × ℝ => |(M x.1 x.2 ^ h) t t' - W t * ν t'| :=
        ((((hMc.pow h).matrix_elem t t').sub continuous_const).abs)
      have h3 := (h2.tendsto (s, 0)).comp hx1
      have h4 : (M s 0 ^ h) t t' - W t * ν t' = 0 := by
        rw [(hrank s).1, vecMulVec_apply, ← hν, sub_self]
      simp only [h4, abs_zero] at h3
      exact h3
    have h5 := tendsto_finsetSum (Finset.univ : Finset (State h)) fun t _ =>
      tendsto_finsetSum (Finset.univ : Finset (State h)) fun t' _ => h1 t t'
    simpa only [Finset.sum_const_zero] using h5
  have hvm : ∀ (d : ℕ) (l : State h → ℝ),
      ‖l ᵥ* (M (r₁ d) (tauOf d) ^ h) - (l ⬝ᵥ W) • ν‖ ≤ e d * ‖l‖ := by
    intro d l
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (norm_nonneg _))).2 fun t' => ?_
    have h1 : (l ᵥ* (M (r₁ d) (tauOf d) ^ h) - (l ⬝ᵥ W) • ν) t'
        = ∑ t, l t * ((M (r₁ d) (tauOf d) ^ h) t t' - W t * ν t') := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h1, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [norm_mul, Real.norm_eq_abs (_ - _), mul_comm]
    exact mul_le_mul (Finset.single_le_sum (f := fun j => |(M (r₁ d) (tauOf d) ^ h) t j - W t * ν j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ t'))
      (norm_le_pi_norm l t) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  set P : ℕ → (State h → ℝ) → Prop := fun d k =>
    k ᵥ* M (r₁ d) (tauOf d) = k ∧ k ⬝ᵥ W = 1 with hPd
  set k : ℕ → State h → ℝ := fun d => if hx : ∃ k, P d k then hx.choose else 0 with hk
  have hex : ∀ᶠ d in atTop, P d (k d) := by
    filter_upwards [hone, he0.eventually_lt_const zero_lt_one] with d hd hed
    have hex : ∃ k, P d k := by
      obtain ⟨-, hVpos, -, heig⟩ := hbox d hd.1 (r₁ d) hd.2.1
      rw [show γ d (r₁ d) = 1 from hd.2.2, one_smul] at heig
      have hV0 : V d (r₁ d) ≠ 0 := by
        intro h0
        obtain ⟨t, ht⟩ : ∃ t, W t ≠ 0 := by
          by_contra hcon
          push Not at hcon
          rw [show W = 0 from funext hcon, dotProduct_zero] at hνW
          exact zero_ne_one hνW
        exact (hVpos t ht).ne' (congrFun h0 t)
      have hdet : (M (r₁ d) (tauOf d) - 1).det = 0 :=
        exists_mulVec_eq_zero_iff.1 ⟨_, hV0, by rw [sub_mulVec, one_mulVec, heig, sub_self]⟩
      obtain ⟨l, hl0, hl⟩ := exists_vecMul_eq_zero_iff.2 hdet
      rw [vecMul_sub, vecMul_one, sub_eq_zero] at hl
      have hlh : ∀ n : ℕ, l ᵥ* (M (r₁ d) (tauOf d) ^ n) = l := by
        intro n
        induction n with
        | zero => rw [pow_zero, vecMul_one]
        | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, hl]
      have hlW : l ⬝ᵥ W ≠ 0 := by
        intro h0
        have h1 := hvm d l
        rw [hlh, h0, zero_smul, sub_zero] at h1
        have h2 : 0 < ‖l‖ := norm_pos_iff.2 hl0
        exact absurd h1 (not_le.2 (by
          calc e d * ‖l‖ < 1 * ‖l‖ := mul_lt_mul_of_pos_right hed h2
            _ = ‖l‖ := one_mul _))
      refine ⟨(l ⬝ᵥ W)⁻¹ • l, by rw [smul_vecMul, hl], ?_⟩
      rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hlW]
    simp only [hk, dite_eq_left hex]
    exact hex.choose_spec
  have hkν : Tendsto k atTop (𝓝 ν) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun d => e d * (2 * ‖ν‖)) ?_ (by simpa using he0.mul_const (2 * ‖ν‖))
    filter_upwards [hex, he0.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with d hd hed
    have hkh : ∀ n : ℕ, k d ᵥ* (M (r₁ d) (tauOf d) ^ n) = k d := by
      intro n
      induction n with
      | zero => rw [pow_zero, vecMul_one]
      | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, hd.1]
    have h1 := hvm d (k d)
    rw [hkh, hd.2, one_smul] at h1
    have he' : 0 ≤ e d :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : ‖k d‖ ≤ 2 * ‖ν‖ := by
      have h3 := norm_le_norm_add_norm_sub' (k d) ν
      have h4 := mul_le_mul_of_nonneg_right hed.le (norm_nonneg (k d))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 he')
  -- the difference quotient of the matrix
  set D : Matrix (State h) (State h) ℝ := fun t t' =>
    fderiv ℝ (fun x : ℝ × ℝ => M x.1 x.2 t t') (s, 0) (1, 0) with hD
  have hstrict : ∀ t t', HasStrictFDerivAt (fun x : ℝ × ℝ => M x.1 x.2 t t')
      (fderiv ℝ (fun x : ℝ × ℝ => M x.1 x.2 t t') (s, 0)) (s, 0) := fun t t' =>
    (hMc1 t t').contDiffAt.hasStrictFDerivAt one_ne_zero
  have hDW : D *ᵥ W = W := by
    funext t
    have hsec : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
    have h1 : HasDerivAt (fun r : ℝ => ∑ t', M r 0 t t' * W t') (∑ t', D t t' * W t') s :=
      HasDerivAt.fun_sum fun t' _ =>
        (((hstrict t t').hasFDerivAt.comp_hasDerivAt s hsec).mul_const (W t'))
    have h2 : (fun r : ℝ => ∑ t', M r 0 t t' * W t') = fun r => (1 - s + r) * W t := by
      funext r
      exact congrFun (hrank r).2.1 t
    have h3 : HasDerivAt (fun r : ℝ => (1 - s + r) * W t) (1 * W t) s :=
      ((hasDerivAt_id s).const_add (1 - s)).mul_const (W t)
    rw [h2] at h1
    rw [one_mul] at h3
    exact h1.unique h3
  set Q : ℕ → Matrix (State h) (State h) ℝ := fun d =>
    (ε d)⁻¹ • (M (r₂ d) (tauOf d) - M (r₁ d) (tauOf d)) with hQ
  have hQD : ∀ t t', Tendsto (fun d => Q d t t') atTop (𝓝 (D t t')) := by
    intro t t'
    have h1 := (hstrict t t').isLittleO
    have h2 : Tendsto (fun d => ((r₂ d, tauOf d), (r₁ d, tauOf d))) atTop
        (𝓝 ((s, (0 : ℝ)), (s, (0 : ℝ)))) := hx2.prodMk_nhds hx1
    have h3 := (h1.comp_tendsto h2).norm_norm.tendsto_div_nhds_zero
    have h4 : Tendsto (fun d => (M (r₂ d) (tauOf d) t t' - M (r₁ d) (tauOf d) t t'
        - ε d * D t t') / ε d) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at h3 ⊢
      refine h3.congr fun d => ?_
      have h5 : ((r₂ d, tauOf d) : ℝ × ℝ) - (r₁ d, tauOf d) = ε d • (1, 0) := by
        simp [hr₁, hr₂]
      simp only [Function.comp_def, h5, map_smul, smul_eq_mul, norm_div, norm_norm, norm_smul,
        hD]
      congr 1
      rw [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one]
      exact norm_norm _
    have h6 := h4.add_const (D t t')
    rw [zero_add] at h6
    refine h6.congr' ?_
    filter_upwards [hgU] with d hd
    simp only [hQ, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp [hd.1]
    ring
  -- conclusion
  have hr2J : ∀ᶠ d in atTop, r₂ d ∈ J :=
    h2s.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hV2 : ∀ t, Tendsto (fun d => V d (r₂ d) t) atTop (𝓝 (W t)) := (hconv r₂ h2s).2
  have hkV : Tendsto (fun d => k d ⬝ᵥ V d (r₂ d)) atTop (𝓝 1) := by
    rw [← hνW]
    exact tendsto_finsetSum _ fun t _ => ((tendsto_pi_nhds.1 hkν) t).mul (hV2 t)
  have hnum : Tendsto (fun d => k d ⬝ᵥ (Q d *ᵥ V d (r₂ d))) atTop (𝓝 1) := by
    rw [← hνW]
    nth_rewrite 1 [← hDW]
    refine tendsto_finsetSum _ fun t _ => ((tendsto_pi_nhds.1 hkν) t).mul ?_
    exact tendsto_finsetSum _ fun t' _ => (hQD t t').mul (hV2 t')
  have hquot := hnum.div hkV one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [hgU, hex, hr2J, hone, hkV.eventually_ne one_ne_zero] with d hd hkd h2J hd1 hne
  have hgγ : g d = γ d (r₂ d) := huniq d hd1.1 _ (hJρ _ h2J) _ _ hd.2
  obtain ⟨-, -, -, heig⟩ := hbox d hd1.1 (r₂ d) h2J
  have h1 : k d ⬝ᵥ (M (r₂ d) (tauOf d) *ᵥ V d (r₂ d)) = g d * (k d ⬝ᵥ V d (r₂ d)) := by
    rw [heig, dotProduct_smul, smul_eq_mul, hgγ]
  have h2 : k d ⬝ᵥ (M (r₁ d) (tauOf d) *ᵥ V d (r₂ d)) = k d ⬝ᵥ V d (r₂ d) := by
    rw [dotProduct_mulVec, hkd.1]
  show k d ⬝ᵥ (Q d *ᵥ V d (r₂ d)) / (k d ⬝ᵥ V d (r₂ d)) = (g d - 1) / ε d
  rw [hQ]
  simp only [smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul, h1, h2]
  have hε0 := hd.1
  field_simp

end ArwHighDim.Seeded
