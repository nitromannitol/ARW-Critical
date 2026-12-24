/-
Steps 1-3 of the steering lemma: the corrector of a finite chain which moves in the plane, and
the second and fourth moments of the martingale.
-/
import HighDimSeeded.UpperPieces

set_option autoImplicit false

namespace ArwHighDim.Seeded

namespace Moment

variable {S : Type} [Fintype S] [DecidableEq S]

/-! ## Oscillation and averages -/

omit [DecidableEq S] in
theorem sub_le_osc (φ : S → ℝ) (s t : S) : φ s - φ t ≤ osc φ :=
  sub_le_sub (le_ciSup (Finite.bddAbove_range φ) s) (ciInf_le (Finite.bddBelow_range φ) t)

omit [DecidableEq S] in
theorem osc_le [Nonempty S] (φ : S → ℝ) (c : ℝ) (hc : ∀ s t, φ s - φ t ≤ c) : osc φ ≤ c := by
  obtain ⟨b, hb⟩ := Finite.exists_min φ
  have h1 : (⨆ s, φ s) ≤ c + φ b := ciSup_le fun s => by linarith [hc s b]
  have h2 : φ b ≤ ⨅ s, φ s := le_ciInf hb
  unfold osc
  linarith

omit [DecidableEq S] in
theorem mulVec_eq (T : Matrix S S ℝ) (φ : S → ℝ) (s : S) :
    T.mulVec φ s = ∑ t, T s t * φ t := rfl

theorem pow_succ_mulVec (T : Matrix S S ℝ) (k : ℕ) (φ : S → ℝ) :
    (T ^ (k + 1)).mulVec φ = T.mulVec ((T ^ k).mulVec φ) := by
  rw [pow_succ', Matrix.mulVec_mulVec]

variable {T : Matrix S S ℝ} (hT0 : ∀ s t, 0 ≤ T s t) (hT1 : ∀ s, ∑ t, T s t = 1)

omit [DecidableEq S] in
include hT0 hT1 in
theorem avg_le (φ : S → ℝ) (c : ℝ) (hc : ∀ t, φ t ≤ c) (s : S) : T.mulVec φ s ≤ c := by
  rw [mulVec_eq]
  calc ∑ t, T s t * φ t ≤ ∑ t, T s t * c :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hc t) (hT0 s t)
    _ = c := by rw [← Finset.sum_mul, hT1, one_mul]

omit [DecidableEq S] in
include hT0 hT1 in
theorem le_avg (φ : S → ℝ) (c : ℝ) (hc : ∀ t, c ≤ φ t) (s : S) : c ≤ T.mulVec φ s := by
  rw [mulVec_eq]
  calc c = ∑ t, T s t * c := by rw [← Finset.sum_mul, hT1, one_mul]
    _ ≤ ∑ t, T s t * φ t :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hc t) (hT0 s t)

include hT0 hT1 in
theorem pow_le (φ : S → ℝ) (c : ℝ) (hc : ∀ t, φ t ≤ c) (k : ℕ) (s : S) :
    (T ^ k).mulVec φ s ≤ c := by
  induction k generalizing s with
  | zero => simpa using hc s
  | succ k ih =>
    rw [pow_succ_mulVec]
    exact avg_le hT0 hT1 _ c ih s

include hT0 hT1 in
theorem le_pow (φ : S → ℝ) (c : ℝ) (hc : ∀ t, c ≤ φ t) (k : ℕ) (s : S) :
    c ≤ (T ^ k).mulVec φ s := by
  induction k generalizing s with
  | zero => simpa using hc s
  | succ k ih =>
    rw [pow_succ_mulVec]
    exact le_avg hT0 hT1 _ c ih s

include hT0 hT1 in
theorem osc_pow_le [Nonempty S] (φ : S → ℝ) (k : ℕ) : osc ((T ^ k).mulVec φ) ≤ osc φ := by
  refine osc_le _ _ fun s t => ?_
  obtain ⟨a, ha⟩ := Finite.exists_max φ
  obtain ⟨b, hb⟩ := Finite.exists_min φ
  have h1 := pow_le hT0 hT1 φ (φ a) ha k s
  have h2 := le_pow hT0 hT1 φ (φ b) hb k t
  linarith [sub_le_osc φ a b]

include hT0 hT1 in
/-- `h` steps contract by `δ`, so `i` steps contract by `δ ^ (i / h)`. -/
theorem osc_contract [Nonempty S] (h : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hc : ∀ φ : S → ℝ, osc ((T ^ h).mulVec φ) ≤ δ * osc φ) (φ : S → ℝ) (i : ℕ) :
    osc ((T ^ i).mulVec φ) ≤ δ ^ (i / h) * osc φ := by
  have key : ∀ (k : ℕ) (ψ : S → ℝ), osc ((T ^ (h * k)).mulVec ψ) ≤ δ ^ k * osc ψ := by
    intro k
    induction k with
    | zero => intro ψ; simp
    | succ k ih =>
      intro ψ
      have e : (T ^ (h * (k + 1))).mulVec ψ = (T ^ h).mulVec ((T ^ (h * k)).mulVec ψ) := by
        rw [Matrix.mulVec_mulVec, ← pow_add]
        congr 2
        ring
      rw [e, pow_succ', mul_assoc]
      exact (hc _).trans (mul_le_mul_of_nonneg_left (ih ψ) hδ)
  have e : (T ^ i).mulVec φ = (T ^ (h * (i / h))).mulVec ((T ^ (i % h)).mulVec φ) := by
    rw [Matrix.mulVec_mulVec, ← pow_add, Nat.div_add_mod]
  rw [e]
  exact (key _ _).trans (mul_le_mul_of_nonneg_left (osc_pow_le hT0 hT1 φ _) (pow_nonneg hδ _))

/-! ## The stationary law -/

theorem stationary_pow (ϖ : S → ℝ) (hst : ∀ t, ∑ s, ϖ s * T s t = ϖ t) (φ : S → ℝ) (k : ℕ) :
    ∑ s, ϖ s * (T ^ k).mulVec φ s = ∑ s, ϖ s * φ s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, pow_succ_mulVec]
    simp only [mulVec_eq T, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_mul, hst]

theorem abs_pow_sub_le (ϖ : S → ℝ) (h0 : ∀ s, 0 ≤ ϖ s) (h1 : ∑ s, ϖ s = 1)
    (hst : ∀ t, ∑ s, ϖ s * T s t = ϖ t) (φ : S → ℝ) (k : ℕ) (s : S) :
    |(T ^ k).mulVec φ s - ∑ t, ϖ t * φ t| ≤ osc ((T ^ k).mulVec φ) := by
  set ψ := (T ^ k).mulVec φ with hψ
  have e : ψ s - ∑ t, ϖ t * φ t = ∑ t, ϖ t * (ψ s - ψ t) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
    rw [hψ, stationary_pow ϖ hst]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t, |ϖ t * (ψ s - ψ t)| ≤ ∑ t, ϖ t * osc ψ := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [abs_mul, abs_of_nonneg (h0 t)]
        refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, sub_le_osc _ _ _⟩) (h0 t)
        linarith [sub_le_osc ψ t s]
    _ = osc ψ := by rw [← Finset.sum_mul, h1, one_mul]

/-- `∑_{i < n} 2^{-⌊i/h⌋} ≤ 2h`. -/
theorem sum_half_le (h n : ℕ) (hh : 1 ≤ h) :
    ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i / h) ≤ 2 * h := by
  have key : ∀ m : ℕ, ∑ i ∈ Finset.range (h * m), (1 / 2 : ℝ) ^ (i / h)
      = h * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have e : ∀ j ∈ Finset.range h, (1 / 2 : ℝ) ^ ((h * m + j) / h) = (1 / 2) ^ m := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
      rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i / h)
      ≤ ∑ i ∈ Finset.range (h * n), (1 / 2 : ℝ) ^ (i / h) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_mul_of_pos_left n (by omega)))
          fun _ _ _ => pow_nonneg (by norm_num) _
    _ = h * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := key n
    _ ≤ h * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (Nat.cast_nonneg h)
    _ = 2 * h := by ring

/-! ## The corrector -/

theorem abs_vdot_le (θ : ℝ × ℝ) (hθ : θ.1 ^ 2 + θ.2 ^ 2 = 1) (v : ℤ × ℤ)
    (hv : v.1.natAbs + v.2.natAbs ≤ 1) : |vdot θ v| ≤ 1 := by
  have h1 : |θ.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg θ.2])
  have h2 : |θ.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg θ.1])
  have h3 : |(v.1 : ℝ)| + |(v.2 : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs, ← Int.cast_abs]
    have : |v.1| + |v.2| ≤ 1 := by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast hv
    exact_mod_cast this
  unfold vdot
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_of_le_one_left (abs_nonneg _) h1)
    (mul_le_of_le_one_left (abs_nonneg _) h2)).trans h3

/-- The mean of one step in the direction `θ`. -/
noncomputable def drift (T : Matrix S S ℝ) (ξ : S → ℤ × ℤ) (θ : ℝ × ℝ) : S → ℝ :=
  fun t => ∑ t', T t t' * vdot θ (ξ t')

section Corrector

variable [Nonempty S] {ξ : S → ℤ × ℤ} {ϖ : S → ℝ} {h d : ℕ} {C₁ : ℝ}

omit [Nonempty S] in
theorem delta_le (H : ChainHyp T ξ ϖ h C₁ d) : C₁ / (2 * d) ≤ 1 / 2 := by
  obtain ⟨-, -, -, -, -, -, hC, hd, -⟩ := H
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ (by positivity)]
  linarith

omit [Nonempty S] in
theorem delta_nonneg (_H : ChainHyp T ξ ϖ h C₁ d) (hC : 0 < C₁) : 0 ≤ C₁ / (2 * d) := by
  positivity

theorem osc_half (H : ChainHyp T ξ ϖ h C₁ d) (hC : 0 < C₁) (φ : S → ℝ) (i : ℕ) :
    osc ((T ^ i).mulVec φ) ≤ (1 / 2) ^ (i / h) * osc φ := by
  have H' := H
  obtain ⟨hT0, hT1, -, -, -, -, -, -, hco, -⟩ := H'
  refine (osc_contract hT0 hT1 h _ (delta_nonneg H hC) hco φ i).trans ?_
  refine mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (delta_nonneg H hC) (delta_le H) _) ?_
  obtain ⟨s⟩ := ‹Nonempty S›
  simpa using sub_le_osc φ s s

theorem abs_pow_drift_le (H : ChainHyp T ξ ϖ h C₁ d) (hC : 0 < C₁) (θ : ℝ × ℝ)
    (hθ : θ.1 ^ 2 + θ.2 ^ 2 = 1) (i : ℕ) (s : S) :
    |(T ^ i).mulVec (drift T ξ θ) s| ≤ 2 * (1 / 2) ^ (i / h) := by
  have H' := H
  obtain ⟨hT0, hT1, hξ, hϖ0, hϖ1, hst, -, -, -, hmean, -⟩ := H'
  have hf : ∀ t, |drift T ξ θ t| ≤ 1 := by
    intro t
    refine abs_le.2 ⟨?_, ?_⟩
    · exact le_avg hT0 hT1 (fun t' => vdot θ (ξ t')) (-1)
        (fun t' => (abs_le.1 (abs_vdot_le θ hθ _ (hξ t'))).1) t
    · exact avg_le hT0 hT1 (fun t' => vdot θ (ξ t')) 1
        (fun t' => (abs_le.1 (abs_vdot_le θ hθ _ (hξ t'))).2) t
  have hosc : osc (drift T ξ θ) ≤ 2 := osc_le _ _ fun a b => by
    linarith [(abs_le.1 (hf a)).2, (abs_le.1 (hf b)).1]
  have h0 : ∑ t, ϖ t * drift T ξ θ t = 0 := hmean θ
  have := abs_pow_sub_le ϖ hϖ0 hϖ1 hst (drift T ξ θ) i s
  rw [h0, sub_zero] at this
  refine this.trans ((osc_half H hC _ i).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hosc (by positivity)

theorem sum_abs_drift_le (H : ChainHyp T ξ ϖ h C₁ d) (hh : 1 ≤ h) (hC : 0 < C₁) (θ : ℝ × ℝ)
    (hθ : θ.1 ^ 2 + θ.2 ^ 2 = 1) (s : S) (n : ℕ) :
    ∑ i ∈ Finset.range n, |(T ^ i).mulVec (drift T ξ θ) s| ≤ 4 * h := by
  refine (Finset.sum_le_sum fun i _ => abs_pow_drift_le H hC θ hθ i s).trans ?_
  rw [← Finset.mul_sum]
  linarith [sum_half_le h n hh]

theorem corr_summable (H : ChainHyp T ξ ϖ h C₁ d) (hh : 1 ≤ h) (hC : 0 < C₁) (θ : ℝ × ℝ)
    (hθ : θ.1 ^ 2 + θ.2 ^ 2 = 1) (s : S) :
    Summable fun i => (T ^ i).mulVec (drift T ξ θ) s :=
  Summable.of_abs (summable_of_sum_range_le (fun _ => abs_nonneg _)
    (sum_abs_drift_le H hh hC θ hθ s))

/-- `|g_θ| ≤ 4h`. -/
theorem abs_corr_le (H : ChainHyp T ξ ϖ h C₁ d) (hh : 1 ≤ h) (hC : 0 < C₁) (θ : ℝ × ℝ)
    (hθ : θ.1 ^ 2 + θ.2 ^ 2 = 1) (s : S) : |corr T ξ θ s| ≤ 4 * h := by
  have hs := (corr_summable H hh hC θ hθ s).abs
  have h1 : ‖∑' i, (T ^ i).mulVec (drift T ξ θ) s‖
      ≤ ∑' i, ‖(T ^ i).mulVec (drift T ξ θ) s‖ := norm_tsum_le_tsum_norm hs
  exact h1.trans (Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _)
    (sum_abs_drift_le H hh hC θ hθ s))

/-- The Poisson equation `g = f + T g`. -/
theorem corr_eq (H : ChainHyp T ξ ϖ h C₁ d) (hh : 1 ≤ h) (hC : 0 < C₁) (θ : ℝ × ℝ)
    (hθ : θ.1 ^ 2 + θ.2 ^ 2 = 1) (s : S) :
    corr T ξ θ s = drift T ξ θ s + T.mulVec (corr T ξ θ) s := by
  have hs := corr_summable H hh hC θ hθ
  have e : ∀ t, corr T ξ θ t = ∑' i, (T ^ i).mulVec (drift T ξ θ) t := fun _ => rfl
  rw [e, (hs s).tsum_eq_zero_add, mulVec_eq T (corr T ξ θ)]
  congr 1
  · simp
  simp only [e, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun t _ => (hs t).mul_left _]
  exact tsum_congr fun i => by rw [pow_succ_mulVec, mulVec_eq]

end Corrector

/-! ## The walk operator -/

/-- One step of the walk, on functions of the state and the position. -/
noncomputable def Qop (T : Matrix S S ℝ) (ξ : S → ℤ × ℤ) : Module.End ℝ (S → ℤ × ℤ → ℝ) where
  toFun Φ s x := ∑ t, T s t * Φ t (x + ξ t)
  map_add' Φ Ψ := by
    funext s x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c Φ := by
    funext s x
    simp [Finset.mul_sum, mul_left_comm]

omit [DecidableEq S] in
theorem Qop_apply (ξ : S → ℤ × ℤ) (Φ : S → ℤ × ℤ → ℝ) (s : S) (x : ℤ × ℤ) :
    Qop T ξ Φ s x = ∑ t, T s t * Φ t (x + ξ t) := rfl

omit [DecidableEq S] in
theorem walkE_eq (ξ : S → ℤ × ℤ) (Φ : S → ℤ × ℤ → ℝ) (k : ℕ) (s : S) (x : ℤ × ℤ) :
    walkE T ξ (fun _ => True) Φ k s x = (Qop T ξ ^ k) Φ s x := by
  induction k generalizing s x with
  | zero => simp [walkE]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Qop_apply]
    simp only [walkE, ite_true, ih]

omit [DecidableEq S] in
include hT0 in
theorem Q_mono (ξ : S → ℤ × ℤ) {Φ Ψ : S → ℤ × ℤ → ℝ} (hle : ∀ t y, Φ t y ≤ Ψ t y) (k : ℕ)
    (s : S) (x : ℤ × ℤ) : (Qop T ξ ^ k) Φ s x ≤ (Qop T ξ ^ k) Ψ s x := by
  induction k generalizing s x with
  | zero => simpa using hle s x
  | succ k ih =>
    simp only [pow_succ', Module.End.mul_apply, Qop_apply]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ih _ _) (hT0 s t)

/-- On functions of the state the walk operator is the chain. -/
theorem Q_state (ξ : S → ℤ × ℤ) (ψ : S → ℝ) (k : ℕ) :
    (Qop T ξ ^ k) (fun t _ => ψ t) = fun t _ => (T ^ k).mulVec ψ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    funext s x
    rw [Qop_apply, pow_succ_mulVec, mulVec_eq]

/-! ## The martingale -/

/-- The martingale `θ · x + g(t) - g(s₀)`. -/
noncomputable def mart (T : Matrix S S ℝ) (ξ : S → ℤ × ℤ) (θ : ℝ × ℝ) (s₀ : S) :
    S → ℤ × ℤ → ℝ :=
  fun t x => vdot θ x + corr T ξ θ t - corr T ξ θ s₀

/-- The increment of the martingale from the state `s` to the state `t`. -/
noncomputable def inc (T : Matrix S S ℝ) (ξ : S → ℤ × ℤ) (θ : ℝ × ℝ) (s t : S) : ℝ :=
  vdot θ (ξ t) + corr T ξ θ t - corr T ξ θ s

theorem mart_step (ξ : S → ℤ × ℤ) (θ : ℝ × ℝ) (s₀ s t : S) (x : ℤ × ℤ) :
    mart T ξ θ s₀ t (x + ξ t) = mart T ξ θ s₀ s x + inc T ξ θ s t := by
  unfold mart inc vdot
  push_cast [Prod.fst_add, Prod.snd_add]
  ring

theorem sum_inc_sq (ξ : S → ℤ × ℤ) (θ : ℝ × ℝ) (s : S) :
    ∑ t, T s t * inc T ξ θ s t ^ 2 = bvar T ξ θ s := rfl

section Moments

variable [Nonempty S] {ξ : S → ℤ × ℤ} {ϖ : S → ℝ} {h d : ℕ} {C₁ : ℝ}
  (H : ChainHyp T ξ ϖ h C₁ d) (hh : 1 ≤ h) (hC : 0 < C₁) (θ : ℝ × ℝ)
  (hθ : θ.1 ^ 2 + θ.2 ^ 2 = 1) (s₀ : S)

include H hh hC hθ

theorem abs_inc_le (s t : S) : |inc T ξ θ s t| ≤ 9 * h := by
  have h1 := abs_le.1 (abs_vdot_le θ hθ (ξ t) (H.2.2.1 t))
  have h2 := abs_le.1 (abs_corr_le H hh hC θ hθ t)
  have h3 := abs_le.1 (abs_corr_le H hh hC θ hθ s)
  have h4 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  unfold inc
  exact abs_le.2 ⟨by linarith [h1.1, h2.1, h3.2], by linarith [h1.2, h2.2, h3.1]⟩

theorem sum_inc (s : S) : ∑ t, T s t * inc T ξ θ s t = 0 := by
  have h1 := corr_eq H hh hC θ hθ s
  rw [mulVec_eq] at h1
  unfold drift at h1
  unfold inc
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    H.2.1 s, one_mul]
  linarith

omit [Nonempty S] hh hC hθ in
theorem bvar_nonneg (s : S) : 0 ≤ bvar T ξ θ s := by
  rw [← sum_inc_sq]
  exact Finset.sum_nonneg fun t _ => mul_nonneg (H.1 s t) (sq_nonneg _)

theorem bvar_le (s : S) : bvar T ξ θ s ≤ (9 * h) ^ 2 := by
  rw [← sum_inc_sq]
  refine avg_le H.1 H.2.1 (fun t => inc T ξ θ s t ^ 2) _ (fun t => ?_) s
  exact sq_le_sq' (abs_le.1 (abs_inc_le H hh hC θ hθ s t)).1
    (abs_le.1 (abs_inc_le H hh hC θ hθ s t)).2

/-- The martingale property. -/
theorem Q_mart (k : ℕ) : (Qop T ξ ^ k) (mart T ξ θ s₀) = mart T ξ θ s₀ := by
  have one : Qop T ξ (mart T ξ θ s₀) = mart T ξ θ s₀ := by
    funext s x
    rw [Qop_apply]
    simp only [mart_step ξ θ s₀ s _ x, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      H.2.1 s, one_mul, sum_inc H hh hC θ hθ s, add_zero]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, one, ih]

/-- The second moment is the sum of the expected conditional variances. -/
theorem Q_sq (k : ℕ) (s : S) (x : ℤ × ℤ) :
    (Qop T ξ ^ k) (fun t y => mart T ξ θ s₀ t y ^ 2) s x
      = mart T ξ θ s₀ s x ^ 2 + ∑ i ∈ Finset.range k, (T ^ i).mulVec (bvar T ξ θ) s := by
  have one : Qop T ξ (fun t y => mart T ξ θ s₀ t y ^ 2)
      = (fun t y => mart T ξ θ s₀ t y ^ 2) + fun t _ => bvar T ξ θ t := by
    funext s x
    rw [Qop_apply, Pi.add_apply, Pi.add_apply]
    set m := mart T ξ θ s₀ s x with hm
    have e : ∀ t, T s t * mart T ξ θ s₀ t (x + ξ t) ^ 2
        = T s t * m ^ 2 + 2 * m * (T s t * inc T ξ θ s t) + T s t * inc T ξ θ s t ^ 2 := by
      intro t
      rw [mart_step ξ θ s₀ s t x, ← hm]
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, H.2.1 s, one_mul,
      sum_inc H hh hC θ hθ s, mul_zero, add_zero, sum_inc_sq]
  induction k generalizing s x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, one, map_add, Pi.add_apply, Pi.add_apply, ih, Q_state,
      Finset.sum_range_succ, add_assoc]

/-- One step of the fourth moment. -/
theorem Q_four (s : S) (x : ℤ × ℤ) :
    Qop T ξ (fun t y => mart T ξ θ s₀ t y ^ 4) s x
      ≤ mart T ξ θ s₀ s x ^ 4 + 8 * (mart T ξ θ s₀ s x ^ 2 * bvar T ξ θ s)
        + 3 * (9 * h) ^ 2 * bvar T ξ θ s := by
  set m := mart T ξ θ s₀ s x with hm
  have e : ∀ t, T s t * mart T ξ θ s₀ t (x + ξ t) ^ 4
      ≤ T s t * m ^ 4 + 4 * m ^ 3 * (T s t * inc T ξ θ s t)
        + 8 * m ^ 2 * (T s t * inc T ξ θ s t ^ 2)
        + 3 * (9 * h) ^ 2 * (T s t * inc T ξ θ s t ^ 2) := by
    intro t
    rw [mart_step ξ θ s₀ s t x, ← hm]
    set c := inc T ξ θ s t with hc
    have hc2 : c ^ 2 ≤ (9 * h) ^ 2 := by
      have := abs_le.1 (abs_inc_le H hh hC θ hθ s t)
      exact sq_le_sq' this.1 this.2
    have hp : (m + c) ^ 4 ≤ m ^ 4 + 4 * m ^ 3 * c + 8 * m ^ 2 * c ^ 2
        + 3 * (9 * h) ^ 2 * c ^ 2 := by
      nlinarith [sq_nonneg (m * c - c ^ 2), mul_le_mul_of_nonneg_right hc2 (sq_nonneg c)]
    calc T s t * (m + c) ^ 4
        ≤ T s t * (m ^ 4 + 4 * m ^ 3 * c + 8 * m ^ 2 * c ^ 2 + 3 * (9 * h) ^ 2 * c ^ 2) :=
          mul_le_mul_of_nonneg_left hp (H.1 s t)
      _ = _ := by ring
  rw [Qop_apply]
  refine (Finset.sum_le_sum fun t _ => e t).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, H.2.1 s, one_mul,
    sum_inc H hh hC θ hθ s, mul_zero, add_zero, sum_inc_sq]
  ring

/-- The fourth moment after `k` steps, by the conditional variances along the way. -/
theorem Q_four_le (k : ℕ) :
    (Qop T ξ ^ k) (fun t y => mart T ξ θ s₀ t y ^ 4) s₀ 0
      ≤ ∑ i ∈ Finset.range k,
        (8 * (Qop T ξ ^ i) (fun t y => mart T ξ θ s₀ t y ^ 2 * bvar T ξ θ t) s₀ 0
          + 3 * (9 * h) ^ 2 * (T ^ i).mulVec (bvar T ξ θ) s₀) := by
  induction k with
  | zero => simp [mart, vdot]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, Finset.sum_range_succ]
    have hle : ∀ t y, Qop T ξ (fun t y => mart T ξ θ s₀ t y ^ 4) t y
        ≤ ((fun t y => mart T ξ θ s₀ t y ^ 4)
          + (8 : ℝ) • (fun t y => mart T ξ θ s₀ t y ^ 2 * bvar T ξ θ t)
          + (3 * (9 * h) ^ 2 : ℝ) • (fun t (_ : ℤ × ℤ) => bvar T ξ θ t) :
            S → ℤ × ℤ → ℝ) t y :=
      fun t y => Q_four H hh hC θ hθ s₀ t y
    refine (Q_mono H.1 ξ hle k s₀ 0).trans ?_
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Q_state]
    linarith

/-- The variance after `i` steps. -/
theorem abs_var_sub_le (i : ℕ) (s : S) :
    |(T ^ i).mulVec (bvar T ξ θ) s - ∑ t, ϖ t * bvar T ξ θ t|
      ≤ (9 * h) ^ 2 * (1 / 2) ^ (i / h) := by
  refine (abs_pow_sub_le ϖ H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 _ i s).trans
    ((osc_half H hC _ i).trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (osc_le _ _ fun a b => ?_) (by positivity)
  linarith [bvar_le H hh hC θ hθ a, bvar_nonneg H θ b]

/-- The variance after at least `h` steps. -/
theorem var_late (i : ℕ) (hi : h ≤ i) (s : S) :
    (T ^ i).mulVec (bvar T ξ θ) s ≤ (2 + C₁ * (9 * h) ^ 2 / 2) / d := by
  have H' := H
  obtain ⟨hT0, hT1, -, hϖ0, hϖ1, hst, -, hd, hco, -, hvar⟩ := H'
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := (abs_pow_sub_le ϖ hϖ0 hϖ1 hst (bvar T ξ θ) i s).trans
    (osc_contract hT0 hT1 h _ (delta_nonneg H hC) hco _ i)
  have h2 : (C₁ / (2 * d)) ^ (i / h) ≤ C₁ / (2 * d) := by
    have : 1 ≤ i / h := (Nat.one_le_div_iff (by omega)).2 hi
    exact pow_le_of_le_one (delta_nonneg H hC) ((delta_le H).trans (by norm_num)) (by omega)
  have h3 : osc (bvar T ξ θ) ≤ (9 * h) ^ 2 := osc_le _ _ fun a b => by
    linarith [bvar_le H hh hC θ hθ a, bvar_nonneg H θ b]
  have h4 : 0 ≤ osc (bvar T ξ θ) := by simpa using sub_le_osc (bvar T ξ θ) s s
  have h5 := (abs_le.1 (h1.trans (mul_le_mul h2 h3 h4 (delta_nonneg H hC)))).2
  have h6 := (hvar θ hθ).2
  have e : (2 + C₁ * (9 * h) ^ 2 / 2) / d
      = 3 / (2 * d) + C₁ / (2 * d) * (9 * h) ^ 2 + 1 / (2 * d) := by
    field_simp
    ring
  have : (0 : ℝ) ≤ 1 / (2 * d) := by positivity
  rw [e]
  linarith

end Moments

end Moment

open Moment in
theorem MomentStmt_holds : MomentStmt := by
  intro h C₁ hh hC
  set A₁ : ℝ := 9 * h with hA₁
  set A₃ : ℝ := 2 + C₁ * A₁ ^ 2 / 2 with hA₃
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hA₁9 : 9 ≤ A₁ := by rw [hA₁]; linarith
  have hA₃0 : 0 < A₃ := by rw [hA₃]; positivity
  refine ⟨2 * h * A₁ ^ 2, 48 * A₃ + 16 * A₃ * (h : ℝ) ^ 2 * A₁ ^ 2
    + 24 * (h : ℝ) ^ 2 * A₁ ^ 2 + 9 * A₁ ^ 2, by positivity, by positivity, ?_⟩
  intro S _ _ _ T ξ ϖ d H q hq θ hθ s₀ M
  have hM : M = mart T ξ θ s₀ := rfl
  have hd : (0 : ℝ) < d := by
    have : 1 ≤ d := H.2.2.2.2.2.2.2.1
    exact_mod_cast this
  set ρ2 : ℝ := (q : ℝ) / d with hρ2
  have hρ1 : 1 ≤ ρ2 := by
    refine le_trans ?_ hq
    have : (1 : ℝ) ≤ h * A₁ ^ 2 := one_le_mul_of_one_le_of_one_le h1 (by nlinarith)
    linarith
  set ς := bvar T ξ θ with hς
  set V : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, (T ^ i).mulVec ς s₀ with hV
  have hς0 : ∀ i t, 0 ≤ (T ^ i).mulVec ς t := fun i t =>
    le_pow H.1 H.2.1 ς 0 (bvar_nonneg H θ) i t
  have hVmono : Monotone V := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun i _ _ => hς0 i s₀
  have hVq : |V q - q * ∑ t, ϖ t * ς t| ≤ 2 * h * A₁ ^ 2 := by
    have e : V q - q * ∑ t, ϖ t * ς t
        = ∑ i ∈ Finset.range q, ((T ^ i).mulVec ς s₀ - ∑ t, ϖ t * ς t) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => abs_var_sub_le H hh hC θ hθ i s₀).trans ?_)
    rw [← Finset.mul_sum, ← hA₁]
    refine (mul_le_mul_of_nonneg_left (sum_half_le h q hh) (sq_nonneg A₁)).trans_eq ?_
    ring
  have hvar := H.2.2.2.2.2.2.2.2.2.2 θ hθ
  have hlow : ρ2 / 2 ≤ q * ∑ t, ϖ t * ς t := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hvar.1 (Nat.cast_nonneg q))
    rw [hρ2]; field_simp
  have hhigh : q * ∑ t, ϖ t * ς t ≤ 3 * ρ2 / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left hvar.2 (Nat.cast_nonneg q)) (le_of_eq ?_)
    rw [hρ2]; field_simp
  have hVlow : ρ2 / 4 ≤ V q := by linarith [(abs_le.1 hVq).1]
  have hVhigh : V q ≤ 3 * ρ2 := by linarith [(abs_le.1 hVq).2]
  have h00 : mart T ξ θ s₀ s₀ 0 = 0 := by simp [mart, vdot]
  have hsq : ∀ k (s : S) x, (Qop T ξ ^ k) (fun t y => mart T ξ θ s₀ t y ^ 2) s x
      = mart T ξ θ s₀ s x ^ 2 + ∑ i ∈ Finset.range k, (T ^ i).mulVec ς s :=
    fun k s x => Q_sq H hh hC θ hθ s₀ k s x
  have h2 : (Qop T ξ ^ q) (fun t y => mart T ξ θ s₀ t y ^ 2) s₀ 0 = V q := by
    rw [hsq, h00]
    simp [hV]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [walkE_eq, hM, Q_mart H hh hC θ hθ, h00]
  · rw [walkE_eq, hM, h2]
    exact hVlow
  · rw [walkE_eq, hM, h2]
    exact hVhigh
  rw [walkE_eq, hM]
  -- the mixed moment `E[M_i² ς(t_i)]`
  have hmix : ∀ i < q, (Qop T ξ ^ i) (fun t y => mart T ξ θ s₀ t y ^ 2 * ς t) s₀ 0
      ≤ (h : ℝ) ^ 2 * A₁ ^ 2 * (T ^ i).mulVec ς s₀
        + A₃ / d * (2 * V q + 2 * (h : ℝ) ^ 2 * A₁ ^ 2) := by
    intro i hiq
    have shift : ∀ (ψ : S → ℝ), (∀ t, 0 ≤ ψ t) → ∀ (k : ℕ) (s : S) (x : ℤ × ℤ),
        (Qop T ξ ^ k) (fun t y => mart T ξ θ s₀ t y ^ 2 * ψ t) s x
          ≤ (|mart T ξ θ s₀ s x| + k * A₁) ^ 2 * (T ^ k).mulVec ψ s := by
      intro ψ hψ k
      induction k with
      | zero => intro s x; simp [sq_abs]
      | succ k ih =>
        intro s x
        rw [pow_succ', Module.End.mul_apply, Qop_apply, pow_succ_mulVec, mulVec_eq,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ((ih t _).trans ?_) (H.1 s t)
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2)
          (le_pow H.1 H.2.1 ψ 0 hψ k t)
        rw [mart_step ξ θ s₀ s t x]
        have hi := abs_inc_le H hh hC θ hθ s t
        rw [← hA₁] at hi
        have := abs_add_le (mart T ξ θ s₀ s x) (inc T ξ θ s t)
        push_cast
        linarith
    have hς' : ∀ t, 0 ≤ ς t := bvar_nonneg H θ
    have hsecond : 0 ≤ A₃ / d * (2 * V q + 2 * (h : ℝ) ^ 2 * A₁ ^ 2) := by
      have : 0 ≤ V q := le_trans (by positivity) hVlow
      positivity
    rcases lt_or_ge i h with hi | hi
    · refine le_trans (shift ς hς' i s₀ 0) (le_trans ?_ (le_add_of_nonneg_right hsecond))
      refine mul_le_mul_of_nonneg_right ?_ (hς0 i s₀)
      rw [h00, abs_zero, zero_add, mul_pow]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg i) ?_ 2)
        (sq_nonneg _)
      exact_mod_cast hi.le
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) (hς0 i s₀)))
      have hle : ∀ t y, (Qop T ξ ^ h) (fun t y => mart T ξ θ s₀ t y ^ 2 * ς t) t y
          ≤ ((2 * (A₃ / d)) • (fun t y => mart T ξ θ s₀ t y ^ 2)
            + (fun _ _ => 2 * (h : ℝ) ^ 2 * A₁ ^ 2 * (A₃ / d)) : S → ℤ × ℤ → ℝ) t y := by
        intro t y
        have hv : (T ^ h).mulVec ς t ≤ A₃ / d := by
          have := var_late H hh hC θ hθ h le_rfl t
          rwa [← hA₁, ← hA₃] at this
        refine (shift ς hς' h t y).trans
          ((mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsum : (|mart T ξ θ s₀ t y| + h * A₁) ^ 2
            ≤ 2 * mart T ξ θ s₀ t y ^ 2 + 2 * (h : ℝ) ^ 2 * A₁ ^ 2 := by
          nlinarith [sq_nonneg (|mart T ξ θ s₀ t y| - h * A₁), sq_abs (mart T ξ θ s₀ t y)]
        refine (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq ?_
        ring
      have esplit : (Qop T ξ ^ i) (fun t y => mart T ξ θ s₀ t y ^ 2 * ς t)
          = (Qop T ξ ^ (i - h)) ((Qop T ξ ^ h) (fun t y => mart T ξ θ s₀ t y ^ 2 * ς t)) := by
        rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hi]
      rw [esplit]
      refine (Q_mono H.1 ξ hle (i - h) s₀ 0).trans ?_
      have econst : (Qop T ξ ^ (i - h)) (fun _ _ => 2 * (h : ℝ) ^ 2 * A₁ ^ 2 * (A₃ / d)) s₀ 0
          = 2 * (h : ℝ) ^ 2 * A₁ ^ 2 * (A₃ / d) := by
        rw [Q_state ξ (fun _ => 2 * (h : ℝ) ^ 2 * A₁ ^ 2 * (A₃ / d))]
        exact le_antisymm (pow_le H.1 H.2.1 _ _ (fun _ => le_rfl) _ _)
          (le_pow H.1 H.2.1 _ _ (fun _ => le_rfl) _ _)
      rw [map_add, map_smul, Pi.add_apply, Pi.add_apply, econst, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, hsq, h00]
      have hVi : V (i - h) ≤ V q := hVmono (by omega)
      have e0 : (0 : ℝ) ^ 2 + ∑ j ∈ Finset.range (i - h), (T ^ j).mulVec ς s₀ = V (i - h) := by
        simp [hV]
      rw [e0]
      have hA : 0 ≤ A₃ / d := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hVi hA]
  refine (Q_four_le H hh hC θ hθ s₀ q).trans ?_
  rw [← hA₁, ← hς]
  have hsum : ∑ i ∈ Finset.range q,
        (8 * (Qop T ξ ^ i) (fun t y => mart T ξ θ s₀ t y ^ 2 * ς t) s₀ 0
          + 3 * A₁ ^ 2 * (T ^ i).mulVec ς s₀)
      ≤ (8 * ((h : ℝ) ^ 2 * A₁ ^ 2) + 3 * A₁ ^ 2) * V q
        + q * (8 * (A₃ / d * (2 * V q + 2 * (h : ℝ) ^ 2 * A₁ ^ 2))) := by
    refine (Finset.sum_le_sum (g := fun i =>
      (8 * ((h : ℝ) ^ 2 * A₁ ^ 2) + 3 * A₁ ^ 2) * (T ^ i).mulVec ς s₀
        + 8 * (A₃ / d * (2 * V q + 2 * (h : ℝ) ^ 2 * A₁ ^ 2))) fun i hi => ?_).trans_eq ?_
    · have := hmix i (Finset.mem_range.1 hi)
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
  refine hsum.trans ?_
  have eq1 : (q : ℝ) * (8 * (A₃ / d * (2 * V q + 2 * (h : ℝ) ^ 2 * A₁ ^ 2)))
      = 8 * A₃ * ρ2 * (2 * V q + 2 * (h : ℝ) ^ 2 * A₁ ^ 2) := by
    rw [hρ2]; ring
  rw [eq1]
  have hρ0 : 0 ≤ ρ2 := le_trans zero_le_one hρ1
  have hsq1 : ρ2 ≤ ρ2 ^ 2 := by nlinarith
  have t1 : (8 * ((h : ℝ) ^ 2 * A₁ ^ 2) + 3 * A₁ ^ 2) * V q
      ≤ (24 * (h : ℝ) ^ 2 * A₁ ^ 2 + 9 * A₁ ^ 2) * ρ2 ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (hVhigh.trans (mul_le_mul_of_nonneg_left hsq1 (by norm_num)))
      (by positivity)).trans_eq ?_
    ring
  have t2 : 8 * A₃ * ρ2 * (2 * V q + 2 * (h : ℝ) ^ 2 * A₁ ^ 2)
      ≤ (48 * A₃ + 16 * A₃ * (h : ℝ) ^ 2 * A₁ ^ 2) * ρ2 ^ 2 := by
    have hb : 2 * V q + 2 * (h : ℝ) ^ 2 * A₁ ^ 2 ≤ 6 * ρ2 + 2 * (h : ℝ) ^ 2 * A₁ ^ 2 * ρ2 := by
      have := le_mul_of_one_le_right (show 0 ≤ 2 * (h : ℝ) ^ 2 * A₁ ^ 2 by positivity) hρ1
      linarith
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
    ring
  refine (add_le_add t1 t2).trans_eq ?_
  ring

end ArwHighDim.Seeded
