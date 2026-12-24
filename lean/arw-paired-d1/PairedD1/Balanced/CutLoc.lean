import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

/-!
# The inputs at the cuts

The two inputs at each of the `K` cuts are of size at most `C3 K^3 t D_m` outside an event of
probability `exp (-t)`: the box bound on every prefix and suffix that is used, tested at the two
extreme integer points, and the monotonicity of the responses.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal

namespace ArwHyper

private lemma CutLocStmt_abs_le {f : ℤ → ℝ} (hf : Antitone f) {s : ℤ} {Y p Ep Em : ℝ}
    (h1 : |f ⌊Y⌋ - (-(⌊Y⌋ : ℝ)) / p| ≤ Ep) (h2 : |f (-⌊Y⌋) - (⌊Y⌋ : ℝ) / p| ≤ Ep)
    (hs : |f s| ≤ Em) (hlt : Ep + Em < (⌊Y⌋ : ℝ) / p) : |(s : ℝ)| ≤ Y := by
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  have hs' := abs_le.1 hs
  rw [neg_div] at h1'
  by_contra hc
  rw [not_le, lt_abs] at hc
  rcases hc with hc | hc
  · have : ⌊Y⌋ ≤ s := by exact_mod_cast (Int.floor_le Y).trans hc.le
    have := hf this
    linarith [h1'.2, hs'.1]
  · have : s ≤ -⌊Y⌋ := by
      have h : (s : ℝ) ≤ ((-⌊Y⌋ : ℤ) : ℝ) := by
        push_cast
        linarith [Int.floor_le Y]
      exact_mod_cast h
    have := hf this
    linarith [h2'.1, hs'.2]

private lemma CutLocStmt_scales {b B : ℝ} {Q : ℕ → ℝ} {n m p K : ℕ} {lam : Model}
    (hb : 0 < b) (hB : B < 1) (hQ : ScalesUpTo lam b B Q n) (hmn : m ≤ n) (hp : 1 ≤ p)
    (hpm : p ≤ m) (hmK : m ≤ 2 * K * p) :
    0 < Q p ∧ Q p ≤ Q m ∧ bigD Q m ≤ 4 * (K : ℝ) ^ 2 * bigD Q p := by
  have hm : 1 ≤ m := hp.trans hpm
  have hQp := hQ.pos p hp (hpm.trans hmn)
  have hQm := hQ.pos m hm hmn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hx0 : (0 : ℝ) < (p : ℝ) / m := div_pos hpR hmR
  have hx1 : (p : ℝ) / m ≤ 1 := (div_le_one hmR).2 (by exact_mod_cast hpm)
  have hr := hQ.ratio p m hp hpm hmn
  have hup : Q p ≤ Q m := by
    have := hr.2.trans (Real.rpow_le_one hx0.le hx1 hb.le)
    rwa [div_le_one hQm] at this
  have hmK' : (m : ℝ) ≤ 2 * K * p := by exact_mod_cast hmK
  have hlow : Q m ≤ 2 * K * Q p := by
    have h1 : (p : ℝ) / m ≤ Q p / Q m := by
      have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hB.le
      rw [Real.rpow_one] at this
      exact this.trans hr.1
    rw [div_le_div_iff₀ hmR hQm] at h1
    have h2 : Q m * m ≤ (2 * K * Q p) * m := by
      calc Q m * m ≤ Q m * (2 * K * p) := mul_le_mul_of_nonneg_left hmK' hQm.le
        _ = 2 * K * (p * Q m) := by ring
        _ ≤ 2 * K * (Q p * m) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * K * Q p) * m := by ring
    exact le_of_mul_le_mul_right h2 hmR
  have hK : (1 : ℝ) ≤ K := by
    have : K ≠ 0 := by
      rintro rfl
      simp at hmK
      omega
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hm1 : (m : ℝ) + 1 ≤ 2 * K * ((p : ℝ) + 1) := by nlinarith
  refine ⟨hQp, hup, ?_⟩
  unfold bigD
  calc ((m : ℝ) + 1) * Q m ≤ (2 * K * ((p : ℝ) + 1)) * (2 * K * Q p) :=
        mul_le_mul hm1 hlow hQm.le (by positivity)
    _ = 4 * (K : ℝ) ^ 2 * (((p : ℝ) + 1) * Q p) := by ring

/-- The constant `16 (C+1)^2` is large enough against its own logarithm. -/
private lemma CutLocStmt_const {C C3 K t : ℝ} (hC : 0 < C) (hC3 : C3 = 16 * (C + 1) ^ 2)
    (hK : 2 ≤ K) (ht : 1 ≤ t) :
    C * ((t + Real.log (2 * K)) + Real.log (2 + 4 * C3 * K ^ 5))
        + C * ((t + Real.log (2 * K)) + Real.log (2 + 1)) < C3 * K ^ 3 * t - 1 := by
  have hC31 : 16 ≤ C3 := by rw [hC3]; nlinarith
  have hK0 : 0 < K := by linarith
  have hlogK : Real.log K ≤ K - 1 := Real.log_le_sub_one_of_pos hK0
  have hlog2K : Real.log (2 * K) ≤ 2 * K - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog3 : Real.log (2 + 1) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + 1 by norm_num)
    linarith
  have hlog6 : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  have hlogC3 : Real.log C3 ≤ 8 * C + 6 := by
    have h : C3 = (4 * (C + 1)) ^ 2 := by rw [hC3]; ring
    rw [h, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * (C + 1) by linarith)
    push_cast
    linarith
  have hK5 : (1 : ℝ) ≤ K ^ 5 := one_le_pow₀ (by linarith)
  have hbig : Real.log (2 + 4 * C3 * K ^ 5) ≤ 5 + (8 * C + 6) + 5 * (K - 1) := by
    have h1 : 2 + 4 * C3 * K ^ 5 ≤ 6 * C3 * K ^ 5 := by
      have : 1 ≤ C3 * K ^ 5 := one_le_mul_of_one_le_of_one_le (by linarith) hK5
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow] at h2
    push_cast at h2
    linarith
  have hsum : C * ((t + Real.log (2 * K)) + Real.log (2 + 4 * C3 * K ^ 5))
        + C * ((t + Real.log (2 * K)) + Real.log (2 + 1))
      ≤ C * (2 * t + 9 * K + 8 * C + 8) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  have hK2 : 4 ≤ K ^ 2 := by nlinarith
  have hK3 : 4 * K ≤ K ^ 3 := by
    have := mul_le_mul_of_nonneg_right hK2 hK0.le
    nlinarith
  set X : ℝ := K ^ 3 * t with hX
  have hX1 : K ^ 3 ≤ X := le_mul_of_one_le_right (by positivity) ht
  have hX8 : 8 ≤ X := by linarith
  have hXt : 8 * t ≤ X := by
    have : 8 ≤ K ^ 3 := by linarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have h9 : 2 * t + 9 * K + 8 ≤ 4 * X := by linarith
  have h10 : C * (2 * t + 9 * K + 8 * C + 8) ≤ C * (4 * X + C * X) := by
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have : 8 * C ≤ C * X := by
      have := mul_le_mul_of_nonneg_left hX8 hC.le
      linarith
    linarith
  have h11 : C3 * K ^ 3 * t = 16 * (C + 1) ^ 2 * X := by rw [hC3, hX]; ring
  have h12 : 0 < (15 * C ^ 2 + 28 * C + 15) * X := by
    have : 0 < X := by linarith
    positivity
  nlinarith

theorem CutLocStmt_holds (𝓜 : Set Model) : CutLocStmt 𝓜 := by
  intro hsolve hshift hcut hbox lam b B hcon
  obtain ⟨hlam, hb, hbB, hB⟩ := hcon
  obtain ⟨C, hC, hbox'⟩ := hbox lam b B hlam hb hbB hB
  obtain ⟨C3, hC3⟩ : ∃ C3 : ℝ, C3 = 16 * (C + 1) ^ 2 := ⟨_, rfl⟩
  have hC31 : 16 ≤ C3 := by rw [hC3]; nlinarith
  refine ⟨C3, by linarith, fun K hK => ?_⟩
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hHbig : (1 : ℝ) ≤ 4 * C3 * (K : ℝ) ^ 5 := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    have : 1 ≤ C3 * (K : ℝ) ^ 5 := one_le_mul_of_one_le_of_one_le (by linarith) h1
    linarith
  obtain ⟨Q1, hQ1⟩ := hbox' _ hHbig
  obtain ⟨Q2, hQ2⟩ := hbox' 1 le_rfl
  refine ⟨max 1 (max Q1 Q2), fun n Q m hQ hQ0 h2K hmn θ t ht => ?_⟩
  have h1Q : 1 ≤ Q 1 := (le_max_left _ _).trans hQ0
  have hQ1' : Q1 ≤ Q 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ0
  have hQ2' : Q2 ≤ Q 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hQ0
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := hm1.trans hmn
  have hQm : 1 ≤ Q m := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h := (hQ.ratio 1 m le_rfl hm1 hmn).2
    have h' : (((1 : ℕ) : ℝ) / m) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hb.le
      rw [div_le_one (by linarith)]
      exact_mod_cast hm1
    have := h.trans h'
    rw [div_le_one (hQ.pos m hm1 hmn)] at this
    exact h1Q.trans this
  have hDm : 0 ≤ bigD Q m := by
    unfold bigD
    exact mul_nonneg (by positivity) (by linarith)
  set t' : ℝ := t + Real.log (2 * K) with ht'
  have hlog0 : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  have htt' : t ≤ t' := by rw [ht']; linarith
  have ht'1 : 1 ≤ t' := ht.trans htt'
  set Y : ℝ := C3 * K ^ 3 * t * bigD Q m with hY
  have hY0 : 0 ≤ Y := by
    have : 0 ≤ C3 := by linarith
    have : 0 ≤ t := by linarith
    positivity
  set R : ℤ := ⌊Y⌋ with hR
  have hR0 : 0 ≤ R := Int.floor_nonneg.2 hY0
  have hR0' : (0 : ℝ) ≤ R := by exact_mod_cast hR0
  set H : ℝ := 4 * C3 * (K : ℝ) ^ 5 with hH
  set e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-t')) with he
  set ρ : ℝ := lam.rho with hρ
  -- the three kinds of bad events
  set Bm : Set LineEnv := {ω | ∃ a c : ℤ, |(a : ℝ) - 0| ≤ 1 * t' * ((m + 1) * Q m) ∧
      |(c : ℝ) - 0| ≤ 1 * t' * ((m + 1) * Q m) ∧
      C * (t' + Real.log (2 + 1)) * Q m < resAt lam θ ω 0 m a c} with hBm
  set Bbox : ℝ → ℕ → Set LineEnv := fun θ' p => {ω | ∃ a c : ℤ,
      |(a : ℝ) - 0| ≤ H * t' * ((p + 1) * Q p) ∧ |(c : ℝ) - 0| ≤ H * t' * ((p + 1) * Q p) ∧
      C * (t' + Real.log (2 + H)) * Q p < resAt lam θ' ω 0 p a c} with hBbox
  have hboxle : ∀ (θ' : ℝ) (p : ℕ), 1 ≤ p → p ≤ n → lawLeft lam (Bbox θ' p) ≤ e := by
    intro θ' p hp hpn
    have hQp : ScalesUpTo lam b B Q p :=
      ⟨fun k h1 h2 => hQ.pos k h1 (h2.trans hpn),
        fun k k' h1 h2 h3 => hQ.ratio k k' h1 h2 (h3.trans hpn),
        fun k h1 h2 => hQ.moment k h1 (h2.trans hpn)⟩
    have h0 : |(0 : ℝ)| ≤ H * t' * ((p + 1) * Q p) := by
      rw [abs_zero]
      have := hQ.pos p hp hpn
      have : 0 ≤ t' := by linarith
      have : 0 ≤ H := by linarith
      positivity
    exact hQ1 p Q hp hQp hQ1' θ' t' 0 0 ht'1 h0 h0
  have hBmle : lawLeft lam Bm ≤ e := by
    have hQm' : ScalesUpTo lam b B Q m :=
      ⟨fun k h1 h2 => hQ.pos k h1 (h2.trans hmn),
        fun k k' h1 h2 h3 => hQ.ratio k k' h1 h2 (h3.trans hmn),
        fun k h1 h2 => hQ.moment k h1 (h2.trans hmn)⟩
    have h0 : |(0 : ℝ)| ≤ 1 * t' * ((m + 1) * Q m) := by
      rw [abs_zero]
      have : 0 ≤ t' := by linarith
      have : 0 ≤ Q m := by linarith
      positivity
    exact hQ2 m Q hm1 hQm' hQ2' θ t' 0 0 ht'1 h0 h0
  set P : ℕ → Set LineEnv := fun i => Bbox θ (i * m / K) with hP
  set S : ℕ → Set LineEnv := fun i =>
    trans (i * m / K : ℕ) ⁻¹' Bbox (θ + ((i * m / K : ℕ) : ℤ) * ρ) (m - i * m / K) with hS
  -- the lengths that are used
  have hlen : ∀ i ∈ Finset.Ico 1 K, 1 ≤ i * m / K ∧ i * m / K < m ∧
      m ≤ 2 * K * (i * m / K) ∧ m ≤ 2 * K * (m - i * m / K) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hK' : 0 < K := by omega
    have hd : 2 ≤ m / K := (Nat.le_div_iff_mul_le hK').2 (by omega)
    have h1 : m / K ≤ i * m / K := Nat.div_le_div_right (Nat.le_mul_of_pos_left m hi.1)
    have h2 : i * m / K + m / K ≤ m := by
      refine Nat.le_of_mul_le_mul_right ?_ hK'
      have e1 := Nat.div_mul_le_self (i * m) K
      have e2 := Nat.div_mul_le_self m K
      have e3 : (i + 1) * m ≤ K * m := Nat.mul_le_mul_right m hi.2
      rw [Nat.add_mul, Nat.one_mul] at e3
      rw [Nat.add_mul, Nat.mul_comm m K]
      omega
    have h3 : m ≤ 2 * K * (m / K) := by
      have e1 := Nat.div_add_mod m K
      have e2 := Nat.mod_lt m hK'
      have e3 : K * 1 ≤ K * (m / K) := Nat.mul_le_mul_left K (by omega)
      rw [Nat.mul_assoc]
      omega
    refine ⟨by omega, by omega, h3.trans (Nat.mul_le_mul_left _ h1),
      h3.trans (Nat.mul_le_mul_left _ (by omega))⟩
  -- the box bound on a prefix or suffix, at the test points
  have hE : ∀ p : ℕ, 1 ≤ p → p ≤ m → m ≤ 2 * K * p →
      |(R : ℝ)| ≤ H * t' * ((p + 1) * Q p) ∧ |(0 : ℝ)| ≤ H * t' * ((p + 1) * Q p) ∧
      C * (t' + Real.log (2 + H)) * Q p + C * (t' + Real.log (2 + 1)) * Q m
        < (R : ℝ) / (p + 1) := by
    intro p hp hpm hmK
    obtain ⟨hQp, hup, hD⟩ := CutLocStmt_scales hb hB hQ hmn hp hpm hmK
    have hDp : 0 ≤ bigD Q p := by
      unfold bigD
      exact mul_nonneg (by positivity) hQp.le
    have hC30 : 0 ≤ C3 := by linarith
    have ht0 : 0 ≤ t := by linarith
    have hH0 : 0 ≤ H := by linarith
    have hYH : Y ≤ H * t' * bigD Q p := by
      calc Y ≤ C3 * K ^ 3 * t * (4 * (K : ℝ) ^ 2 * bigD Q p) :=
            mul_le_mul_of_nonneg_left hD (by positivity)
        _ = H * t * bigD Q p := by rw [hH]; ring
        _ ≤ H * t' * bigD Q p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htt' hH0) hDp
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg hR0']
      exact (Int.floor_le Y).trans hYH
    · rw [abs_zero]
      exact hY0.trans hYH
    · have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      have hlogH : 0 ≤ Real.log (2 + H) := Real.log_nonneg (by linarith)
      have h1 : C * (t' + Real.log (2 + H)) * Q p ≤ C * (t' + Real.log (2 + H)) * Q m := by
        refine mul_le_mul_of_nonneg_left hup (mul_nonneg hC.le ?_)
        linarith
      have h2 := CutLocStmt_const (K := (K : ℝ)) (t := t) hC hC3 hKR ht
      rw [← ht', ← hH] at h2
      have h3 := mul_lt_mul_of_pos_right h2 (show 0 < Q m by linarith)
      rw [lt_div_iff₀ hp1]
      have h4 : (p : ℝ) + 1 ≤ (m : ℝ) + 1 := by
        have : (p : ℝ) ≤ m := by exact_mod_cast hpm
        linarith
      have h5 : Y - 1 < R := Int.sub_one_lt_floor Y
      have h6 : (C3 * K ^ 3 * t - 1) * Q m * ((m : ℝ) + 1) ≤ Y - 1 := by
        have h7 : 1 ≤ Q m * ((m : ℝ) + 1) :=
          one_le_mul_of_one_le_of_one_le hQm (by
            have : (0 : ℝ) ≤ m := by positivity
            linarith)
        have h8 : (C3 * K ^ 3 * t - 1) * Q m * ((m : ℝ) + 1) = Y - Q m * ((m : ℝ) + 1) := by
          rw [hY]
          unfold bigD
          ring
        linarith
      set A := C * (t' + Real.log (2 + H)) * Q p + C * (t' + Real.log (2 + 1)) * Q m with hA
      have hA1 : A ≤ (C3 * K ^ 3 * t - 1) * Q m := by
        rw [add_mul] at h3
        linarith
      have hA0 : 0 ≤ A := by
        have hlog3 : 0 ≤ Real.log (2 + 1) := Real.log_nonneg (by norm_num)
        have ht'0 : 0 ≤ t' := by linarith
        have : 0 ≤ Q m := by linarith
        have := hQp.le
        positivity
      have hA2 : 0 ≤ (C3 * K ^ 3 * t - 1) * Q m := hA0.trans hA1
      calc A * ((p : ℝ) + 1) ≤ (C3 * K ^ 3 * t - 1) * Q m * ((m : ℝ) + 1) :=
            mul_le_mul hA1 h4 hp1.le hA2
        _ ≤ Y - 1 := h6
        _ < R := h5
  -- the inclusion, almost surely
  have hincl : ∀ᵐ ω ∂lawLeft lam,
      ω ∈ {ω | ∃ i ≤ K, Y < |(cutC lam θ ω m 0 0 (i * m / K) : ℝ)|
          ∨ Y < |(cutA lam θ ω m 0 0 (i * m / K) : ℝ)|} →
        ω ∈ Bm ∪ ⋃ i ∈ Finset.Ico 1 K, (P i ∪ S i) := by
    filter_upwards [hsolve lam hlam, hcut lam hlam] with ω hs hc
    rintro ⟨i, hiK, hbad⟩
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨hnm, hnu⟩ := hnot
    -- the two end cuts carry no input
    have hi0 : i ≠ 0 := by
      rintro rfl
      have h0 : ¬ (0 = m) := by omega
      simp [cutC, cutA, cutInt, h0] at hbad
      linarith
    have hiK' : i ≠ K := by
      rintro rfl
      have h1 : i * m / i = m := Nat.mul_div_cancel_left m (by omega)
      have h0 : ¬ (m = 0) := by omega
      simp [cutC, cutA, cutInt, h1, h0] at hbad
      linarith
    have hi : i ∈ Finset.Ico 1 K := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    obtain ⟨hl1, hlm, hmK1, hmK2⟩ := hlen i hi
    set l := i * m / K with hl
    have hnP : ω ∉ P i := fun h => hnu (Set.mem_biUnion hi (Or.inl h))
    have hnS : ω ∉ S i := fun h => hnu (Set.mem_biUnion hi (Or.inr h))
    have hlm' : ¬ (l = m) := by omega
    have hl0 : ¬ (l = 0) := by omega
    set s : ℤ := (cutInt lam θ ω 0 l m 0 0).1 with hsdef
    set h : ℤ := (cutInt lam θ ω 0 l m 0 0).2 with hhdef
    have hCs : cutC lam θ ω m 0 0 l = s := by rw [cutC, ite_eq_right hlm']
    have hAs : cutA lam θ ω m 0 0 l = s - h := by rw [cutA, ite_eq_right hl0]
    have hcutfact : resp lam θ ω 0 m 0 0
        = ((resp lam θ ω 0 l 0 s).1, (resp lam θ ω (0 + l) (m - l) (s - h) 0).2) :=
      (hc θ 0 l m (by omega) hlm 0 0).2.2.2
    rw [zero_add] at hcutfact
    -- the whole interval at zero input
    have hfull : |(resp lam θ ω 0 m 0 0).1| ≤ C * (t' + Real.log (2 + 1)) * Q m ∧
        |(resp lam θ ω 0 m 0 0).2| ≤ C * (t' + Real.log (2 + 1)) * Q m := by
      have h0 : |((0 : ℤ) : ℝ) - 0| ≤ 1 * t' * ((m + 1) * Q m) := by
        rw [Int.cast_zero, sub_zero, abs_zero]
        have : 0 ≤ t' := by linarith
        have : 0 ≤ Q m := by linarith
        positivity
      have hr : resAt lam θ ω 0 m 0 0 ≤ C * (t' + Real.log (2 + 1)) * Q m :=
        le_of_not_gt fun hlt => hnm ⟨0, 0, h0, h0, hlt⟩
      unfold resAt bigger at hr
      simp only [Int.cast_zero, sub_zero, zero_div] at hr
      exact ⟨(le_max_left _ _).trans hr, (le_max_right _ _).trans hr⟩
    rcases hbad with hbad | hbad
    · -- the input from the right, by the prefix
      rw [hCs] at hbad
      obtain ⟨hRb, h0b, hlt⟩ := hE l hl1 hlm.le hmK1
      have htest : ∀ c : ℤ, |(c : ℝ)| = |(R : ℝ)| →
          |(resp lam θ ω 0 l 0 c).1 - (-(c : ℝ)) / (l + 1)|
            ≤ C * (t' + Real.log (2 + H)) * Q l := by
        intro c hcR
        have hr : resAt lam θ ω 0 l 0 c ≤ C * (t' + Real.log (2 + H)) * Q l := by
          refine le_of_not_gt fun hlt' => hnP ⟨0, c, ?_, ?_, hlt'⟩
          · rw [Int.cast_zero, sub_zero]
            exact h0b
          · rw [sub_zero, hcR]
            exact hRb
        unfold resAt bigger at hr
        have := (le_max_left _ _).trans hr
        simpa only [Int.cast_zero, zero_sub] using this
      have h1 := htest R rfl
      have h2 := htest (-R) (by rw [Int.cast_neg, abs_neg])
      rw [Int.cast_neg, neg_neg] at h2
      have hfs : |(resp lam θ ω 0 l 0 s).1| ≤ C * (t' + Real.log (2 + 1)) * Q m := by
        have := hfull.1
        rwa [hcutfact] at this
      exact absurd hbad (not_lt.2 (CutLocStmt_abs_le
        (f := fun c => (resp lam θ ω 0 l 0 c).1) ((hs θ 0 l).2.1 0) h1 h2 hfs hlt))
    · -- the input from the left, by the suffix
      rw [hAs] at hbad
      have hp1 : 1 ≤ m - l := by omega
      obtain ⟨hRb, h0b, hlt⟩ := hE (m - l) hp1 (Nat.sub_le _ _) hmK2
      have htest : ∀ a : ℤ, |(a : ℝ)| = |(R : ℝ)| →
          |(resp lam θ ω l (m - l) a 0).2 - (-(a : ℝ)) / (((m - l : ℕ) : ℝ) + 1)|
            ≤ C * (t' + Real.log (2 + H)) * Q (m - l) := by
        intro a haR
        have hsh : resp lam θ ω l (m - l) a 0
            = resp lam (θ + ((l : ℕ) : ℤ) * ρ) (trans l ω) 0 (m - l) a 0 :=
          (hshift lam hlam).2.2 θ ω l (m - l) a 0
        have hr : resAt lam (θ + ((l : ℕ) : ℤ) * ρ) (trans l ω) 0 (m - l) a 0
            ≤ C * (t' + Real.log (2 + H)) * Q (m - l) := by
          refine le_of_not_gt fun hlt' => hnS ?_
          refine ⟨a, 0, ?_, ?_, hlt'⟩
          · rw [sub_zero, haR]
            exact hRb
          · rw [Int.cast_zero, sub_zero]
            exact h0b
        unfold resAt bigger at hr
        have := (le_max_right _ _).trans hr
        rw [hsh]
        simpa only [Int.cast_zero, zero_sub] using this
      have h1 := htest R rfl
      have h2 := htest (-R) (by rw [Int.cast_neg, abs_neg])
      rw [Int.cast_neg, neg_neg] at h2
      have hfs : |(resp lam θ ω l (m - l) (s - h) 0).2|
          ≤ C * (t' + Real.log (2 + 1)) * Q m := by
        have := hfull.2
        rwa [hcutfact] at this
      exact absurd hbad (not_lt.2 (CutLocStmt_abs_le
        (f := fun a => (resp lam θ ω l (m - l) a 0).2) ((hs θ l (m - l)).2.2.1 0) h1 h2 hfs hlt))
  -- the union bound
  have hPle : ∀ i ∈ Finset.Ico 1 K, lawLeft lam (P i ∪ S i) ≤ e + e := by
    intro i hi
    obtain ⟨hl1, hlm, _, _⟩ := hlen i hi
    refine (measure_union_le _ _).trans (add_le_add (hboxle θ _ hl1 (by omega)) ?_)
    have hmp := (hshift lam hlam).2.1 (i * m / K : ℕ)
    refine (Measure.le_map_apply hmp.measurable.aemeasurable _).trans ?_
    rw [hmp.map_eq]
    exact hboxle _ _ (by omega) (by omega)
  have hsum : lawLeft lam (Bm ∪ ⋃ i ∈ Finset.Ico 1 K, (P i ∪ S i))
      ≤ ∑ _i ∈ Finset.range K, (e + e) := by
    have hrange : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    refine (measure_union_le _ _).trans (add_le_add (hBmle.trans le_self_add) ?_)
    exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hPle)
  refine (measure_mono_ae hincl).trans (hsum.trans (le_of_eq ?_))
  have hexp : Real.exp (-t') = Real.exp (-t) / (2 * K) := by
    rw [ht', neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity),
      div_eq_mul_inv]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, he,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_natCast K,
    ← ENNReal.ofReal_mul (by positivity), hexp]
  congr 1
  field_simp
  ring

end ArwHyper
