/-
The linear system `(I - M) V + a F = f`, `ν V = c`. The projection `Q = I - W ν / ν W` kills `W`,
and the `h`-th power of `Q M Q` is small, so `I - Q M Q` is invertible with a bound which depends on
`h` and on the norms only. First for bounded operators on a Banach space, then on bounded functions
of states.
-/
import LongRange.StageBTree

open scoped ENNReal

namespace ArwLongrange
namespace StageB

/-! ## A Banach space -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- If a high power of `N` is small then `I - N` is onto, with a bounded inverse. -/
private lemma solve (N : E →L[ℂ] E) (k : ℝ) (hk : ‖N‖ ≤ k) (h : ℕ) (hN : ‖N ^ h‖ ≤ 1 / 2) :
    (∀ g, ∃ x, x - N x = g) ∧
      ∀ x g, x - N x = g → ‖x‖ ≤ 2 * (∑ i ∈ Finset.range h, k ^ i) * ‖g‖ := by
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hk
  constructor
  · intro g
    have hu : IsUnit (1 - N ^ h) := isUnit_one_sub_of_norm_lt_one (hN.trans_lt (by norm_num))
    obtain ⟨u, hu⟩ := hu
    set z := (↑u⁻¹ : E →L[ℂ] E) g with hz
    have h1 : (1 - N) * (∑ i ∈ Finset.range h, N ^ i) = 1 - N ^ h := mul_neg_geom_sum N h
    refine ⟨(∑ i ∈ Finset.range h, N ^ i) z, ?_⟩
    have h2 : ((1 - N) * (∑ i ∈ Finset.range h, N ^ i)) z = g := by
      rw [h1, ← hu, hz, ← mul_apply_eq_comp, u.mul_inv]
      rfl
    simpa using h2
  · intro x g hx
    have h1 : (∑ i ∈ Finset.range h, N ^ i) * (1 - N) = 1 - N ^ h := geom_sum_mul_neg N h
    have h2 : (∑ i ∈ Finset.range h, N ^ i) g = x - (N ^ h) x := by
      have := congrArg (fun T : E →L[ℂ] E => T x) h1
      simpa [← hx] using this
    have h3 : ‖(∑ i ∈ Finset.range h, N ^ i) g‖ ≤ (∑ i ∈ Finset.range h, k ^ i) * ‖g‖ := by
      rw [sum_apply, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.norm_id_le
      · exact (norm_pow_le' N hi).trans (pow_le_pow_left₀ (norm_nonneg _) hk i)
    have h4 : ‖(N ^ h) x‖ ≤ 1 / 2 * ‖x‖ := (N ^ h).le_of_opNorm_le hN x
    have h5 : ‖x‖ ≤ ‖x - (N ^ h) x‖ + ‖(N ^ h) x‖ := by
      simpa using norm_add_le (x - (N ^ h) x) ((N ^ h) x)
    rw [← h2] at h5
    linarith

/-- The constant in the distance of `(Q M Q) ^ k` from `Q M ^ k Q`. -/
private noncomputable def cst (K q L : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => K ^ (k + 1) * q ^ 2 * L + q ^ 2 * K * cst K q L k

set_option maxHeartbeats 800000 in
/-- **The system on a Banach space.** If `M ^ h = W ν`, `ν M = b ν` and `M W = b W` hold up to a
small error `e`, and `ν W` is away from `0`, then the system has exactly one solution, with a bound
which depends on `h`, the norms and `1 / ν W` only. -/
private lemma system (h : ℕ) (hh : 1 ≤ h) (K L : ℝ) (hK : 1 ≤ K) (hL : 0 < L) :
    ∃ e₀ C : ℝ, 0 < e₀ ∧ 0 < C ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (M : E →L[ℂ] E) (ν : E →L[ℂ] ℂ) (W F : E) (b : ℂ) (e : ℝ),
        ν F = 1 → ‖M‖ ≤ K → ‖ν‖ ≤ K → ‖W‖ ≤ K → ‖F‖ ≤ K → ‖(ν W)⁻¹‖ ≤ L → ν W ≠ 0 →
        0 ≤ e → e ≤ e₀ → (∀ x, ‖(M ^ h) x - ν x • W‖ ≤ e * ‖x‖) →
        (∀ x, ‖ν (M x) - b * ν x‖ ≤ e * ‖x‖) → ‖M W - b • W‖ ≤ e →
        ∀ (f : E) (c : ℂ), ∃ (V : E) (a : ℂ), (V - M V + a • F = f ∧ ν V = c) ∧
          ‖V‖ ≤ C * (‖f‖ + ‖c‖) ∧ ‖a‖ ≤ C * (‖f‖ + ‖c‖) ∧
          ∀ V' a', V' - M V' + a' • F = f → ν V' = c → V' = V ∧ a' = a := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  set q : ℝ := 1 + K * (L * K) with hq
  have hq1 : 1 ≤ q := le_add_of_nonneg_right (mul_nonneg hK0.le (mul_nonneg hL.le hK0.le))
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hc0 : ∀ k, 0 ≤ cst K q L k := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      simp only [cst]
      positivity
  set kN : ℝ := q ^ 2 * K with hkN
  have hkN0 : 0 ≤ kN := by positivity
  set R : ℝ := 2 * ∑ i ∈ Finset.range h, kN ^ i with hR
  have hR0 : 0 < R := by
    have : (1 : ℝ) ≤ ∑ i ∈ Finset.range h, kN ^ i := by
      simpa using Finset.single_le_sum (f := fun i => kN ^ i) (fun i _ => pow_nonneg hkN0 i)
        (Finset.mem_range.2 hh)
    rw [hR]
    linarith
  set d : ℝ := q ^ 2 + cst K q L h with hd
  have hd0 : 0 < d := add_pos_of_pos_of_nonneg (pow_pos hq0 _) (hc0 h)
  set Z : ℝ := R * (q * K) with hZ
  have hZ0 : 0 < Z := by positivity
  set G : ℝ := 1 + (L * K + K * (L * K)) with hG
  have hG0 : 0 < G := by positivity
  set A : ℝ := 2 * (K * G + K * (K * (R * (q * G)))) with hA
  have hA0 : 0 < A := by positivity
  clear_value q kN R d Z G A
  refine ⟨min (1 / (2 * d)) (1 / (2 * Z)), L * K + R * (q * G) + A * Z + A,
    lt_min (by positivity) (by positivity), by positivity, ?_⟩
  intro E _ _ _ M ν W F b e hF hM hν hW hFn hinv hne he0 he hpow hrow hcol f c
  set w : E := (ν W)⁻¹ • W with hw
  have hwn : ‖w‖ ≤ L * K := by
    rw [hw, norm_smul]
    exact mul_le_mul hinv hW (norm_nonneg _) hL.le
  have hνw : ν w = 1 := by rw [hw, map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  set Q : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - ν.smulRight w with hQ
  have Qa : ∀ x, Q x = x - ν x • w := fun x => by simp [hQ]
  have νQ : ∀ x, ν (Q x) = 0 := fun x => by
    rw [Qa, map_sub, map_smul, hνw, smul_eq_mul, mul_one, sub_self]
  have Qid : ∀ x, ν x = 0 → Q x = x := fun x hx => by rw [Qa, hx, zero_smul, sub_zero]
  have Qn : ∀ x, ‖Q x‖ ≤ q * ‖x‖ := fun x => by
    rw [Qa, hq, add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul]
    calc ‖ν x‖ * ‖w‖ ≤ K * ‖x‖ * (L * K) :=
          mul_le_mul (ν.le_of_opNorm_le hν x) hwn (norm_nonneg _) (by positivity)
      _ = K * (L * K) * ‖x‖ := by ring
  set N : E →L[ℂ] E := Q * M * Q with hN
  have Na : ∀ x, N x = Q (M (Q x)) := fun _ => rfl
  have Nn : ∀ x, ‖N x‖ ≤ kN * ‖x‖ := fun x => by
    rw [Na, hkN]
    calc ‖Q (M (Q x))‖ ≤ q * ‖M (Q x)‖ := Qn _
      _ ≤ q * (K * (q * ‖x‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ hq0.le
        exact (M.le_of_opNorm_le hM _).trans (mul_le_mul_of_nonneg_left (Qn x) hK0.le)
      _ = q ^ 2 * K * ‖x‖ := by ring
  have hMpow : ∀ (k : ℕ) x, ‖(M ^ k) x‖ ≤ K ^ k * ‖x‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (M.le_of_opNorm_le hM _).trans (mul_le_mul_of_nonneg_left (ih x) hK0.le)
  have hQMw : ‖Q (M w)‖ ≤ q * (L * e) := by
    have h1 : Q (M w) = (ν W)⁻¹ • Q (M W - b • W) := by
      have h2 : Q W = b⁻¹ • (0 : E) + Q W := by simp
      have h3 : Q W = 0 := by
        rw [Qa, hw, smul_smul, mul_inv_cancel₀ hne, one_smul, sub_self]
      rw [hw, map_smul, map_smul, map_sub, map_smul, h3, smul_zero, sub_zero]
    rw [h1, norm_smul]
    calc ‖(ν W)⁻¹‖ * ‖Q (M W - b • W)‖ ≤ L * (q * e) :=
          mul_le_mul hinv ((Qn _).trans (mul_le_mul_of_nonneg_left hcol hq0.le))
            (norm_nonneg _) hL.le
      _ = q * (L * e) := by ring
  have Nk : ∀ k, 1 ≤ k → ∀ x, ‖(N ^ k) x - Q ((M ^ k) (Q x))‖ ≤ cst K q L k * e * ‖x‖ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro x
      rw [pow_one, pow_one, Na, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg (hc0 _) he0) (norm_nonneg _)
    | succ k _ ih =>
      intro x
      set g := (M ^ k) (Q x) with hg
      set r := (N ^ k) x - Q g with hr
      have h1 : (N ^ (k + 1)) x = N (Q g) + N r := by
        rw [pow_succ', mul_apply_eq_comp, ← map_add, hr, add_sub_cancel]
      have h2 : N (Q g) = Q (M g) - ν g • Q (M w) := by
        rw [Na, Qid (Q g) (νQ g), Qa g, map_sub, map_sub, map_smul, map_smul]
      have h3 : (M ^ (k + 1)) (Q x) = M g := by rw [pow_succ', mul_apply_eq_comp]
      rw [h1, h2, h3, show Q (M g) - ν g • Q (M w) + N r - Q (M g) = N r - ν g • Q (M w) by abel]
      have h4 : ‖ν g‖ ≤ K * (K ^ k * (q * ‖x‖)) :=
        (ν.le_of_opNorm_le hν g).trans (mul_le_mul_of_nonneg_left
          ((hMpow k _).trans (mul_le_mul_of_nonneg_left (Qn x) (pow_nonneg hK0.le _))) hK0.le)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul]
      calc ‖N r‖ + ‖ν g‖ * ‖Q (M w)‖
          ≤ kN * (cst K q L k * e * ‖x‖) + K * (K ^ k * (q * ‖x‖)) * (q * (L * e)) :=
            add_le_add ((Nn r).trans (mul_le_mul_of_nonneg_left (ih x) hkN0))
              (mul_le_mul h4 hQMw (norm_nonneg _) (by positivity))
        _ = cst K q L (k + 1) * e * ‖x‖ := by
            simp only [cst, hkN]
            ring
  have hNh : ‖N ^ h‖ ≤ 1 / 2 := by
    have h1 : ‖N ^ h‖ ≤ d * e := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hd0.le he0) fun x => ?_
      have h2 : ‖Q ((M ^ h) (Q x))‖ ≤ q ^ 2 * e * ‖x‖ := by
        have h3 := hpow (Q x)
        rw [νQ, zero_smul, sub_zero] at h3
        calc ‖Q ((M ^ h) (Q x))‖ ≤ q * (e * (q * ‖x‖)) :=
              (Qn _).trans (mul_le_mul_of_nonneg_left
                (h3.trans (mul_le_mul_of_nonneg_left (Qn x) he0)) hq0.le)
          _ = q ^ 2 * e * ‖x‖ := by ring
      calc ‖(N ^ h) x‖ ≤ ‖Q ((M ^ h) (Q x))‖ + ‖(N ^ h) x - Q ((M ^ h) (Q x))‖ :=
            norm_le_insert' _ _
        _ ≤ q ^ 2 * e * ‖x‖ + cst K q L h * e * ‖x‖ := add_le_add h2 (Nk h hh x)
        _ = d * e * ‖x‖ := by rw [hd]; ring
    refine h1.trans ((mul_le_mul_of_nonneg_left (he.trans (min_le_left _ _)) hd0.le).trans_eq ?_)
    rw [one_div, mul_inv, mul_left_comm, mul_inv_cancel₀ hd0.ne', mul_one, one_div]
  obtain ⟨hsur, hbd⟩ := solve N kN
    (ContinuousLinearMap.opNorm_le_bound _ hkN0 Nn) h hNh
  rw [← hR] at hbd
  have νsol : ∀ x g, x - N x = g → ν g = 0 → ν x = 0 := fun x g hx hg => by
    have h1 := congrArg ν hx
    rwa [map_sub, Na, νQ, sub_zero, hg] at h1
  set g : E := f - c • (w - M w) with hg
  obtain ⟨v₁, h₁⟩ := hsur (Q g)
  obtain ⟨v₂, h₂⟩ := hsur (Q F)
  have ν₁ : ν v₁ = 0 := νsol _ _ h₁ (νQ g)
  have ν₂ : ν v₂ = 0 := νsol _ _ h₂ (νQ F)
  have n₂ : ‖v₂‖ ≤ Z := (hbd _ _ h₂).trans <| by
    rw [hZ]
    exact mul_le_mul_of_nonneg_left
      ((Qn F).trans (mul_le_mul_of_nonneg_left hFn hq0.le)) hR0.le
  have hsmall : ‖ν (M v₂)‖ ≤ 1 / 2 := by
    have h1 := hrow v₂
    rw [ν₂, mul_zero, sub_zero] at h1
    refine h1.trans ((mul_le_mul (he.trans (min_le_right _ _)) n₂ (norm_nonneg _)
      (one_div_nonneg.2 (mul_nonneg zero_le_two hZ0.le))).trans_eq ?_)
    rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hZ0.ne', mul_one, one_div]
  have hden : 1 / 2 ≤ ‖1 + ν (M v₂)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-ν (M v₂))
    rw [sub_neg_eq_add, norm_neg, norm_one] at h1
    linarith
  have hden0 : 1 + ν (M v₂) ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le hden)
  set a : ℂ := (ν g + ν (M v₁)) / (1 + ν (M v₂)) with ha
  have ha' : a * (1 + ν (M v₂)) = ν g + ν (M v₁) := div_mul_cancel₀ _ hden0
  set v : E := v₁ - a • v₂ with hv
  have νv : ν v = 0 := by rw [hv, map_sub, map_smul, ν₁, ν₂, smul_zero, sub_zero]
  have νV : ν (c • w + v) = c := by
    rw [map_add, map_smul, hνw, νv, add_zero, smul_eq_mul, mul_one]
  have hD : v - M v + a • F - g = 0 := by
    set D : E := v - M v + a • F - g with hDd
    have h1 : Q D = 0 := by
      have h2 : Q (v - M v) = v - N v := by
        rw [map_sub, Qid v νv, Na, Qid v νv]
      have h3 : v - N v = Q g - a • Q F := by
        rw [← h₁, ← h₂, hv, map_sub, map_smul, smul_sub]
        abel
      rw [hDd, map_sub, map_add, map_smul, h2, h3]
      abel
    have h4 : ν D = 0 := by
      rw [hDd, map_sub, map_add, map_sub, map_smul, νv, hF, smul_eq_mul, mul_one, hv, map_sub,
        map_smul, map_sub, map_smul, smul_eq_mul]
      linear_combination ha'
    rwa [Qa, h4, zero_smul, sub_zero] at h1
  have heq : c • w + v - M (c • w + v) + a • F = f := by
    have h1 : c • w + v - M (c • w + v) + a • F - f = v - M v + a • F - g := by
      rw [hg, map_add, map_smul, smul_sub]
      abel
    rw [hD] at h1
    exact sub_eq_zero.1 h1
  have hfc : 0 ≤ ‖f‖ + ‖c‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have ng : ‖g‖ ≤ G * (‖f‖ + ‖c‖) := by
    have h1 : ‖w - M w‖ ≤ L * K + K * (L * K) :=
      (norm_sub_le _ _).trans (add_le_add hwn
        ((M.le_of_opNorm_le hM w).trans (mul_le_mul_of_nonneg_left hwn hK0.le)))
    have h2 : ‖g‖ ≤ ‖f‖ + ‖c‖ * (L * K + K * (L * K)) := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    refine h2.trans ?_
    have h3 : 0 ≤ (L * K + K * (L * K)) * ‖f‖ + ‖c‖ :=
      add_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg _)
    rw [hG]
    linarith
  have n₁ : ‖v₁‖ ≤ R * (q * G) * (‖f‖ + ‖c‖) := by
    refine (hbd _ _ h₁).trans ?_
    rw [mul_assoc R, mul_assoc q]
    exact mul_le_mul_of_nonneg_left
      ((Qn g).trans (mul_le_mul_of_nonneg_left ng hq0.le)) hR0.le
  have na : ‖a‖ ≤ A * (‖f‖ + ‖c‖) := by
    have h1 : ‖ν g + ν (M v₁)‖ ≤ (K * G + K * (K * (R * (q * G)))) * (‖f‖ + ‖c‖) := by
      rw [add_mul, mul_assoc K G, mul_assoc K, mul_assoc K]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ν.le_of_opNorm_le hν g).trans (mul_le_mul_of_nonneg_left ng hK0.le)
      · exact (ν.le_of_opNorm_le hν _).trans (mul_le_mul_of_nonneg_left
          ((M.le_of_opNorm_le hM _).trans (mul_le_mul_of_nonneg_left n₁ hK0.le)) hK0.le)
    rw [ha, norm_div, div_le_iff₀ (one_half_pos.trans_le hden), hA]
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hden
      (show 0 ≤ 2 * (K * G + K * (K * (R * (q * G)))) * (‖f‖ + ‖c‖) by rw [← hA]; positivity)
    linarith
  refine ⟨c • w + v, a, ⟨heq, νV⟩, ?_, ?_, ?_⟩
  · have h1 : ‖c • w‖ ≤ L * K * (‖f‖ + ‖c‖) := by
      rw [norm_smul, mul_comm]
      exact mul_le_mul hwn (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _) (by positivity)
    have h2 : ‖a • v₂‖ ≤ A * Z * (‖f‖ + ‖c‖) := by
      rw [norm_smul]
      exact (mul_le_mul na n₂ (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 : ‖v‖ ≤ ‖v₁‖ + ‖a • v₂‖ := norm_sub_le _ _
    have h4 := norm_add_le (c • w) v
    have h5 : 0 ≤ A * (‖f‖ + ‖c‖) := mul_nonneg hA0.le hfc
    linarith
  · refine na.trans (mul_le_mul_of_nonneg_right ?_ hfc)
    have : 0 ≤ L * K + R * (q * G) + A * Z := by positivity
    linarith
  · intro V' a' heq' hν'
    set x : E := V' - (c • w + v) with hx
    set y : ℂ := a' - a with hy
    have νx : ν x = 0 := by rw [hx, map_sub, hν', νV, sub_self]
    have h0 : x - M x + y • F = 0 := by
      have h1 : x - M x + y • F = (V' - M V' + a' • F) - (c • w + v - M (c • w + v) + a • F) := by
        rw [hx, hy, map_sub, sub_smul]
        abel
      rw [h1, heq', heq, sub_self]
    have h1 : x - N x = -(y • Q F) := by
      have h2 := congrArg Q h0
      rw [map_add, map_sub, map_smul, map_zero, Qid x νx] at h2
      rw [Na, Qid x νx]
      exact eq_neg_of_add_eq_zero_left h2
    have h3 : x + y • v₂ = 0 := by
      have h4 : (x + y • v₂) - N (x + y • v₂) = 0 := by
        have : (x + y • v₂) - N (x + y • v₂) = (x - N x) + y • (v₂ - N v₂) := by
          rw [map_add, map_smul, smul_sub]
          abel
        rw [this, h1, h₂, neg_add_cancel]
      have h5 := hbd _ _ h4
      rw [norm_zero, mul_zero] at h5
      exact norm_le_zero_iff.1 h5
    have h6 : x = -(y • v₂) := eq_neg_of_add_eq_zero_left h3
    have h7 : y * (1 + ν (M v₂)) = 0 := by
      have h8 := congrArg ν h0
      rw [map_add, map_sub, map_smul, map_zero, νx, hF, h6, map_neg, map_neg, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul] at h8
      linear_combination h8
    have hy0 : y = 0 := (mul_eq_zero.1 h7).resolve_right hden0
    refine ⟨?_, sub_eq_zero.1 (hy ▸ hy0)⟩
    rw [hy0, zero_smul, neg_zero] at h6
    exact sub_eq_zero.1 (hx ▸ h6)

end Abstract

/-! ## Bounded functions of states -/

private lemma frontier_le {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} (t : TState G h) :
    frontier t ≤ 2 ^ h * 2 := by
  unfold frontier
  refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans ?_
  · split_ifs
    · exact Nat.le_of_lt_succ (Fin.is_lt _)
    · exact Nat.zero_le _
  · rw [smul_eq_mul, Nat.card_Ico]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- `l:linear`, first part, from the bounds on the operators and the rank identities. -/
theorem SystemPiece_of (hOp : OperatorPiece) (hRank : RankPiece) : SystemPiece := by
  intro h hh lam hlam
  obtain ⟨C₁, hC₁, hOp⟩ := hOp h hh
  obtain ⟨δR, ρR, C₂, hδR, hρR, hC₂, hRank⟩ := hRank h hh lam hlam
  set K : ℝ := max (max 1 C₁) (2 ^ h * 2) with hK
  have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hKC : C₁ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  set β : ℝ := (1 / 32) ^ h with hβ
  have hβ0 : 0 < β := by positivity
  obtain ⟨e₀, C, he₀, hC, hsys⟩ := system h hh K (2 / β) hK1 (by positivity)
  refine ⟨min δR (min (e₀ / C₂) (β / 2 / C₂)), min ρR (1 / 64), C,
    lt_min hδR (lt_min (by positivity) (by positivity)), lt_min hρR (by norm_num), hC, ?_⟩
  intro G _ _ P δ hP hδ r p hrp f c B hf
  set s : ℝ := sOf lam with hs
  have hsI : s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hs, sOf]
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have heR : C₂ * δ ≤ e₀ := by
    have := (le_div_iff₀ hC₂).1 (hδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have heβ : C₂ * δ ≤ β / 2 := by
    have := (le_div_iff₀ hC₂).1 (hδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  obtain ⟨hr, x0, hx0, hp⟩ := hrp
  have hnear : NearPar lam ρR r p :=
    ⟨hr.trans (min_le_left _ _), x0, hx0, hp.trans (min_le_left _ _)⟩
  have hr' : ‖r - (s : ℂ)‖ ≤ 1 / 64 := hr.trans (min_le_right _ _)
  have hp' : ‖p - (x0 : ℂ)‖ ≤ 1 / 64 := hp.trans (min_le_right _ _)
  have hx0n : ‖(x0 : ℂ)‖ = x0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) hx0.1)]
  have hsn : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hsI.1]
    exact hsI.2
  have hr2 : ‖r‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' r (s : ℂ)
    linarith
  have hp2 : ‖p‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' p (x0 : ℂ)
    have := hx0.2
    linarith
  -- `b` is away from `0`
  have hb : 1 / 32 ≤ ‖bOf lam r p‖ := by
    have h1 : 3 / 64 ≤ ‖p‖ := by
      have h2 := norm_le_norm_add_norm_sub p (x0 : ℂ)
      have := hx0.1
      linarith
    have h3 : 63 / 64 ≤ ‖(uOf lam : ℂ) + r‖ := by
      have e : (uOf lam : ℂ) + r = 1 + (r - (s : ℂ)) := by
        rw [uOf, ← hs]
        push_cast
        ring
      have h4 := norm_sub_norm_le (1 : ℂ) (-(r - (s : ℂ)))
      rw [sub_neg_eq_add, norm_neg, norm_one, ← e] at h4
      linarith
    have h5 : bOf lam r p = p * ((uOf lam : ℂ) + r) := rfl
    rw [h5, norm_mul]
    exact le_trans (by norm_num) (mul_le_mul h1 h3 (by norm_num) (norm_nonneg _))
  set Mf := meanOp (h := h) P s r p with hMf
  set nf := nu (h := h) P s r p with hnf
  obtain ⟨hF1, -, hlin⟩ := hOp G P δ hP s hsI r p hr2 hp2
  -- the operators on the space of bounded functions
  let E := lp (fun _ : TState G h => ℂ) ∞
  have bdd : ∀ x : E, Bdd ‖x‖ (x : TState G h → ℂ) := fun x t =>
    lp.norm_apply_le_norm ENNReal.top_ne_zero x t
  let mk : ∀ (g : TState G h → ℂ) (B : ℝ), Bdd B g → E := fun g B hg =>
    ⟨g, memℓp_infty ⟨B, by
      rintro _ ⟨t, rfl⟩
      exact hg t⟩⟩
  have nmk : ∀ g B (hg : Bdd B g), 0 ≤ B → ‖mk g B hg‖ ≤ B := fun g B hg hB =>
    lp.norm_le_of_forall_le hB hg
  have lin : ∀ (x y : E) (a : ℂ),
      (∀ t, Mf (fun u => a * x u + y u) t = a * Mf x t + Mf y t) ∧
        nf (fun u => a * x u + y u) = a * nf x + nf y := fun x y a => by
    have h1 := (hlin x y (max ‖x‖ ‖y‖) (fun t => (bdd x t).trans (le_max_left _ _))
      (fun t => (bdd y t).trans (le_max_right _ _))).2.2.2.2 a
    exact ⟨h1.1, h1.2.1⟩
  have bM : ∀ x : E, ∀ t, ‖Mf x t‖ ≤ C₁ * ‖x‖ := fun x =>
    (hlin x x ‖x‖ (bdd x) (bdd x)).1
  have bn : ∀ x : E, ‖nf x‖ ≤ C₁ * ‖x‖ := fun x => (hlin x x ‖x‖ (bdd x) (bdd x)).2.1
  have add : ∀ x y : E, (∀ t, Mf (x + y : E) t = Mf x t + Mf y t) ∧
      nf (x + y : E) = nf x + nf y := fun x y => by
    have e : ((x + y : E) : TState G h → ℂ) = fun u => 1 * x u + y u := by
      funext u
      rw [one_mul]
      rfl
    rw [e]
    simpa only [one_mul] using lin x y 1
  have zero : (∀ t, Mf (0 : E) t = 0) ∧ nf (0 : E) = 0 := by
    have h1 := add 0 0
    rw [add_zero] at h1
    exact ⟨fun t => left_eq_add.1 (h1.1 t), left_eq_add.1 h1.2⟩
  have smul : ∀ (a : ℂ) (x : E), (∀ t, Mf (a • x : E) t = a * Mf x t) ∧
      nf (a • x : E) = a * nf x := fun a x => by
    have e : ((a • x : E) : TState G h → ℂ) = fun u => a * x u + (0 : E) u := by
      funext u
      exact (add_zero _).symm
    rw [e]
    have h1 := lin x 0 a
    exact ⟨fun t => by rw [h1.1, zero.1, add_zero], by rw [h1.2, zero.2, add_zero]⟩
  let M : E →L[ℂ] E := LinearMap.mkContinuous
    { toFun := fun x => mk (Mf x) (C₁ * ‖x‖) (bM x)
      map_add' := fun x y => lp.ext (funext fun t => (add x y).1 t)
      map_smul' := fun a x => lp.ext (funext fun t => (smul a x).1 t) } C₁
    fun x => nmk _ _ (bM x) (mul_nonneg hC₁.le (norm_nonneg _))
  let ν : E →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun x => nf x
      map_add' := fun x y => (add x y).2
      map_smul' := fun a x => (smul a x).2 } C₁ bn
  have hW : Bdd (2 ^ h * 2) (Wfun : TState G h → ℂ) := fun t => by
    rw [Wfun, Complex.norm_natCast]
    exact_mod_cast frontier_le t
  have hFb : Bdd 1 (Ffun : TState G h → ℂ) := fun t => by
    unfold Ffun
    split_ifs <;> simp
  let W : E := mk Wfun _ hW
  let F : E := mk Ffun _ hFb
  have Mpow : ∀ (k : ℕ) (x : E), (((M ^ k) x : E) : TState G h → ℂ) = Mf^[k] x := fun k => by
    induction k with
    | zero => exact fun x => rfl
    | succ k ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ← ih]
      rfl
  have hrank := hRank G P δ hP (hδ.trans (min_le_left _ _)) r p hnear
  have hκ : β / 2 ≤ ‖ν W‖ := by
    have h1 : ‖ν W - bOf lam r p ^ h‖ ≤ C₂ * δ := hrank.2.2
    have h2 : β ≤ ‖bOf lam r p ^ h‖ := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (by norm_num) hb h
    have h3 := norm_le_norm_add_norm_sub (ν W) (bOf lam r p ^ h)
    linarith
  have hκ0 : ν W ≠ 0 := norm_pos_iff.1 ((half_pos hβ0).trans_le hκ)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
  have he : 0 ≤ C₂ * δ := mul_nonneg hC₂.le hδ0
  obtain ⟨V, a, ⟨heq, hνV⟩, hVn, han, huniq⟩ := hsys E M ν W F (bOf lam r p) (C₂ * δ) hF1
    ((LinearMap.mkContinuous_norm_le _ hC₁.le _).trans hKC)
    ((LinearMap.mkContinuous_norm_le _ hC₁.le _).trans hKC)
    ((nmk _ _ hW (by positivity)).trans (le_max_right _ _))
    ((nmk _ _ hFb zero_le_one).trans hK1)
    (by
      rw [norm_inv, ← inv_div]
      exact inv_anti₀ (half_pos hβ0) hκ)
    hκ0 he heR
    (fun x => lp.norm_le_of_forall_le (mul_nonneg he (norm_nonneg _)) fun t => by
      have h1 := (hrank.1 x ‖x‖ (bdd x)).1 t
      change ‖((M ^ h) x : TState G h → ℂ) t - ν x * Wfun t‖ ≤ _
      rw [Mpow, mul_comm (ν x)]
      exact h1)
    (fun x => (hrank.1 x ‖x‖ (bdd x)).2)
    (lp.norm_le_of_forall_le he fun t => hrank.2.1 t)
    (mk f B hf) c
  have hfn : C * (‖mk f B hf‖ + ‖c‖) ≤ C * (B + ‖c‖) :=
    mul_le_mul_of_nonneg_left (add_le_add (nmk _ _ hf hB) le_rfl) hC.le
  refine ⟨V, a, ⟨⟨‖V‖, bdd V⟩, fun t => ?_, hνV⟩,
    fun t => (bdd V t).trans (hVn.trans hfn), han.trans hfn, fun V' a' hsol => ?_⟩
  · exact congrFun (congrArg (fun z : E => (z : TState G h → ℂ)) heq) t
  · obtain ⟨⟨B', hB'⟩, h1, h2⟩ := hsol
    have h3 := huniq (mk V' B' hB') a' (lp.ext (funext h1)) h2
    exact ⟨congrArg (fun z : E => (z : TState G h → ℂ)) h3.1, h3.2⟩

end StageB
end ArwLongrange
