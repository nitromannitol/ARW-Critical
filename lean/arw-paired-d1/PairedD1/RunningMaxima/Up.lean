import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements

/-! `records:le:up`, lines 1317 to 1343. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

/-- The unit at any length is at least `min 1 r`. -/
lemma UpPiece_q_low {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {q : ℝ → ℝ} {κ : ℝ} (hU : Units P F G q κ) {r : ℝ}
    (hr : 0 < r) : min 1 r ≤ q r := by
  rcases le_total r 1 with h | h
  · have h1 := (hU.ratio r 1 hr h).1
    rw [hU.one, div_one, div_one] at h1
    refine (min_le_right _ _).trans (le_trans ?_ h1)
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ (11 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr h (by norm_num)
  · have h1 := (hU.ratio 1 r one_pos h).2
    rw [hU.one] at h1
    have hq : 0 < q r := hU.family.q_pos r hr
    have h2 : (1 / r) ^ (9 / 20 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) (by rw [div_le_one hr]; exact h) (by norm_num)
    have h3 : 1 / q r ≤ 1 := h1.trans h2
    rw [div_le_one hq] at h3
    exact (min_le_left _ _).trans h3

/-- The bound of `paths:eq:tail` at one interval `(0, y]`, centred at `0`, with a constant `C`. -/
def UpPiece_Good {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (q : ℝ → ℝ) (C t : ℝ) (y : ℚ)
    (ω : Ω) : Prop :=
  ∀ a c : ℝ, bigger (resid F G 0 y a c ω)
    ≤ C * q y * (t + Real.log (2 + (|a| + |c|) / ((y : ℝ) * q y)))

lemma UpPiece_good {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {q : ℝ → ℝ} {κ : ℝ} (hU : Units P F G q κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (y : ℚ), 0 < y → ∀ t : ℝ, 1 ≤ t →
      P {ω | ¬ UpPiece_Good F G q C t y ω} ≤ ENNReal.ofReal (C * Real.exp (-t)) := by
  obtain ⟨C, hC, h⟩ := hU.family.tail
  refine ⟨max C 1, le_max_right _ _, fun y hy t ht => ?_⟩
  refine le_trans (measure_mono fun ω hω => ?_)
    ((h 0 y hy 0 0 t ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le)))
  simp only [mem_ofPred_eq, UpPiece_Good, not_forall, not_le] at hω ⊢
  obtain ⟨a, c, hac⟩ := hω
  refine ⟨a, c, lt_of_le_of_lt ?_ hac⟩
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hq : 0 < q y := hU.family.q_pos _ hyR
  simp only [Rat.cast_zero, sub_zero]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le) ?_
  have : 0 ≤ Real.log (2 + (|a| + |c|) / ((y : ℝ) * q y)) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ (|a| + |c|) / ((y : ℝ) * q y) := by positivity
    linarith
  linarith

/-- On the good event the near response of the whole interval is polynomially bounded. -/
lemma UpPiece_size {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {q : ℝ → ℝ} {κ : ℝ} (hU : Units P F G q κ)
    (C : ℝ) (hC : 1 ≤ C) (M L : ℕ) (hL : 1 ≤ L) (hLC : C * (10 + 3 * M) + 8 ≤ L)
    (T : ℚ) (hT : 0 < T) (hT1 : (T : ℝ) ≤ (L : ℝ) ^ M) (hT2 : (T : ℝ)⁻¹ ≤ (L : ℝ) ^ M)
    (ω : Ω) (hg : UpPiece_Good F G q C L T ω) (a c : ℝ) (ha : |a| ≤ (L : ℝ) ^ M + 3)
    (hc : |c| ≤ (L : ℝ) ^ M + 3) : |F 0 T a c ω| ≤ (L : ℝ) ^ (2 * M + 2) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set p : ℝ := (L : ℝ) ^ M with hp
  have hp1 : 1 ≤ p := one_le_pow₀ hL1
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hq : 0 < q T := hU.family.q_pos _ hTR
  have hTinv : (1 : ℝ) / T ≤ p := by rwa [one_div]
  have hmin : 1 / p ≤ min 1 (T : ℝ) := by
    refine le_min ?_ ?_
    · rw [div_le_one (by positivity)]; exact hp1
    · rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hTR] at hTinv
      linarith
  have hqlow : 1 / p ≤ q T := hmin.trans (UpPiece_q_low hU hTR)
  have hqup : q T ≤ p := by
    refine (hU.le_sqrt _ hTR).trans ((Real.sqrt_le_sqrt hT1).trans ?_)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hD : 1 / ((T : ℝ) * q T) ≤ p ^ 2 := by
    have h1 : 1 / q T ≤ p := by
      rw [div_le_iff₀ hq]
      rw [div_le_iff₀ (by positivity)] at hqlow
      linarith
    have e : 1 / ((T : ℝ) * q T) = (1 / T) * (1 / q T) := by field_simp
    rw [e, sq]
    exact mul_le_mul hTinv h1 (by positivity) (by positivity)
  have harg : 2 + (|a| + |c|) / ((T : ℝ) * q T) ≤ 10 * (L : ℝ) ^ (3 * M) := by
    have h1 : (|a| + |c|) / ((T : ℝ) * q T) ≤ 8 * p * p ^ 2 := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (by linarith) hD (by positivity) (by positivity)
    have h2 : (L : ℝ) ^ (3 * M) = p ^ 3 := by rw [hp, ← pow_mul, mul_comm]
    have h3 : 1 ≤ p ^ 3 := one_le_pow₀ hp1
    rw [h2]
    nlinarith
  have hlog : Real.log (2 + (|a| + |c|) / ((T : ℝ) * q T)) ≤ 9 + 3 * M * L := by
    have h0 : (0 : ℝ) < 2 + (|a| + |c|) / ((T : ℝ) * q T) := by positivity
    refine (Real.log_le_log h0 harg).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    have h2 := Real.log_le_self (show (0 : ℝ) ≤ L by positivity)
    have h3 : ((3 * M : ℕ) : ℝ) * Real.log L ≤ ((3 * M : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    push_cast at h3 ⊢
    linarith
  have hres : |F 0 T a c ω - (a - c) / T| ≤ C * p * ((10 + 3 * M) * L) := by
    have h1 := (le_max_left _ _).trans (hg a c)
    simp only [resid, Rat.cast_zero, sub_zero] at h1
    refine h1.trans ?_
    have hlog0 : 0 ≤ Real.log (2 + (|a| + |c|) / ((T : ℝ) * q T)) := by
      refine Real.log_nonneg ?_
      have : 0 ≤ (|a| + |c|) / ((T : ℝ) * q T) := by positivity
      linarith
    have h2 : (L : ℝ) + Real.log (2 + (|a| + |c|) / ((T : ℝ) * q T)) ≤ (10 + 3 * M) * L := by
      nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hqup (by linarith)) h2
      (by positivity) (by positivity)
  have hlin : |(a - c) / (T : ℝ)| ≤ 8 * p * p := by
    rw [abs_div, abs_of_pos hTR, div_eq_mul_one_div]
    refine mul_le_mul ?_ hTinv (by positivity) (by positivity)
    exact (abs_sub a c).trans (by linarith)
  have htot : |F 0 T a c ω| ≤ C * p * ((10 + 3 * M) * L) + 8 * p * p := by
    have h1 := abs_add_le (F 0 T a c ω - (a - c) / T) ((a - c) / T)
    rw [sub_add_cancel] at h1
    exact h1.trans (add_le_add hres hlin)
  have e : (L : ℝ) ^ (2 * M + 2) = L * (p * p * L) := by
    rw [hp]; ring
  rw [e]
  refine htot.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hLC (by positivity)))
  have h1 : C * p * ((10 + 3 * M) * L) ≤ C * (10 + 3 * M) * (p * p * L) := by
    have : p * L ≤ p * p * L :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hp1) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left this
      (show (0 : ℝ) ≤ C * (10 + 3 * M) by positivity)
    linarith
  have h2 : 8 * p * p ≤ 8 * (p * p * L) := by
    have : p * p ≤ p * p * L := le_mul_of_one_le_right (by positivity) hL1
    linarith
  linarith

/-- A rational strictly below `x`, within `1 / (n + 1)`. -/
lemma UpPiece_below (x : ℝ) :
    ∃ u : ℕ → ℚ, (∀ n, (u n : ℝ) < x) ∧ (∀ n, x - 1 < u n) ∧
      Tendsto (fun n => (u n : ℝ)) atTop (𝓝[<] x) := by
  have h : ∀ n : ℕ, ∃ u : ℚ, x - 1 / ((n : ℝ) + 1) < u ∧ (u : ℝ) < x := fun n =>
    exists_rat_btwn (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  choose u h1 h2 using h
  refine ⟨u, h2, fun n => ?_, ?_⟩
  · have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    have := h1 n
    linarith
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall h2⟩
    have h0 : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 (x - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
      (fun n => (h1 n).le) (fun n => (h2 n).le)

/-- An increase bound at rational inputs passes to all inputs, by continuity from below in one
input at a time. -/
lemma UpPiece_extend (f : ℝ → ℝ → ℝ) (R E p : ℝ)
    (hcont : ∀ a c : ℝ, Tendsto (fun c' => f a c') (𝓝[<] c) (𝓝 (f a c)) ∧
      Tendsto (fun a' => f a' c) (𝓝[<] a) (𝓝 (f a c)))
    (hrat : ∀ a c a' c' : ℚ, |(a : ℝ)| ≤ p + 3 → |(c : ℝ)| ≤ p + 3 → |(a' : ℝ)| ≤ p + 3 →
      |(c' : ℝ)| ≤ p + 3 → a ≤ a' → c ≤ c' → f a' c' - f a c ≤ ((a' : ℝ) - a) / R + E)
    (a c a' c' : ℝ) (ha : |a| ≤ p + 2) (hc : |c| ≤ p + 2) (ha' : |a'| ≤ p + 2)
    (hc' : |c'| ≤ p + 2) (haa : a ≤ a') (hcc : c ≤ c') :
    f a' c' - f a c ≤ (a' - a) / R + E := by
  have hbd : ∀ (x y : ℝ), |x| ≤ p + 2 → x - 1 < y → y < x → |y| ≤ p + 3 := by
    intro x y hx h1 h2
    have h3 := abs_le.1 hx
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨u, hu, hu1, hut⟩ := UpPiece_below a
  obtain ⟨v, hv, hv1, hvt⟩ := UpPiece_below c
  obtain ⟨u', hu', hu1', hut'⟩ := UpPiece_below a'
  obtain ⟨v', hv', hv1', hvt'⟩ := UpPiece_below c'
  -- the lower point fixed at rationals below `(a, c)`
  have key : ∀ n m : ℕ, f a' c' - f (u n) (v m) ≤ (a' - u n) / R + E := by
    intro n m
    have h2 : ∀ᶠ k in atTop, f a' (v' k) - f (u n) (v m) ≤ (a' - u n) / R + E := by
      have hk : ∀ᶠ k in atTop, (v m : ℝ) < v' k :=
        (hvt'.mono_right nhdsWithin_le_nhds).eventually_const_lt ((hv m).trans_le hcc)
      filter_upwards [hk] with k hk
      have h3 : ∀ᶠ i in atTop, f (u' i) (v' k) - f (u n) (v m) ≤ ((u' i : ℝ) - u n) / R + E := by
        have hi : ∀ᶠ i in atTop, (u n : ℝ) < u' i :=
          (hut'.mono_right nhdsWithin_le_nhds).eventually_const_lt ((hu n).trans_le haa)
        filter_upwards [hi] with i hi
        exact hrat (u n) (v m) (u' i) (v' k) (hbd a _ ha (hu1 n) (hu n))
          (hbd c _ hc (hv1 m) (hv m)) (hbd a' _ ha' (hu1' i) (hu' i))
          (hbd c' _ hc' (hv1' k) (hv' k)) (by exact_mod_cast hi.le) (by exact_mod_cast hk.le)
      refine le_of_tendsto_of_tendsto (((hcont a' (v' k)).2.comp hut').sub_const _) ?_ h3
      exact (((hut'.mono_right nhdsWithin_le_nhds).sub_const _).div_const _).add_const _
    exact le_of_tendsto (((hcont a' c').1.comp hvt').sub_const _) h2
  have key2 : ∀ m : ℕ, f a' c' - f a (v m) ≤ (a' - a) / R + E := by
    intro m
    refine le_of_tendsto_of_tendsto (b := (atTop : Filter ℕ)) ?_ ?_
      (Eventually.of_forall fun n => key n m)
    · exact tendsto_const_nhds.sub ((hcont a (v m)).2.comp hut)
    · exact ((tendsto_const_nhds.sub (hut.mono_right nhdsWithin_le_nhds)).div_const _).add_const _
  exact le_of_tendsto (tendsto_const_nhds.sub ((hcont a c).1.comp hvt))
    (Eventually.of_forall key2)

set_option maxHeartbeats 1000000 in
theorem UpPiece_holds : UpPiece := by
  intro Ω _ P _ F G q κ hU
  obtain ⟨C, hC, hgood⟩ := UpPiece_good hU
  have hC0 : (0 : ℝ) < C := by linarith
  constructor
  swap
  · -- the size
    intro M
    refine ⟨C, 2 * M + 2, max 1 ⌈C * (10 + 3 * M) + 8⌉₊, hC0, fun L hL T hT hT1 hT2 => ?_⟩
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
    have hLC : C * (10 + 3 * M) + 8 ≤ L :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hL)
    refine le_trans (measure_mono fun ω hω => ?_) (hgood T hT L (by exact_mod_cast hL1))
    obtain ⟨a, c, ha, hc, h⟩ := hω
    intro hg
    exact absurd (UpPiece_size hU C hC M L hL1 hLC T hT hT1 hT2 ω hg a c (by linarith)
      (by linarith)) (not_le.2 h)
  · -- the increase
    intro M
    set K2 : ℝ := 2 * (10 + C + 2 * C ^ 2) with hK2
    set K3 : ℝ := K2 + 2 * M + 9 with hK3
    have hK20 : 0 ≤ K2 := by positivity
    have hK31 : 1 ≤ K3 := by
      have := Nat.cast_nonneg (α := ℝ) M
      linarith
    refine ⟨2 * C * K3, max 1 ⌈C * (10 + 3 * M) + 8⌉₊, by positivity,
      fun L hL T hT hT1 hT2 r hr hrT => ?_⟩
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
    have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hLC : C * (10 + 3 * M) + 8 ≤ L :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hL)
    have hrT' : r < T := lt_of_lt_of_le hrT (by linarith)
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hq : 0 < q r := hU.family.q_pos _ hrR
    have hprob : P {ω | ¬ UpPiece_Good F G q C L T ω} + P {ω | ¬ UpPiece_Good F G q C L r ω}
        ≤ ENNReal.ofReal (2 * C * K3 * Real.exp (-(L : ℝ))) := by
      refine (add_le_add (hgood T hT L hL1R) (hgood r hr L hL1R)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : C * 1 ≤ C * K3 := mul_le_mul_of_nonneg_left hK31 hC0.le
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(L : ℝ))).le
      linarith
    refine le_trans (le_trans (measure_mono_ae ?_) (measure_union_le _ _)) hprob
    have hcut : ∀ᵐ ω ∂P, ∀ a c : ℚ, ∃ z : ℝ,
        IsGLB {s : ℝ | 0 ≤ G 0 r a s ω + F r T s c ω} z ∧ G 0 r a z ω + F r T z c ω = 0 ∧
        F 0 T a c ω = F 0 r a z ω := by
      rw [ae_all_iff]
      intro a
      rw [ae_all_iff]
      intro c
      filter_upwards [hU.family.cutCont 0 r T hr hrT' a c] with ω hω
      obtain ⟨z, h1, h2, h3, -⟩ := hω
      exact ⟨z, h1, h2, h3⟩
    filter_upwards [hcut, hU.family.opposite 0 r hr, hU.family.opposite r T hrT',
      hU.family.sepCont 0 T hT] with ω hcutω hop1 hop2 hsc hmem
    by_contra hbad
    rw [mem_union, not_or] at hbad
    have hgT : UpPiece_Good F G q C L T ω := not_not.1 hbad.1
    have hgr : UpPiece_Good F G q C L r ω := not_not.1 hbad.2
    obtain ⟨a, c, a', c', ha, hc, ha', hc', haa, hcc, hlt⟩ := hmem
    refine absurd hlt (not_lt.2 ?_)
    refine UpPiece_extend (fun a c => F 0 T a c ω) r
      (2 * C * K3 * Real.sqrt r * (L + Real.log (2 + 1 / (r : ℝ)))) ((L : ℝ) ^ M)
      (fun a c => ⟨(hsc a c).1.fst_nhds, (hsc a c).2.fst_nhds⟩) ?_ a c a' c' ha hc ha' hc' haa hcc
    intro a1 c1 a2 c2 ha1 hc1 ha2 hc2 h12 hc12
    have h12R : (a1 : ℝ) ≤ a2 := by exact_mod_cast h12
    have hc12R : (c1 : ℝ) ≤ c2 := by exact_mod_cast hc12
    obtain ⟨z1, hg1, -, hF1⟩ := hcutω a1 c1
    obtain ⟨z2, hg2, -, hF2⟩ := hcutω a2 c2
    -- the cut input increases with the exterior inputs
    have hz : z1 ≤ z2 := by
      refine hg2.mono hg1 fun s hs => ?_
      have h1 : G 0 r a2 s ω ≤ G 0 r a1 s ω := hop1.2 s h12R
      have h2 : F r T s c2 ω ≤ F r T s c1 ω := hop2.1 s hc12R
      have h3 : 0 ≤ G 0 r a2 s ω + F r T s c2 ω := hs
      show 0 ≤ G 0 r a1 s ω + F r T s c1 ω
      linarith
    have hsize : |F 0 T a1 c1 ω| ≤ (L : ℝ) ^ (2 * M + 2) :=
      UpPiece_size hU C hC M L hL1 hLC T hT hT1 hT2 ω hgT a1 c1 ha1 hc1
    set p : ℝ := (L : ℝ) ^ M with hp
    have hp1 : 1 ≤ p := one_le_pow₀ hL1R
    set w : ℝ := (L : ℝ) ^ (2 * M + 2) with hw
    have hw1 : 1 ≤ w := one_le_pow₀ hL1R
    have hpw : p ≤ w := pow_le_pow_right₀ hL1R (by omega)
    have hLw : (L : ℝ) ≤ w := by
      calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ w := pow_le_pow_right₀ hL1R (by omega)
    set ρ : ℝ := 2 + 1 / (r : ℝ) with hρ
    have hρ2 : 2 ≤ ρ := by
      have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
      linarith
    have hlogρ : 0 ≤ Real.log ρ := Real.log_nonneg (by linarith)
    set D : ℝ := (r : ℝ) * q r with hD
    have hD0 : 0 < D := mul_pos hrR hq
    have hqinv : 1 / q r ≤ ρ := by
      rw [div_le_iff₀ hq]
      have h1 := UpPiece_q_low hU hrR
      rcases le_total (r : ℝ) 1 with h | h
      · rw [min_eq_right h] at h1
        have h2 : ρ * r ≤ ρ * q r := mul_le_mul_of_nonneg_left h1 (by linarith)
        have h3 : ρ * r = 2 * r + 1 := by rw [hρ]; field_simp
        linarith
      · rw [min_eq_left h] at h1
        have h2 : ρ * 1 ≤ ρ * q r := mul_le_mul_of_nonneg_left h1 (by linarith)
        linarith
    have hrinv : 1 / (r : ℝ) ≤ ρ := by rw [hρ]; linarith
    have hDinv : 1 / D ≤ ρ ^ 2 := by
      have e : 1 / D = (1 / (r : ℝ)) * (1 / q r) := by rw [hD]; field_simp
      rw [e, sq]
      exact mul_le_mul hrinv hqinv (by positivity) (by linarith)
    have hres : ∀ x : ℝ, |F 0 r x z1 ω - (x - z1) / r|
        ≤ C * q r * (L + Real.log (2 + (|x| + |z1|) / D)) := by
      intro x
      have h1 := (le_max_left _ _).trans (hgr x z1)
      simpa only [resid, Rat.cast_zero, sub_zero] using h1
    set X : ℝ := (|(a1 : ℝ)| + |z1|) / D with hX
    have hX0 : 0 ≤ X := by positivity
    -- the bound for the cut input
    have hXbd : X ≤ K2 * (w * ρ ^ 2) := by
      set U : ℝ := F 0 r a1 z1 ω - ((a1 : ℝ) - z1) / r with hUdef
      have hUbd : |U| ≤ C * q r * (L + Real.log (2 + X)) := hres a1
      have hz1 : z1 = a1 + r * (U - F 0 T a1 c1 ω) := by
        rw [hUdef, hF1]
        field_simp
        ring
      have hz1abs : |z1| ≤ |(a1 : ℝ)| + r * |F 0 T a1 c1 ω| + r * |U| := by
        have h1 : |z1| ≤ |(a1 : ℝ)| + |r * (U - F 0 T a1 c1 ω)| := by
          conv_lhs => rw [hz1]
          exact abs_add_le _ _
        rw [abs_mul, abs_of_pos hrR] at h1
        have h2 := mul_le_mul_of_nonneg_left (abs_sub U (F 0 T a1 c1 ω)) hrR.le
        linarith
      have hX1 : X ≤ (2 * |(a1 : ℝ)| + r * |F 0 T a1 c1 ω|) / D + C * (L + Real.log (2 + X)) := by
        have h1 : |(a1 : ℝ)| + |z1| ≤ (2 * |(a1 : ℝ)| + r * |F 0 T a1 c1 ω|)
            + C * (L + Real.log (2 + X)) * D := by
          have h2 := mul_le_mul_of_nonneg_left hUbd hrR.le
          have h3 : r * (C * q r * (L + Real.log (2 + X)))
              = C * (L + Real.log (2 + X)) * D := by rw [hD]; ring
          linarith
        have h4 := div_le_div_of_nonneg_right h1 hD0.le
        have e : ∀ Q E : ℝ, (Q + E * D) / D = Q / D + E := fun Q E => by
          rw [add_div, mul_div_cancel_right₀ _ hD0.ne']
        exact h4.trans_eq (e _ _)
      have hA : (2 * |(a1 : ℝ)| + r * |F 0 T a1 c1 ω|) / D ≤ 9 * (w * ρ ^ 2) := by
        rw [add_div]
        have h1 : 2 * |(a1 : ℝ)| / D ≤ 8 * (w * ρ ^ 2) := by
          rw [div_eq_mul_one_div]
          have h2 : 2 * |(a1 : ℝ)| ≤ 8 * w := by linarith
          have h3 := mul_le_mul h2 hDinv (by positivity) (by positivity)
          linarith
        have h4 : r * |F 0 T a1 c1 ω| / D ≤ w * ρ ^ 2 := by
          have e : r * |F 0 T a1 c1 ω| / D = |F 0 T a1 c1 ω| * (1 / q r) := by
            rw [hD]; field_simp
          rw [e]
          refine mul_le_mul hsize (hqinv.trans ?_) (by positivity) (by positivity)
          exact le_self_pow₀ (by linarith only [hρ2]) two_ne_zero
        linarith only [h1, h4]
      have habs : C * Real.log (2 + X) ≤ (2 + X) / 2 + 2 * C ^ 2 := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < (2 + X) / (2 * C) by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at h1
        have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * C by positivity)
        have h3 : Real.log (2 + X) ≤ (2 + X) / (2 * C) + 2 * C := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hC0.le
        have e : C * ((2 + X) / (2 * C) + 2 * C) = (2 + X) / 2 + 2 * C ^ 2 := by
          field_simp
        linarith
      have hwρ : 1 ≤ w * ρ ^ 2 := one_le_mul_of_one_le_of_one_le hw1 (one_le_pow₀ (by linarith))
      have hCL : C * L ≤ C * (w * ρ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (hLw.trans ?_) hC0.le
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      have hC2 : 2 * C ^ 2 * 1 ≤ 2 * C ^ 2 * (w * ρ ^ 2) :=
        mul_le_mul_of_nonneg_left hwρ (by positivity)
      rw [hK2]
      linarith only [hX1, hA, habs, hCL, hC2, hwρ]
    -- the two residuals at the cut input
    have hfin : ∀ x : ℝ, |x| ≤ p + 3 → |F 0 r x z1 ω - (x - z1) / r|
        ≤ C * K3 * Real.sqrt r * (L + Real.log ρ) := by
      intro x hx
      have h1 : (|x| + |z1|) / D ≤ (K2 + 4) * (w * ρ ^ 2) := by
        have h2 : (|x| + |z1|) / D ≤ |x| / D + X := by
          rw [hX, ← add_div]
          refine div_le_div_of_nonneg_right ?_ hD0.le
          have := abs_nonneg (a1 : ℝ)
          linarith
        have h3 : |x| / D ≤ 4 * (w * ρ ^ 2) := by
          rw [div_eq_mul_one_div]
          have h4 : |x| ≤ 4 * w := by linarith
          have h5 := mul_le_mul h4 hDinv (by positivity) (by positivity)
          linarith
        linarith
      have h6 : Real.log (2 + (|x| + |z1|) / D)
          ≤ K2 + 6 + (2 * M + 2) * L + 2 * Real.log ρ := by
        have hwρ : 1 ≤ w * ρ ^ 2 := one_le_mul_of_one_le_of_one_le hw1 (one_le_pow₀ (by linarith))
        have h7 : 2 + (|x| + |z1|) / D ≤ (K2 + 6) * (w * ρ ^ 2) := by linarith
        refine (Real.log_le_log (by positivity) h7).trans ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), hw, Real.log_pow, Real.log_pow]
        have h8 := Real.log_le_self (show (0 : ℝ) ≤ K2 + 6 by positivity)
        have h9 := Real.log_le_self (show (0 : ℝ) ≤ L by positivity)
        have h10 : ((2 * M + 2 : ℕ) : ℝ) * Real.log L ≤ ((2 * M + 2 : ℕ) : ℝ) * L :=
          mul_le_mul_of_nonneg_left h9 (by positivity)
        push_cast at h10 ⊢
        linarith
      have h11 : (L : ℝ) + Real.log (2 + (|x| + |z1|) / D) ≤ K3 * (L + Real.log ρ) := by
        have h12 : (K2 + 6) * 1 ≤ (K2 + 6) * (L : ℝ) :=
          mul_le_mul_of_nonneg_left hL1R (by positivity)
        have h13 : 2 * Real.log ρ ≤ K3 * Real.log ρ := by
          refine mul_le_mul_of_nonneg_right ?_ hlogρ
          have := Nat.cast_nonneg (α := ℝ) M
          linarith
        have e : K3 * (L + Real.log ρ)
            = (K2 + 6) * L + (2 * M + 3) * L + K3 * Real.log ρ := by rw [hK3]; ring
        linarith
      have hlog0 : 0 ≤ Real.log (2 + (|x| + |z1|) / D) := by
        refine Real.log_nonneg ?_
        have : 0 ≤ (|x| + |z1|) / D := by positivity
        linarith
      refine (hres x).trans ?_
      have hsq : q r ≤ Real.sqrt r := hU.le_sqrt _ hrR
      have h14 := mul_le_mul (mul_le_mul_of_nonneg_left hsq hC0.le) h11
        (by positivity) (by positivity)
      refine h14.trans_eq ?_
      ring
    have hstep : F 0 r a2 z2 ω ≤ F 0 r a2 z1 ω := hop1.1 a2 hz
    have h2 := (abs_le.1 (hfin a2 ha2)).2
    have h1 := (abs_le.1 (hfin a1 ha1)).1
    have e : ((a2 : ℝ) - z1) / r - ((a1 : ℝ) - z1) / r = ((a2 : ℝ) - a1) / r := by ring
    show F 0 T a2 c2 ω - F 0 T a1 c1 ω ≤ _
    rw [hF2, hF1]
    linarith

end ArwHyper.RunningMaxima
