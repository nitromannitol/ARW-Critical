/-
Line 938: the sum `H + J` of the cut rule tends to minus and plus infinity. The box
bound, on boxes placed along the line of the cut input, and the Borel-Cantelli lemma give that the
residuals grow more slowly than the input.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The response unit of a positive length is positive. -/
private lemma L10a2_qpos (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales}
    (hS : ScaleHyp 𝓜 lam b B κ q S) {l : ℝ} (hl : 0 < l) : 0 < q l := by
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.n_top
  have hm : Tendsto (fun j => (⌊l * S.n j⌋₊ : ℝ) / S.n j) atTop (𝓝 l) :=
    (tendsto_nat_floor_mul_div_atTop hl.le).comp hn
  have hQ := hS.conv (fun j => ⌊l * S.n j⌋₊) l hl hm
  have hlow : Tendsto (fun j => min (((⌊l * S.n j⌋₊ : ℝ) / S.n j) ^ B)
      (((⌊l * S.n j⌋₊ : ℝ) / S.n j) ^ b)) atTop (𝓝 (min (l ^ B) (l ^ b))) :=
    (hm.rpow_const (Or.inl hl.ne')).min (hm.rpow_const (Or.inl hl.ne'))
  have hle : min (l ^ B) (l ^ b) ≤ q l := by
    refine le_of_tendsto_of_tendsto hlow hQ ?_
    have h1 : ∀ᶠ j in atTop, 1 ≤ ⌊l * S.n j⌋₊ := by
      filter_upwards [(hn.const_mul_atTop hl).eventually_ge_atTop 1] with j hj
      exact Nat.le_floor (by exact_mod_cast hj)
    filter_upwards [h1, hS.n_top.eventually_ge_atTop 1] with j hj hj'
    have hQm := hS.pos j _ hj
    have hQn := hS.pos j _ hj'
    rcases le_total ⌊l * S.n j⌋₊ (S.n j) with h | h
    · exact (min_le_left _ _).trans (hS.ratio j _ _ hj h).1
    · refine (min_le_right _ _).trans ?_
      have hm0 : (0 : ℝ) < ⌊l * S.n j⌋₊ := by exact_mod_cast hj
      have hn0 : (0 : ℝ) < S.n j := by exact_mod_cast hj'
      have := inv_anti₀ (div_pos hQn hQm) (hS.ratio j _ _ hj' h).2
      rwa [inv_div, ← Real.inv_rpow (div_pos hn0 hm0).le, inv_div] at this
  exact lt_of_lt_of_le (lt_min (Real.rpow_pos_of_pos hl _) (Real.rpow_pos_of_pos hl _)) hle

private lemma L10a2_sum :
    Summable fun k : ℤ => Real.exp (-(2 * Real.log ((k.natAbs : ℝ) + 2))) := by
  have h : Summable fun n : ℕ => Real.exp (-(2 * Real.log ((n : ℝ) + 2))) := by
    have h0 : Summable fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2 :=
      (summable_nat_add_iff 2).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine h0.congr fun n => ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [show (2 : ℝ) * Real.log ((n : ℝ) + 2) = Real.log (((n : ℝ) + 2) ^ 2) by
        rw [Real.log_pow]; norm_num,
      Real.exp_neg, Real.exp_log (pow_pos hpos 2)]
    push_cast
    rw [one_div]
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using h
  · simpa using h

/-- Along a line of inputs that moves no faster than its parameter, the residuals are `o(s)`. -/
private lemma L10a2_grow {lam : Model} {S : Scales} {φ : ℕ → ℕ} {q : ℝ → ℝ} (r : Rep lam S φ)
    (hbox : BoxTailOf q r) (x y : ℚ) (hxy : x < y) (hq : 0 < q ((y : ℝ) - x))
    (e : ℝ → ℝ × ℝ)
    (he : ∀ s t : ℝ, |(e s).1 - (e t).1| ≤ |s - t| ∧ |(e s).2 - (e t).2| ≤ |s - t|) :
    ∀ᵐ ω ∂r.P, ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ s : ℝ, M ≤ |s| →
      bigger (resid (limF r) (limG r) x y (e s).1 (e s).2 ω) ≤ ε * |s| := by
  obtain ⟨C, hC, hb⟩ := hbox
  set Q : ℝ := q ((y : ℝ) - x) with hQ
  set L : ℝ := ((y : ℝ) - x) * Q with hLdef
  have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  have hL : 0 < L := mul_pos hl hq
  let t : ℤ → ℝ := fun k => 2 * Real.log ((k.natAbs : ℝ) + 2)
  have ht1 : ∀ k, 1 ≤ t k := by
    intro k
    have h2 : Real.log 2 ≤ Real.log ((k.natAbs : ℝ) + 2) :=
      Real.log_le_log two_pos (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have h3 := Real.log_two_gt_d9
    show 1 ≤ 2 * Real.log ((k.natAbs : ℝ) + 2)
    linarith
  let E : ℤ → Set r.Ω := fun k => {ω | ∃ a c : ℝ, |a - (e (k * L)).1| ≤ L ∧
    |c - (e (k * L)).2| ≤ L ∧ C * t k * Q < bigger (resid (limF r) (limG r) x y a c ω)}
  have hfin : ∀ᵐ ω ∂r.P, {k | ω ∈ E k}.Finite := by
    refine ae_finite_setOfPred_mem (ne_top_of_le_ne_top (L10a2_sum.tsum_ofReal_ne_top) ?_)
    exact ENNReal.tsum_le_tsum fun k => hb x y hxy _ _ _ (ht1 k)
  filter_upwards [hfin] with ω hω
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k : ℤ, ω ∈ E k → k.natAbs ≤ N :=
    ⟨hω.toFinset.sup Int.natAbs, fun k hk => Finset.le_sup (hω.mem_toFinset.2 hk)⟩
  set K : ℝ := 2 * C * Q with hK
  have hK0 : 0 < K := by positivity
  set n : ℝ := 2 * K / (ε * L) with hn
  have hn0 : 0 < n := by positivity
  set D : ℝ := 3 * ε * L / 2 + K * (Real.log n - 1) with hD
  refine ⟨max (((N : ℝ) + 2) * L) (2 * D / ε), fun s hs => ?_⟩
  have hsN : ((N : ℝ) + 2) * L ≤ |s| := le_trans (le_max_left _ _) hs
  have hsD : D ≤ ε * |s| / 2 := by
    have := le_trans (le_max_right _ _) hs
    rw [div_le_iff₀ hε] at this
    linarith
  set k : ℤ := ⌊s / L⌋ with hk
  have hk1 : (k : ℝ) * L ≤ s := (le_div_iff₀ hL).1 (Int.floor_le _)
  have hk2 : s < ((k : ℝ) + 1) * L := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one _)
  have hsk : |s - k * L| ≤ L := abs_le.2 ⟨by linarith, by linarith⟩
  have habs : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := Nat.cast_natAbs k |>.trans (Int.cast_abs ..)
  have hkL : |(k : ℝ) * L| = |(k : ℝ)| * L := by rw [abs_mul, abs_of_pos hL]
  have hlow : |s| ≤ (|(k : ℝ)| + 1) * L := by
    have := abs_sub_abs_le_abs_sub s (k * L)
    rw [add_one_mul, ← hkL]
    linarith
  have hup : |(k : ℝ)| * L ≤ |s| + L := by
    have := abs_sub_abs_le_abs_sub (k * L) s
    rw [abs_sub_comm, hkL] at this
    linarith
  have hkN : N < k.natAbs := by
    have h1 : ((N : ℝ) + 1) * L ≤ |(k : ℝ)| * L := by linarith
    have h2 := le_of_mul_le_mul_right h1 hL
    have h3 : (N : ℝ) < (k.natAbs : ℝ) := by rw [habs]; linarith
    exact_mod_cast h3
  have hnot : ω ∉ E k := fun h => absurd (hN k h) (not_le.2 hkN)
  have hbound : bigger (resid (limF r) (limG r) x y (e s).1 (e s).2 ω) ≤ C * t k * Q :=
    not_lt.1 fun h => hnot
      ⟨_, _, (he s (k * L)).1.trans hsk, (he s (k * L)).2.trans hsk, h⟩
  refine hbound.trans ?_
  set z : ℝ := |s| / L + 3 with hz
  have hz0 : 0 < z := by positivity
  have hkz : (k.natAbs : ℝ) + 2 ≤ z := by
    have : |(k : ℝ)| ≤ |s| / L + 1 := by
      rw [div_add_one hL.ne', le_div_iff₀ hL]
      exact hup
    rw [habs, hz]
    linarith
  have hlog : Real.log ((k.natAbs : ℝ) + 2) ≤ z / n + Real.log n - 1 := by
    have h1 := Real.log_le_log (by positivity) hkz
    have h2 := Real.log_le_sub_one_of_pos (div_pos hz0 hn0)
    rw [Real.log_div hz0.ne' hn0.ne'] at h2
    linarith
  have hKz : K * (z / n) = ε * |s| / 2 + 3 * ε * L / 2 := by
    rw [hn, hz]
    field_simp
  calc C * t k * Q = K * Real.log ((k.natAbs : ℝ) + 2) := by
        simp only [t, hK]; ring
    _ ≤ K * (z / n + Real.log n - 1) := mul_le_mul_of_nonneg_left hlog hK0.le
    _ = ε * |s| / 2 + D := by
        rw [add_sub_assoc, mul_add, hKz, hD]; ring
    _ ≤ ε * |s| := by linarith

theorem L10a2_holds (𝓜 : Set Model) : L10a2 𝓜 := by
  intro lam b B κ q S hS φ _ r hbox x w y hxw hwy a c
  have hl₁ : (0 : ℝ) < (w : ℝ) - x := sub_pos.2 (by exact_mod_cast hxw)
  have hl₂ : (0 : ℝ) < (y : ℝ) - w := sub_pos.2 (by exact_mod_cast hwy)
  have h1 := L10a2_grow r hbox x w hxw (L10a2_qpos 𝓜 hS hl₁) (fun s => (a, s))
    (fun s t => ⟨by simp, le_rfl⟩)
  have h2 := L10a2_grow r hbox w y hwy (L10a2_qpos 𝓜 hS hl₂) (fun s => (s, c))
    (fun s t => ⟨le_rfl, by simp⟩)
  filter_upwards [h1, h2] with ω h1 h2
  set m : ℝ := 1 / ((w : ℝ) - x) + 1 / ((y : ℝ) - w) with hm
  have hm0 : 0 < m := by positivity
  set d : ℝ := a / ((w : ℝ) - x) + c / ((y : ℝ) - w) with hd
  obtain ⟨M₁, hM₁⟩ := h1 (m / 4) (by positivity)
  obtain ⟨M₂, hM₂⟩ := h2 (m / 4) (by positivity)
  have key : ∀ s : ℝ, max M₁ M₂ ≤ |s| → |crossSum r x w y a c ω s - (s * m - d)| ≤ m / 2 * |s| := by
    intro s hs
    have e1 := hM₁ s (le_trans (le_max_left _ _) hs)
    have e2 := hM₂ s (le_trans (le_max_right _ _) hs)
    have hG : |limG r x w a s ω - (s - a) / ((w : ℝ) - x)| ≤ m / 4 * |s| :=
      (le_max_right _ _).trans e1
    have hF : |limF r w y s c ω - (s - c) / ((y : ℝ) - w)| ≤ m / 4 * |s| :=
      (le_max_left _ _).trans e2
    have hsplit : crossSum r x w y a c ω s - (s * m - d)
        = (limG r x w a s ω - (s - a) / ((w : ℝ) - x))
          + (limF r w y s c ω - (s - c) / ((y : ℝ) - w)) := by
      simp only [crossSum, hm, hd]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    linarith
  constructor
  · refine tendsto_atBot_mono' atBot (f₁ := fun s => s * (m / 2) - d) ?_
      (tendsto_atBot_add_const_right atBot (-d)
        (tendsto_id.atBot_mul_const (half_pos hm0)))
    filter_upwards [eventually_le_atBot (-max M₁ M₂), eventually_le_atBot (0 : ℝ)] with s hs hs0
    have h := (abs_le.1 (key s (by rw [abs_of_nonpos hs0]; linarith))).2
    rw [abs_of_nonpos hs0] at h
    linarith
  · refine tendsto_atTop_mono' atTop (f₁ := fun s => s * (m / 2) - d) ?_
      (tendsto_atTop_add_const_right atTop (-d)
        (tendsto_id.atTop_mul_const (half_pos hm0)))
    filter_upwards [eventually_ge_atTop (max M₁ M₂), eventually_ge_atTop (0 : ℝ)] with s hs hs0
    have h := (abs_le.1 (key s (by rwa [abs_of_nonneg hs0]))).1
    rw [abs_of_nonneg hs0] at h
    linarith

end ArwHyper
