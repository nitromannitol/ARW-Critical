/-
The sites of a macroscopic interval and the scales for it: the number of sites of `(x, y]` at
level `j` is about `(y - x) n`, its response unit is about `q (y - x)` units of the level with
`q (y - x) > 0`, and the floor of a multiple of a diverging unit.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The number of sites of `(x, y]` at level `j`. -/
noncomputable def Scale_m (S : Scales) (j : ℕ) (x y : ℚ) : ℕ :=
  (⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋).toNat

lemma Scale_sites (S : Scales) (j : ℕ) (x y : ℚ) (h : x < y) :
    (S.n j : ℝ) * ((y : ℝ) - x) - 1 ≤ Scale_m S j x y ∧
      (Scale_m S j x y : ℝ) ≤ (S.n j : ℝ) * ((y : ℝ) - x) + 1 := by
  have hmono : ⌊(S.n j : ℚ) * x⌋ ≤ ⌊(S.n j : ℚ) * y⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _))
  have hm : (Scale_m S j x y : ℤ) = ⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋ :=
    Int.toNat_of_nonneg (by omega)
  have hm' : (Scale_m S j x y : ℝ)
      = (⌊(S.n j : ℚ) * y⌋ : ℝ) - (⌊(S.n j : ℚ) * x⌋ : ℝ) := by exact_mod_cast hm
  have key : ∀ z : ℚ, (S.n j : ℝ) * z - 1 ≤ (⌊(S.n j : ℚ) * z⌋ : ℝ) ∧
      (⌊(S.n j : ℚ) * z⌋ : ℝ) ≤ (S.n j : ℝ) * z := by
    intro z
    have h1 : (S.n j : ℚ) * z - 1 ≤ (⌊(S.n j : ℚ) * z⌋ : ℚ) := (Int.sub_one_lt_floor _).le
    have h2 : (⌊(S.n j : ℚ) * z⌋ : ℚ) ≤ (S.n j : ℚ) * z := Int.floor_le _
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain ⟨hx1, hx2⟩ := key x
  obtain ⟨hy1, hy2⟩ := key y
  constructor <;> rw [hm'] <;> linarith

/-- The scales along the subsequence for a macroscopic interval. -/
lemma Scale_scales (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (x y : ℚ) (hxy : x < y) :
    Tendsto (fun j => (Scale_m S (φ j) x y : ℝ) / S.n (φ j)) atTop (𝓝 ((y : ℝ) - x)) ∧
    Tendsto (fun j => Scale_m S (φ j) x y) atTop atTop ∧
    Tendsto (fun j => (S.n (φ j) : ℝ)) atTop atTop ∧
    Tendsto (fun j => S.unit (φ j)) atTop atTop ∧ 0 < q ((y : ℝ) - x) ∧
    Tendsto (fun j => S.Q (φ j) (Scale_m S (φ j) x y) / S.unit (φ j)) atTop
      (𝓝 (q ((y : ℝ) - x))) := by
  have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  set l : ℝ := (y : ℝ) - x with hldef
  have hB : 0 ≤ B := hS.b_pos.le.trans hS.b_le
  have hn : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.n_top
  have hn1 : ∀ᶠ j in atTop, (1 : ℝ) ≤ S.n j := hn.eventually_ge_atTop 1
  have hratio : Tendsto (fun j => (Scale_m S j x y : ℝ) / S.n j) atTop (𝓝 l) := by
    have h0 : Tendsto (fun j => ((S.n j : ℝ))⁻¹) atTop (𝓝 0) := hn.inv_tendsto_atTop
    have h1 := (tendsto_const_nhds (x := l)).sub h0
    have h2 := (tendsto_const_nhds (x := l)).add h0
    rw [sub_zero] at h1
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [hn1] with j hj
      have hpos : (0 : ℝ) < S.n j := one_pos.trans_le hj
      have h := (Scale_sites S j x y hxy).1
      rw [← hldef] at h
      rw [le_div_iff₀ hpos, sub_mul, inv_mul_cancel₀ hpos.ne']
      linarith
    · filter_upwards [hn1] with j hj
      have hpos : (0 : ℝ) < S.n j := one_pos.trans_le hj
      have h := (Scale_sites S j x y hxy).2
      rw [← hldef] at h
      rw [div_le_iff₀ hpos, add_mul, inv_mul_cancel₀ hpos.ne']
      linarith
  have hm : Tendsto (fun j => Scale_m S j x y) atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun j => (Scale_sites S j x y hxy).1) ?_)
    exact tendsto_atTop_add_const_right _ _ (hn.atTop_mul_const hl)
  have hu : Tendsto (fun j => S.unit j) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hS.low_top
    filter_upwards [hS.n_top.eventually_ge_atTop 1] with j hj
    have hpos : (0 : ℝ) < S.n j := by exact_mod_cast hj
    have h := (hS.ratio j 1 (S.n j) le_rfl hj).2
    have h1 : (((1 : ℕ) : ℝ) / S.n j) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
      rw [div_le_one hpos]
      exact_mod_cast hj
    exact (div_le_one (hS.pos j _ hj)).1 (h.trans h1)
  have hconv : Tendsto (fun j => S.Q j (Scale_m S j x y) / S.unit j) atTop (𝓝 (q l)) :=
    hS.conv (fun j => Scale_m S j x y) l hl hratio
  have hq : 0 < q l := by
    have hmin : 0 < min (l / 2) 1 := lt_min (by linarith) one_pos
    refine (Real.rpow_pos_of_pos hmin B).trans_le (ge_of_tendsto hconv ?_)
    filter_upwards [hm.eventually_ge_atTop 1, hS.n_top.eventually_ge_atTop 1,
      hratio.eventually (lt_mem_nhds (half_lt_self hl))] with j hm1 hnj hhalf
    have hnpos : (0 : ℝ) < S.n j := by exact_mod_cast hnj
    have hmpos : (0 : ℝ) < Scale_m S j x y := by exact_mod_cast hm1
    have hQn : 0 < S.unit j := hS.pos j _ hnj
    rcases le_total (Scale_m S j x y) (S.n j) with h | h
    · refine le_trans ?_ (hS.ratio j _ _ hm1 h).1
      exact Real.rpow_le_rpow hmin.le ((min_le_left _ _).trans hhalf.le) hB
    · have h1 := (hS.ratio j _ _ hnj h).2
      have h2 : ((S.n j : ℝ) / Scale_m S j x y) ^ b ≤ 1 := by
        refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
        rw [div_le_one hmpos]
        exact_mod_cast h
      have h3 : S.unit j ≤ S.Q j (Scale_m S j x y) :=
        (div_le_one (hS.pos j _ hm1)).1 (h1.trans h2)
      refine (Real.rpow_le_one hmin.le (min_le_right _ _) hB).trans ?_
      rwa [one_le_div hQn]
  exact ⟨hratio.comp hφ.tendsto_atTop, hm.comp hφ.tendsto_atTop, hn.comp hφ.tendsto_atTop,
    hu.comp hφ.tendsto_atTop, hq, hconv.comp hφ.tendsto_atTop⟩

lemma Scale_floor (D : ℕ → ℝ) (hD : Tendsto D atTop atTop) (z : ℝ) :
    Tendsto (fun j => (⌊D j * z⌋ : ℝ) / D j) atTop (𝓝 z) := by
  have h0 : Tendsto (fun j => (D j)⁻¹) atTop (𝓝 0) := hD.inv_tendsto_atTop
  have h1 := (tendsto_const_nhds (x := z)).sub h0
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, inv_mul_cancel₀ hj.ne', mul_comm]
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, mul_comm z]
    exact Int.floor_le _

end ArwHyper
