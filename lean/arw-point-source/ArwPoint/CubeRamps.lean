/-
Ramp functions which approximate the indicator of a box, and membership of a lattice point in a
translated cube read at a fine scale.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ArwDensity ArwMonotonicity
open scoped Topology

namespace ArwPoint.CubeRamp

/-- `0` up to `0`, `1` from `1` on, linear between. -/
noncomputable def ramp (t : ℝ) : ℝ := max 0 (min 1 t)

lemma ramp_nonneg (t : ℝ) : 0 ≤ ramp t := le_max_left _ _

lemma ramp_le_one (t : ℝ) : ramp t ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ramp_of_one_le {t : ℝ} (ht : 1 ≤ t) : ramp t = 1 := by
  rw [ramp, min_eq_left ht, max_eq_right zero_le_one]

lemma ramp_of_nonpos {t : ℝ} (ht : t ≤ 0) : ramp t = 0 :=
  max_eq_left ((min_le_right _ _).trans ht)

lemma continuous_ramp : Continuous ramp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The signed distance of `t` to the outside of `(a, b)`. -/
noncomputable def depth (a b t : ℝ) : ℝ := min (t - a) (b - t)

noncomputable def inside {d : ℕ} (a b : Fin d → ℝ) (δ : ℝ) (x : E d) : ℝ :=
  ∏ i, ramp (depth (a i) (b i) (x i) / δ)

noncomputable def near {d : ℕ} (a b : Fin d → ℝ) (δ : ℝ) (x : E d) : ℝ :=
  ∑ i, ramp (2 - |depth (a i) (b i) (x i)| / δ)

lemma continuous_depth {d : ℕ} (a b : Fin d → ℝ) (i : Fin d) :
    Continuous fun x : E d => depth (a i) (b i) (x i) :=
  ((PiLp.continuous_apply 2 _ i).sub continuous_const).min
    (continuous_const.sub (PiLp.continuous_apply 2 _ i))

lemma continuous_inside {d : ℕ} (a b : Fin d → ℝ) (δ : ℝ) : Continuous (inside a b δ) :=
  continuous_finsetProd _ fun i _ => continuous_ramp.comp ((continuous_depth a b i).div_const δ)

lemma continuous_near {d : ℕ} (a b : Fin d → ℝ) (δ : ℝ) : Continuous (near a b δ) :=
  continuous_finsetSum _ fun i _ =>
    continuous_ramp.comp (continuous_const.sub ((continuous_depth a b i).abs.div_const δ))

lemma inside_mem {d : ℕ} (a b : Fin d → ℝ) (δ : ℝ) (x : E d) :
    0 ≤ inside a b δ x ∧ inside a b δ x ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => ramp_nonneg _,
    Finset.prod_le_one₀ (fun _ _ => ramp_nonneg _) fun _ _ => ramp_le_one _⟩

lemma near_mem {d : ℕ} (a b : Fin d → ℝ) (δ : ℝ) (x : E d) :
    0 ≤ near a b δ x ∧ near a b δ x ≤ d :=
  ⟨Finset.sum_nonneg fun _ _ => ramp_nonneg _,
    (Finset.sum_le_sum fun _ _ => ramp_le_one _).trans (by simp)⟩

/-- The indicator of a box whose faces are within `δ / 2` of `a`, `b` differs from `inside` by at
most `near`. -/
lemma error_le {d : ℕ} {a b α β : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hα : ∀ i, |α i - a i| < δ / 2) (hβ : ∀ i, |β i - b i| < δ / 2) (x : E d)
    [Decidable (∀ i, α i ≤ x i ∧ x i < β i)] :
    |(if ∀ i, α i ≤ x i ∧ x i < β i then (1 : ℝ) else 0) - inside a b δ x| ≤ near a b δ x := by
  have hdiff : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |u - v| ≤ 1 := fun u v h1 h2 h3 h4 =>
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hu : (0 : ℝ) ≤ (if ∀ i, α i ≤ x i ∧ x i < β i then (1 : ℝ) else 0) ∧
      (if ∀ i, α i ≤ x i ∧ x i < β i then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  by_cases h : ∃ i, |depth (a i) (b i) (x i)| < δ
  · obtain ⟨i, hi⟩ := h
    have h1 : ramp (2 - |depth (a i) (b i) (x i)| / δ) = 1 := by
      refine ramp_of_one_le ?_
      have : |depth (a i) (b i) (x i)| / δ ≤ 1 := (div_le_one hδ).mpr hi.le
      linarith
    refine (hdiff _ _ hu.1 hu.2 (inside_mem a b δ x).1 (inside_mem a b δ x).2).trans ?_
    rw [← h1]
    exact Finset.single_le_sum (f := fun j => ramp (2 - |depth (a j) (b j) (x j)| / δ))
      (fun _ _ => ramp_nonneg _) (Finset.mem_univ i)
  · push Not at h
    refine le_of_eq_of_le ?_ (near_mem a b δ x).1
    rw [abs_eq_zero, sub_eq_zero]
    by_cases hin : ∀ i, δ ≤ depth (a i) (b i) (x i)
    · have h1 : ∀ i, α i ≤ x i ∧ x i < β i := by
        intro i
        have h2 := le_min_iff.mp (hin i)
        have h3 := abs_lt.mp (hα i)
        have h4 := abs_lt.mp (hβ i)
        exact ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h4.1]⟩
      rw [ite_eq_left h1]
      symm
      exact Finset.prod_eq_one fun i _ => ramp_of_one_le ((one_le_div hδ).mpr (hin i))
    · push Not at hin
      obtain ⟨i, hi⟩ := hin
      have h1 : depth (a i) (b i) (x i) ≤ -δ := by
        rcases le_abs'.mp (h i) with h' | h'
        · exact h'
        · exact absurd h' (not_le.mpr hi)
      have h2 : ¬ ∀ i, α i ≤ x i ∧ x i < β i := by
        intro hc
        have h3 := abs_lt.mp (hα i)
        have h4 := abs_lt.mp (hβ i)
        rcases min_le_iff.mp h1 with h5 | h5
        · linarith [(hc i).1, h3.1]
        · linarith [(hc i).2, h4.2]
      rw [ite_eq_right h2]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) (ramp_of_nonpos ?_)
      exact div_nonpos_of_nonpos_of_nonneg (h1.trans (by linarith)) hδ.le

/-- A face clamped to `[-B, B]`, as a real number. -/
noncomputable def clamp (B : ℝ) (e : EReal) : ℝ :=
  (max (min e (B : EReal)) (-B : ℝ)).toReal

lemma clamp_coe (B t : ℝ) : clamp B (t : EReal) = max (min t B) (-B) := by
  rw [clamp, ← EReal.coe_strictMono.monotone.map_min, ← EReal.coe_strictMono.monotone.map_max,
    EReal.toReal_coe]

lemma tendsto_clamp {B : ℝ} {f : ℕ → ℝ} {e : EReal}
    (h : Tendsto (fun k => (f k : EReal)) atTop (𝓝 e)) :
    Tendsto (fun k => max (min (f k) B) (-B)) atTop (𝓝 (clamp B e)) := by
  have h1 : Tendsto (fun k => max (min (f k : EReal) (B : EReal)) ((-B : ℝ) : EReal)) atTop
      (𝓝 (max (min e (B : EReal)) ((-B : ℝ) : EReal))) :=
    (h.min tendsto_const_nhds).max tendsto_const_nhds
  have h2 : max (min e (B : EReal)) ((-B : ℝ) : EReal) ≠ ⊤ := by
    refine ne_of_lt (max_lt ((min_le_right _ _).trans_lt (EReal.coe_lt_top _))
      (EReal.coe_lt_top _))
  have h3 : max (min e (B : EReal)) ((-B : ℝ) : EReal) ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe _).trans_le (le_max_right _ _))
  refine ((EReal.tendsto_toReal h2 h3).comp h1).congr fun k => ?_
  exact clamp_coe B (f k)

lemma lt_clamp_iff {B t : ℝ} (ht : |t| < B) (e : EReal) :
    (e < (t : EReal) ↔ clamp B e < t) ∧ ((t : EReal) < e ↔ t < clamp B e) := by
  have h := abs_lt.mp ht
  have hB : 0 ≤ B := (abs_nonneg t).trans ht.le
  induction e using EReal.rec with
  | bot =>
    have e1 : clamp B ⊥ = -B := by
      rw [clamp, min_eq_left bot_le, max_eq_right bot_le, EReal.toReal_coe]
    simp [e1, h.1, h.1.le]
  | coe s =>
    rw [clamp_coe B s, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, max_lt_iff, min_lt_iff,
      lt_max_iff, lt_min_iff]
    constructor
    · constructor
      · exact fun hs => ⟨Or.inl hs, h.1⟩
      · rintro ⟨hs | hs, -⟩
        · exact hs
        · exact absurd hs (not_lt.mpr h.2.le)
    · constructor
      · exact fun hs => Or.inl ⟨hs, h.2⟩
      · rintro (⟨hs, -⟩ | hs)
        · exact hs
        · exact absurd hs (not_lt.mpr h.1.le)
  | top =>
    have e1 : clamp B ⊤ = B := by
      have hle : ((-B : ℝ) : EReal) ≤ (B : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
      rw [clamp, min_eq_right le_top, max_eq_left hle, EReal.toReal_coe]
    simp [e1, h.2, h.2.le]

/-- Membership in a translated cube, for a point `y / R` of the box of half side `B`. -/
lemma mem_shift_iff {d : ℕ} {B : ℝ} {R n : ℕ} (hR : (0 : ℝ) < R) (z y : Site d)
    (hy : ∀ i, |(y i : ℝ) / R| < B) :
    y ∈ ArwDensity.shift d z (cube d n) ↔
      ∀ i, max (min ((z i : ℝ) / R) B) (-B) ≤ (y i : ℝ) / R ∧
        (y i : ℝ) / R < max (min (((z i : ℝ) + n) / R) B) (-B) := by
  have h1 : y ∈ ArwDensity.shift d z (cube d n) ↔ ∀ i, z i ≤ y i ∧ y i < z i + n := by
    rw [ArwDensity.shift, Finset.mem_map_equiv, cube, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    rw [Finset.mem_Ico]
    change (0 ≤ y i + -z i ∧ y i + -z i < n) ↔ _
    omega
  rw [h1]
  refine forall_congr' fun i => and_congr ?_ ?_
  · have h := abs_lt.mp (hy i)
    have e1 : z i ≤ y i ↔ (z i : ℝ) / R ≤ (y i : ℝ) / R := by
      rw [div_le_div_iff_of_pos_right hR, Int.cast_le]
    rw [e1, max_le_iff, min_le_iff]
    constructor
    · exact fun hz => ⟨Or.inl hz, h.1.le⟩
    · rintro ⟨hz | hz, -⟩
      · exact hz
      · exact absurd hz (not_le.mpr h.2)
  · have h := abs_lt.mp (hy i)
    have e1 : y i < z i + n ↔ (y i : ℝ) / R < ((z i : ℝ) + n) / R := by
      rw [div_lt_div_iff_of_pos_right hR]
      exact_mod_cast Iff.rfl
    rw [e1, lt_max_iff, lt_min_iff]
    constructor
    · exact fun hz => Or.inl ⟨hz, h.2⟩
    · rintro (⟨hz, -⟩ | hz)
      · exact hz
      · exact absurd hz (not_lt.mpr h.1.le)

end ArwPoint.CubeRamp
