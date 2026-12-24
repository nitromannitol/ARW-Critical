import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

/-!
Lines 523-526: the error at an input of the box from the errors at a lower and an upper anchor.
One real lemma is used for both responses, with the two inputs exchanged for the second one.
-/

namespace ArwHyper

/-- The comparison for one response. `Fn x y` is the response of the long interval at the own
input `x` and the opposite input `y`, `Fr` that of the short one, `k x y` the inside input. -/
theorem P1_DetStep_half (Fn Fr : ℤ → ℤ → ℝ) (k : ℤ → ℤ → ℤ) (n r : ℕ) (hrn : r ≤ n)
    (R1 R2 δ0 E1 E2 fr fn : ℝ) (hδ : 0 ≤ δ0)
    (hE : E1 + E2 < (R2 - 3 * R1 - 1) / (r + 1)) (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (anti : ∀ x v v', v ≤ v' → Fr x v' ≤ Fr x v)
    (loc : ∀ x y, Fr x (k x y) = Fn x y)
    (one : ∀ x y x' y', x ≤ x' → y ≤ y' → ∀ v ∈ [k x y, k x' y'],
      Fn x' y' - Fn x y ≤ Fr x' v - Fr x v)
    (box : ∀ x v : ℤ, |(x : ℝ)| ≤ R1 → |(v : ℝ) - (r + 1) * (fr - fn)| ≤ R2 →
      |Fr x v - ((x : ℝ) - v) / (r + 1) - fr| ≤ E2)
    (x y x0 y0 x1 y1 : ℤ) (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (dx0 : (x : ℝ) - x0 ≤ δ0) (dx1 : (x1 : ℝ) - x ≤ δ0) (dy0 : (y : ℝ) - y0 ≤ δ0)
    (dy1 : (y1 : ℝ) - y ≤ δ0)
    (bx0 : |(x0 : ℝ)| ≤ R1) (by0 : |(y0 : ℝ)| ≤ R1) (bx1 : |(x1 : ℝ)| ≤ R1)
    (by1 : |(y1 : ℝ)| ≤ R1)
    (e0 : |Fn x0 y0 - ((x0 : ℝ) - y0) / (n + 1) - fn| ≤ E1)
    (e1 : |Fn x1 y1 - ((x1 : ℝ) - y1) / (n + 1) - fn| ≤ E1) :
    |Fn x y - ((x : ℝ) - y) / (n + 1) - fn| ≤ E1 + 2 * E2 + 3 * δ0 / (r + 1) := by
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrn' : (r : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have : (r : ℝ) ≤ n := by exact_mod_cast hrn
    linarith
  have hR1 : (0 : ℝ) ≤ R1 := le_trans (abs_nonneg _) bx0
  have hE' : (E1 + E2) * (r + 1) < R2 - 3 * R1 - 1 := (lt_div_iff₀ hr).1 hE
  have hR2 : (1 : ℝ) ≤ R2 := by
    have : (0 : ℝ) ≤ (E1 + E2) * (r + 1) := by positivity
    linarith only [this, hE', hR1]
  -- the inside input of an anchor lies in the window
  have window : ∀ a c : ℤ, |(a : ℝ)| ≤ R1 → |(c : ℝ)| ≤ R1 →
      |Fn a c - ((a : ℝ) - c) / (n + 1) - fn| ≤ E1 →
      |(k a c : ℝ) - (r + 1) * (fr - fn)| ≤ R2 := by
    intro a c ha hc he
    have hac : |((a : ℝ) - c) / (n + 1)| ≤ 2 * R1 / (r + 1) := by
      have h2 : |(a : ℝ) - c| ≤ 2 * R1 := by
        have := abs_sub (a : ℝ) c
        linarith only [this, ha, hc]
      rw [abs_div, abs_of_pos hn]
      exact div_le_div₀ (by linarith only [hR1]) h2 hr hrn'
    have hac' := abs_le.1 hac
    have haa := abs_le.1 ha
    have he' := abs_le.1 he
    rw [abs_le]
    constructor
    · by_contra hcon
      rw [not_le] at hcon
      set p : ℝ := (r + 1) * (fr - fn) with hp
      set v : ℤ := ⌈p - R2⌉ with hv
      have hv1 : p - R2 ≤ (v : ℝ) := Int.le_ceil _
      have hv2 : (v : ℝ) < p - R2 + 1 := Int.ceil_lt_add_one _
      have hkv : k a c ≤ v := by
        have : (k a c : ℝ) < (v : ℝ) := by linarith only [hcon, hv1]
        exact le_of_lt (by exact_mod_cast this)
      have hb := abs_le.1 (box a v ha (by
        rw [abs_le]
        exact ⟨by linarith only [hv1], by linarith only [hv2, hR2]⟩))
      have hm := anti a _ _ hkv
      rw [loc] at hm
      have hq : (R2 - 1 + a) / (r + 1) + fn < ((a : ℝ) - v) / (r + 1) + fr := by
        have e : ((a : ℝ) - v) / (r + 1) + fr = ((a : ℝ) - v + p) / (r + 1) + fn := by
          rw [hp]; field_simp; ring
        rw [e]
        have : (R2 - 1 + a) / (r + 1) < ((a : ℝ) - v + p) / (r + 1) :=
          div_lt_div_of_pos_right (by linarith only [hv2]) hr
        linarith only [this]
      have hbig : (E1 + E2) < (R2 - 1 + a) / (r + 1) - 2 * R1 / (r + 1) := by
        rw [div_sub_div_same, lt_div_iff₀ hr]
        linarith only [hE', haa.1, hR1]
      linarith only [hbig, hq, hb.1, hm, he'.2, hac'.2]
    · by_contra hcon
      rw [not_le] at hcon
      set p : ℝ := (r + 1) * (fr - fn) with hp
      set v : ℤ := ⌊p + R2⌋ with hv
      have hv1 : (v : ℝ) ≤ p + R2 := Int.floor_le _
      have hv2 : p + R2 - 1 < (v : ℝ) := Int.sub_one_lt_floor _
      have hkv : v ≤ k a c := by
        have : (v : ℝ) < (k a c : ℝ) := by linarith only [hcon, hv1]
        exact le_of_lt (by exact_mod_cast this)
      have hb := abs_le.1 (box a v ha (by
        rw [abs_le]
        exact ⟨by linarith only [hv2, hR2], by linarith only [hv1]⟩))
      have hm := anti a _ _ hkv
      rw [loc] at hm
      have hq : ((a : ℝ) - v) / (r + 1) + fr < ((a : ℝ) - R2 + 1) / (r + 1) + fn := by
        have e : ((a : ℝ) - v) / (r + 1) + fr = ((a : ℝ) - v + p) / (r + 1) + fn := by
          rw [hp]; field_simp; ring
        rw [e]
        have : ((a : ℝ) - v + p) / (r + 1) < ((a : ℝ) - R2 + 1) / (r + 1) :=
          div_lt_div_of_pos_right (by linarith only [hv2]) hr
        linarith only [this]
      have hbig : (E1 + E2) < -(((a : ℝ) - R2 + 1) / (r + 1)) - 2 * R1 / (r + 1) := by
        rw [← neg_div, div_sub_div_same, lt_div_iff₀ hr]
        linarith only [hE', haa.2, hR1]
      linarith only [hbig, hq, hb.2, hm, he'.1, hac'.1]
  have bx : |(x : ℝ)| ≤ R1 := by
    have h1 := abs_le.1 bx0
    have h2 := abs_le.1 bx1
    have h3 : (x0 : ℝ) ≤ x := by exact_mod_cast hx0
    have h4 : (x : ℝ) ≤ x1 := by exact_mod_cast hx1
    exact abs_le.2 ⟨by linarith only [h1.1, h3], by linarith only [h2.2, h4]⟩
  have hδr : δ0 / (n + 1) ≤ δ0 / (r + 1) := div_le_div_of_nonneg_left hδ hr hrn'
  have hδr0 : 0 ≤ δ0 / (r + 1) := div_nonneg hδ hr.le
  have h3 : 3 * δ0 / (r + 1) = 3 * (δ0 / (r + 1)) := by ring
  have rx0 : (x0 : ℝ) ≤ x := by exact_mod_cast hx0
  have rx1 : (x : ℝ) ≤ x1 := by exact_mod_cast hx1
  have ry0 : (y0 : ℝ) ≤ y := by exact_mod_cast hy0
  have ry1 : (y : ℝ) ≤ y1 := by exact_mod_cast hy1
  rw [abs_le]
  constructor
  · -- lower bound, from the upper anchor
    have w := window x1 y1 bx1 by1 e1
    have h1 := one x y x1 y1 hx1 hy1 (k x1 y1) (by simp)
    rw [loc x1 y1] at h1
    have hb := abs_le.1 (box x (k x1 y1) bx w)
    have hb1 := abs_le.1 (box x1 (k x1 y1) bx1 w)
    rw [loc x1 y1] at hb1
    have hs : ((x : ℝ) - k x1 y1) / (r + 1)
        = ((x1 : ℝ) - k x1 y1) / (r + 1) - ((x1 : ℝ) - x) / (r + 1) := by ring
    have hs1 : ((x1 : ℝ) - x) / (r + 1) ≤ δ0 / (r + 1) := div_le_div_of_nonneg_right dx1 hr.le
    have ht : ((x : ℝ) - y) / (n + 1) - δ0 / (n + 1) ≤ ((x1 : ℝ) - y1) / (n + 1) := by
      rw [div_sub_div_same]
      exact div_le_div_of_nonneg_right (by linarith only [rx1, ry1, dy1]) hn.le
    have he := abs_le.1 e1
    linarith only [h1, hb.1, hb1.2, hs, hs1, ht, he.1, hδr, hδr0, h3]
  · -- upper bound, from the lower anchor
    have w := window x0 y0 bx0 by0 e0
    have h1 := one x0 y0 x y hx0 hy0 (k x0 y0) (by simp)
    rw [loc x0 y0] at h1
    have hb := abs_le.1 (box x (k x0 y0) bx w)
    have hb0 := abs_le.1 (box x0 (k x0 y0) bx0 w)
    rw [loc x0 y0] at hb0
    have hs : ((x : ℝ) - k x0 y0) / (r + 1)
        = ((x0 : ℝ) - k x0 y0) / (r + 1) + ((x : ℝ) - x0) / (r + 1) := by ring
    have hs1 : ((x : ℝ) - x0) / (r + 1) ≤ δ0 / (r + 1) := div_le_div_of_nonneg_right dx0 hr.le
    have ht : ((x0 : ℝ) - y0) / (n + 1) ≤ ((x : ℝ) - y) / (n + 1) + δ0 / (n + 1) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [rx0, ry0, dy0]) hn.le
    have he := abs_le.1 e0
    linarith only [h1, hb.2, hb0.1, hs, hs1, ht, he.2, hδr, hδr0, h3]

/-- The left output is the flux to the left across the first cut. -/
theorem P1_DetStep_cutL_zero (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ)
    (hm : 0 < m) : cutL h ω u m a c 0 = (outS h ω u m a c).1 := by
  simp [cutL, outS, hm]

/-- The right output is the flux to the right across the last cut. -/
theorem P1_DetStep_cutR_last (h : ℤ → ℤ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ)
    (hm : 0 < m) : cutR h ω u m a c m = (outS h ω u m a c).2 := by
  have h1 : m ≠ 0 := by omega
  have h2 : m - 1 < m := by omega
  simp [cutR, outS, h1, h2, hm]

theorem P1_DetStep_holds : P1_DetStep := by
  intro hRes hMono hOne ω hω lam n r hr1 hrn R1 R2 δ0 E1 E2 hδ hE1 hE2 hE boxF boxG
    a c a0 c0 a1 c1 ha0 ha1 hc0 hc1 da0 da1 dc0 dc1 ba0 bc0 ba1 bc1 e0 e1
  have hn : 0 < n := by omega
  have hr : 0 < r := by omega
  have hnr : n - (n - r) = r := by omega
  have e0' := max_le_iff.1 e0
  have e1' := max_le_iff.1 e1
  refine max_le ?_ ?_
  · refine P1_DetStep_half (fun x y => (respS 0 ω 0 n x y).1) (fun x v => (respS 0 ω 0 r x v).1)
      (fun x y => cutL 0 ω 0 n x y r) n r hrn R1 R2 δ0 E1 E2 (fmean lam r) (fmean lam n)
      hδ hE hE1 hE2 ?_ ?_ ?_ ?_ a c a0 c0 a1 c1 ha0 ha1 hc0 hc1 da0 da1 dc0 dc1
      ba0 bc0 ba1 bc1 e0'.1 e1'.1
    · intro x v v' hv
      have h1 := (hMono ω hω 0 0 r x x v v' le_rfl hv 0 (Nat.zero_le _)).2
      rw [P1_DetStep_cutL_zero _ _ _ _ _ _ hr, P1_DetStep_cutL_zero _ _ _ _ _ _ hr] at h1
      simp only [respS]
      exact_mod_cast (by omega : x - (outS 0 ω 0 r x v').1 ≤ x - (outS 0 ω 0 r x v).1)
    · intro x y
      have h1 := hRes ω hω 0 0 n x y 0 r (Nat.zero_le _) hrn
      have h2 := congrArg Prod.fst h1
      have h3 : cutR 0 ω 0 n x y 0 = x := by simp [cutR]
      simp only [Nat.cast_zero, add_zero, Nat.sub_zero, h3] at h2
      rw [P1_DetStep_cutL_zero _ _ _ _ _ _ hn] at h2
      simp only [respS, h2]
    · intro x y x' y' hx hy v hv
      exact (hOne ω hω 0 0 n r x x' y y' hrn hx hy).1 v hv
    · intro x v hx hv
      exact (max_le_iff.1 (boxF x v hx hv)).1
  · refine P1_DetStep_half (fun x y => (respS 0 ω 0 n y x).2)
      (fun x v => (respS 0 ω (0 + (n - r : ℕ)) r v x).2)
      (fun x y => cutR 0 ω 0 n y x (n - r)) n r hrn R1 R2 δ0 E1 E2 (gmean lam r) (gmean lam n)
      hδ hE hE1 hE2 ?_ ?_ ?_ ?_ c a c0 a0 c1 a1 hc0 hc1 ha0 ha1 dc0 dc1 da0 da1
      bc0 ba0 bc1 ba1 e0'.2 e1'.2
    · intro x v v' hv
      have h1 := (hMono ω hω 0 (0 + (n - r : ℕ)) r v v' x x hv le_rfl r le_rfl).1
      rw [P1_DetStep_cutR_last _ _ _ _ _ _ hr, P1_DetStep_cutR_last _ _ _ _ _ _ hr] at h1
      simp only [respS]
      exact_mod_cast (by omega : x - (outS 0 ω (0 + (n - r : ℕ)) r v' x).2
        ≤ x - (outS 0 ω (0 + (n - r : ℕ)) r v x).2)
    · intro x y
      have h1 := hRes ω hω 0 0 n y x (n - r) n (Nat.sub_le _ _) le_rfl
      have h2 := congrArg Prod.snd h1
      have h3 : cutL 0 ω 0 n y x n = x := by simp [cutL]
      simp only [hnr, h3] at h2
      rw [P1_DetStep_cutR_last _ _ _ _ _ _ hn] at h2
      simp only [respS, h2]
    · intro x y x' y' hx hy v hv
      exact (hOne ω hω 0 0 n r y y' x x' hrn hy hx).2 v hv
    · intro x v hx hv
      have h1 := (max_le_iff.1 (boxG v x hv hx)).2
      rw [zero_add]
      exact h1

end ArwHyper
