/-
The limit at the scale of the radial error: the rescaled functions stay within a constant of `(d₊)²/2`.
-/
import AlignedRotor.LimitParts
import AlignedRotor.ChartEquation
import AlignedRotor.Growth
import AlignedRotor.Process

namespace AlignedRotor

open LaplacianGrowth Filter Set MeasureTheory Metric Topology

namespace Close

/-- The frame point has norm `r - D d`, up to at most `(D t)² / r`. -/
lemma norm_frame {r D : ℝ} {ν z : ℂ} (hν : ‖ν‖ = 1) (h : 0 < r - D * z.im) :
    r - D * z.im ≤ ‖frame r D ν z‖ ∧
      ‖frame r D ν z‖ ≤ r - D * z.im + (D * z.re) ^ 2 / (2 * (r - D * z.im)) := by
  have e : ‖frame r D ν z‖ ^ 2 = (r - D * z.im) ^ 2 + (D * z.re) ^ 2 := by
    rw [frame, norm_mul, hν, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  set A := r - D * z.im with hA
  have hn := norm_nonneg (frame r D ν z)
  constructor
  · refine le_of_sq_le_sq ?_ hn
    rw [e]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · refine le_of_sq_le_sq ?_ (by positivity)
    have k : (A + (D * z.re) ^ 2 / (2 * A)) ^ 2
        = A ^ 2 + (D * z.re) ^ 2 + ((D * z.re) ^ 2 / (2 * A)) ^ 2 := by
      field_simp
      ring
    rw [e, k]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- `P` at radius `r (1 - u)` is `r² u² / 2` up to `r² |u|³`. -/
lemma radial_near {r : ℝ} (hr : 0 < r) {w : ℂ} (hu : |(r - ‖w‖) / r| ≤ 1 / 2) :
    |radial r w - r ^ 2 * ((r - ‖w‖) / r) ^ 2 / 2| ≤ r ^ 2 * |(r - ‖w‖) / r| ^ 3 := by
  set u := (r - ‖w‖) / r with hudef
  have hw : ‖w‖ = r * (1 - u) := by rw [hudef]; field_simp; ring
  have hu1 : |u| < 1 := lt_of_le_of_lt hu (by norm_num)
  have h1u : 0 < 1 - u := by have := (abs_lt.1 hu1).2; linarith
  have hlog : Real.log (r / ‖w‖) = -Real.log (1 - u) := by
    rw [hw, div_mul_cancel_left₀ hr.ne', Real.log_inv]
  have tay := Real.abs_log_sub_add_sum_range_le hu1 2
  have s : ∑ i ∈ Finset.range 2, u ^ (i + 1) / ((i : ℝ) + 1) = u + u ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    ring
  rw [s] at tay
  have e : radial r w - r ^ 2 * u ^ 2 / 2 = -(r ^ 2 / 2) * (u + u ^ 2 / 2 + Real.log (1 - u)) := by
    unfold radial
    rw [hlog, hw]
    ring
  have b : |u| ^ (2 + 1) / (1 - |u|) ≤ 2 * |u| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have p : (0 : ℝ) ≤ |u| ^ 3 := by positivity
    have := mul_nonneg p (by linarith : (0 : ℝ) ≤ 1 - 2 * |u|)
    norm_num
    nlinarith
  rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2 / 2)]
  refine (mul_le_mul_of_nonneg_left (tay.trans b) (by positivity)).trans_eq ?_
  ring

lemma toC_sub' (x y : Z2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

/-- Far outside the circle the interpolant of the odometer vanishes. -/
lemma interp_far (G : Agg) (w : ℂ) (hw : G.r + G.D ≤ ‖w‖) : interp G.U w = 0 := by
  have h := Chart.abs_interp_sub_le G.U w 0 0 fun x hx => by
    have hv : G.v x = 0 := by
      by_contra c
      have hA := (deviationBasic_holds G).2.2.1 x (Nat.pos_of_ne_zero c)
      have h1 := (deviationBasic_holds G).1 x hA
      rw [Chart.norm_toC_zd] at h1
      have h2 := norm_sub_norm_le w (toC x)
      rw [norm_sub_rev] at h2
      linarith
    simp [Agg.U, hv]
  simpa using h

/-- Within a few multiples of `D` of the circle the interpolant is at most a constant times `D²`. -/
lemma interp_near {Cq : ℝ} {n₀ : ℕ} (hq : ∀ n : ℕ, n₀ ≤ n → ∀ (A : Set Z2) (v : Z2 → ℕ),
      Stack.IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
        ∀ x y : Z2, v y = 0 → 3 * zdNorm (x - y) + 10 < zdNorm y → (v x : ℝ) / 4 ≤ Cq * zdNorm (x - y) ^ 2)
    (G : Agg) (hn : n₀ ≤ G.n) (hDr : 100 * G.D ≤ G.r) (w : ℂ) (h1 : G.r - 3 * G.D ≤ ‖w‖)
    (h2 : ‖w‖ ≤ G.r + 2 * G.D) : |interp G.U w| ≤ 36 * |Cq| * G.D ^ 2 := by
  have hD : 100 ≤ G.D := Limit.hundred_le_D G
  have hw0 : 0 < ‖w‖ := by linarith
  -- a site without a departure, just outside, in the direction of `w`
  set N := G.r + 2 * G.D + 2 with hN
  set p : ℂ := ((N / ‖w‖ : ℝ) : ℂ) * w with hp
  have hpn : ‖p‖ = N := by
    rw [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hw0.le),
      div_mul_cancel₀ _ hw0.ne']
  have hpw : ‖p - w‖ = N - ‖w‖ := by
    have e : p - w = ((N / ‖w‖ - 1 : ℝ) : ℂ) * w := by rw [hp]; push_cast; ring
    have k : 0 ≤ N / ‖w‖ - 1 := by
      rw [sub_nonneg, one_le_div hw0]; linarith
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg k, sub_mul, div_mul_cancel₀ _ hw0.ne', one_mul]
  set y : Z2 := siteOf p with hy
  have hyp : ‖toC y - p‖ ≤ 1 := by
    have a : |(toC y - p).re| ≤ 1 / 2 := by
      have e : (toC y - p).re = (⌊p.re + 1 / 2⌋ : ℝ) - p.re := by simp [hy, siteOf, toC]
      rw [e, abs_le]
      have := Int.floor_le (p.re + 1 / 2)
      have := Int.lt_floor_add_one (p.re + 1 / 2)
      constructor <;> linarith
    have b : |(toC y - p).im| ≤ 1 / 2 := by
      have e : (toC y - p).im = (⌊p.im + 1 / 2⌋ : ℝ) - p.im := by simp [hy, siteOf, toC]
      rw [e, abs_le]
      have := Int.floor_le (p.im + 1 / 2)
      have := Int.lt_floor_add_one (p.im + 1 / 2)
      constructor <;> linarith
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hyn : G.r + G.D + 1 ≤ ‖toC y‖ := by
    have := norm_sub_norm_le p (toC y)
    rw [norm_sub_rev, hpn] at this
    linarith
  have hvy : G.v y = 0 := by
    by_contra c
    have hA := (deviationBasic_holds G).2.2.1 y (Nat.pos_of_ne_zero c)
    have h3 := (deviationBasic_holds G).1 y hA
    rw [Chart.norm_toC_zd] at h3
    linarith
  have h := Chart.abs_interp_sub_le G.U w 0 (36 * |Cq| * G.D ^ 2) fun x hx => by
    have hxy : zdNorm (x - y) ≤ 6 * G.D := by
      rw [Chart.norm_toC_zd, toC_sub']
      have e : toC x - toC y = (toC x - w) + (w - p) + (p - toC y) := by ring
      rw [e]
      refine (norm_add₃_le).trans ?_
      rw [norm_sub_rev w p, norm_sub_rev p (toC y), hpw]
      linarith
    have hfar : 3 * zdNorm (x - y) + 10 < zdNorm y := by
      rw [Chart.norm_toC_zd y]
      linarith
    have hb := hq G.n hn G.A G.v G.isAgg x y hvy hfar
    have h0 : (0 : ℝ) ≤ (G.v x : ℝ) / 4 := by positivity
    have z0 : 0 ≤ zdNorm (x - y) := by rw [Chart.norm_toC_zd]; exact norm_nonneg _
    rw [sub_zero]
    unfold Agg.U
    rw [abs_of_nonneg h0]
    refine hb.trans ?_
    refine (mul_le_mul_of_nonneg_right (le_abs_self Cq) (sq_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z0 hxy 2) (abs_nonneg Cq)).trans_eq ?_
    ring
  simpa using h

end Close

open Close in
set_option maxHeartbeats 800000 in
/-- The bound `|f_D - (d₊)²/2| ≤ M` with one `M` for all points. -/
theorem LimitClose_holds : LimitClose := by
  intro C G ν hB hb
  obtain ⟨Cq, n₀, hq⟩ := quadraticGrowth_holds alignedStack_isRotorStack_holds
  refine ⟨|C| + 36 * |Cq| + 6, fun z => ?_⟩
  set d := z.im with hd
  set t := z.re with ht
  set K : ℝ := 1 + t ^ 2 + d ^ 2 with hK
  have hK1 : 1 ≤ K := by
    rw [hK]; nlinarith [sq_nonneg t, sq_nonneg d]
  have hK0 : 0 < K := by linarith
  -- what holds for all large indices
  have small : ∀ᶠ k in atTop, (G k).D / (G k).r < 1 / (100 * K) :=
    hB.small.eventually_lt_const (by positivity)
  have big : ∀ᶠ k in atTop, (n₀ : ℝ) + 1 < (G k).D := hB.large.eventually_gt_atTop _
  have facts : ∀ᶠ k in atTop, 100 * K * (G k).D ≤ (G k).r ∧ n₀ ≤ (G k).n := by
    filter_upwards [small, big] with k h1 h2
    have hr := Limit.r_pos (G k)
    rw [div_lt_div_iff₀ hr (by positivity), one_mul] at h1
    have h3 : 100 * K * (G k).D ≤ (G k).r := by linarith
    refine ⟨h3, ?_⟩
    have hD := Limit.hundred_le_D (G k)
    have h4 : (G k).D ≤ (G k).r := by
      refine le_trans ?_ h3
      exact le_mul_of_one_le_left (by linarith) (by nlinarith)
    have hn : ((G k).n : ℝ) = Real.pi * (G k).r ^ 2 := by
      unfold Agg.r
      rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) Real.pi_pos.le)]
      field_simp
    have h5 : (n₀ : ℝ) ≤ (G k).n := by
      rw [hn]
      have r1 : 1 ≤ (G k).r := by linarith
      have r2 : (G k).r ≤ (G k).r ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi)
        (sq_nonneg (G k).r)
      linarith
    exact_mod_cast h5
  have hM0 : 0 ≤ |C| + 36 * |Cq| + 6 := by positivity
  rcases lt_or_ge d (-1) with hd1 | hd1
  · -- below depth -1 both sides vanish
    filter_upwards [facts] with k hk
    have hD := Limit.hundred_le_D (G k)
    have hr := Limit.r_pos (G k)
    have hpos : 0 < (G k).r - (G k).D * z.im := by
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (G k).D) (by linarith : z.im ≤ 0)
      linarith
    have hN := (norm_frame (hB.unit k) hpos).1
    have hfar : (G k).r + (G k).D ≤ ‖frame (G k).r (G k).D (ν k) z‖ := by
      have := mul_le_mul_of_nonneg_left (by linarith : z.im ≤ -1) (by linarith : 0 ≤ (G k).D)
      linarith
    have h0 : rescaled (G k) (ν k) z = 0 := by rw [rescaled, interp_far _ _ hfar, zero_div]
    rw [h0, max_eq_right (by linarith : z.im ≤ 0)]
    simpa using hM0
  rcases le_or_gt d 3 with hd3 | hd3
  · -- near the circle: the growth from a site without departures
    filter_upwards [facts] with k hk
    have hD := Limit.hundred_le_D (G k)
    have hr := Limit.r_pos (G k)
    have hDK : (G k).D ≤ K * (G k).D := le_mul_of_one_le_left (by linarith) hK1
    have h100 : 100 * (G k).D ≤ (G k).r := by linarith [hk.1]
    have dlo := mul_le_mul_of_nonneg_left hd1 (by linarith : 0 ≤ (G k).D)
    have dhi := mul_le_mul_of_nonneg_left hd3 (by linarith : 0 ≤ (G k).D)
    rw [hd] at dlo dhi
    have hpos : (G k).r / 2 ≤ (G k).r - (G k).D * z.im := by linarith
    obtain ⟨n1, n2⟩ := norm_frame (hB.unit k) (lt_of_lt_of_le (by linarith) hpos)
    have ht2 : ((G k).D * z.re) ^ 2 / (2 * ((G k).r - (G k).D * z.im)) ≤ (G k).D := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (G k).D * t ^ 2 ≤ (G k).r := by
        have : (G k).D * t ^ 2 ≤ (G k).D * K :=
          mul_le_mul_of_nonneg_left (by rw [hK]; nlinarith [sq_nonneg d]) (by linarith)
        linarith [hk.1]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ (G k).D)
      have h3 := mul_le_mul_of_nonneg_left (by linarith : (G k).r ≤ 2 * ((G k).r - (G k).D * z.im))
        (by linarith : 0 ≤ (G k).D)
      rw [ht] at h2
      nlinarith
    have hb1 := interp_near (hq) (G k) hk.2 h100 (frame (G k).r (G k).D (ν k) z) (by linarith) (by linarith)
    have hres : |rescaled (G k) (ν k) z| ≤ 36 * |Cq| := by
      rw [rescaled, abs_div, abs_of_pos (by positivity : 0 < (G k).D ^ 2), div_le_iff₀ (by positivity)]
      exact hb1
    have hF : |max z.im 0 ^ 2 / 2| ≤ 6 := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : max z.im 0 ≤ 3 := max_le (hd ▸ hd3) (by norm_num)
      have h2 : max z.im 0 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
      linarith
    refine (abs_sub _ _).trans ?_
    linarith [abs_nonneg C]
  · -- deeper inside: the bound in the chart, and the size of `P`
    have hbR := hb d
    have dpos : 0 < d := by linarith
    -- `q = (r - |Z|) / D` tends to `d`
    set N : ℕ → ℝ := fun k => ‖frame (G k).r (G k).D (ν k) z‖ with hNdef
    have geom : ∀ᶠ k in atTop, 0 ≤ N k - ((G k).r - (G k).D * d) ∧
        N k - ((G k).r - (G k).D * d) ≤ (G k).D * (t ^ 2 * ((G k).D / (G k).r)) ∧
        (G k).D * d ≤ (G k).r / 100 ∧ (G k).D * d ^ 2 ≤ (G k).r / 100 ∧ (G k).D * t ^ 2 ≤ (G k).r / 100 := by
      filter_upwards [facts] with k hk
      have hD := Limit.hundred_le_D (G k)
      have hr := Limit.r_pos (G k)
      have h2 : (G k).D * d ^ 2 ≤ (G k).r / 100 := by
        have : (G k).D * d ^ 2 ≤ (G k).D * K :=
          mul_le_mul_of_nonneg_left (by rw [hK]; nlinarith [sq_nonneg t]) (by linarith)
        linarith [hk.1]
      have h3 : (G k).D * t ^ 2 ≤ (G k).r / 100 := by
        have : (G k).D * t ^ 2 ≤ (G k).D * K :=
          mul_le_mul_of_nonneg_left (by rw [hK]; nlinarith [sq_nonneg d]) (by linarith)
        linarith [hk.1]
      have h1 : (G k).D * d ≤ (G k).r / 100 :=
        le_trans (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)) h2
      have hpos : (G k).r / 2 ≤ (G k).r - (G k).D * z.im := by
        rw [← hd]; linarith
      obtain ⟨n1, n2⟩ := norm_frame (hB.unit k) (lt_of_lt_of_le (by linarith) hpos)
      have e : ((G k).D * z.re) ^ 2 / (2 * ((G k).r - (G k).D * z.im))
          ≤ (G k).D * (t ^ 2 * ((G k).D / (G k).r)) := by
        have le1 : ((G k).D * z.re) ^ 2 / (2 * ((G k).r - (G k).D * z.im)) ≤ ((G k).D * z.re) ^ 2 / (G k).r :=
          div_le_div_of_nonneg_left (sq_nonneg _) hr (by linarith)
        refine le1.trans_eq ?_
        rw [← ht]
        ring
      refine ⟨?_, ?_, h1, h2, h3⟩
      · simp only [hNdef, hd]; linarith
      · simp only [hNdef]; rw [hd]; linarith
    have q : Tendsto (fun k => ((G k).r - N k) / (G k).D) atTop (nhds d) := by
      have e0 : Tendsto (fun k => (N k - ((G k).r - (G k).D * d)) / (G k).D) atTop (nhds 0) := by
        have up : Tendsto (fun k => t ^ 2 * ((G k).D / (G k).r)) atTop (nhds 0) := by
          simpa using hB.small.const_mul (t ^ 2)
        refine squeeze_zero' ?_ ?_ up
        · filter_upwards [geom] with k hk
          have := Limit.hundred_le_D (G k)
          exact div_nonneg hk.1 (by linarith)
        · filter_upwards [geom] with k hk
          have := Limit.hundred_le_D (G k)
          rw [div_le_iff₀ (by linarith), mul_comm _ (G k).D]
          exact hk.2.1
      have := (tendsto_const_nhds (x := d)).sub e0
      rw [sub_zero] at this
      refine this.congr fun k => ?_
      have : (G k).D ≠ 0 := by
        have := Limit.hundred_le_D (G k)
        linarith
      field_simp
      ring
    have uq : ∀ k, ((G k).r - N k) / (G k).r = ((G k).r - N k) / (G k).D * ((G k).D / (G k).r) := by
      intro k
      have : (G k).D ≠ 0 := by
        have := Limit.hundred_le_D (G k)
        linarith
      rw [div_mul_div_cancel₀ this]
    have u0 : Tendsto (fun k => ((G k).r - N k) / (G k).r) atTop (nhds 0) := by
      have := q.mul hB.small
      rw [mul_zero] at this
      exact this.congr fun k => (uq k).symm
    have uhalf : ∀ᶠ k in atTop, |((G k).r - N k) / (G k).r| ≤ 1 / 2 := by
      have := u0.abs
      rw [abs_zero] at this
      exact this.eventually_le_const (by norm_num)
    have P : Tendsto (fun k => radial (G k).r (frame (G k).r (G k).D (ν k) z) / (G k).D ^ 2) atTop
        (nhds (d ^ 2 / 2)) := by
      have main : Tendsto (fun k => (((G k).r - N k) / (G k).D) ^ 2 / 2) atTop (nhds (d ^ 2 / 2)) :=
        (q.pow 2).div_const 2
      have err : Tendsto (fun k => radial (G k).r (frame (G k).r (G k).D (ν k) z) / (G k).D ^ 2
          - (((G k).r - N k) / (G k).D) ^ 2 / 2) atTop (nhds 0) := by
        have up : Tendsto (fun k => |((G k).r - N k) / (G k).D| ^ 3 * ((G k).D / (G k).r)) atTop (nhds 0) := by
          have := (q.abs.pow 3).mul hB.small
          rwa [mul_zero] at this
        refine squeeze_zero_norm' ?_ up
        filter_upwards [uhalf] with k hk
        have hr := Limit.r_pos (G k)
        have hD : 0 < (G k).D := by linarith [Limit.hundred_le_D (G k)]
        have h := radial_near hr (w := frame (G k).r (G k).D (ν k) z) hk
        have e1 : radial (G k).r (frame (G k).r (G k).D (ν k) z) / (G k).D ^ 2
              - (((G k).r - N k) / (G k).D) ^ 2 / 2
            = (radial (G k).r (frame (G k).r (G k).D (ν k) z)
                - (G k).r ^ 2 * (((G k).r - N k) / (G k).r) ^ 2 / 2) / (G k).D ^ 2 := by
          field_simp
        have e2 : (G k).r ^ 2 * |((G k).r - N k) / (G k).r| ^ 3 / (G k).D ^ 2
            = |((G k).r - N k) / (G k).D| ^ 3 * ((G k).D / (G k).r) := by
          rw [abs_div, abs_div, abs_of_pos hr, abs_of_pos hD]
          field_simp
        rw [Real.norm_eq_abs, e1, abs_div, abs_of_pos (by positivity : 0 < (G k).D ^ 2), ← e2]
        exact div_le_div_of_nonneg_right h (by positivity)
      have := err.add main
      rw [zero_add] at this
      refine this.congr fun k => ?_
      ring
    have Pnear : ∀ᶠ k in atTop,
        |radial (G k).r (frame (G k).r (G k).D (ν k) z) / (G k).D ^ 2 - d ^ 2 / 2| ≤ 1 := by
      filter_upwards [Metric.tendsto_nhds.1 P 1 one_pos] with k hk
      rw [Real.dist_eq] at hk
      exact hk.le
    filter_upwards [facts, geom, hbR, Pnear] with k hk hg hw hP
    have hD := Limit.hundred_le_D (G k)
    have hr := Limit.r_pos (G k)
    obtain ⟨g1, g2, g3, g4, g5⟩ := hg
    set w := frame (G k).r (G k).D (ν k) z with hwdef
    have hNk : N k = ‖w‖ := rfl
    rw [hNk] at g1 g2
    have ha : (G k).a = (G k).r - 2 * (G k).D := rfl
    have h100 : 100 * (G k).D ≤ (G k).r := by
      have : (G k).D ≤ K * (G k).D := le_mul_of_one_le_left (by linarith) hK1
      linarith [hk.1]
    have ha0 : 0 < (G k).a := by rw [ha]; linarith
    have hw0 : 0 < ‖w‖ := by linarith
    have he : ‖w‖ - ((G k).r - (G k).D * d) ≤ (G k).D / 100 := by
      refine g2.trans ?_
      have : t ^ 2 * ((G k).D / (G k).r) ≤ 1 / 100 := by
        rw [← mul_div_assoc, div_le_iff₀ hr, mul_comm]
        linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ (G k).D)
      linarith
    have d3 := mul_le_mul_of_nonneg_left hd3.le (by linarith : 0 ≤ (G k).D)
    have gap : (G k).D / 2 ≤ (G k).a - ‖w‖ := by rw [ha]; linarith
    set y : ℂ := (((G k).a / ‖w‖ : ℝ) : ℂ) * w with hy
    set h : ℝ := (G k).a * Real.log ((G k).a / ‖w‖) with hh
    have hyn : ‖y‖ = (G k).a := by
      rw [hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ha0.le hw0.le),
        div_mul_cancel₀ _ hw0.ne']
    have hch : chart (G k).a y 0 h = w := by
      have e : (Complex.I * ((0 : ℝ) : ℂ) - (h : ℂ)) / ((G k).a : ℂ) = ((-Real.log ((G k).a / ‖w‖) : ℝ) : ℂ) := by
        have : ((G k).a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
        rw [hh]
        push_cast
        field_simp
        ring
      unfold chart
      rw [e, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (div_pos ha0 hw0), hy, mul_comm,
        ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (div_pos ha0 hw0).ne', Complex.ofReal_one, one_mul]
    have hlo : (G k).D / 2 ≤ h := by
      have l := Real.one_sub_inv_le_log_of_pos (div_pos ha0 hw0)
      have := mul_le_mul_of_nonneg_left l ha0.le
      have e : (G k).a * (1 - ((G k).a / ‖w‖)⁻¹) = (G k).a - ‖w‖ := by
        rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ ha0.ne']
      linarith
    have hhi : h ≤ d * (G k).D := by
      have l := Real.log_le_sub_one_of_pos (div_pos ha0 hw0)
      have l2 := mul_le_mul_of_nonneg_left l ha0.le
      refine l2.trans ?_
      have e : (G k).a * ((G k).a / ‖w‖ - 1) = ((G k).a - ‖w‖) * ((G k).a / ‖w‖) := by
        field_simp
      rw [e]
      have up1 : (G k).a - ‖w‖ ≤ (G k).D * (d - 2) := by rw [ha]; linarith
      have up2 : (G k).a / ‖w‖ ≤ 1 + 2 * ((G k).D * d) / (G k).r := by
        rw [div_le_iff₀ hw0]
        have n1 : (G k).r - (G k).D * d ≤ ‖w‖ := by linarith
        have q0 : 0 ≤ (G k).D * d := mul_nonneg (by linarith) dpos.le
        have c0 : 0 ≤ 1 + 2 * ((G k).D * d) / (G k).r := by positivity
        refine le_trans ?_ (mul_le_mul_of_nonneg_left n1 c0)
        have e2 : (1 + 2 * ((G k).D * d) / (G k).r) * ((G k).r - (G k).D * d)
            = (G k).r + (G k).D * d * (1 - 2 * ((G k).D * d) / (G k).r) := by
          field_simp
          ring
        have c1 : 0 ≤ 1 - 2 * ((G k).D * d) / (G k).r := by
          rw [sub_nonneg, div_le_one hr]; linarith
        rw [e2, ha]
        have := mul_nonneg q0 c1
        linarith
      have s0 : 0 ≤ (G k).D * (d - 2) := mul_nonneg (by linarith) (by linarith)
      refine (mul_le_mul up1 up2 (div_nonneg ha0.le hw0.le) s0).trans ?_
      have e3 : (G k).D * (d - 2) * (1 + 2 * ((G k).D * d) / (G k).r)
          = d * (G k).D - 2 * (G k).D + (G k).D * (2 * ((G k).D * d * (d - 2)) / (G k).r) := by
        field_simp
      have c2 : 2 * ((G k).D * d * (d - 2)) / (G k).r ≤ 2 := by
        rw [div_le_iff₀ hr]
        have : (G k).D * d * (d - 2) ≤ (G k).D * d ^ 2 := by
          have := mul_nonneg (by linarith : 0 ≤ (G k).D) dpos.le
          nlinarith
        linarith
      have := mul_le_mul_of_nonneg_left c2 (by linarith : 0 ≤ (G k).D)
      rw [e3]
      linarith
    have hwb := hw y hyn h hlo hhi
    unfold Agg.w at hwb
    rw [hch] at hwb
    have hres : |rescaled (G k) (ν k) z - radial (G k).r w / (G k).D ^ 2| ≤ |C| := by
      rw [rescaled, ← hwdef, div_sub_div_same, abs_div, abs_of_pos (by positivity : 0 < (G k).D ^ 2),
        div_le_iff₀ (by positivity)]
      exact hwb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))
    have hm : max z.im 0 = d := by rw [← hd]; exact max_eq_left dpos.le
    rw [hm]
    have tri := abs_sub_le (rescaled (G k) (ν k) z) (radial (G k).r w / (G k).D ^ 2) (d ^ 2 / 2)
    linarith [abs_nonneg Cq]

end AlignedRotor

#print axioms AlignedRotor.LimitClose_holds
