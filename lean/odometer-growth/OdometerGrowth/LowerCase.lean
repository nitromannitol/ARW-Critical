import OdometerGrowth.Counts
import OdometerGrowth.SlopeLemma

/-!
# The second case: quadratic growth

Suppose that, for a number `l < 0`, the slopes from below of all nonnegative stabilizing
functions minus `q_l` fill only a volume `o(n^d)` on every ball. Then the sink odometer of every
set inside a box of side of order `n` is at least `c ε² n²` at depth `ε n`, with `c` depending on
`l` and `d` only. Otherwise the function `q_l (· - n a) - w` has, on a ball of radius `ε n / 2`,
a value in the middle that exceeds its boundary values by a multiple of `ε² n²`, and hence it
has a set of slopes of volume of order `n^d`.
-/

noncomputable section

open MeasureTheory Filter Topology Metric
open scoped Pointwise ENNReal Classical

namespace OdometerGrowth

variable {d : ℕ}

/-- Neighbouring sites are at Euclidean distance one. -/
theorem norm_toE_sub_of_adj {x y : Site d} (h : Adj y x) : ‖toE y - toE x‖ = 1 := by
  obtain ⟨i, rfl | rfl⟩ := h
  · have : toE y - toE (y + unit i) = -EuclideanSpace.single i (1 : ℝ) := by
      ext j
      by_cases hj : j = i <;> simp [toE, unit, hj]
    rw [this, norm_neg, PiLp.norm_single, norm_one]
  · have : toE (x + unit i) - toE x = EuclideanSpace.single i (1 : ℝ) := by
      ext j
      by_cases hj : j = i <;> simp [toE, unit, hj]
    rw [this, PiLp.norm_single, norm_one]

/-- The distance of the maximum norm is at most the Euclidean one. -/
theorem dist_le_norm_toE_sub (x y : Site d) : dist x y ≤ ‖toE x - toE y‖ := by
  refine (dist_pi_le_iff (norm_nonneg _)).2 fun i => ?_
  have h := PiLp.norm_apply_le (toE x - toE y) i
  rw [Int.dist_eq]
  simpa [toE, Real.norm_eq_abs] using h

/-- A site of the box of radius `M` has Euclidean norm at most `d M`. -/
theorem norm_toE_le_of_mem_boxZ (hd : 1 ≤ d) {M : ℝ} (hM : 0 ≤ M) {x : Site d}
    (hx : x ∈ boxZ M) : ‖toE x‖ ≤ d * M := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h2 : ∑ i, ‖toE x i‖ ^ 2 ≤ ∑ _i : Fin d, M ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 : ‖toE x i‖ ≤ M := by simpa [toE, Real.norm_eq_abs] using hx i
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  calc ∑ i, ‖toE x i‖ ^ 2 ≤ d * M ^ 2 := h2
    _ ≤ d * d * M ^ 2 := by gcongr; nlinarith
    _ = (d * M) ^ 2 := by ring

/-- Case (ii). -/
theorem lowerCase : LowerCase := by
  intro d hd l hl
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hl' : 0 < -l := by linarith
  refine ⟨-l / (16 * d), div_pos hl' (by positivity), fun η hη L ε hL hε => ?_⟩
  obtain ⟨t, -, htf, hcov⟩ := (isCompact_closedBall (0 : Rd d) (d * L)).finite_cover_balls
    (by positivity : 0 < ε / 8)
  set V := (volume (ball (0 : Rd d) 1)).toReal with hVdef
  have hV : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set s : ℝ := -l * ε / (64 * d) with hsdef
  have hs : 0 < s := div_pos (mul_pos hl' hε) (by positivity)
  have hκ : 0 < s ^ d * V / 2 := by positivity
  have h1 := (htf.eventually_all (l := atTop)).2 fun a _ =>
    hη a (ε / 2) (s ^ d * V / 2) (by positivity) hκ
  have h2 : ∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ) * ε :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hε).eventually_ge_atTop 2
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n h1 h2 hn A hAbox z hz
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hlt
  rw [not_le] at hlt
  have hAfin : A.Finite := by
    refine (Set.Finite.pi fun _ : Fin d =>
      Set.finite_Icc (-⌈L * n⌉) ⌈L * n⌉).subset fun x hx i _ => ?_
    have h := abs_le.1 ((hAbox hx i).trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  obtain ⟨⟨htop, hstab⟩, -⟩ := (sinkIsCount d (by omega) η A hAfin).2.1
  -- the centre of the ball
  have hzn : ‖toE z‖ ≤ d * (L * n) :=
    norm_toE_le_of_mem_boxZ (by omega) (by positivity) (hAbox hz.1)
  have hmem : (n : ℝ)⁻¹ • toE z ∈ closedBall (0 : Rd d) (d * L) := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hn0]
    linarith
  obtain ⟨a, ha, haz⟩ := Set.mem_iUnion₂.1 (hcov hmem)
  rw [mem_ball, dist_eq_norm] at haz
  have hza : ‖toE z - (n : ℝ) • a‖ ≤ n * ε / 8 := by
    have he : toE z - (n : ℝ) • a = (n : ℝ) • ((n : ℝ)⁻¹ • toE z - a) := by
      rw [smul_sub, smul_inv_smul₀ hn0.ne']
    rw [he, norm_smul, Real.norm_natCast, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left haz.le hn0.le
  set D := discretize (ball a (ε / 2)) n with hDdef
  have hD : ∀ y, y ∈ D ↔ ‖toE y - (n : ℝ) • a‖ < n * (ε / 2) := fun y => by
    change toE y ∈ (n : ℝ) • ball a (ε / 2) ↔ _
    rw [_root_.smul_ball hn0.ne', mem_ball, dist_eq_norm, Real.norm_natCast]
  have hnε : (0 : ℝ) < n * ε := mul_pos hn0 hε
  have hDA : D ⊆ A := fun y hy => by
    by_contra hyA
    have h3 := (hz.2 y hyA).trans (dist_le_norm_toE_sub z y)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (toE z) ((n : ℝ) • a) (toE y)
    rw [norm_sub_rev ((n : ℝ) • a)] at h4
    have h5 := (hD y).1 hy
    nlinarith
  have hzD : z ∈ D := (hD z).2 (by linarith)
  have hcl : ∀ y ∈ dClosure D, ‖toE y - (n : ℝ) • a‖ ≤ n * (ε / 2) + 1 := by
    rintro y (hy | ⟨-, x, hx, hxy⟩)
    · linarith [(hD y).1 hy]
    · have h3 := norm_sub_le_norm_sub_add_norm_sub (toE y) (toE x) ((n : ℝ) • a)
      rw [norm_toE_sub_of_adj hxy] at h3
      linarith [(hD x).1 hx]
  -- the function with a high value in the middle
  set f : Site d → ℝ := fun y => -(wSink η A y : ℝ) + ql l (toE y - (n : ℝ) • a) with hf
  set X : ℝ := -l * ε ^ 2 * (n : ℝ) ^ 2 / d with hX
  have hX0 : 0 < X := div_pos (mul_pos (mul_pos hl' (by positivity)) (by positivity)) hd0
  have hdiam : ∀ y ∈ dClosure D, ∀ w ∈ dClosure D, ‖toE y - toE w‖ ≤ 2 * (n * ε) := by
    intro y hy w hw
    have h3 := norm_sub_le_norm_sub_add_norm_sub (toE y) ((n : ℝ) • a) (toE w)
    rw [norm_sub_rev ((n : ℝ) • a)] at h3
    linarith [hcl y hy, hcl w hw]
  have hbd : ∀ y ∈ bdry D, f y ≤ f z - X / 32 := by
    intro y hy
    have hy' : n * (ε / 2) ≤ ‖toE y - (n : ℝ) • a‖ := not_lt.1 fun h => hy.1 ((hD y).2 h)
    have hfy : f y ≤ -(X / 8) := by
      have h3 : ql l (toE y - (n : ℝ) • a) ≤ l * (n * (ε / 2)) ^ 2 / (2 * d) := by
        unfold ql
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left
          (pow_le_pow_left₀ (by positivity) hy' 2) hl.le) (by positivity)
      have h4 : l * (n * (ε / 2)) ^ 2 / (2 * d) = -(X / 8) := by rw [hX]; ring
      have h5 : (0 : ℝ) ≤ wSink η A y := by exact_mod_cast htop.1 y
      simp only [hf]
      linarith
    have hfz : -(X / 16) - X / 128 ≤ f z := by
      have h3 : l * (n * ε / 8) ^ 2 / (2 * d) ≤ ql l (toE z - (n : ℝ) • a) := by
        unfold ql
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left
          (pow_le_pow_left₀ (norm_nonneg _) hza 2) hl.le) (by positivity)
      have h4 : l * (n * ε / 8) ^ 2 / (2 * d) = -(X / 128) := by rw [hX]; ring
      have h5 : -l / (16 * d) * ε ^ 2 * (n : ℝ) ^ 2 = X / 16 := by rw [hX]; ring
      simp only [hf]
      linarith
    linarith
  have hslope : X / 32 / (2 * (n * ε)) = s * n := by
    rw [hX, hsdef]
    field_simp
    ring
  -- its slopes give slopes from below of the odometer minus `q_l`
  have hsub : ball ((-(l * n / d)) • a) (s * n) ⊆
      ⋃ x ∈ D, subGrad (fun y => (wSink η A y : ℝ) - ql l (toE y)) x D := by
    intro q hq
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hq
    obtain ⟨x, hx, -, hsup⟩ := slopeLemma d D (hAfin.subset hDA) f (X / 32) (2 * (n * ε))
      (by positivity) (by positivity) hdiam z hzD hbd ((-(l * n / d)) • a - q)
      (by rw [hslope]; exact hq)
    refine Set.mem_iUnion₂.2 ⟨x, hx, fun y hy => ?_⟩
    have h3 := hsup y hy
    have hq' : ∀ w : Site d, ql l (toE w - (n : ℝ) • a) =
        ql l (toE w) - l * n / d * inner ℝ a (toE w) + ql l ((n : ℝ) • a) := fun w => by
      unfold ql
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm a]
      ring
    have h4 : inner ℝ ((-(l * n / d)) • a - q) (toE y - toE x) =
        -(l * n / d) * (inner ℝ a (toE y) - inner ℝ a (toE x)) -
          inner ℝ q (toE y - toE x) := by
      rw [inner_sub_left, real_inner_smul_left, inner_sub_right a]
    simp only [hf] at h3
    rw [hq' y, hq' x, h4] at h3
    linarith
  -- the volumes
  have hvol := (measure_mono hsub).trans (h1 a ha (wSink η A) htop.1 fun x hx => hstab x (hDA hx))
  rw [Measure.addHaar_ball_of_pos volume _ (mul_pos hs hn0), finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : Rd d)) (r := 1)).ne,
    ← hVdef, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), mul_pow] at hvol
  have h6 : 0 < s ^ d * (n : ℝ) ^ d * V := by positivity
  linarith

end OdometerGrowth

#print axioms OdometerGrowth.lowerCase
