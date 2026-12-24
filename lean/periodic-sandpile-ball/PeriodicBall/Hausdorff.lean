/-
Row 16: the bounds for the toppled cells give the Hausdorff distance of the scaled cluster from
the limit ball, with an error of logarithmic size.
-/
import PeriodicBall.Root
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

open Metric

private lemma cellPoint_add {d : ℕ} (x y : Cell d) :
    cellPoint (x + y) = cellPoint x + cellPoint y := by
  ext j
  simp [cellPoint]

private lemma cellPoint_sub {d : ℕ} (x y : Cell d) :
    cellPoint (x - y) = cellPoint x - cellPoint y := by
  ext j
  simp [cellPoint]

private lemma cellPoint_zero {d : ℕ} : cellPoint (0 : Cell d) = 0 := by
  ext j
  simp [cellPoint]

/-- The constant `D K ω_d` is positive. -/
private lemma base_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < ((bigD d * bigK d : ℕ) : ℝ) * unitBallVolume d := by
  have h1 : 0 < bigD d * bigK d := by
    have : 0 < d := hd
    unfold bigD bigK
    positivity
  have h2 : 0 < unitBallVolume d := by
    unfold unitBallVolume
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
      MeasureTheory.measure_ball_lt_top.ne
  exact mul_pos (by exact_mod_cast h1) h2

private lemma radius_pos {d : ℕ} (hd : 1 ≤ d) : 0 < radius d :=
  Real.rpow_pos_of_pos (base_pos hd) _

/-- The radius of the cell bounds is `N^(1/d)` times the radius of the limit ball. -/
private lemma scale_eq (d N : ℕ) :
    ((N : ℝ) / ((bigD d * bigK d : ℕ) * unitBallVolume d)) ^ (1 / (d : ℝ)) =
      (N : ℝ) ^ (1 / (d : ℝ)) * radius d := by
  have ha : 0 ≤ ((bigD d * bigK d : ℕ) : ℝ) * unitBallVolume d :=
    mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  rw [radius, Real.div_rpow (Nat.cast_nonneg _) ha, Real.rpow_neg ha, div_eq_mul_inv]

/-- The cell bounds remain true with a nonnegative constant. -/
private lemma cell_bounds {d : ℕ} {C₁ R : ℝ} {z : Cell d} {N : ℕ} {u : Vertex d → ℤ}
    (h : ∀ (x : Cell d) (k' : Kind d),
      let R' : ℝ := ((N : ℝ) / ((bigD d * bigK d : ℕ) * unitBallVolume d)) ^ (1 / (d : ℝ))
      (‖cellPoint (x - z)‖ < R' - C₁ * Real.log (2 + R') → 0 < u (x, k')) ∧
      (0 < u (x, k') → ‖cellPoint (x - z)‖ ≤ R' + C₁ * Real.log (2 + R')))
    (hR : ((N : ℝ) / ((bigD d * bigK d : ℕ) * unitBallVolume d)) ^ (1 / (d : ℝ)) = R)
    (hR0 : 0 ≤ R) (x : Cell d) (k' : Kind d) :
    (‖cellPoint (x - z)‖ < R - max C₁ 0 * Real.log (2 + R) → 0 < u (x, k')) ∧
    (0 < u (x, k') → ‖cellPoint (x - z)‖ ≤ R + max C₁ 0 * Real.log (2 + R)) := by
  have h' := h x k'
  simp only [hR] at h'
  have hl : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
  have hm := mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hl
  exact ⟨fun hx => h'.1 (by linarith), fun hx => by linarith [h'.2 hx]⟩

/-- A multiple of the logarithm is eventually smaller than the identity. -/
private lemma log_small {C : ℝ} (hC : 0 ≤ C) :
    ∃ T : ℝ, ∀ R : ℝ, T ≤ R → C * Real.log (2 + R) < R := by
  refine ⟨8 * C ^ 2 + 2, fun R hR => ?_⟩
  have hR2 : 2 ≤ R := by nlinarith [sq_nonneg C]
  have h2R : 0 < 2 + R := by linarith
  have hs0 : 0 < √(2 + R) := Real.sqrt_pos.2 h2R
  have hss : √(2 + R) ^ 2 = 2 + R := Real.sq_sqrt h2R.le
  have hlog : Real.log (2 + R) ≤ 2 * √(2 + R) := by
    have := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt h2R.le] at this
    linarith
  have h1 : C * Real.log (2 + R) ≤ C * (2 * √(2 + R)) := mul_le_mul_of_nonneg_left hlog hC
  have h2 : 4 * (C * √(2 + R)) ^ 2 < R ^ 2 := by
    rw [mul_pow, hss]
    nlinarith [mul_le_mul_of_nonneg_left hR (by linarith : (0 : ℝ) ≤ R),
      mul_le_mul_of_nonneg_left hR2 (sq_nonneg C)]
  have h3 : 0 ≤ C * √(2 + R) := mul_nonneg hC hs0.le
  have h4 : 2 * (C * √(2 + R)) < R := by
    nlinarith [mul_nonneg h3 h3]
  linarith

/-- `N^(1/d) r` is eventually larger than any given number. -/
private lemma eventually_large {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) (T : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → T ≤ (N : ℝ) ^ (1 / (d : ℝ)) * r := by
  have hd' : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (by omega))
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / (d : ℝ)) * r) Filter.atTop
      Filter.atTop :=
    ((tendsto_rpow_atTop hd').comp tendsto_natCast_atTop_atTop).atTop_mul_const hr
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop T)
  exact ⟨max N₁ 1, le_max_right _ _, fun N hN => hN₁ N (le_trans (le_max_left _ _) hN)⟩

/-- The logarithm of `2 + μ r` is at most a constant times that of `2 + n` when `μ ≤ n`. -/
private lemma log_compare {μ n r : ℝ} (hμ : 0 ≤ μ) (hμn : μ ≤ n) (hn : 1 ≤ n) (hr : 0 ≤ r) :
    Real.log (2 + μ * r) ≤ (1 + Real.log (1 + r) / Real.log 2) * Real.log (2 + n) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hμr := mul_nonneg hμ hr
  have h1 : 2 + μ * r ≤ (2 + n) * (1 + r) := by
    nlinarith [mul_le_mul_of_nonneg_right hμn hr]
  have h2 : Real.log (2 + μ * r) ≤ Real.log (2 + n) + Real.log (1 + r) := by
    rw [← Real.log_mul (by linarith : (0 : ℝ) < 2 + n).ne' (by linarith : (0 : ℝ) < 1 + r).ne']
    exact Real.log_le_log (by linarith) h1
  have h3 : Real.log 2 ≤ Real.log (2 + n) := Real.log_le_log (by norm_num) (by linarith)
  have h4 : Real.log (1 + r) ≤ Real.log (1 + r) / Real.log 2 * Real.log (2 + n) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left h3 (Real.log_nonneg (by linarith))
  linarith

/-- Every point of `ℝ^d` lies within `√d` of a point of the lattice
(adapted from the library periodic-sandpiles). -/
private lemma rounding {d : ℕ} (Q : Space d) : ∃ y : Cell d, ‖cellPoint y - Q‖ ≤ √(d : ℝ) := by
  refine ⟨fun i => ⌊Q i⌋, ?_⟩
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖(cellPoint (fun i => ⌊Q i⌋) - Q) i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        change ((⌊Q i⌋ : ℤ) - Q i : ℝ) ^ 2 ≤ 1
        nlinarith [Int.floor_le (Q i), Int.lt_floor_add_one (Q i)]
    _ = d := by simp

/-- A point within `r + δ` of the origin is within `δ` of the closed ball of radius `r`
(adapted from the library periodic-sandpiles). -/
private lemma retract {d : ℕ} (x : Space d) {r δ : ℝ} (h : ‖x‖ ≤ r + δ) (hr : 0 < r)
    (hd : 0 ≤ δ) : ∃ y : Space d, ‖y‖ ≤ r ∧ dist x y ≤ δ := by
  by_cases hx : ‖x‖ ≤ r
  · exact ⟨x, hx, by simpa using hd⟩
  have hp : 0 < ‖x‖ := by linarith
  let a := r / ‖x‖
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : a ≤ 1 := (div_le_one hp).mpr (le_of_not_ge hx)
  have he : a * ‖x‖ = r := div_mul_cancel₀ _ hp.ne'
  refine ⟨a • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg ha, he]
  · rw [dist_eq_norm, show x - a • x = (1 - a) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu)]
    linarith

/-- A point of the ball of radius `R = μ r`, scaled up by `μ`, is close to a cell at distance
less than `A` from the origin. -/
private lemma inner_point {d : ℕ} (hd : 1 ≤ d) {μ r R A : ℝ} (hμ : 0 < μ) (hR : μ * r = R)
    (hAR : A ≤ R) (hA : 0 < A) (q : Space d) (hq : ‖q‖ ≤ r) :
    ∃ y : Cell d, ‖cellPoint y‖ < A ∧ ‖μ • q - cellPoint y‖ ≤ R - A + 3 * √(d : ℝ) := by
  have hQ : ‖μ • q‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg hμ.le, ← hR]
    exact mul_le_mul_of_nonneg_left hq hμ.le
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  by_cases hA2 : A ≤ 2 * √(d : ℝ)
  · refine ⟨0, ?_, ?_⟩
    · rw [cellPoint_zero, norm_zero]
      exact hA
    · rw [cellPoint_zero, sub_zero]
      linarith
  · replace hA2 := not_le.1 hA2
    obtain ⟨Q', hQ', hd'⟩ := retract (μ • q) (r := A - 2 * √(d : ℝ))
      (δ := R - A + 2 * √(d : ℝ)) (by linarith) (by linarith) (by linarith)
    obtain ⟨y, hy⟩ := rounding Q'
    rw [dist_eq_norm] at hd'
    refine ⟨y, ?_, ?_⟩
    · have := norm_sub_norm_le (cellPoint y) Q'
      linarith
    · have := norm_sub_le_norm_sub_add_norm_sub (μ • q) Q' (cellPoint y)
      rw [norm_sub_rev Q' (cellPoint y)] at this
      linarith

/-- The vertices in cells within a given distance of a cell form a finite set. -/
private lemma finite_near {d : ℕ} (z : Cell d) (M : ℝ) :
    {v : Vertex d | ‖cellPoint (v.1 - z)‖ ≤ M}.Finite := by
  refine ((Set.finite_Icc (z - fun _ => ⌈M⌉) (z + fun _ => ⌈M⌉)).prod
    (Set.finite_univ : (Set.univ : Set (Kind d)).Finite)).subset ?_
  rintro ⟨x, k⟩ hx
  simp only [Set.mem_setOf_eq] at hx
  have hj : ∀ j, |x j - z j| ≤ ⌈M⌉ := by
    intro j
    have h1 : ‖cellPoint (x - z) j‖ ≤ ‖cellPoint (x - z)‖ := PiLp.norm_apply_le _ j
    have h2 : ‖cellPoint (x - z) j‖ = ((|x j - z j| : ℤ) : ℝ) := by
      simp [cellPoint, Real.norm_eq_abs]
    have h3 : ((|x j - z j| : ℤ) : ℝ) ≤ ((⌈M⌉ : ℤ) : ℝ) := by
      rw [← h2]
      exact (h1.trans hx).trans (Int.le_ceil M)
    exact_mod_cast h3
  refine Set.mem_prod.2 ⟨?_, Set.mem_univ _⟩
  rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
  constructor
  · intro j
    have := (abs_le.1 (hj j)).1
    simp only [Pi.sub_apply]
    omega
  · intro j
    have := (abs_le.1 (hj j)).2
    simp only [Pi.add_apply]
    omega

/-- **Row 16.** The bounds for the toppled cells give, for `N` large, a finite nonempty cluster
whose scaled image is within `(C log (2 + N) + ρ + |z|) N^(-1/d)` of the limit ball in Hausdorff
distance. -/
theorem row16_holds : Row16 := by
  intro hCB d hd
  obtain ⟨C₁, hC₁⟩ := hCB d hd
  have hd1 : 1 ≤ d := by omega
  have hC : 0 ≤ max C₁ 0 := le_max_right _ _
  have hr : 0 < radius d := radius_pos hd1
  obtain ⟨T, hT⟩ := log_small hC
  obtain ⟨N₀, hN₀1, hN₀⟩ := eventually_large hd1 hr T
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hK : 0 ≤ Real.log (1 + radius d) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  refine ⟨max C₁ 0 * (1 + Real.log (1 + radius d) / Real.log 2) + 3 * √(d : ℝ) / Real.log 2,
    N₀, hN₀1, fun Γ o ρ hρ z k N hN u hu => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans hN₀1 hN
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, (N : ℝ) ^ (1 / (d : ℝ)) = μ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, μ * radius d = R := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by
    rw [← hμ]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hμN : μ ≤ N := by
    rw [← hμ]
    exact Real.rpow_le_self_of_one_le hN1
      ((div_le_one (Nat.cast_pos.2 (by omega))).2 (by exact_mod_cast hd1))
  have hR0 : 0 ≤ R := by
    rw [← hR]
    exact (mul_pos hμ0 hr).le
  have hTR : T ≤ R := by
    rw [← hR, ← hμ]
    exact hN₀ N hN
  have hA := hT R hTR
  have hb := cell_bounds (hC₁ Γ z k N u hu) (by rw [scale_eq, hμ, hR]) hR0
  have hlogR : Real.log (2 + R) ≤
      (1 + Real.log (1 + radius d) / Real.log 2) * Real.log (2 + N) := by
    rw [← hR]
    exact log_compare hμ0.le hμN hN1 hr.le
  have hlogN : Real.log 2 ≤ Real.log (2 + (N : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hlogR' := mul_le_mul_of_nonneg_left hlogR hC
  have h3 : 3 * √(d : ℝ) ≤ 3 * √(d : ℝ) / Real.log 2 * Real.log (2 + N) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogN (by positivity)
  have hlR : 0 ≤ max C₁ 0 * Real.log (2 + R) :=
    mul_nonneg hC (Real.log_nonneg (by linarith))
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ .H)
  have hz0 := norm_nonneg (cellPoint z)
  have hi0 : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ0.le
  have hsc : (N : ℝ) ^ (-(1 / (d : ℝ))) = μ⁻¹ := by
    rw [Real.rpow_neg (by linarith), hμ]
  refine ⟨?_, ?_, ?_⟩
  · exact (finite_near z (R + max C₁ 0 * Real.log (2 + R))).subset
      fun v hv => (hb v.1 v.2).2 hv
  · exact ⟨(z, .H), (hb z .H).1 (by rw [sub_self, cellPoint_zero, norm_zero]; linarith)⟩
  · unfold scaled
    rw [hsc]
    apply Metric.hausdorffDist_le_of_mem_dist
    · refine mul_nonneg ?_ hi0
      have := mul_nonneg (add_nonneg (mul_nonneg hC (by linarith : (0 : ℝ) ≤
        1 + Real.log (1 + radius d) / Real.log 2)) (div_nonneg (by positivity) hlog2.le))
        (by linarith : (0 : ℝ) ≤ Real.log (2 + (N : ℝ)))
      linarith
    · rintro _ ⟨⟨x, k'⟩, hx, rfl⟩
      have hx' := (hb x k').2 hx
      have hP : ‖place o (x, k')‖ ≤
          R + (max C₁ 0 * Real.log (2 + R) + ‖cellPoint z‖ + ρ) := by
        have e : place o (x, k') = cellPoint (x - z) + cellPoint z + o k' := by
          show cellPoint x + o k' = _
          rw [cellPoint_sub, sub_add_cancel]
        rw [e]
        have := norm_add₃_le (a := cellPoint (x - z)) (b := cellPoint z) (c := o k')
        linarith [hρ k']
      have hiR : μ⁻¹ * R = radius d := by
        rw [← hR, inv_mul_cancel_left₀ hμ0.ne']
      have hn : ‖μ⁻¹ • place o (x, k')‖ ≤
          radius d + μ⁻¹ * (max C₁ 0 * Real.log (2 + R) + ‖cellPoint z‖ + ρ) := by
        rw [norm_smul, Real.norm_of_nonneg hi0, ← hiR, ← mul_add]
        exact mul_le_mul_of_nonneg_left hP hi0
      obtain ⟨y, hy, hxy⟩ := retract _ hn hr (mul_nonneg hi0 (by linarith))
      refine ⟨y, mem_closedBall_zero_iff.2 hy, hxy.trans ?_⟩
      have := mul_le_mul_of_nonneg_left (show max C₁ 0 * Real.log (2 + R) + ‖cellPoint z‖ + ρ ≤
        (max C₁ 0 * (1 + Real.log (1 + radius d) / Real.log 2) + 3 * √(d : ℝ) / Real.log 2) *
          Real.log (2 + N) + ρ + ‖cellPoint z‖ by linarith) hi0
      linarith
    · intro q hq
      rw [mem_closedBall_zero_iff] at hq
      obtain ⟨y, hy, hqy⟩ := inner_point hd1 hμ0 hR
        (A := R - max C₁ 0 * Real.log (2 + R)) (by linarith) (by linarith) q hq
      refine ⟨_, ⟨(z + y, .H), (hb _ _).1 (by rw [add_sub_cancel_left]; exact hy), rfl⟩, ?_⟩
      have eP : place o (z + y, .H) = cellPoint z + cellPoint y + o .H := by
        show cellPoint (z + y) + o .H = _
        rw [cellPoint_add]
      have e : q - μ⁻¹ • (cellPoint z + cellPoint y + o .H) =
          μ⁻¹ • ((μ • q - cellPoint y) - cellPoint z - o .H) := by
        simp only [smul_sub, smul_add, inv_smul_smul₀ hμ0.ne']
        abel
      rw [dist_eq_norm]
      show ‖q - μ⁻¹ • place o (z + y, .H)‖ ≤ _
      rw [eP, e, norm_smul, Real.norm_of_nonneg hi0]
      have h1 := norm_sub_le (μ • q - cellPoint y - cellPoint z) (o .H)
      have h2 := norm_sub_le (μ • q - cellPoint y) (cellPoint z)
      have h4 : ‖μ • q - cellPoint y - cellPoint z - o .H‖ ≤
          (max C₁ 0 * (1 + Real.log (1 + radius d) / Real.log 2) + 3 * √(d : ℝ) / Real.log 2) *
            Real.log (2 + N) + ρ + ‖cellPoint z‖ := by
        linarith [hρ .H]
      have := mul_le_mul_of_nonneg_left h4 hi0
      linarith

end LaplacianGrowth.PeriodicBall
