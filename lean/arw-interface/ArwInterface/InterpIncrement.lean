/-
If the `L^p` norms of the increments of a family of random node values are bounded by a constant
times the square root of the distance of the nodes, then the increments of its piecewise linear
interpolation are bounded by three times that constant times the square root of the distance.
-/
import ArwInterface.SpatialPieces

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace ArwInterface

/-- Every point of the unit interval lies in a cell `[k, k + 1]` of the grid scaled by `n + 1`,
with `k ≤ n`. -/
private lemma exists_cell (n : ℕ) (x : I) :
    ∃ k : ℕ, k ≤ n ∧ (k : ℝ) ≤ ((n : ℝ) + 1) * x ∧ ((n : ℝ) + 1) * x ≤ k + 1 := by
  have h0 : 0 ≤ ((n : ℝ) + 1) * x := mul_nonneg (by positivity) x.2.1
  have h1 : ((n : ℝ) + 1) * x ≤ n + 1 := mul_le_of_le_one_right (by positivity) x.2.2
  rcases le_or_gt ⌊((n : ℝ) + 1) * x⌋₊ n with h | h
  · exact ⟨_, h, Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
  · refine ⟨n, le_rfl, ?_, h1⟩
    have h' : n + 1 ≤ ⌊((n : ℝ) + 1) * x⌋₊ := h
    have := (Nat.le_floor_iff h0).1 h'
    push_cast at this
    linarith

/-- For `0 ≤ t ≤ 1` and `t ≤ s` one has `t (1/m)^(1/2) ≤ (s/m)^(1/2)`, since `t² ≤ t ≤ s`. -/
private lemma mul_rpow_half_le {t s m : ℝ} (hm : 0 < m) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hts : t ≤ s) : t * (1 / m) ^ (1 / 2 : ℝ) ≤ (s / m) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  calc t * √(1 / m) = √(t * t) * √(1 / m) := by rw [Real.sqrt_mul_self ht0]
    _ = √(t * t * (1 / m)) := (Real.sqrt_mul (mul_self_nonneg t) _).symm
    _ ≤ √(s / m) := by
      apply Real.sqrt_le_sqrt
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hm.le

/-- The difference of two functions has the same norm in either order. -/
private lemma eLpNorm_sub_comm_fun {Ω : Type} [MeasurableSpace Ω] (f g : Ω → ℝ) (q : ℝ≥0∞)
    (P : Measure Ω) :
    eLpNorm (fun ω => f ω - g ω) q P = eLpNorm (fun ω => g ω - f ω) q P :=
  eLpNorm_sub_comm f g q P

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {v : ℕ → Ω → ℝ} {n : ℕ} {p C : ℝ}

/-- A fraction `c ≤ 1` of the increment over one cell has norm at most `C (s/(n+1))^(1/2)` for
every `s ≥ c`. -/
private lemma scaled_le (hC : 0 ≤ C)
    (hnode : ∀ k l : ℕ, k < l → l ≤ n + 1 →
      eLpNorm (fun ω => v l ω - v k ω) (ENNReal.ofReal p) P
        ≤ ENNReal.ofReal (C * (((l : ℝ) - k) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)))
    {j : ℕ} (hj : j ≤ n) {c s : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hcs : c ≤ s) :
    eLpNorm (fun ω => c * (v (j + 1) ω - v j ω)) (ENNReal.ofReal p) P
      ≤ ENNReal.ofReal (C * (s / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) := by
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc eLpNorm (fun ω => c * (v (j + 1) ω - v j ω)) (ENNReal.ofReal p) P
      = ‖c‖ₑ * eLpNorm (fun ω => v (j + 1) ω - v j ω) (ENNReal.ofReal p) P :=
        eLpNorm_const_smul c (fun ω => v (j + 1) ω - v j ω) _ _
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (C * (1 / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) := by
        rw [Real.enorm_of_nonneg hc0]
        gcongr
        have h := hnode j (j + 1) (Nat.lt_succ_self j) (by omega)
        rwa [Nat.cast_succ, add_sub_cancel_left] at h
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hc0]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_rpow_half_le hm hc0 hc1 hcs) hC

/-- The bound at the nodes also holds for two equal nodes. -/
private lemma node_le
    (hnode : ∀ k l : ℕ, k < l → l ≤ n + 1 →
      eLpNorm (fun ω => v l ω - v k ω) (ENNReal.ofReal p) P
        ≤ ENNReal.ofReal (C * (((l : ℝ) - k) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)))
    {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n + 1) :
    eLpNorm (fun ω => v l ω - v k ω) (ENNReal.ofReal p) P
      ≤ ENNReal.ofReal (C * (((l : ℝ) - k) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) := by
  rcases hkl.lt_or_eq with h | rfl
  · exact hnode k l h hl
  · simp

/-- The bound for `x ≤ y`, with `|x - y|` written as `((n+1) y - (n+1) x) / (n+1)`. Inside one
cell the increment is a fraction of the increment over the cell; otherwise it splits into the
parts from `x` to the next node, between two nodes, and from the last node to `y`. -/
private lemma main_le (hlin : InterpIsLinear) (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hnode : ∀ k l : ℕ, k < l → l ≤ n + 1 →
      eLpNorm (fun ω => v l ω - v k ω) (ENNReal.ofReal p) P
        ≤ ENNReal.ofReal (C * (((l : ℝ) - k) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)))
    (x y : I) (hxy : (x : ℝ) ≤ y) :
    eLpNorm (fun ω => interp n (fun i => v i ω) y - interp n (fun i => v i ω) x)
        (ENNReal.ofReal p) P
      ≤ ENNReal.ofReal (3 * C *
          ((((n : ℝ) + 1) * y - ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) := by
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hab : ((n : ℝ) + 1) * x ≤ ((n : ℝ) + 1) * y := mul_le_mul_of_nonneg_left hxy hm.le
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hA : 0 ≤ C * ((((n : ℝ) + 1) * y - ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ) :=
    mul_nonneg hC (Real.rpow_nonneg (div_nonneg (by linarith) hm.le) _)
  obtain ⟨k, hk, hka, hak⟩ := exists_cell n x
  have hx : ∀ ω, interp n (fun i => v i ω) x
      = v k ω + (((n : ℝ) + 1) * x - k) * (v (k + 1) ω - v k ω) :=
    fun ω => hlin n _ k hk x hka hak
  by_cases hcase : ((n : ℝ) + 1) * y ≤ k + 1
  · have hy : ∀ ω, interp n (fun i => v i ω) y
        = v k ω + (((n : ℝ) + 1) * y - k) * (v (k + 1) ω - v k ω) :=
      fun ω => hlin n _ k hk y (hka.trans hab) hcase
    have hfun : (fun ω => interp n (fun i => v i ω) y - interp n (fun i => v i ω) x) =
        fun ω => (((n : ℝ) + 1) * y - ((n : ℝ) + 1) * x) * (v (k + 1) ω - v k ω) := by
      funext ω
      rw [hx ω, hy ω]
      ring
    rw [hfun]
    exact (scaled_le hC hnode hk (by linarith) (by linarith) le_rfl).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  · replace hcase := not_le.1 hcase
    obtain ⟨l, hl, hly, hyl⟩ := exists_cell n y
    have hkl : k + 1 ≤ l := by
      have h : (k : ℝ) < l := by linarith
      have : k < l := by exact_mod_cast h
      omega
    have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
    have hk1 : ((k + 1 : ℕ) : ℝ) = k + 1 := Nat.cast_succ k
    have hy : ∀ ω, interp n (fun i => v i ω) y
        = v l ω + (((n : ℝ) + 1) * y - l) * (v (l + 1) ω - v l ω) :=
      fun ω => hlin n _ l hl y hly hyl
    have hfun : (fun ω => interp n (fun i => v i ω) y - interp n (fun i => v i ω) x) =
        ((fun ω => (((n : ℝ) + 1) * y - l) * (v (l + 1) ω - v l ω)) +
          fun ω => v l ω - v (k + 1) ω) +
          fun ω => ((k : ℝ) + 1 - ((n : ℝ) + 1) * x) * (v (k + 1) ω - v k ω) := by
      funext ω
      simp only [Pi.add_apply]
      rw [hx ω, hy ω]
      ring
    rw [hfun]
    refine le_trans (eLpNorm_add_le hp1) ?_
    refine le_trans (add_le_add (eLpNorm_add_le hp1) le_rfl) ?_
    rw [show (3 : ℝ) * C *
          ((((n : ℝ) + 1) * y - ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)
        = C * ((((n : ℝ) + 1) * y - ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)
          + C * ((((n : ℝ) + 1) * y - ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)
          + C * ((((n : ℝ) + 1) * y - ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)
        by ring, ENNReal.ofReal_add (add_nonneg hA hA) hA, ENNReal.ofReal_add hA hA]
    gcongr
    · exact scaled_le hC hnode hl (by linarith) (by linarith) (by linarith)
    · refine (node_le hnode hkl (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (by linarith) hm.le)
        (div_le_div_of_nonneg_right (by linarith) hm.le) (by norm_num)) hC
    · exact scaled_le hC hnode hk (by linarith) (by linarith) (by linarith)

end

/-- A bound for the `L^p` increments at the nodes gives one for all increments of the
interpolation. -/
theorem interpIncrement_of_isLinear : InterpIsLinear → InterpIncrement := by
  intro hlin Ω _ P _ v n p C hp hC _ hnode x y
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdist : ∀ a b : ℝ, a - b = (((n : ℝ) + 1) * a - ((n : ℝ) + 1) * b) / ((n : ℝ) + 1) := by
    intro a b
    rw [eq_div_iff hm.ne']
    ring
  rcases le_total (x : ℝ) y with hxy | hxy
  · rw [abs_of_nonpos (by linarith : (x : ℝ) - y ≤ 0), neg_sub, hdist (y : ℝ) x]
    exact (eLpNorm_sub_comm_fun _ _ _ _).trans_le (main_le hlin hp hC hnode x y hxy)
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - y), hdist (x : ℝ) y]
    exact main_le hlin hp hC hnode y x hxy

end ArwInterface
