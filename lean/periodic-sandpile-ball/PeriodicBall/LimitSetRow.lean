/-
The limit set and the numbers for the plane: the limit ball has positive radius, its complement is
path connected and unbounded, its boundary is a regular level set of the analytic function `‖x‖²`,
and for `d = 2` a cell has 241 vertices with the stated degrees and the limit disk has area
`1/12480`.
-/
import PeriodicBall.Root
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

open Metric MeasureTheory

/-- The unit ball has positive and finite volume, so its volume as a real number is positive. -/
private lemma unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : Space d) one_pos).ne'
    measure_ball_lt_top.ne

/-- The radius `(D K ω_d)^(-1/d)` of the limit ball is positive. -/
private lemma radius_pos (d : ℕ) (hd : 0 < d) : 0 < radius d := by
  have hDK : 0 < bigD d * bigK d := by
    unfold bigD bigK
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hd 2)) (by omega))
      (Nat.lt_of_lt_of_le (by omega : 0 < 2 * d) (Nat.le_add_left _ _))
  unfold radius
  exact Real.rpow_pos_of_pos (mul_pos (by exact_mod_cast hDK) (unitBallVolume_pos d)) _

/-- The geometry of a closed ball of positive radius in dimension at least two (adapted from the
library periodic-sandpiles): its complement is path connected and unbounded, and its frontier is
the sphere, a level set of the analytic function `‖x‖²` whose derivative is onto there. -/
private lemma ball_facts {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    IsPathConnected (closedBall (0 : Space d) c)ᶜ ∧
      ¬ Bornology.IsBounded (closedBall (0 : Space d) c)ᶜ ∧
      frontier (closedBall (0 : Space d) c) = {x | ‖x‖ ^ 2 = c ^ 2} ∧
      AnalyticOnNhd ℝ (fun x : Space d => ‖x‖ ^ 2) Set.univ ∧
      ∀ x ∈ frontier (closedBall (0 : Space d) c),
        Function.Surjective (fderiv ℝ (fun x : Space d => ‖x‖ ^ 2) x) := by
  have mem (x : Space d) : x ∈ (closedBall (0 : Space d) c)ᶜ ↔ c < ‖x‖ := by
    rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le]
  have hrank : 1 < Module.rank ℝ (Space d) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < d)
  refine ⟨?_, ?_, ?_, (contDiff_norm_sq ℝ).analyticOnNhd, ?_⟩
  · -- The complement is the image of `(c, ∞) × S` under `(r, y) ↦ r y`.
    have h₁ := isPathConnected_sphere hrank (0 : Space d) zero_le_one
    have h₂ := (convex_Ioi (𝕜 := ℝ) c).isPathConnected Set.nonempty_Ioi
    have eq : (fun p : ℝ × Space d => p.1 • p.2) '' (Set.Ioi c ×ˢ sphere (0 : Space d) 1) =
        (closedBall (0 : Space d) c)ᶜ := by
      ext x
      rw [mem]
      constructor
      · rintro ⟨⟨r, y⟩, ⟨hyr, hy⟩, rfl⟩
        change c < r at hyr
        change c < ‖r • y‖
        rw [norm_smul, Real.norm_of_nonneg (hc.trans hyr).le, mem_sphere_zero_iff_norm.mp hy,
          mul_one]
        exact hyr
      · intro h
        have hn := hc.trans h
        refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨h, ?_⟩, smul_inv_smul₀ hn.ne' x⟩
        change ‖x‖⁻¹ • x ∈ sphere (0 : Space d) 1
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
          inv_mul_cancel₀ hn.ne']
    rw [← eq]
    exact (h₂.prod h₁).image (continuous_fst.smul continuous_snd)
  · -- A sphere of any radius is nonempty, so the complement has points of any norm.
    intro hb
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    obtain ⟨x, hx⟩ := (isPathConnected_sphere hrank (0 : Space d)
      (show (0 : ℝ) ≤ max C c + 1 by linarith [le_max_right C c])).nonempty
    rw [mem_sphere_zero_iff_norm] at hx
    have h : c < ‖x‖ := by linarith [le_max_right C c]
    linarith [hC x ((mem x).mpr h), le_max_left C c]
  · rw [frontier_closedBall _ hc.ne']
    ext x
    rw [mem_sphere_zero_iff_norm, Set.mem_setOf_eq]
    exact (sq_eq_sq₀ (norm_nonneg x) hc.le).symm
  · intro x hx y
    rw [frontier_closedBall _ hc.ne', mem_sphere_zero_iff_norm] at hx
    have l : fderiv ℝ (fun x : Space d => ‖x‖ ^ 2) x x = 2 * c ^ 2 := by
      rw [fderiv_norm_sq_apply]
      simp [hx, two_mul]
    refine ⟨(y / (2 * c ^ 2)) • x, ?_⟩
    rw [map_smul, l, smul_eq_mul, div_mul_cancel₀ _ (by positivity)]

/-- The vertex types of a cell are the hub, a direction with a label, or two directions with a
label. -/
private def kindEquiv (d : ℕ) :
    Kind d ≃ Option ((Dir d × Label d) ⊕ (Dir d × Label d × Dir d)) where
  toFun
    | .H => none
    | .A i a => some (.inl (i, a))
    | .B i a j => some (.inr (i, a, j))
  invFun
    | none => .H
    | some (.inl (i, a)) => .A i a
    | some (.inr (i, a, j)) => .B i a j
  left_inv k := by cases k <;> rfl
  right_inv := by rintro (_ | ⟨i, a⟩ | ⟨i, a, j⟩) <;> rfl

/-- For `d = 2` there are `1 + 4 · 12 + 4 · 12 · 4 = 241` vertex types. -/
private lemma card_kind_two : Fintype.card (Kind 2) = 241 := by
  rw [Fintype.card_congr (kindEquiv 2)]
  simp

/-- For `d = 2` the limit disk has area `ω_2 r² = 1/12480`, since `D K = 240 · 52 = 12480`. -/
private lemma volume_disk_two :
    volume (closedBall (0 : Space 2) (radius 2)) = ENNReal.ofReal (1 / 12480) := by
  have hω := unitBallVolume_pos 2
  have hc : ((bigD 2 * bigK 2 : ℕ) : ℝ) = 12480 := by norm_num [bigD, bigK]
  have hfin : volume (ball (0 : Space 2) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [Measure.addHaar_closedBall _ _ (radius_pos 2 (by norm_num)).le, finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_toReal hfin]
  change ENNReal.ofReal _ * ENNReal.ofReal (unitBallVolume 2) = _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2 : radius 2 ^ 2 = (12480 * unitBallVolume 2)⁻¹ := by
    unfold radius
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  rw [h2]
  field_simp

/-- **Row 17**: the limit set S5 for every `d ≥ 2` and the numbers S7 for `d = 2`. -/
theorem row17_of (h7 : Row07) : Row17 := by
  refine ⟨fun d hd => ?_, card_kind_two, fun Γ => ?_, volume_disk_two⟩
  · intro B f
    have hr := radius_pos d (by omega)
    obtain ⟨h1, h2, h3, h4, h5⟩ := ball_facts hd hr
    exact ⟨hr, h1, h2, h3, h4, h5⟩
  · obtain ⟨-, -, hH, hA, hB, -⟩ := h7.1 2 le_rfl Γ
    have hD : bigD 2 = 240 := rfl
    have hK : bigK 2 = 52 := rfl
    refine ⟨fun x => ?_, fun x i a => ?_, fun x i a j => ?_⟩
    · rw [hH x, hD]
    · rw [hA x i a, hK]
    · rw [hB x i a j, hK]

end LaplacianGrowth.PeriodicBall
