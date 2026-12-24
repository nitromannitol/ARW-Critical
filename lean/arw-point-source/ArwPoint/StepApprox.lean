/-
The odometer is close to a step profile with rational levels (l.876-878): the limit is uniformly
continuous on the compact set, the levels are rationals near its values on the cells of a fine
mesh, and the convergence of the rescaled odometers is uniform on the set.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

private lemma isOpen_openCube' (A : ℝ) : IsOpen (openCube d A) := by
  have : openCube d A = ⋂ i, (fun x : E d => |x i|) ⁻¹' Set.Iio A := by
    ext x
    simp [openCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage (by fun_prop)

/-- Two points in one cell of mesh `1/n` are close. -/
private lemma dist_cell {n : ℕ} (hn : 1 ≤ n) (x z : E d)
    (h : ∀ i, ⌊(n : ℝ) * x i⌋ = ⌊(n : ℝ) * z i⌋) : dist x z ≤ Real.sqrt d / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : ∀ i, |x i - z i| ≤ 1 / n := fun i => by
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (h i)
    rw [← mul_sub, abs_mul, Nat.abs_cast] at h1
    rw [le_div_iff₀ hn0, mul_comm]
    exact h1.le
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have : ∑ i, ‖(x - z) i‖ ^ 2 ≤ d * (1 / (n : ℝ)) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [Real.norm_eq_abs, PiLp.sub_apply]
    exact pow_le_pow_left₀ (abs_nonneg _) (hi i) 2
  refine (Real.sqrt_le_sqrt this).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity), mul_one_div]

theorem StepApprox_holds : StepApprox := by
  intro hip d _ m s A M _ hM hR hR1 U hconv hUc hUM K hK hKA h hh
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  -- the mesh
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hUc.mono hKA)) (h / 4) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (Real.sqrt d / δ) 1)
  have hn1 : 1 ≤ n := by exact_mod_cast ((le_max_right _ _).trans_lt hn).le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmesh : Real.sqrt d / n < δ := by
    have := (le_max_left _ _).trans_lt hn
    rw [div_lt_iff₀ hδ] at this
    rw [div_lt_iff₀ hn0, mul_comm]
    exact this
  -- the levels
  have hlev : ∀ c : Site d, ∃ q : ℚ, (0 ≤ q ∧ (q : ℝ) ≤ M) ∧
      ∀ x ∈ K, (fun i => ⌊(n : ℝ) * x i⌋) = c → |U x - q| ≤ h / 2 := by
    intro c
    by_cases hc : ∃ z ∈ K, (fun i => ⌊(n : ℝ) * z i⌋) = c
    · obtain ⟨z, hz, hzc⟩ := hc
      obtain ⟨h0, h1⟩ := hUM z (hKA hz)
      have hlt : max 0 (U z - h / 4) < min M (U z + h / 4) := by
        refine max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      obtain ⟨hq0, hqa⟩ := max_lt_iff.1 hq1
      obtain ⟨hqM, hqb⟩ := lt_min_iff.1 hq2
      refine ⟨q, ⟨by exact_mod_cast hq0.le, hqM.le⟩, fun x hx hxc => ?_⟩
      have hxz : dist x z < δ :=
        (dist_cell hn1 x z fun i => congrFun (hxc.trans hzc.symm) i).trans_lt hmesh
      have h2 := huc x hx z hz hxz
      rw [Real.dist_eq, abs_lt] at h2
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
    · exact ⟨0, ⟨le_rfl, by simpa using zero_le_one.trans hM⟩,
        fun x hx hxc => absurd ⟨x, hx, hxc⟩ hc⟩
  choose lev hlev1 hlev2 using hlev
  refine ⟨n, hn1, lev, hlev1, ?_⟩
  -- uniform convergence on the compact set
  have hunif : TendstoUniformlyOn s.U U atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_openCube' A)).1 hconv K hKA hK
  have hbig : ∀ᶠ k in atTop, 4 / (h : ℝ) + 1 ≤ (s.R k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hR).eventually_ge_atTop _
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (h / 4) (by positivity), hbig]
    with k hk hkR y hy
  set R := s.R k with hRdef
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1 k
  have hR2 : (4 : ℝ) ≤ h * (R : ℝ) ^ 2 := by
    have h4 : 4 / (h : ℝ) ≤ R := by linarith
    rw [div_le_iff₀ hh0] at h4
    have h5 : (1 : ℝ) ≤ R := by exact_mod_cast hR1 k
    nlinarith [mul_le_mul_of_nonneg_left h5 (mul_pos hR0 hh0).le]
  have hsU : s.U k (scaled R y) = ((s.t k).u y : ℝ) / (R : ℝ) ^ 2 := by
    unfold Seq.U
    rw [← hRdef, (hip d (fun z => ((s.t k).u z : ℝ)) R (hR1 k)).2.1 y]
  set c : Site d := fun i => ⌊(n : ℝ) * (y i : ℝ) / R⌋ with hc
  have hcell : (fun i => ⌊(n : ℝ) * (scaled R y) i⌋) = c := by
    funext i
    simp [scaled, hc, mul_div_assoc]
  have h1 := hk (scaled R y) hy
  rw [hsU, Real.dist_eq] at h1
  have h2 := hlev2 c (scaled R y) hy hcell
  have h3 : |((s.t k).u y : ℝ) / (R : ℝ) ^ 2 - lev c| ≤ 3 * h / 4 := by
    rw [abs_le]
    rw [abs_lt] at h1
    rw [abs_le] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h4 : |((s.t k).u y : ℝ) - lev c * (R : ℝ) ^ 2| ≤ 3 * h / 4 * (R : ℝ) ^ 2 := by
    have e : ((s.t k).u y : ℝ) - lev c * (R : ℝ) ^ 2
        = (((s.t k).u y : ℝ) / (R : ℝ) ^ 2 - lev c) * (R : ℝ) ^ 2 := by
      field_simp
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg (R : ℝ))]
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have hpos : 0 ≤ (lev c : ℝ) * (R : ℝ) ^ 2 :=
    mul_nonneg (by exact_mod_cast (hlev1 c).1) (sq_nonneg _)
  have hf1 := Nat.floor_le hpos
  have hf2 := Nat.lt_floor_add_one ((lev c : ℝ) * (R : ℝ) ^ 2)
  show |((s.t k).u y : ℝ) - (⌊(lev c : ℝ) * (R : ℝ) ^ 2⌋₊ : ℝ)| ≤ h * (R : ℝ) ^ 2
  rw [abs_le] at h4 ⊢
  constructor <;> linarith [h4.1, h4.2]

end ArwPoint
