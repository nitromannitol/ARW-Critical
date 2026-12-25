import StoredChipsShape.Claims
import ArwStacks.NetExt
import ArwPoint.PotByParts

/-!
Scaled cubes and the cells of a lattice of mesh `1/L`, for the equation of the limit (S l.293-297):
far along, the sites near a compact set in the open cube lie in the cube of sites, and the points
whose cells lie there stay in one box. The summation by parts is written with integrals.
-/

open MeasureTheory Filter
open scoped Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape.CellFields

variable {d : ℕ}

/-! ### Cubes and cells -/

lemma isOpen_cube (a : Fin d → ℝ) (ℓ : ℝ) : IsOpen (openCube a ℓ) := by
  have e : openCube a ℓ = ⋂ i, {x : Pt d | a i < x i ∧ x i < a i + ℓ} := by
    ext x
    simp [openCube]
  rw [e]
  refine isOpen_iInter_of_finite fun i => ?_
  have hc : Continuous fun x : Pt d => x i := PiLp.continuous_apply 2 _ i
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

lemma bounded_box (lo hi : Fin d → ℝ) :
    Bornology.IsBounded {x : Pt d | ∀ i, lo i ≤ x i ∧ x i ≤ hi i} := by
  refine ((PiLp.antilipschitzWith_ofLp 2 fun _ : Fin d => ℝ).isBounded_preimage
    (Metric.isBounded_Icc lo hi)).subset fun x hx => ?_
  exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩

lemma bounded_cube (a : Fin d → ℝ) (ℓ : ℝ) : Bornology.IsBounded (openCube a ℓ) :=
  (bounded_box a fun i => a i + ℓ).subset fun _ hx i => ⟨(hx i).1.le, (hx i).2.le⟩

/-- A compact set in the open cube keeps a distance from the faces. -/
lemma margin {a : Fin d → ℝ} {ℓ : ℝ} {K : Set (Pt d)} (hK : IsCompact K)
    (h : K ⊆ openCube a ℓ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ i, a i + δ < x i ∧ x i < a i + ℓ - δ := by
  obtain ⟨δ, hδ, hs⟩ := hK.exists_cthickening_subset_open (isOpen_cube a ℓ) h
  refine ⟨δ, hδ, fun x hx i => ?_⟩
  have key : ∀ t : ℝ, |t| ≤ δ → x + EuclideanSpace.single i t ∈ openCube a ℓ := fun t ht => by
    refine hs (Metric.mem_cthickening_of_dist_le _ x δ K hx ?_)
    rw [dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs]
    exact ht
  have e : ∀ t : ℝ, (x + EuclideanSpace.single i t : Pt d) i = x i + t := fun t => by simp
  have h1 := (key δ (abs_of_pos hδ).le i).2
  have h2 := (key (-δ) (by rw [abs_neg, abs_of_pos hδ]) i).1
  rw [e] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Far along, the sites near the scaled compact set lie in the cube of sites. -/
lemma sites_inside {L : ℕ → ℝ} {n : ℕ → ℕ} {z : ℕ → Site d} {a : Fin d → ℝ} {ℓ : ℝ}
    (hS : ScaledCubes L n z a ℓ) {K : Set (Pt d)} (hK : IsCompact K) (h : K ⊆ openCube a ℓ) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ y : Site d, (∀ i, |(y i : ℝ) - L k * x i| ≤ 1) →
      y ∈ shift d (z k) (cube d (n k)) := by
  obtain ⟨δ, hδ, hm⟩ := margin hK h
  have hz : ∀ᶠ k in atTop, ∀ i, (z k i : ℝ) / L k < a i + δ / 4 :=
    eventually_all.2 fun i => (hS.2.1 i).eventually_lt_const (by linarith)
  have hz' : ∀ᶠ k in atTop, ∀ i, a i - δ / 4 < (z k i : ℝ) / L k :=
    eventually_all.2 fun i => (hS.2.1 i).eventually_const_lt (by linarith)
  have hn : ∀ᶠ k in atTop, ℓ - δ / 4 < (n k : ℝ) / L k :=
    hS.2.2.eventually_const_lt (by linarith)
  filter_upwards [hz, hz', hn, hS.1.eventually_ge_atTop (4 / δ), hS.1.eventually_gt_atTop 0]
    with k h1 h2 h3 h4 hL x hx y hy
  rw [div_le_iff₀ hδ] at h4
  rw [lt_div_iff₀ hL] at h3
  refine NetExt.mem_V.2 fun i => ?_
  have a1 := h1 i
  have a2 := h2 i
  rw [div_lt_iff₀ hL] at a1
  rw [lt_div_iff₀ hL] at a2
  have a3 := abs_le.1 (hy i)
  have a4 := mul_lt_mul_of_pos_left (hm x hx i).1 hL
  have a5 := mul_lt_mul_of_pos_left (hm x hx i).2 hL
  have b1 : (z k i : ℝ) ≤ y i := by linarith
  have b2 : (y i : ℝ) < z k i + n k := by linarith
  have b3 : z k i ≤ y i := by exact_mod_cast b1
  have b4 : y i < z k i + n k := by exact_mod_cast b2
  exact ⟨by omega, by omega⟩

/-- Far along, the points whose cells lie in the cubes of sites stay in one box. -/
lemma cells_bounded {L : ℕ → ℝ} {n : ℕ → ℕ} {z : ℕ → Site d} {a : Fin d → ℝ} {ℓ : ℝ}
    (hS : ScaledCubes L n z a ℓ) :
    ∀ᶠ k in atTop, ∀ x : Pt d, cellOf (L k) x ∈ shift d (z k) (cube d (n k)) →
      x ∈ {x : Pt d | ∀ i, a i - 1 ≤ x i ∧ x i ≤ a i + ℓ + 3} := by
  have hz : ∀ᶠ k in atTop, ∀ i, (z k i : ℝ) / L k < a i + 1 :=
    eventually_all.2 fun i => (hS.2.1 i).eventually_lt_const (by linarith)
  have hz' : ∀ᶠ k in atTop, ∀ i, a i - 1 < (z k i : ℝ) / L k :=
    eventually_all.2 fun i => (hS.2.1 i).eventually_const_lt (by linarith)
  have hn : ∀ᶠ k in atTop, (n k : ℝ) / L k < ℓ + 1 := hS.2.2.eventually_lt_const (by linarith)
  filter_upwards [hz, hz', hn, hS.1.eventually_ge_atTop 1] with k h1 h2 h3 h4 x hx i
  have hL : 0 < L k := by linarith
  have a1 := h1 i
  have a2 := h2 i
  rw [div_lt_iff₀ hL] at a1 h3
  rw [lt_div_iff₀ hL] at a2
  have a3 : (cellOf (L k) x i : ℝ) ≤ L k * x i := Int.floor_le _
  have a4 : L k * x i < cellOf (L k) x i + 1 := Int.lt_floor_add_one _
  obtain ⟨c1, c2⟩ := NetExt.mem_V.1 hx i
  have b1 : (z k i : ℝ) ≤ cellOf (L k) x i := by
    exact_mod_cast (by omega : z k i ≤ cellOf (L k) x i)
  have b2 : (cellOf (L k) x i : ℝ) < z k i + n k := by
    exact_mod_cast (by omega : cellOf (L k) x i < z k i + n k)
  exact ⟨le_of_mul_le_mul_left (by linarith) hL, le_of_mul_le_mul_left (by linarith) hL⟩

lemma measurable_cell (L : ℝ) (F : Site d → ℝ) :
    Measurable fun x : Pt d => F (cellOf L x) := by
  have h : Measurable (cellOf L : Pt d → Site d) := Measurable.of_eval fun i => by
    have hm : Measurable fun x : Pt d => x i :=
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable
    exact Int.measurable_floor.comp (hm.const_mul L)
  exact (measurable_of_countable F).comp h

/-- The corners of the cells of a point converge to the point. -/
lemma corner_tendsto {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (x : Pt d) :
    Tendsto (fun k => (L k)⁻¹ • toPt (cellOf (L k) x)) atTop (𝓝 x) := by
  have h : Tendsto (fun k => fun i => (L k)⁻¹ * (cellOf (L k) x i : ℝ)) atTop
      (𝓝 fun i => x i) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_
      (tendsto_inv_atTop_zero.comp hL)
    filter_upwards [hL.eventually_gt_atTop 0] with k hk
    have a3 : (cellOf (L k) x i : ℝ) ≤ L k * x i := Int.floor_le _
    have a4 : L k * x i < cellOf (L k) x i + 1 := Int.lt_floor_add_one _
    have e : (L k)⁻¹ * (cellOf (L k) x i : ℝ) - x i
        = (L k)⁻¹ * ((cellOf (L k) x i : ℝ) - L k * x i) := by
      rw [mul_sub, inv_mul_cancel_left₀ hk.ne']
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hk)]
    exact mul_le_of_le_one_right (inv_pos.2 hk).le (abs_le.2 ⟨by linarith, by linarith⟩)
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp h

/-! ### Summation by parts on the cells -/

lemma parts [NeZero d] (h0 : CellsAndLaplacian) {L : ℝ} (hL : 0 < L) (V : Finset (Site d))
    (f g : Site d → ℝ) (hg : ∀ y ∉ V, g y = 0) :
    ∫ x : Pt d, f (cellOf L x) * g (cellOf L x)
      = -∫ x : Pt d, scaledPot L V f x * (L ^ 2 * (nbrAvg g (cellOf L x) - g (cellOf L x))) := by
  have hI := (h0 d).2.1 L hL
  have s1 : (Function.support fun y => f y * g y) ⊆ V := fun y hy => by
    by_contra h
    exact hy (by simp [hg y h])
  have s2 : (Function.support fun y => gpot V f y / L ^ 2 * (L ^ 2 * (nbrAvg g y - g y))) ⊆ V :=
    fun y hy => by
      by_contra h
      have h' : y ∉ V := h
      exact hy (by simp [gpot, ext0, h'])
  have e1 := hI (fun y => f y * g y) (V.finite_toSet.subset s1)
  have e2 := hI (fun y => gpot V f y / L ^ 2 * (L ^ 2 * (nbrAvg g y - g y)))
    (V.finite_toSet.subset s2)
  have hp := ArwPoint.PotByParts_holds d V (fun i => f i) g hg
  unfold scaledPot
  rw [e1, e2, finsum_eq_sum_of_support_subset _ s1, finsum_eq_sum_of_support_subset _ s2,
    ← mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_coe_sort V (fun y => f y * g y), hp,
    ← Finset.sum_coe_sort V]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  have hy : gpot V f y = pot d V (fun i => f i) y := by simp [gpot, ext0]
  rw [hy, ArwPoint.lapR, div_mul_eq_mul_div, mul_left_comm,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hL.ne')]
  ring

end HeightStacks.Shape.CellFields
