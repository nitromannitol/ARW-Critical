import FourSectors.RateParts
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lattice points in a sector of a disk

The number of nonzero lattice points of the disk of radius `r` whose angle lies in the sector `σ`
at margin `e` is asymptotic to the area of that sector of the disk. We rescale the lattice points
by `r⁻¹`, so that they become the points of the finer lattice `r⁻¹ ℤ²` in a fixed sector of the
unit disk, and apply the general count of points of a fine lattice in a set whose frontier is
null. The area of the sector is computed in polar coordinates.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

namespace Count

open MeasureTheory Set Filter Topology
open scoped Pointwise

/-- The set of angles of the sector `σ` at margin `e`. -/
def angles (e : ℝ) (σ : Fin 4) : Set ℝ := {θ | InSector e θ σ}

/-- The part of the open unit disk in the complex plane, without the origin, whose angle lies
in the sector `σ` at margin `e`. -/
def sec (e : ℝ) (σ : Fin 4) : Set ℂ :=
  Metric.ball (0 : ℂ) 1 ∩ ({0}ᶜ ∩ Complex.arg ⁻¹' angles e σ)

/-- A point of the real plane, read as a complex number. -/
def cpx (p : Fin 2 → ℝ) : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I

/-- The same sector of the unit disk, as a subset of `Fin 2 → ℝ`. -/
def secR (e : ℝ) (σ : Fin 4) : Set (Fin 2 → ℝ) := cpx ⁻¹' sec e σ

lemma fin4_cases : ∀ τ : Fin 4, τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 := by decide

/-! ### The four sets of angles -/

lemma angles_zero (e : ℝ) : angles e 0 = {θ | |θ| < Real.pi / 2 - e} := by
  ext θ; simp [angles, InSector]

lemma angles_one (e : ℝ) :
    angles e 1 = {θ | Real.pi / 2 + e < θ} ∩ {θ | θ < 3 * Real.pi / 4 - e} := by
  ext θ; simp [angles, InSector]

lemma angles_two (e : ℝ) : angles e 2 = {θ | 3 * Real.pi / 4 + e < |θ|} := by
  ext θ; simp [angles, InSector]

lemma angles_three (e : ℝ) :
    angles e 3 = {θ | -(3 * Real.pi / 4) + e < θ} ∩ {θ | θ < -(Real.pi / 2) - e} := by
  ext θ; simp [angles, InSector]

lemma isOpen_angles (e : ℝ) (σ : Fin 4) : IsOpen (angles e σ) := by
  rcases fin4_cases σ with rfl | rfl | rfl | rfl
  · rw [angles_zero]; exact isOpen_lt continuous_abs continuous_const
  · rw [angles_one]
    exact (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)
  · rw [angles_two]; exact isOpen_lt continuous_const continuous_abs
  · rw [angles_three]
    exact (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)

/-- The frontier of each set of angles consists of at most four points `±a`, `±b`. -/
lemma frontier_angles (e : ℝ) (σ : Fin 4) :
    ∃ a b : ℝ, frontier (angles e σ) ⊆ {θ | |θ| = a ∨ |θ| = b} := by
  rcases fin4_cases σ with rfl | rfl | rfl | rfl
  · refine ⟨Real.pi / 2 - e, Real.pi / 2 - e, ?_⟩
    rw [angles_zero]
    intro θ hθ
    exact Or.inl (frontier_lt_subset_eq (f := fun θ : ℝ => |θ|) (g := fun _ => Real.pi / 2 - e)
      continuous_abs continuous_const hθ)
  · refine ⟨|Real.pi / 2 + e|, |3 * Real.pi / 4 - e|, ?_⟩
    rw [angles_one]
    intro θ hθ
    rcases frontier_inter_subset _ _ hθ with h | h
    · have := frontier_lt_subset_eq (f := fun _ : ℝ => Real.pi / 2 + e) (g := id)
        continuous_const continuous_id h.1
      simp only [mem_setOf_eq, id] at this
      left; rw [← this]
    · have := frontier_lt_subset_eq (f := id) (g := fun _ : ℝ => 3 * Real.pi / 4 - e)
        continuous_id continuous_const h.2
      simp only [mem_setOf_eq, id] at this
      right; rw [this]
  · refine ⟨3 * Real.pi / 4 + e, 3 * Real.pi / 4 + e, ?_⟩
    rw [angles_two]
    intro θ hθ
    have := frontier_lt_subset_eq (f := fun _ : ℝ => 3 * Real.pi / 4 + e) (g := fun θ : ℝ => |θ|)
      continuous_const continuous_abs hθ
    simp only [mem_setOf_eq] at this
    exact Or.inl this.symm
  · refine ⟨|-(3 * Real.pi / 4) + e|, |-(Real.pi / 2) - e|, ?_⟩
    rw [angles_three]
    intro θ hθ
    rcases frontier_inter_subset _ _ hθ with h | h
    · have := frontier_lt_subset_eq (f := fun _ : ℝ => -(3 * Real.pi / 4) + e) (g := id)
        continuous_const continuous_id h.1
      simp only [mem_setOf_eq, id] at this
      left; rw [← this]
    · have := frontier_lt_subset_eq (f := id) (g := fun _ : ℝ => -(Real.pi / 2) - e)
        continuous_id continuous_const h.2
      simp only [mem_setOf_eq, id] at this
      right; rw [this]

/-- The length of the set of angles of the sector `σ` at margin `e`. -/
lemma length_angles {e : ℝ} (he0 : 0 ≤ e) (he : e < Real.pi / 8) (σ : Fin 4) :
    volume.real (angles e σ ∩ Ioo (-Real.pi) Real.pi) =
      ![Real.pi, Real.pi / 4, Real.pi / 2, Real.pi / 4] σ - 2 * e := by
  have hpi := Real.pi_pos
  rcases fin4_cases σ with rfl | rfl | rfl | rfl
  · have h : angles e 0 ∩ Ioo (-Real.pi) Real.pi = Ioo (-(Real.pi / 2 - e)) (Real.pi / 2 - e) := by
      ext θ
      simp only [angles_zero, mem_inter_iff, mem_setOf_eq, mem_Ioo, abs_lt]
      constructor
      · rintro ⟨h, -⟩; exact h
      · rintro h; exact ⟨h, by linarith [h.1], by linarith [h.2]⟩
    have hw : ![Real.pi, Real.pi / 4, Real.pi / 2, Real.pi / 4] (0 : Fin 4) = Real.pi := rfl
    rw [h, Real.volume_real_Ioo_of_le (by linarith), hw]; ring
  · have h : angles e 1 ∩ Ioo (-Real.pi) Real.pi =
        Ioo (Real.pi / 2 + e) (3 * Real.pi / 4 - e) := by
      ext θ
      simp only [angles_one, mem_inter_iff, mem_setOf_eq, mem_Ioo]
      constructor
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
    have hw : ![Real.pi, Real.pi / 4, Real.pi / 2, Real.pi / 4] (1 : Fin 4) = Real.pi / 4 := rfl
    rw [h, Real.volume_real_Ioo_of_le (by linarith), hw]; ring
  · have h : angles e 2 ∩ Ioo (-Real.pi) Real.pi =
        Ioo (-Real.pi) (-(3 * Real.pi / 4 + e)) ∪ Ioo (3 * Real.pi / 4 + e) Real.pi := by
      ext θ
      simp only [angles_two, mem_inter_iff, mem_setOf_eq, mem_Ioo, mem_union, lt_abs]
      constructor
      · rintro ⟨h | h, h1, h2⟩
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl ⟨h1, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inr (by linarith), h1, by linarith⟩
        · exact ⟨Or.inl h1, by linarith, h2⟩
    have hd : Disjoint (Ioo (-Real.pi) (-(3 * Real.pi / 4 + e))) (Ioo (3 * Real.pi / 4 + e) Real.pi) :=
      Set.disjoint_left.2 fun θ h1 h2 => by linarith [h1.2, h2.1]
    have hw : ![Real.pi, Real.pi / 4, Real.pi / 2, Real.pi / 4] (2 : Fin 4) = Real.pi / 2 := rfl
    rw [h, measureReal_union hd measurableSet_Ioo measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne,
      Real.volume_real_Ioo_of_le (by linarith),
      Real.volume_real_Ioo_of_le (by linarith), hw]
    ring
  · have h : angles e 3 ∩ Ioo (-Real.pi) Real.pi =
        Ioo (-(3 * Real.pi / 4) + e) (-(Real.pi / 2) - e) := by
      ext θ
      simp only [angles_three, mem_inter_iff, mem_setOf_eq, mem_Ioo]
      constructor
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
    have hw : ![Real.pi, Real.pi / 4, Real.pi / 2, Real.pi / 4] (3 : Fin 4) = Real.pi / 4 := rfl
    rw [h, Real.volume_real_Ioo_of_le (by linarith), hw]; ring

/-! ### Basic facts on the sector -/

lemma cpx_re (p : Fin 2 → ℝ) : (cpx p).re = p 0 := by simp [cpx]

lemma cpx_im (p : Fin 2 → ℝ) : (cpx p).im = p 1 := by simp [cpx]

lemma continuous_cpx : Continuous cpx := by unfold cpx; fun_prop

lemma cpx_eq : cpx = ⇑Complex.measurableEquivPi.symm := funext fun _ => rfl

/-- Reading the plane as the complex numbers preserves the Lebesgue measure. -/
lemma volume_preimage_cpx (X : Set ℂ) : volume (cpx ⁻¹' X) = volume X := by
  rw [cpx_eq]; exact Complex.volume_preserving_equiv_pi.symm.measure_preimage_equiv X

lemma mem_secR_iff {e : ℝ} {σ : Fin 4} {p : Fin 2 → ℝ} :
    p ∈ secR e σ ↔ ‖cpx p‖ < 1 ∧ cpx p ≠ 0 ∧ InSector e (Complex.arg (cpx p)) σ := by
  simp only [secR, sec, angles, mem_preimage, mem_inter_iff, Metric.mem_ball, dist_zero_right,
    mem_compl_singleton_iff, mem_setOf_eq]

lemma measurableSet_sec (e : ℝ) (σ : Fin 4) : MeasurableSet (sec e σ) :=
  measurableSet_ball.inter ((measurableSet_singleton 0).compl.inter
    (Complex.measurable_arg (isOpen_angles e σ).measurableSet))

lemma measurableSet_secR (e : ℝ) (σ : Fin 4) : MeasurableSet (secR e σ) :=
  continuous_cpx.measurable (measurableSet_sec e σ)

lemma isBounded_secR (e : ℝ) (σ : Fin 4) : Bornology.IsBounded (secR e σ) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
  intro p hp
  rw [mem_secR_iff] at hp
  have h0 : |p 0| ≤ ‖cpx p‖ := by
    have := Complex.abs_re_le_norm (cpx p); rwa [cpx_re] at this
  have h1 : |p 1| ≤ ‖cpx p‖ := by
    have := Complex.abs_im_le_norm (cpx p); rwa [cpx_im] at this
  have hall : ∀ i, |p i| ≤ ‖cpx p‖ := by
    intro i; fin_cases i
    · exact h0
    · exact h1
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  exact (hall i).trans hp.1.le

/-- Scaling by a factor in `(0, 1]` keeps a point in the sector. -/
lemma smul_mem_secR {e : ℝ} {σ : Fin 4} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {p : Fin 2 → ℝ}
    (hp : p ∈ secR e σ) : t • p ∈ secR e σ := by
  rw [mem_secR_iff] at hp ⊢
  have hc : cpx (t • p) = (t : ℂ) * cpx p := by
    apply Complex.ext <;> simp [cpx]
  rw [hc, norm_mul, Complex.norm_of_nonneg ht0.le, Complex.arg_real_mul _ ht0]
  refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 ht0.ne') hp.2.1, hp.2.2⟩
  calc t * ‖cpx p‖ ≤ 1 * ‖cpx p‖ := by gcongr
    _ < 1 := by rw [one_mul]; exact hp.1

/-- The sector is a cone cut with the unit disk, so it grows with the scaling factor. -/
lemma smul_subset_secR (e : ℝ) (σ : Fin 4) :
    ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → x • secR e σ ⊆ y • secR e σ := by
  intro x y hx hxy p hp
  rw [Set.mem_smul_set] at hp ⊢
  obtain ⟨q, hq, rfl⟩ := hp
  have hy : 0 < y := hx.trans_le hxy
  refine ⟨(x / y) • q, smul_mem_secR (div_pos hx hy) ((div_le_one hy).2 hxy) hq, ?_⟩
  have hy' := hy.ne'
  rw [smul_smul]
  congr 1
  field_simp

/-! ### The count as a count of points of a fine lattice -/

lemma zdNorm_eq (z : Z2) : zdNorm z = ‖toC z‖ := by
  rw [Complex.norm_def, Complex.normSq_apply, zdNorm, Fin.sum_univ_two]
  simp [toC, sq]

lemma toC_eq_zero {z : Z2} : toC z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp [toC] at h0 h1
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  · rintro rfl; apply Complex.ext <;> simp [toC]

lemma mem_secR_scale {e r : ℝ} {σ : Fin 4} (hr : 0 < r) (z : Z2) :
    (fun i => r⁻¹ * (z i : ℝ)) ∈ secR e σ ↔ z ≠ 0 ∧ zdNorm z < r ∧ InSector e (angle z) σ := by
  have hc : cpx (fun i => r⁻¹ * (z i : ℝ)) = ((r⁻¹ : ℝ) : ℂ) * toC z := by
    apply Complex.ext <;> simp [cpx, toC]
  have h0 : ((r⁻¹ : ℝ) : ℂ) * toC z ≠ 0 ↔ z ≠ 0 := by
    have : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hr.ne')
    simp only [ne_eq, mul_eq_zero, this, false_or, toC_eq_zero]
  unfold angle
  rw [mem_secR_iff, hc, Complex.arg_real_mul _ (inv_pos.2 hr), norm_mul,
    Complex.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_lt_iff₀ hr, mul_one, ← zdNorm_eq, h0]
  tauto

lemma mem_lat_smul (r : ℝ) (p : Fin 2 → ℝ) :
    p ∈ r⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) : Set (Fin 2 → ℝ)) ↔
      ∃ z : Fin 2 → ℤ, p = fun i => r⁻¹ * (z i : ℝ) := by
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem] at hv
    choose z hz using hv
    refine ⟨z, funext fun i => ?_⟩
    have := hz i
    simp only [Pi.basisFun_repr, algebraMap_int_eq, eq_intCast] at this
    simp [this]
  · rintro ⟨z, rfl⟩
    refine ⟨fun i => (z i : ℝ), ?_, ?_⟩
    · rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem]
      intro i
      exact ⟨z i, by simp⟩
    · funext i; simp [smul_eq_mul]

/-- After scaling by `r⁻¹`, the counted lattice points are the points of the lattice
`r⁻¹ ℤ²` in the sector of the unit disk. -/
lemma card_eq {e r : ℝ} {σ : Fin 4} (hr : 0 < r) :
    ({z : Z2 | z ≠ 0 ∧ zdNorm z < r ∧ InSector e (angle z) σ}.ncard) =
      Nat.card ↑(secR e σ ∩
        r⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) : Set (Fin 2 → ℝ))) := by
  have hf : Function.Injective (fun (z : Z2) (i : Fin 2) => r⁻¹ * (z i : ℝ)) := by
    intro z w h
    funext i
    have := congrFun h i
    simp only at this
    have := mul_left_cancel₀ (inv_ne_zero hr.ne') this
    exact_mod_cast this
  have hset : secR e σ ∩
      r⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) : Set (Fin 2 → ℝ)) =
      (fun (z : Z2) (i : Fin 2) => r⁻¹ * (z i : ℝ)) ''
        {z : Z2 | z ≠ 0 ∧ zdNorm z < r ∧ InSector e (angle z) σ} := by
    ext p
    rw [mem_inter_iff, mem_lat_smul r, mem_image]
    constructor
    · rintro ⟨hp, z, rfl⟩
      exact ⟨z, (mem_secR_scale hr z).1 hp, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(mem_secR_scale hr z).2 hz, z, rfl⟩
  rw [hset, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ hf]

/-! ### The frontier is null -/

lemma frontier_inter_subset' {α : Type*} [TopologicalSpace α] (s t : Set α) :
    frontier (s ∩ t) ⊆ frontier s ∪ frontier t :=
  (frontier_inter_subset s t).trans (union_subset_union inter_subset_left inter_subset_right)

/-- Off the real axis `arg` is continuous, so the frontier of a preimage under `arg` lies in the
real axis together with the preimage of the frontier. -/
lemma frontier_arg_preimage (T : Set ℝ) :
    frontier (Complex.arg ⁻¹' T) ⊆ {z : ℂ | z.im = 0} ∪ Complex.arg ⁻¹' frontier T := by
  intro z hz
  by_cases hs : z ∈ Complex.slitPlane
  · right
    have hc := Complex.continuousAt_arg hs
    rw [frontier_eq_closure_inter_closure] at hz
    rw [mem_preimage, frontier_eq_closure_inter_closure]
    refine ⟨closure_mono (image_preimage_subset _ _) (mem_closure_image hc hz.1),
      closure_mono ?_ (mem_closure_image hc hz.2)⟩
    rw [← preimage_compl]
    exact image_preimage_subset _ _
  · left
    rw [Complex.mem_slitPlane_iff] at hs
    push Not at hs
    exact hs.2

/-- A line through the origin is null. -/
lemma volume_line {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {z : ℂ | z.re * a + z.im * b = 0} = 0 := by
  let ℓ : ℂ →ₗ[ℝ] ℝ := a • Complex.reLm + b • Complex.imLm
  have hℓ : ∀ z : ℂ, ℓ z = a * z.re + b * z.im := fun z => by
    simp [ℓ, Complex.reLm_coe, Complex.imLm_coe]
  have hsub : {z : ℂ | z.re * a + z.im * b = 0} = (LinearMap.ker ℓ : Set ℂ) := by
    ext z
    simp only [mem_setOf_eq, SetLike.mem_coe, LinearMap.mem_ker, hℓ]
    constructor <;> intro h <;> linarith
  rw [hsub]
  apply Measure.addHaar_submodule
  intro h
  have hz : (⟨a, b⟩ : ℂ) ∈ LinearMap.ker ℓ := by rw [h]; exact Submodule.mem_top
  rw [LinearMap.mem_ker, hℓ] at hz
  have ha : a * a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  have hb : b * b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  rcases hab with h' | h'
  · exact h' (mul_self_eq_zero.1 ha)
  · exact h' (mul_self_eq_zero.1 hb)

/-- A ray of constant angle is null. -/
lemma volume_arg_eq (a : ℝ) : volume (Complex.arg ⁻¹' {a}) = 0 := by
  refine measure_mono_null ?_ (volume_line (a := Real.sin a) (b := -Real.cos a) ?_)
  · intro z hz
    simp only [mem_preimage, mem_singleton_iff] at hz
    simp only [mem_setOf_eq]
    rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z, hz]
    ring
  · by_contra h
    push Not at h
    have := Real.sin_sq_add_cos_sq a
    rw [h.1, neg_eq_zero.1 h.2] at this
    norm_num at this

lemma volume_im_eq_zero : volume {z : ℂ | z.im = 0} = 0 := by
  refine measure_mono_null ?_ (volume_line (a := 0) (b := 1) (Or.inr one_ne_zero))
  intro z hz
  simp only [mem_setOf_eq] at hz ⊢
  rw [hz]; ring

lemma volume_frontier_sec (e : ℝ) (σ : Fin 4) : volume (frontier (sec e σ)) = 0 := by
  obtain ⟨a, b, hab⟩ := frontier_angles e σ
  have hsub : frontier (sec e σ) ⊆ Metric.sphere 0 1 ∪ ({0} ∪ ({z : ℂ | z.im = 0} ∪
      ((Complex.arg ⁻¹' {a} ∪ Complex.arg ⁻¹' {-a}) ∪
        (Complex.arg ⁻¹' {b} ∪ Complex.arg ⁻¹' {-b})))) := by
    refine (frontier_inter_subset' _ _).trans
      (union_subset_union (frontier_ball 0 one_ne_zero).subset ?_)
    refine (frontier_inter_subset' _ _).trans (union_subset_union ?_ ?_)
    · rw [frontier_compl]
      exact frontier_subset_closure.trans closure_singleton.subset
    · refine (frontier_arg_preimage _).trans (union_subset_union_right _ ?_)
      intro z hz
      have key : Complex.arg z = a ∨ Complex.arg z = -a ∨ Complex.arg z = b ∨
          Complex.arg z = -b := by
        rcases hab hz with h | h <;> rcases abs_choice (Complex.arg z) with h' | h'
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith)))
      simp only [mem_union, mem_preimage, mem_singleton_iff]
      tauto
  refine measure_mono_null hsub ?_
  refine measure_union_null (Measure.addHaar_sphere volume 0 1)
    (measure_union_null (measure_singleton 0) (measure_union_null volume_im_eq_zero
      (measure_union_null (measure_union_null (volume_arg_eq a) (volume_arg_eq (-a)))
        (measure_union_null (volume_arg_eq b) (volume_arg_eq (-b))))))

/-- The frontier of the sector is null. -/
lemma volume_frontier_secR (e : ℝ) (σ : Fin 4) : volume (frontier (secR e σ)) = 0 :=
  measure_mono_null (continuous_cpx.frontier_preimage_subset _)
    ((volume_preimage_cpx _).trans (volume_frontier_sec e σ))

/-! ### The area in polar coordinates -/

lemma polar_mem_sec {e : ℝ} {σ : Fin 4} {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Complex.polarCoord.symm (ρ, θ) ∈ sec e σ ↔ ρ < 1 ∧ θ ∈ angles e σ := by
  simp only [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]
  have hne : (ρ : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [norm_mul, Complex.norm_cos_add_sin_mul_I, Complex.norm_of_nonneg hρ.le, norm_zero,
      mul_one] at this
    exact hρ.ne' this
  simp only [sec, mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_compl_singleton_iff,
    mem_preimage]
  rw [Complex.arg_mul_cos_add_sin_mul_I hρ ⟨hθ.1, hθ.2.le⟩, norm_mul,
    Complex.norm_cos_add_sin_mul_I, Complex.norm_of_nonneg hρ.le, mul_one]
  tauto

/-- The area of the sector of the unit disk is half the length of its set of angles. -/
lemma volume_real_sec_eq (e : ℝ) (σ : Fin 4) :
    volume.real (sec e σ) = volume.real (angles e σ ∩ Ioo (-Real.pi) Real.pi) / 2 := by
  have hm := measurableSet_sec e σ
  set A := angles e σ ∩ Ioo (-Real.pi) Real.pi with hA
  have hQ : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ A) :=
    measurableSet_Ioo.prod ((isOpen_angles e σ).measurableSet.inter measurableSet_Ioo)
  have h0 := Complex.integral_comp_polarCoord_symm ((sec e σ).indicator (1 : ℂ → ℝ))
  rw [← integral_indicator_one hm, ← h0]
  have h1 : ∫ p in polarCoord.target, p.1 • (sec e σ).indicator (1 : ℂ → ℝ)
        (Complex.polarCoord.symm p) =
      ∫ p in polarCoord.target, (Ioo (0 : ℝ) 1 ×ˢ A).indicator (fun q : ℝ × ℝ => q.1 * 1) p := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet ?_
    intro p hp
    obtain ⟨hρ, hθ⟩ : p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioo (-Real.pi) Real.pi := hp
    have hmem := polar_mem_sec (e := e) (σ := σ) hρ hθ
    rw [Prod.mk.eta] at hmem
    dsimp only
    by_cases hin : p.1 < 1 ∧ p.2 ∈ angles e σ
    · have hpQ : p ∈ Ioo (0 : ℝ) 1 ×ˢ A := ⟨⟨hρ, hin.1⟩, hin.2, hθ⟩
      rw [indicator_of_mem (hmem.2 hin), indicator_of_mem hpQ]
      simp
    · have hpQ : p ∉ Ioo (0 : ℝ) 1 ×ˢ A := fun h => hin ⟨h.1.2, h.2.1⟩
      rw [indicator_of_notMem (mt hmem.1 hin), indicator_of_notMem hpQ]
      simp
  rw [h1, setIntegral_indicator hQ]
  have h2 : polarCoord.target ∩ (Ioo (0 : ℝ) 1 ×ˢ A) = Ioo (0 : ℝ) 1 ×ˢ A := by
    apply inter_eq_right.2
    intro p hp
    exact ⟨hp.1.1, hp.2.2⟩
  have hprod : ∫ q in Ioo (0 : ℝ) 1 ×ˢ A, q.1 * 1 ∂((volume : Measure ℝ).prod volume) =
      (∫ x in Ioo (0 : ℝ) 1, x) * ∫ _ in A, (1 : ℝ) :=
    setIntegral_prod_mul (fun x : ℝ => x) (fun _ : ℝ => (1 : ℝ)) _ _
  rw [h2, Measure.volume_eq_prod, hprod, setIntegral_const, smul_eq_mul, mul_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  ring

/-- The area of the sector of the unit disk. -/
lemma volume_real_secR {e : ℝ} (he0 : 0 ≤ e) (he : e < Real.pi / 8) (σ : Fin 4) :
    volume.real (secR e σ) = (![Real.pi, Real.pi / 4, Real.pi / 2, Real.pi / 4] σ - 2 * e) / 2 := by
  rw [← length_angles he0 he σ, ← volume_real_sec_eq, secR, measureReal_def, measureReal_def,
    volume_preimage_cpx]

end Count

open Count Filter

/-- The share of the lattice points of a large disk in the sector `σ` at margin `e` tends to the
share of the area of the disk taken by that sector. -/
theorem sectorCount_holds : SectorCount := by
  intro e he0 he σ
  have hlim := tendsto_card_div_pow_atTop_volume' (secR e σ) (isBounded_secR e σ)
    (measurableSet_secR e σ) (volume_frontier_secR e σ) (smul_subset_secR e σ)
  rw [volume_real_secR he0 he, Fintype.card_fin] at hlim
  have h2 := hlim.div_const Real.pi
  rw [div_div] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [card_eq hr, div_div, mul_comm (r ^ 2) Real.pi]

end AlignedRotor.FourSectors
