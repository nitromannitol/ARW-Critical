/-
The lattice noise of a coupling (l.1571-1583): `ζ_N = ν/ν_* (P - I) Y_N` is an i.i.d.
Gaussian field, its odometer is `ν/ν_* (S_j Y_N - Y_N)`, and on a coupling
`N^{-2}/ν Σ ζ_N ψ_N` converges in `L²` to `(8 ν_*)^{-1} (𝒳 + F)(Δψ)`, a centred
Gaussian variable of variance `‖ψ‖²`.
-/
import D4.Stage2.NonGauss
import D4.Proofs.Shared.S15Scenery
import Sandpile.Support.ContCell
import D4.Proofs.Shared.Differences
import D4.Proofs.Shared.Pairing

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

set_option maxSynthPendingDepth 5
set_option maxHeartbeats 1000000

namespace D4

/-! ### The Laplacian of a test function and its discrete version -/

private lemma NG01_laplacian_eq (ψ : E4 → ℝ) (z : E4) :
    Laplacian.laplacian ψ z
      = ∑ i : Fin 4, fderiv ℝ (fderiv ℝ ψ) z (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis ψ
    (EuclideanSpace.basisFun (Fin 4) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp [EuclideanSpace.basisFun_apply]

private lemma NG01_testFn_laplacian {ψ : E4 → ℝ} (hψ : IsTestFn Set.univ ψ) :
    IsTestFn Set.univ (Laplacian.laplacian ψ) := by
  have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq rfl
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := hψ.1.fderiv_right hle
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ ψ)) := h1.fderiv_right hle
  have e : Laplacian.laplacian ψ = fun z => ∑ i : Fin 4, fderiv ℝ (fderiv ℝ ψ) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
    funext (NG01_laplacian_eq ψ)
  refine ⟨?_, ?_, Set.subset_univ _⟩
  · rw [e]
    exact ContDiff.sum fun i _ => (h2.clm_apply contDiff_const).clm_apply contDiff_const
  · refine HasCompactSupport.intro ((hψ.2.1.fderiv ℝ).fderiv ℝ) fun z hz => ?_
    rw [NG01_laplacian_eq, image_eq_zero_of_notMem_tsupport hz]
    simp

/-- The step of the mesh in direction `i`. -/
private noncomputable def NG01_step (N : ℝ) (i : Fin 4) : E4 :=
  N⁻¹ • EuclideanSpace.single i 1

/-- The error of the discrete Laplacian. -/
private noncomputable def NG01_err (N : ℝ) (ψ : E4 → ℝ) (z : E4) : ℝ :=
  (∑ i : Fin 4, (ψ (z + NG01_step N i) + ψ (z - NG01_step N i) - 2 * ψ z)) / 8
    - Laplacian.laplacian ψ z / (8 * N ^ 2)

private lemma NG01_norm_step {N : ℝ} (hN : 0 < N) (i : Fin 4) : ‖NG01_step N i‖ = N⁻¹ := by
  unfold NG01_step
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN.le), PiLp.norm_single, norm_one, mul_one]

private lemma NG01_err_bound {ψ : E4 → ℝ} (hψ : IsTestFn Set.univ ψ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ N : ℝ, 0 < N → ∀ z, |NG01_err N ψ z| ≤ L * (N⁻¹) ^ 4 := by
  have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq rfl
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := hψ.1.fderiv_right hle
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ ψ)) := h1.fderiv_right hle
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ))) := h2.fderiv_right hle
  have h4 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)))) :=
    h3.fderiv_right hle
  obtain ⟨L, hL⟩ := h4.continuous.bounded_above_of_compact_support
    ((((hψ.2.1.fderiv ℝ).fderiv ℝ).fderiv ℝ).fderiv ℝ)
  have hL0 : 0 ≤ L := le_trans (norm_nonneg _) (hL 0)
  refine ⟨L, hL0, fun N hN z => ?_⟩
  have h : ∀ i : Fin 4, |ψ (z + NG01_step N i) + ψ (z - NG01_step N i) - 2 * ψ z
      - fderiv ℝ (fderiv ℝ ψ) z (NG01_step N i) (NG01_step N i)| ≤ 2 * L * (N⁻¹) ^ 4 := by
    intro i
    have h := fourth_diff_le hψ.1 hL z (NG01_step N i)
    rwa [NG01_norm_step hN] at h
  have hD : ∑ i : Fin 4, fderiv ℝ (fderiv ℝ ψ) z (NG01_step N i) (NG01_step N i)
      = Laplacian.laplacian ψ z / N ^ 2 := by
    rw [NG01_laplacian_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold NG01_step
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
  have e : NG01_err N ψ z = (∑ i : Fin 4, (ψ (z + NG01_step N i) + ψ (z - NG01_step N i)
      - 2 * ψ z - fderiv ℝ (fderiv ℝ ψ) z (NG01_step N i) (NG01_step N i))) / 8 := by
    unfold NG01_err
    conv_rhs => rw [Finset.sum_sub_distrib, hD]
    ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), div_le_iff₀ (by norm_num)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith [show 0 ≤ L * (N⁻¹) ^ 4 by positivity]

/-! ### The lattice pairing -/

private lemma NG01_integrable (N : ℝ) (f : Z4 → ℝ) {ψ : E4 → ℝ} (hc : Continuous ψ)
    (hs : HasCompactSupport ψ) : Integrable fun z => embed N f z * ψ z := by
  obtain ⟨M, hM⟩ := hs.isCompact.isBounded.exists_norm_le
  set s : Finset Z4 := Fintype.piFinset fun _ => Finset.Icc (-⌈|N| * M⌉) ⌈|N| * M⌉ with hsdef
  have hmem : ∀ z, ψ z ≠ 0 → (fun i => ⌊N * z i⌋) ∈ s := by
    intro z hz
    have hzM : ‖z‖ ≤ M := hM z (subset_tsupport ψ hz)
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 : |N * z i| ≤ |N| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le z i).trans hzM) (abs_nonneg N)
    have h2 := abs_le.1 h1
    constructor
    · rw [Int.le_floor, Int.cast_neg]
      exact (neg_le_neg (Int.le_ceil _)).trans h2.1
    · exact (Int.floor_mono h2.2).trans (Int.floor_le_ceil _)
  have hm : Measurable fun z : E4 => embed N f z :=
    (measurable_of_countable f).comp
      (measurable_pi_iff.2 fun i => Sandpile.Support.measurable_coord N i)
  refine Integrable.mono' (g := fun z => (∑ x ∈ s, |f x|) * |ψ z|)
    ((hc.integrable_of_hasCompactSupport hs).abs.const_mul _)
    (hm.mul hc.measurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hz : ψ z = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun x => |f x|) (fun x _ => abs_nonneg _) (hmem z hz))
    (abs_nonneg _)

/-- The sites whose cells meet the ball of radius `M`. -/
private lemma NG01_cells {N : ℝ} (hN : 0 < N) {M : ℝ} (_hM : 0 ≤ M) :
    ∃ s : Finset Z4, (∀ z : E4, ‖z‖ ≤ M → (fun i => ⌊N * z i⌋) ∈ s) ∧
      ∀ x ∈ s, ‖toE x‖ ≤ N * M + 2 := by
  classical
  refine ⟨(Fintype.piFinset fun _ => Finset.Icc (-⌈N * M⌉) ⌈N * M⌉).filter
    fun x => ‖toE x‖ ≤ N * M + 2, fun z hz => ?_, fun x hx => (Finset.mem_filter.1 hx).2⟩
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_, ?_⟩
  · have h1 : |N * z i| ≤ N * M := by
      rw [abs_mul, abs_of_pos hN]
      exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le z i).trans hz) hN.le
    have h2 := abs_le.1 h1
    constructor
    · rw [Int.le_floor, Int.cast_neg]
      exact (neg_le_neg (Int.le_ceil _)).trans h2.1
    · exact (Int.floor_mono h2.2).trans (Int.floor_le_ceil _)
  · have h1 : ‖toE (fun i => ⌊N * z i⌋) - N • z‖ ≤ 2 := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => (1 : ℝ)) fun i _ => ?_).trans
        (by norm_num)
      have h3 := Int.floor_le (N * z i)
      have h4 := Int.lt_floor_add_one (N * z i)
      have h5 : (toE (fun i => ⌊N * z i⌋) - N • z) i = (⌊N * z i⌋ : ℝ) - N * z i := rfl
      rw [h5, Real.norm_eq_abs, sq_abs]
      nlinarith
    have h6 : ‖N • z‖ ≤ N * M := by
      rw [norm_smul, Real.norm_of_nonneg hN.le]
      exact mul_le_mul_of_nonneg_left hz hN.le
    have h7 := norm_le_norm_add_norm_sub' (toE fun i => ⌊N * z i⌋) (N • z)
    linarith

private lemma NG01_shift (N : ℝ) (hN : N ≠ 0) (f : Z4 → ℝ) (ψ : E4 → ℝ) (i : Fin 4) (e : ℤ) :
    latticePairing N (fun x => f (x + Pi.single i e)) ψ
      = latticePairing N f (fun z => ψ (z - (e : ℝ) • NG01_step N i)) := by
  unfold latticePairing
  have h := integral_add_right_eq_self (μ := (volume : Measure E4))
    (fun w => embed N f w * ψ (w - (e : ℝ) • NG01_step N i)) ((e : ℝ) • NG01_step N i)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) h
  show f ((fun j => ⌊N * z j⌋) + Pi.single i e) * ψ z
    = f (fun j => ⌊N * (z + (e : ℝ) • NG01_step N i) j⌋)
      * ψ (z + (e : ℝ) • NG01_step N i - (e : ℝ) • NG01_step N i)
  rw [add_sub_cancel_right]
  congr 2
  funext j
  have h1 : N * (z + (e : ℝ) • NG01_step N i) j
      = N * z j + ((Pi.single i e : Z4) j : ℝ) := by
    have h2 : (z + (e : ℝ) • NG01_step N i) j
        = z j + (e : ℝ) * (N⁻¹ * (EuclideanSpace.single i (1 : ℝ) : E4) j) := rfl
    rw [h2, PiLp.single_apply]
    by_cases hj : j = i
    · subst hj
      simp only [ite_true, Pi.single_eq_same]
      field_simp
    · simp [hj]
  rw [h1, Int.floor_add_intCast, Pi.add_apply]

/-- Summation by parts: the pairing of `(P - I) f` with `ψ` is the pairing of `f` with
the discrete Laplacian of `ψ`. -/
private lemma NG01_parts {N : ℝ} (hN : N ≠ 0) (f : Z4 → ℝ) {ψ : E4 → ℝ}
    (hψ : IsTestFn Set.univ ψ) :
    latticePairing N (fun x => LatticeProb.walkOp f x - f x) ψ
      = latticePairing N f (Laplacian.laplacian ψ) / (8 * N ^ 2)
        + latticePairing N f (NG01_err N ψ) := by
  have hc := hψ.1.continuous
  have hs := hψ.2.1
  have hΔ := NG01_testFn_laplacian hψ
  have hint : ∀ g : Z4 → ℝ, Integrable fun z => embed N g z * ψ z :=
    fun g => NG01_integrable N g hc hs
  have hplus : ∀ i, Integrable fun z => embed N f z * ψ (z + NG01_step N i) := fun i =>
    NG01_integrable N f (hc.comp (continuous_id.add continuous_const))
      (hs.comp_homeomorph (Homeomorph.addRight (NG01_step N i)))
  have hminus : ∀ i, Integrable fun z => embed N f z * ψ (z - NG01_step N i) := fun i =>
    NG01_integrable N f (hc.comp (continuous_id.sub continuous_const))
      (hs.comp_homeomorph (Homeomorph.subRight (NG01_step N i)))
  have h0 := hint f
  have hL : Integrable fun z => embed N f z * Laplacian.laplacian ψ z :=
    NG01_integrable N f hΔ.1.continuous hΔ.2.1
  have hterm : ∀ i : Fin 4, Integrable fun z => embed N f z
      * (ψ (z + NG01_step N i) + ψ (z - NG01_step N i) - 2 * ψ z) := by
    intro i
    refine (((hplus i).add (hminus i)).sub (h0.const_mul 2)).congr
      (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hsum : Integrable fun z => ∑ i : Fin 4, embed N f z
      * (ψ (z + NG01_step N i) + ψ (z - NG01_step N i) - 2 * ψ z) :=
    integrable_finsetSum _ fun i _ => hterm i
  -- the left side
  have hA : latticePairing N (fun x => LatticeProb.walkOp f x - f x) ψ
      = (∫ z, ∑ i : Fin 4, embed N f z
          * (ψ (z + NG01_step N i) + ψ (z - NG01_step N i) - 2 * ψ z)) / 8 := by
    have e : ∀ z, embed N (fun x => LatticeProb.walkOp f x - f x) z * ψ z
        = (∑ i : Fin 4, (embed N (fun x => f (x + Pi.single i 1)) z * ψ z
          + embed N (fun x => f (x + Pi.single i (-1))) z * ψ z
          - 2 * (embed N f z * ψ z))) / 8 := by
      intro z
      have h1 : ∀ x : Z4, LatticeProb.walkOp f x - f x
          = (∑ i : Fin 4, (f (x + Pi.single i 1) + f (x + Pi.single i (-1)) - 2 * f x)) / 8 := by
        intro x
        unfold LatticeProb.walkOp LatticeProb.nbrSum
        have h2 : ∀ i : Fin 4, x - LatticeProb.unit i = x + Pi.single i (-1) := by
          intro i
          funext j
          by_cases hj : j = i
          · subst hj
            simp [LatticeProb.unit, sub_eq_add_neg]
          · simp [LatticeProb.unit, hj]
        have h3 : ∀ i : Fin 4, x + LatticeProb.unit i = x + Pi.single i 1 := fun i => rfl
        simp only [h2, h3, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      show (LatticeProb.walkOp f (fun i => ⌊N * z i⌋) - f (fun i => ⌊N * z i⌋)) * ψ z = _
      rw [h1, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      show _ = f ((fun i => ⌊N * z i⌋) + Pi.single i 1) * ψ z
        + f ((fun i => ⌊N * z i⌋) + Pi.single i (-1)) * ψ z
        - 2 * (f (fun i => ⌊N * z i⌋) * ψ z)
      ring
    have i1 : ∀ i : Fin 4, Integrable fun z =>
        embed N (fun x => f (x + Pi.single i 1)) z * ψ z := fun i => hint _
    have i2 : ∀ i : Fin 4, Integrable fun z =>
        embed N (fun x => f (x + Pi.single i (-1))) z * ψ z := fun i => hint _
    have key : ∀ i : Fin 4,
        ∫ z, (embed N (fun x => f (x + Pi.single i 1)) z * ψ z
          + embed N (fun x => f (x + Pi.single i (-1))) z * ψ z
          - 2 * (embed N f z * ψ z))
        = ∫ z, embed N f z
          * (ψ (z + NG01_step N i) + ψ (z - NG01_step N i) - 2 * ψ z) := by
      intro i
      have s1 : ∫ z, embed N (fun x => f (x + Pi.single i 1)) z * ψ z
          = ∫ z, embed N f z * ψ (z - NG01_step N i) := by
        have h := NG01_shift N hN f ψ i 1
        simp only [Int.cast_one, one_smul] at h
        exact h
      have s2 : ∫ z, embed N (fun x => f (x + Pi.single i (-1))) z * ψ z
          = ∫ z, embed N f z * ψ (z + NG01_step N i) := by
        have h := NG01_shift N hN f ψ i (-1)
        simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, sub_neg_eq_add] at h
        exact h
      have j1 : Integrable fun z => embed N (fun x => f (x + Pi.single i 1)) z * ψ z
          + embed N (fun x => f (x + Pi.single i (-1))) z * ψ z := (i1 i).add (i2 i)
      have j2 : Integrable fun z => embed N f z * ψ (z - NG01_step N i)
          + embed N f z * ψ (z + NG01_step N i) := (hminus i).add (hplus i)
      have e2 : (fun z => embed N f z
            * (ψ (z + NG01_step N i) + ψ (z - NG01_step N i) - 2 * ψ z))
          = fun z => (embed N f z * ψ (z - NG01_step N i)
              + embed N f z * ψ (z + NG01_step N i)) - 2 * (embed N f z * ψ z) := by
        funext z
        ring
      rw [e2, integral_sub j1 (h0.const_mul 2), integral_sub j2 (h0.const_mul 2),
        integral_add (i1 i) (i2 i), integral_add (hminus i) (hplus i), s1, s2]
    unfold latticePairing
    rw [integral_congr_ae (Eventually.of_forall e), integral_div, integral_finsetSum,
      integral_finsetSum _ fun i _ => hterm i]
    · rw [Finset.sum_congr rfl fun i _ => key i]
    · exact fun i _ => ((i1 i).add (i2 i)).sub (h0.const_mul 2)
  -- the right side
  have hE : latticePairing N f (NG01_err N ψ)
      = (∫ z, ∑ i : Fin 4, embed N f z
          * (ψ (z + NG01_step N i) + ψ (z - NG01_step N i) - 2 * ψ z)) / 8
        - latticePairing N f (Laplacian.laplacian ψ) / (8 * N ^ 2) := by
    have e : ∀ z, embed N f z * NG01_err N ψ z
        = (∑ i : Fin 4, embed N f z
            * (ψ (z + NG01_step N i) + ψ (z - NG01_step N i) - 2 * ψ z)) / 8
          - embed N f z * Laplacian.laplacian ψ z / (8 * N ^ 2) := by
      intro z
      unfold NG01_err
      rw [← Finset.mul_sum]
      ring
    unfold latticePairing
    rw [integral_congr_ae (Eventually.of_forall e),
      integral_sub (hsum.div_const 8) (hL.div_const _), integral_div, integral_div]
  rw [hA, hE]
  ring

/-! ### The cell masses -/

private lemma NG01_sum_abs {N : ℝ} {g : E4 → ℝ} (hg : Integrable g) (s : Finset Z4)
    (hs : ∀ z, g z ≠ 0 → (fun i => ⌊N * z i⌋) ∈ s) :
    ∑ x ∈ s, |Sandpile.Support.cellMass N g x| ≤ ∫ z, |g z| := by
  have h1 := Sandpile.Support.latticePairing_eq_sum (d := 4) N (fun _ => (1 : ℝ))
    (fun z => |g z|) hg.abs s (fun z hz => hs z fun h => hz (by rw [h, abs_zero]))
  have h2 : latticePairing N (fun _ : Z4 => (1 : ℝ)) (fun z => |g z|) = ∫ z, |g z| := by
    unfold latticePairing embed
    exact integral_congr_ae (Eventually.of_forall fun z => one_mul _)
  rw [h2] at h1
  rw [h1]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [one_mul]
  exact abs_integral_le_integral_abs

private lemma NG01_integrable_sq {ψ : E4 → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    Integrable fun z => ψ z ^ 2 := by
  refine (hc.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hs.isCompact fun z hz => ?_)
  simp [image_eq_zero_of_notMem_tsupport hz]

/-- `N^4 Σ_x (∫_{cell x} ψ)²` tends to `‖ψ‖²`. -/
private lemma NG01_variance {ψ : E4 → ℝ} (hψ : IsTestFn Set.univ ψ) :
    ∃ C : ℝ, ∀ N : ℝ, 0 < N → ∀ s : Finset Z4,
      (∀ z, ψ z ≠ 0 → (fun i => ⌊N * z i⌋) ∈ s) →
      |∑ x ∈ s, N ^ 4 * (Sandpile.Support.cellMass N ψ x) ^ 2 - ∫ z, ψ z ^ 2| ≤ C / N := by
  have hc := hψ.1.continuous
  have hs' := hψ.2.1
  have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq rfl
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := hψ.1.fderiv_right hle
  obtain ⟨K, hK⟩ := h1.continuous.bounded_above_of_compact_support (hs'.fderiv ℝ)
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0)
  have hlip : ∀ z w : E4, |ψ w - ψ z| ≤ K * ‖w - z‖ := fun z w => by
    rw [← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hψ.1.differentiable hne x) (fun x _ => hK x) (Set.mem_univ z) (Set.mem_univ w)
  have hint : Integrable ψ := hc.integrable_of_hasCompactSupport hs'
  refine ⟨2 * K * ∫ z, |ψ z|, fun N hN s hs => ?_⟩
  set f : Z4 → ℝ := fun x => N ^ 4 * Sandpile.Support.cellMass N ψ x with hf
  have h2 := Sandpile.Support.latticePairing_eq_sum (d := 4) N f ψ hint s hs
  have h3 : ∑ x ∈ s, N ^ 4 * (Sandpile.Support.cellMass N ψ x) ^ 2 = ∫ z, embed N f z * ψ z := by
    refine Eq.trans ?_ h2.symm
    exact Finset.sum_congr rfl fun x _ => by simp only [hf]; ring
  have h4 : ∀ z : E4, |embed N f z - ψ z| ≤ K * (2 / N) := by
    intro z
    set x : Z4 := fun i => ⌊N * z i⌋ with hx
    have hvol : volume (Sandpile.Support.cell 4 N x) = ENNReal.ofReal N⁻¹ ^ 4 :=
      Sandpile.Support.volume_cell 4 hN x
    have hfin : volume (Sandpile.Support.cell 4 N x) < ⊤ := by
      rw [hvol]
      exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
    have hreal : volume.real (Sandpile.Support.cell 4 N x) = (N⁻¹) ^ 4 := by
      rw [measureReal_def, hvol, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (inv_nonneg.2 hN.le)]
    have h5 : embed N f z - ψ z
        = N ^ 4 * ∫ w in Sandpile.Support.cell 4 N x, (ψ w - ψ z) := by
      change N ^ 4 * Sandpile.Support.cellMass N ψ x - ψ z = _
      rw [integral_sub hint.integrableOn (integrableOn_const hfin.ne), setIntegral_const, hreal,
        smul_eq_mul]
      unfold Sandpile.Support.cellMass
      field_simp
    have h6 : ∀ w ∈ Sandpile.Support.cell 4 N x, ‖ψ w - ψ z‖ ≤ K * (2 / N) := by
      intro w hw
      rw [Real.norm_eq_abs]
      refine (hlip z w).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => (N⁻¹) ^ 2) fun i _ => ?_).trans ?_
      swap
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        exact le_of_eq (by ring)
      have h7 : ⌊N * w i⌋ = ⌊N * z i⌋ := hw i
      have h8 : |N * w i - N * z i| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor h7
      rw [← mul_sub, abs_mul, abs_of_pos hN] at h8
      have h9 : |w i - z i| ≤ N⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hN]
        linarith
      have h10 : (w - z) i = w i - z i := rfl
      rw [h10, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h9 2
    have h11 := norm_setIntegral_le_of_norm_le_const (μ := volume) hfin h6
    rw [Real.norm_eq_abs, hreal] at h11
    rw [h5, abs_mul, abs_of_pos (pow_pos hN 4)]
    refine (mul_le_mul_of_nonneg_left h11 (pow_nonneg hN.le 4)).trans (le_of_eq ?_)
    field_simp
  have h12 : Integrable fun z => embed N f z * ψ z := NG01_integrable N f hc hs'
  have h13 : Integrable fun z => ψ z ^ 2 := by
    refine (NG01_integrable_sq hc hs').congr (Eventually.of_forall fun z => rfl)
  rw [h3, ← integral_sub h12 h13, ← Real.norm_eq_abs]
  have h14 : ‖∫ z, (embed N f z * ψ z - ψ z ^ 2)‖ ≤ ∫ z, K * (2 / N) * |ψ z| := by
    refine norm_integral_le_of_norm_le (hint.abs.const_mul _) (Eventually.of_forall fun z => ?_)
    rw [show embed N f z * ψ z - ψ z ^ 2 = (embed N f z - ψ z) * ψ z by ring, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h4 z) (abs_nonneg _)
  refine h14.trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

/-! ### Laws -/

/-- The law of a finite linear combination of an i.i.d. centred Gaussian field. -/
private lemma NG01_charFun {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Z4 → ℝ}
    (hZ : Measurable Z) {ν : ℝ}
    (hlaw : P.map Z = LatticeProb.iidLaw 4 (gaussianReal 0 (ν ^ 2).toNNReal))
    (s : Finset Z4) (c : Z4 → ℝ) (t : ℝ) :
    charFun (P.map fun ω => ∑ x ∈ s, c x * Z ω x) t
      = Complex.exp (-((∑ x ∈ s, c x ^ 2 * ν ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
  set γ : Measure ℝ := gaussianReal 0 (ν ^ 2).toNNReal with hγ
  have hm : Measurable fun z : Z4 → ℝ => ∑ x ∈ s, c x * z x :=
    Finset.measurable_sum s fun x _ => (measurable_pi_apply x).const_mul _
  have e : (P.map fun ω => ∑ x ∈ s, c x * Z ω x)
      = (Measure.infinitePi fun _ : Z4 => γ).map fun z => ∑ x ∈ s, c x * z x := by
    have h := (Measure.map_map (μ := P) hm hZ)
    rw [hlaw] at h
    unfold LatticeProb.iidLaw at h
    exact h.symm
  have hind : iIndepFun (fun (x : Z4) (z : Z4 → ℝ) => c x * z x)
      (Measure.infinitePi fun _ : Z4 => γ) :=
    iIndepFun_infinitePi (P := fun _ : Z4 => γ) (X := fun x (y : ℝ) => c x * y)
      fun x => measurable_id.const_mul (c x)
  have hmx : ∀ x : Z4, Measurable fun z : Z4 → ℝ => c x * z x :=
    fun x => (measurable_pi_apply x).const_mul _
  rw [e, hind.restrict _ |>.charFun_map_fun_finsetSum_eq_prod
    (fun x _ => (hmx x).aemeasurable), Finset.prod_apply]
  have h1 : ∀ x ∈ s, charFun ((Measure.infinitePi fun _ : Z4 => γ).map fun z => c x * z x) t
      = Complex.exp (-((c x ^ 2 * ν ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
    intro x _
    have h2 : ((Measure.infinitePi fun _ : Z4 => γ).map fun z => c x * z x)
        = γ.map (c x * ·) := by
      have h3 := Measure.map_map (μ := Measure.infinitePi fun _ : Z4 => γ)
        (measurable_const_mul (c x)) (measurable_pi_apply x)
      rw [(measurePreserving_eval_infinitePi (fun _ : Z4 => γ) x).map_eq] at h3
      exact h3.symm
    rw [h2, hγ, gaussianReal_map_const_mul, charFun_gaussianReal]
    congr 1
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg ν)]
    push_cast
    ring
  rw [Finset.prod_congr rfl h1, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]

/-- A limit in `L²` of variables whose characteristic functions are Gaussian is Gaussian. -/
lemma NG01_gaussian_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ} {Glim : Ω → ℝ} (hG : ∀ k, Measurable (G k))
    (hlim : AEStronglyMeasurable Glim P)
    (h : Tendsto (fun k => eLpNorm (fun ω => G k ω - Glim ω) 2 P) atTop (𝓝 0))
    {σ : ℕ → ℝ} {v : ℝ} (hv : 0 ≤ v) (hσ : Tendsto σ atTop (𝓝 v))
    (hchar : ∀ k t, charFun (P.map (G k)) t
      = Complex.exp (-((σ k : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) :
    P.map Glim = gaussianReal 0 v.toNNReal := by
  have hmeas : TendstoInMeasure P G atTop Glim :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have : IsProbabilityMeasure (P.map Glim) :=
    (Measure.isProbabilityMeasure_map_iff hlim.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hrep : ∀ (Y : Ω → ℝ), AEMeasurable Y P →
      charFun (P.map Y) t = ∫ ω, Complex.exp ((t : ℂ) * (Y ω : ℂ) * Complex.I) ∂P := by
    intro Y hY
    rw [charFun_apply_real, integral_map hY]
    exact (by fun_prop : Continuous fun x : ℝ =>
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable
  have h1 : Tendsto (fun k => charFun (P.map (G (ns k))) t) atTop
      (𝓝 (charFun (P.map Glim) t)) := by
    rw [hrep Glim hlim.aemeasurable]
    simp_rw [hrep _ (hG _).aemeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const 1) (fun k => Eventually.of_forall fun ω => ?_) ?_
    · exact ((by fun_prop : Continuous fun x : ℝ =>
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).comp_aestronglyMeasurable
          (hG (ns k)).aestronglyMeasurable)
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hae] with ω hω
      exact ((by fun_prop : Continuous fun x : ℝ =>
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).tendsto (Glim ω)).comp hω
  have h2 : Tendsto (fun k => charFun (P.map (G (ns k))) t) atTop
      (𝓝 (Complex.exp (-((v : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))) := by
    simp_rw [hchar]
    have h3 : Continuous fun x : ℝ => Complex.exp (-((x : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
      fun_prop
    exact (h3.tendsto v).comp (hσ.comp hns.tendsto_atTop)
  rw [tendsto_nhds_unique h1 h2, charFun_gaussianReal]
  congr 1
  push_cast
  rw [Real.coe_toNNReal _ hv]
  ring

/-- A bound in `L⁴` and convergence a.e. give convergence in `L²`. -/
private lemma NG01_L2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℕ → Ω → ℝ} {Blim : Ω → ℝ} (hB : ∀ k, AEStronglyMeasurable (B k) P) {M : ℝ≥0∞}
    (hM : M ≠ ∞) (h4 : ∀ k, eLpNorm (B k) 4 P ≤ M)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun k => B k ω) atTop (𝓝 (Blim ω))) :
    MemLp Blim 2 P ∧ Tendsto (fun k => eLpNorm (fun ω => B k ω - Blim ω) 2 P) atTop (𝓝 0) := by
  have h2 : ∀ k, eLpNorm (B k) 2 P ≤ M := fun k =>
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans (h4 k)
  have hlim : MemLp Blim 2 P := by
    refine lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm hB Blim
      (aestronglyMeasurable_of_tendsto_ae atTop hB hae) hae) ?_
    refine lt_of_le_of_lt ?_ hM.lt_top
    exact liminf_le_of_frequently_le' (Frequently.of_forall h2)
  refine ⟨hlim, ?_⟩
  refine tendsto_Lp_finite_of_tendsto_ae one_le_two ENNReal.ofNat_ne_top hB hlim ?_ hae
  have h0 : Tendsto (fun ε : ℝ≥0∞ => M * ε ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ≥0∞ => ε ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
      have h := (ENNReal.continuous_rpow_const (y := (1 / 4 : ℝ))).tendsto (0 : ℝ≥0∞)
      rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h
    have h := ENNReal.Tendsto.const_mul (a := M) h1 (Or.inr hM)
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    (fun ε => ?_)
  refine iSup_le fun k => iSup₂_le fun s hs => ?_
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P.restrict s) (p := 2) (q := 4)
    (f := B k) (by norm_num) (hB k).restrict
  refine h.trans (mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h4 k)) ?_)
  rw [Measure.restrict_apply_univ]
  have e : (1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal) = (1 / 4 : ℝ) := by norm_num
  rw [e]
  exact ENNReal.rpow_le_rpow hs (by norm_num)

private lemma NG01_eLpNorm_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {p : ℕ} (hp : p ≠ 0) (hY : MemLp Y p P) {C : ℝ}
    (hC : ∫ ω, |Y ω| ^ p ∂P ≤ C) :
    eLpNorm Y p P ≤ ENNReal.ofReal (C ^ ((p : ℝ)⁻¹)) := by
  rw [hY.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hp) (ENNReal.natCast_ne_top p)]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun ω => by positivity) ?_ (by positivity))
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))) hC
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs]

/-! ### NG01 -/

theorem NG01_latticeNoise_holds (h3 : S03_origin) (h5 : S05_decomp) (h6 : S06_scalebounds)
    (h8 : S08_variance) (h12 : S12_pinnedGrowthLattice) : NG01_latticeNoise := by
  have hstar : 0 < nuStar := by
    unfold nuStar
    positivity
  constructor
  · intro χ hχ N hN Ω _ P _ h Fl hin ν hν
    obtain ⟨hmZ, hZlaw⟩ := S15Scenery_law h3 h5 h6 h8 hχ hN hin hν
    have hc : 0 ≤ ν / nuStar := (div_pos hν hstar).le
    have hf : Measurable fun (ζ : Z4 → ℝ) (x : Z4) => 1 + 8 * ζ x :=
      measurable_pi_iff.2 fun x => ((measurable_pi_apply x).const_mul 8).const_add 1
    have hsc : Measurable (Sandpile.scenery 4) := by
      refine measurable_pi_iff.mpr fun x => ?_
      unfold Sandpile.scenery
      exact ((measurable_pi_apply x).sub_const 1).div_const _
    have hmY : Measurable fun ω x => 1 + 8 * latticeNoise χ N h Fl ν ω x := hf.comp hmZ
    have hsc' : ∀ ζ : Z4 → ℝ, Sandpile.scenery 4 (fun x => 1 + 8 * ζ x) = ζ := by
      intro ζ
      funext x
      unfold Sandpile.scenery
      push_cast
      ring
    refine ⟨hmY, ?_, fun ω j x => ?_⟩
    · have h1 : P.map (fun ω x => 1 + 8 * latticeNoise χ N h Fl ν ω x)
          = (LatticeProb.iidLaw 4 (gaussianReal 0 (ν ^ 2).toNNReal)).map
            (fun ζ x => 1 + 8 * ζ x) := by
        rw [← hZlaw, Measure.map_map hf hmZ]
        rfl
      have h2 : (massesLaw ν).map (Sandpile.scenery 4)
          = LatticeProb.iidLaw 4 (gaussianReal 0 (ν ^ 2).toNNReal) := by
        unfold massesLaw
        rw [Sandpile.map_scenery_centeredMassLaw 4 _ (by norm_num)]
      rw [h1, ← h2, Measure.map_map hf hsc]
      have h3' : (fun (ζ : Z4 → ℝ) (x : Z4) => 1 + 8 * ζ x) ∘ Sandpile.scenery 4 = id := by
        funext σ x
        show 1 + 8 * Sandpile.scenery 4 σ x = σ x
        unfold Sandpile.scenery
        push_cast
        ring
      rw [h3', Measure.map_id]
    · rw [Sandpile.odometer_eq_odometerOf, hsc']
      exact S15Scenery_odometerOf (YN χ N h Fl ω) hc j x
  · intro χ hχ Nk Ω _ P _ h Fl X F Xlim hcoup ν hν ψ hψ
    have hΔ := NG01_testFn_laplacian hψ
    have hc := hψ.1.continuous
    have hs' := hψ.2.1
    have hψint : Integrable ψ := hc.integrable_of_hasCompactSupport hs'
    have hN1 : ∀ k, 1 ≤ Nk k := hcoup.one_le
    have hN0 : ∀ k, 0 < Nk k := fun k => lt_of_lt_of_le one_pos (hN1 k)
    obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ tsupport ψ, ‖z‖ ≤ M := by
      obtain ⟨M, hM⟩ := hs'.isCompact.isBounded.exists_norm_le
      exact ⟨max M 0, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩
    have hcells := fun k => NG01_cells (hN0 k) (M := M + 1) (by linarith)
    choose s hsmem hsnorm using hcells
    have hsψ : ∀ k z, ψ z ≠ 0 → (fun i => ⌊Nk k * z i⌋) ∈ s k := fun k z hz =>
      hsmem k z (by linarith [hM z (subset_tsupport ψ hz)])
    have hsΔ : ∀ k z, Laplacian.laplacian ψ z ≠ 0 → (fun i => ⌊Nk k * z i⌋) ∈ s k := by
      intro k z hz
      have h1 : z ∈ tsupport ψ := by
        by_contra hcon
        refine hz ?_
        rw [NG01_laplacian_eq]
        have h2 : fderiv ℝ (fderiv ℝ ψ) z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hz2 =>
            hcon (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ hz2))
        simp [h2]
      exact hsmem k z (by linarith [hM z h1])
    -- the fields
    set Y : ℕ → Z4 → Ω → ℝ := fun k x ω => h k (Vsc χ (Nk k)) x ω + Fl k x ω with hY
    have hlat := fun k => hcoup.lattice k
    have hmh : ∀ k x, Measurable (h k (Vsc χ (Nk k)) x) := fun k x => (hlat k).measurable_h _ x
    have hmF : ∀ k x, Measurable (Fl k x) := fun k x => (hlat k).measurable_F x
    have hmY : ∀ k x, Measurable (Y k x) := fun k x => (hmh k x).add (hmF k x)
    have hpair : ∀ (k : ℕ) (f : Z4 → Ω → ℝ), (∀ x, Measurable (f x)) →
        ∀ g : E4 → ℝ, Integrable g → (∀ z, g z ≠ 0 → (fun i => ⌊Nk k * z i⌋) ∈ s k) →
        (fun ω => latticePairing (Nk k) (fun x => f x ω) g)
          = fun ω => ∑ x ∈ s k, f x ω * Sandpile.Support.cellMass (Nk k) g x := by
      intro k f _ g hg hgs
      funext ω
      exact Sandpile.Support.latticePairing_eq_sum (d := 4) (Nk k) (fun x => f x ω) g hg (s k) hgs
    have hΔint : Integrable (Laplacian.laplacian ψ) :=
      hΔ.1.continuous.integrable_of_hasCompactSupport hΔ.2.1
    -- the pinned part
    obtain ⟨Cp, hCp⟩ := h12 χ hχ
    have hgrow := fun k => hCp (Nk k) (hN1 k) Ω P (h k) (Fl k) (hlat k)
    choose CN hbound hmom using hgrow
    set ℓ : ℝ := Real.log (2 + (M + 3)) with hℓ
    have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
    have hFx : ∀ k, ∀ᵐ ω ∂P, ∀ x ∈ s k, |Fl k x ω| ≤ ℓ * |CN k ω| := by
      intro k
      filter_upwards [hbound k] with ω hω x hx
      have h1 : ‖toE x‖ / Nk k ≤ M + 3 := by
        rw [div_le_iff₀ (hN0 k)]
        have := hsnorm k x hx
        nlinarith [hN1 k]
      have h2 : 0 ≤ ‖toE x‖ / Nk k := div_nonneg (norm_nonneg _) (hN0 k).le
      have h3 : 0 ≤ Real.log (2 + ‖toE x‖ / Nk k) := Real.log_nonneg (by linarith)
      have h4 : Real.log (2 + ‖toE x‖ / Nk k) ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
      refine (hω x).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_abs_self _) h3).trans ?_
      rw [mul_comm ℓ]
      exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    set B : ℕ → Ω → ℝ := fun k ω =>
      latticePairing (Nk k) (fun x => Fl k x ω) (Laplacian.laplacian ψ) with hB
    set I : ℝ := ∫ z, |Laplacian.laplacian ψ z| with hI
    have hI0 : 0 ≤ I := integral_nonneg fun z => abs_nonneg _
    have hBm : ∀ k, AEStronglyMeasurable (B k) P := by
      intro k
      simp only [hB]
      rw [hpair k (Fl k) (hmF k) _ hΔint (hsΔ k)]
      exact (Finset.measurable_sum _ fun x _ => (hmF k x).mul_const _).aestronglyMeasurable
    have hB4 : ∀ k, eLpNorm (B k) 4 P
        ≤ ENNReal.ofReal (ℓ * I) * ENNReal.ofReal (Cp 4 ^ ((4 : ℝ)⁻¹)) := by
      intro k
      have h1 : ∀ᵐ ω ∂P, ‖B k ω‖ ≤ ℓ * I * ‖CN k ω‖ := by
        filter_upwards [hFx k] with ω hω
        have h2 := congrFun (hpair k (Fl k) (hmF k) _ hΔint (hsΔ k)) ω
        simp only [hB]
        rw [h2, Real.norm_eq_abs, Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun x => ℓ * |CN k ω|
          * |Sandpile.Support.cellMass (Nk k) (Laplacian.laplacian ψ) x|) fun x hx => ?_).trans ?_
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hω x hx) (abs_nonneg _)
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (NG01_sum_abs hΔint (s k) (hsΔ k))
          (mul_nonneg hℓ0 (abs_nonneg _))).trans (le_of_eq ?_)
        simp only [hI]
        ring
      have h5 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := B k) (g := CN k) (c := ℓ * I)
        (hBm k) h1 4
      refine h5.trans (mul_le_mul' le_rfl ?_)
      have h6 := hmom k 4 (by norm_num)
      exact_mod_cast NG01_eLpNorm_le (p := 4) (by norm_num) h6.1 h6.2
    set Blim : Ω → ℝ := fun ω => ∫ x, F x ω * Laplacian.laplacian ψ x with hBlim
    have hBae : ∀ᵐ ω ∂P, Tendsto (fun k => B k ω) atTop (𝓝 (Blim ω)) := by
      filter_upwards [hcoup.pinned] with ω hω
      exact Pairing_pinned Nk Fl F ω (hcoup.input.pinned.continuous ω) hω hΔ
    obtain ⟨hBmem, hBL2⟩ := NG01_L2 (M := ENNReal.ofReal (ℓ * I)
      * ENNReal.ofReal (Cp 4 ^ ((4 : ℝ)⁻¹)))
      hBm (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hB4 hBae
    -- the scale part
    set A : ℕ → Ω → ℝ := fun k ω =>
      latticePairing (Nk k) (fun x => h k (Vsc χ (Nk k)) x ω) (Laplacian.laplacian ψ) with hA
    have hXmem : MemLp (Xlim (Laplacian.laplacian ψ)) 2 P := (hcoup.scaleLimit _ hΔ).1
    have hXm : AEStronglyMeasurable (Xlim (Laplacian.laplacian ψ)) P :=
      aestronglyMeasurable_of_eLpNorm_ne_top (ne_of_lt hXmem)
    have hAL2 : Tendsto (fun k => eLpNorm (fun ω => A k ω - Xlim (Laplacian.laplacian ψ) ω) 2 P)
        atTop (𝓝 0) := hcoup.fine _ hΔ
    have hAm : ∀ k, AEStronglyMeasurable (A k) P := by
      intro k
      simp only [hA]
      rw [hpair k _ (hmh k) _ hΔint (hsΔ k)]
      exact (Finset.measurable_sum _ fun x _ => (hmh k x).mul_const _).aestronglyMeasurable
    -- the error of the discrete Laplacian
    obtain ⟨L, hL0, hL⟩ := NG01_err_bound hψ
    obtain ⟨_, hmono, hV0, _, _, _, CV, hCV⟩ := h8 χ hχ
    set W : ℝ := (volume (Metric.closedBall (0 : E4) (M + 1))).toReal with hW
    have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
    set c1 : ℝ := |cstar χ| + |CV| + 1 + ℓ * |Cp 2| ^ ((2 : ℝ)⁻¹) with hc1
    have hc10 : 0 ≤ c1 := by
      have : 0 ≤ ℓ * |Cp 2| ^ ((2 : ℝ)⁻¹) := mul_nonneg hℓ0 (Real.rpow_nonneg (abs_nonneg _) _)
      positivity
    have hYnorm : ∀ k, ∀ x ∈ s k, eLpNorm (Y k x) 2 P ≤ ENNReal.ofReal (Nk k + c1) := by
      intro k x hx
      have hN := hN1 k
      set N := Nk k with hNk
      have hn0 : 0 ≤ Vsc χ N := by
        have := hmono.monotoneOn (Set.self_mem_Ici) (Set.mem_Ici.mpr (hN0 k).le) (hN0 k).le
        rwa [hV0] at this
      have htau : tau χ 0 = 0 := by
        refine le_antisymm (csInf_le ⟨0, fun t ht => ht.1⟩ ⟨le_rfl, hV0.ge⟩) ?_
        exact le_csInf ⟨0, le_rfl, hV0.ge⟩ fun t ht => ht.1
      have hmem : MemLp (h k (Vsc χ N) x) 2 P :=
        ((hlat k).gaussian.hasGaussianLaw_eval (Sum.inl (Vsc χ N, x))).memLp_two
      have hsq : ∫ ω, |h k (Vsc χ N) x ω| ^ 2 ∂P = Vsc χ N := by
        have hv : Vsc χ N ∈ Set.Icc 0 (Vsc χ N) := ⟨hn0, le_rfl⟩
        have h1 := (hlat k).cov_h _ hv _ hv x x
        have h2 : ∫ ω, |h k (Vsc χ N) x ω| ^ 2 ∂P
            = ∫ ω, h k (Vsc χ N) x ω * h k (Vsc χ N) x ω ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω => by
            show |h k (Vsc χ N) x ω| ^ 2 = _
            rw [sq_abs, sq])
        rw [h2, h1]
        unfold covH Vsc
        rw [min_self, sub_self, sub_self, htau]
      have hV : Vsc χ N ≤ N + |cstar χ| + |CV| := by
        have h1 := (abs_le.1 (hCV N hN)).2
        have h2 : CV / N ^ 2 ≤ |CV| := by
          refine (div_le_div_of_nonneg_right (le_abs_self CV) (by positivity)).trans ?_
          exact div_le_self (abs_nonneg _) (one_le_pow₀ hN)
        have h3 := Real.log_le_self (hN0 k).le
        have h4 := le_abs_self (cstar χ)
        linarith
      have h1 : eLpNorm (h k (Vsc χ N) x) 2 P
          ≤ ENNReal.ofReal (N + |cstar χ| + |CV| + 1) := by
        have h2 := NG01_eLpNorm_le (p := 2) two_ne_zero hmem hsq.le
        refine (by exact_mod_cast h2 : eLpNorm (h k (Vsc χ N) x) 2 P
          ≤ ENNReal.ofReal (Vsc χ N ^ ((2 : ℝ)⁻¹))).trans (ENNReal.ofReal_le_ofReal ?_)
        have h3 : Vsc χ N ^ ((2 : ℝ)⁻¹) ≤ Vsc χ N + 1 := by
          rcases le_total (Vsc χ N) 1 with h4 | h4
          · exact (Real.rpow_le_one hn0 h4 (by norm_num)).trans (by linarith)
          · exact (Real.rpow_le_self_of_one_le h4 (by norm_num)).trans (by linarith)
        linarith
      have h2 : eLpNorm (Fl k x) 2 P ≤ ENNReal.ofReal (ℓ * |Cp 2| ^ ((2 : ℝ)⁻¹)) := by
        have h3 : ∀ᵐ ω ∂P, ‖Fl k x ω‖ ≤ ℓ * ‖CN k ω‖ := by
          filter_upwards [hFx k] with ω hω
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          exact hω x hx
        have h4 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := Fl k x) (g := CN k) (c := ℓ)
          (hmF k x).aestronglyMeasurable h3 2
        have h5 := hmom k 2 (by norm_num)
        have h6 := NG01_eLpNorm_le (p := 2) two_ne_zero h5.1 (h5.2.trans (le_abs_self _))
        refine h4.trans ?_
        rw [ENNReal.ofReal_mul hℓ0]
        exact mul_le_mul' le_rfl (by exact_mod_cast h6)
      refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
      refine (add_le_add h1 h2).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity)
        (mul_nonneg hℓ0 (Real.rpow_nonneg (abs_nonneg _) _))]
      congr 1
      simp only [hc1]
      ring
    set E : ℕ → Ω → ℝ := fun k ω =>
      Nk k ^ 2 / nuStar * latticePairing (Nk k) (fun x => Y k x ω) (NG01_err (Nk k) ψ) with hE
    have herr : ∀ k, Integrable (NG01_err (Nk k) ψ) ∧
        (∀ z, NG01_err (Nk k) ψ z ≠ 0 → ‖z‖ ≤ M + 1) ∧
        ∫ z, |NG01_err (Nk k) ψ z| ≤ L * ((Nk k)⁻¹) ^ 4 * W := by
      intro k
      have hcont : Continuous (NG01_err (Nk k) ψ) := by
        unfold NG01_err
        refine ((continuous_finsetSum _ fun i _ => ?_).div_const _).sub
          (hΔ.1.continuous.div_const _)
        exact ((hc.comp (continuous_id.add continuous_const)).add
          (hc.comp (continuous_id.sub continuous_const))).sub (continuous_const.mul hc)
      have hsupp : ∀ z, NG01_err (Nk k) ψ z ≠ 0 → ‖z‖ ≤ M + 1 := by
        intro z hz
        by_contra hcon
        rw [not_le] at hcon
        have hstep : ∀ i, ‖NG01_step (Nk k) i‖ ≤ 1 := fun i => by
          rw [NG01_norm_step (hN0 k)]
          exact inv_le_one_of_one_le₀ (hN1 k)
        have hzero : ∀ w : E4, M < ‖w‖ → ψ w = 0 := fun w hw =>
          image_eq_zero_of_notMem_tsupport fun h => (hM w h).not_gt hw
        have h1 : ∀ i, ψ (z + NG01_step (Nk k) i) = 0 := fun i => by
          refine hzero _ ?_
          have := norm_sub_norm_le z (-NG01_step (Nk k) i)
          rw [sub_neg_eq_add, norm_neg] at this
          linarith [hstep i]
        have h2 : ∀ i, ψ (z - NG01_step (Nk k) i) = 0 := fun i => by
          refine hzero _ ?_
          have := norm_sub_norm_le z (NG01_step (Nk k) i)
          linarith [hstep i]
        have h3 : ψ z = 0 := hzero z (by linarith)
        have h4 : Laplacian.laplacian ψ z = 0 := by
          by_contra h5
          have h6 : z ∈ tsupport ψ := by
            by_contra h7
            refine h5 ?_
            rw [NG01_laplacian_eq]
            have h8' : fderiv ℝ (fderiv ℝ ψ) z = 0 :=
              image_eq_zero_of_notMem_tsupport fun hz2 =>
                h7 (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ hz2))
            simp [h8']
          have := hM z h6
          linarith
        refine hz ?_
        unfold NG01_err
        simp [h1, h2, h3, h4]
      have hcs : HasCompactSupport (NG01_err (Nk k) ψ) :=
        HasCompactSupport.intro (isCompact_closedBall (0 : E4) (M + 1)) fun z hz => by
          by_contra h
          exact hz (mem_closedBall_zero_iff.2 (hsupp z h))
      refine ⟨hcont.integrable_of_hasCompactSupport hcs, hsupp, ?_⟩
      have h1 : ∫ z, |NG01_err (Nk k) ψ z|
          = ∫ z in Metric.closedBall (0 : E4) (M + 1), |NG01_err (Nk k) ψ z| := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
        by_contra h
        exact hz (mem_closedBall_zero_iff.2 (hsupp z fun h0 => h (by rw [h0, abs_zero])))
      rw [h1]
      have h2 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure E4))
        (s := Metric.closedBall (0 : E4) (M + 1)) (f := fun z => |NG01_err (Nk k) ψ z|)
        (C := L * ((Nk k)⁻¹) ^ 4) measure_closedBall_lt_top
        (fun z _ => by rw [Real.norm_eq_abs, abs_abs]; exact hL _ (hN0 k) z)
      exact (le_abs_self _).trans h2
    have hsE : ∀ k z, NG01_err (Nk k) ψ z ≠ 0 → (fun i => ⌊Nk k * z i⌋) ∈ s k :=
      fun k z hz => hsmem k z ((herr k).2.1 z hz)
    have hEeq : ∀ k, E k = ∑ x ∈ s k, (Nk k ^ 2 / nuStar
        * Sandpile.Support.cellMass (Nk k) (NG01_err (Nk k) ψ) x) • Y k x := by
      intro k
      funext ω
      have h1 := congrFun (hpair k (Y k) (hmY k) _ (herr k).1 (hsE k)) ω
      simp only [hE]
      rw [h1, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    have hEm : ∀ k, AEStronglyMeasurable (E k) P := by
      intro k
      rw [hEeq]
      exact Finset.aestronglyMeasurable_sum _ fun x _ =>
        (hmY k x).aestronglyMeasurable.const_smul _
    set c3 : ℝ := L * W * (1 + c1) / nuStar with hc3
    have hEnorm : ∀ k, eLpNorm (E k) 2 P ≤ ENNReal.ofReal (c3 / Nk k) := by
      intro k
      have hN := hN1 k
      have hNpos := hN0 k
      have h1 : eLpNorm (E k) 2 P ≤ ∑ x ∈ s k, ENNReal.ofReal (Nk k ^ 2 / nuStar
          * |Sandpile.Support.cellMass (Nk k) (NG01_err (Nk k) ψ) x| * (Nk k + c1)) := by
        rw [hEeq]
        refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
          (Finset.sum_le_sum fun x hx => ?_)
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ Nk k ^ 2 / nuStar),
          ENNReal.ofReal_mul (p := Nk k ^ 2 / nuStar * _) (by positivity)]
        exact mul_le_mul' le_rfl (hYnorm k x hx)
      refine h1.trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => by positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have h2 := (NG01_sum_abs (herr k).1 (s k) (hsE k)).trans (herr k).2.2
      have h3 : Nk k + c1 ≤ (1 + c1) * Nk k := by nlinarith
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 (by linarith)
        (by positivity)).trans (le_of_eq ?_)
      simp only [hc3]
      field_simp
    have hEL2 : Tendsto (fun k => eLpNorm (E k) 2 P) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => ENNReal.ofReal (c3 / Nk k)) atTop (𝓝 0) := by
        have h2 := ENNReal.tendsto_ofReal (Tendsto.div_atTop (tendsto_const_nhds (x := c3))
          hcoup.large)
        rwa [ENNReal.ofReal_zero] at h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun _ => zero_le) hEnorm
    -- assembly
    set G : ℕ → Ω → ℝ := fun k ω =>
      noisePairing ν (Nk k) (latticeNoise χ (Nk k) (h k) (Fl k) ν ω) ψ with hG
    have hGeq : ∀ k ω, G k ω = (A k ω + B k ω) / (8 * nuStar) + E k ω := by
      intro k ω
      have hNne : Nk k ≠ 0 := (hN0 k).ne'
      have h1 : latticePairing (Nk k) (latticeNoise χ (Nk k) (h k) (Fl k) ν ω) ψ
          = ν / nuStar * latticePairing (Nk k)
            (fun x => LatticeProb.walkOp (fun y => Y k y ω) x - Y k x ω) ψ := by
        unfold latticePairing
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show ν / nuStar * _ * ψ z = ν / nuStar * (_ * ψ z)
        rw [mul_assoc]
        rfl
      have h2 : latticePairing (Nk k) (fun y => Y k y ω) (Laplacian.laplacian ψ)
          = A k ω + B k ω := by
        have i1 := NG01_integrable (Nk k) (fun y => h k (Vsc χ (Nk k)) y ω) hΔ.1.continuous hΔ.2.1
        have i2 := NG01_integrable (Nk k) (fun y => Fl k y ω) hΔ.1.continuous hΔ.2.1
        simp only [hA, hB]
        unfold latticePairing
        rw [← integral_add i1 i2]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        exact add_mul _ _ _
      simp only [hG, hE]
      unfold noisePairing
      rw [h1, NG01_parts hNne (fun y => Y k y ω) hψ, h2]
      field_simp
    have hlimeq : ∀ ω, noiseLimit F Xlim ψ ω
        = (Xlim (Laplacian.laplacian ψ) ω + Blim ω) / (8 * nuStar) := fun ω => rfl
    have hmemlim : MemLp (noiseLimit F Xlim ψ) 2 P := by
      have h1 : MemLp (fun ω => (Xlim (Laplacian.laplacian ψ) ω + Blim ω) * (8 * nuStar)⁻¹) 2 P :=
        (hXmem.add hBmem).mul_const _
      exact h1
    have hlimm : AEStronglyMeasurable (noiseLimit F Xlim ψ) P :=
      aestronglyMeasurable_of_eLpNorm_ne_top (ne_of_lt hmemlim)
    have hGm : ∀ k, Measurable (G k) := by
      intro k
      have hmZ := (S15Scenery_law h3 h5 h6 h8 hχ (hN1 k) (hlat k) hν).1
      have e : G k = fun ω => Nk k ^ 2 / ν * ∑ x ∈ s k,
          latticeNoise χ (Nk k) (h k) (Fl k) ν ω x
            * Sandpile.Support.cellMass (Nk k) ψ x := by
        funext ω
        simp only [hG]
        unfold noisePairing
        rw [Sandpile.Support.latticePairing_eq_sum (d := 4) (Nk k) _ ψ hψint (s k) (hsψ k)]
      rw [e]
      exact (Finset.measurable_sum _ fun x _ =>
        ((measurable_pi_iff.1 hmZ) x).mul_const _).const_mul _
    have hconv : Tendsto (fun k => eLpNorm (fun ω => G k ω - noiseLimit F Xlim ψ ω) 2 P) atTop
        (𝓝 0) := by
      set cc : ℝ := (8 * nuStar)⁻¹ with hcc
      have hb : ∀ k, eLpNorm (fun ω => G k ω - noiseLimit F Xlim ψ ω) 2 P
          ≤ ‖cc‖ₑ * (eLpNorm (fun ω => A k ω - Xlim (Laplacian.laplacian ψ) ω) 2 P
              + eLpNorm (fun ω => B k ω - Blim ω) 2 P) + eLpNorm (E k) 2 P := by
        intro k
        have e : (fun ω => G k ω - noiseLimit F Xlim ψ ω)
            = cc • ((fun ω => A k ω - Xlim (Laplacian.laplacian ψ) ω)
                + fun ω => B k ω - Blim ω) + E k := by
          funext ω
          rw [hGeq, hlimeq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcc]
          ring
        rw [e]
        refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add ?_ le_rfl)
        rw [eLpNorm_const_smul]
        exact mul_le_mul' le_rfl (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      have h1 : Tendsto (fun k => ‖cc‖ₑ * (eLpNorm (fun ω => A k ω
            - Xlim (Laplacian.laplacian ψ) ω) 2 P + eLpNorm (fun ω => B k ω - Blim ω) 2 P)
          + eLpNorm (E k) 2 P) atTop (𝓝 0) := by
        have h2 := ENNReal.Tendsto.const_mul (a := ‖cc‖ₑ) (hAL2.add hBL2) (Or.inr enorm_ne_top)
        have h3 := h2.add hEL2
        simpa using h3
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun _ => zero_le) hb
    refine ⟨hmemlim, hconv, ?_⟩
    -- the variance
    obtain ⟨CQ, hCQ⟩ := NG01_variance hψ
    set σ : ℕ → ℝ := fun k =>
      ∑ x ∈ s k, Nk k ^ 4 * (Sandpile.Support.cellMass (Nk k) ψ x) ^ 2 with hσ
    have hσlim : Tendsto σ atTop (𝓝 (∫ z, ψ z ^ 2)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
        (Tendsto.div_atTop (tendsto_const_nhds (x := CQ)) hcoup.large)
      exact hCQ (Nk k) (hN0 k) (s k) (hsψ k)
    have hchar : ∀ k t, charFun (P.map (G k)) t
        = Complex.exp (-((σ k : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
      intro k t
      obtain ⟨hmZ, hZlaw⟩ := S15Scenery_law h3 h5 h6 h8 hχ (hN1 k) (hlat k) hν
      have e : G k = fun ω => ∑ x ∈ s k,
          (Nk k ^ 2 / ν * Sandpile.Support.cellMass (Nk k) ψ x)
            * latticeNoise χ (Nk k) (h k) (Fl k) ν ω x := by
        funext ω
        simp only [hG]
        unfold noisePairing
        rw [Sandpile.Support.latticePairing_eq_sum (d := 4) (Nk k) _ ψ hψint (s k) (hsψ k),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      have h1 := NG01_charFun (Z := fun ω => latticeNoise χ (Nk k) (h k) (Fl k) ν ω) hmZ hZlaw
        (s k) (fun x => Nk k ^ 2 / ν * Sandpile.Support.cellMass (Nk k) ψ x) t
      rw [e, h1]
      have h2 : ∑ x ∈ s k, (Nk k ^ 2 / ν * Sandpile.Support.cellMass (Nk k) ψ x) ^ 2 * ν ^ 2
          = σ k := by
        simp only [hσ]
        refine Finset.sum_congr rfl fun x _ => ?_
        field_simp
      rw [h2]
    exact NG01_gaussian_limit hGm hlimm hconv (integral_nonneg fun z => sq_nonneg _) hσlim hchar

end D4

#print axioms D4.NG01_latticeNoise_holds
