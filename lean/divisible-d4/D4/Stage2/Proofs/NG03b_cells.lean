/-
NG03b (l.1582-1584 of the text): under (eq:common) the left side of (eq:jointnoise) converges
in mean square to `𝒲(ψ)`, by cell approximation.  The left side is the white noise at the
function which is, on every cell, the average of `ψ`; its distance from `𝒲(ψ)` in `L²(P)` is
the distance of this function from `ψ` in `L²(ℝ⁴)`.
-/
import D4.Stage2.NonGauss
import D4.Stage2.Proofs.Shared.CellSet

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The cell of a point. -/
private lemma NG03b_cells_mem (N : ℝ) (x : Sandpile.Site 4) (z : E4) :
    z ∈ cellSet N x ↔ (fun i => ⌊N * z i⌋) = x :=
  funext_iff.symm

/-- Two points of one cell are within `2 / N`. -/
private lemma NG03b_cells_diam (N : ℝ) (hN : 0 < N) (x : Sandpile.Site 4) (z w : E4)
    (hz : z ∈ cellSet N x) (hw : w ∈ cellSet N x) : ‖w - z‖ ≤ 2 / N := by
  have hi : ∀ i, ‖(w - z) i‖ ^ 2 ≤ (1 / N) ^ 2 := by
    intro i
    have h1 := Int.floor_eq_iff.1 (hz i)
    have h2 := Int.floor_eq_iff.1 (hw i)
    have h3 : |N * w i - N * z i| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 : |w i - z i| ≤ 1 / N := by
      rw [← mul_sub, abs_mul, abs_of_pos hN] at h3
      rw [le_div_iff₀ hN, mul_comm]
      exact h3
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  have hs : ∑ i, ‖(w - z) i‖ ^ 2 ≤ (2 / N) ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun i _ => hi i) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [EuclideanSpace.norm_eq]
  exact le_trans (Real.sqrt_le_sqrt hs) (le_of_eq (Real.sqrt_sq (by positivity)))

/-- The second moment of a finite combination of white noise values. -/
private lemma NG03b_cells_moment {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Wn : (E4 → ℝ) → Ω → ℝ) (hW : IsWhiteNoise P Wn) {ι : Type} (s : Finset ι) (c : ι → ℝ)
    (g : ι → E4 → ℝ) (hg : ∀ i, MemLp (g i) 2 volume) (hL : ∀ i, MemLp (Wn (g i)) 2 P) :
    ∫ ω, (∑ i ∈ s, c i * Wn (g i) ω) ^ 2 ∂P = ∫ x, (∑ i ∈ s, c i * g i x) ^ 2 := by
  have hsq : ∀ a : ι → ℝ, (∑ i ∈ s, c i * a i) ^ 2
      = ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * (a i * a j) := by
    intro a
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∀ i j, Integrable (fun ω => (c i * c j) * (Wn (g i) ω * Wn (g j) ω)) P :=
    fun i j => ((hL i).integrable_mul (hL j)).const_mul _
  have h2 : ∀ i j, Integrable (fun x => (c i * c j) * (g i x * g j x)) volume :=
    fun i j => ((hg i).integrable_mul (hg j)).const_mul _
  calc ∫ ω, (∑ i ∈ s, c i * Wn (g i) ω) ^ 2 ∂P
      = ∫ ω, ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * (Wn (g i) ω * Wn (g j) ω) ∂P := by
        simp only [hsq]
    _ = ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * ∫ ω, Wn (g i) ω * Wn (g j) ω ∂P := by
        rw [integral_finsetSum s fun i _ => integrable_finsetSum s fun j _ => h1 i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum s fun j _ => h1 i j]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ = ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * ∫ x, g i x * g j x := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hW.covariance _ _ (hg i) (hg j)]
    _ = ∫ x, ∑ i ∈ s, ∑ j ∈ s, (c i * c j) * (g i x * g j x) := by
        rw [integral_finsetSum s fun i _ => integrable_finsetSum s fun j _ => h2 i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum s fun j _ => h2 i j]
        exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    _ = ∫ x, (∑ i ∈ s, c i * g i x) ^ 2 := by
        simp only [hsq]

theorem NG03b_cells_holds : NG03b_cells := by
  intro Ω _ P _ Wn hW ν hν ψ hψ
  have hψc : HasCompactSupport ψ := hψ.2.1
  have hψs : ContDiff ℝ (⊤ : ℕ∞) ψ := hψ.1
  have hψL : MemLp ψ 2 volume := hψs.continuous.memLp_of_hasCompactSupport hψc
  have hψi : Integrable ψ volume := hψs.continuous.integrable_of_hasCompactSupport hψc
  obtain ⟨L, hL⟩ := hψs.lipschitzWith_of_hasCompactSupport hψc (by simp)
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : E4)
  have hzero : ∀ z : E4, R < ‖z‖ → ψ z = 0 := by
    intro z hz
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hR h
    rw [mem_closedBall_zero_iff] at this
    linarith
  have hWL : ∀ g : E4 → ℝ, MemLp g 2 volume → MemLp (Wn g) 2 P := fun g hg =>
    (hW.gaussian.hasGaussianLaw_eval ⟨g, hg⟩).memLp_two
  -- for every `N ≥ 1` the pairing is a finite combination of white noise values
  have key : ∀ N : ℝ, 1 ≤ N →
      MemLp (fun ω => noisePairing ν N (commonNoise ν N Wn ω) ψ) 2 P ∧
      eLpNorm (fun ω => noisePairing ν N (commonNoise ν N Wn ω) ψ - Wn ψ ω) 2 P
        ≤ ENNReal.ofReal
          (((2 * L / N) ^ 2 * volume.real (Metric.closedBall (0 : E4) (R + 2))) ^ (2 : ℝ)⁻¹) := by
    intro N hN
    have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
    set M : ℤ := ⌈N * R⌉ + 1 with hM
    set S : Finset (Sandpile.Site 4) := Fintype.piFinset fun _ => Finset.Icc (-M) M with hS
    set f : Sandpile.Site 4 → E4 → ℝ := fun x => (cellSet N x).indicator 1 with hf
    set a : Sandpile.Site 4 → ℝ := fun x => N ^ 4 * ∫ z in cellSet N x, ψ z with ha
    have hfL : ∀ x, MemLp (f x) 2 volume := fun x =>
      memLp_indicator_const 2 (cellSet_volume N hN0 x).1 (1 : ℝ)
        (Or.inr (by rw [(cellSet_volume N hN0 x).2]; exact ENNReal.ofReal_ne_top))
    have hS_of : ∀ z : E4, ψ z ≠ 0 → (fun i => ⌊N * z i⌋) ∈ S := by
      intro z hz
      have hzR : ‖z‖ ≤ R := not_lt.1 fun h => hz (hzero z h)
      rw [hS, Fintype.mem_piFinset]
      intro i
      have hi : |z i| ≤ R := by
        rw [← Real.norm_eq_abs]
        exact le_trans (PiLp.norm_apply_le z i) hzR
      have h1 : |N * z i| ≤ N * R := by
        rw [abs_mul, abs_of_pos hN0]
        exact mul_le_mul_of_nonneg_left hi hN0.le
      have h2 := (abs_le.1 h1)
      have h3 : N * R ≤ (⌈N * R⌉ : ℝ) := Int.le_ceil _
      rw [Finset.mem_Icc]
      constructor
      · refine Int.le_floor.2 ?_
        rw [hM]
        push_cast
        linarith [h2.1]
      · refine Int.floor_le_iff.2 ?_
        rw [hM]
        push_cast
        linarith [h2.2]
    -- the sum of indicators at a point
    have hsum : ∀ (b : Sandpile.Site 4 → ℝ) (z : E4),
        ∑ x ∈ S, b x * f x z
          = if (fun i => ⌊N * z i⌋) ∈ S then b (fun i => ⌊N * z i⌋) else 0 := by
      intro b z
      have h1 : ∀ x, b x * f x z = if (fun i => ⌊N * z i⌋) = x then b x else 0 := by
        intro x
        by_cases h : (fun i => ⌊N * z i⌋) = x
        · rw [ite_eq_left h]
          have hz : z ∈ cellSet N x := (NG03b_cells_mem N x z).2 h
          simp [hf, hz]
        · rw [ite_eq_right h]
          have hz : z ∉ cellSet N x := fun hz => h ((NG03b_cells_mem N x z).1 hz)
          simp [hf, hz]
      simp only [h1, Finset.sum_ite_eq]
    have hpair : ∀ ω, noisePairing ν N (commonNoise ν N Wn ω) ψ
        = ∑ x ∈ S, a x * Wn (f x) ω := by
      intro ω
      have h1 : ∀ z : E4, embed N (commonNoise ν N Wn ω) z * ψ z
          = ∑ x ∈ S, (ν * N ^ 2 * Wn (f x) ω) * (cellSet N x).indicator ψ z := by
        intro z
        have h2 : ∀ x, (ν * N ^ 2 * Wn (f x) ω) * (cellSet N x).indicator ψ z
            = ((ν * N ^ 2 * Wn (f x) ω) * ψ z) * f x z := by
          intro x
          by_cases hz : z ∈ cellSet N x
          · simp [hf, hz]
          · simp [hf, hz]
        simp only [h2]
        rw [hsum (fun x => (ν * N ^ 2 * Wn (f x) ω) * ψ z) z]
        split_ifs with h
        · rfl
        · have : ψ z = 0 := by
            by_contra h0
            exact h (hS_of z h0)
          rw [this, mul_zero]
      unfold noisePairing latticePairing
      simp only [h1]
      rw [integral_finsetSum S fun x _ =>
        (hψi.indicator (cellSet_volume N hN0 x).1).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_const_mul, integral_indicator (cellSet_volume N hN0 x).1]
      simp only [ha]
      field_simp
    have hmem : MemLp (fun ω => noisePairing ν N (commonNoise ν N Wn ω) ψ) 2 P := by
      simp only [hpair]
      exact memLp_finsetSum S fun x _ => (hWL _ (hfL x)).const_mul (a x)
    refine ⟨hmem, ?_⟩
    have hmemD : MemLp (fun ω => noisePairing ν N (commonNoise ν N Wn ω) ψ - Wn ψ ω) 2 P :=
      hmem.sub (hWL ψ hψL)
    -- the second moment of the error is the distance of the cell averages from `ψ`
    have hmom : ∫ ω, (noisePairing ν N (commonNoise ν N Wn ω) ψ - Wn ψ ω) ^ 2 ∂P
        = ∫ z, (∑ x ∈ S, a x * f x z - ψ z) ^ 2 := by
      set g : Option (Sandpile.Site 4) → E4 → ℝ := fun o => o.elim ψ f with hg
      set c : Option (Sandpile.Site 4) → ℝ := fun o => o.elim (-1) a with hc
      have hgL : ∀ o, MemLp (g o) 2 volume := by
        intro o
        cases o with
        | none => exact hψL
        | some x => exact hfL x
      have h := NG03b_cells_moment P Wn hW (Finset.insertNone S) c g hgL fun o => hWL _ (hgL o)
      simp only [Finset.sum_insertNone, hg, hc, Option.elim_none, Option.elim_some] at h
      simp only [hpair]
      refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans
        (h.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)))
      · ring
      · ring
    have hclose : ∀ z : E4, (∑ x ∈ S, a x * f x z - ψ z) ^ 2
        ≤ (Metric.closedBall (0 : E4) (R + 2)).indicator (fun _ => (2 * L / N) ^ 2) z := by
      intro z
      set k : Sandpile.Site 4 := fun i => ⌊N * z i⌋ with hk
      have hzk : z ∈ cellSet N k := (NG03b_cells_mem N k z).2 rfl
      -- the average over the cell of `z`
      have havg : |a k - ψ z| ≤ 2 * L / N := by
        have hvol := (cellSet_volume N hN0 k).2
        have hfin : volume (cellSet N k) < ⊤ := hvol ▸ ENNReal.ofReal_lt_top
        have hreal : volume.real (cellSet N k) = N⁻¹ ^ 4 := by
          rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]
        have h1 : a k - ψ z = N ^ 4 * ∫ w in cellSet N k, (ψ w - ψ z) := by
          rw [integral_sub hψi.integrableOn (integrableOn_const hfin.ne), setIntegral_const,
            hreal, smul_eq_mul, mul_sub]
          have : N ^ 4 * (N⁻¹ ^ 4 * ψ z) = ψ z := by
            field_simp
          rw [this]
        have h2 : ‖∫ w in cellSet N k, (ψ w - ψ z)‖ ≤ (2 * L / N) * N⁻¹ ^ 4 := by
          rw [← hreal]
          refine norm_setIntegral_le_of_norm_le_const hfin fun w hw => ?_
          rw [← dist_eq_norm]
          refine le_trans (hL.dist_le_mul w z) ?_
          rw [dist_eq_norm]
          refine le_trans (mul_le_mul_of_nonneg_left
            (NG03b_cells_diam N hN0 k z w hzk hw) L.coe_nonneg) (le_of_eq (by ring))
        rw [h1, abs_mul, abs_of_pos (pow_pos hN0 4), ← Real.norm_eq_abs]
        refine le_trans (mul_le_mul_of_nonneg_left h2 (pow_pos hN0 4).le) (le_of_eq ?_)
        field_simp
      rw [hsum a z, ← hk]
      by_cases hball : z ∈ Metric.closedBall (0 : E4) (R + 2)
      · rw [Set.indicator_of_mem hball]
        refine sq_le_sq' ?_ ?_ <;>
        · split_ifs with h
          · have := abs_le.1 havg
            linarith [this.1, this.2]
          · have h0 : ψ z = 0 := by
              by_contra h0
              exact h (hS_of z h0)
            have : (0 : ℝ) ≤ 2 * L / N := by positivity
            rw [h0]
            linarith
      · rw [Set.indicator_of_notMem hball]
        rw [mem_closedBall_zero_iff, not_le] at hball
        have h2N : 2 / N ≤ 2 := by
          rw [div_le_iff₀ hN0]
          linarith
        have hR0 : ψ z = 0 := by
          refine hzero z ?_
          linarith
        have hak : a k = 0 := by
          have h1 : ∫ w in cellSet N k, ψ w = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => hzero w ?_
            have h3 := NG03b_cells_diam N hN0 k w z hw hzk
            have h4 := norm_le_norm_add_norm_sub' z w
            linarith
          simp only [ha, h1, mul_zero]
        rw [hak, hR0]
        simp
    have hint : ∫ z, (∑ x ∈ S, a x * f x z - ψ z) ^ 2
        ≤ (2 * L / N) ^ 2 * volume.real (Metric.closedBall (0 : E4) (R + 2)) := by
      have hb : Integrable ((Metric.closedBall (0 : E4) (R + 2)).indicator
          (fun _ => (2 * L / N) ^ 2)) volume :=
        (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
          measurableSet_closedBall
      refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) hb
        (Eventually.of_forall hclose)) (le_of_eq ?_)
      rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
    rw [hmemD.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    refine Real.rpow_le_rpow (integral_nonneg fun ω => by positivity) ?_ (by norm_num)
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact hmom.le.trans hint
  refine ⟨fun N hN => (key N hN).1, ?_⟩
  have hlim : Tendsto (fun N : ℝ => ENNReal.ofReal
      (((2 * L / N) ^ 2 * volume.real (Metric.closedBall (0 : E4) (R + 2))) ^ (2 : ℝ)⁻¹))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℝ => 2 * (L : ℝ) / N) atTop (𝓝 0) :=
      Tendsto.const_div_atTop tendsto_id _
    have h2 := ((h1.pow 2).mul_const
      (volume.real (Metric.closedBall (0 : E4) (R + 2)))).rpow_const
      (p := (2 : ℝ)⁻¹) (Or.inr (by norm_num))
    have h3 : (((0 : ℝ) ^ 2 * volume.real (Metric.closedBall (0 : E4) (R + 2))) ^ (2 : ℝ)⁻¹)
        = 0 := by
      rw [zero_pow two_ne_zero, zero_mul, Real.zero_rpow (by norm_num)]
    rw [h3] at h2
    simpa using ENNReal.tendsto_ofReal h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN using (key N hN).2

end D4

#print axioms D4.NG03b_cells_holds
