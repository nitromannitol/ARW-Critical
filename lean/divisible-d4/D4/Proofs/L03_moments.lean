-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
L03 (eq:moments, l.695-699 and l.754-758).  The lower bound for `S_j Y_N` uses
the stopping rule of L02, the upper bound the maximum of `h_n` on the walk; the
pinned field is controlled by eq:Flimit and the walk maximal bound.  The mean
odometer is read off eq:stopping and `E Y_N(0) = 0`.
-/
import D4.Pieces.Walk
import D4.Pieces.Scales
import LatticeProb.Walk.SimpleRandomWalkKernels.Markov
import Sandpile.Support.Iterate
import Sandpile.External.MaxDisplacementProved

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The walk -/

private theorem L03_moments_walk_prob (x : Z4) :
    IsProbabilityMeasure (Sandpile.walkLaw 4 x) := by
  show IsProbabilityMeasure (LatticeProb.siteWalkLaw 4 x)
  infer_instance

/-- Up to time `j` the walk stays in the box of radius `j`. -/
private theorem L03_moments_box (x : Z4) (j : ℕ) :
    ∀ᵐ X ∂(Sandpile.walkLaw 4 x), ∀ k ∈ Finset.range (j + 1), X k ∈ Sandpile.boxFinset x j := by
  classical
  have := L03_moments_walk_prob x
  rw [Finset.eventually_all]
  intro k hk
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  set φ : Z4 → ℝ := fun z => if z ∈ Sandpile.boxFinset x j then 0 else 1 with hφ
  have hφm : Measurable fun X : ℕ → Z4 => φ (X k) :=
    (measurable_of_countable φ).comp (measurable_pi_apply k)
  have hb : ∀ z, ‖φ z‖ ≤ 1 := fun z => by
    rw [hφ]
    dsimp only
    split <;> norm_num
  have h0 : ∫ X, φ (X k) ∂(Sandpile.walkLaw 4 x) = 0 := by
    show ∫ X, φ (X k) ∂(LatticeProb.siteWalkLaw 4 x) = 0
    rw [LatticeProb.integral_apply_eq_walkOp_iterate 4 k φ hb x]
    refine (Sandpile.avg_iterate k φ x).trans ?_
    refine (tsum_congr fun z => ?_).trans tsum_zero
    by_cases hz : Sandpile.heatKernel 4 k x z = 0
    · rw [hz, zero_mul]
    · have hmem : z ∈ Sandpile.boxFinset x j := by
        have h1 := Sandpile.heatKernel_support k x hz
        exact Sandpile.mem_boxFinset (le_trans h1 hk)
      rw [hφ]
      simp [hmem]
  have hφi : Integrable (fun X : ℕ → Z4 => φ (X k)) (Sandpile.walkLaw 4 x) :=
    Integrable.of_bound hφm.aestronglyMeasurable 1 (Eventually.of_forall fun X => hb _)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun X : ℕ → Z4 => by
    show 0 ≤ φ (X k)
    rw [hφ]
    dsimp only
    split <;> norm_num) hφi).1 h0
  filter_upwards [h1] with X hX
  by_contra hne
  have : φ (X k) = 1 := by
    rw [hφ]
    simp [hne]
  rw [this] at hX
  exact one_ne_zero hX

/-- The largest distance from the start up to time `j`. -/
private noncomputable def L03_moments_disp (x : Z4) (j : ℕ) (X : ℕ → Z4) : ℝ :=
  (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one fun i => ‖toE (X i) - toE x‖

private theorem L03_moments_norm_toE (y z : Z4) :
    Sandpile.External.latticeDist y z = ‖toE y - toE z‖ := by
  unfold Sandpile.External.latticeDist
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [toE, sq_abs]

/-- `(k + 2)^2 C e^{-c (k + 1)}` is summable. -/
private theorem L03_moments_summable (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ => ((k : ℝ) + 2) ^ 2 * (C * Real.exp (-c * ((k : ℝ) + 1))) := by
  have h := (summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul 2 hc)
  refine (h.mul_left (C * Real.exp c)).congr fun k => ?_
  have h1 : Real.exp (-c * ((k : ℝ) + 1)) = Real.exp c * Real.exp (-c * ((k : ℝ) + 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1]
  push_cast
  ring

/-- `E max |X_i - x|^2 ≤ K j`. -/
private theorem L03_moments_disp_sq : ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Z4) (j : ℕ), 1 ≤ j →
    ∫⁻ X, ENNReal.ofReal (L03_moments_disp x j X ^ 2) ∂(Sandpile.walkLaw 4 x)
      ≤ ENNReal.ofReal (K * j) := by
  obtain ⟨C, c, hC, hc, hmax⟩ := Sandpile.External.maxDisplacement 4 (by norm_num)
  set a : ℕ → ℝ := fun k => ((k : ℝ) + 2) ^ 2 * (C * Real.exp (-c * ((k : ℝ) + 1))) with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => by positivity
  have has : Summable a := L03_moments_summable C hc
  have htot : (0 : ℝ) ≤ ∑' k, a k := tsum_nonneg ha0
  refine ⟨1 + ∑' k, a k, by linarith, fun x j hj => ?_⟩
  have := L03_moments_walk_prob x
  set W := Sandpile.walkLaw 4 x with hW
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  set E : ℕ → Set (ℕ → Z4) := fun k =>
    {X | ∃ i ≤ j, Real.sqrt (((k : ℝ) + 1) * j) ≤ Sandpile.External.latticeDist (X i) x} with hE
  have hEm : ∀ k, MeasurableSet (E k) := by
    intro k
    have : E k = ⋃ i : ℕ, ⋃ _ : i ≤ j, (fun X : ℕ → Z4 => X i) ⁻¹'
        {z | Real.sqrt (((k : ℝ) + 1) * j) ≤ Sandpile.External.latticeDist z x} := by
      ext X
      simp [hE]
    rw [this]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      measurable_pi_apply i (Set.to_countable _).measurableSet
  have hpt : ∀ X, ENNReal.ofReal (L03_moments_disp x j X ^ 2)
      ≤ ENNReal.ofReal j *
        (1 + ∑' k : ℕ, (E k).indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 2)) X) := by
    intro X
    set D := L03_moments_disp x j X with hD
    have hD0 : 0 ≤ D := by
      rw [hD]
      exact (norm_nonneg _).trans
        (Finset.le_sup' (fun i => ‖toE (X i) - toE x‖) (Finset.mem_range.2 (Nat.succ_pos j)))
    by_cases hsmall : D ^ 2 ≤ (j : ℝ)
    · refine (ENNReal.ofReal_le_ofReal hsmall).trans ?_
      exact le_mul_of_one_le_right' le_self_add
    · set k : ℕ := ⌊D ^ 2 / j⌋₊ - 1 with hk
      have h1 : 1 ≤ D ^ 2 / j := by
        rw [one_le_div hj0]
        exact (not_le.1 hsmall).le
      have hfl : 1 ≤ ⌊D ^ 2 / j⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      have hk1 : (k : ℝ) + 1 = (⌊D ^ 2 / j⌋₊ : ℝ) := by
        have : k + 1 = ⌊D ^ 2 / j⌋₊ := by omega
        exact_mod_cast this
      have hlow : ((k : ℝ) + 1) * j ≤ D ^ 2 := by
        rw [hk1, ← le_div_iff₀ hj0]
        exact Nat.floor_le (le_trans zero_le_one h1)
      have hup : D ^ 2 ≤ (j : ℝ) * ((k : ℝ) + 2) := by
        have := Nat.lt_floor_add_one (D ^ 2 / j)
        rw [← hk1, div_lt_iff₀ hj0] at this
        nlinarith
      have hmem : X ∈ E k := by
        obtain ⟨i, hi, hmax'⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := j))
          (fun i => ‖toE (X i) - toE x‖)
        refine ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), ?_⟩
        rw [L03_moments_norm_toE]
        have hDi : D = ‖toE (X i) - toE x‖ := hmax'
        rw [← hDi]
        exact (Real.sqrt_le_left hD0).2 hlow
      refine (ENNReal.ofReal_le_ofReal hup).trans ?_
      rw [ENNReal.ofReal_mul hj0.le]
      refine mul_le_mul_right ?_ _
      refine le_trans ?_ le_add_self
      refine le_trans ?_ (ENNReal.le_tsum k)
      rw [Set.indicator_of_mem hmem]
  have hprob : ∀ k : ℕ, W (E k) ≤ ENNReal.ofReal (C * Real.exp (-c * ((k : ℝ) + 1))) := by
    intro k
    have hR : 1 ≤ Real.sqrt (((k : ℝ) + 1) * j) := by
      rw [Real.one_le_sqrt]
      have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have h := hmax j _ hj hR x
    refine h.trans (le_of_eq ?_)
    rw [Real.sq_sqrt (by positivity)]
    congr 3
    field_simp
  refine (lintegral_mono hpt).trans ?_
  have hmeas : ∀ k : ℕ, Measurable
      ((E k).indicator fun _ : ℕ → Z4 => ENNReal.ofReal ((k : ℝ) + 2)) :=
    fun k => measurable_const.indicator (hEm k)
  have hsm : Measurable fun X : ℕ → Z4 =>
      1 + ∑' k : ℕ, (E k).indicator (fun _ => ENNReal.ofReal ((k : ℝ) + 2)) X :=
    measurable_const.add (Measurable.tsum hmeas)
  rw [lintegral_const_mul _ hsm,
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun k => (hmeas k).aemeasurable, mul_comm (1 + ∑' k, a k),
    ENNReal.ofReal_mul hj0.le]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.ofReal_add zero_le_one (tsum_nonneg ha0), ENNReal.ofReal_one,
    ENNReal.ofReal_tsum_of_nonneg ha0 has]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
  rw [lintegral_indicator_const (hEm k)]
  refine (mul_le_mul_right (hprob k) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- `E M^2` is bounded if `P(M > B) ≤ C e^{-c B}` for `B ≥ 1`; here `M` is the
largest excess of a family. -/
private theorem L03_moments_tail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (M : α → ℝ) (E : ℕ → Set α) (hE : ∀ k, MeasurableSet (E k))
    (hM0 : ∀ p, 0 ≤ M p) (hME : ∀ (k : ℕ) p, (k : ℝ) + 1 < M p → p ∈ E k)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hμ : ∀ k : ℕ, μ (E k) ≤ ENNReal.ofReal (C * Real.exp (-c * ((k : ℝ) + 1)))) :
    ∫⁻ p, ENNReal.ofReal (M p ^ 2) ∂μ
      ≤ ENNReal.ofReal (1 + ∑' k : ℕ, ((k : ℝ) + 2) ^ 2 *
        (C * Real.exp (-c * ((k : ℝ) + 1)))) := by
  set a : ℕ → ℝ := fun k => ((k : ℝ) + 2) ^ 2 * (C * Real.exp (-c * ((k : ℝ) + 1))) with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k =>
    mul_nonneg (sq_nonneg _) (mul_nonneg hC (Real.exp_nonneg _))
  have has : Summable a := L03_moments_summable C hc
  have hpt : ∀ p, ENNReal.ofReal (M p ^ 2)
      ≤ 1 + ∑' k : ℕ, (E k).indicator (fun _ => ENNReal.ofReal (((k : ℝ) + 2) ^ 2)) p := by
    intro p
    by_cases hsmall : M p ≤ 1
    · have h1 : M p ^ 2 ≤ 1 := by nlinarith [hM0 p]
      refine le_trans ?_ le_self_add
      exact (ENNReal.ofReal_le_ofReal h1).trans_eq ENNReal.ofReal_one
    · rw [not_le] at hsmall
      have hc2 : 2 ≤ ⌈M p⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hsmall)
      set k : ℕ := ⌈M p⌉₊ - 2 with hk
      have hk2 : (k : ℝ) + 2 = (⌈M p⌉₊ : ℝ) := by
        have : k + 2 = ⌈M p⌉₊ := by omega
        exact_mod_cast this
      have hlow : (k : ℝ) + 1 < M p := by
        have := Nat.ceil_lt_add_one (hM0 p)
        linarith
      have hup : M p ≤ (k : ℝ) + 2 := by
        rw [hk2]
        exact Nat.le_ceil _
      refine le_trans ?_ le_add_self
      refine le_trans ?_ (ENNReal.le_tsum k)
      rw [Set.indicator_of_mem (hME k p hlow)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hM0 p) hup 2)
  have hmeas : ∀ k : ℕ, Measurable
      ((E k).indicator fun _ : α => ENNReal.ofReal (((k : ℝ) + 2) ^ 2)) :=
    fun k => measurable_const.indicator (hE k)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun k => (hmeas k).aemeasurable,
    ENNReal.ofReal_add zero_le_one (tsum_nonneg ha0), ENNReal.ofReal_one,
    ENNReal.ofReal_tsum_of_nonneg ha0 has]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
  rw [lintegral_indicator_const (hE k)]
  refine (mul_le_mul_right (hμ k) _).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]

/-! ### One environment -/

/-- `|S_j Y - m| ≤ E_x[a + M + G]`, where `Y = H + F`, `a` is the deficit of `H`
at a stopping rule, `M` the excess of `H` and `G` the size of `F` on the walk. -/
private theorem L03_moments_env (H F : Z4 → ℝ) (m : ℝ) (j : ℕ) (x : Z4)
    (σ : (ℕ → Z4) → ℕ) (hσ : Sandpile.IsWalkStopping σ) (hσj : ∀ X, σ X ≤ j)
    (a M G : (ℕ → Z4) → ℝ)
    (ha : ∀ X, a X = max (m - H (X (σ X))) 0)
    (hM : ∀ X, M X = (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one
      fun i => max (H (X i) - m) 0)
    (hG : ∀ X, G X = (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one
      fun i => |F (X i)|) :
    (Sval (fun z => H z + F z) j x - m) ^ 2
      ≤ 3 * ∫ X, (a X ^ 2 + M X ^ 2 + G X ^ 2) ∂(Sandpile.walkLaw 4 x) ∧
    Integrable (fun X => a X ^ 2) (Sandpile.walkLaw 4 x) ∧
    Integrable (fun X => M X ^ 2) (Sandpile.walkLaw 4 x) ∧
    Integrable (fun X => G X ^ 2) (Sandpile.walkLaw 4 x) := by
  classical
  have := L03_moments_walk_prob x
  set W := Sandpile.walkLaw 4 x with hW
  set S := Sandpile.boxFinset x j with hS
  have hbox := L03_moments_box x j
  rw [← hW, ← hS] at hbox
  -- measurability
  have hev : ∀ (Φ : Z4 → ℝ) (i : ℕ), Measurable fun X : ℕ → Z4 => Φ (X i) := fun Φ i =>
    (measurable_of_countable Φ).comp (measurable_pi_apply i)
  have hat : ∀ (Φ : Z4 → ℝ) (τ : (ℕ → Z4) → ℕ), Sandpile.IsWalkStopping τ → (∀ X, τ X ≤ j) →
      Measurable fun X : ℕ → Z4 => Φ (X (τ X)) := by
    intro Φ τ hτ hτj
    have hτm : Measurable τ := LatticeProb.measurable_isWalkStopping hτ hτj
    have h2 : Measurable fun p : ℕ × (ℕ → Z4) => Φ (p.2 p.1) :=
      measurable_from_prod_countable_right fun i => hev Φ i
    exact h2.comp (hτm.prodMk measurable_id)
  have ham : Measurable a := by
    rw [funext ha]
    exact (measurable_const.sub (hat H σ hσ hσj)).max measurable_const
  have hMm : Measurable M := by
    have : M = (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one
        (fun i (X : ℕ → Z4) => max (H (X i) - m) 0) := by
      funext X
      rw [hM, Finset.sup'_apply]
    rw [this]
    exact Finset.measurable_sup' _ fun i _ => ((hev H i).sub measurable_const).max measurable_const
  have hGm : Measurable G := by
    have : G = (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one
        (fun i (X : ℕ → Z4) => |F (X i)|) := by
      funext X
      rw [hG, Finset.sup'_apply]
    rw [this]
    exact Finset.measurable_sup' _ fun i _ => (hev (fun z => |F z|) i)
  -- bounds on the box
  set KH : ℝ := ∑ z ∈ S, |H z| with hKH
  set KF : ℝ := ∑ z ∈ S, |F z| with hKF
  have hKH0 : 0 ≤ KH := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKF0 : 0 ≤ KF := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hHb : ∀ z ∈ S, |H z| ≤ KH := fun z hz =>
    Finset.single_le_sum (f := fun z => |H z|) (fun _ _ => abs_nonneg _) hz
  have hFb : ∀ z ∈ S, |F z| ≤ KF := fun z hz =>
    Finset.single_le_sum (f := fun z => |F z|) (fun _ _ => abs_nonneg _) hz
  have hmemτ : ∀ X : ℕ → Z4, (∀ k ∈ Finset.range (j + 1), X k ∈ S) → ∀ t ≤ j, X t ∈ S :=
    fun X hX t ht => hX t (Finset.mem_range.2 (Nat.lt_succ_of_le ht))
  have ha0 : ∀ X, 0 ≤ a X := fun X => by
    rw [ha]
    exact le_max_right _ _
  have hM0 : ∀ X, 0 ≤ M X := fun X => by
    rw [hM]
    exact (le_max_right (H (X 0) - m) 0).trans (Finset.le_sup' (fun i => max (H (X i) - m) 0)
      (Finset.mem_range.2 (Nat.succ_pos j)))
  have hG0 : ∀ X, 0 ≤ G X := fun X => by
    rw [hG]
    exact (abs_nonneg (F (X 0))).trans (Finset.le_sup' (fun i => |F (X i)|)
      (Finset.mem_range.2 (Nat.succ_pos j)))
  have haB : ∀ᵐ X ∂W, a X ≤ |m| + KH := by
    filter_upwards [hbox] with X hX
    rw [ha]
    refine max_le ?_ (add_nonneg (abs_nonneg _) hKH0)
    have h1 := hHb _ (hmemτ X hX _ (hσj X))
    linarith [neg_abs_le (H (X (σ X))), le_abs_self m]
  have hMB : ∀ᵐ X ∂W, M X ≤ |m| + KH := by
    filter_upwards [hbox] with X hX
    rw [hM]
    refine Finset.sup'_le _ _ fun i hi => max_le ?_ (add_nonneg (abs_nonneg _) hKH0)
    have h1 := hHb _ (hX i hi)
    linarith [le_abs_self (H (X i)), neg_abs_le m]
  have hGB : ∀ᵐ X ∂W, G X ≤ KF := by
    filter_upwards [hbox] with X hX
    rw [hG]
    exact Finset.sup'_le _ _ fun i hi => hFb _ (hX i hi)
  have hsqi : ∀ (f : (ℕ → Z4) → ℝ) (B : ℝ), Measurable f → (∀ X, 0 ≤ f X) →
      (∀ᵐ X ∂W, f X ≤ B) → Integrable (fun X => f X ^ 2) W := by
    intro f B hf hf0 hfB
    refine Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (B ^ 2) ?_
    filter_upwards [hfB] with X hX
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hf0 X) hX 2
  have hai := hsqi a _ ham ha0 haB
  have hMi := hsqi M _ hMm hM0 hMB
  have hGi := hsqi G _ hGm hG0 hGB
  refine ⟨?_, hai, hMi, hGi⟩
  set T : (ℕ → Z4) → ℝ := fun X => a X + M X + G X with hT
  have hTm : Measurable T := (ham.add hMm).add hGm
  have hT0 : ∀ X, 0 ≤ T X := fun X => add_nonneg (add_nonneg (ha0 X) (hM0 X)) (hG0 X)
  have hTB : ∀ᵐ X ∂W, ‖T X‖ ≤ (|m| + KH) + (|m| + KH) + KF := by
    filter_upwards [haB, hMB, hGB] with X h1 h2 h3
    rw [Real.norm_of_nonneg (hT0 X)]
    exact add_le_add (add_le_add h1 h2) h3
  have hTi : Integrable T W := Integrable.of_bound hTm.aestronglyMeasurable _ hTB
  -- the value at a stopping time
  have hYi : ∀ (τ : (ℕ → Z4) → ℕ), Sandpile.IsWalkStopping τ → (∀ X, τ X ≤ j) →
      Integrable (fun X => H (X (τ X)) + F (X (τ X))) W := by
    intro τ hτ hτj
    refine Integrable.of_bound ((hat H τ hτ hτj).add (hat F τ hτ hτj)).aestronglyMeasurable
      (KH + KF) ?_
    filter_upwards [hbox] with X hX
    have h1 := hmemτ X hX _ (hτj X)
    exact (norm_add_le _ _).trans (add_le_add (hHb _ h1) (hFb _ h1))
  have hupper : ∀ (τ : (ℕ → Z4) → ℕ), Sandpile.IsWalkStopping τ → (∀ X, τ X ≤ j) →
      ∫ X, (H (X (τ X)) + F (X (τ X))) ∂W ≤ m + ∫ X, T X ∂W := by
    intro τ hτ hτj
    have h1 : ∫ X, (H (X (τ X)) + F (X (τ X))) ∂W ≤ ∫ X, (m + T X) ∂W := by
      refine integral_mono (hYi τ hτ hτj) ((integrable_const m).add hTi) fun X => ?_
      have hi : τ X ∈ Finset.range (j + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (hτj X))
      have h2 : H (X (τ X)) - m ≤ M X := by
        rw [hM]
        exact (le_max_left _ _).trans (Finset.le_sup' (fun i => max (H (X i) - m) 0) hi)
      have h3 : |F (X (τ X))| ≤ G X := by
        rw [hG]
        exact Finset.le_sup' (fun i => |F (X i)|) hi
      show H (X (τ X)) + F (X (τ X)) ≤ m + (a X + M X + G X)
      linarith [ha0 X, le_abs_self (F (X (τ X)))]
    rw [integral_add (integrable_const m) hTi, integral_const, probReal_univ, one_smul] at h1
    exact h1
  have hlower : m - ∫ X, T X ∂W ≤ ∫ X, (H (X (σ X)) + F (X (σ X))) ∂W := by
    have h1 : ∫ X, (m - T X) ∂W ≤ ∫ X, (H (X (σ X)) + F (X (σ X))) ∂W := by
      refine integral_mono ((integrable_const m).sub hTi) (hYi σ hσ hσj) fun X => ?_
      have hi : σ X ∈ Finset.range (j + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (hσj X))
      have h2 : m - H (X (σ X)) ≤ a X := by
        rw [ha]
        exact le_max_left _ _
      have h3 : |F (X (σ X))| ≤ G X := by
        rw [hG]
        exact Finset.le_sup' (fun i => |F (X i)|) hi
      show m - (a X + M X + G X) ≤ H (X (σ X)) + F (X (σ X))
      linarith [hM0 X, neg_abs_le (F (X (σ X)))]
    rw [integral_sub (integrable_const m) hTi, integral_const, probReal_univ, one_smul] at h1
    exact h1
  have habs : |Sval (fun z => H z + F z) j x - m| ≤ ∫ X, T X ∂W := by
    unfold Sval Sandpile.stoppingSup
    set V : Set ℝ := {v : ℝ | ∃ τ : (ℕ → Z4) → ℕ, Sandpile.IsWalkStopping τ ∧ (∀ X, τ X ≤ j) ∧
      v = ∫ X, (fun (k : ℕ) (X : ℕ → Z4) => (fun z => H z + F z) (X k)) (τ X) X
        ∂(Sandpile.walkLaw 4 x)} with hV
    have hbdd : ∀ v ∈ V, v ≤ m + ∫ X, T X ∂W := by
      rintro v ⟨τ, hτ, hτj, rfl⟩
      exact hupper τ hτ hτj
    have hmem : ∫ X, (H (X (σ X)) + F (X (σ X))) ∂W ∈ V := ⟨σ, hσ, hσj, rfl⟩
    have h1 : sSup V ≤ m + ∫ X, T X ∂W := csSup_le ⟨_, hmem⟩ hbdd
    have h2 : m - ∫ X, T X ∂W ≤ sSup V := hlower.trans (le_csSup ⟨_, hbdd⟩ hmem)
    rw [abs_le]
    constructor <;> linarith
  have hTsq : Integrable (fun X => T X ^ 2) W := by
    refine Integrable.of_bound (hTm.pow_const 2).aestronglyMeasurable
      (((|m| + KH) + (|m| + KH) + KF) ^ 2) ?_
    filter_upwards [hTB] with X hX
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hX 2
  have hjen : (∫ X, T X ∂W) ^ 2 ≤ ∫ X, T X ^ 2 ∂W := by
    have h1 : MemLp T 2 W := (memLp_two_iff_integrable_sq hTm.aestronglyMeasurable).2 hTsq
    have h2 := variance_eq_sub h1
    have h3 := variance_nonneg T W
    simp only [Pi.pow_apply] at h2
    linarith
  have h3 : ∫ X, T X ^ 2 ∂W ≤ 3 * ∫ X, (a X ^ 2 + M X ^ 2 + G X ^ 2) ∂W := by
    rw [← integral_const_mul]
    refine integral_mono hTsq (((hai.add hMi).add hGi).const_mul 3) fun X => ?_
    show (a X + M X + G X) ^ 2 ≤ 3 * (a X ^ 2 + M X ^ 2 + G X ^ 2)
    nlinarith [sq_nonneg (a X - M X), sq_nonneg (a X - G X), sq_nonneg (M X - G X)]
  calc (Sval (fun z => H z + F z) j x - m) ^ 2
      = |Sval (fun z => H z + F z) j x - m| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ X, T X ∂W) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ _ := hjen.trans h3

/-! ### The moments -/

theorem L03_moments_holds (h2 : L02_rule) (h7 : W07_walkmax) (h9 : S09_latticeInput)
    (h12 : S12_pinnedGrowthLattice) (h15 : S15_representation) : L03_moments := by
  intro χ hχ T C0 hT hC0
  obtain ⟨Ca, hCa⟩ := h2 χ hχ T hT
  obtain ⟨C7, c7, hc7, h7'⟩ := h7 χ hχ T hT
  obtain ⟨Cp, hCp⟩ := h12 χ hχ
  obtain ⟨Kd, hKd0, hKd⟩ := L03_moments_disp_sq
  set Ca' : ℝ := max Ca 0 with hCa'
  set C7' : ℝ := max C7 0 with hC7'
  set CM : ℝ := 1 + ∑' k : ℕ, ((k : ℝ) + 2) ^ 2 * (C7' * Real.exp (-c7 * ((k : ℝ) + 1)))
    with hCM
  set L : ℝ := Real.log (2 + C0) with hL
  set CG : ℝ := 2 * (L ^ 2 + Kd * T) with hCG
  set Cp' : ℝ := max (Cp 2) 0 with hCp'
  set K : ℝ := 3 * (Ca' + CM + Cp' * CG) with hK
  have hCa0 : 0 ≤ Ca' := le_max_right _ _
  have hC70 : 0 ≤ C7' := le_max_right _ _
  have hCp0 : 0 ≤ Cp' := le_max_right _ _
  have hCM0 : 0 ≤ CM := by
    have : 0 ≤ ∑' k : ℕ, ((k : ℝ) + 2) ^ 2 * (C7' * Real.exp (-c7 * ((k : ℝ) + 1))) :=
      tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (mul_nonneg hC70 (Real.exp_nonneg _))
    linarith
  have hCG0 : 0 ≤ CG := by
    have : 0 ≤ Kd * T := mul_nonneg hKd0 hT.le
    positivity
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Cp' * CG := mul_nonneg hCp0 hCG0
    positivity
  refine ⟨K + 1, ?_⟩
  have hbig : ∀ᶠ N : ℝ in atTop, 1 ≤ T * N ^ 2 :=
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hT).eventually_ge_atTop 1
  filter_upwards [hCa, h7', hbig, eventually_ge_atTop 1] with N hN2 hN7 hTN hN
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  set n := Vsc χ N with hn
  set m := mlat n with hm
  set j := ⌊T * N ^ 2⌋₊ with hj
  have hj1 : 1 ≤ j := Nat.le_floor (by exact_mod_cast hTN)
  have hjle : (j : ℝ) ≤ T * N ^ 2 := Nat.floor_le (by positivity)
  have main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      ∀ x : Z4, ‖toE x‖ ≤ C0 * N →
        MemLp (fun ω => Sval (YN χ N h Fl ω) j x - m) 2 P ∧
        ∫ ω, (Sval (YN χ N h Fl ω) j x - m) ^ 2 ∂P ≤ K := by
    intro Ω _ P _ h Fl H x hx
    have := L03_moments_walk_prob x
    set W := Sandpile.walkLaw 4 x with hW
    obtain ⟨σ, hσm, hσs, hσj, hσI⟩ := hN2 Ω P h Fl H x
    obtain ⟨CN, hFl, hCN⟩ := hCp N hN Ω P h Fl H
    obtain ⟨hCNm, hCNi⟩ := hCN 2 one_le_two
    -- measurability of the value
    have hν : (0 : ℝ) < nuStar := by
      unfold nuStar
      positivity
    have hYm : Measurable fun ω => YN χ N h Fl ω x :=
      (H.measurable_h _ _).add (H.measurable_F _)
    have hSm : AEMeasurable (fun ω => Sval (YN χ N h Fl ω) j x) P := by
      have hid := h15 χ hχ N hN Ω P h Fl H nuStar hν j
      have h1 := (measurable_pi_apply x).comp_aemeasurable hid.aemeasurable_snd
      refine (h1.add hYm.aemeasurable).congr (Eventually.of_forall fun ω => ?_)
      show nuStar / nuStar * (Sval (YN χ N h Fl ω) j x - YN χ N h Fl ω x) + YN χ N h Fl ω x
        = Sval (YN χ N h Fl ω) j x
      rw [div_self hν.ne', one_mul, sub_add_cancel]
    -- the three functions on the joint space
    set a : (ℕ → Z4) × Ω → ℝ := fun p => max (m - h n (p.1 (σ p.2 p.1)) p.2) 0 with ha
    set M : (ℕ → Z4) × Ω → ℝ := fun p => (Finset.range (j + 1)).sup'
      Finset.nonempty_range_add_one fun i => max (h n (p.1 i) p.2 - m) 0 with hM
    set G : (ℕ → Z4) × Ω → ℝ := fun p => (Finset.range (j + 1)).sup'
      Finset.nonempty_range_add_one fun i => |Fl (p.1 i) p.2| with hG
    have hhm : ∀ i : ℕ, Measurable fun p : (ℕ → Z4) × Ω => h n (p.1 i) p.2 := by
      intro i
      have h1 : Measurable fun q : Z4 × Ω => h n q.1 q.2 :=
        measurable_from_prod_countable_right fun z => H.measurable_h n z
      have h2 : Measurable fun p : (ℕ → Z4) × Ω => (p.1 i, p.2) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
      exact h1.comp h2
    have hFm : ∀ i : ℕ, Measurable fun p : (ℕ → Z4) × Ω => Fl (p.1 i) p.2 := by
      intro i
      have h1 : Measurable fun q : Z4 × Ω => Fl q.1 q.2 :=
        measurable_from_prod_countable_right fun z => H.measurable_F z
      have h2 : Measurable fun p : (ℕ → Z4) × Ω => (p.1 i, p.2) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
      exact h1.comp h2
    have ham : Measurable a := by
      have hτ : Measurable fun p : (ℕ → Z4) × Ω => σ p.2 p.1 := hσm.comp measurable_swap
      have h1 : Measurable fun q : ℕ × ((ℕ → Z4) × Ω) => h n (q.2.1 q.1) q.2.2 :=
        measurable_from_prod_countable_right fun i => hhm i
      exact (measurable_const.sub (h1.comp (hτ.prodMk measurable_id))).max measurable_const
    have hMm : Measurable M := by
      have : M = (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one
          (fun i (p : (ℕ → Z4) × Ω) => max (h n (p.1 i) p.2 - m) 0) := by
        funext p
        rw [Finset.sup'_apply]
      rw [this]
      exact Finset.measurable_sup' _ fun i _ =>
        ((hhm i).sub measurable_const).max measurable_const
    have ham2 : Measurable fun p => ENNReal.ofReal (a p ^ 2) := (ham.pow_const 2).ennreal_ofReal
    have hMm2 : Measurable fun p => ENNReal.ofReal (M p ^ 2) := (hMm.pow_const 2).ennreal_ofReal
    have hIa : Measurable fun ω => ∫⁻ X, ENNReal.ofReal (a (X, ω) ^ 2) ∂W :=
      ham2.lintegral_prod_left'
    have hIM : Measurable fun ω => ∫⁻ X, ENNReal.ofReal (M (X, ω) ^ 2) ∂W :=
      hMm2.lintegral_prod_left'
    -- the deficit at the rule
    have hA : ∫⁻ ω, ∫⁻ X, ENNReal.ofReal (a (X, ω) ^ 2) ∂W ∂P ≤ ENNReal.ofReal Ca' := by
      rw [← lintegral_prod_symm' _ ham2]
      exact hσI.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    -- the excess
    have hB : ∫⁻ ω, ∫⁻ X, ENNReal.ofReal (M (X, ω) ^ 2) ∂W ∂P ≤ ENNReal.ofReal CM := by
      rw [← lintegral_prod_symm' _ hMm2]
      set E : ℕ → Set ((ℕ → Z4) × Ω) := fun k =>
        {p | ∃ i ≤ j, (k : ℝ) + 1 < h n (p.1 i) p.2 - m} with hE
      have hEm : ∀ k, MeasurableSet (E k) := by
        intro k
        have : E k = ⋃ i : ℕ, ⋃ _ : i ≤ j, {p | (k : ℝ) + 1 < h n (p.1 i) p.2 - m} := by
          ext p
          simp [hE]
        rw [this]
        exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
          measurableSet_lt measurable_const ((hhm i).sub measurable_const)
      refine L03_moments_tail (W.prod P) M E hEm ?_ ?_ hC70 hc7 ?_
      · intro p
        exact (le_max_right (h n (p.1 0) p.2 - m) 0).trans
          (Finset.le_sup' (fun i => max (h n (p.1 i) p.2 - m) 0)
            (Finset.mem_range.2 (Nat.succ_pos j)))
      · intro k p hk
        obtain ⟨i, hi, hik⟩ := (Finset.lt_sup'_iff Finset.nonempty_range_add_one).1 hk
        refine ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), ?_⟩
        rcases lt_max_iff.1 hik with h1 | h1
        · exact h1
        · linarith [Nat.cast_nonneg (α := ℝ) k]
      · intro k
        have h1 := (hN7 Ω P h Fl H x ((k : ℝ) + 1)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])).2
        refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
    -- the pinned field
    set IG : ℝ≥0∞ := ∫⁻ X, ENNReal.ofReal (2 * (L ^ 2 + L03_moments_disp x j X ^ 2 / N ^ 2)) ∂W
      with hIG
    have hIGle : IG ≤ ENNReal.ofReal CG := by
      have hDm : Measurable (L03_moments_disp x j) := by
        have : L03_moments_disp x j = (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one
            (fun i (X : ℕ → Z4) => ‖toE (X i) - toE x‖) := by
          funext X
          rw [Finset.sup'_apply]
          rfl
        rw [this]
        exact Finset.measurable_sup' _ fun i _ =>
          (measurable_of_countable fun z : Z4 => ‖toE z - toE x‖).comp (measurable_pi_apply i)
      have hsplit : ∀ X, ENNReal.ofReal (2 * (L ^ 2 + L03_moments_disp x j X ^ 2 / N ^ 2))
          = ENNReal.ofReal (2 * L ^ 2) +
            ENNReal.ofReal (2 / N ^ 2) * ENNReal.ofReal (L03_moments_disp x j X ^ 2) := by
        intro X
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        ring
      rw [hIG, lintegral_congr hsplit, lintegral_add_left measurable_const, lintegral_const,
        measure_univ, mul_one, lintegral_const_mul _ ((hDm.pow_const 2).ennreal_ofReal)]
      refine (add_le_add le_rfl (mul_le_mul_right (hKd x j hj1) _)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (mul_nonneg hKd0 (Nat.cast_nonneg j)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 2 / N ^ 2 * (Kd * j) ≤ 2 * (Kd * T) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hjle hKd0
        nlinarith
      rw [hCG]
      linarith
    have hGb : ∀ᵐ ω ∂P, ∀ X : ℕ → Z4,
        G (X, ω) ^ 2 ≤ CN ω ^ 2 * (2 * (L ^ 2 + L03_moments_disp x j X ^ 2 / N ^ 2)) := by
      filter_upwards [hFl] with ω hω X
      set D := L03_moments_disp x j X with hD
      have hD0 : 0 ≤ D := (norm_nonneg _).trans
        (Finset.le_sup' (fun i => ‖toE (X i) - toE x‖) (Finset.mem_range.2 (Nat.succ_pos j)))
      have hbound : G (X, ω) ≤ |CN ω| * (L + D / N) := by
        refine Finset.sup'_le _ _ fun i hi => ?_
        refine (hω (X i)).trans ?_
        have hXi : ‖toE (X i)‖ ≤ C0 * N + D := by
          have h1 : ‖toE (X i) - toE x‖ ≤ D :=
            Finset.le_sup' (fun i => ‖toE (X i) - toE x‖) hi
          have h2 := norm_le_norm_add_norm_sub' (toE (X i)) (toE x)
          linarith
        have h3 : 2 + ‖toE (X i)‖ / N ≤ (2 + C0) + D / N := by
          have : ‖toE (X i)‖ / N ≤ C0 + D / N := by
            rw [div_le_iff₀ hN0]
            refine hXi.trans (le_of_eq ?_)
            field_simp
          linarith
        have h4 : Real.log (2 + ‖toE (X i)‖ / N) ≤ L + D / N := by
          have hDN : 0 ≤ D / N := div_nonneg hD0 hN0.le
          have h2C : 0 < 2 + C0 := by linarith
          refine (Real.log_le_log (by positivity) h3).trans ?_
          have h5 : (2 + C0) + D / N = (2 + C0) * (1 + D / N / (2 + C0)) := by
            field_simp
          have h6 : 0 ≤ D / N / (2 + C0) := div_nonneg hDN h2C.le
          rw [h5, Real.log_mul h2C.ne' (by positivity), hL]
          refine add_le_add le_rfl ?_
          refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
          have h7 : D / N / (2 + C0) ≤ D / N := div_le_self hDN (by linarith)
          linarith
        have h8 : 0 ≤ Real.log (2 + ‖toE (X i)‖ / N) := by
          refine Real.log_nonneg ?_
          have : 0 ≤ ‖toE (X i)‖ / N := div_nonneg (norm_nonneg _) hN0.le
          linarith
        exact mul_le_mul (le_abs_self _) h4 h8 (abs_nonneg _)
      have hG0 : 0 ≤ G (X, ω) := (abs_nonneg (Fl (X 0) ω)).trans
        (Finset.le_sup' (fun i => |Fl (X i) ω|) (Finset.mem_range.2 (Nat.succ_pos j)))
      refine (pow_le_pow_left₀ hG0 hbound 2).trans ?_
      rw [mul_pow, sq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have : (D / N) ^ 2 = D ^ 2 / N ^ 2 := div_pow _ _ _
      nlinarith [sq_nonneg (L - D / N)]
    -- one environment
    have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal ((Sval (YN χ N h Fl ω) j x - m) ^ 2)
        ≤ 3 * ((∫⁻ X, ENNReal.ofReal (a (X, ω) ^ 2) ∂W)
          + (∫⁻ X, ENNReal.ofReal (M (X, ω) ^ 2) ∂W)
          + ENNReal.ofReal (CN ω ^ 2) * IG) := by
      filter_upwards [hGb] with ω hω
      obtain ⟨hsq, hai, hMi, hGi⟩ := L03_moments_env (fun z => h n z ω) (fun z => Fl z ω) m j x
        (σ ω) (hσs ω) (hσj ω) (fun X => a (X, ω)) (fun X => M (X, ω)) (fun X => G (X, ω))
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      have hY : (fun z => h n z ω + Fl z ω) = YN χ N h Fl ω := rfl
      rw [hY] at hsq
      refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      refine mul_le_mul_right ?_ _
      have haMi : Integrable (fun X => a (X, ω) ^ 2 + M (X, ω) ^ 2) W := hai.add hMi
      rw [integral_add haMi hGi, integral_add hai hMi,
        ENNReal.ofReal_add (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (integral_nonneg fun _ => sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _),
        ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
          (integral_nonneg fun _ => sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hai (Eventually.of_forall fun _ => sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hMi (Eventually.of_forall fun _ => sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall fun _ => sq_nonneg _)]
      refine add_le_add le_rfl ?_
      rw [hIG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun X => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hω X)
    have hCNsq : ∫⁻ ω, ENNReal.ofReal (CN ω ^ 2) ∂P ≤ ENNReal.ofReal Cp' := by
      have hi : Integrable (fun ω => CN ω ^ 2) P := hCNm.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_left _ _))
      simpa only [sq_abs] using hCNi
    have hCNae : AEMeasurable (fun ω => ENNReal.ofReal (CN ω ^ 2)) P :=
      (hCNm.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
    have htot : ∫⁻ ω, ENNReal.ofReal ((Sval (YN χ N h Fl ω) j x - m) ^ 2) ∂P
        ≤ ENNReal.ofReal K := by
      refine (lintegral_mono_ae hpt).trans ?_
      rw [lintegral_const_mul' _ _ (by norm_num),
        lintegral_add_left (f := fun ω => (∫⁻ X, ENNReal.ofReal (a (X, ω) ^ 2) ∂W)
          + ∫⁻ X, ENNReal.ofReal (M (X, ω) ^ 2) ∂W) (hIa.add hIM),
        lintegral_add_left hIa, lintegral_mul_const'' _ hCNae]
      have h3 : (∫⁻ ω, ENNReal.ofReal (CN ω ^ 2) ∂P) * IG ≤ ENNReal.ofReal (Cp' * CG) := by
        rw [ENNReal.ofReal_mul hCp0]
        exact mul_le_mul' hCNsq hIGle
      refine (mul_le_mul_right (add_le_add (add_le_add hA hB) h3) _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add hCa0 hCM0,
        ← ENNReal.ofReal_add (add_nonneg hCa0 hCM0) (mul_nonneg hCp0 hCG0),
        hK, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
    have hZm : AEStronglyMeasurable (fun ω => Sval (YN χ N h Fl ω) j x - m) P :=
      (hSm.sub aemeasurable_const).aestronglyMeasurable
    have hsqm : AEStronglyMeasurable (fun ω => (Sval (YN χ N h Fl ω) j x - m) ^ 2) P :=
      ((hSm.sub aemeasurable_const).pow_const 2).aestronglyMeasurable
    have hsqi : Integrable (fun ω => (Sval (YN χ N h Fl ω) j x - m) ^ 2) P :=
      (lintegral_ofReal_ne_top_iff_integrable hsqm (Eventually.of_forall fun _ => sq_nonneg _)).1
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htot)
    refine ⟨(memLp_two_iff_integrable_sq hZm).2 hsqi, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hsqi
      (Eventually.of_forall fun _ => sq_nonneg _)] at htot
    exact (ENNReal.ofReal_le_ofReal_iff hK0).1 htot
  refine ⟨fun Ω _ P _ h Fl H x hx => ?_, ?_⟩
  · obtain ⟨h1, h3⟩ := main Ω P h Fl H x hx
    exact ⟨h1, h3.trans (by linarith)⟩
  · obtain ⟨Ω, _, P, _, h, Fl, H⟩ := h9 χ hχ N hN
    have h00 : toE (0 : Z4) = 0 := by
      ext i
      simp [toE]
    obtain ⟨hL2, hsq⟩ := main Ω P h Fl H 0 (by
      rw [h00, norm_zero]
      positivity)
    have hν : (0 : ℝ) < nuStar := by
      unfold nuStar
      positivity
    have hid := (h15 χ hχ N hN Ω P h Fl H nuStar hν j).comp (measurable_pi_apply (0 : Z4))
    have h1 : Sandpile.meanOdometer (massesLaw nuStar) j
        = ∫ ω, nuStar / nuStar * (Sval (YN χ N h Fl ω) j 0 - YN χ N h Fl ω 0) ∂P :=
      hid.integral_eq
    have hhi : Integrable (h n 0) P :=
      (H.gaussian.hasGaussianLaw_eval (Sum.inl (n, 0))).integrable
    have hY0 : ∀ ω, YN χ N h Fl ω 0 = h n 0 ω := fun ω => by
      show h n 0 ω + Fl 0 ω = h n 0 ω
      rw [H.F_zero, add_zero]
    have hZi : Integrable (fun ω => Sval (YN χ N h Fl ω) j 0 - m) P := hL2.integrable one_le_two
    have h2' : Sandpile.meanOdometer (massesLaw nuStar) j - m
        = ∫ ω, (Sval (YN χ N h Fl ω) j 0 - m) ∂P := by
      have h3 : ∫ ω, nuStar / nuStar * (Sval (YN χ N h Fl ω) j 0 - YN χ N h Fl ω 0) ∂P
          = ∫ ω, ((Sval (YN χ N h Fl ω) j 0 - m) + (m - h n 0 ω)) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        show nuStar / nuStar * (Sval (YN χ N h Fl ω) j 0 - YN χ N h Fl ω 0)
          = (Sval (YN χ N h Fl ω) j 0 - m) + (m - h n 0 ω)
        rw [div_self hν.ne', one_mul, hY0]
        ring
      have h4 : ∫ ω, (m - h n 0 ω) ∂P = m := by
        rw [integral_sub (integrable_const m) hhi, H.centred_h, integral_const, probReal_univ,
          one_smul, sub_zero]
      have hmi : Integrable (fun ω => m - h n 0 ω) P := (integrable_const m).sub hhi
      rw [h1, h3, integral_add hZi hmi, h4]
      ring
    rw [h2']
    have h5 : (∫ ω, (Sval (YN χ N h Fl ω) j 0 - m) ∂P) ^ 2
        ≤ ∫ ω, (Sval (YN χ N h Fl ω) j 0 - m) ^ 2 ∂P := by
      have h6 := variance_eq_sub hL2
      have h7 := variance_nonneg (fun ω => Sval (YN χ N h Fl ω) j 0 - m) P
      simp only [Pi.pow_apply] at h6
      linarith
    have h8 := h5.trans hsq
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg (∫ ω, (Sval (YN χ N h Fl ω) j 0 - m) ∂P - 1),
        sq_nonneg (∫ ω, (Sval (YN χ N h Fl ω) j 0 - m) ∂P + 1)]

end D4
