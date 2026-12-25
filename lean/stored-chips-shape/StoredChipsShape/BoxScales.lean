import StoredChipsShape.Claims

/-!
`BoxSubsequences` (S l.385), first part: the killing box as a translate of a cube, its scales, and
weak limits of the heights in it (values in `[0, B]`, zero off the cube).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape.BoxFields

variable {d : ℕ} {B : ℕ}

/-! ### The killing box -/

lemma box_eq (m : ℕ) :
    centred (0 : Site d) m = shift d (fun _ => 1 - (m : ℤ)) (cube d (2 * m - 1)) := by
  ext y
  simp only [centred, ArwDensity.shift, cube, Finset.mem_map_equiv, Fintype.mem_piFinset,
    Finset.mem_Ioo, Finset.mem_Ico, Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply,
    Pi.neg_apply, Pi.zero_apply]
  refine forall_congr' fun i => ?_
  omega

/-- A cell of the killing box lies within `J L + 1` of the origin after scaling by `L`. -/
lemma cell_bound {J : ℕ} {L : ℝ} (hL : 0 ≤ L) {x : Pt d}
    (h : cellOf L x ∈ centred (0 : Site d) ⌈(J : ℝ) * L⌉₊) (i : Fin d) :
    L * |x i| < (J : ℝ) * L + 1 := by
  set m := ⌈(J : ℝ) * L⌉₊
  have h1 := Fintype.mem_piFinset.1 h i
  simp only [Finset.mem_Ioo, Pi.zero_apply, zero_sub, zero_add, cellOf] at h1
  have hm1 : (m : ℝ) < (J : ℝ) * L + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) hL)
  have h2 : ⌊L * x i⌋ + 1 ≤ (m : ℤ) := by omega
  have h3 : -(m : ℤ) + 1 ≤ ⌊L * x i⌋ := by omega
  have h4 : (⌊L * x i⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2
  have h5 : -(m : ℝ) + 1 ≤ (⌊L * x i⌋ : ℝ) := by exact_mod_cast h3
  have h6 := Int.lt_floor_add_one (L * x i)
  have h7 := Int.floor_le (L * x i)
  have h8 : |L * x i| < (J : ℝ) * L + 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  rwa [abs_mul, abs_of_nonneg hL] at h8

/-- The closed box of the points with all coordinates in `[-r, r]`. -/
def qbox (d : ℕ) (r : ℝ) : Set (Pt d) := {x | ∀ i, |x i| ≤ r}

lemma coord_cont (i : Fin d) : Continuous fun x : Pt d => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

lemma qbox_closed (r : ℝ) : IsClosed (qbox d r) := by
  have e : qbox d r = ⋂ i : Fin d, {x : Pt d | |x i| ≤ r} := by
    ext x
    simp [qbox]
  rw [e]
  exact isClosed_iInter fun i => isClosed_le (coord_cont i).abs continuous_const

lemma qbox_compact (r : ℝ) : IsCompact (qbox d r) := by
  refine Metric.isCompact_of_isClosed_isBounded (qbox_closed r) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt (∑ _i : Fin d, r ^ 2), fun x hx => ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2

lemma bigCube_sub (J : ℕ) : bigCube d J ⊆ qbox d ((J : ℝ) + 1) := by
  intro x hx i
  have h : -(J : ℝ) < x i ∧ x i < -(J : ℝ) + 2 * J := hx i
  exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

lemma cell_meas (L : ℝ) : Measurable fun x : Pt d => cellOf L x :=
  Measurable.of_eval fun i =>
    Int.measurable_floor.comp ((coord_cont i).measurable.const_mul L)

lemma of_cell (L : ℝ) (f : Site d → ℝ) : Measurable fun x : Pt d => f (cellOf L x) :=
  (measurable_of_countable f).comp (cell_meas L)

lemma eta_bounds (J n : ℕ) (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) (x : Site d) :
    0 ≤ boxEta J n ω x ∧ boxEta J n ω x ≤ (B : ℝ) := by
  unfold boxEta
  split
  · exact ⟨Nat.cast_nonneg _, Nat.cast_le.2 (Nat.lt_succ_iff.1 (Fin.is_lt _))⟩
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩

lemma eta_abs (J n : ℕ) (ω : DirSt d × (Site d → ℕ → Fin (B + 1))) (x : Site d) :
    |boxEta J n ω x| ≤ (B : ℝ) := by
  rw [abs_of_nonneg (eta_bounds J n ω x).1]
  exact (eta_bounds J n ω x).2

/-! ### The scales -/

lemma scale_top [NeZero d] {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun k => scale d (φ k)) atTop atTop := by
  have hd : (0 : ℝ) < (d : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)))
  exact (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)

lemma box_scaled [NeZero d] {J : ℕ} (hJ : 1 ≤ J) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ScaledCubes (d := d) (fun k => scale d (φ k))
      (fun k => 2 * ⌈(J : ℝ) * scale d (φ k)⌉₊ - 1)
      (fun k _ => 1 - (⌈(J : ℝ) * scale d (φ k)⌉₊ : ℤ))
      (fun _ => -(J : ℝ)) (2 * J) := by
  have hL := scale_top (d := d) hφ
  have hpos : ∀ᶠ k in atTop, 0 < scale d (φ k) := hL.eventually_gt_atTop 0
  have hinv : Tendsto (fun k => (scale d (φ k))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hm : Tendsto (fun k => (⌈(J : ℝ) * scale d (φ k)⌉₊ : ℝ) / scale d (φ k)) atTop
      (𝓝 (J : ℝ)) := by
    have hup : Tendsto (fun k => (J : ℝ) + (scale d (φ k))⁻¹) atTop (𝓝 (J : ℝ)) := by
      simpa using hinv.const_add (J : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hpos] with k hk
      rw [le_div_iff₀ hk]
      exact Nat.le_ceil _
    · filter_upwards [hpos] with k hk
      rw [div_le_iff₀ hk, add_mul, inv_mul_cancel₀ hk.ne']
      exact (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) hk.le)).le
  refine ⟨hL, fun _ => ?_, ?_⟩
  · have h := hinv.sub hm
    rw [zero_sub] at h
    refine h.congr fun k => ?_
    push_cast
    ring
  · have h := (hm.const_mul 2).sub hinv
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hpos] with k hk
    show _ = ((2 * ⌈(J : ℝ) * scale d (φ k)⌉₊ - 1 : ℕ) : ℝ) / scale d (φ k)
    have h1 : 1 ≤ ⌈(J : ℝ) * scale d (φ k)⌉₊ :=
      Nat.ceil_pos.2 (mul_pos (Nat.cast_pos.2 hJ) hk)
    have h2 : ((2 * ⌈(J : ℝ) * scale d (φ k)⌉₊ - 1 : ℕ) : ℝ) =
        2 * (⌈(J : ℝ) * scale d (φ k)⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [h2]
    ring

/-! ### Weak limits -/

lemma weak_comp {η : ℕ → Site d → ℝ} {L : ℕ → ℝ} {f : Pt d → ℝ} (h : WeakLim η L f)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : WeakLim (fun k => η (ψ k)) (fun k => L (ψ k)) f :=
  ⟨h.1, fun φ h1 h2 => (h.2 φ h1 h2).comp hψ.tendsto_atTop⟩

lemma weak_unique {η : ℕ → Site d → ℝ} {L : ℕ → ℝ} {f g : Pt d → ℝ}
    (hf : WeakLim η L f) (hg : WeakLim η L g) : ∀ᵐ x, f x = g x := by
  refine ae_eq_of_integral_contDiff_smul_eq hf.1 hg.1 fun φ hφ hc => ?_
  have h := tendsto_nhds_unique (hf.2 φ hφ.continuous hc) (hg.2 φ hφ.continuous hc)
  simpa [smul_eq_mul, mul_comm] using h

lemma weak_values (hSW : WeakCompactness) [NeZero d] {M : ℝ} {η : ℕ → Site d → ℝ} {L : ℕ → ℝ}
    (hη : ∀ k x, 0 ≤ η k x ∧ η k x ≤ M) {f : Pt d → ℝ} (hf : WeakLim η L f) :
    ∀ᵐ x, 0 ≤ f x ∧ f x ≤ M := by
  obtain ⟨ψ, hψ, g, -, hg, hw⟩ := hSW d M L η hη
  filter_upwards [weak_unique (weak_comp hf hψ) hw] with x hx
  rw [hx]
  exact hg x

lemma face_null (i : Fin d) (c : ℝ) : volume {x : Pt d | x i = c} = 0 := by
  have hs : NullMeasurableSet {f : Fin d → ℝ | f i = c} volume :=
    (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).nullMeasurableSet
  have h := (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hs
  refine h.trans ?_
  rw [volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i c

/-- A weak limit of the heights in the killing box vanishes off the cube. -/
lemma weak_off [NeZero d] (J : ℕ) (ω : DirSt d × (Site d → ℕ → Fin (B + 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {f : Pt d → ℝ}
    (hf : WeakLim (fun k => boxEta J (φ k) ω) (fun k => scale d (φ k)) f) :
    ∀ᵐ x, x ∉ bigCube d J → f x = 0 := by
  have hL := scale_top (d := d) hφ
  have hev : ∀ x : Pt d, x ∉ qbox d (J : ℝ) →
      ∀ᶠ k in atTop, boxEta J (φ k) ω (cellOf (scale d (φ k)) x) = 0 := by
    intro x hx
    obtain ⟨i, hi⟩ := not_forall.1 hx
    have hi' : 0 < |x i| - (J : ℝ) := sub_pos.2 (not_le.1 hi)
    filter_upwards [hL.eventually_ge_atTop (2 / (|x i| - (J : ℝ))),
      hL.eventually_ge_atTop 0] with k hk hk0
    unfold boxEta
    refine ite_eq_right fun hmem => ?_
    have h1 := cell_bound hk0 hmem i
    have h2 := (div_le_iff₀ hi').1 hk
    nlinarith
  have hU : IsOpen (qbox d (J : ℝ))ᶜ := (qbox_closed _).isOpen_compl
  have hzero : ∀ᵐ x, x ∈ (qbox d (J : ℝ))ᶜ → f x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.1.locallyIntegrableOn _)
      fun g hg hc hsub => ?_
    have h1 := hf.2 g hg.continuous hc
    have h2 : Tendsto (fun k => ∫ x, boxEta J (φ k) ω (cellOf (scale d (φ k)) x) * g x) atTop
        (𝓝 (∫ _x : Pt d, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => (B : ℝ) * |g x|)
        (fun k => ((of_cell (scale d (φ k)) (boxEta J (φ k) ω)).mul
          hg.continuous.measurable).aestronglyMeasurable)
        ((hg.continuous.integrable_of_hasCompactSupport hc).abs.const_mul _)
        (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (eta_abs _ _ _ _) (abs_nonneg _)
      · by_cases hx : x ∈ tsupport g
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev x (hsub hx)] with k hk
          simp only [hk, zero_mul]
        · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]
          exact tendsto_const_nhds
    rw [integral_zero] at h2
    have h3 := tendsto_nhds_unique h1 h2
    simpa [smul_eq_mul, mul_comm] using h3
  have hfaces : ∀ᵐ x : Pt d, ∀ i, x i ≠ (J : ℝ) ∧ x i ≠ -(J : ℝ) := by
    refine ae_all_iff.2 fun i => ?_
    exact (measure_eq_zero_iff_ae_notMem.1 (face_null i (J : ℝ))).and
      (measure_eq_zero_iff_ae_notMem.1 (face_null i (-(J : ℝ))))
  filter_upwards [hzero, hfaces] with x hx hface hnot
  refine hx fun hq => hnot fun i => ?_
  have h := abs_le.1 (hq i)
  refine ⟨lt_of_le_of_ne h.1 (Ne.symm (hface i).2), ?_⟩
  have := lt_of_le_of_ne h.2 (hface i).1
  show x i < -(J : ℝ) + 2 * J
  linarith

end HeightStacks.Shape.BoxFields
