import StoredChipsShape.StepTranslation

/-! # A weak limit of fields with local density is the density (`WeakLimitDensity`)

The integral of a field against a test function is compared with that of its means over small cubes,
by translating through the cells of one cube. The means are close to the density on a box on which
`LocalMeans` applies, so the weak limit is the density there. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

private lemma weakDensity_mem {d m : ℕ} {z y : Site d} :
    y ∈ ArwDensity.shift d z (ArwDensity.cube d m) ↔ ∀ i, z i ≤ y i ∧ y i < z i + m := by
  simp only [ArwDensity.shift, ArwDensity.cube, Finset.mem_map_equiv, Fintype.mem_piFinset,
    Finset.mem_Ico, Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply]
  exact forall_congr' fun i => by omega

private lemma weakDensity_sum {d m : ℕ} (z : Site d) (h : Site d → ℝ) :
    ∑ y ∈ ArwDensity.shift d z (ArwDensity.cube d m), h y
      = ∑ v ∈ ArwDensity.cube d m, h (z + v) := by
  simp only [ArwDensity.shift, Finset.sum_map, Equiv.toEmbedding_apply, Equiv.coe_addRight,
    add_comm z]

private lemma weakDensity_card (d m : ℕ) : (ArwDensity.cube d m).card = m ^ d := by
  simp [ArwDensity.cube, Fintype.card_piFinset]

private lemma weakDensity_norm {d : ℕ} (x : Pt d) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) :
    ‖x‖ ≤ d * c := by
  have h1 : ‖x‖ ^ 2 ≤ d * c ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h2 : ∀ k : Fin d, x k ^ 2 ≤ c ^ 2 := fun k =>
      sq_le_sq' (abs_le.1 (h k)).1 (abs_le.1 (h k)).2
    refine (Finset.sum_le_sum fun k _ => h2 k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (d : ℝ) * c ^ 2 ≤ (d * c) ^ 2 := by
    have h3 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have h4 := abs_le_of_sq_le_sq (h1.trans h2) (mul_nonneg (Nat.cast_nonneg _) hc)
  rwa [abs_norm] at h4

private lemma weakDensity_meas {d : ℕ} (L : ℝ) (h : Site d → ℝ) :
    Measurable fun x : Pt d => h (cellOf L x) := by
  have hc : Measurable fun x : Pt d => cellOf L x :=
    Measurable.of_eval fun k =>
      Int.measurable_floor.comp (measurable_const.mul (PiLp.continuous_apply 2 _ k).measurable)
  exact (measurable_of_countable h).comp hc

private lemma weakDensity_int {d : ℕ} (L : ℝ) {h : Site d → ℝ} {M : ℝ} (hh : ∀ z, |h z| ≤ M)
    {φ : Pt d → ℝ} (hφ : Integrable φ) : Integrable fun x => h (cellOf L x) * φ x :=
  Integrable.bdd_mul hφ (weakDensity_meas L h).aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (hh _))

/- The side of the small cubes is positive, and small against `L`. -/
private lemma weakDensity_side (d : ℕ) [NeZero d] {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {τ : ℝ}
    (hτ : 0 < τ) : ∀ᶠ k in atTop, 1 ≤ realSide d (L k) ∧ (realSide d (L k) : ℝ) ≤ τ * L k := by
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_gt_atTop (τ⁻¹ ^ 2)] with k h1 h2
  have hd : (1 : ℝ) ≤ d := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h0 : 0 ≤ L k := zero_le_one.trans h1
  refine ⟨Nat.le_floor (by exact_mod_cast Real.one_le_rpow h1 (by positivity)), ?_⟩
  have h3 : (realSide d (L k) : ℝ) ≤ Real.sqrt (L k) := by
    refine (Nat.floor_le (Real.rpow_nonneg h0 _)).trans ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 (one_div_le_one_div_of_le two_pos (by linarith))
  have h4 : τ⁻¹ ≤ Real.sqrt (L k) := Real.le_sqrt_of_sq_le h2.le
  have h5 : 1 ≤ τ * Real.sqrt (L k) := by
    have := mul_le_mul_of_nonneg_left h4 hτ.le
    rwa [mul_inv_cancel₀ hτ.ne'] at this
  have h6 := mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg (L k))
  rw [one_mul, mul_assoc, Real.mul_self_sqrt h0] at h6
  exact h3.trans h6

/- The field and its means over cubes have nearly the same integral against `φ`. -/
private lemma weakDensity_exchange {d m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L) {η : Site d → ℝ}
    {M : ℝ} (hη : ∀ x, 0 ≤ η x ∧ η x ≤ M) {φ : Pt d → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {e : ℝ} (_he : 0 ≤ e)
    (hmod : ∀ v ∈ ArwDensity.cube d m, ‖L⁻¹ • toPt v‖ ≤ 1 ∧
      ∀ x, |φ (x + L⁻¹ • toPt v) - φ x| ≤ e) :
    |(∫ x, η (cellOf L x) * φ x) - ∫ x, cubeMean η (cellOf L x) m * φ x|
      ≤ M * e * volume.real (Metric.cthickening 1 (tsupport φ)) := by
  set K := Metric.cthickening 1 (tsupport φ) with hK
  have hKc : IsCompact K := IsCompact.cthickening hφc
  have hM : 0 ≤ M := (hη 0).1.trans (hη 0).2
  have hηa : ∀ z, |η z| ≤ M := fun z => by
    rw [abs_of_nonneg (hη z).1]
    exact (hη z).2
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  have hmp : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (by exact_mod_cast hm) _
  set I := ∫ x, η (cellOf L x) * φ x with hI
  set J := ∫ x, cubeMean η (cellOf L x) m * φ x with hJ
  have i1 : ∀ v : Site d, Integrable fun x => η (cellOf L x + v) * φ x := fun v =>
    weakDensity_int L (h := fun z => η (z + v)) (fun z => hηa _) hφi
  have i2 : ∀ v : Site d,
      Integrable fun x => η (cellOf L x + v) * φ (x + L⁻¹ • toPt v) := fun v =>
    weakDensity_int L (h := fun z => η (z + v)) (fun z => hηa _) (hφi.comp_add_right _)
  have eI : (m : ℝ) ^ d * I
      = ∑ v ∈ ArwDensity.cube d m, ∫ x, η (cellOf L x + v) * φ (x + L⁻¹ • toPt v) := by
    have h : ∀ v ∈ ArwDensity.cube d m,
        ∫ x, η (cellOf L x + v) * φ (x + L⁻¹ • toPt v) = I := fun v _ =>
      (integral_step_shift L hL η φ v).symm
    rw [Finset.sum_congr rfl h, Finset.sum_const, weakDensity_card, nsmul_eq_mul, Nat.cast_pow]
  have eJ : (m : ℝ) ^ d * J = ∑ v ∈ ArwDensity.cube d m, ∫ x, η (cellOf L x + v) * φ x := by
    rw [← integral_finsetSum _ fun v _ => i1 v, hJ, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [cubeMean, weakDensity_sum, ← Finset.sum_mul]
    rw [← mul_assoc, mul_div_cancel₀ _ hmp.ne']
  have hterm : ∀ v ∈ ArwDensity.cube d m,
      |(∫ x, η (cellOf L x + v) * φ (x + L⁻¹ • toPt v)) - ∫ x, η (cellOf L x + v) * φ x|
        ≤ M * e * volume.real K := by
    intro v hv
    obtain ⟨hs, hdiff⟩ := hmod v hv
    rw [← integral_sub (i2 v) (i1 v), ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K),
      ← Real.norm_eq_abs]
    · refine norm_setIntegral_le_of_norm_le_const hKc.measure_lt_top fun x _ => ?_
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hηa _) (hdiff x) (abs_nonneg _) hM
    · intro x hx
      have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (Metric.self_subset_cthickening _ h)
      have h2 : φ (x + L⁻¹ • toPt v) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (Metric.mem_cthickening_of_dist_le x _ 1 _ h (by rwa [dist_self_add_right]))
      rw [h1, h2, mul_zero, sub_self]
  have hsum : |(m : ℝ) ^ d * I - (m : ℝ) ^ d * J| ≤ (m : ℝ) ^ d * (M * e * volume.real K) := by
    rw [eI, eJ, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [Finset.sum_const, weakDensity_card, nsmul_eq_mul, Nat.cast_pow]
  rw [← mul_sub, abs_mul, abs_of_pos hmp] at hsum
  exact le_of_mul_le_mul_left hsum hmp

/- On a box well inside `O` the integral of the limit is that of the density. -/
private lemma weakDensity_test (h1 : LocalMeans) (d : ℕ) [NeZero d] (ρ : ℝ) (L : ℕ → ℝ)
    (U η : ℕ → Site d → ℝ) (M : ℝ) (g f : Pt d → ℝ) (O : Set (Pt d))
    (hL : Tendsto L atTop atTop) (hη : ∀ k x, 0 ≤ η k x ∧ η k x ≤ M)
    (hLD : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, LocalDensity ρ δ (L k) (U k) (η k))
    (hO : IsOpen O) (hg : ContinuousOn g O) (hgpos : ∀ x ∈ O, 0 < g x)
    (hconv : TendstoLocallyUniformlyOn (fun k x => U k (cellOf (L k) x) / L k ^ 2) g atTop O)
    (hweak : WeakLim η L f) (x0 : Pt d) (r : ℝ) (hr : 0 < r)
    (hbox : {x : Pt d | ∀ i, x0 i - 2 * r ≤ x i ∧ x i ≤ x0 i + 2 * r} ⊆ O)
    (φ : Pt d → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hsupp : ∀ x ∈ tsupport φ, ∀ i, x0 i - r ≤ x i ∧ x i ≤ x0 i + r) :
    ∫ x, f x * φ x = ρ * ∫ x, φ x := by
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  refine tendsto_nhds_unique (hweak.2 φ hφ hφc) (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have hM : 0 ≤ M := (hη 0 0).1.trans (hη 0 0).2
  set V := volume.real (Metric.cthickening 1 (tsupport φ)) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set A := ∫ x, |φ x| with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => abs_nonneg _
  set δ := ε / (2 * (A + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  set e := ε / (2 * (M * V + 1)) with hedef
  have he : 0 < e := by positivity
  have huc := hφc.uniformContinuous_of_continuous hφ
  obtain ⟨τ, hτ, hτφ⟩ := Metric.uniformContinuous_iff.1 huc e he
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set κ := min r (min (τ / (2 * d)) (1 / d)) with hκ
  have hκ0 : 0 < κ := lt_min hr (lt_min (by positivity) (by positivity))
  filter_upwards [weakDensity_side d hL hκ0, hL.eventually_gt_atTop 0,
    h1 d ρ L U η g O hL hLD hO hg hgpos hconv _ _ hbox δ hδ] with k hside hLk hmean
  obtain ⟨hm, hmL⟩ := hside
  set m := realSide d (L k) with hmdef
  have hmL' : (m : ℝ) / L k ≤ κ := (div_le_iff₀ hLk).2 hmL
  have hmod : ∀ v ∈ ArwDensity.cube d m, ‖(L k)⁻¹ • toPt v‖ ≤ 1 ∧
      ∀ x, |φ (x + (L k)⁻¹ • toPt v) - φ x| ≤ e := by
    intro v hv
    have hv' : ∀ i, |((L k)⁻¹ • toPt v) i| ≤ κ := by
      intro i
      have h := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hv i)
      have h0 : (0 : ℝ) ≤ v i := by exact_mod_cast h.1
      have h2 : (v i : ℝ) ≤ m := by exact_mod_cast h.2.le
      change |(L k)⁻¹ * (v i : ℝ)| ≤ κ
      rw [← div_eq_inv_mul, abs_of_nonneg (div_nonneg h0 hLk.le)]
      exact (div_le_div_of_nonneg_right h2 hLk.le).trans hmL'
    have hn := weakDensity_norm _ hκ0.le hv'
    have hκ1 : (d : ℝ) * κ ≤ 1 := by
      have h := (min_le_right _ _).trans (min_le_right _ _) |>.trans_eq' hκ.symm
      have := (le_div_iff₀ hd).1 h
      linarith
    have hκτ : (d : ℝ) * κ < τ := by
      have h := (min_le_right _ _).trans (min_le_left _ _) |>.trans_eq' hκ.symm
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * d)).1 h
      linarith
    refine ⟨hn.trans hκ1, fun x => ?_⟩
    have h := @hτφ (x + (L k)⁻¹ • toPt v) x (by
      rw [dist_self_add_left]
      exact hn.trans_lt hκτ)
    rw [Real.dist_eq] at h
    exact h.le
  have hIJ := weakDensity_exchange hm hLk (hη k) hφ hφc he.le hmod
  have hmeanb : ∀ z : Site d, |cubeMean (η k) z m| ≤ M := by
    intro z
    have hmp : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (by exact_mod_cast hm) _
    have h0 : 0 ≤ cubeMean (η k) z m :=
      div_nonneg (Finset.sum_nonneg fun y _ => (hη k y).1) hmp.le
    rw [abs_of_nonneg h0, cubeMean, div_le_iff₀ hmp, weakDensity_sum]
    refine (Finset.sum_le_card_nsmul _ _ M fun v _ => (hη k _).2).trans_eq ?_
    rw [weakDensity_card, nsmul_eq_mul, Nat.cast_pow, mul_comm]
  have hJρ : |(∫ x, cubeMean (η k) (cellOf (L k) x) m * φ x) - ρ * ∫ x, φ x| ≤ δ * A := by
    have iJ := weakDensity_int (L k) (h := fun z => cubeMean (η k) z m) hmeanb hφi
    rw [← integral_const_mul, ← integral_sub iJ (hφi.const_mul ρ), hA, ← integral_const_mul,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hφi.abs.const_mul δ) (ae_of_all _ fun x => ?_)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport φ
    · refine mul_le_mul_of_nonneg_right (hmean _ fun y hy i => ?_) (abs_nonneg _)
      have hy' := weakDensity_mem.1 hy i
      have h2 : ⌊L k * x i⌋ ≤ y i := hy'.1
      have h3 : y i + 1 ≤ ⌊L k * x i⌋ + m := hy'.2
      have h2' : (⌊L k * x i⌋ : ℝ) ≤ y i := by exact_mod_cast h2
      have h3' : (y i : ℝ) + 1 ≤ ⌊L k * x i⌋ + m := by exact_mod_cast h3
      have h4 := Int.floor_le (L k * x i)
      have h5 := Int.lt_floor_add_one (L k * x i)
      have h6 : (m : ℝ) ≤ r * L k :=
        (div_le_iff₀ hLk).1 (hmL'.trans (min_le_left _ _))
      have h7 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h8 := hsupp x hx i
      have h9 := mul_le_mul_of_nonneg_left h8.1 hLk.le
      have h10 := mul_le_mul_of_nonneg_left h8.2 hLk.le
      constructor
      · rw [le_div_iff₀ hLk]
        linarith
      · rw [div_le_iff₀ hLk]
        linarith
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, mul_zero, mul_zero]
  have hδA : δ * A < ε / 2 := by
    have h : δ * (A + 1) = ε / 2 := by rw [hδdef]; field_simp
    linarith
  have heV : M * e * V < ε / 2 := by
    have h : e * (M * V + 1) = ε / 2 := by rw [hedef]; field_simp
    linarith
  rw [Real.dist_eq]
  refine (abs_sub_le _ (∫ x, cubeMean (η k) (cellOf (L k) x) m * φ x) _).trans_lt ?_
  linarith

/-- Proof of `WeakLimitDensity`. -/
theorem weakLimitDensity_holds : LocalMeans → WeakLimitDensity := by
  intro h1 d _ ρ L U η M g f O hL hη hLD hO hg hgpos hconv hweak
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ae_iff.2 (measure_null_of_locally_null _ fun x0 hx0 => ?_)
  have hx0O : x0 ∈ O := by
    by_contra h
    exact hx0 fun h' => absurd h' h
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hO x0 hx0O
  set r : ℝ := R / (4 * d) with hr
  have hr0 : 0 < r := by positivity
  have hbox : {x : Pt d | ∀ i, x0 i - 2 * r ≤ x i ∧ x i ≤ x0 i + 2 * r} ⊆ O := by
    intro x hx
    refine hball ?_
    have h : ‖x - x0‖ ≤ d * (2 * r) :=
      weakDensity_norm (x - x0) (mul_nonneg two_pos.le hr0.le) fun i => by
        rw [PiLp.sub_apply, abs_le]
        exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    have e : (d : ℝ) * (2 * r) = R / 2 := by rw [hr]; field_simp; ring
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  set B : Set (Pt d) := {x | ∀ i, x0 i - r < x i ∧ x i < x0 i + r} with hB
  have hBo : IsOpen B := by
    simp only [hB, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)
  have hloc : LocallyIntegrable (fun x => f x - ρ) volume := hweak.1.sub (locallyIntegrable_const ρ)
  have hae : ∀ᵐ x, x ∈ B → f x - ρ = 0 := by
    refine hBo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc.locallyIntegrableOn B)
      fun φ h2 h3 h4 => ?_
    have hφ : Continuous φ := h2.continuous
    have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport h3
    have hfφ : Integrable fun x => f x * φ x :=
      hweak.1.integrable_smul_right_of_hasCompactSupport hφ h3
    have h := weakDensity_test h1 d ρ L U η M g f O hL hη hLD hO hg hgpos hconv hweak x0 r hr0 hbox
      φ hφ h3 fun x hx i => ⟨(h4 hx i).1.le, (h4 hx i).2.le⟩
    have e : ∀ x, φ x • (f x - ρ) = f x * φ x - ρ * φ x := fun x => by
      rw [smul_eq_mul]
      ring
    simp only [e]
    rw [integral_sub hfφ (hφi.const_mul ρ), integral_const_mul, h, sub_self]
  have hx0B : x0 ∈ B := fun i => ⟨by linarith, by linarith⟩
  refine ⟨_, inter_mem_nhdsWithin _ (hBo.mem_nhds hx0B), measure_mono_null ?_ (ae_iff.1 hae)⟩
  intro x hx h
  exact hx.1 fun _ => sub_eq_zero.1 (h hx.2)

end HeightStacks.Shape
