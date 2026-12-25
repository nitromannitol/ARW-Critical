import StoredChipsShape.Claims
import StoredChipsThreshold.JumpCountFacts

/-! # Helpers for `WeakHeightLimit`

Arrivals counted over the whole lattice are those delivered from the box; the heights agree with
those in the box; the corner of a cell may be replaced by the point. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

lemma heightLimit_arrivals {d : ℕ} (V : Finset (Site d)) (t : Site d → ℕ) (e : DirSt d)
    (u : Site d → ℕ∞) (m : Site d → ℕ) (hu : ∀ y, u y = m y) (hm : ∀ y ∉ V, m y = 0)
    (x : Site d) : arrivals t e u x = ((t x + deliver V e m x : ℕ) : ℕ∞) := by
  set S : Finset (Site d × ℕ) := V.biUnion fun y =>
    ((Finset.range (m y)).filter fun k => StoredChips.neighbour y (e y k) = x).image (Prod.mk y)
    with hS
  have hset : {p : Site d × ℕ | (p.2 : ℕ∞) < u p.1 ∧ StoredChips.neighbour p.1 (e p.1 p.2) = x}
      = (S : Set (Site d × ℕ)) := by
    ext ⟨y, k⟩
    simp only [Set.mem_ofPred_eq, hS, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_range, Prod.mk.injEq, hu, Nat.cast_lt]
    constructor
    · rintro ⟨hk, hn⟩
      have hy : y ∈ V := by
        by_contra h
        rw [hm y h] at hk
        exact Nat.not_lt_zero k hk
      exact ⟨y, hy, k, ⟨hk, hn⟩, rfl, rfl⟩
    · rintro ⟨y', -, k', h, rfl, rfl⟩
      exact h
  have hcard : S.card = deliver V e m x := by
    rw [hS, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.card_image_of_injective _ (Prod.mk_right_injective y)]
      rfl
    · intro y _ y' _ hne
      refine Finset.disjoint_left.2 fun p hp hp' => hne ?_
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨k', -, h⟩ := Finset.mem_image.1 hp'
      exact (Prod.mk.inj h).1.symm
  unfold arrivals
  rw [hset, Set.encard_coe_eq_coe_finsetCard, hcard, Nat.cast_add]

lemma heightLimit_norm {d : ℕ} (x : Pt d) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) :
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

lemma heightLimit_meas {d : ℕ} (L : ℝ) (h : Site d → ℝ) :
    Measurable fun x : Pt d => h (cellOf L x) := by
  have hc : Measurable fun x : Pt d => cellOf L x :=
    Measurable.of_eval fun k =>
      Int.measurable_floor.comp (measurable_const.mul (PiLp.continuous_apply 2 _ k).measurable)
  exact (measurable_of_countable h).comp hc

/- For large `n` the heights on the whole lattice are those in the box, and vanish far out. -/
lemma heightLimit_heights {R : Rule} {d J n : ℕ} {s : ℝ} (ω : Env R d)
    (hsJ : s ≤ J) (hfree : freeJumps n ω = boxJumps J n ω)
    (htop : ∀ x, freeJumps n ω x ≠ ⊤)
    (hvis : visited (source d n) ω.1 (boxJumps J n ω) ⊆ latBall d (s * scale d n))
    (h0 : FromZero ω.2) :
    (∀ x, (heights ω.2 (source d n) ω.1 (freeJumps n ω) x : ℝ) = boxEta J n ω x) ∧
      ∀ x, s * scale d n ≤ ‖toPt x‖ → boxEta J n ω x = 0 := by
  have hR : 0 ≤ scale d n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  set V := killBox d J n with hV
  set m := madeJumps V (source d n) ω with hm
  have hu : ∀ y, freeJumps n ω y = (m y : ℕ∞) := by
    intro y
    have h := htop y
    rw [hfree] at h ⊢
    exact (ENat.natCast_toNat h).symm
  have hm0 : ∀ y ∉ V, m y = 0 := by
    intro y hy
    have h : jumps V (source d n) ω.1 ω.2 y = 0 := jumps_of_notMem V _ _ _ hy
    simp only [hm, madeJumps, h, ENat.toNat_zero]
  have harr := heightLimit_arrivals V (source d n) ω.1 (freeJumps n ω) m hu hm0
  have hfar : ∀ x, s * scale d n ≤ ‖toPt x‖ →
      heights ω.2 (source d n) ω.1 (freeJumps n ω) x = 0 := by
    intro x hx
    have h : arrivals (source d n) ω.1 (freeJumps n ω) x = 0 := by
      refine nonpos_iff_eq_zero.1 (not_lt.1 fun h => ?_)
      rw [hfree] at h
      exact absurd (hvis h) (not_lt.2 hx)
    unfold heights
    rw [h, ENat.toNat_zero, (h0 x).1, Fin.val_zero]
  have hout : ∀ x ∉ V, s * scale d n ≤ ‖toPt x‖ := by
    intro x hx
    have h : ¬ ∀ i, |x i| < (⌈(J : ℝ) * scale d n⌉₊ : ℤ) := by
      intro h
      refine hx (Fintype.mem_piFinset.2 fun i => ?_)
      have := abs_lt.1 (h i)
      rw [Finset.mem_Ioo, Pi.zero_apply]
      omega
    obtain ⟨i, hi⟩ := not_forall.1 h
    have h1 : ((⌈(J : ℝ) * scale d n⌉₊ : ℕ) : ℝ) ≤ |(x i : ℝ)| := by
      exact_mod_cast not_lt.1 hi
    have h2 : |(x i : ℝ)| ≤ ‖toPt x‖ := PiLp.norm_apply_le (toPt x) i
    have h3 := Nat.le_ceil ((J : ℝ) * scale d n)
    have h4 := mul_le_mul_of_nonneg_right hsJ hR
    linarith
  have heq : ∀ x, (heights ω.2 (source d n) ω.1 (freeJumps n ω) x : ℝ) = boxEta J n ω x := by
    intro x
    unfold boxEta
    rw [← hV]
    split_ifs with hx
    · have h : heights ω.2 (source d n) ω.1 (freeJumps n ω) x
          = (terminal V (source d n) ω x : ℕ) := by
        unfold heights terminal arrived
        rw [harr, ENat.toNat_natCast, ite_eq_left hx]
      rw [h]
    · rw [hfar x (hout x hx), Nat.cast_zero]
  exact ⟨heq, fun x hx => by rw [← heq, hfar x hx, Nat.cast_zero]⟩

/- The corner of a cell may be replaced by the point. -/
lemma heightLimit_corner {d : ℕ} {L B e c : ℝ} (hL : 0 < L) {η : Site d → ℝ}
    (hη : ∀ y, |η y| ≤ B) {F : Pt d → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F)
    (hF0 : ∀ x : Pt d, c < ‖x‖ → F x = 0) (_he : 0 ≤ e) (hdL : d / L ≤ 1)
    (hmod : ∀ x y : Pt d, ‖x - y‖ ≤ d / L → |F x - F y| ≤ e) :
    |(∫ x, η (cellOf L x) * F (L⁻¹ • toPt (cellOf L x))) - ∫ x, η (cellOf L x) * F x|
      ≤ B * e * volume.real (Metric.closedBall (0 : Pt d) (c + 1)) := by
  set K := Metric.closedBall (0 : Pt d) (c + 1) with hK
  have hB : 0 ≤ B := (abs_nonneg _).trans (hη 0)
  have hFi : Integrable F := hF.integrable_of_hasCompactSupport hFc
  have iB : Integrable fun x => η (cellOf L x) * F x :=
    Integrable.bdd_mul hFi (heightLimit_meas L η).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hη _))
  set D : Pt d → ℝ := fun x =>
    η (cellOf L x) * F (L⁻¹ • toPt (cellOf L x)) - η (cellOf L x) * F x with hD
  have hDb : ∀ x, ‖D x‖ ≤ K.indicator (fun _ => B * e) x := by
    intro x
    have hdist : ‖L⁻¹ • toPt (cellOf L x) - x‖ ≤ d / L := by
      rw [div_eq_mul_one_div]
      refine heightLimit_norm _ (one_div_pos.2 hL).le fun i => ?_
      have h : (L⁻¹ • toPt (cellOf L x) - x) i = ((⌊L * x i⌋ : ℝ) - L * x i) / L := by
        change L⁻¹ * (⌊L * x i⌋ : ℝ) - x i = _
        rw [sub_div, mul_div_cancel_left₀ _ hL.ne', inv_mul_eq_div]
      rw [h, abs_div, abs_of_pos hL]
      refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hL.le
      · linarith [Int.lt_floor_add_one (L * x i)]
      · linarith [Int.floor_le (L * x i)]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      simp only [hD]
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hη _) (hmod _ _ hdist) (abs_nonneg _) hB
    · have hx' : c + 1 < ‖x‖ := by
        rw [hK, mem_closedBall_zero_iff, not_le] at hx
        exact hx
      have h1 : F x = 0 := hF0 x (by linarith)
      have h2 : F (L⁻¹ • toPt (cellOf L x)) = 0 := by
        refine hF0 _ ?_
        have h := norm_sub_norm_le x (L⁻¹ • toPt (cellOf L x))
        rw [norm_sub_rev] at h
        linarith
      rw [Set.indicator_of_notMem hx]
      simp only [hD, h1, h2, mul_zero, sub_self, norm_zero, le_refl]
  have iK : Integrable (K.indicator fun _ : Pt d => B * e) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have iD : Integrable D := by
    refine Integrable.mono' iK ?_ (ae_of_all _ hDb)
    exact ((heightLimit_meas L fun y => η y * F (L⁻¹ • toPt y)).sub
      ((heightLimit_meas L η).mul hF.measurable)).aestronglyMeasurable
  have iA : Integrable fun x => η (cellOf L x) * F (L⁻¹ • toPt (cellOf L x)) := by
    refine (iD.add iB).congr (ae_of_all _ fun x => ?_)
    simp only [hD, Pi.add_apply, sub_add_cancel]
  rw [← integral_sub iA iB, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le iK (ae_of_all _ hDb)).trans_eq ?_
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]

end HeightStacks.Shape
