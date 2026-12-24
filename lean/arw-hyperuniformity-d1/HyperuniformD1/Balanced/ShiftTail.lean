import HyperuniformD1.Balanced.ShiftLaw
import HyperuniformD1.Common.ProductMeasure
import HyperuniformD1.Common.LeftJumps

/-!
: the tail of the flux shift. The law of the index of the `δ`-th left jump is negative binomial, so
the difference of `δ_i` from its deterministic path has centred increments with an exponential
moment. The supermartingale stopped at the first large value gives the maximal bound.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

open LeastAE

/-! ### The law of the index of a left jump -/

lemma ShiftTail_reach (δ : ℤ) :
    ∀ᵐ e ∂pinSite, ∃ q : ℤ, e q = false ∧ count e {false} q = δ := by
  filter_upwards [P1_Pinned.ae_site] with e he using he.2 δ

lemma ShiftTail_fiber (δ q : ℤ) :
    pinSite {e | leftIdx e δ = q} = pinSite {e | e q = false ∧ count e {false} q = δ} := by
  refine measure_congr ?_
  filter_upwards [ShiftTail_reach δ] with e ⟨q0, h0, hc⟩
  refine propext ⟨fun h => ?_, fun h => leftIdx_eq_of_count h.1 h.2⟩
  have : leftIdx e δ = q := h
  rw [leftIdx_eq_of_count h0 hc] at this
  subst this
  exact ⟨h0, hc⟩

/-- Reflection: the law for `-δ` is the mirror image of the law for `δ`. -/
lemma ShiftTail_reflect (δ q : ℤ) :
    pinSite {e | leftIdx e δ = q} = pinSite {e | leftIdx e (-δ) = -q} := by
  rw [ShiftTail_fiber, ShiftTail_fiber, ShiftLaw_pin_apply (measurableSet_leftJump δ q),
    ShiftLaw_pin_apply (measurableSet_leftJump (-δ) (-q))]
  have h := ShiftLaw_piece MeasurableSet.univ δ q
  simp only [Set.preimage_univ, Set.inter_univ] at h
  rw [h]

/-- The number of left jumps up to `q` as the cardinality of a set of indices. -/
lemma ShiftTail_count_card (e : ℤ → Bool) {q : ℤ} (hq : 0 ≤ q) :
    count e {false} q = ((Finset.Ioc 0 q).filter fun k => e k = false).card := by
  unfold count
  rw [Finset.Ioc_eq_empty (not_lt.2 hq), Finset.sum_empty, sub_zero, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by simp

/-- The negative binomial law. -/
lemma ShiftTail_negbin (m n : ℕ) :
    pinSite {e | e ((m : ℤ) + 1 + n) = false ∧ count e {false} ((m : ℤ) + 1 + n) = (m : ℤ) + 1}
      = ((n + m).choose m : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (n + m + 1) := by
  set q : ℤ := (m : ℤ) + 1 + n with hq
  have hq0 : (0 : ℤ) < q := by omega
  set P := (Finset.Ioo 0 q).powersetCard m with hP
  set cyl : Finset ℤ → Set (ℤ → Bool) := fun T =>
    ((Finset.Ioc 0 q : Finset ℤ) : Set ℤ).pi fun k => {decide (k ∉ insert q T)} with hcyl
  have hmem : ∀ (T : Finset ℤ) (e : ℤ → Bool), e ∈ cyl T ↔
      ∀ k ∈ Finset.Ioc 0 q, (e k = false ↔ k ∈ insert q T) := by
    intro T e
    simp only [hcyl, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
    refine forall₂_congr fun k _ => ?_
    by_cases h : k ∈ insert q T <;> cases e k <;> simp [h]
  have hfil : ∀ T ∈ P, ∀ e ∈ cyl T, ((Finset.Ioc 0 q).filter fun k => e k = false)
      = insert q T := by
    intro T hT e he
    have hsub := (Finset.mem_powersetCard.1 hT).1
    ext k
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hk, h⟩
      exact ((hmem T e).1 he k hk).1 h
    · intro hk
      have hk' : k ∈ Finset.Ioc 0 q := by
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact Finset.mem_Ioc.2 ⟨hq0, le_rfl⟩
        · have := Finset.mem_Ioo.1 (hsub hk)
          exact Finset.mem_Ioc.2 ⟨this.1, this.2.le⟩
      exact ⟨hk', ((hmem T e).1 he k hk').2 hk⟩
  have hnot : ∀ T ∈ P, q ∉ T := fun T hT h =>
    (Finset.mem_Ioo.1 ((Finset.mem_powersetCard.1 hT).1 h)).2.false
  have heq : {e : ℤ → Bool | e q = false ∧ count e {false} q = (m : ℤ) + 1}
      = ⋃ T ∈ P, cyl T := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h0, hc⟩
      set F := (Finset.Ioc 0 q).filter fun k => e k = false with hF
      have hqF : q ∈ F := Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hq0, le_rfl⟩, h0⟩
      have hcard : F.card = m + 1 := by
        rw [ShiftTail_count_card e hq0.le, ← hF] at hc
        exact_mod_cast hc
      refine ⟨F.erase q, ?_, (hmem _ _).2 fun k hk => ?_⟩
      · rw [hP, Finset.mem_powersetCard]
        refine ⟨fun k hk => ?_, ?_⟩
        · obtain ⟨hne, hkF⟩ := Finset.mem_erase.1 hk
          have := Finset.mem_Ioc.1 (Finset.mem_filter.1 hkF).1
          exact Finset.mem_Ioo.2 ⟨this.1, lt_of_le_of_ne this.2 hne⟩
        · rw [Finset.card_erase_of_mem hqF, hcard, Nat.add_sub_cancel]
      · rw [Finset.insert_erase hqF, hF, Finset.mem_filter]
        exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
    · rintro ⟨T, hT, he⟩
      have h0 : e q = false :=
        ((hmem T e).1 he q (Finset.mem_Ioc.2 ⟨hq0, le_rfl⟩)).2 (Finset.mem_insert_self _ _)
      refine ⟨h0, ?_⟩
      rw [ShiftTail_count_card e hq0.le, hfil T hT e he, Finset.card_insert_of_notMem (hnot T hT),
        (Finset.mem_powersetCard.1 hT).2]
      push_cast
      rfl
  have hdisj : (P : Set (Finset ℤ)).PairwiseDisjoint cyl := by
    intro T hT T' hT' hne
    refine Set.disjoint_left.2 fun e he he' => hne ?_
    have h := (hfil T hT e he).symm.trans (hfil T' hT' e he')
    have h2 := congrArg (fun F => F.erase q) h
    rwa [Finset.erase_insert (hnot T hT), Finset.erase_insert (hnot T' hT')] at h2
  have hmeas : ∀ T ∈ P, MeasurableSet (cyl T) := fun T _ =>
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _
  have hone : ∀ T ∈ P, pinSite (cyl T) = (2⁻¹ : ℝ≥0∞) ^ (n + m + 1) := by
    intro T _
    have h1 : ∀ k ∈ Finset.Ioc 0 q,
        (arrowPMF k).toMeasure {decide (k ∉ insert q T)} = (2⁻¹ : ℝ≥0∞) := by
      intro k hk
      have hk0 : k ≠ 0 := (Finset.mem_Ioc.1 hk).1.ne'
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      unfold arrowPMF
      rw [ite_eq_right hk0]
      refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (by simp)).1 ?_
      rw [coin_half]
      simp
    unfold pinSite
    rw [hcyl]
    simp only
    rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _,
      Finset.prod_congr rfl h1, Finset.prod_const, Int.card_Ioc]
    congr 1
    omega
  rw [heq, measure_biUnion_finset hdisj hmeas, Finset.sum_congr rfl hone, Finset.sum_const,
    nsmul_eq_mul, hP, Finset.card_powersetCard, Int.card_Ioo]
  have : (q - 0 - 1).toNat = n + m := by omega
  rw [this]

/-! ### The exponential moment -/

lemma ShiftTail_base {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    Real.exp θ < 2 ∧ 1 / (Real.exp θ * (2 - Real.exp θ)) ≤ Real.exp (4 * θ ^ 2) := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := θ) (by linarith)
  have h2 : θ ^ 2 ≤ |θ| / 4 := by
    rw [← sq_abs, sq]
    nlinarith [abs_nonneg θ]
  have h3 : |Real.exp θ - 1| ≤ 5 / 4 * |θ| := by
    have := abs_add_le (Real.exp θ - 1 - θ) θ
    rw [sub_add_cancel] at this
    linarith [abs_nonneg θ]
  have h4 : (Real.exp θ - 1) ^ 2 ≤ 25 / 16 * θ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rwa [sq_abs, mul_pow, sq_abs, show (5 / 4 : ℝ) ^ 2 = 25 / 16 by norm_num] at this
  have h5 : θ ^ 2 ≤ 1 / 16 := by linarith
  have h6 : Real.exp θ < 2 := by
    have := (abs_le.1 h3).2
    linarith
  refine ⟨h6, ?_⟩
  have h7 : Real.exp θ * (2 - Real.exp θ) = 1 - (Real.exp θ - 1) ^ 2 := by ring
  have h8 : (0 : ℝ) < 1 - (Real.exp θ - 1) ^ 2 := by linarith
  rw [h7, div_le_iff₀ h8]
  have h9 := Real.add_one_le_exp (4 * θ ^ 2)
  have h10 : 1 ≤ (4 * θ ^ 2 + 1) * (1 - (Real.exp θ - 1) ^ 2) := by
    nlinarith [sq_nonneg θ, sq_nonneg (Real.exp θ - 1)]
  exact h10.trans (mul_le_mul_of_nonneg_right h9 h8.le)

/-- The exponential moment for a positive number of left jumps. -/
lemma ShiftTail_mgf_pos (m : ℕ) {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    ∑' q : ℤ, ENNReal.ofReal (Real.exp (θ * ((q : ℝ) - 2 * ((m : ℝ) + 1))))
        * pinSite {e | leftIdx e ((m : ℤ) + 1) = q}
      ≤ ENNReal.ofReal (Real.exp (4 * θ ^ 2 * ((m : ℝ) + 1))) := by
  obtain ⟨hz2, hb⟩ := ShiftTail_base hθ
  set z := Real.exp θ with hz
  have hz0 : 0 < z := Real.exp_pos _
  set F : ℤ → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (θ * ((q : ℝ) - 2 * ((m : ℝ) + 1))))
    * pinSite {e | leftIdx e ((m : ℤ) + 1) = q} with hF
  have hinj : Function.Injective fun n : ℕ => (m : ℤ) + 1 + n := fun a b h => by
    simpa using h
  have hsupp : Function.support F ⊆ Set.range fun n : ℕ => (m : ℤ) + 1 + n := by
    intro q hq
    by_contra hr
    apply hq
    have hlt : q < (m : ℤ) + 1 := by
      by_contra h
      exact hr ⟨(q - ((m : ℤ) + 1)).toNat, by
        change (m : ℤ) + 1 + ((q - ((m : ℤ) + 1)).toNat : ℤ) = q
        omega⟩
    have h0 : {e : ℤ → Bool | e q = false ∧ count e {false} q = (m : ℤ) + 1} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun e he => ?_
      have h1 : count e {false} q ≤ max q 0 := by
        rcases le_total 0 q with h | h
        · rw [ShiftTail_count_card e h, max_eq_left h]
          have := Finset.card_filter_le (Finset.Ioc 0 q) (fun k => e k = false)
          rw [Int.card_Ioc] at this
          omega
        · rw [max_eq_right h]
          have := Least.count_mono e {false} h
          rwa [Compare.count_zero] at this
      rw [he.2] at h1
      omega
    simp only [hF, ShiftTail_fiber, h0, measure_empty, mul_zero]
  have hterm : ∀ n : ℕ, F ((m : ℤ) + 1 + n)
      = ENNReal.ofReal (((n + m).choose m : ℝ) * (z / 2) ^ n * (1 / (2 * z)) ^ (m + 1)) := by
    intro n
    have he : Real.exp (θ * ((((m : ℤ) + 1 + n : ℤ) : ℝ) - 2 * ((m : ℝ) + 1)))
        = z ^ n * (z ^ (m + 1))⁻¹ := by
      rw [hz, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    simp only [hF, ShiftTail_fiber, ShiftTail_negbin, he]
    rw [h2, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow, div_pow, one_pow, mul_pow, inv_pow, add_assoc n m 1, pow_add]
    field_simp
    ring
  have hr : ‖z / 2‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    linarith
  have hs : Summable fun n : ℕ => ((n + m).choose m : ℝ) * (z / 2) ^ n
      * (1 / (2 * z)) ^ (m + 1) :=
    (summable_choose_mul_geometric_of_norm_lt_one m hr).mul_right _
  change ∑' q, F q ≤ _
  rw [← hinj.tsum_eq hsupp, tsum_congr hterm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs, tsum_mul_right,
    tsum_choose_mul_geometric_of_norm_lt_one m hr]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 1 / (1 - z / 2) ^ (m + 1) * (1 / (2 * z)) ^ (m + 1)
      = (1 / (z * (2 - z))) ^ (m + 1) := by
    rw [← one_div_pow, ← mul_pow]
    congr 1
    have : (2 : ℝ) - z ≠ 0 := by linarith
    field_simp
  rw [h3]
  refine (pow_le_pow_left₀ (div_nonneg zero_le_one (mul_nonneg hz0.le (by linarith))) hb
    (m + 1)).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The index of the `δ`-th left jump minus `2δ` has a centred exponential moment. -/
lemma ShiftTail_mgf (δ : ℤ) {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    ∫⁻ e, ENNReal.ofReal (Real.exp (θ * ((leftIdx e δ : ℝ) - 2 * δ))) ∂pinSite
      ≤ ENNReal.ofReal (Real.exp (4 * θ ^ 2 * |(δ : ℝ)|)) := by
  have hlaw : ∀ (d : ℤ) (F : ℤ → ℝ≥0∞),
      ∫⁻ e, F (leftIdx e d) ∂pinSite = ∑' q : ℤ, F q * pinSite {e | leftIdx e d = q} := by
    intro d F
    rw [← lintegral_map (measurable_of_countable F) (measurable_leftIdx d), lintegral_countable']
    refine tsum_congr fun q => ?_
    rw [Measure.map_apply (measurable_leftIdx d) (measurableSet_singleton q)]
    rfl
  rw [hlaw δ fun q => ENNReal.ofReal (Real.exp (θ * ((q : ℝ) - 2 * δ)))]
  rcases lt_trichotomy δ 0 with hδ | rfl | hδ
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, δ = -((m : ℤ) + 1) := ⟨(-δ - 1).toNat, by omega⟩
    have h := ShiftTail_mgf_pos m (θ := -θ) (by rwa [abs_neg])
    have habs : |((-((m : ℤ) + 1) : ℤ) : ℝ)| = (m : ℝ) + 1 := by
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [habs, ← (Equiv.neg ℤ).tsum_eq]
    rw [neg_sq] at h
    refine le_of_eq_of_le (tsum_congr fun q => ?_) h
    rw [Equiv.neg_apply, ShiftTail_reflect, neg_neg, neg_neg]
    congr 3
    push_cast
    ring
  · have h0 : ∀ᵐ e ∂pinSite, leftIdx e 0 = 0 := by
      filter_upwards [P1_Pinned.ae_site] with e he
      exact leftIdx_eq_of_count he.1 (Compare.count_zero _ _)
    rw [← hlaw 0 fun q => ENNReal.ofReal (Real.exp (θ * ((q : ℝ) - 2 * ((0 : ℤ) : ℝ))))]
    refine le_of_eq ((lintegral_congr_ae (g := fun _ => 1) ?_).trans (by simp))
    filter_upwards [h0] with e he
    simp [he]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, δ = (m : ℤ) + 1 := ⟨(δ - 1).toNat, by omega⟩
    have habs : |(((m : ℤ) + 1 : ℤ) : ℝ)| = (m : ℝ) + 1 := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
    rw [habs]
    refine le_of_eq_of_le (tsum_congr fun q => ?_) (ShiftTail_mgf_pos m hθ)
    push_cast
    rfl

/-! ### The stopped supermartingale -/

/-- `δ_{i+1}` minus its deterministic path. -/
noncomputable def ShiftTail_D (h h' : ℤ → ℤ) (u d j : ℤ) (e : ℤ → ℤ → Bool) (i : ℕ) : ℤ :=
  ShiftLaw_dl h h' u d j e i - traj h h' u d j i

lemma ShiftTail_D_succ (h h' : ℤ → ℤ) (u d j : ℤ) (e : ℤ → ℤ → Bool) (i : ℕ) :
    ShiftTail_D h h' u d j e (i + 1)
      = leftIdx (e (u + i + 1)) (ShiftLaw_dl h h' u d j e i)
          - 2 * ShiftLaw_dl h h' u d j e i + ShiftTail_D h h' u d j e i := by
  have ht : traj h h' u d j (i + 1) = traj h h' u d j i + fluxAt h h' u j (i + 1) := by
    unfold traj
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le i), add_assoc]
  simp only [ShiftTail_D, ShiftLaw_dl, ht]
  ring

open Classical in
/-- The exponential of the difference, frozen once it has left `[-U, U]`. -/
noncomputable def ShiftTail_Phi (h h' : ℤ → ℤ) (u d j : ℤ) (θ c U : ℝ) (e : ℤ → ℤ → Bool) :
    ℕ → ℝ≥0∞
  | 0 => 1
  | i + 1 => ShiftTail_Phi h h' u d j θ c U e i *
      (if ∃ k ≤ i, U < |(ShiftTail_D h h' u d j e k : ℝ)| then 1
      else ENNReal.ofReal (Real.exp (θ * ((leftIdx (e (u + i + 1))
          (ShiftLaw_dl h h' u d j e i) : ℝ) - 2 * ShiftLaw_dl h h' u d j e i) - c)))

lemma ShiftTail_meas_D (h h' : ℤ → ℤ) (u d j : ℤ) (i : ℕ) :
    Measurable fun e => (ShiftTail_D h h' u d j e i : ℝ) :=
  (measurable_of_countable fun z : ℤ => (z : ℝ)).comp ((ShiftLaw_meas_dl h h' u d j i).sub_const _)

lemma ShiftTail_meas_Phi (h h' : ℤ → ℤ) (u d j : ℤ) (θ c U : ℝ) (i : ℕ) :
    Measurable fun e => ShiftTail_Phi h h' u d j θ c U e i := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have hS : MeasurableSet {e | ∃ k ≤ i, U < |(ShiftTail_D h h' u d j e k : ℝ)|} := by
      have : {e | ∃ k ≤ i, U < |(ShiftTail_D h h' u d j e k : ℝ)|}
          = ⋃ k ∈ Set.Iic i, {e | U < |(ShiftTail_D h h' u d j e k : ℝ)|} := by
        ext e
        simp
      rw [this]
      exact MeasurableSet.biUnion (Set.to_countable _) fun k _ =>
        measurableSet_lt measurable_const (ShiftTail_meas_D h h' u d j k).norm
    have hcast : Measurable fun z : ℤ => (z : ℝ) := measurable_of_countable _
    have h1 : Measurable fun e => (leftIdx (e (u + i + 1)) (ShiftLaw_dl h h' u d j e i) : ℝ) :=
      hcast.comp (ShiftLaw_meas_leftIdx' (measurable_pi_apply _) (ShiftLaw_meas_dl h h' u d j i))
    have h2 : Measurable fun e => (ShiftLaw_dl h h' u d j e i : ℝ) :=
      hcast.comp (ShiftLaw_meas_dl h h' u d j i)
    simp only [ShiftTail_Phi]
    refine ih.mul (Measurable.ite hS measurable_const ?_)
    exact (((h1.sub (h2.const_mul 2)).const_mul θ).sub_const c).exp.ennreal_ofReal

lemma ShiftTail_Phi_congr (h h' : ℤ → ℤ) (u d j : ℤ) (θ c U : ℝ) {e e' : ℤ → ℤ → Bool} (i : ℕ)
    (he : ∀ s ≤ u + i, e s = e' s) :
    ShiftTail_Phi h h' u d j θ c U e i = ShiftTail_Phi h h' u d j θ c U e' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := ih fun s hs => he s (by push_cast; omega)
    have h2 : ∀ k ≤ i, ShiftLaw_dl h h' u d j e k = ShiftLaw_dl h h' u d j e' k :=
      fun k hk => ShiftLaw_dl_congr h h' u d j k fun s hs => he s (by push_cast; omega)
    have h3 := he (u + i + 1) (by push_cast; omega)
    have h4 : (∃ k ≤ i, U < |(ShiftTail_D h h' u d j e k : ℝ)|)
        ↔ ∃ k ≤ i, U < |(ShiftTail_D h h' u d j e' k : ℝ)| := by
      refine exists_congr fun k => and_congr_right fun hk => ?_
      unfold ShiftTail_D
      rw [h2 k hk]
    simp only [ShiftTail_Phi, h1, h2 i le_rfl, h3, h4]

/-- The expectation does not exceed one. -/
lemma ShiftTail_lintegral (h h' : ℤ → ℤ) (u d j : ℤ) {θ U V : ℝ} (hθ : |θ| ≤ 1 / 4) (n : ℕ)
    (hV : ∀ i ≤ n, |(traj h h' u d j i : ℝ)| ≤ V) :
    ∀ i ≤ n, ∫⁻ e, ShiftTail_Phi h h' u d j θ (4 * θ ^ 2 * (V + U)) U e i
      ∂(Measure.infinitePi fun _ : ℤ => pinSite) ≤ 1 := by
  set c := 4 * θ ^ 2 * (V + U) with hc
  set μ := Measure.infinitePi fun _ : ℤ => pinSite with hμ
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    infer_instance
  intro i
  induction i with
  | zero =>
    intro _
    simp [ShiftTail_Phi]
  | succ i ih =>
    intro hi
    have hR := measurePreserving_update_infinitePi pinSite (u + i + 1)
    have hm := ShiftTail_meas_Phi h h' u d j θ c U (i + 1)
    conv_lhs => rw [hμ, ← hR.map_eq, ← hμ]
    have hmc : Measurable fun p : (ℤ → ℤ → Bool) × (ℤ → Bool) =>
        ShiftTail_Phi h h' u d j θ c U (Function.update p.1 (u + i + 1) p.2) (i + 1) :=
      hm.comp hR.measurable
    rw [lintegral_map hm hR.measurable, lintegral_prod _ hmc.aemeasurable]
    refine le_trans (lintegral_mono fun e => ?_) (ih (Nat.le_of_succ_le hi))
    have hne : ∀ (x : ℤ → Bool), ∀ s ≤ u + i, Function.update e (u + i + 1) x s = e s :=
      fun x s hs => Function.update_of_ne (by omega) _ _
    have hdl : ∀ x, ∀ k ≤ i, ShiftLaw_dl h h' u d j (Function.update e (u + i + 1) x) k
        = ShiftLaw_dl h h' u d j e k := fun x k hk =>
      ShiftLaw_dl_congr h h' u d j k fun s hs => hne x s (by omega)
    have hst : ∀ x, (∃ k ≤ i,
          U < |(ShiftTail_D h h' u d j (Function.update e (u + i + 1) x) k : ℝ)|)
        ↔ ∃ k ≤ i, U < |(ShiftTail_D h h' u d j e k : ℝ)| := by
      intro x
      refine exists_congr fun k => and_congr_right fun hk => ?_
      unfold ShiftTail_D
      rw [hdl x k hk]
    have hrw : ∀ x, ShiftTail_Phi h h' u d j θ c U (Function.update e (u + i + 1) x) (i + 1)
        = ShiftTail_Phi h h' u d j θ c U e i *
          (if ∃ k ≤ i, U < |(ShiftTail_D h h' u d j e k : ℝ)| then 1
          else ENNReal.ofReal (Real.exp (θ * ((leftIdx x (ShiftLaw_dl h h' u d j e i) : ℝ)
              - 2 * ShiftLaw_dl h h' u d j e i) - c))) := by
      intro x
      simp only [ShiftTail_Phi, ShiftTail_Phi_congr h h' u d j θ c U i (hne x), hst x,
        hdl x i le_rfl, Function.update_self]
    simp only [hrw]
    have hW : ∫⁻ x, (if ∃ k ≤ i, U < |(ShiftTail_D h h' u d j e k : ℝ)| then 1
        else ENNReal.ofReal (Real.exp (θ * ((leftIdx x (ShiftLaw_dl h h' u d j e i) : ℝ)
            - 2 * ShiftLaw_dl h h' u d j e i) - c))) ∂pinSite ≤ 1 := by
      split_ifs with hs
      · simp
      set δ := ShiftLaw_dl h h' u d j e i with hδ
      have hD : |(ShiftTail_D h h' u d j e i : ℝ)| ≤ U := not_lt.1 fun h => hs ⟨i, le_rfl, h⟩
      have hδle : |(δ : ℝ)| ≤ V + U := by
        have e1 : (δ : ℝ) = (traj h h' u d j i : ℝ) + (ShiftTail_D h h' u d j e i : ℝ) := by
          unfold ShiftTail_D
          rw [← hδ]
          push_cast
          ring
        rw [e1]
        exact (abs_add_le _ _).trans (add_le_add (hV i (Nat.le_of_succ_le hi)) hD)
      have e2 : ∀ x : ℤ → Bool, ENNReal.ofReal (Real.exp (θ * ((leftIdx x δ : ℝ) - 2 * δ) - c))
          = ENNReal.ofReal (Real.exp (θ * ((leftIdx x δ : ℝ) - 2 * δ)))
            * ENNReal.ofReal (Real.exp (-c)) := fun x => by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_eq_add_neg]
      simp only [e2]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' (ShiftTail_mgf δ hθ) le_rfl).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.ofReal_le_one,
        Real.exp_le_one_iff, hc]
      have := mul_le_mul_of_nonneg_left hδle (by positivity : (0 : ℝ) ≤ 4 * θ ^ 2)
      linarith
    have hmW : Measurable fun x : ℤ → Bool =>
        (if ∃ k ≤ i, U < |(ShiftTail_D h h' u d j e k : ℝ)| then (1 : ℝ≥0∞)
        else ENNReal.ofReal (Real.exp (θ * ((leftIdx x (ShiftLaw_dl h h' u d j e i) : ℝ)
            - 2 * ShiftLaw_dl h h' u d j e i) - c))) := by
      split_ifs
      · exact measurable_const
      have h1 : Measurable fun x : ℤ → Bool => (leftIdx x (ShiftLaw_dl h h' u d j e i) : ℝ) :=
        (measurable_of_countable fun z : ℤ => (z : ℝ)).comp (measurable_leftIdx _)
      exact (((h1.sub_const _).const_mul θ).sub_const c).exp.ennreal_ofReal
    rw [lintegral_const_mul _ hmW]
    exact mul_le_of_le_one_right' hW

/-- Up to the first exit the value is the exponential itself, and then it stays. -/
lemma ShiftTail_Phi_eq (h h' : ℤ → ℤ) (u d j : ℤ) (θ c U : ℝ) (e : ℤ → ℤ → Bool) (i : ℕ)
    (hi : ∀ k < i, |(ShiftTail_D h h' u d j e k : ℝ)| ≤ U) :
    ShiftTail_Phi h h' u d j θ c U e i
      = ENNReal.ofReal (Real.exp (θ * (ShiftTail_D h h' u d j e i : ℝ) - c * i)) := by
  induction i with
  | zero =>
    have h0 : ShiftTail_D h h' u d j e 0 = 0 := by
      simp [ShiftTail_D, ShiftLaw_dl, traj]
    simp [ShiftTail_Phi, h0]
  | succ i ih =>
    have hs : ¬ ∃ k ≤ i, U < |(ShiftTail_D h h' u d j e k : ℝ)| := by
      rintro ⟨k, hk, h⟩
      exact (hi k (Nat.lt_succ_of_le hk)).not_gt h
    simp only [ShiftTail_Phi]
    rw [ite_eq_right hs, ih fun k hk => hi k (Nat.lt_succ_of_lt hk),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ShiftTail_D_succ]
    congr 2
    push_cast
    ring

lemma ShiftTail_Phi_stop (h h' : ℤ → ℤ) (u d j : ℤ) (θ c U : ℝ) (e : ℤ → ℤ → Bool) (τ n : ℕ)
    (hτ : U < |(ShiftTail_D h h' u d j e τ : ℝ)|) (hn : τ ≤ n) :
    ShiftTail_Phi h h' u d j θ c U e n = ShiftTail_Phi h h' u d j θ c U e τ := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    simp only [ShiftTail_Phi]
    rw [ite_eq_left ⟨τ, hn, hτ⟩, mul_one, ih]

/-- The maximal bound for one choice of the parameter. -/
lemma ShiftTail_max (h h' : ℤ → ℤ) (u d j : ℤ) {θ U V : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 4)
    (n : ℕ) (hV : ∀ i ≤ n, |(traj h h' u d j i : ℝ)| ≤ V) (hU : 0 ≤ U) :
    (Measure.infinitePi fun _ : ℤ => pinSite)
        {e | ∃ i ≤ n, U < |(ShiftTail_D h h' u d j e i : ℝ)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(θ * U - 4 * θ ^ 2 * (V + U) * n))) := by
  set c := 4 * θ ^ 2 * (V + U) with hc
  set μ := Measure.infinitePi fun _ : ℤ => pinSite with hμ
  set L := θ * U - c * n with hL
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV 0 (Nat.zero_le _))
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (by positivity) (add_nonneg hV0 hU)
  set Φ : ℝ → (ℤ → ℤ → Bool) → ℝ≥0∞ := fun s e => ShiftTail_Phi h h' u d j s c U e n with hΦ
  have hsub : {e | ∃ i ≤ n, U < |(ShiftTail_D h h' u d j e i : ℝ)|}
      ⊆ {e | ENNReal.ofReal (Real.exp L) ≤ Φ θ e + Φ (-θ) e} := by
    intro e he
    classical
    have hex : ∃ i, i ≤ n ∧ U < |(ShiftTail_D h h' u d j e i : ℝ)| := he
    obtain ⟨hτn, hτ⟩ := Nat.find_spec hex
    set τ := Nat.find hex with hτdef
    have hbefore : ∀ k < τ, |(ShiftTail_D h h' u d j e k : ℝ)| ≤ U := fun k hk =>
      not_lt.1 fun h => Nat.find_min hex hk ⟨by omega, h⟩
    have hval : ∀ s : ℝ, s * (ShiftTail_D h h' u d j e τ : ℝ)
          = θ * |(ShiftTail_D h h' u d j e τ : ℝ)| → ENNReal.ofReal (Real.exp L) ≤ Φ s e := by
      intro s hs
      simp only [hΦ]
      rw [ShiftTail_Phi_stop h h' u d j s c U e τ n hτ hτn,
        ShiftTail_Phi_eq h h' u d j s c U e τ hbefore, hs]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 := mul_le_mul_of_nonneg_left hτ.le hθ0
      have h2 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hτn) hc0
      rw [hL]
      linarith
    change ENNReal.ofReal (Real.exp L) ≤ Φ θ e + Φ (-θ) e
    rcases le_total 0 (ShiftTail_D h h' u d j e τ : ℝ) with hs | hs
    · exact (hval θ (by rw [abs_of_nonneg hs])).trans le_self_add
    · exact (hval (-θ) (by rw [abs_of_nonpos hs]; ring)).trans le_add_self
  have hint : ∫⁻ e, (Φ θ e + Φ (-θ) e) ∂μ ≤ 2 := by
    have hm : ∀ s, Measurable (Φ s) := fun s => ShiftTail_meas_Phi h h' u d j s c U n
    rw [lintegral_add_left (hm θ), ← one_add_one_eq_two]
    refine add_le_add ?_ ?_
    · exact ShiftTail_lintegral h h' u d j (by rwa [abs_of_nonneg hθ0]) n hV n le_rfl
    · have := ShiftTail_lintegral h h' u d j (θ := -θ) (U := U) (V := V)
        (by rwa [abs_neg, abs_of_nonneg hθ0]) n hV n le_rfl
      rwa [neg_sq] at this
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ) (f := fun e => Φ θ e + Φ (-θ) e)
    ((ShiftTail_meas_Phi h h' u d j θ c U n).add
      (ShiftTail_meas_Phi h h' u d j (-θ) c U n)).aemeasurable (ENNReal.ofReal (Real.exp L))
  have h2 : ENNReal.ofReal (Real.exp L) * μ {e | ∃ i ≤ n, U < |(ShiftTail_D h h' u d j e i : ℝ)|}
      ≤ 2 := (mul_le_mul' le_rfl (measure_mono hsub)).trans (hmk.trans hint)
  have h3 : ENNReal.ofReal (2 * Real.exp (-L)) * ENNReal.ofReal (Real.exp L) = 2 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one, ENNReal.ofReal_ofNat]
  refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (Real.exp L))
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).1 (h2.trans_eq ?_)
  rw [mul_comm, h3]

theorem ShiftTail_holds : ShiftTail := by
  refine ⟨32, by norm_num, fun lam _ h h' u n d j V hV t ht => ?_⟩
  set U := 32 * (Real.sqrt (n * t * V) + n * t) with hU
  have hev : {ω : LineEnv | ∃ i ≤ n, U < |(dlt h h' u d j ω i : ℝ) - traj h h' u d j i|}
      = {e | ∃ i ≤ n, U < |(ShiftTail_D h h' u d j e i : ℝ)|} ×ˢ Set.univ := by
    ext ω
    simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq, ShiftTail_D,
      ShiftLaw_dlt_eq, Int.cast_sub]
  have : IsProbabilityMeasure (coin (lam / (1 + lam))).toMeasure := inferInstance
  have hlaw : lawLeft lam
        {ω | ∃ i ≤ n, U < |(dlt h h' u d j ω i : ℝ) - traj h h' u d j i|}
      = (Measure.infinitePi fun _ : ℤ => pinSite)
        {e | ∃ i ≤ n, U < |(ShiftTail_D h h' u d j e i : ℝ)|} := by
    rw [hev]
    unfold lawLeft
    rw [Measure.prod_prod, measure_univ, mul_one]
    rfl
  rw [hlaw]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have h0 : {e | ∃ i ≤ n, U < |(ShiftTail_D h h' u d j e i : ℝ)|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨i, hi, hlt⟩ := he
      have hi0 : i = 0 := by omega
      have hD : ShiftTail_D h h' u d j e 0 = 0 := by simp [ShiftTail_D, ShiftLaw_dl, traj]
      have hU0 : U = 0 := by simp [hU, hn]
      rw [hi0, hD, hU0] at hlt
      simp at hlt
    rw [h0, measure_empty]
    exact bot_le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV 0 (Nat.zero_le _))
  set s := Real.sqrt (n * t * V) with hs
  set m := (n : ℝ) * t with hm
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hm1 : 1 ≤ m := one_le_mul_of_one_le_of_one_le hn1 ht
  have hs2 : s ^ 2 = m * V := Real.sq_sqrt (by positivity)
  have hU0 : 0 < U := by
    rw [hU]
    linarith
  have hVU : 0 < V + U := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set θ := U / (8 * n * (V + U)) with hθ
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    positivity
  have hθ4 : θ ≤ 1 / 4 := by
    rw [hθ, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn1 hVU.le]
  refine (ShiftTail_max h h' u d j hθ0 hθ4 n hV hU0.le).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
  have hL : θ * U - 4 * θ ^ 2 * (V + U) * n = U ^ 2 / (16 * n * (V + U)) := by
    rw [hθ]
    field_simp
    ring
  rw [hL, le_div_iff₀ (by positivity)]
  have e1 : t * (16 * n * (V + U)) = 16 * (m * V) + 16 * m * U := by
    rw [hm]
    ring
  rw [e1, ← hs2, hU]
  nlinarith [mul_nonneg hs0 (le_trans zero_le_one hm1), sq_nonneg s, sq_nonneg m]

end ArwHyper
