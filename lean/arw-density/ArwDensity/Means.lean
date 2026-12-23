import ArwDensity.OneSite
/-
One-site means and mean densities on boxes and cubes.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ}

/-- Every finite set lies in a box. -/
lemma exists_subset_box (W : Finset (Site d)) : ∃ n : ℕ, W ⊆ box d n := by
  refine ⟨W.sup fun x => Finset.univ.sup fun i => (x i).natAbs, fun x hx => ?_⟩
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have h1 : (x i).natAbs ≤ W.sup fun x => Finset.univ.sup fun i => (x i).natAbs :=
    le_trans (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i))
      (Finset.le_sup (f := fun x : Site d => Finset.univ.sup fun i => (x i).natAbs) hx)
  omega

/-- Far from the boundary the one-site probability is near the density. -/
lemma oneSite_near (p : (V : Finset (Site d)) → (V → Bool) → ℝ) (hp : Family d p)
    (μ : Measure (Site d → Bool)) (hμ : IsLocalLimit d p μ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ (V : Finset (Site d)) (x : V),
      (∀ y ∈ box d R, (x : Site d) + y ∈ V) → |oneSite d p V x - dens d μ| < ε := by
  intro ε hε
  obtain ⟨V0, hV0⟩ := Metric.tendsto_atTop.mp (tendsto_cylP_zero p μ hμ) ε hε
  obtain ⟨R, hR⟩ := exists_subset_box V0
  refine ⟨R, fun V x hx => ?_⟩
  have hbox : box d R ⊆ shift d (-(x : Site d)) V := fun y hy => by
    refine Finset.mem_map.mpr ⟨(x : Site d) + y, hx y hy, ?_⟩
    show (x : Site d) + y + -(x : Site d) = y
    abel
  have h0 : (0 : Site d) ∈ shift d (-(x : Site d)) V :=
    Finset.mem_map.mpr ⟨x, x.2, show (x : Site d) + -(x : Site d) = 0 by abel⟩
  let e : V ≃ shift d (-(x : Site d)) V :=
    (Equiv.addRight (-(x : Site d))).subtypeEquiv fun a => (Finset.mem_map' _).symm
  have hex : e x = ⟨0, h0⟩ :=
    Subtype.ext (show (x : Site d) + -(x : Site d) = 0 by abel)
  have htr : oneSite d p (shift d (-(x : Site d)) V) ⟨0, h0⟩ = oneSite d p V x := by
    unfold oneSite
    refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun y => ?_
    have hc : (Equiv.arrowCongr e.symm (Equiv.refl Bool)) y = y ∘ e := rfl
    rw [hc, Function.comp_apply, hex]
    exact if_congr Iff.rfl (hp.cov (-(x : Site d)) V y) rfl
  have h := hV0 (shift d (-(x : Site d)) V) (hR.trans hbox)
  rwa [Real.dist_eq, cylP_zero p _ h0, htr] at h

lemma meanCount_eq_sum_oneSite (p : (V : Finset (Site d)) → (V → Bool) → ℝ)
    (V : Finset (Site d)) : meanCount (p V) = ∑ x : V, oneSite d p V x := by
  unfold meanCount oneSite occ
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The sites of `V` around which the whole box of radius `R` lies in `V`. -/
def inner (d R : ℕ) (V : Finset (Site d)) : Finset (Site d) :=
  V.filter fun x => ∀ y ∈ box d R, x + y ∈ V

/-- Averaging along sets whose boundary layers are negligible. -/
lemma mean_of_inner (p : (V : Finset (Site d)) → (V → Bool) → ℝ) (hp : Family d p)
    (μ : Measure (Site d → Bool)) (hμ : IsLocalLimit d p μ) (A : ℕ → Finset (Site d))
    (hne : ∀ᶠ n in atTop, (A n).Nonempty)
    (hshare : ∀ R : ℕ,
      Tendsto (fun n => ((inner d R (A n)).card : ℝ) / ((A n).card : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n => meanCount (p (A n)) / ((A n).card : ℝ)) atTop (𝓝 (dens d μ)) := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hm0 : 0 ≤ dens d μ := measureReal_nonneg
  have hm1 : dens d μ ≤ 1 := measureReal_le_one
  have h01 : ∀ (V : Finset (Site d)) (x : V), 0 ≤ oneSite d p V x ∧ oneSite d p V x ≤ 1 := by
    intro V x
    unfold oneSite
    constructor
    · refine Finset.sum_nonneg fun y _ => ?_
      split
      · exact hp.nonneg _ _
      · exact le_rfl
    · rw [← hp.sum_one V]
      refine Finset.sum_le_sum fun y _ => ?_
      split
      · exact le_rfl
      · exact hp.nonneg _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := oneSite_near p hp μ hμ (ε / 2) (half_pos hε)
  refine eventually_atTop.mp ?_
  filter_upwards [hne, (hshare R).eventually_const_lt (show 1 - ε / 4 < 1 by linarith)]
    with n hn hs
  have hc : (0 : ℝ) < ((A n).card : ℝ) := by exact_mod_cast hn.card_pos
  have hsub : inner d R (A n) ⊆ A n := Finset.filter_subset _ _
  rw [lt_div_iff₀ hc] at hs
  have hterm : ∀ x : A n, |oneSite d p (A n) x - dens d μ|
      ≤ ε / 2 + (1 - if (x : Site d) ∈ inner d R (A n) then 1 else 0) := by
    intro x
    by_cases hx : (x : Site d) ∈ inner d R (A n)
    · rw [ite_eq_left hx]
      have := hR (A n) x (Finset.mem_filter.mp hx).2
      linarith
    · rw [ite_eq_right hx]
      have h1 := h01 (A n) x
      have : |oneSite d p (A n) x - dens d μ| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      linarith
  have htot : ∑ x : A n, (ε / 2 + (1 - if (x : Site d) ∈ inner d R (A n) then (1 : ℝ) else 0))
      = ((A n).card : ℝ) * (ε / 2) + (((A n).card : ℝ) - ((inner d R (A n)).card : ℝ)) := by
    rw [Finset.sum_coe_sort (A n)
      (fun x => ε / 2 + (1 - if x ∈ inner d R (A n) then (1 : ℝ) else 0)),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hsub]
    simp
  have hsum : |∑ x : A n, (oneSite d p (A n) x - dens d μ)|
      ≤ ((A n).card : ℝ) * (ε / 2) + (((A n).card : ℝ) - ((inner d R (A n)).card : ℝ)) :=
    htot ▸ le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => hterm x)
  have heq : meanCount (p (A n)) / ((A n).card : ℝ) - dens d μ
      = (∑ x : A n, (oneSite d p (A n) x - dens d μ)) / ((A n).card : ℝ) := by
    rw [meanCount_eq_sum_oneSite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    field_simp
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hc, div_lt_iff₀ hc]
  nlinarith

/-- The `d`-th power of the share of a side which remains after removing a fixed length. -/
lemma tendsto_side_share (d C : ℕ) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => (((s n : ℝ) - C) / (s n : ℝ)) ^ d) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n => (C : ℝ) / (s n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)).comp hs
  have h1 := (h0.const_sub 1).pow d
  rw [sub_zero, one_pow] at h1
  refine h1.congr' ?_
  filter_upwards [hs.eventually_ge_atTop 1] with n hn
  have : (s n : ℝ) ≠ 0 := by
    have : 0 < s n := hn
    positivity
  rw [sub_div, div_self this]

/-- The inner sites have asymptotically full share if the sets have `s n ^ d` sites and at
least `(s n - C) ^ d` of them are inner. -/
lemma inner_share_of_side (R C : ℕ) (A : ℕ → Finset (Site d)) (s : ℕ → ℕ)
    (hs : Tendsto s atTop atTop) (hA : ∀ n, (A n).card = s n ^ d)
    (hI : ∀ n, C ≤ s n → (s n - C) ^ d ≤ (inner d R (A n)).card) :
    Tendsto (fun n => ((inner d R (A n)).card : ℝ) / ((A n).card : ℝ)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_side_share d C s hs)
    tendsto_const_nhds ?_ (Eventually.of_forall fun n => ?_)
  · filter_upwards [hs.eventually_ge_atTop C] with n hn
    have h : (((s n - C) ^ d : ℕ) : ℝ) ≤ ((inner d R (A n)).card : ℝ) := by
      exact_mod_cast hI n hn
    rw [Nat.cast_pow, Nat.cast_sub hn] at h
    rw [div_pow, hA n, Nat.cast_pow]
    exact div_le_div_of_nonneg_right h (by positivity)
  · refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

lemma card_box (n : ℕ) : (box d n).card = (2 * n + 1) ^ d := by
  simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

lemma inner_share_box (R : ℕ) :
    Tendsto (fun n => ((inner d R (box d n)).card : ℝ) / ((box d n).card : ℝ))
      atTop (𝓝 1) := by
  refine inner_share_of_side R (2 * R) (box d) (fun n => 2 * n + 1)
    (tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id) card_box
    fun n hn => ?_
  have hRn : R ≤ n := by omega
  rw [show 2 * n + 1 - 2 * R = 2 * (n - R) + 1 by omega, ← card_box]
  refine Finset.card_le_card fun x hx => ?_
  have hx' := fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  refine Finset.mem_filter.mpr ⟨?_, fun y hy => ?_⟩
  · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have := hx' i
    omega
  · have hy' := fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have := hx' i
    have := hy' i
    rw [Pi.add_apply]
    omega

lemma inner_share_cube (R : ℕ) :
    Tendsto (fun w => ((inner d R (cube d w)).card : ℝ) / ((cube d w).card : ℝ))
      atTop (𝓝 1) := by
  refine inner_share_of_side R (2 * R) (cube d) (fun w => w) tendsto_id (fun w => ?_)
    fun w hw => ?_
  · simp [cube, Fintype.card_piFinset, Int.card_Ico]
  · have hcard : (Fintype.piFinset fun _ : Fin d => Finset.Ico (R : ℤ) ((w : ℤ) - R)).card
        = (w - 2 * R) ^ d := by
      simp only [Fintype.card_piFinset, Int.card_Ico, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      omega
    rw [← hcard]
    refine Finset.card_le_card fun x hx => ?_
    have hx' := fun i => Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
    refine Finset.mem_filter.mpr ⟨?_, fun y hy => ?_⟩
    · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr ?_
      have := hx' i
      omega
    · have hy' := fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr ?_
      have := hx' i
      have := hy' i
      rw [Pi.add_apply]
      omega

lemma mean_box (p : (V : Finset (Site d)) → (V → Bool) → ℝ) (hp : Family d p)
    (μ : Measure (Site d → Bool)) (hμ : IsLocalLimit d p μ) (_hd : 1 ≤ d) :
    Tendsto (fun n => meanCount (p (box d n)) / ((box d n).card : ℝ)) atTop (𝓝 (dens d μ)) :=
  mean_of_inner p hp μ hμ (box d) (Eventually.of_forall fun n => ⟨_, (origin d n).2⟩)
    inner_share_box

lemma mean_cube (p : (V : Finset (Site d)) → (V → Bool) → ℝ) (hp : Family d p)
    (μ : Measure (Site d → Bool)) (hμ : IsLocalLimit d p μ) (_hd : 1 ≤ d) :
    Tendsto (fun w => meanCount (p (cube d w)) / ((cube d w).card : ℝ)) atTop
      (𝓝 (dens d μ)) := by
  refine mean_of_inner p hp μ hμ (cube d) ?_ inner_share_cube
  filter_upwards [eventually_ge_atTop 1] with w hw
  exact ⟨0, Fintype.mem_piFinset.mpr fun _ => Finset.mem_Ico.mpr
    ⟨le_rfl, show (0 : ℤ) < w by omega⟩⟩

end ArwDensity

#print axioms ArwDensity.exists_subset_box
#print axioms ArwDensity.oneSite_near
#print axioms ArwDensity.meanCount_eq_sum_oneSite
#print axioms ArwDensity.mean_of_inner
#print axioms ArwDensity.inner_share_box
#print axioms ArwDensity.inner_share_cube
#print axioms ArwDensity.mean_box
#print axioms ArwDensity.mean_cube
