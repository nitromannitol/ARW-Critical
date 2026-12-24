/-
Lemmas for the assembly of the theorem on a point source: the odometer of the whole lattice, the
integer part of the `d`-th root, exponential bounds in it, and the sites which have been toppled.
-/
import ArwPoint.PiecesB
import ArwPoint.BoxFinite
import ArwPoint.TupleBalance
import ArwPoint.GreenBox

open Filter MeasureTheory ArwMonotonicity ArwDensity ArwStacks
open scoped ENNReal Topology

namespace ArwPoint

variable {d : ℕ}

/-- If enlarging `B` does not change the odometer then it is the odometer of the lattice. -/
lemma odometer_eq_odoV {B : Finset (Site d)} {ω : Stacks d} {x : Site d}
    (h : ∀ W : Finset (Site d), B ⊆ W → odoV d W ω x = odoV d B ω x) :
    odometer d ω x = odoV d B ω x := by
  refine le_antisymm (iSup_le fun V => ?_) (le_iSup (fun V => odoV d V ω x) B)
  exact (odoV_mono Finset.subset_union_left ω x).trans (h (V ∪ B) Finset.subset_union_right).le

lemma supNorm_le_norm (y : Site d) : (supNorm y : ℝ) ≤ ‖toE d y‖ := by
  refine (Nat.le_floor_iff (norm_nonneg _)).1 (Finset.sup_le fun k _ => Nat.le_floor ?_)
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact PiLp.norm_apply_le (toE d y) k

lemma lt_norm_of_notMem_nbox {L : ℕ} {y : Site d} (hy : y ∉ nbox (0 : Site d) L) :
    (L : ℝ) < ‖toE d y‖ := by
  rw [nbox_eq_box, mem_box_iff_supNorm, not_le] at hy
  exact lt_of_lt_of_le (by exact_mod_cast hy) (supNorm_le_norm y)

/-! ### The integer part of the root -/

/-- The integer part of `n^(1/d)`. -/
noncomputable def intRoot (d n : ℕ) : ℕ := ⌊(n : ℝ) ^ ((d : ℝ)⁻¹)⌋₊

lemma intRoot_le (d n : ℕ) : (intRoot d n : ℝ) ≤ (n : ℝ) ^ ((d : ℝ)⁻¹) :=
  Nat.floor_le (by positivity)

lemma lt_intRoot_add_one (d n : ℕ) : (n : ℝ) ^ ((d : ℝ)⁻¹) < intRoot d n + 1 :=
  Nat.lt_floor_add_one _

lemma intRoot_pow_le (hd : d ≠ 0) (n : ℕ) : intRoot d n ^ d ≤ n := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (intRoot_le d n) d
  rw [Real.rpow_inv_natCast_pow n.cast_nonneg hd] at h
  exact_mod_cast h

lemma lt_intRoot_pow (hd : d ≠ 0) (n : ℕ) : n < (intRoot d n + 1) ^ d := by
  have h := pow_lt_pow_left₀ (lt_intRoot_add_one d n) (by positivity) hd
  rw [Real.rpow_inv_natCast_pow n.cast_nonneg hd] at h
  exact_mod_cast h

lemma tendsto_intRoot (hd : d ≠ 0) : Tendsto (intRoot d) atTop atTop := by
  have h : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd))
  exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop)

lemma rpow_two_div (d n : ℕ) :
    (n : ℝ) ^ ((2 : ℝ) / d) = ((n : ℝ) ^ ((d : ℝ)⁻¹)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]
  congr 1
  push_cast
  ring

/-! ### Exponential bounds in the integer root -/

/-- The bound `P n` decays exponentially in the integer part of `n^(1/d)`, for large `n`. -/
def RootSmall (d : ℕ) (P : ℕ → ℝ≥0∞) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ᶠ n in atTop, P n ≤ ENNReal.ofReal (C * Real.exp (-c * intRoot d n))

lemma RootSmall.of_expSmall {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : ℕ → Set Ω}
    {P : ℕ → ℝ≥0∞} (hd : d ≠ 0) (h : ExpSmall μ E) (hP : ∀ᶠ n in atTop, P n ≤ μ (E (intRoot d n))) :
    RootSmall d P := by
  obtain ⟨c, hc, C, h⟩ := h
  refine ⟨c, hc, C, ?_⟩
  filter_upwards [hP, (tendsto_intRoot hd).eventually_ge_atTop 1] with n h1 h2
  exact h1.trans (h _ h2)

lemma RootSmall.add {P Q T : ℕ → ℝ≥0∞} (hP : RootSmall d P) (hQ : RootSmall d Q)
    (hT : ∀ᶠ n in atTop, T n ≤ P n + Q n) : RootSmall d T := by
  obtain ⟨c₁, hc₁, C₁, h₁⟩ := hP
  obtain ⟨c₂, hc₂, C₂, h₂⟩ := hQ
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, |C₁| + |C₂|, ?_⟩
  filter_upwards [h₁, h₂, hT] with n h₁ h₂ hT
  have key : ∀ c C : ℝ, min c₁ c₂ ≤ c →
      C * Real.exp (-c * intRoot d n) ≤ |C| * Real.exp (-min c₁ c₂ * intRoot d n) := by
    intro c C hc
    refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg _)
  refine hT.trans ((add_le_add (h₁.trans (ENNReal.ofReal_le_ofReal (key c₁ C₁ (min_le_left _ _))))
    (h₂.trans (ENNReal.ofReal_le_ofReal (key c₂ C₂ (min_le_right _ _))))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

/-- A bound for large `n` on probabilities gives a bound in `n^(1/d)` for all `n ≥ 1`. -/
lemma RootSmall.all {P : ℕ → ℝ≥0∞} (h : RootSmall d P) (hP : ∀ n, P n ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      P n ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ((d : ℝ)⁻¹))) := by
  obtain ⟨c, hc, C, h⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  set a : ℕ → ℝ := fun n => (n : ℝ) ^ ((d : ℝ)⁻¹) with ha
  refine ⟨c, hc, max (|C| * Real.exp c) (Real.exp (c * a N)), fun n _ => ?_⟩
  change P n ≤ ENNReal.ofReal (_ * Real.exp (-c * a n))
  rcases le_or_gt N n with hn | hn
  · refine (hN n hn).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left (lt_intRoot_add_one d n).le hc.le
    simp only [ha]
    linarith
  · refine (hP n).trans (ENNReal.one_le_ofReal.2 ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have h1 : a n ≤ a N := Real.rpow_le_rpow n.cast_nonneg (by exact_mod_cast hn.le) (by positivity)
    have := mul_le_mul_of_nonneg_left h1 hc.le
    linarith

/-! ### Toppled sites -/

/-- A site which is toppled in a finite stabilization ends with a particle, or a particle has
jumped out of it. -/
lemma used_count_or_jump (V : Finset (Site d)) (ω : Stacks d) (hfin : ∀ x, odoV d V ω x ≠ ⊤)
    (y : Site d) (hy : odoV d V ω y ≠ 0) :
    0 < partCount d ω (fun z => (odoV d V ω z).toNat) y
      ∨ 1 ≤ jumpsOut d ω y (odoV d V ω y).toNat := by
  obtain ⟨l, hl, hs⟩ := exists_stable_list V ω hfin
  have hu : (fun z => (odoV d V ω z).toNat) = fun z => l.count z := by
    funext z
    rw [odoV_eq_count V ω l hl hs z, ENat.toNat_natCast]
  have hmem : y ∈ l := by
    by_contra h
    rw [odoV_eq_count V ω l hl hs y, List.count_eq_zero.2 h] at hy
    exact hy rfl
  rw [congrFun hu y, hu]
  rcases Nat.eq_zero_or_pos (jumpsOut d ω y (l.count y)) with h0 | h0
  swap
  · exact Or.inr h0
  left
  obtain ⟨k, hk, hky⟩ := List.getElem_of_mem hmem
  have htake : Legal d V ω (l.take k) := fun j hj => by
    have hjk : j < k := lt_of_lt_of_le hj (List.length_take_le _ _)
    have := hl j (hjk.trans hk)
    rwa [List.getElem_take, List.take_take, min_eq_left hjk.le]
  have hact : 0 < ArwMonotonicity.count ((runList d ω (l.take k)).1 y) := by
    have := (hl k hk).2
    rw [hky] at this
    cases e : (runList d ω (l.take k)).1 y with
    | none => simp [e, actives] at this
    | some m =>
      rw [e] at this
      exact this
  have h1 := count_add_jumpsOut V ω (l.take k) htake y
  have h2 := count_add_jumpsOut V ω l hl y
  have h3 : ∑ z ∈ Finset.univ.image (nbr y), jumpsTo d ω z y ((l.take k).count z)
      ≤ ∑ z ∈ Finset.univ.image (nbr y), jumpsTo d ω z y (l.count z) :=
    Finset.sum_le_sum fun z _ => Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_mono ((List.take_sublist k l).count_le z)))
  have h4 : partCount d ω (fun z => l.count z) y
      = ArwMonotonicity.count ((runList d ω l).1 y) := by
    simp only [partCount]
    omega
  omega

end ArwPoint
