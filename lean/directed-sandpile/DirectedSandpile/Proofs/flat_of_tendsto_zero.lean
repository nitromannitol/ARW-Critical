-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
eq. max-flat and eq. min-flat (l. 979–992): the maximum principle on the scaled box, when `μ`
or `μ*` is small. Also eq. count (l. 734–737), which is in `Proofs/Shared/BoxCount.lean`.

-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.Shared.BoxCount
import DirectedSandpile.Proofs.abp
import DirectedSandpile.Proofs.volume_slopes_eq_sum

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

theorem tendsto_card_lattice (W : Box d) :
    Tendsto (fun R : ℝ => ((W.lattice R).card : ℝ) / R ^ (d + 2)) atTop (𝓝 W.vol) :=
  box_card_tendsto W

/-- Adding an affine function of the space variable does not change the volume of the slopes. -/
private theorem flat_of_tendsto_zero_volume (u : Pt d → ℝ) (q : Rd d) (c : ℝ)
    (A : Finset (Pt d)) :
    volume (slopes (fun w => u w + (inner ℝ q (toRd w.2) + c)) A) = volume (slopes u A) := by
  have h : slopes (fun w => u w + (inner ℝ q (toRd w.2) + c)) A
      = (· + (q, c)) '' slopes u A := by
    unfold slopes
    rw [Set.image_iUnion₂]
    exact Set.iUnion₂_congr fun z _ => DirectedSandpile.slopeAt_add_affine u q c z A
  have : (volume : Measure (Rd d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [h, Set.image_add_right, measure_preimage_add_right]

private theorem flat_of_tendsto_zero_norm (y : Site d) : ‖toRd y‖ ≤ ∑ i, |(y i : ℝ)| := by
  have h0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ |(y i : ℝ)| := fun i _ => abs_nonneg _
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg h0)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    (Finset.sum_sq_le_sq_sum_of_nonneg h0)
  simp [toRd, Real.norm_eq_abs]

/-- The points of `Ā` for a scaled box have space coordinates of order `R`. -/
private theorem flat_of_tendsto_zero_coord (W : Box d) {R : ℝ} (hR : 1 ≤ R) {z : Pt d}
    (hz : z ∈ clos (W.lattice R)) (i : Fin d) :
    |(z.2 i : ℝ)| ≤ (|W.lo i| + |W.hi i| + 2) * R := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hin : ∀ w ∈ W.lattice R, |(w.2 i : ℝ)| ≤ (|W.lo i| + |W.hi i|) * R + 1 := by
    intro w hw
    rw [Box.lattice, Finset.mem_product, Fintype.mem_piFinset] at hw
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 (hw.2 i)
    have h3 : (⌊R * W.lo i⌋ : ℝ) + 1 ≤ (w.2 i : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 h1
    have h4 : (w.2 i : ℝ) ≤ (⌊R * W.hi i⌋ : ℝ) := by exact_mod_cast h2
    have h5 := Int.sub_one_lt_floor (R * W.lo i)
    have h6 := Int.floor_le (R * W.hi i)
    have h7 : -(|W.lo i| * R) ≤ R * W.lo i := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le (W.lo i)) hR0
      linarith
    have h8 : R * W.hi i ≤ |W.hi i| * R := by
      have := mul_le_mul_of_nonneg_left (le_abs_self (W.hi i)) hR0
      linarith
    have h9 := mul_nonneg (abs_nonneg (W.lo i)) hR0
    have h10 := mul_nonneg (abs_nonneg (W.hi i)) hR0
    rw [abs_le]
    constructor <;> linarith
  have hall : |(z.2 i : ℝ)| ≤ (|W.lo i| + |W.hi i|) * R + 2 := by
    rcases Finset.mem_union.1 hz with h | h
    · exact (hin z h).trans (by linarith)
    · obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.1 h
      have hstep : |(z.2 i : ℝ) - (w.2 i : ℝ)| ≤ 1 := by
        have hu : ∀ j : Fin d, |((unit j : Site d) i : ℝ)| ≤ 1 := by
          intro j
          unfold LatticeProb.unit
          rw [Pi.single_apply]
          split <;> simp
        rcases Finset.mem_insert.1 hzw with e | e
        · rw [e]; simp
        · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 e
          rcases Finset.mem_insert.1 hj with e | e
          · rw [e]
            simpa using hu j
          · rw [Finset.mem_singleton.1 e]
            simpa using hu j
      have h1 := hin w hw
      have h2 := abs_sub_abs_le_abs_sub (z.2 i : ℝ) (w.2 i : ℝ)
      linarith
  have e : (|W.lo i| + |W.hi i| + 2) * R = (|W.lo i| + |W.hi i|) * R + 2 * R := by ring
  rw [e]
  linarith

/-- The space diameter of `Ā` for a scaled box is of order `R`. -/
private theorem flat_of_tendsto_zero_diam (W : Box d) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → ∀ z ∈ clos (W.lattice R), ∀ z' ∈ clos (W.lattice R),
      ‖toRd (z.2 - z'.2)‖ ≤ K * R := by
  refine ⟨1 + ∑ i, 2 * (|W.lo i| + |W.hi i| + 2), ?_, fun R hR z hz z' hz' => ?_⟩
  · have : 0 ≤ ∑ i, 2 * (|W.lo i| + |W.hi i| + 2) :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  refine (flat_of_tendsto_zero_norm _).trans ?_
  have h : ∑ i, |(((z.2 - z'.2) i : ℤ) : ℝ)| ≤ ∑ i, 2 * (|W.lo i| + |W.hi i| + 2) * R := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := flat_of_tendsto_zero_coord W hR hz i
    have h2 := flat_of_tendsto_zero_coord W hR hz' i
    have h3 := abs_sub (z.2 i : ℝ) (z'.2 i : ℝ)
    rw [Pi.sub_apply, Int.cast_sub]
    linarith
  rw [← Finset.sum_mul] at h
  rw [add_mul, one_mul]
  linarith

/-- The common part of the two statements: if `m(W^R)/#W^R → 0`, then eventually every `u` whose
slopes have volume at most `m(W^R)` satisfies the maximum principle with error `ε R²`. -/
private theorem flat_of_tendsto_zero_core (W : Box d) (m : ℝ → ℝ≥0∞)
    (hm : Tendsto (fun R : ℝ => m R / ((W.lattice R).card : ℝ≥0∞)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ u : Pt d → ℝ, volume (slopes u (W.lattice R)) ≤ m R →
      ∀ z ∈ clos (W.lattice R), ∃ z' ∈ pbdry (W.lattice R), u z ≤ u z' + ε * R ^ 2 := by
  obtain ⟨C, hC, habp⟩ := DirectedSandpile.abp d
  obtain ⟨K, hK, hdiam⟩ := flat_of_tendsto_zero_diam W
  have hvol : 0 < W.vol + 1 := by linarith [box_vol_pos W]
  have hKv : 0 < K ^ d * (W.vol + 1) := mul_pos (pow_pos hK d) hvol
  set δ : ℝ := (ε / C) ^ (d + 1) / (K ^ d * (W.vol + 1)) with hδ
  have hδ0 : 0 < δ := div_pos (pow_pos (div_pos hε hC) _) hKv
  filter_upwards [hm.eventually_lt_const (ENNReal.ofReal_pos.2 hδ0), box_card_pos W,
    (tendsto_card_lattice W).eventually_lt_const (lt_add_one W.vol),
    eventually_ge_atTop 1] with R hsmall hcard hup hR u hu z hz
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hcard0 : ((W.lattice R).card : ℝ≥0∞) ≠ 0 := by
    have : 0 < (W.lattice R).card := by exact_mod_cast hcard
    exact_mod_cast this.ne'
  have hcardtop : ((W.lattice R).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmle : m R ≤ ENNReal.ofReal (δ * ((W.lattice R).card : ℝ)) := by
    rw [ENNReal.ofReal_mul hδ0.le, ENNReal.ofReal_natCast]
    exact ((ENNReal.div_lt_iff (Or.inl hcard0) (Or.inl hcardtop)).1 hsmall).le
  have hV : (volume (slopes u (W.lattice R))).toReal ≤ δ * ((W.lattice R).card : ℝ) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hδ0.le (Nat.cast_nonneg _)) (hu.trans hmle)
  obtain ⟨z', hz', hle⟩ := habp (W.lattice R) (K * R) (mul_pos hK hR0) (hdiam R hR) u z hz
  refine ⟨z', hz', hle.trans (add_le_add le_rfl ?_)⟩
  have hn : ((W.lattice R).card : ℝ) ≤ (W.vol + 1) * R ^ (d + 2) :=
    ((div_lt_iff₀ (pow_pos hR0 _)).1 hup).le
  have hprod : (K * R) ^ d * (volume (slopes u (W.lattice R))).toReal
      ≤ (ε / C * R ^ 2) ^ (d + 1) := by
    have h1 : (volume (slopes u (W.lattice R))).toReal ≤ δ * ((W.vol + 1) * R ^ (d + 2)) :=
      hV.trans (mul_le_mul_of_nonneg_left hn hδ0.le)
    refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg (mul_pos hK hR0).le d)).trans_eq ?_
    have h2 : δ * (K ^ d * (W.vol + 1)) = (ε / C) ^ (d + 1) := by
      rw [hδ, div_mul_cancel₀ _ hKv.ne']
    have h3 : R ^ d * R ^ (d + 2) = (R ^ 2) ^ (d + 1) := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    rw [mul_pow (ε / C), ← h2, ← h3, mul_pow]
    ring
  have hroot : ((K * R) ^ d * (volume (slopes u (W.lattice R))).toReal) ^ ((1 : ℝ) / (d + 1))
      ≤ ε / C * R ^ 2 := by
    refine (Real.rpow_le_rpow (mul_nonneg (pow_nonneg (mul_pos hK hR0).le d)
      ENNReal.toReal_nonneg) hprod (by positivity)).trans_eq ?_
    have e : (1 : ℝ) / ((d : ℝ) + 1) = (((d + 1 : ℕ)) : ℝ)⁻¹ := by
      rw [one_div, Nat.cast_add, Nat.cast_one]
    rw [e, Real.pow_rpow_inv_natCast (mul_nonneg (div_pos hε hC).le (sq_nonneg R))
      (Nat.succ_ne_zero d)]
  refine (mul_le_mul_of_nonneg_left hroot hC.le).trans_eq ?_
  field_simp

theorem flat_of_tendsto_zero (η : Config d) (M : SymMat d) (h s : ℝ) (W : Box d) :
    (Tendsto (fun R : ℝ => mu (W.lattice R) η M h s / ((W.lattice R).card : ℝ≥0∞)) atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, UpperFlat (W.lattice R) η M h s (ε * R ^ 2)) ∧
    (Tendsto (fun R : ℝ => muStar (W.lattice R) η M h s / ((W.lattice R).card : ℝ≥0∞)) atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, LowerFlat (W.lattice R) η M h s (ε * R ^ 2)) := by
  constructor
  · intro hm ε hε
    filter_upwards [flat_of_tendsto_zero_core W _ hm hε] with R hR f hf q c z hz
    refine hR (uf f M h s q c) ?_ z hz
    have e : uf f M h s q c = fun w => ((f w : ℝ) - quadQ M h w + s * quadP w)
        + (inner ℝ q (toRd w.2) + c) := rfl
    rw [e, flat_of_tendsto_zero_volume]
    exact le_iSup₂ (f := fun (g : Pt d → ℤ) (_ : Subsol (W.lattice R) η g) =>
      volume (slopes (fun w => (g w : ℝ) - quadQ M h w + s * quadP w) (W.lattice R))) f hf
  · intro hm ε hε
    filter_upwards [flat_of_tendsto_zero_core W _ hm hε] with R hR f hf q c z hz
    have hv : volume (slopes (fun w => -(uf f M h s q c w)) (W.lattice R))
        ≤ muStar (W.lattice R) η M h s := by
      have e : (fun w => -(uf f M h s q c w))
          = fun w => -((f w : ℝ) - quadQ M h w + s * quadP w)
              + (inner ℝ (-q) (toRd w.2) + -c) := by
        funext w
        rw [uf, inner_neg_left]
        ring
      rw [e, flat_of_tendsto_zero_volume]
      exact le_iSup₂ (f := fun (g : Pt d → ℤ) (_ : Supersol (W.lattice R) η g) =>
        volume (slopes (fun w => -((g w : ℝ) - quadQ M h w + s * quadP w)) (W.lattice R))) f hf
    obtain ⟨z', hz', hle⟩ := hR (fun w => -(uf f M h s q c w)) hv z hz
    exact ⟨z', hz', by linarith⟩

end DirectedSandpile
