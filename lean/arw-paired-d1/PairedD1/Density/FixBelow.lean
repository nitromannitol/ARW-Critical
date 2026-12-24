/-
`FixBelow` (l.351-356): below `ρ` the sandpile fixates.

On a finite interval, if `u(0) ≥ R²` and there is no piece of `growLow` at scale `R` around `0`,
some site within `A R` of `0` has more than `4 R² = (2 R)²` departures. Doubling `R` in this way
cannot go on for ever, so there is such a piece at a scale `2 ^ j R` around some `x` with
`|x| ≤ A 2 ^ j R`. The union over `j` and `x` has probability at most `K exp (-c R / 2)`, uniformly
in the interval.
-/
import PairedD1.Density.Statements
import PairedD1.Density.OdoBasic
import PairedD1.Density.OdoFinite
import PairedD1.Density.WalkDom

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal

namespace ArwPaired

private lemma FixBelow_interval (n : ℕ) (x : Site 1) :
    IsInterval ((fun w => w - x) '' (↑(nbox (0 : Site 1) n) : Set (Site 1))) := by
  rintro a ⟨a', ha, rfl⟩ b ⟨b', hb, rfl⟩ y h1 h2
  refine ⟨y + x, ?_, by simp⟩
  simp only [Finset.mem_coe, nbox, Fintype.mem_piFinset, Finset.mem_Icc] at ha hb ⊢
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have ha0 := ha 0
  have hb0 := hb 0
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h1 h2 ha0 hb0 ⊢
  omega

private lemma FixBelow_nbox_mono {n m : ℕ} (h : n ≤ m) :
    nbox (0 : Site 1) n ⊆ nbox (0 : Site 1) m := by
  intro y hy
  simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc] at hy ⊢
  intro i
  have := hy i
  omega

/-- The doubling: `u(0) ≥ R₀²` on a finite interval forces a piece of `growLow`. -/
private lemma FixBelow_cover (hF : ArwSOdo.SOdoFacts 1) (hShift : OdoShift) (A n R0 : ℕ)
    (hR0 : 1 ≤ R0) (ω : SStacks 1) (hfin : ∀ x, sOdoV 1 (nbox 0 n) ω x ≠ ⊤)
    (h0 : ((R0 ^ 2 : ℕ) : ℕ∞) ≤ sOdoV 1 (nbox 0 n) ω 0) :
    ∃ j : ℕ, ∃ x ∈ box 1 (A * (2 ^ j * R0)), pileShift x ω ∈ growLow A 4 (2 ^ j * R0) := by
  by_contra hno
  push Not at hno
  have step : ∀ j : ℕ, ∃ x : Site 1,
      (∀ i, -((A * R0 * (2 ^ j - 1) : ℕ) : ℤ) ≤ x i ∧ x i ≤ ((A * R0 * (2 ^ j - 1) : ℕ) : ℤ)) ∧
      (((2 ^ j * R0) ^ 2 : ℕ) : ℕ∞) ≤ sOdoV 1 (nbox 0 n) ω x := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp, by simpa using h0⟩
    | succ j ih =>
      obtain ⟨x, hx, hux⟩ := ih
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have h2 : A * R0 * (2 ^ j - 1) ≤ A * (2 ^ j * R0) := by
        calc A * R0 * (2 ^ j - 1) ≤ A * R0 * 2 ^ j := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = A * (2 ^ j * R0) := by ring
      have hxbox : x ∈ box 1 (A * (2 ^ j * R0)) := by
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have h3 := hx i
        omega
      have hodo : ∀ y, odoOn ((fun w => w - x) '' (↑(nbox (0 : Site 1) n) : Set (Site 1)))
          (pileShift x ω) y = sOdoV 1 (nbox 0 n) ω (y + x) := fun y => by
        rw [hShift.1, (OdoBasic_holds hF).2.1]
      have htall : ∃ y ∈ box 1 (A * (2 ^ j * R0)),
          ((4 * (2 ^ j * R0) ^ 2 : ℕ) : ℕ∞) < sOdoV 1 (nbox 0 n) ω (y + x) := by
        by_contra hc
        push Not at hc
        refine hno j x hxbox ⟨_, FixBelow_interval n x, ?_, fun y hy => ?_⟩
        · rw [hodo, zero_add]
          exact hux
        · rw [hodo]
          exact hc y hy
      obtain ⟨y, hy, hlt⟩ := htall
      refine ⟨y + x, fun i => ?_, ?_⟩
      · simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hy
        have h3 := hx i
        have h4 := hy i
        have e : A * R0 * (2 ^ (j + 1) - 1) = A * R0 * (2 ^ j - 1) + A * (2 ^ j * R0) := by
          have : 2 ^ (j + 1) - 1 = (2 ^ j - 1) + 2 ^ j := by
            rw [pow_succ]
            omega
          rw [this]
          ring
        rw [e, Pi.add_apply]
        push_cast at h3 h4 ⊢
        omega
      · have e : (2 ^ (j + 1) * R0) ^ 2 = 4 * (2 ^ j * R0) ^ 2 := by ring
        rw [e]
        exact hlt.le
  set N := ∑ y ∈ nbox (0 : Site 1) n, (sOdoV 1 (nbox 0 n) ω y).toNat with hN
  obtain ⟨x, -, hux⟩ := step N
  have h1 : (2 ^ N * R0) ^ 2 ≤ (sOdoV 1 (nbox 0 n) ω x).toNat := by
    have := ENat.toNat_le_toNat hux (hfin x)
    rwa [ENat.toNat_natCast] at this
  have h2 : N < 2 ^ N := Nat.lt_two_pow_self
  have h3 : 2 ^ N ≤ (2 ^ N * R0) ^ 2 :=
    le_trans (Nat.le_mul_of_pos_right _ hR0) (Nat.le_self_pow two_ne_zero _)
  have hmem : x ∈ nbox (0 : Site 1) n := by
    by_contra hx
    rw [hF.outside _ ω x hx, ENat.toNat_zero] at h1
    have := Nat.one_le_two_pow (n := N)
    omega
  have h4 : (sOdoV 1 (nbox 0 n) ω x).toNat ≤ N :=
    Finset.single_le_sum (f := fun y => (sOdoV 1 (nbox 0 n) ω y).toNat)
      (fun _ _ => Nat.zero_le _) hmem
  omega

theorem FixBelow_holds (hF : ArwSOdo.SOdoFacts 1) (hShift : OdoShift) : FixBelow := by
  intro ρ hL r hr
  obtain ⟨A, hA, c, C, hc, hC, hbound⟩ := (hL r 4 (by norm_num)).1 hr
  show ∀ᵐ ω ∂pileLaw r, sOdometer 1 ω 0 ≠ ⊤
  have hfin : ∀ᵐ ω ∂pileLaw r, ∀ (V : Finset (Site 1)) (x : Site 1), sOdoV 1 V ω x ≠ ⊤ := by
    have h : ∀ᵐ ω ∂pileLaw r, ∀ (V : Finset (Site 1)) (ν : Site 1 → ℕ) (x : Site 1),
        walkOdo 1 V ν ω.2 x ≠ ⊤ :=
      (Measure.quasiMeasurePreserving_snd
        (μ := Measure.infinitePi fun _ : Site 1 => poissonMeasure r)
        (ν := arrowMeasure 1)).ae OdoFinite_holds
    filter_upwards [h] with ω hω V x
    exact ne_top_of_le_ne_top (hω V ω.1 x) (WalkDom_holds V ω x).1
  set q := Real.exp (-(c / 2)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set K : ℝ := 3 * A * C * (2 / c) with hK
  have hK0 : 0 ≤ K := by positivity
  -- one term of the union bound
  have hterm : ∀ R0 j : ℕ, 1 ≤ R0 →
      ∑ x ∈ box 1 (A * (2 ^ j * R0)), pileLaw r (pileShift x ⁻¹' growLow A 4 (2 ^ j * R0))
        ≤ ENNReal.ofReal (K * Real.exp (-(c / 2 * R0)) * q ^ j) := by
    intro R0 j hR0
    set R := 2 ^ j * R0 with hR
    have hR1 : 1 ≤ R := Nat.mul_pos (by positivity) hR0
    have hRj : R0 + j ≤ R := by
      have h1 : j < 2 ^ j := Nat.lt_two_pow_self
      have h2 : (j + 1) * R0 ≤ R := Nat.mul_le_mul_right _ h1
      have h3 : j * 1 ≤ j * R0 := Nat.mul_le_mul_left _ hR0
      rw [add_mul, one_mul] at h2
      omega
    have hone : ∀ x : Site 1, pileLaw r (pileShift x ⁻¹' growLow A 4 R)
        ≤ ENNReal.ofReal (C * Real.exp (-(c * R))) := fun x => by
      have hp := hShift.2 r x
      refine le_trans (Measure.le_map_apply hp.measurable.aemeasurable _) ?_
      rw [hp.map_eq]
      exact hbound R hR1
    refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => hone x).trans ?_
    rw [card_box, pow_one, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hAR : (1 : ℝ) ≤ (A : ℝ) * R := by
      exact_mod_cast Nat.mul_pos hA hR1
    have hcard : ((2 * (A * R) + 1 : ℕ) : ℝ) ≤ 3 * A * R := by
      push_cast
      nlinarith
    have hlin : (R : ℝ) * Real.exp (-(c / 2 * R)) ≤ 2 / c := by
      have h1 := Real.add_one_le_exp (c / 2 * R)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hc]
      linarith
    have hexp : Real.exp (-(c / 2 * R)) ≤ Real.exp (-(c / 2 * R0)) * q ^ j := by
      rw [hq, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have h1 : (R0 : ℝ) + j ≤ R := by exact_mod_cast hRj
      nlinarith
    have hsplit : Real.exp (-(c * R))
        = Real.exp (-(c / 2 * R)) * Real.exp (-(c / 2 * R)) := by
      rw [← Real.exp_add]
      ring_nf
    calc ((2 * (A * R) + 1 : ℕ) : ℝ) * (C * Real.exp (-(c * R)))
        ≤ (3 * A * R) * (C * Real.exp (-(c * R))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 * A * C * ((R : ℝ) * Real.exp (-(c / 2 * R))) * Real.exp (-(c / 2 * R)) := by
          rw [hsplit]
          ring
      _ ≤ 3 * A * C * (2 / c) * (Real.exp (-(c / 2 * R0)) * q ^ j) := by
          gcongr
      _ = K * Real.exp (-(c / 2 * R0)) * q ^ j := by
          rw [hK]
          ring
  have hfinite : ∀ R0 n : ℕ, 1 ≤ R0 →
      pileLaw r {ω | ((R0 ^ 2 : ℕ) : ℕ∞) ≤ sOdoV 1 (nbox 0 n) ω 0}
        ≤ ENNReal.ofReal (K * Real.exp (-(c / 2 * R0)) * (1 - q)⁻¹) := by
    intro R0 n hR0
    have hsub : {ω | ((R0 ^ 2 : ℕ) : ℕ∞) ≤ sOdoV 1 (nbox 0 n) ω 0}
        ≤ᵐ[pileLaw r] (⋃ j : ℕ, ⋃ x ∈ box 1 (A * (2 ^ j * R0)),
          pileShift x ⁻¹' growLow A 4 (2 ^ j * R0) : Set (SStacks 1)) := by
      filter_upwards [hfin] with ω hω h0
      obtain ⟨j, x, hx, h⟩ := FixBelow_cover hF hShift A n R0 hR0 ω (hω _) h0
      exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨x, hx, h⟩⟩
    refine (measure_mono_ae hsub).trans ((measure_iUnion_le _).trans ?_)
    refine (ENNReal.tsum_le_tsum fun j =>
      (measure_biUnion_finset_le _ _).trans (hterm R0 j hR0)).trans ?_
    have hs : Summable fun j : ℕ => K * Real.exp (-(c / 2 * R0)) * q ^ j :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs, tsum_mul_left,
      tsum_geometric_of_lt_one hq0 hq1]
  have htop : ∀ R0 : ℕ, 1 ≤ R0 → pileLaw r {ω | sOdometer 1 ω 0 = ⊤}
      ≤ ENNReal.ofReal (K * Real.exp (-(c / 2 * R0)) * (1 - q)⁻¹) := by
    intro R0 hR0
    set E : ℕ → Set (SStacks 1) := fun n => {ω | ((R0 ^ 2 : ℕ) : ℕ∞) ≤ sOdoV 1 (nbox 0 n) ω 0}
      with hE
    have hmono : Monotone E := fun n m h ω (hω : _ ≤ _) =>
      le_trans hω (hF.mono_set _ _ ω (FixBelow_nbox_mono h) 0)
    have hsub : {ω | sOdometer 1 ω 0 = ⊤} ⊆ ⋃ n, E n := by
      intro ω (hω : sOdometer 1 ω 0 = ⊤)
      have h : ((R0 ^ 2 : ℕ) : ℕ∞) < ⨆ n : ℕ, sOdoV 1 (nbox 0 n) ω 0 := by
        rw [← hF.cubes, hω]
        exact ENat.natCast_lt_top _
      obtain ⟨n, hn⟩ := lt_iSup_iff.1 h
      exact Set.mem_iUnion.2 ⟨n, hn.le⟩
    refine (measure_mono hsub).trans ?_
    rw [hmono.measure_iUnion]
    exact iSup_le fun n => hfinite R0 n hR0
  have hlim : Tendsto
      (fun R0 : ℕ => ENNReal.ofReal (K * Real.exp (-(c / 2 * R0)) * (1 - q)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R0 : ℕ => Real.exp (-(c / 2 * R0))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith))
    have h2 := ENNReal.tendsto_ofReal ((h1.const_mul K).mul_const (1 - q)⁻¹)
    simpa using h2
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact le_antisymm
    (ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun R0 h => htop R0 h)) zero_le

end ArwPaired

#print axioms ArwPaired.FixBelow_holds
