/-
Above the density, with a fixed source, the odometer of `B_n` reaches `c n²` (paired.tex l.358,
first half): `GrowAbove`. The source forces `s = R₀²` jumps in `B_s`; part (2) of the growth lemma,
applied around one point after the other at the scales `R_j = 2^j R₀`, carries this to the edge
of `B_n`.
-/
import PairedD1.Density.Box
import PairedD1.Density.Statements

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal

namespace ArwPaired

private lemma mem_box_line {n : ℕ} {x : Site 1} : x ∈ box 1 n ↔ -(n : ℤ) ≤ x 0 ∧ x 0 ≤ n := by
  simp only [box, Fintype.mem_piFinset, Fin.forall_fin_one, Finset.mem_Icc]

private lemma isInterval_shift_box (n : ℕ) (z : Site 1) :
    IsInterval ((fun w => w - z) '' (↑(box 1 n) : Set (Site 1))) := by
  rintro _ ⟨x₁, h₁, rfl⟩ _ ⟨x₂, h₂, rfl⟩ y hy₁ hy₂
  refine ⟨y + z, ?_, by simp⟩
  rw [Finset.mem_coe, mem_box_line] at h₁ h₂ ⊢
  simp only [Pi.sub_apply, Pi.add_apply] at hy₁ hy₂ ⊢
  omega

private lemma ae_source_ne_top (hO : ArwSOdo.SOdoFacts 1) (r : ℝ≥0) (V S : Finset (Site 1)) :
    ∀ᵐ ω ∂pileLaw r, ∀ x, sOdoV 1 V (addTwo S ω) x ≠ ⊤ := by
  have hadd : Measurable (addTwo S) :=
    (Measurable.of_eval fun x =>
      ((measurable_pi_apply x).comp measurable_fst).add_const _).prodMk measurable_snd
  have hm : MeasurableSet {ω : SStacks 1 | ∀ x, sOdoV 1 V (addTwo S ω) x ≠ ⊤} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x =>
      (((hO.meas V x).comp hadd) (measurableSet_singleton ⊤)).compl
  unfold pileLaw
  exact (Measure.ae_prod_iff_ae_ae hm).2 (Filter.Eventually.of_forall fun h =>
    hO.finite V (fun x => h x + if x ∈ S then 2 else 0))

/-- The union bound over the scales is small from a large first scale on. -/
private lemma tail_small (A : ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ R₀ : ℕ, 1 ≤ R₀ ∧
      ∑' j : ℕ, ENNReal.ofReal (((2 * (R₀ ^ 2 + A * (2 ^ j * R₀)) + 1 : ℕ) : ℝ)
          * (C * Real.exp (-(c * ((2 ^ j * R₀ : ℕ) : ℝ)))))
        ≤ ENNReal.ofReal (1 / 4) := by
  set q : ℝ := Real.exp (-(c / 2)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  set K : ℝ := (3 + 2 * A) * C * (16 / c ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hlim : Tendsto (fun R₀ : ℕ => K * q ^ R₀ * (1 - q)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul K).mul_const (1 - q)⁻¹
  obtain ⟨R₀, hsmall, hR₀⟩ :=
    ((hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and
      (eventually_ge_atTop 1)).exists
  refine ⟨R₀, hR₀, ?_⟩
  have term : ∀ j : ℕ, ((2 * (R₀ ^ 2 + A * (2 ^ j * R₀)) + 1 : ℕ) : ℝ)
      * (C * Real.exp (-(c * ((2 ^ j * R₀ : ℕ) : ℝ)))) ≤ K * q ^ R₀ * q ^ j := by
    intro j
    set R : ℕ := 2 ^ j * R₀ with hR
    have hRge : R₀ + j ≤ R := by
      have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
      have h2 : (j + 1) * R₀ ≤ R := Nat.mul_le_mul_right _ h1
      nlinarith
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast le_trans hR₀ (le_trans (Nat.le_add_right _ _) hRge)
    have hR0R : (R₀ : ℝ) ≤ R := by exact_mod_cast le_trans (Nat.le_add_right _ _) hRge
    have hcard : ((2 * (R₀ ^ 2 + A * R) + 1 : ℕ) : ℝ) ≤ (3 + 2 * A) * (R : ℝ) ^ 2 := by
      have h1 : (R₀ : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by gcongr
      have h2 : (R : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
      have h3 : (A : ℝ) * R ≤ A * (R : ℝ) ^ 2 := by gcongr
      push_cast
      nlinarith
    have hexp : (R : ℝ) ^ 2 * Real.exp (-(c * R))
        ≤ 16 / c ^ 2 * Real.exp (-(c / 2 * R)) := by
      have h1 : (R : ℝ) ≤ 4 / c * Real.exp (c * R / 4) := by
        have := Real.add_one_le_exp (c * R / 4)
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        nlinarith
      have h2 : (R : ℝ) ^ 2 ≤ 16 / c ^ 2 * Real.exp (c * R / 2) := by
        calc (R : ℝ) ^ 2 ≤ (4 / c * Real.exp (c * R / 4)) ^ 2 := by gcongr
          _ = 16 / c ^ 2 * Real.exp (c * R / 2) := by
              rw [mul_pow, ← Real.exp_nat_mul]
              congr 1
              · ring
              · congr 1; push_cast; ring
      calc (R : ℝ) ^ 2 * Real.exp (-(c * R))
          ≤ 16 / c ^ 2 * Real.exp (c * R / 2) * Real.exp (-(c * R)) := by gcongr
        _ = 16 / c ^ 2 * Real.exp (-(c / 2 * R)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hpow : Real.exp (-(c / 2 * R)) ≤ q ^ R₀ * q ^ j := by
      have e : Real.exp (-(c / 2 * R)) = q ^ R := by
        rw [hq, ← Real.exp_nat_mul]; congr 1; ring
      rw [e, ← pow_add]
      exact pow_le_pow_of_le_one hq0 hq1.le hRge
    calc ((2 * (R₀ ^ 2 + A * R) + 1 : ℕ) : ℝ) * (C * Real.exp (-(c * (R : ℝ))))
        ≤ (3 + 2 * A) * (R : ℝ) ^ 2 * (C * Real.exp (-(c * (R : ℝ)))) := by gcongr
      _ = (3 + 2 * A) * C * ((R : ℝ) ^ 2 * Real.exp (-(c * R))) := by ring
      _ ≤ (3 + 2 * A) * C * (16 / c ^ 2 * (q ^ R₀ * q ^ j)) :=
          mul_le_mul_of_nonneg_left
            (hexp.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (by positivity)
      _ = K * q ^ R₀ * q ^ j := by rw [hK]; ring
  have hsum : Summable fun j : ℕ => K * q ^ R₀ * q ^ j :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  refine (ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (term j)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum, tsum_mul_left,
    tsum_geometric_of_lt_one hq0 hq1]
  exact ENNReal.ofReal_le_ofReal hsmall.le

theorem GrowAbove_holds (hO : ArwSOdo.SOdoFacts 1) (hS : SourceOut) (hB : OdoBasic)
    (hSh : OdoShift) : GrowAbove := by
  intro ρ _ hL r hr
  obtain ⟨A, hA1, c, C, hc, hC, hgrow⟩ := (hL r 4 (by norm_num)).2 hr
  obtain ⟨R₀, hR₀, htail⟩ := tail_small A c C hc hC
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA1
  refine ⟨R₀ ^ 2, 1 / (16 * (A : ℝ) ^ 2), by positivity, ?_⟩
  set R : ℕ → ℕ := fun j => 2 ^ j * R₀ with hRdef
  have hRpos : ∀ j, 1 ≤ R j := fun j => Nat.mul_pos (pow_pos two_pos j) hR₀
  set bad : Set (SStacks 1) := ⋃ j, ⋃ z ∈ box 1 (R₀ ^ 2 + A * R j),
    pileShift z ⁻¹' growHigh A 4 (R j) with hbaddef
  have hbad : pileLaw r bad ≤ ENNReal.ofReal (1 / 4) := by
    refine (measure_iUnion_le _).trans (le_trans (ENNReal.tsum_le_tsum fun j => ?_) htail)
    refine (measure_biUnion_finset_le _ _).trans ?_
    have one : ∀ z : Site 1, pileLaw r (pileShift z ⁻¹' growHigh A 4 (R j))
        ≤ ENNReal.ofReal (C * Real.exp (-(c * R j))) := fun z => by
      have hp := hSh.2 r z
      refine (Measure.le_map_apply hp.measurable.aemeasurable _).trans ?_
      rw [hp.map_eq]
      exact hgrow (R j) (hRpos j)
    refine (Finset.sum_le_sum fun z _ => one z).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_box_line, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  filter_upwards [eventually_ge_atTop (2 * R₀ ^ 2), eventually_ge_atTop 1] with n hn hn1
  set s : ℕ := R₀ ^ 2 with hs
  set N : Set (SStacks 1) := {ω | ¬ ((∀ x, sOdoV 1 (box 1 s) (addTwo (box 1 s) ω) x ≠ ⊤) ∧
    ∀ x, sOdoV 1 (box 1 n) (addTwo (box 1 s) ω) x ≠ ⊤)} with hNdef
  have hN : pileLaw r N = 0 :=
    ae_iff.1 ((ae_source_ne_top hO r (box 1 s) (box 1 s)).and
      (ae_source_ne_top hO r (box 1 n) (box 1 s)))
  suffices cover : {ω | ¬ ∃ x ∈ box 1 n,
      1 / (16 * (A : ℝ) ^ 2) * (n : ℝ) ^ 2 ≤ uB n (addTwo (box 1 s) ω) x} ⊆ bad ∪ N by
    refine (measure_mono cover).trans ((measure_union_le _ _).trans ?_)
    rw [hN, add_zero]
    exact hbad
  intro ω hω
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hgood, hfin⟩ := hcon
  obtain ⟨hfs, hfn⟩ := not_not.1 hfin
  set u : Site 1 → ℕ∞ := odoOn ↑(box 1 n) (addTwo (box 1 s) ω) with hu
  have huv : ∀ x, u x = sOdoV 1 (box 1 n) (addTwo (box 1 s) ω) x := fun x => hB.2.1 _ _ x
  have inbox : ∀ (z : Site 1) (R' : ℕ), 1 ≤ R' → ((R' ^ 2 : ℕ) : ℕ∞) ≤ u z → z ∈ box 1 n := by
    intro z R' hR' hz
    by_contra h
    have h0 : u z = 0 := hB.2.2.2 _ _ z (by simpa using h)
    rw [h0] at hz
    have : R' ^ 2 = 0 := by exact_mod_cast le_antisymm hz bot_le
    exact absurd this (pow_ne_zero 2 (by omega))
  -- a point with `R'²` jumps at a scale of order `n` is what is asked
  have big : ∀ (z : Site 1) (R' : ℕ), 1 ≤ R' → n ≤ 4 * (A * R') →
      ((R' ^ 2 : ℕ) : ℕ∞) ≤ u z → False := by
    intro z R' hR' hnR hz
    refine hω ⟨z, inbox z R' hR' hz, ?_⟩
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (hfn z)
    have hk' : R' ^ 2 ≤ k := by
      rw [huv, ← hk] at hz
      exact_mod_cast hz
    have e : uB n (addTwo (box 1 s) ω) z = k := by
      unfold uB
      rw [← hk, ENat.toNat_natCast]
    rw [e, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have h1 : (n : ℝ) ≤ 4 * (A * R') := by exact_mod_cast hnR
    have h2 : (R' : ℝ) ^ 2 ≤ k := by exact_mod_cast hk'
    calc (n : ℝ) ^ 2 ≤ (4 * ((A : ℝ) * R')) ^ 2 := by gcongr
      _ = (R' : ℝ) ^ 2 * (16 * (A : ℝ) ^ 2) := by ring
      _ ≤ k * (16 * (A : ℝ) ^ 2) := by gcongr
  have chain : ∀ j, ∃ z ∈ box 1 (s + A * R j), ((R j ^ 2 : ℕ) : ℕ∞) ≤ u z := by
    intro j
    induction j with
    | zero =>
      obtain ⟨z, hz, hsz⟩ := hS s ω hfs
      have hR0 : R 0 = R₀ := by simp [hRdef]
      have hsub : box 1 s ⊆ box 1 n := fun x hx => by
        rw [mem_box_line] at hx ⊢
        omega
      refine ⟨z, ?_, ?_⟩
      · rw [mem_box_line] at hz ⊢
        omega
      · rw [hR0, ← hs, huv]
        exact hsz.trans (hO.mono_set _ _ _ hsub z)
    | succ j ih =>
      obtain ⟨z, hz, huz⟩ := ih
      have hsucc : A * R (j + 1) = 2 * (A * R j) := by simp only [hRdef]; ring
      have hzs := mem_box_line.1 hz
      by_cases hedge : (z 0).natAbs + A * R j ≤ n
      swap
      · exact (big z (R j) (hRpos j) (by omega) huz).elim
      have hsub : (↑(box 1 (A * R j)) : Set (Site 1))
          ⊆ (fun w => w - z) '' (↑(box 1 n) : Set (Site 1)) := by
        intro y hy
        refine ⟨y + z, ?_, by simp⟩
        rw [Finset.mem_coe, mem_box_line] at hy ⊢
        simp only [Pi.add_apply]
        omega
      set S' : Finset (Site 1) := (box 1 s).image (fun w => w - z) with hS'def
      have hS' : IsInterval (↑S' : Set (Site 1)) := by
        rw [hS'def, Finset.coe_image]
        exact isInterval_shift_box s z
      have hpile : addTwo S' (pileShift z ω) = pileShift z (addTwo (box 1 s) ω) := by
        refine Prod.ext (funext fun y => ?_) rfl
        have e : y ∈ S' ↔ y + z ∈ box 1 s := by
          rw [hS'def, Finset.mem_image]
          constructor
          · rintro ⟨w, hw, rfl⟩
            simpa using hw
          · intro h
            exact ⟨y + z, h, by simp⟩
        simp only [addTwo, pileShift, ArwSOdo.shiftCfg, e]
      have htr : ∀ y, odoOn ((fun w => w - z) '' (↑(box 1 n) : Set (Site 1)))
          (addTwo S' (pileShift z ω)) y = u (y + z) := fun y => by
        rw [hpile]
        exact hSh.1 z _ _ y
      have hnot : pileShift z ω ∉ growHigh A 4 (R j) := fun h =>
        hgood (Set.mem_iUnion.2 ⟨j, Set.mem_biUnion hz h⟩)
      have hnt : ¬ Tall (odoOn ((fun w => w - z) '' (↑(box 1 n) : Set (Site 1)))
          (addTwo S' (pileShift z ω))) A 4 (R j) := fun h =>
        hnot ⟨_, isInterval_shift_box n z, hsub, S', hS', h⟩
      have h0 : ((R j ^ 2 : ℕ) : ℕ∞) ≤ odoOn ((fun w => w - z) '' (↑(box 1 n) : Set (Site 1)))
          (addTwo S' (pileShift z ω)) 0 := by
        rw [htr, zero_add]
        exact huz
      obtain ⟨y, hy, hlt⟩ : ∃ y ∈ box 1 (A * R j), ((4 * R j ^ 2 : ℕ) : ℕ∞) < u (y + z) := by
        by_contra h
        push Not at h
        exact hnt ⟨h0, fun x hx => (htr x).le.trans (h x hx)⟩
      refine ⟨y + z, ?_, ?_⟩
      · rw [mem_box_line] at hy ⊢
        simp only [Pi.add_apply]
        omega
      · have e : R (j + 1) ^ 2 = 4 * R j ^ 2 := by simp only [hRdef]; ring
        rw [e]
        exact hlt.le
  have hRn : n ≤ R n := (Nat.lt_two_pow_self (n := n)).le.trans (Nat.le_mul_of_pos_right _ hR₀)
  have hAR : R n ≤ A * R n := Nat.le_mul_of_pos_left _ hA1
  obtain ⟨z, -, hz⟩ := chain n
  exact big z (R n) (hRpos n) (by omega) hz

end ArwPaired
