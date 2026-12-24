/-
The central limit theorem for the odometer, for a positive limiting variance. The box is cut into
cubes of side `R^(1/4)` separated by corridors; in each cube the odometer is replaced by the
odometer of a box of radius about `(log R)^(2/β)`, which makes the cubes independent.
-/
import Localization.Field
import Localization.RowClt

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction

namespace ArwLocalization

/-- Side of the cubes. -/
private noncomputable def side (R : ℕ) : ℕ := ⌊(R : ℝ) ^ (1 / 4 : ℝ)⌋₊

/-- Radius of the boxes that replace the whole lattice. -/
private noncomputable def rad (β : ℝ) (R : ℕ) : ℕ := ⌈Real.log R ^ (2 / β)⌉₊ + 1

/-- Distance between the corners of neighbouring cubes. -/
private noncomputable def period (β : ℝ) (R : ℕ) : ℕ := side R + 2 * rad β R + 1

/-- Number of cubes in each direction. -/
private noncomputable def num (β : ℝ) (R : ℕ) : ℕ := (2 * R + 1) / period β R

/-- The site with offset `w` from the corner of the cube `j`. -/
private noncomputable def pt (d : ℕ) (β : ℝ) (R : ℕ) (j : Fin d → Fin (num β R))
    (s : Site d) : Site d :=
  fun i => -(R : ℤ) + (j i : ℕ) * (period β R : ℤ) + s i

private def off {d b : ℕ} (w : Fin d → Fin b) : Site d := fun i => ((w i : ℕ) : ℤ)

/-- The offsets that the cube and the boxes about its sites can reach. -/
private noncomputable def window (d : ℕ) (β : ℝ) (R : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ => Finset.Ico (-(rad β R : ℤ)) (side R + rad β R)

private lemma mem_window {d : ℕ} {β : ℝ} {R : ℕ} (u : box d (rad β R))
    (w : Fin d → Fin (side R)) : (u : Site d) + off w ∈ window d β R := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
  have hu := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 u.2 i)
  have hw := (w i).2
  simp only [Pi.add_apply, off]
  omega

/-- Two offsets and two cube numbers give the same site only if they are equal. -/
private lemma digit_unique {P : ℤ} {a b s t l : ℤ} (hs : l ≤ s) (hs' : s < l + P)
    (ht : l ≤ t) (ht' : t < l + P) (h : a * P + s = b * P + t) : a = b ∧ s = t := by
  have hP : 0 < P := by omega
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have : (a + 1) * P ≤ b * P := mul_le_mul_of_nonneg_right hlt hP.le
      linarith
    · exact heq
    · have : (b + 1) * P ≤ a * P := mul_le_mul_of_nonneg_right hgt hP.le
      linarith
  exact ⟨hab, by rw [hab] at h; linarith⟩

private lemma pt_window_injective (d : ℕ) (β : ℝ) (R : ℕ) :
    Function.Injective fun q : (Fin d → Fin (num β R)) × window d β R =>
      pt d β R q.1 q.2 := by
  rintro ⟨j, s⟩ ⟨j', s'⟩ h
  have key : ∀ i, j i = j' i ∧ (s : Site d) i = (s' : Site d) i := by
    intro i
    have hs := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 s.2 i)
    have hs' := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 s'.2 i)
    have hi := congrFun h i
    simp only [pt] at hi
    have hP : (period β R : ℤ) = side R + 2 * rad β R + 1 := by simp [period]
    have := digit_unique (P := (period β R : ℤ)) (l := -(rad β R : ℤ))
      (a := ((j i : ℕ) : ℤ)) (b := ((j' i : ℕ) : ℤ)) (s := (s : Site d) i)
      (t := (s' : Site d) i) hs.1 (by omega) hs'.1 (by omega) (by linarith)
    exact ⟨Fin.ext (by exact_mod_cast this.1), this.2⟩
  exact Prod.ext (funext fun i => (key i).1) (Subtype.ext (funext fun i => (key i).2))

private lemma pt_off_injective (d : ℕ) (β : ℝ) (R : ℕ) :
    Function.Injective fun q : (Fin d → Fin (num β R)) × (Fin d → Fin (side R)) =>
      pt d β R q.1 (off q.2) := by
  rintro ⟨j, w⟩ ⟨j', w'⟩ h
  have key : ∀ i, j i = j' i ∧ w i = w' i := by
    intro i
    have hw := (w i).2
    have hw' := (w' i).2
    have hi := congrFun h i
    simp only [pt, off] at hi
    have hP : (period β R : ℤ) = side R + 2 * rad β R + 1 := by simp [period]
    have := digit_unique (P := (period β R : ℤ)) (l := 0)
      (a := ((j i : ℕ) : ℤ)) (b := ((j' i : ℕ) : ℤ)) (s := ((w i : ℕ) : ℤ))
      (t := ((w' i : ℕ) : ℤ)) (by omega) (by omega) (by omega) (by omega) (by linarith)
    exact ⟨Fin.ext (by exact_mod_cast this.1), Fin.ext (by exact_mod_cast this.2)⟩
  exact Prod.ext (funext fun i => (key i).1) (funext fun i => (key i).2)

private lemma pt_mem_box (d : ℕ) (β : ℝ) (R : ℕ) (j : Fin d → Fin (num β R))
    (w : Fin d → Fin (side R)) : pt d β R j (off w) ∈ box d R := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have hw := (w i).2
  have hj := (j i).2
  have h1 : ((j i : ℕ) + 1) * period β R ≤ 2 * R + 1 :=
    (Nat.mul_le_mul_right _ hj).trans (Nat.div_mul_le_self _ _)
  have h2 : (w i : ℕ) + 1 ≤ period β R := by
    unfold period
    omega
  have h3 : (j i : ℕ) * period β R + (w i : ℕ) ≤ 2 * R := by
    rw [add_mul, one_mul] at h1
    omega
  have h4 : ((j i : ℕ) : ℤ) * (period β R : ℤ) + ((w i : ℕ) : ℤ) ≤ 2 * R := by exact_mod_cast h3
  have h5 : (0 : ℤ) ≤ ((j i : ℕ) : ℤ) * (period β R : ℤ) := by positivity
  simp only [pt, off]
  omega

private lemma card_box (d R : ℕ) : (box d R).card = (2 * R + 1) ^ d := by
  have : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by
    rw [Int.card_Icc]
    omega
  simp [box, this]

private lemma side_pow_le (R : ℕ) : (side R : ℝ) ^ 4 ≤ R := by
  have h : (side R : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h 4).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

private lemma tendsto_quarter : Filter.Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 4 : ℝ))
    Filter.atTop Filter.atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_side : Filter.Tendsto (fun R => (side R : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun R => ?_)
    (tendsto_quarter.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have := Nat.lt_floor_add_one ((R : ℝ) ^ (1 / 4 : ℝ))
  unfold side
  linarith

private lemma tendsto_rad_div_side {β : ℝ} :
    Filter.Tendsto (fun R => (rad β R : ℝ) / side R) Filter.atTop (𝓝 0) := by
  have h1 : Filter.Tendsto (fun R : ℕ => Real.log R ^ (2 / β) / (R : ℝ) ^ (1 / 4 : ℝ))
      Filter.atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop (2 / β) (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
      ).comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun R : ℕ => 2 * (Real.log R ^ (2 / β) / (R : ℝ) ^ (1 / 4 : ℝ)
      + 2 / (R : ℝ) ^ (1 / 4 : ℝ))) Filter.atTop (𝓝 0) := by
    simpa using (h1.add (tendsto_quarter.const_div_atTop 2)).const_mul 2
  refine squeeze_zero' (.of_forall fun R => by positivity) ?_ h2
  filter_upwards [tendsto_quarter.eventually_ge_atTop 2, Filter.eventually_ge_atTop 1]
    with R hR hR1
  have hlog : 0 ≤ Real.log R ^ (2 / β) :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hR1)) _
  have hk : (rad β R : ℝ) ≤ Real.log R ^ (2 / β) + 2 := by
    have := Nat.ceil_lt_add_one hlog
    unfold rad
    push_cast
    linarith
  have hb : (R : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ side R := by
    have := Nat.lt_floor_add_one ((R : ℝ) ^ (1 / 4 : ℝ))
    unfold side
    linarith
  have hq : 0 < (R : ℝ) ^ (1 / 4 : ℝ) := by linarith
  refine (div_le_div₀ (by linarith) hk (by linarith) hb).trans_eq ?_
  field_simp

/-- The cubes fill the box up to a fraction that tends to zero. -/
private lemma tendsto_fill {β : ℝ} :
    Filter.Tendsto (fun R => ((num β R : ℝ) * side R) / (2 * R + 1)) Filter.atTop (𝓝 1) := by
  have hbinv : Filter.Tendsto (fun R => 1 / (side R : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_side.const_div_atTop 1
  have hratio : Filter.Tendsto (fun R => (period β R : ℝ) / side R) Filter.atTop (𝓝 1) := by
    have h : Filter.Tendsto (fun R => 1 + 2 * ((rad β R : ℝ) / side R) + 1 / (side R : ℝ))
        Filter.atTop (𝓝 1) := by
      simpa using ((tendsto_rad_div_side.const_mul 2).const_add 1).add hbinv
    refine h.congr' ?_
    filter_upwards [tendsto_side.eventually_gt_atTop 0] with R hR
    unfold period
    push_cast
    field_simp
  have hsideR : Filter.Tendsto (fun R : ℕ => (side R : ℝ) / (2 * R + 1)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun R => by positivity) ?_
      (tendsto_quarter.inv_tendsto_atTop)
    filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have h1 : (side R : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have h2 : ((R : ℝ) ^ (1 / 4 : ℝ)) * (R : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * R + 1 := by
      rw [← Real.rpow_add (by linarith)]
      have := Real.rpow_le_rpow_of_exponent_le hR' (show (1 / 4 + 1 / 4 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at this
      linarith
    have hq : 0 < (R : ℝ) ^ (1 / 4 : ℝ) := by positivity
    rw [Pi.inv_apply, inv_eq_one_div, div_le_div_iff₀ (by positivity) hq]
    nlinarith
  have hP : Filter.Tendsto (fun R : ℕ => (period β R : ℝ) / (2 * R + 1)) Filter.atTop (𝓝 0) := by
    have h := hratio.mul hsideR
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [tendsto_side.eventually_gt_atTop 0] with R hR
    field_simp
  have hlow : Filter.Tendsto (fun R : ℕ => (1 - (period β R : ℝ) / (2 * R + 1))
      * ((period β R : ℝ) / side R)⁻¹) Filter.atTop (𝓝 1) := by
    simpa using (hP.const_sub 1).mul (hratio.inv₀ one_ne_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [tendsto_side.eventually_gt_atTop 0] with R hR
    have hPpos : 0 < (period β R : ℝ) := by
      unfold period
      positivity
    have hn : 2 * R + 1 ≤ (num β R + 1) * period β R := by
      have h1 := Nat.lt_div_mul_add (a := 2 * R + 1) (b := period β R) (by unfold period; omega)
      unfold num
      rw [add_mul, one_mul]
      omega
    have hn' : (2 * R + 1 : ℝ) - period β R ≤ num β R * period β R := by
      have : (2 * R + 1 : ℝ) ≤ (num β R + 1) * period β R := by exact_mod_cast hn
      linarith
    have e : (1 - (period β R : ℝ) / (2 * R + 1)) * ((period β R : ℝ) / side R)⁻¹
        = ((2 * R + 1 : ℝ) - period β R) * side R / (period β R * (2 * R + 1)) := by
      field_simp
    have e' : (num β R : ℝ) * side R / (2 * R + 1)
        = num β R * period β R * side R / (period β R * (2 * R + 1)) := by
      field_simp
    rw [e, e']
    gcongr
  · refine .of_forall fun R => ?_
    have h1 : num β R * side R ≤ 2 * R + 1 := by
      refine (Nat.mul_le_mul_left _ ?_).trans (Nat.div_mul_le_self (2 * R + 1) (period β R))
      unfold period
      omega
    rw [div_le_one (by positivity)]
    exact_mod_cast h1

/-- The error of the boxes, even multiplied by the square root of the volume, tends to zero. -/
private lemma tendsto_error (d : ℕ) {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    Filter.Tendsto (fun R => Real.sqrt (box d R).card * Real.exp (-c * (rad β R : ℝ) ^ β))
      Filter.atTop (𝓝 0) := by
  have hlog : Filter.Tendsto (fun R : ℕ => Real.log R) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun R : ℕ => (d : ℝ) * Real.log 3
      + Real.log R * ((d : ℝ) - c * Real.log R)) Filter.atTop Filter.atBot := by
    refine tendsto_const_nhds.add_atBot (hlog.atTop_mul_atBot₀ ?_)
    have h := Filter.tendsto_neg_atTop_atBot.comp (hlog.const_mul_atTop hc)
    exact tendsto_const_nhds.add_atBot h
  refine squeeze_zero' (.of_forall fun R => by positivity) ?_ (Real.tendsto_exp_atBot.comp h1)
  filter_upwards [Filter.eventually_ge_atTop 1] with R hR
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl : 0 ≤ Real.log R := Real.log_nonneg hR'
  have h2 : Real.log R ^ 2 ≤ (rad β R : ℝ) ^ β := by
    have h3 : Real.log R ^ (2 / β) ≤ rad β R := by
      have := Nat.le_ceil (Real.log R ^ (2 / β))
      unfold rad
      push_cast
      linarith
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (Real.rpow_nonneg hl _) h3 hβ.le)
    rw [← Real.rpow_mul hl, div_mul_cancel₀ _ hβ.ne', Real.rpow_two]
  have h4 : Real.sqrt (box d R).card ≤ Real.exp ((d : ℝ) * (Real.log 3 + Real.log R)) := by
    have h5 : ((box d R).card : ℝ) ≤ (3 * R) ^ d := by
      rw [card_box]
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) d
    have h6 : (1 : ℝ) ≤ (box d R).card := by
      rw [card_box]
      exact_mod_cast Nat.one_le_pow d (2 * R + 1) (by omega)
    have h7 : Real.sqrt (box d R).card ≤ (box d R).card :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    refine h7.trans (h5.trans_eq ?_)
    rw [← Real.log_mul (by norm_num) (by positivity), Real.exp_nat_mul,
      Real.exp_log (by positivity)]
  refine (mul_le_mul h4 (Real.exp_le_exp.2 (show -c * (rad β R : ℝ) ^ β
    ≤ -c * Real.log R ^ 2 by nlinarith)) (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add, Function.comp_apply]
  congr 1
  ring

theorem Clt_holds : Clt := by
  intro hV d lam p β hd hlam hβ h σ2 _ hσ f
  have := isProbabilityMeasure_stackMeasure hd hlam p
  obtain ⟨hsum, hlim⟩ := hV d lam p β hd hlam hβ h
  obtain ⟨C, c, hc, happ⟩ := h.local_approx
  set μ := stackMeasure d lam p with hμ
  set K := ∑' z : Site d, |covU d lam p 0 z| with hK
  set μ0 := ∫ ω, uInf d ω 0 ∂μ with hμ0
  have hK0 : 0 ≤ K := tsum_nonneg fun z => abs_nonneg _
  have hmean : ∀ x, ∫ ω, uInf d ω x ∂μ = μ0 := fun x => by
    simpa using integral_uInf_pow hd hlam p x 1
  have huL : ∀ x, MemLp (fun ω => uInf d ω x) 4 μ := h.memLp4
  have hUL : ∀ R x, MemLp (fun ω => uBox d R ω x) 4 μ := fun R x => memLp_uBox h R x
  have hUm : ∀ R x, Measurable fun ω : Stacks d => uBox d R ω x := by
    intro R x
    simp only [uBox_eq_boxFun]
    exact (measurable_boxFun d R).comp (Measurable.of_eval fun w => measurable_siteVar d _)
  set e : ℕ → Site d → ℝ := fun R x => ∫ ω, uBox d (rad β R) ω x ∂μ with he
  set X : ∀ R, (Fin d → Fin (num β R)) → Stacks d → ℝ := fun R j ω =>
    (∑ w : Fin d → Fin (side R), (uBox d (rad β R) ω (pt d β R j (off w))
      - e R (pt d β R j (off w)))) / Real.sqrt (box d R).card with hX
  set S : ℕ → Stacks d → ℝ := fun R ω => normSum d lam p R ω with hS
  set Y : ℕ → Stacks d → ℝ := fun R ω => ∑ j, X R j ω with hY
  have hXm : ∀ R j, Measurable (X R j) := fun R j =>
    (Finset.measurable_sum _ fun w _ => (hUm _ _).sub_const _).div_const _
  have hcent : ∀ R x, MemLp (fun ω => uBox d (rad β R) ω x - e R x) 4 μ := fun R x =>
    (hUL _ _).sub (memLp_const _)
  have hX4 : ∀ R j, MemLp (X R j) 4 μ := by
    intro R j
    have := (memLp_finsetSum (Finset.univ : Finset (Fin d → Fin (side R))) fun w _ =>
      hcent R (pt d β R j (off w))).mul_const (Real.sqrt (box d R).card)⁻¹
    simpa only [hX, div_eq_mul_inv] using this
  have hX0 : ∀ R j, ∫ ω, X R j ω ∂μ = 0 := by
    intro R j
    simp only [hX]
    rw [integral_div, integral_finsetSum _ fun w _ =>
      (hcent R (pt d β R j (off w))).integrable (by norm_num)]
    rw [Finset.sum_eq_zero fun w _ => ?_, zero_div]
    rw [integral_sub ((hUL _ _).integrable (by norm_num)) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    exact sub_self _
  -- the cubes are independent
  have hind : ∀ R, iIndepFun (X R) μ := by
    intro R
    have hb := iIndep_blocks hd hlam p
      (fun q : (Fin d → Fin (num β R)) × window d β R => pt d β R q.1 q.2)
      (pt_window_injective d β R)
    set g : (j : Fin d → Fin (num β R)) → (window d β R → ℕ × (ℕ → Instr d)) → ℝ := fun j v =>
      (∑ w : Fin d → Fin (side R), (boxFun d (rad β R)
          (fun u => v ⟨(u : Site d) + off w, mem_window u w⟩)
        - e R (pt d β R j (off w)))) / Real.sqrt (box d R).card with hg
    have hgm : ∀ j, Measurable (g j) := fun j =>
      (Finset.measurable_sum _ fun w _ => ((measurable_boxFun d _).comp
        (Measurable.of_eval fun u => measurable_pi_apply _)).sub_const _).div_const _
    have hXg : X R = fun j => g j ∘ fun ω (s : window d β R) => siteVar d (pt d β R j s) ω := by
      funext j ω
      simp only [hX, hg, Function.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      congr 1
      rw [uBox_eq_boxFun]
      congr 1
      funext u
      have : (u : Site d) + pt d β R j (off w) = pt d β R j ((u : Site d) + off w) := by
        funext i
        simp only [pt, Pi.add_apply]
        ring
      rw [this]
    rw [hXg]
    exact hb.comp g hgm
  -- fourth moments
  set M4 := ∫ ω, uInf d ω 0 ^ 4 ∂μ with hM4
  have hM40 : 0 ≤ M4 := integral_nonneg fun ω => pow_nonneg (uInf_nonneg d ω 0) 4
  have hpow : ∀ (g : Stacks d → ℝ), MemLp g 4 μ → ∀ n : ℕ, n ≤ 4 →
      Integrable (fun ω => g ω ^ n) μ := by
    intro g hg n hn
    have h1 := (hg.mono_exponent (p := (n : ℝ≥0∞)) (by exact_mod_cast hn)).integrable_norm_pow'
    refine (integrable_norm_iff (hg.aestronglyMeasurable.pow n)).1 ?_
    simpa [norm_pow] using h1
  have hsqle : ∀ g : Stacks d → ℝ, MemLp g 2 μ → (∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂μ := by
    intro g hg
    have h1 := variance_nonneg g μ
    rw [variance_eq_sub hg] at h1
    exact sub_nonneg.1 h1
  have hcent4 : ∀ R x, ∫ ω, (uBox d (rad β R) ω x - e R x) ^ 4 ∂μ ≤ 16 * M4 := by
    intro R x
    have hU4 := hpow _ (hUL (rad β R) x) 4 le_rfl
    have hU2 := hpow _ (hUL (rad β R) x) 2 (by norm_num)
    have hle : ∫ ω, uBox d (rad β R) ω x ^ 4 ∂μ ≤ M4 := by
      rw [hM4, ← integral_uInf_pow hd hlam p x 4]
      refine integral_mono_ae hU4 (hpow _ (huL x) 4 le_rfl) ?_
      filter_upwards [h.finite] with ω hω
      exact pow_le_pow_left₀ (uBox_nonneg _ _ _ _) (uBox_le_uInf _ _ _ _ (hω x)) 4
    have he4 : e R x ^ 4 ≤ ∫ ω, uBox d (rad β R) ω x ^ 4 ∂μ := by
      have h1 := hsqle _ ((hUL (rad β R) x).mono_exponent (by norm_num))
      have h2 : MemLp (fun ω => uBox d (rad β R) ω x ^ 2) 2 μ := by
        refine (memLp_two_iff_integrable_sq ((hUm _ _).pow_const 2).aestronglyMeasurable).2 ?_
        simpa [← pow_mul] using hU4
      have h3 := hsqle _ h2
      simp only [← pow_mul] at h3
      calc e R x ^ 4 = (e R x ^ 2) ^ 2 := by ring
        _ ≤ (∫ ω, uBox d (rad β R) ω x ^ 2 ∂μ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ ≤ _ := h3
    have hb : ∀ ω, (uBox d (rad β R) ω x - e R x) ^ 4
        ≤ 8 * (uBox d (rad β R) ω x ^ 4 + e R x ^ 4) := by
      intro ω
      set a := uBox d (rad β R) ω x
      set b := e R x
      have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
      calc (a - b) ^ 4 = ((a - b) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ ≤ 8 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    have hsum4 : Integrable (fun ω => uBox d (rad β R) ω x ^ 4 + e R x ^ 4) μ :=
      hU4.add (integrable_const _)
    refine (integral_mono (hpow _ (hcent R x) 4 le_rfl) (hsum4.const_mul 8) hb).trans ?_
    rw [integral_const_mul, integral_add hU4 (integrable_const _), integral_const, probReal_univ,
      one_smul]
    linarith
  have hfour : Filter.Tendsto (fun R => ∑ j, ∫ ω, X R j ω ^ 4 ∂μ) Filter.atTop (𝓝 0) := by
    have hbound : Filter.Tendsto (fun R : ℕ => 16 * M4 * ((R : ℝ) ^ (1 / 4 : ℝ))⁻¹)
        Filter.atTop (𝓝 0) := by
      simpa using tendsto_quarter.inv_tendsto_atTop.const_mul (16 * M4)
    refine squeeze_zero' (.of_forall fun R => Finset.sum_nonneg fun j _ =>
      integral_nonneg fun ω => Even.pow_nonneg (by decide) _) ?_ hbound
    filter_upwards [Filter.eventually_ge_atTop 1] with R hR
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    set B : ℝ := ((box d R).card : ℝ) with hB
    have hBpos : 0 < B := by
      rw [hB, card_box]
      positivity
    set n : ℝ := (side R : ℝ) ^ d with hn
    have hn0 : 0 ≤ n := by positivity
    have hcube : ∀ j, ∫ ω, X R j ω ^ 4 ∂μ ≤ n ^ 4 * (16 * M4) / B ^ 2 := by
      intro j
      set a : (Fin d → Fin (side R)) → Stacks d → ℝ := fun w ω =>
        uBox d (rad β R) ω (pt d β R j (off w)) - e R (pt d β R j (off w)) with ha
      have hcard : ((Finset.univ : Finset (Fin d → Fin (side R))).card : ℝ) = n := by
        simp [hn]
      have hpt : ∀ ω, (∑ w, a w ω) ^ 4 ≤ n ^ 3 * ∑ w, a w ω ^ 4 := by
        intro ω
        have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun w => |a w ω|)
          (fun w _ => abs_nonneg _) 3
        have h2 : |∑ w, a w ω| ^ 4 ≤ (∑ w, |a w ω|) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 4
        rw [Even.pow_abs (by decide)] at h2
        simp only [Even.pow_abs (show Even (3 + 1) by decide)] at h1
        rw [hcard] at h1
        exact h2.trans h1
      have e1 : ∀ ω, X R j ω ^ 4 = (∑ w, a w ω) ^ 4 / B ^ 2 := by
        intro ω
        have : Real.sqrt B ^ 4 = B ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hBpos.le]
        simp only [hX, ha, div_pow, ← hB, this]
      simp only [e1]
      rw [integral_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hai : ∀ w, Integrable (fun ω => a w ω ^ 4) μ := fun w =>
        hpow _ (hcent R _) 4 le_rfl
      have hsi : Integrable (fun ω => (∑ w, a w ω) ^ 4) μ :=
        hpow _ (memLp_finsetSum _ fun w _ => hcent R _) 4 le_rfl
      refine (integral_mono hsi ((integrable_finsetSum _ fun w _ => hai w).const_mul _)
        hpt).trans ?_
      rw [integral_const_mul, integral_finsetSum _ fun w _ => hai w]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hcent4 R _)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      ring
    refine (Finset.sum_le_sum fun j _ => hcube j).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hnum : ((Finset.univ : Finset (Fin d → Fin (num β R))).card : ℝ) = (num β R : ℝ) ^ d := by
      simp
    rw [hnum]
    have hfit : (num β R : ℝ) ^ d * n ≤ B := by
      rw [hn, ← mul_pow, hB, card_box]
      have : num β R * side R ≤ 2 * R + 1 := by
        refine (Nat.mul_le_mul_left _ ?_).trans (Nat.div_mul_le_self (2 * R + 1) (period β R))
        unfold period
        omega
      exact_mod_cast Nat.pow_le_pow_left this d
    have hn3 : n ^ 3 / B ≤ ((R : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      have hbR : (side R : ℝ) ^ 3 / R ≤ ((R : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
        have h1 : (side R : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
        have h2 : ((R : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = R := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        have hq : 0 < (R : ℝ) ^ (1 / 4 : ℝ) := by positivity
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hq, one_mul]
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3)
          hq.le).trans_eq ?_
        rw [← pow_succ]
        exact h2
      have h1 : (side R : ℝ) ^ 3 / R ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h2 : side R ^ 3 ≤ R := by
          have h3 : side R ^ 4 ≤ R := by exact_mod_cast side_pow_le R
          rcases Nat.eq_zero_or_pos (side R) with h0 | h0
          · simp [h0]
          · exact (Nat.pow_le_pow_right h0 (by norm_num)).trans h3
        exact_mod_cast h2
      have h4 : n ^ 3 / B ≤ ((side R : ℝ) ^ 3 / R) ^ d := by
        rw [div_pow, hn, ← pow_mul, ← pow_mul, mul_comm d 3]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        rw [hB, card_box]
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith) d
      exact h4.trans ((pow_le_of_le_one (by positivity) h1 (by omega)).trans hbR)
    calc (num β R : ℝ) ^ d * (n ^ 4 * (16 * M4) / B ^ 2)
        = 16 * M4 * (((num β R : ℝ) ^ d * n) * (n ^ 3 / B) / B) := by
          field_simp
      _ ≤ 16 * M4 * (B * (n ^ 3 / B) / B) := by gcongr
      _ = 16 * M4 * (n ^ 3 / B) := by rw [mul_div_cancel_left₀ _ hBpos.ne']
      _ ≤ 16 * M4 * ((R : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by gcongr
  -- the sum over the cubes is close to the full sum
  set D : ℕ → Stacks d → ℝ := fun R ω => S R ω - Y R ω with hD
  set img : ℕ → Finset (Site d) := fun R =>
    Finset.univ.image fun q : (Fin d → Fin (num β R)) × (Fin d → Fin (side R)) =>
      pt d β R q.1 (off q.2) with himg
  have himgsub : ∀ R, img R ⊆ box d R := by
    intro R x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hx
    exact pt_mem_box d β R q.1 q.2
  have himgcard : ∀ R, (img R).card = (num β R * side R) ^ d := by
    intro R
    rw [himg, Finset.card_image_of_injective _ (pt_off_injective d β R)]
    simp [mul_pow]
  have hcu : ∀ x, MemLp (fun ω => uInf d ω x - μ0) 2 μ := fun x =>
    ((huL x).mono_exponent (by norm_num)).sub (memLp_const _)
  have hcU : ∀ R x, MemLp (fun ω => uBox d (rad β R) ω x - e R x) 2 μ := fun R x =>
    (hcent R x).mono_exponent (by norm_num)
  set E : ℕ → Site d → Stacks d → ℝ := fun R x ω =>
    (uInf d ω x - μ0) - (uBox d (rad β R) ω x - e R x) with hE
  have hEL : ∀ R x, MemLp (E R x) 2 μ := fun R x => (hcu x).sub (hcU R x)
  set rem : ℕ → Stacks d → ℝ := fun R ω => ∑ x ∈ box d R \ img R, (uInf d ω x - μ0) with hrem
  have hremL : ∀ R, MemLp (rem R) 2 μ := fun R => memLp_finsetSum _ fun x _ => hcu x
  have hDeq : ∀ R, D R = (Real.sqrt (box d R).card)⁻¹ • (rem R + ∑ x ∈ img R, E R x) := by
    intro R
    funext ω
    have hYimg : Y R ω = (∑ x ∈ img R, (uBox d (rad β R) ω x - e R x))
        / Real.sqrt (box d R).card := by
      simp only [hY, hX]
      rw [← Finset.sum_div, himg, Finset.sum_image fun a _ b _ hab => pt_off_injective d β R hab,
        Fintype.sum_prod_type]
    have hSx : S R ω = (∑ x ∈ box d R, (uInf d ω x - μ0)) / Real.sqrt (box d R).card := by
      simp only [hS, normSum, ← hμ, hmean]
    simp only [hD, hYimg, hSx, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, hE,
      hrem]
    rw [← Finset.sum_sdiff (himgsub R)]
    simp only [Finset.sum_sub_distrib]
    ring
  have hDL : ∀ R, MemLp (D R) 2 μ := fun R => by
    rw [hDeq]
    exact ((hremL R).add (memLp_finsetSum' _ fun x _ => hEL R x)).const_smul _
  have hEn : ∀ R, 1 ≤ rad β R → ∀ x, lpNorm (E R x) 2 μ
      ≤ |C| * Real.exp (-c * (rad β R : ℝ) ^ β) := by
    intro R hR x
    have hdiff : MemLp (fun ω => uInf d ω x - uBox d (rad β R) ω x) 2 μ :=
      ((huL x).mono_exponent (by norm_num)).sub ((hUL _ x).mono_exponent (by norm_num))
    have h1 : lpNorm (fun ω => uInf d ω x - uBox d (rad β R) ω x) 2 μ
        ≤ |C| * Real.exp (-c * (rad β R : ℝ) ^ β) := by
      rw [← toReal_eLpNorm]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((happ x _ hR).trans ?_)
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _))
    have h2 : lpNorm (E R x) 2 μ ^ 2
        ≤ lpNorm (fun ω => uInf d ω x - uBox d (rad β R) ω x) 2 μ ^ 2 := by
      have hEeq : E R x = fun ω => (uInf d ω x - uBox d (rad β R) ω x) - (μ0 - e R x) := by
        funext ω
        simp only [hE]
        ring
      have hE0 : ∫ ω, E R x ω ∂μ = 0 := by
        simp only [hE]
        rw [integral_sub ((hcu x).integrable one_le_two) ((hcU R x).integrable one_le_two),
          integral_sub ((huL x).integrable (by norm_num)) (integrable_const _),
          integral_sub ((hUL _ x).integrable (by norm_num)) (integrable_const _), hmean]
        simp [he]
      rw [lpNorm_two_sq (hEL R x).aestronglyMeasurable,
        lpNorm_two_sq hdiff.aestronglyMeasurable,
        ← variance_of_integral_eq_zero (hEL R x).aestronglyMeasurable.aemeasurable hE0, hEeq,
        variance_sub_const hdiff.aestronglyMeasurable]
      exact variance_le_expectation_sq hdiff.aestronglyMeasurable
    exact (le_of_sq_le_sq h2 lpNorm_nonneg).trans h1
  have hremn : ∀ R, lpNorm (rem R) 2 μ ^ 2 ≤ (box d R \ img R).card * K := by
    intro R
    have h0 : ∫ ω, rem R ω ∂μ = 0 := by
      simp only [hrem]
      rw [integral_finsetSum _ fun x _ => (hcu x).integrable one_le_two]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [integral_sub ((huL x).integrable (by norm_num)) (integrable_const _), hmean]
      simp
    have hv : variance (rem R) μ
        = variance (fun ω => ∑ x ∈ box d R \ img R, uInf d ω x) μ := by
      have : rem R = fun ω => (∑ x ∈ box d R \ img R, uInf d ω x)
          - (box d R \ img R).card * μ0 := by
        funext ω
        simp only [hrem, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [this, variance_sub_const (Finset.measurable_fun_sum _
        fun x _ => measurable_uInf d x).aestronglyMeasurable]
    rw [lpNorm_two_sq (hremL R).aestronglyMeasurable,
      ← variance_of_integral_eq_zero (hremL R).aestronglyMeasurable.aemeasurable h0, hv,
      variance_sum_uInf hd hlam h]
    have h1 : ∀ x ∈ box d R \ img R, ∑ y ∈ box d R \ img R, covU d lam p 0 (y - x) ≤ K := by
      intro x _
      have h2 : ∑ y ∈ box d R \ img R, |covU d lam p 0 (y - x)| ≤ K := by
        rw [← Finset.sum_image (f := fun z => |covU d lam p 0 z|) (g := fun y => y - x)
          fun a _ b _ hab => sub_left_injective hab]
        exact hsum.sum_le_tsum _ fun z _ => abs_nonneg _
      exact (Finset.sum_le_sum fun y _ => le_abs_self _).trans h2
    exact (Finset.sum_le_sum h1).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hDn : Filter.Tendsto (fun R => lpNorm (D R) 2 μ) Filter.atTop (𝓝 0) := by
    have hfrac : Filter.Tendsto (fun R => Real.sqrt (K * (1
        - (((num β R : ℝ) * side R) / (2 * R + 1)) ^ d))) Filter.atTop (𝓝 0) := by
      have h1 := (((tendsto_fill (β := β)).pow d).const_sub 1).const_mul K
      simpa using h1.sqrt
    have hbound := hfrac.add ((tendsto_error d hβ hc).const_mul |C|)
    rw [mul_zero, add_zero] at hbound
    refine squeeze_zero (fun R => lpNorm_nonneg) (fun R => ?_) hbound
    set B : ℝ := ((box d R).card : ℝ) with hB
    have hBpos : 0 < B := by
      rw [hB, card_box]
      positivity
    have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hBpos
    have hk1 : 1 ≤ rad β R := Nat.le_add_left 1 _
    rw [hDeq, lpNorm_const_smul, coe_nnnorm, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← hB]
    have htri : lpNorm (rem R + ∑ x ∈ img R, E R x) 2 μ
        ≤ lpNorm (rem R) 2 μ + (img R).card * (|C| * Real.exp (-c * (rad β R : ℝ) ^ β)) := by
      refine (lpNorm_add_le (hremL R) one_le_two).trans (add_le_add le_rfl ?_)
      refine (lpNorm_sum_le (fun x _ => hEL R x) one_le_two).trans ?_
      exact (Finset.sum_le_sum fun x _ => hEn R hk1 x).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have h1 : lpNorm (rem R) 2 μ / Real.sqrt B ≤ Real.sqrt (K * (1
        - (((num β R : ℝ) * side R) / (2 * R + 1)) ^ d)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt hBpos.le, div_le_iff₀ hBpos]
      refine (hremn R).trans_eq ?_
      have hc1 : ((box d R \ img R).card : ℝ) = B - ((num β R : ℝ) * side R) ^ d := by
        rw [Finset.card_sdiff_of_subset (himgsub R),
          Nat.cast_sub (Finset.card_le_card (himgsub R)), himgcard]
        push_cast
        rfl
      have hB' : B = (2 * (R : ℝ) + 1) ^ d := by
        rw [hB, card_box]
        push_cast
        ring
      rw [hc1, div_pow, ← hB']
      field_simp
    have h2 : (img R).card * (|C| * Real.exp (-c * (rad β R : ℝ) ^ β)) / Real.sqrt B
        ≤ |C| * (Real.sqrt B * Real.exp (-c * (rad β R : ℝ) ^ β)) := by
      have h3 : ((img R).card : ℝ) ≤ B := by
        rw [hB]
        exact_mod_cast Finset.card_le_card (himgsub R)
      rw [div_le_iff₀ hsB]
      have e : |C| * (Real.sqrt B * Real.exp (-c * (rad β R : ℝ) ^ β)) * Real.sqrt B
          = B * (|C| * Real.exp (-c * (rad β R : ℝ) ^ β)) := by
        have := Real.mul_self_sqrt hBpos.le
        linear_combination (|C| * Real.exp (-c * (rad β R : ℝ) ^ β)) * this
      rw [e]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    rw [inv_mul_eq_div]
    refine (div_le_div_of_nonneg_right htri hsB.le).trans ?_
    rw [add_div]
    exact add_le_add h1 h2
  have hSm : ∀ R, Measurable (S R) := fun R =>
    (Finset.measurable_sum _ fun x _ => (measurable_uInf d x).sub_const _).div_const _
  have hYm : ∀ R, Measurable (Y R) := fun R => Finset.measurable_sum _ fun j _ => hXm R j
  have hSL : ∀ R, MemLp (S R) 2 μ := by
    intro R
    have h1 := (memLp_finsetSum (box d R) fun x (_ : x ∈ box d R) => hcu x).mul_const
      (Real.sqrt (box d R).card)⁻¹
    refine h1.ae_eq (.of_forall fun ω => ?_)
    simp only [hS, normSum, ← hμ, hmean, div_eq_mul_inv]
  have hYL : ∀ R, MemLp (Y R) 2 μ := fun R =>
    memLp_finsetSum _ fun j _ => (hX4 R j).mono_exponent (by norm_num)
  -- variances
  have hSn : Filter.Tendsto (fun R => lpNorm (S R) 2 μ) Filter.atTop (𝓝 (Real.sqrt σ2)) := by
    have h1 : ∀ R, lpNorm (S R) 2 μ = Real.sqrt
        (variance (fun ω => ∑ x ∈ box d R, uInf d ω x) μ / (box d R).card) := by
      intro R
      have h2 : ∫ ω, S R ω ^ 2 ∂μ
          = variance (fun ω => ∑ x ∈ box d R, uInf d ω x) μ / (box d R).card := by
        have hm : Measurable fun ω => ∑ x ∈ box d R, uInf d ω x :=
          Finset.measurable_sum _ fun x _ => measurable_uInf d x
        have hI : ∫ ω, ∑ x ∈ box d R, uInf d ω x ∂μ = (box d R).card * μ0 := by
          rw [integral_finsetSum _ fun x _ => (huL x).integrable (by norm_num)]
          simp only [hmean, Finset.sum_const, nsmul_eq_mul]
        rw [variance_eq_integral hm.aemeasurable, ← integral_div]
        refine integral_congr_ae (.of_forall fun ω => ?_)
        simp only [hS, normSum, ← hμ, hmean, hI, div_pow, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [← h2, ← lpNorm_two_sq (hSL R).aestronglyMeasurable, Real.sqrt_sq lpNorm_nonneg]
    simp only [h1]
    rw [hσ]
    exact hlim.sqrt
  have hYn : Filter.Tendsto (fun R => lpNorm (Y R) 2 μ) Filter.atTop (𝓝 (Real.sqrt σ2)) := by
    have h1 : Filter.Tendsto (fun R => lpNorm (Y R) 2 μ - lpNorm (S R) 2 μ)
        Filter.atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun R => ?_) hDn
      have hYS : Y R = S R - D R := by
        funext ω
        simp [hD]
      have hSY : S R = Y R + D R := by
        funext ω
        simp [hD]
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      constructor
      · have h2 : lpNorm (Y R) 2 μ ≤ lpNorm (S R) 2 μ + lpNorm (D R) 2 μ := by
          rw [hYS]
          exact lpNorm_sub_le (hSL R) one_le_two
        linarith
      · have h2 : lpNorm (S R) 2 μ ≤ lpNorm (Y R) 2 μ + lpNorm (D R) 2 μ := by
          conv_lhs => rw [hSY]
          exact lpNorm_add_le (hYL R) one_le_two
        linarith
    simpa only [sub_add_cancel, zero_add] using h1.add hSn
  have hvar : Filter.Tendsto (fun R => ∑ j, ∫ ω, X R j ω ^ 2 ∂μ) Filter.atTop (𝓝 σ2) := by
    have h1 : ∀ R, ∑ j, ∫ ω, X R j ω ^ 2 ∂μ = lpNorm (Y R) 2 μ ^ 2 := by
      intro R
      have h2 : ∀ j, MemLp (X R j) 2 μ := fun j => (hX4 R j).mono_exponent (by norm_num)
      have hY0 : ∫ ω, Y R ω ∂μ = 0 := by
        simp only [hY]
        rw [integral_finsetSum _ fun j _ => (h2 j).integrable one_le_two]
        exact Finset.sum_eq_zero fun j _ => hX0 R j
      have hYs : Y R = ∑ j, X R j := by
        funext ω
        simp [hY, Finset.sum_apply]
      rw [lpNorm_two_sq (hYL R).aestronglyMeasurable,
        ← variance_of_integral_eq_zero (hYm R).aemeasurable hY0, hYs,
        IndepFun.variance_sum (fun j _ => h2 j) fun i _ j _ hij => (hind R).indepFun hij]
      exact Finset.sum_congr rfl fun j _ =>
        (variance_of_integral_eq_zero (hXm R j).aemeasurable (hX0 R j)).symm
    simp only [h1]
    have h3 := hYn.pow 2
    rwa [Real.sq_sqrt σ2.coe_nonneg] at h3
  have hclose : Filter.Tendsto (fun R => ∫ ω, |S R ω - Y R ω| ∂μ) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun R => integral_nonneg fun ω => abs_nonneg _) (fun R => ?_) hDn
    have h1 := hsqle (fun ω => |D R ω|) (hDL R).abs
    simp only [sq_abs] at h1
    rw [← lpNorm_two_sq (hDL R).aestronglyMeasurable] at h1
    exact le_of_sq_le_sq h1 lpNorm_nonneg
  refine tendsto_integral_of_charFun S hSm σ2 (fun t => ?_) f
  refine tendsto_charFun_of_close S Y hSm hYm (fun R => (hDL R).integrable one_le_two) hclose t _ ?_
  exact tendsto_row_charFun X hXm hind hX4 hX0 σ2 hvar hfour t

end ArwLocalization
