/-
`paths:th:sep` for stacks whose bits are not independent: the proof for activated random walk of `Paths/SepPiece`, with
the coupling of the gap lists with an error in the place of the exact one.
-/
import PairedD1.Gaps.Statements
import PairedD1.Paths.Sep

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

set_option maxHeartbeats 2000000 in
/-- Lines 1085 to 1096: at all large levels the discrete maps of the separated boxes agree with
those of independent copies, outside probability `2 C ∑ e^{-t}`. The gaps are coupled with an
error, with `D L` unused gaps between two windows. -/
lemma SepPiece_disc_gap (𝓜 : Set Model) (hGC : ArwPaired.GapCoupling 𝓜)
    (hSI : ShiftId) (hSL : ShiftLaw 𝓜) (hST : ShiftTail 𝓜)
    (hGA : GoodAE 𝓜) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S)
    (hR : RateHyp S) (CL : ℝ) (hCL : 0 < CL)
    (hloc : ∀ (l : ℝ), 0 < l → ∀ n' : ℕ → ℕ,
      Tendsto (fun j => (n' j : ℝ) / S.n j) atTop (𝓝 l) → ∀ h t : ℝ, 1 ≤ h → 1 ≤ t →
      ∀ θ : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        lawLeft lam {ω | ∃ a c : ℤ,
          |(a : ℝ)| ≤ h * bigD (S.Q j) (n' j) ∧ |(c : ℝ)| ≤ h * bigD (S.Q j) (n' j) ∧
          ∃ i : Fin (n' j), CL * (h + t) * bigD (S.Q j) (n' j)
            < |(zsolS (balanced (lam.rho) (θ j)) ω 0 (n' j) a c i : ℝ)|
              + |(ysolS (balanced (lam.rho) (θ j)) ω 0 (n' j) a c i : ℝ)|}
          ≤ ENNReal.ofReal (CL * Real.exp (-t) + ε))
    (l : ℚ) (hl : 0 < l) (hq : 0 < q l) (k : ℕ) (α γ h t : Fin k → ℝ)
    (hh : ∀ j, 1 ≤ h j) (ht : ∀ j, 1 ≤ t j)
    (hsep : ∀ i j, i ≠ j → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (12 * CL + 4) * (h i + t i) * ((l : ℝ) * q l) + (12 * CL + 4) * (h j + t j) * ((l : ℝ) * q l)
        < |(1 - s) * (α i - α j) + s * (γ i - γ j)|)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, DiscAgree lam 0 S i l α γ (fun j => h j * ((l : ℝ) * q l))
      ((l : ℝ) * q l) (2 * CL * ∑ j, Real.exp (-t j)) ε := by
  have hlam := hS.lam_mem
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (l : ℝ) * q l := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLdef]; exact mul_pos hlR hq
  rw [← hLdef]
  have hsrc : ∃ src : ℤ → ℤ, src = balanced (lam.rho) 0 := ⟨_, rfl⟩
  obtain ⟨src, hsrc⟩ := hsrc
  -- the scales
  have hN : Tendsto (fun i => (S.n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hS.n_top
  have hunit : Tendsto (fun i => S.unit i) atTop atTop := by
    have h4 : Tendsto (fun i => (S.n i : ℝ) ^ (1 / 2 - 1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 4)).comp hN
    exact tendsto_atTop_mono' atTop ((hR (1 / 4) (by norm_num)).mono fun i hi => hi.1) h4
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, m = fun i => ⌊(S.n i : ℚ) * l⌋.toNat := ⟨_, rfl⟩
  have hmZ : ∀ i, (m i : ℤ) = ⌊(S.n i : ℚ) * l⌋ := by
    intro i
    rw [hm]
    exact Int.toNat_of_nonneg (Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) hl.le))
  have hmR : ∀ i, (m i : ℝ) = (⌊(S.n i : ℝ) * (l : ℝ)⌋ : ℝ) := by
    intro i
    have h1 : ⌊(S.n i : ℝ) * (l : ℝ)⌋ = ⌊(S.n i : ℚ) * l⌋ := by
      have h2 := Rat.floor_cast (α := ℝ) ((S.n i : ℚ) * l)
      push_cast at h2
      exact h2
    rw [h1, ← hmZ i]
    push_cast
    rfl
  have hmN : Tendsto (fun i => (m i : ℝ) / S.n i) atTop (𝓝 (l : ℝ)) := by
    refine (SepPiece_floor_div _ hN (l : ℝ)).congr fun i => ?_
    rw [hmR]
  have hDtop : Tendsto (fun i => S.inUnit i) atTop atTop := by
    unfold Scales.inUnit
    exact hN.atTop_mul_atTop₀ hunit
  have hDm : Tendsto (fun i => bigD (S.Q i) (m i) / S.inUnit i) atTop (𝓝 L) := by
    have h1 := hS.conv m (l : ℝ) hlR hmN
    have h2 := hmN.add hN.inv_tendsto_atTop
    rw [add_zero] at h2
    rw [hLdef]
    refine (h2.mul h1).congr fun i => ?_
    unfold bigD Scales.inUnit
    simp only [Pi.inv_apply]
    ring
  -- the changes of origin
  obtain ⟨d, hd⟩ : ∃ d : Fin k → ℕ → ℤ, d = fun j i => ⌊S.inUnit i * α j⌋ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Fin k → ℕ → ℤ, J = fun j i => ⌊S.unit i * ((γ j - α j) / l)⌋ :=
    ⟨_, rfl⟩
  have hdD : ∀ j, Tendsto (fun i => (d j i : ℝ) / S.inUnit i) atTop (𝓝 (α j)) := by
    intro j
    rw [hd]
    exact SepPiece_floor_div _ hDtop (α j)
  have hJQ : ∀ j, Tendsto (fun i => (J j i : ℝ) / S.unit i) atTop (𝓝 ((γ j - α j) / l)) := by
    intro j
    rw [hJ]
    exact SepPiece_floor_div _ hunit _
  have hJD : ∀ j, Tendsto (fun i => (J j i : ℝ) / S.inUnit i) atTop (𝓝 0) := by
    intro j
    have h1 := (hJQ j).mul hN.inv_tendsto_atTop
    rw [mul_zero] at h1
    refine h1.congr fun i => ?_
    unfold Scales.inUnit
    simp only [Pi.inv_apply]
    rw [div_mul_eq_div_div_swap, ← div_eq_mul_inv]
  have hmJ : ∀ j, Tendsto (fun i => (m i : ℝ) * J j i / S.inUnit i) atTop (𝓝 (γ j - α j)) := by
    intro j
    have h1 := hmN.mul (hJQ j)
    rw [mul_div_cancel₀ _ hlR.ne'] at h1
    refine h1.congr fun i => ?_
    unfold Scales.inUnit
    rw [div_mul_div_comm]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (ε / 4) (L / 12) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by linarith) (by linarith)
  have hηε : η ≤ ε / 4 := hη ▸ min_le_left _ _
  have hηL12 : η ≤ L / 12 := hη ▸ min_le_right _ _
  have hηL : η ≤ L / 8 := le_trans hηL12 (by linarith)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max 1 (Real.log (6 * (k + 1) / ε)) := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := hT ▸ le_max_left _ _
  have hTk : (k : ℝ) * (2 * Real.exp (-T)) ≤ ε / 3 := by
    have hpos : (0 : ℝ) < 6 * (k + 1) / ε := by positivity
    have h1 : Real.exp (-T) ≤ ε / (6 * (k + 1)) := by
      calc Real.exp (-T) ≤ Real.exp (-Real.log (6 * (k + 1) / ε)) :=
            Real.exp_le_exp.2 (neg_le_neg (hT ▸ le_max_right _ _))
        _ = ε / (6 * (k + 1)) := by rw [Real.exp_neg, Real.exp_log hpos, inv_div]
    have h2 : (k : ℝ) * (2 * (ε / (6 * (k + 1)))) ≤ ε / 3 := by
      have h3 : (k : ℝ) * (2 * (ε / (6 * (k + 1)))) = ε / 3 * (k / (k + 1)) := by
        field_simp
        ring
      rw [h3]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith
    exact le_trans (by gcongr) h2
  obtain ⟨CT, hCT, htail⟩ := hST
  obtain ⟨K, hK⟩ : ∃ K : Fin k → ℝ, K = fun j => |α j| + |γ j - α j| + 1 := ⟨_, rfl⟩
  have hK0 : ∀ j, 0 ≤ K j := fun j => by rw [hK]; positivity
  have hfl : ∀ j, Tendsto (fun i => CT * (Real.sqrt (m i * T * (K j * S.inUnit i)) + m i * T)
      / S.inUnit i) atTop (𝓝 0) := by
    intro j
    have h1 : Tendsto (fun i => (m i : ℝ) / S.n i * T * K j * (S.unit i)⁻¹) atTop (𝓝 0) := by
      have := ((hmN.mul_const T).mul_const (K j)).mul hunit.inv_tendsto_atTop
      rwa [mul_zero] at this
    have h2 : Tendsto (fun i => (m i : ℝ) / S.n i * T * (S.unit i)⁻¹) atTop (𝓝 0) := by
      have := (hmN.mul_const T).mul hunit.inv_tendsto_atTop
      rwa [mul_zero] at this
    have h3 := ((h1.sqrt).add h2).const_mul CT
    rw [Real.sqrt_zero, add_zero, mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0, hunit.eventually_gt_atTop 0] with i hNi hQi
    have hD : 0 < S.inUnit i := mul_pos hNi hQi
    have e1 : (m i : ℝ) / S.n i * T * K j * (S.unit i)⁻¹
        = (m i * T * (K j * S.inUnit i)) / S.inUnit i ^ 2 := by
      unfold Scales.inUnit
      field_simp
    have e2 : (m i : ℝ) / S.n i * T * (S.unit i)⁻¹ = m i * T / S.inUnit i := by
      unfold Scales.inUnit
      field_simp
    rw [e1, e2, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hD.le]
    ring
  -- the local bound in every copy
  have hE : ∀ᶠ i in atTop, ∀ j, lawLeft lam {ω | ∃ a c : ℤ,
        |(a : ℝ)| ≤ 2 * (h j + 1) * bigD (S.Q i) (m i) ∧
        |(c : ℝ)| ≤ 2 * (h j + 1) * bigD (S.Q i) (m i) ∧
        ∃ x : Fin (m i), CL * (2 * (h j + 1) + t j) * bigD (S.Q i) (m i)
          < |(zsolS src ω 0 (m i) a c x : ℝ)| + |(ysolS src ω 0 (m i) a c x : ℝ)|}
        ≤ ENNReal.ofReal (CL * Real.exp (-t j) + ε / (4 * (k + 1))) := by
    rw [eventually_all]
    intro j
    have h1 := hloc (l : ℝ) hlR m hmN (2 * (h j + 1)) (t j) (by linarith [hh j]) (ht j)
      (fun _ => 0) (ε / (4 * (k + 1))) (by positivity)
    rw [hsrc]
    exact h1
  have hscale : ∀ᶠ i in atTop, 0 < S.n i ∧ 0 < S.unit i ∧ 0 < m i ∧ 1 ≤ S.inUnit i * L ∧
      3 / 4 * L ≤ bigD (S.Q i) (m i) / S.inUnit i ∧ bigD (S.Q i) (m i) / S.inUnit i ≤ 5 / 4 * L := by
    have hm0 : ∀ᶠ i in atTop, 0 < m i := by
      filter_upwards [hmN.eventually_const_lt hlR] with i hi
      rcases Nat.eq_zero_or_pos (m i) with h0 | h0
      · rw [h0] at hi
        simp at hi
      · exact h0
    filter_upwards [hS.n_top.eventually_gt_atTop 0, hunit.eventually_gt_atTop 0, hm0,
      hDtop.eventually_ge_atTop (1 / L), hDm.eventually_const_le (show 3 / 4 * L < L by linarith),
      SepPiece_le hDm (show L < 5 / 4 * L by linarith)] with i h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, (div_le_iff₀ hL).1 h4, h5, h6⟩
  have hcopy : ∀ᶠ i in atTop, ∀ j,
      |(d j i : ℝ) / S.inUnit i - α j| ≤ η ∧
      |(m i : ℝ) * J j i / S.inUnit i - (γ j - α j)| ≤ η ∧
      |((d j i - J j i : ℤ) : ℝ) / S.inUnit i - α j| ≤ ε ∧
      |-(J j i : ℝ) / S.unit i - (α j - γ j) / l| ≤ ε ∧
      |(J j i : ℝ) / S.unit i - (γ j - α j) / l| ≤ ε ∧
      CT * (Real.sqrt (m i * T * (K j * S.inUnit i)) + m i * T) / S.inUnit i ≤ η ∧
      |(d j i : ℝ)| / S.inUnit i + (m i : ℝ) * |(J j i : ℝ)| / S.inUnit i ≤ K j ∧
      (1 + |(J j i : ℝ)|) / S.inUnit i ≤ L / 4 := by
    rw [eventually_all]
    intro j
    have habs : ∀ {f : ℕ → ℝ} {a e : ℝ}, Tendsto f atTop (𝓝 a) → 0 < e →
        ∀ᶠ i in atTop, |f i - a| ≤ e := by
      intro f a e hf he
      have h1 := (hf.sub_const a).abs
      rw [sub_self, abs_zero] at h1
      exact SepPiece_le h1 he
    have e3 : Tendsto (fun i => ((d j i - J j i : ℤ) : ℝ) / S.inUnit i) atTop (𝓝 (α j)) := by
      have h1 := (hdD j).sub (hJD j)
      rw [sub_zero] at h1
      refine h1.congr fun i => ?_
      push_cast
      ring
    have e4 : Tendsto (fun i => -(J j i : ℝ) / S.unit i) atTop (𝓝 ((α j - γ j) / l)) := by
      have h1 := (hJQ j).neg
      rw [← neg_div, neg_sub] at h1
      refine h1.congr fun i => ?_
      rw [neg_div]
    have e7 : Tendsto (fun i => |(d j i : ℝ)| / S.inUnit i
        + (m i : ℝ) * |(J j i : ℝ)| / S.inUnit i) atTop (𝓝 (|α j| + |γ j - α j|)) := by
      refine ((hdD j).abs.add (hmJ j).abs).congr' ?_
      filter_upwards [hDtop.eventually_gt_atTop 0] with i hi
      rw [abs_div, abs_div, abs_mul, abs_of_pos hi, Nat.abs_cast]
    have e8 : Tendsto (fun i => (1 + |(J j i : ℝ)|) / S.inUnit i) atTop (𝓝 0) := by
      have h1 := hDtop.inv_tendsto_atTop.add (hJD j).abs
      rw [abs_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hDtop.eventually_gt_atTop 0] with i hi
      simp only [Pi.inv_apply]
      rw [abs_div, abs_of_pos hi, add_div, one_div]
    filter_upwards [habs (hdD j) hη0, habs (hmJ j) hη0, habs e3 hε, habs e4 hε, habs (hJQ j) hε,
      SepPiece_le (hfl j) hη0,
      SepPiece_le e7 (show |α j| + |γ j - α j| < K j by rw [hK]; linarith),
      SepPiece_le e8 (show (0 : ℝ) < L / 4 by linarith)] with i h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hcpl : ∀ᶠ i in atTop,
      (m i : ℝ) * k * (3 : ℝ)⁻¹ ^ ⌊S.inUnit i * L⌋₊ ≤ ε / 6 := by
    have h0 : Tendsto (fun i => ((l : ℝ) + 1) * k * ((S.n i : ℝ) * (3 : ℝ)⁻¹ ^ (S.n i)))
        atTop (𝓝 0) := by
      have h := (tendsto_self_mul_const_pow_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num)
        (by norm_num)).comp hS.n_top
      have h' := h.const_mul (((l : ℝ) + 1) * k)
      rw [mul_zero] at h'
      exact h'
    filter_upwards [h0.eventually_le_const (show (0 : ℝ) < ε / 6 by positivity),
      hunit.eventually_ge_atTop (1 / L),
      hmN.eventually_le_const (show (l : ℝ) < l + 1 by linarith),
      hS.n_top.eventually_gt_atTop 0] with i h1 h2 h3 h4
    have hn : (0 : ℝ) < S.n i := by exact_mod_cast h4
    have hm1 : (m i : ℝ) ≤ ((l : ℝ) + 1) * S.n i := (div_le_iff₀ hn).1 h3
    have hDn : (S.n i : ℝ) ≤ S.inUnit i * L := by
      have h5 : 1 ≤ S.unit i * L := (div_le_iff₀ hL).1 h2
      unfold Scales.inUnit
      rw [mul_assoc]
      exact le_mul_of_one_le_right hn.le h5
    have hp : (3 : ℝ)⁻¹ ^ ⌊S.inUnit i * L⌋₊ ≤ (3 : ℝ)⁻¹ ^ S.n i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_floor hDn)
    refine le_trans ?_ h1
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg _)) hp
      (by positivity) (by positivity)) (le_of_eq (by ring))
  filter_upwards [hE, hscale, hcopy, hcpl] with i hEi hsc hco hcp
  obtain ⟨hNi, hQi, hmi, hDL, hDm1, hDm2⟩ := hsc
  have hD : 0 < S.inUnit i := mul_pos (by exact_mod_cast hNi) hQi
  -- the coupling of the gap lists
  obtain ⟨w, hw⟩ : ∃ w : Fin k → ℝ, w = fun j => (12 * CL + 4) * (h j + t j) * L := ⟨_, rfl⟩
  have hw0 : ∀ j, 0 ≤ w j := fun j => by
    rw [hw]
    have := hh j
    have := ht j
    positivity
  obtain ⟨r, hr⟩ : ∃ r : Fin k → ℕ, r = fun j => ⌊S.inUnit i * w j / 2⌋₊ := ⟨_, rfl⟩
  have hr1 : ∀ j, (r j : ℝ) ≤ S.inUnit i * w j / 2 := fun j => by
    rw [hr]
    exact Nat.floor_le (by have := hw0 j; positivity)
  have hr2 : ∀ j, S.inUnit i * w j / 2 - 1 ≤ (r j : ℝ) := fun j => by
    rw [hr]
    exact (Nat.sub_one_lt_floor _).le
  have hmeas : ∀ (j : Fin k) (x : ℕ),
      Measurable fun ω => dlt src src 0 (d j i) (J j i) ω x := fun j x =>
    (hSL lam hlam src src 0 (m i) (d j i) (J j i)).1 x
  have hdep : ∀ (j : Fin k) (x : ℕ) (ω ω' : LineEnv),
      (∀ y : ℤ, 1 ≤ y → y ≤ x → ω.1 y = ω'.1 y ∧ ω.2 y = ω'.2 y) →
      dlt src src 0 (d j i) (J j i) ω x = dlt src src 0 (d j i) (J j i) ω' x := by
    intro j x ω ω'
    induction x with
    | zero => intro _; rfl
    | succ x ih =>
      intro hag
      have h1 := ih fun y hy1 hy2 => hag y hy1 (by omega)
      have h2 := (hag (0 + (x : ℤ) + 1) (by omega) (by omega)).1
      simp only [dlt]
      rw [h1, h2]
  obtain ⟨gap, hgap⟩ : ∃ gap : ℕ, gap = ⌊S.inUnit i * L⌋₊ := ⟨_, rfl⟩
  obtain ⟨Ω', mΩ', μ, ω₀, W, hμ, hω₀, hW, hlaw, hlawW, hind, herr⟩ :=
    hGC lam hlam (m i) k (fun j x ω => dlt src src 0 (d j i) (J j i) ω x) hmeas hdep r gap
  refine ⟨Ω', mΩ', μ, ω₀, W, fun j _ => d j i - J j i,
    fun j v => dlt src src 0 (d j i) (J j i) (ω₀ v) (m i),
    fun j _ => (-(J j i : ℝ), (J j i : ℝ)), hμ, hω₀, hW, fun _ => measurable_const,
    fun j => (hmeas j (m i)).comp hω₀, fun _ => measurable_const, hlaw, hlawW, hind, ?_⟩
  -- the set on which the gaps fail to agree
  obtain ⟨Ec, hEc⟩ : ∃ Ec : Set Ω', Ec = {v | ∃ x < m i,
      ArwPaired.Separated r (fun j => dlt src src 0 (d j i) (J j i) (ω₀ v) x) gap ∧
      ¬ ∀ j, ArwPaired.WindowAgrees (ω₀ v) (x + 1) (dlt src src 0 (d j i) (J j i) (ω₀ v) x)
        (r j) (W j v)} := ⟨_, rfl⟩
  have hPc : μ Ec ≤ ENNReal.ofReal (ε / 6) := by
    rw [hEc]
    refine le_trans herr ?_
    have e : ((m i : ℝ≥0∞) * k * (3 : ℝ≥0∞)⁻¹ ^ gap)
        = ENNReal.ofReal ((m i : ℝ) * k * (3 : ℝ)⁻¹ ^ gap) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [e, hgap]
    exact ENNReal.ofReal_le_ofReal hcp
  -- the exceptional sets
  obtain ⟨Et, hEt⟩ : ∃ Et : Fin k → Set LineEnv, Et = fun j => {ω | ∃ x ≤ m i,
      CT * (Real.sqrt (m i * T * (K j * S.inUnit i)) + m i * T)
        < |(dlt src src 0 (d j i) (J j i) ω x : ℝ) - traj src src 0 (d j i) (J j i) x|} :=
    ⟨_, rfl⟩
  obtain ⟨Eb, hEb⟩ : ∃ Eb : Fin k → Set LineEnv, Eb = fun j => {ω | ∃ a c : ℤ,
      |(a : ℝ)| ≤ 2 * (h j + 1) * bigD (S.Q i) (m i) ∧
      |(c : ℝ)| ≤ 2 * (h j + 1) * bigD (S.Q i) (m i) ∧
      ∃ x : Fin (m i), CL * (2 * (h j + 1) + t j) * bigD (S.Q i) (m i)
        < |(zsolS src ω 0 (m i) a c x : ℝ)| + |(ysolS src ω 0 (m i) a c x : ℝ)|} := ⟨_, rfl⟩
  have htraj : ∀ (j : Fin k) (x : ℕ),
      traj src src 0 (d j i) (J j i) x = d j i + x * J j i := by
    intro j x
    simp [traj, fluxAt]
  have hPt : ∀ j, lawLeft lam (Et j) ≤ ENNReal.ofReal (2 * Real.exp (-T)) := by
    intro j
    rw [hEt]
    refine htail lam hlam src src 0 (m i) (d j i) (J j i) (K j * S.inUnit i) (fun x hx => ?_) T hT1
    have h7 := (hco j).2.2.2.2.2.2.1
    rw [← add_div, div_le_iff₀ hD] at h7
    rw [htraj]
    push_cast
    refine le_trans ?_ h7
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, Nat.abs_cast]
    gcongr
  have hPb : ∀ j, lawLeft lam (Eb j)
      ≤ ENNReal.ofReal (CL * Real.exp (-t j) + ε / (4 * (k + 1))) := fun j => by
    rw [hEb]
    exact hEi j
  have hA : ∀ j, μ {v | ω₀ v ∈ Et j} ≤ ENNReal.ofReal (2 * Real.exp (-T)) := fun j => by
    refine le_trans ?_ (hPt j)
    rw [← hlaw]
    exact Measure.le_map_apply hω₀.aemeasurable _
  have hB' : ∀ j, μ {v | shiftEnv src src 0 (m i) (d j i) (J j i) (ω₀ v) ∈ Eb j}
      ≤ ENNReal.ofReal (CL * Real.exp (-t j) + ε / (4 * (k + 1))) := fun j => by
    refine le_trans ?_ (hPb j)
    have hmp := (hSL lam hlam src src 0 (m i) (d j i) (J j i)).2
    calc μ {v | shiftEnv src src 0 (m i) (d j i) (J j i) (ω₀ v) ∈ Eb j}
        ≤ μ.map ω₀ (shiftEnv src src 0 (m i) (d j i) (J j i) ⁻¹' Eb j) :=
          Measure.le_map_apply hω₀.aemeasurable
            (shiftEnv src src 0 (m i) (d j i) (J j i) ⁻¹' Eb j)
      _ ≤ (lawLeft lam).map (shiftEnv src src 0 (m i) (d j i) (J j i)) (Eb j) := by
          rw [hlaw]
          exact Measure.le_map_apply hmp.measurable.aemeasurable _
      _ = lawLeft lam (Eb j) := by rw [hmp.map_eq]
  have hC : ∀ j, μ {v | W j v ∈ Eb j}
      ≤ ENNReal.ofReal (CL * Real.exp (-t j) + ε / (4 * (k + 1))) := fun j => by
    refine le_trans ?_ (hPb j)
    rw [← hlawW j]
    exact Measure.le_map_apply (hW j).aemeasurable _
  have hgood : ∀ᵐ v ∂μ, GoodEnv (ω₀ v) ∧ ∀ j, GoodEnv (W j v) := by
    have h1 : ∀ᵐ v ∂μ, GoodEnv (ω₀ v) :=
      ae_of_ae_map hω₀.aemeasurable (by rw [hlaw]; exact hGA lam hlam)
    have h2 : ∀ᵐ v ∂μ, ∀ j, GoodEnv (W j v) := ae_all_iff.2 fun j =>
      ae_of_ae_map (hW j).aemeasurable (by rw [hlawW j]; exact hGA lam hlam)
    exact h1.and h2
  have hsub : ∀ᵐ v ∂μ, (∃ j : Fin k,
      ε < |((d j i - J j i : ℤ) : ℝ) / S.inUnit i - α j| ∨
      ε < |(dlt src src 0 (d j i) (J j i) (ω₀ v) (m i) : ℝ) / S.inUnit i - γ j| ∨
      ε < |(-(J j i : ℝ)) / S.unit i - (α j - γ j) / l| ∨
      ε < |(J j i : ℝ) / S.unit i - (γ j - α j) / l| ∨
      ∃ a c : ℤ, |(a : ℝ) / S.inUnit i - α j| ≤ h j * L + L ∧
        |(c : ℝ) / S.inUnit i - γ j| ≤ h j * L + L ∧
        resp lam 0 (ω₀ v) 0 ⌊(S.n i : ℚ) * l⌋.toNat a c
          ≠ resp lam 0 (W j v) 0 ⌊(S.n i : ℚ) * l⌋.toNat (a - (d j i - J j i))
              (c - dlt src src 0 (d j i) (J j i) (ω₀ v) (m i))
            + (-(J j i : ℝ), (J j i : ℝ))) →
      v ∈ Ec ∪ ((⋃ j, {v | ω₀ v ∈ Et j}) ∪
        ((⋃ j, {v | shiftEnv src src 0 (m i) (d j i) (J j i) (ω₀ v) ∈ Eb j}) ∪
          ⋃ j, {v | W j v ∈ Eb j})) := by
    filter_upwards [hgood] with v hg
    intro hbad
    by_cases hv0 : v ∈ Ec
    · exact Or.inl hv0
    refine Or.inr ?_
    have hv : ∀ x < m i,
        ArwPaired.Separated r (fun j => dlt src src 0 (d j i) (J j i) (ω₀ v) x) gap →
        ∀ j, ArwPaired.WindowAgrees (ω₀ v) (x + 1) (dlt src src 0 (d j i) (J j i) (ω₀ v) x)
          (r j) (W j v) := by
      intro x hx hs
      by_contra h
      refine hv0 ?_
      rw [hEc]
      exact ⟨x, hx, hs, h⟩
    by_contra hout
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hout
    obtain ⟨o1, o2, o3⟩ := hout
    have hfl' : ∀ j, ∀ x ≤ m i,
        |(dlt src src 0 (d j i) (J j i) (ω₀ v) x : ℝ) - (d j i + x * J j i)| ≤ η * S.inUnit i := by
      intro j x hx
      have h1 : ¬ CT * (Real.sqrt (m i * T * (K j * S.inUnit i)) + m i * T)
          < |(dlt src src 0 (d j i) (J j i) (ω₀ v) x : ℝ)
              - traj src src 0 (d j i) (J j i) x| := by
        intro hlt
        refine o1 j ?_
        rw [hEt]
        exact ⟨x, hx, hlt⟩
      rw [htraj] at h1
      push_cast at h1
      exact le_trans (not_lt.1 h1) ((div_le_iff₀ hD).1 (hco j).2.2.2.2.2.1)
    have htr : ∀ j, ∀ x ≤ m i, |((d j i : ℝ) + x * J j i)
        - S.inUnit i * ((1 - (x : ℝ) / m i) * α j + (x : ℝ) / m i * γ j)|
          ≤ S.inUnit i * (2 * η) := by
      intro j x hx
      have hmR0 : (0 : ℝ) < m i := by exact_mod_cast hmi
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (x : ℝ) / m i := ⟨_, rfl⟩
      have hs0 : 0 ≤ s := by rw [hs]; positivity
      have hs1 : s ≤ 1 := by
        rw [hs, div_le_one hmR0]
        exact_mod_cast hx
      rw [← hs]
      have e : ((d j i : ℝ) + x * J j i) - S.inUnit i * ((1 - s) * α j + s * γ j)
          = S.inUnit i * (((d j i : ℝ) / S.inUnit i - α j)
            + s * ((m i : ℝ) * J j i / S.inUnit i - (γ j - α j))) := by
        rw [hs]
        field_simp
        ring
      rw [e, abs_mul, abs_of_pos hD]
      refine mul_le_mul_of_nonneg_left ?_ hD.le
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_nonneg hs0, two_mul]
      exact add_le_add (hco j).1
        (le_trans (mul_le_of_le_one_left (abs_nonneg _) hs1) (hco j).2.1)
    have hdisj : ∀ x < m i, ∀ j j', j ≠ j' → (r j : ℤ) + r j' + gap
        < |dlt src src 0 (d j i) (J j i) (ω₀ v) x - dlt src src 0 (d j' i) (J j' i) (ω₀ v) x| := by
      intro x hx j j' hjj
      have hmR0 : (0 : ℝ) < m i := by exact_mod_cast hmi
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (x : ℝ) / m i := ⟨_, rfl⟩
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by rw [hs]; positivity, ?_⟩
        rw [hs, div_le_one hmR0]
        exact_mod_cast hx.le
      have hsp : w j + w j' < |(1 - s) * (α j - α j') + s * (γ j - γ j')| := by
        have h1 := hsep j j' hjj s hsI
        rw [← hLdef] at h1
        rw [hw]
        exact h1
      have f1 := abs_le.1 (hfl' j x hx.le)
      have f2 := abs_le.1 (hfl' j' x hx.le)
      have g1 := abs_le.1 (htr j x hx.le)
      have g2 := abs_le.1 (htr j' x hx.le)
      rw [← hs] at g1 g2
      have hw8 : ∀ j, 8 * L ≤ w j := by
        intro j
        rw [hw]
        have h1 := hh j
        have h2 := ht j
        have h3 : 8 ≤ (12 * CL + 4) * (h j + t j) := by nlinarith
        exact mul_le_mul_of_nonneg_right h3 hL.le
      have key : S.inUnit i * (w j + w j') / 2 + S.inUnit i * L
          < |(dlt src src 0 (d j i) (J j i) (ω₀ v) x : ℝ)
              - dlt src src 0 (d j' i) (J j' i) (ω₀ v) x| := by
        have hηD : S.inUnit i * η ≤ S.inUnit i * (L / 8) := mul_le_mul_of_nonneg_left hηL hD.le
        have hwD : S.inUnit i * (8 * L + 8 * L) ≤ S.inUnit i * (w j + w j') :=
          mul_le_mul_of_nonneg_left (add_le_add (hw8 j) (hw8 j')) hD.le
        have hDLpos : 0 < S.inUnit i * L := mul_pos hD hL
        have hbig : S.inUnit i * (w j + w j')
            < |S.inUnit i * ((1 - s) * α j + s * γ j)
              - S.inUnit i * ((1 - s) * α j' + s * γ j')| := by
          have e : S.inUnit i * ((1 - s) * α j + s * γ j)
              - S.inUnit i * ((1 - s) * α j' + s * γ j')
              = S.inUnit i * ((1 - s) * (α j - α j') + s * (γ j - γ j')) := by ring
          rw [e, abs_mul, abs_of_pos hD]
          exact mul_lt_mul_of_pos_left hsp hD
        rcases lt_abs.1 hbig with hb | hb
        · refine lt_abs.2 (Or.inl ?_)
          nlinarith [f1.1, f1.2, f2.1, f2.2, g1.1, g1.2, g2.1, g2.2]
        · refine lt_abs.2 (Or.inr ?_)
          nlinarith [f1.1, f1.2, f2.1, f2.2, g1.1, g1.2, g2.1, g2.2]
      have h2 : (r j : ℝ) + r j' ≤ S.inUnit i * (w j + w j') / 2 := by
        have e : S.inUnit i * (w j + w j') / 2
            = S.inUnit i * w j / 2 + S.inUnit i * w j' / 2 := by ring
        rw [e]
        exact add_le_add (hr1 j) (hr1 j')
      have h4 : (gap : ℝ) ≤ S.inUnit i * L := by
        rw [hgap]
        exact Nat.floor_le (mul_pos hD hL).le
      have h3 := lt_of_le_of_lt (add_le_add h2 h4) key
      exact_mod_cast h3
    obtain ⟨j, hj⟩ := hbad
    have hdlt : |(dlt src src 0 (d j i) (J j i) (ω₀ v) (m i) : ℝ) - S.inUnit i * γ j|
        ≤ S.inUnit i * (3 * η) := by
      have h1 := hfl' j (m i) le_rfl
      have h2 := htr j (m i) le_rfl
      have hmR0 : (m i : ℝ) ≠ 0 := by
        have : (0 : ℝ) < m i := by exact_mod_cast hmi
        exact this.ne'
      rw [div_self hmR0, sub_self, zero_mul, zero_add, one_mul] at h2
      refine le_trans (abs_sub_le _ ((d j i : ℝ) + (m i : ℝ) * J j i) _) ?_
      refine le_trans (add_le_add h1 h2) (le_of_eq ?_)
      ring
    rcases hj with hj | hj | hj | hj | ⟨a, c, ha, hc, hne⟩
    · exact absurd (hco j).2.2.1 (not_le.2 hj)
    · refine absurd ?_ (not_le.2 hj)
      have e : (dlt src src 0 (d j i) (J j i) (ω₀ v) (m i) : ℝ) / S.inUnit i - γ j
          = ((dlt src src 0 (d j i) (J j i) (ω₀ v) (m i) : ℝ) - S.inUnit i * γ j)
              / S.inUnit i := by
        field_simp
      rw [e, abs_div, abs_of_pos hD, div_le_iff₀ hD]
      refine le_trans hdlt ?_
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left (by linarith) hD.le
    · exact absurd (hco j).2.2.2.1 (not_le.2 hj)
    · exact absurd (hco j).2.2.2.2.1 (not_le.2 hj)
    refine hne ?_
    rw [show ⌊(S.n i : ℚ) * l⌋.toNat = m i by rw [hm]]
    have hresp : ∀ (σ : LineEnv) (a c : ℤ), resp lam 0 σ 0 (m i) a c = respS src σ 0 (m i) a c := by
      intro σ a c
      rw [hsrc]
      unfold resp respS outS
      (split_ifs; rfl)
    rw [hresp, hresp]
    have hSIv := hSI (ω₀ v) hg.1 src src 0 (m i) (d j i) (J j i)
    have hflux : fluxAt src src 0 (J j i) (m i) = J j i := by simp [fluxAt]
    obtain ⟨a', ha'⟩ : ∃ a' : ℤ, a' = a - (d j i - J j i) := ⟨_, rfl⟩
    obtain ⟨c', hc'⟩ : ∃ c' : ℤ, c' = c - dlt src src 0 (d j i) (J j i) (ω₀ v) (m i) := ⟨_, rfl⟩
    have hshift := hSIv.2 a' c'
    have e1 : a' + d j i - J j i = a := by omega
    have e2 : c' + dlt src src 0 (d j i) (J j i) (ω₀ v) (m i) = c := by omega
    rw [e1, e2, hflux] at hshift
    rw [← ha', ← hc', hshift]
    congr 1
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = shiftEnv src src 0 (m i) (d j i) (J j i) (ω₀ v) := ⟨_, rfl⟩
    have hgσ : GoodEnv σ := hσ ▸ hSIv.1
    rw [← hσ]
    -- the inputs of the translated environments
    have hDm1' := (le_div_iff₀ hD).1 hDm1
    have hDm2' := (div_le_iff₀ hD).1 hDm2
    have hhj := hh j
    have htj := ht j
    have haD : |(a : ℝ) - S.inUnit i * α j| ≤ S.inUnit i * (h j * L + L) := by
      have e : (a : ℝ) - S.inUnit i * α j = S.inUnit i * ((a : ℝ) / S.inUnit i - α j) := by
        field_simp
      rw [e, abs_mul, abs_of_pos hD]
      exact mul_le_mul_of_nonneg_left ha hD.le
    have hcD : |(c : ℝ) - S.inUnit i * γ j| ≤ S.inUnit i * (h j * L + L) := by
      have e : (c : ℝ) - S.inUnit i * γ j = S.inUnit i * ((c : ℝ) / S.inUnit i - γ j) := by
        field_simp
      rw [e, abs_mul, abs_of_pos hD]
      exact mul_le_mul_of_nonneg_left hc hD.le
    have hDLh : 0 ≤ S.inUnit i * L * (h j + 1) := by
      have := mul_pos hD hL
      positivity
    have hbig : S.inUnit i * (h j * L + L) + S.inUnit i * L / 4
        ≤ 2 * (h j + 1) * bigD (S.Q i) (m i) := by
      have h1 : 2 * (h j + 1) * (3 / 4 * L * S.inUnit i)
          ≤ 2 * (h j + 1) * bigD (S.Q i) (m i) :=
        mul_le_mul_of_nonneg_left hDm1' (by linarith)
      refine le_trans ?_ h1
      have h2 : 0 ≤ S.inUnit i * L * h j := by
        have := mul_pos hD hL
        positivity
      nlinarith [mul_pos hD hL]
    have hain : |(a' : ℝ)| ≤ 2 * (h j + 1) * bigD (S.Q i) (m i) := by
      refine le_trans ?_ hbig
      have hfloor : |S.inUnit i * α j - (d j i : ℝ)| ≤ 1 := by
        rw [hd]
        have h1 := Int.floor_le (S.inUnit i * α j)
        have h2 := Int.sub_one_lt_floor (S.inUnit i * α j)
        rw [abs_le]
        constructor <;> linarith
      have h8 := (div_le_iff₀ hD).1 (hco j).2.2.2.2.2.2.2
      have e : (a' : ℝ) = ((a : ℝ) - S.inUnit i * α j)
          + ((S.inUnit i * α j - (d j i : ℝ)) + (J j i : ℝ)) := by
        rw [ha']
        push_cast
        ring
      rw [e]
      refine le_trans (abs_add_le _ _) (add_le_add haD ?_)
      refine le_trans (abs_add_le _ _) (le_trans (add_le_add hfloor le_rfl) ?_)
      refine le_trans h8 (le_of_eq (by ring))
    have hcin : |(c' : ℝ)| ≤ 2 * (h j + 1) * bigD (S.Q i) (m i) := by
      refine le_trans ?_ hbig
      have e : (c' : ℝ) = ((c : ℝ) - S.inUnit i * γ j)
          - ((dlt src src 0 (d j i) (J j i) (ω₀ v) (m i) : ℝ) - S.inUnit i * γ j) := by
        rw [hc']
        push_cast
        ring
      rw [e]
      refine le_trans (abs_sub _ _) (add_le_add hcD (le_trans hdlt ?_))
      have h1 : S.inUnit i * (3 * η) ≤ S.inUnit i * (L / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hD.le
      exact le_trans h1 (le_of_eq (by ring))
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = CL * (2 * (h j + 1) + t j) * bigD (S.Q i) (m i) := ⟨_, rfl⟩
    have hbound : ∀ τ : LineEnv, τ ∉ Eb j → ∀ x : Fin (m i),
        |(zsolS src τ 0 (m i) a' c' x : ℝ)| + |(ysolS src τ 0 (m i) a' c' x : ℝ)| ≤ M := by
      intro τ hτ x
      refine not_lt.1 fun hlt => hτ ?_
      rw [hEb]
      rw [hM] at hlt
      exact ⟨a', c', hain, hcin, x, hlt⟩
    have hMr : M ≤ r j := by
      have h1 : M ≤ CL * (4 * (h j + t j)) * (5 / 4 * L * S.inUnit i) := by
        rw [hM]
        have h0 : 0 ≤ bigD (S.Q i) (m i) :=
          le_trans (mul_nonneg (by linarith) hD.le) hDm1'
        exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCL.le) hDm2' h0
          (mul_nonneg hCL.le (by linarith))
      have h2 := hr2 j
      rw [hw] at h2
      have h3 : 1 ≤ S.inUnit i * L * ((CL + 2) * (h j + t j)) := by
        refine le_trans hDL (le_mul_of_one_le_right (mul_pos hD hL).le ?_)
        nlinarith
      nlinarith
    refine SepPiece_resp src σ (W j v) (m i) a' c' M hgσ (hg.2 j)
      (hbound σ (hσ ▸ o2 j)) (hbound (W j v) (o3 j)) ?_
    intro x hx1 hx2 z hz
    obtain ⟨y, hy⟩ : ∃ y : ℕ, x = (y : ℤ) + 1 := ⟨(x - 1).toNat, by omega⟩
    have hym : y < m i := by omega
    have hsh : (let e := readFrom (ω₀ v) ((y : ℤ) + 1) (leftIdx ((ω₀ v).1 ((y : ℤ) + 1))
          (dlt src src 0 (d j i) (J j i) (ω₀ v) y))
        ∀ z : ℤ, leftIdx e.1 (-(r j : ℤ)) ≤ z → z < leftIdx e.1 ((r j : ℤ) + 1) →
          (W j v).1 ((y : ℤ) + 1) z = e.1 z ∧ (W j v).2 ((y : ℤ) + 1) z = e.2 z) :=
      hv y hym (hdisj y hym) j
    have hσx : readFrom (ω₀ v) (y + 1) (leftIdx ((ω₀ v).1 (y + 1))
        (dlt src src 0 (d j i) (J j i) (ω₀ v) y)) = (σ.1 x, σ.2 x) := by
      have h1 : shiftAt src src 0 (m i) (d j i) (J j i) (ω₀ v) x
          = leftIdx ((ω₀ v).1 (y + 1)) (dlt src src 0 (d j i) (J j i) (ω₀ v) y) := by
        unfold shiftAt
        rw [ite_eq_left (show (0 : ℤ) < x ∧ x ≤ 0 + (m i : ℤ) by omega), hy,
          show ((y : ℤ) + 1 - 0 - 1).toNat = y by omega]
      rw [hσ]
      unfold readFrom shiftEnv
      dsimp only
      rw [h1, hy]
    dsimp only at hsh
    rw [hσx] at hsh
    dsimp only at hsh
    have hex : ∀ δ : ℤ, ∃ p : ℤ, σ.1 x p = false ∧ count (σ.1 x) {false} p = δ := fun δ =>
      hgσ.2.1 x δ
    have hz' : -(r j : ℤ) ≤ z ∧ z ≤ (r j : ℤ) := by
      have h1 := abs_le.1 (le_trans hz hMr)
      constructor
      · exact_mod_cast h1.1
      · exact_mod_cast h1.2
    have hlo := (SepPiece_leftIdx (σ.1 x) _ (hex (-(r j : ℤ)))).1 (by omega)
    have hhi := (SepPiece_leftIdx (σ.1 x) _ (hex ((r j : ℤ) + 1))).2 (by omega)
    have h2 := hsh z (le_trans hlo hz'.1) (lt_of_lt_of_le (by omega) hhi)
    rw [← hy] at h2
    exact ⟨h2.1.symm, h2.2.symm⟩
  refine le_trans (measure_mono_ae (t := Ec ∪ ((⋃ j, {v | ω₀ v ∈ Et j}) ∪
    ((⋃ j, {v | shiftEnv src src 0 (m i) (d j i) (J j i) (ω₀ v) ∈ Eb j}) ∪
      ⋃ j, {v | W j v ∈ Eb j}))) hsub) ?_
  have hU : ∀ (s : Fin k → Set Ω') (c : Fin k → ℝ), (∀ j, 0 ≤ c j) →
      (∀ j, μ (s j) ≤ ENNReal.ofReal (c j)) → μ (⋃ j, s j) ≤ ENNReal.ofReal (∑ j, c j) := by
    intro s c h0 h1
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j]
    exact le_trans (measure_iUnion_fintype_le μ s) (Finset.sum_le_sum fun j _ => h1 j)
  have c1 : ∀ j : Fin k, (0 : ℝ) ≤ 2 * Real.exp (-T) := fun _ => by positivity
  have c2 : ∀ j : Fin k, (0 : ℝ) ≤ CL * Real.exp (-t j) + ε / (4 * (k + 1)) := fun j =>
    add_nonneg (mul_nonneg hCL.le (Real.exp_pos _).le) (div_nonneg hε.le (by positivity))
  have n1 : (0 : ℝ) ≤ ∑ j : Fin k, 2 * Real.exp (-T) := Finset.sum_nonneg fun j _ => c1 j
  have n2 : (0 : ℝ) ≤ ∑ j : Fin k, (CL * Real.exp (-t j) + ε / (4 * (k + 1))) :=
    Finset.sum_nonneg fun j _ => c2 j
  refine le_trans (measure_union_le _ _) (le_trans (add_le_add hPc
    (le_trans (measure_union_le _ _) (add_le_add (hU _ _ c1 hA)
      (le_trans (measure_union_le _ _) (add_le_add (hU _ _ c2 hB') (hU _ _ c2 hC)))))) ?_)
  have n3 : (0 : ℝ) ≤ ε / 6 := by positivity
  rw [← ENNReal.ofReal_add n2 n2, ← ENNReal.ofReal_add n1 (add_nonneg n2 n2),
    ← ENNReal.ofReal_add n3 (add_nonneg n1 (add_nonneg n2 n2))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : ∑ j : Fin k, (CL * Real.exp (-t j) + ε / (4 * (k + 1)))
      = CL * ∑ j, Real.exp (-t j) + k * (ε / (4 * (k + 1))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsum1 : ∑ j : Fin k, 2 * Real.exp (-T) = k * (2 * Real.exp (-T)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk : (k : ℝ) * (ε / (4 * (k + 1))) ≤ ε / 4 := by
    have e : (k : ℝ) * (ε / (4 * (k + 1))) = ε / 4 * (k / (k + 1)) := by
      field_simp
    rw [e]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  rw [hsum, hsum1]
  linarith

end ArwHyper.Paths

namespace ArwPaired

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwHyper ArwHyper.Paths

set_option maxHeartbeats 800000 in
theorem SepPiece_holds (𝓜 : Set Model) : SepPiece 𝓜 := by
  intro hLS hGC hLC hSI hSL hST hGA hQ lam b B κ q S hS hR hB φ hφ Ω _ P _ F G R hlim
  obtain ⟨CL, hCL, hloc⟩ := hLS lam b B κ q S hS hR hB
  refine ⟨12 * CL + 4, 2 * CL, by linarith, by linarith, ?_⟩
  intro l hl k α γ h t hh ht hsep
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hq : 0 < q l := ((hQ lam b B κ q S hS).2 l l hlR le_rfl).1
  have hL : 0 < (l : ℝ) * q l := mul_pos hlR hq
  have hp : 0 ≤ 2 * CL * ∑ j, Real.exp (-t j) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)
  have hh' : ∀ j, 0 ≤ h j * ((l : ℝ) * q l) := fun j =>
    mul_nonneg (le_trans zero_le_one (hh j)) hL.le
  obtain ⟨Γ, hΓ, h1, h2, h3⟩ := hLC lam b B κ q S hS φ hφ Ω P F G R hlim l hl k α γ
    (fun j => h j * ((l : ℝ) * q l)) (2 * CL * ∑ j, Real.exp (-t j)) hh' hp ((l : ℝ) * q l) hL
    (fun _ => 0) (fun ε hε => hφ.tendsto_atTop.eventually
      (SepPiece_disc_gap 𝓜 hGC hSI hSL hST hGA hS hR CL hCL hloc l hl hq k α γ h t hh ht hsep ε hε))
  have hdata : Measurable (dataOf F G 0 l) := by
    refine measurable_pi_iff.2 fun p => ?_
    have hmap : Measurable fun ω : Ω => (((p.1 : ℝ), (p.2 : ℝ)), ω) :=
      measurable_const.prodMk measurable_id
    exact ((hlim.measF 0 l hl).comp hmap).prodMk ((hlim.measG 0 l hl).comp hmap)
  have hML : IsProbabilityMeasure (mapLaw P F G l) :=
    (Measure.isProbabilityMeasure_map_iff hdata.aemeasurable).2 inferInstance
  have hN : ∀ j : Fin k, Measurable fun x : MapData × (Fin k → MapData) => x.2 j := fun j =>
    (measurable_pi_apply j).comp measurable_snd
  have hmarg : ∀ j : Fin k, Γ.map (fun x => x.2 j) = mapLaw P F G l := by
    intro j
    have e : Γ.map (fun x => x.2 j) = (Γ.map Prod.snd).map (fun y => y j) := by
      rw [Measure.map_map (measurable_pi_apply j) measurable_snd]
      rfl
    rw [e, h2]
    exact (measurePreserving_eval (fun _ : Fin k => mapLaw P F G l) j).map_eq
  refine ⟨MapData × (Fin k → MapData), inferInstance, Γ, Prod.fst, fun j x => x.2 j, hΓ,
    measurable_fst, hN, h1, hmarg, ?_, h3⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map fun j => (hN j).aemeasurable]
  simp only [hmarg]
  exact h2

end ArwPaired
