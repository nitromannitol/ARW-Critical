-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma compactness (iii), every subsequential limit (l. 453), and the subsequence principle
(l. 1355–1356).

-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.Phi_conv
import DirectedSandpile.Proofs.wn_bound
import DirectedSandpile.Proofs.wn_modulus

open MeasureTheory Filter Topology

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

private theorem compactness_odo_nonneg (η : Config d) (n : ℕ) (z : Pt d) : 0 ≤ odo η n z := by
  unfold odo
  split_ifs
  · exact le_rfl
  · rw [layer]
    exact Int.ediv_nonneg (le_max_left _ _) (by positivity)

private theorem compactness_Rn_tendsto (d : ℕ) : Tendsto (fun n : ℕ => Rn d n) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / ((d : ℝ) + 2))).comp
    tendsto_natCast_atTop_atTop

private theorem compactness_Rn_one (d n : ℕ) (hn : 1 ≤ n) : 1 ≤ Rn d n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by positivity)

/-- The first line of eq. rescaled-modulus. -/
private theorem compactness_wbar_bound (hd : 1 ≤ d) (η : Config d) (ηmin ηmax : ℤ)
    (hη : Bdd ηmin ηmax η) (hmax : ηmax ≤ 2 * (d : ℤ)) (n : ℕ) (z : ℝ × Rd d) (hz : 0 ≤ z.1) :
    |wbar η n z| ≤ Czero d ηmin * (z.1 + (Rn d n ^ 2)⁻¹) := by
  have hC : 0 ≤ Czero d ηmin := by unfold Czero; positivity
  have hR0 : 0 ≤ Rn d n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set L := latticePt d n z with hL
  have hL1 : 0 ≤ L.1 := Int.floor_nonneg.2 (mul_nonneg (sq_nonneg _) hz)
  have hLle : (L.1 : ℝ) ≤ Rn d n ^ 2 * z.1 := Int.floor_le _
  have h := DirectedSandpile.wn_bound hd η n ηmin ηmax hη hmax L hL1
  have e : wbar η n z = wn η n L / Rn d n ^ 2 := rfl
  rcases eq_or_lt_of_le hR0 with h0 | h0
  · rw [e, ← h0]
    simpa using mul_nonneg hC hz
  rw [e, abs_div, abs_of_pos (pow_pos h0 2), div_le_iff₀ (pow_pos h0 2)]
  refine h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (show (L.1 : ℝ) + 1 ≤ Rn d n ^ 2 * z.1 + 1 by linarith) hC) ?_)
  field_simp

/-- The right side of eq. limit-bounds, symmetric in the two points. -/
private noncomputable def compactness_mod (C : ℝ) (z z' : ℝ × Rd d) : ℝ :=
  C * (4 * d * (‖z'.2 - z.2‖ + Real.sqrt |z'.1 - z.1|) * Real.sqrt (max z.1 z'.1) +
    |z'.1 - z.1|)

/-- The error `ε_n(t)`. -/
private noncomputable def compactness_err (C : ℝ) (d n : ℕ) (T : ℝ) : ℝ :=
  C * (4 * d * (Real.sqrt d + 1) * (Rn d n)⁻¹ * Real.sqrt T + 3 * (Rn d n ^ 2)⁻¹)

private theorem compactness_floor_dist (_n : ℕ) (x x' : Rd d) (R : ℝ) (hR : 0 ≤ R) :
    ‖toRd ((fun i => ⌊R * x' i⌋) - (fun i => ⌊R * x i⌋) : Site d)‖ ≤
      R * ‖x' - x‖ + Real.sqrt d := by
  set f : Rd d := toRd ((fun i => ⌊R * x' i⌋) - (fun i => ⌊R * x i⌋) : Site d) with hf
  have h1 : ‖f - R • (x' - x)‖ ≤ Real.sqrt d := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hi : ∀ i : Fin d, ‖(f - R • (x' - x)) i‖ ^ 2 ≤ 1 := by
      intro i
      have e : (f - R • (x' - x)) i
          = ((⌊R * x' i⌋ : ℝ) - ⌊R * x i⌋) - (R * x' i - R * x i) := by
        simp [hf, toRd, mul_sub]
      rw [e, Real.norm_eq_abs, sq_abs]
      have a1 := Int.floor_le (R * x' i)
      have a2 := Int.lt_floor_add_one (R * x' i)
      have a3 := Int.floor_le (R * x i)
      have a4 := Int.lt_floor_add_one (R * x i)
      nlinarith
    exact (Finset.sum_le_sum (fun i _ => hi i)).trans (by simp)
  have h2 : ‖R • (x' - x)‖ = R * ‖x' - x‖ := by rw [norm_smul, Real.norm_of_nonneg hR]
  have h3 := norm_le_insert' f (R • (x' - x))
  linarith

/-- The second line of eq. rescaled-modulus. -/
private theorem compactness_wbar_modulus (hd : 1 ≤ d) (η : Config d) (ηmin ηmax : ℤ)
    (hη : Bdd ηmin ηmax η) (hmax : ηmax ≤ 2 * (d : ℤ)) (n : ℕ) (hn : 1 ≤ n)
    (z z' : ℝ × Rd d) (hz : 0 ≤ z.1) (hz' : 0 ≤ z'.1) (T : ℝ) (hT : z.1 ≤ T) (hT' : z'.1 ≤ T) :
    |wbar η n z' - wbar η n z| ≤
      compactness_mod (Czero d ηmin) z z' + compactness_err (Czero d ηmin) d n T := by
  wlog hzz : z.1 ≤ z'.1 generalizing z z'
  · have h := this z' z hz' hz hT' hT (le_of_not_ge hzz)
    rw [abs_sub_comm]
    have e : compactness_mod (Czero d ηmin) z' z = compactness_mod (Czero d ηmin) z z' := by
      unfold compactness_mod
      rw [norm_sub_rev, abs_sub_comm, max_comm]
    rwa [e] at h
  have hC : 0 ≤ Czero d ηmin := by unfold Czero; positivity
  set R := Rn d n with hRdef
  have hR : 0 < R := one_pos.trans_le (compactness_Rn_one d n hn)
  set L := latticePt d n z with hL
  set L' := latticePt d n z' with hL'
  have hL1 : 0 ≤ L.1 := Int.floor_nonneg.2 (mul_nonneg (sq_nonneg _) hz)
  have hLL : L.1 ≤ L'.1 :=
    Int.floor_le_floor (mul_le_mul_of_nonneg_left hzz (sq_nonneg _))
  have h := DirectedSandpile.wn_modulus hd η n ηmin ηmax hη hmax L L' hL1 hLL
  have hLle : (L.1 : ℝ) ≤ R ^ 2 * z.1 := Int.floor_le _
  have ht : (L'.1 : ℝ) - L.1 ≤ R ^ 2 * (z'.1 - z.1) + 1 := by
    have h1 : (L'.1 : ℝ) ≤ R ^ 2 * z'.1 := Int.floor_le _
    have h2 : R ^ 2 * z.1 < L.1 + 1 := Int.lt_floor_add_one _
    rw [mul_sub]; linarith
  have hdt : 0 ≤ z'.1 - z.1 := sub_nonneg.2 hzz
  have hsq : Real.sqrt ((L'.1 : ℝ) - L.1) ≤ R * Real.sqrt (z'.1 - z.1) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Real.sq_sqrt hdt
    have : 0 ≤ R * Real.sqrt (z'.1 - z.1) := by positivity
    nlinarith
  have hsp : ‖toRd (L'.2 - L.2)‖ ≤ R * ‖z'.2 - z.2‖ + Real.sqrt d :=
    compactness_floor_dist n z.2 z'.2 R hR.le
  have hst : Real.sqrt (L.1 : ℝ) ≤ R * Real.sqrt z.1 := by
    refine (Real.sqrt_le_sqrt hLle).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le]
  have hmain : |wn η n L' - wn η n L| ≤ Czero d ηmin *
      (4 * d * ((R * ‖z'.2 - z.2‖ + Real.sqrt d) + (R * Real.sqrt (z'.1 - z.1) + 1)) *
        (R * Real.sqrt z.1) + (R ^ 2 * (z'.1 - z.1) + 1) + 2) := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    gcongr
  have e : wbar η n z' - wbar η n z = (wn η n L' - wn η n L) / R ^ 2 := by
    rw [sub_div]; rfl
  rw [e, abs_div, abs_of_pos (pow_pos hR 2), div_le_iff₀ (pow_pos hR 2)]
  refine hmain.trans ?_
  have hmx : max z.1 z'.1 = z'.1 := max_eq_right hzz
  have h1 : Real.sqrt z.1 ≤ Real.sqrt (max z.1 z'.1) := Real.sqrt_le_sqrt (le_max_left _ _)
  have h2 : Real.sqrt z.1 ≤ Real.sqrt T := Real.sqrt_le_sqrt hT
  unfold compactness_mod compactness_err
  rw [abs_of_nonneg hdt, ← hRdef]
  have key : 4 * d * ((R * ‖z'.2 - z.2‖ + Real.sqrt d) + (R * Real.sqrt (z'.1 - z.1) + 1)) *
        (R * Real.sqrt z.1) + (R ^ 2 * (z'.1 - z.1) + 1) + 2
      ≤ R ^ 2 * (4 * d * (‖z'.2 - z.2‖ + Real.sqrt (z'.1 - z.1)) * Real.sqrt (max z.1 z'.1) +
          (z'.1 - z.1)) +
        (4 * d * (Real.sqrt d + 1) * R * Real.sqrt T + 3) := by
    have a : 4 * d * (‖z'.2 - z.2‖ + Real.sqrt (z'.1 - z.1)) * Real.sqrt z.1
        ≤ 4 * d * (‖z'.2 - z.2‖ + Real.sqrt (z'.1 - z.1)) * Real.sqrt (max z.1 z'.1) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have b : 4 * d * (Real.sqrt d + 1) * R * Real.sqrt z.1
        ≤ 4 * d * (Real.sqrt d + 1) * R * Real.sqrt T :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have a' := mul_le_mul_of_nonneg_left a (sq_nonneg R)
    nlinarith
  refine (mul_le_mul_of_nonneg_left key hC).trans (le_of_eq ?_)
  field_simp

private theorem compactness_err_tendsto (C : ℝ) (d : ℕ) (T : ℝ) :
    Tendsto (fun n => compactness_err C d n T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (Rn d n)⁻¹) atTop (𝓝 0) :=
    (compactness_Rn_tendsto d).inv_tendsto_atTop
  have h2 : Tendsto (fun n => (Rn d n ^ 2)⁻¹) atTop (𝓝 0) := by
    have := h1.pow 2
    simpa [inv_pow] using this
  have h := (((h1.const_mul (4 * d * (Real.sqrt d + 1))).mul_const (Real.sqrt T)).add
    (h2.const_mul 3)).const_mul C
  simpa [compactness_err] using h

theorem compactness (hd : 1 ≤ d) (η : Config d) (ηmin ηmax : ℤ) (hη : Bdd ηmin ηmax η)
    (hmax : ηmax ≤ 2 * (d : ℤ)) (m : ℕ → ℕ) (hm : StrictMono m) :
    ∃ (k : ℕ → ℕ) (w : ℝ × Rd d → ℝ), StrictMono k ∧ ContinuousOn w {z | 0 ≤ z.1} ∧
      ConvergesLocally η (m ∘ k) w ∧ (∀ z, 0 ≤ z.1 → |w z| ≤ Czero d ηmin * z.1) ∧
      ∀ z ∈ Dom d, -Phi z ≤ w z := by
  classical
  set C := Czero d ηmin with hCdef
  have hC : 0 ≤ C := by rw [hCdef]; unfold Czero; positivity
  set H : Set (ℝ × Rd d) := {z | 0 ≤ z.1} with hH
  -- a countable dense set of the half space
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable D := hDc.to_subtype
  have hbound : ∀ n (z : ℝ × Rd d), 0 ≤ z.1 → |wbar η n z| ≤ C * (z.1 + 1) := by
    intro n z hz
    refine (compactness_wbar_bound hd η ηmin ηmax hη hmax n z hz).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Rn d 0 = 0 := by
        unfold Rn
        rw [Nat.cast_zero, Real.zero_rpow (by positivity)]
      simp [this]
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (compactness_Rn_one d n hn))
  -- the diagonal argument
  set f : ℕ → D → ℝ := fun j q => wbar η (m j) q.1.1 with hf
  set box : Set (D → ℝ) :=
    Set.pi Set.univ (fun q : D => Set.Icc (-(C * (q.1.1.1 + 1))) (C * (q.1.1.1 + 1))) with hbox
  have hcpt : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hfbox : ∀ j, f j ∈ box := fun j q _ => abs_le.1 (hbound (m j) q.1.1 q.1.2)
  obtain ⟨g, -, k, hk, hlim⟩ := hcpt.tendsto_subseq hfbox
  have hqlim : ∀ q : D, Tendsto (fun j => wbar η (m (k j)) q.1.1) atTop (𝓝 (g q)) :=
    fun q => (tendsto_pi_nhds.1 hlim) q
  have hn : Tendsto (fun j => m (k j)) atTop atTop := hm.tendsto_atTop.comp hk.tendsto_atTop
  have hn1 : ∀ᶠ j in atTop, 1 ≤ m (k j) := hn.eventually_ge_atTop 1
  have herr : ∀ T : ℝ, Tendsto (fun j => compactness_err C d (m (k j)) T) atTop (𝓝 0) :=
    fun T => (compactness_err_tendsto C d T).comp hn
  have hmodc : ∀ q : ℝ × Rd d, Continuous (fun z => compactness_mod C z q) := by
    intro q; unfold compactness_mod; fun_prop
  have hmod0 : ∀ z : ℝ × Rd d, compactness_mod C z z = 0 := by
    intro z; unfold compactness_mod; simp
  -- rational points near a given point
  have hnear : ∀ z : ℝ × Rd d, 0 ≤ z.1 → ∀ ε > 0, ∃ q : D,
      compactness_mod C z q.1.1 < ε ∧ q.1.1.1 < z.1 + 1 := by
    intro z hz ε hε
    have hO : IsOpen {x : H | compactness_mod C z x.1 < ε ∧ x.1.1 < z.1 + 1} := by
      have hc : Continuous (fun x : H => compactness_mod C z x.1) := by
        unfold compactness_mod; fun_prop
      exact (isOpen_lt hc continuous_const).inter
        (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const)
    obtain ⟨x, hxO, hxD⟩ := hDd.inter_open_nonempty _ hO
      ⟨⟨z, hz⟩, by rw [Set.mem_ofPred_eq, hmod0]; exact ⟨hε, lt_add_one _⟩⟩
    exact ⟨⟨x, hxD⟩, hxO⟩
  -- convergence at every point
  have hcau : ∀ z : ℝ × Rd d, 0 ≤ z.1 → CauchySeq (fun j => wbar η (m (k j)) z) := by
    intro z hz
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨q, hq, hqt⟩ := hnear z hz (ε / 8) (by linarith)
    have h1 := Metric.cauchySeq_iff.1 (hqlim q).cauchySeq (ε / 4) (by linarith)
    obtain ⟨N1, hN1⟩ := h1
    have h2 : ∀ᶠ j in atTop, compactness_err C d (m (k j)) (z.1 + 1) < ε / 8 :=
      (herr _).eventually_lt_const (by linarith)
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 (h2.and hn1)
    have hclose : ∀ j, N2 ≤ j → |wbar η (m (k j)) q.1.1 - wbar η (m (k j)) z| < ε / 4 := by
      intro j hj
      have h := compactness_wbar_modulus hd η ηmin ηmax hη hmax (m (k j)) (hN2 j hj).2 z q.1.1
        hz q.1.2 (z.1 + 1) (by linarith) hqt.le
      rw [← hCdef] at h
      linarith [(hN2 j hj).1]
    refine ⟨max N1 N2, fun j hj => ?_⟩
    have a := abs_lt.1 (hclose j (le_trans (le_max_right _ _) hj))
    have b := abs_lt.1 (hclose (max N1 N2) (le_max_right _ _))
    have c := hN1 j (le_trans (le_max_left _ _) hj) (max N1 N2) (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at c ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  have hex : ∀ z : ℝ × Rd d, ∃ y : ℝ, 0 ≤ z.1 →
      Tendsto (fun j => wbar η (m (k j)) z) atTop (𝓝 y) := by
    intro z
    by_cases hz : 0 ≤ z.1
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hcau z hz)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose w hw using hex
  -- eq. limit-bounds
  have hwmod : ∀ z z' : ℝ × Rd d, 0 ≤ z.1 → 0 ≤ z'.1 → |w z' - w z| ≤ compactness_mod C z z' := by
    intro z z' hz hz'
    have h1 : Tendsto (fun j => |wbar η (m (k j)) z' - wbar η (m (k j)) z|) atTop
        (𝓝 |w z' - w z|) := ((hw z' hz').sub (hw z hz)).abs
    have h2 : Tendsto (fun j => compactness_mod C z z' +
        compactness_err C d (m (k j)) (max z.1 z'.1)) atTop (𝓝 (compactness_mod C z z' + 0)) :=
      (herr _).const_add _
    rw [add_zero] at h2
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hn1] with j hj
    exact compactness_wbar_modulus hd η ηmin ηmax hη hmax _ hj z z' hz hz' _ (le_max_left _ _)
      (le_max_right _ _)
  have hwb : ∀ z : ℝ × Rd d, 0 ≤ z.1 → |w z| ≤ C * z.1 := by
    intro z hz
    have h2 : Tendsto (fun j => C * (z.1 + (Rn d (m (k j)) ^ 2)⁻¹)) atTop (𝓝 (C * (z.1 + 0))) := by
      refine (Tendsto.const_add _ ?_).const_mul _
      have := (((compactness_Rn_tendsto d).comp hn).inv_tendsto_atTop).pow 2
      simpa [inv_pow] using this
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' (hw z hz).abs h2
      (fun j => compactness_wbar_bound hd η ηmin ηmax hη hmax _ z hz)
  have hwc : ContinuousOn w H := by
    intro z hz
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun z' => compactness_mod C z' z) (𝓝[H] z) (𝓝 0) := by
      have := ((hmodc z).tendsto z).mono_left (nhdsWithin_le_nhds (s := H))
      rwa [hmod0] at this
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ h1
    filter_upwards [self_mem_nhdsWithin] with z' hz'
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hwmod z' z hz' hz
  refine ⟨k, w, hk, hwc, ?_, hwb, ?_⟩
  · -- locally uniform convergence
    intro K hK hKc
    have hKH : ∀ z ∈ K, 0 ≤ z.1 := fun z hz => (hK hz).1
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨T, hT⟩ := (hKc.image continuous_fst).bddAbove
    have hTK : ∀ z ∈ K, z.1 ≤ T := fun z hz => hT (Set.mem_image_of_mem _ hz)
    have hq : ∀ z : ℝ × Rd d, ∃ q : D, z ∈ K →
        compactness_mod C z q.1.1 < ε / 8 ∧ q.1.1.1 < z.1 + 1 := by
      intro z
      by_cases hz : z ∈ K
      · obtain ⟨q, h⟩ := hnear z (hKH z hz) (ε / 8) (by linarith)
        exact ⟨q, fun _ => h⟩
      · obtain ⟨x, hx⟩ : D.Nonempty := by
          have : Nonempty H := ⟨⟨0, by simp [hH]⟩⟩
          exact hDd.nonempty
        exact ⟨⟨x, hx⟩, fun h => absurd h hz⟩
    choose q hq using hq
    set U : ℝ × Rd d → Set (ℝ × Rd d) := fun c =>
      {z | compactness_mod C z (q c).1.1 < ε / 8 ∧ z.1 < c.1 + 1} with hU
    have hUo : ∀ c, IsOpen (U c) := fun c =>
      (isOpen_lt (hmodc _) continuous_const).inter (isOpen_lt continuous_fst continuous_const)
    obtain ⟨t, htK, htcov⟩ := hKc.elim_nhds_subcover U (fun c hc =>
      (hUo c).mem_nhds ⟨(hq c hc).1, lt_add_one _⟩)
    have hfin : ∀ᶠ j in atTop, ∀ c ∈ t, |wbar η (m (k j)) (q c).1.1 - g (q c)| < ε / 8 := by
      rw [eventually_all_finset]
      intro c _
      have := Metric.tendsto_nhds.1 (hqlim (q c)) (ε / 8) (by linarith)
      simpa [Real.dist_eq] using this
    have he : ∀ᶠ j in atTop, compactness_err C d (m (k j)) (T + 2) < ε / 8 :=
      (herr _).eventually_lt_const (by linarith)
    filter_upwards [hfin, he, hn1] with j hj he hj1 z hz
    obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.1 (htcov hz)
    have hcK := htK c hc
    have hz0 := hKH z hz
    have hqc : (q c).1.1 ∈ H := (q c).1.2
    have hqT : (q c).1.1.1 ≤ T + 2 := by linarith [(hq c hcK).2, hTK c hcK]
    have h1 := compactness_wbar_modulus hd η ηmin ηmax hη hmax _ hj1 z (q c).1.1 hz0 hqc (T + 2)
      (by linarith [hTK z hz]) hqT
    rw [← hCdef] at h1
    have h2 := hwmod z (q c).1.1 hz0 hqc
    have h3 : w (q c).1.1 = g (q c) := tendsto_nhds_unique (hw _ hqc) (hqlim (q c))
    rw [h3] at h2
    have h4 := hj c hc
    have h5 : compactness_mod C z (q c).1.1 < ε / 8 := hzc.1
    have a := abs_le.1 (h1.trans (add_le_add h5.le he.le))
    have b := abs_le.1 (h2.trans h5.le)
    have c' := abs_lt.1 h4
    rw [Real.dist_eq, abs_lt, Function.comp_apply]
    constructor <;> linarith [a.1, a.2, b.1, b.2, c'.1, c'.2]
  · -- `w ≥ -Φ`
    intro z hz
    have hPhi := (DirectedSandpile.Phi_conv hd {z} (Set.singleton_subset_iff.2 hz)
      isCompact_singleton).tendsto_at (Set.mem_singleton z)
    refine le_of_tendsto_of_tendsto' (hPhi.comp hn).neg (hw z hz.1) (fun j => ?_)
    show -(PhiN (m (k j)) (latticePt d (m (k j)) z) / Rn d (m (k j)) ^ 2) ≤
      ((odo η (m (k j)) (latticePt d (m (k j)) z) : ℝ) -
        PhiN (m (k j)) (latticePt d (m (k j)) z)) / Rn d (m (k j)) ^ 2
    rw [← neg_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have : (0 : ℝ) ≤ (odo η (m (k j)) (latticePt d (m (k j)) z) : ℝ) := by
      exact_mod_cast compactness_odo_nonneg η _ _
    linarith

theorem limit_props (hd : 1 ≤ d) (η : Config d) (ηmin ηmax : ℤ) (hη : Bdd ηmin ηmax η)
    (hmax : ηmax ≤ 2 * (d : ℤ)) (w : ℝ × Rd d → ℝ) (hw : IsLimit η w) :
    ContinuousOn w (Dom d) ∧ (∀ z ∈ Dom d, |w z| ≤ Czero d ηmin * z.1) ∧
      ∀ z ∈ Dom d, -Phi z ≤ w z := by
  obtain ⟨m, hm, hconv⟩ := hw
  obtain ⟨k, w', hk, hc, hconv', hb, hP⟩ := compactness hd η ηmin ηmax hη hmax m hm
  have heq : ∀ z ∈ Dom d, w z = w' z := by
    intro z hz
    have h1 := (hconv {z} (Set.singleton_subset_iff.2 hz) isCompact_singleton).tendsto_at
      (Set.mem_singleton z)
    have h2 := (hconv' {z} (Set.singleton_subset_iff.2 hz) isCompact_singleton).tendsto_at
      (Set.mem_singleton z)
    exact tendsto_nhds_unique (h1.comp hk.tendsto_atTop) h2
  refine ⟨(hc.mono (fun z hz => hz.1)).congr heq, fun z hz => ?_, fun z hz => ?_⟩
  · rw [heq z hz]; exact hb z hz.1
  · rw [heq z hz]; exact hP z hz

theorem subsequence_principle (η : Config d) (w : ℝ × Rd d → ℝ)
    (h : ∀ m : ℕ → ℕ, StrictMono m → ∃ k : ℕ → ℕ, StrictMono k ∧ ConvergesLocally η (m ∘ k) w) :
    ConvergesLocally η id w := by
  intro K hK hKc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hcon
  obtain ⟨m, hm, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨k, hk, hconv⟩ := h m hm
  obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.1 (hconv K hK hKc) ε hε).exists
  exact hbad (k j) hj

end DirectedSandpile
