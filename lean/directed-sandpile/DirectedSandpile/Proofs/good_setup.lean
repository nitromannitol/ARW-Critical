-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma good-points, Steps 1 and 2 (l. 1233-1258).
-/
import DirectedSandpile.Defs

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace DirectedSandpile

variable {d : ℕ}

private theorem good_setup_chi_le (s T r : ℝ) (hs : 0 ≤ s) (z : ℝ × Rd d) (h0 : 0 ≤ z.1)
    (_hT : z.1 < T) (hr : ‖z.2‖ ≤ r) : chi s T r z ≤ -(s * (1 / (T - z.1))) := by
  have h1 : ‖z.2‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
  have h2 : (‖z.2‖ ^ 2 - r ^ 2) / 2 - z.1 - 1 / (T - z.1) ≤ -(1 / (T - z.1)) := by linarith
  unfold chi
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left h2 hs

private theorem good_setup_chi_nonpos (s T r : ℝ) (hs : 0 ≤ s) (z : ℝ × Rd d) (h0 : 0 ≤ z.1)
    (hT : z.1 < T) (hr : ‖z.2‖ ≤ r) : chi s T r z ≤ 0 := by
  refine (good_setup_chi_le s T r hs z h0 hT hr).trans (neg_nonpos.2 (mul_nonneg hs ?_))
  exact div_nonneg zero_le_one (by linarith)

/-- The claim of Step 1: a margin `τ`. -/
private theorem good_setup_margin (vbar v : ℝ × Rd d → ℝ) (hc1 : ContinuousOn vbar (Dom d))
    (hc2 : ContinuousOn v (Dom d)) (h2 : ∀ z ∈ Dom d, 0 ≤ v z)
    (h0 : ∀ x : Rd d, x ≠ 0 → vbar (0, x) = 0)
    (horig : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[Dom d] (0 : ℝ × Rd d), vbar z - v z ≤ ε)
    (s T r m : ℝ) (hs : 0 < s) (hT : 0 < T) (_hr : 0 < r) (hm : 0 < m)
    (hsupp : ∀ z ∈ Dom d, z.1 ≤ T → r ≤ ‖z.2‖ → vbar z = 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ z : ℝ × Rd d, 0 < z.1 → z.1 < T → ‖z.2‖ < r →
      m / 8 < vbar z - v z + chi s T r z →
        τ < z.1 ∧ z.1 < T - τ ∧ ‖z.2‖ < r - τ := by
  by_contra hcon
  have hbad : ∀ n : ℕ, ∃ z : ℝ × Rd d, 0 < z.1 ∧ z.1 < T ∧ ‖z.2‖ < r ∧
      m / 8 < vbar z - v z + chi s T r z ∧
      ¬ (1 / ((n : ℝ) + 1) < z.1 ∧ z.1 < T - 1 / ((n : ℝ) + 1) ∧
        ‖z.2‖ < r - 1 / ((n : ℝ) + 1)) := by
    intro n
    by_contra hn
    refine hcon ⟨1 / ((n : ℝ) + 1), by positivity, fun z a b c e => ?_⟩
    by_contra f
    exact hn ⟨z, a, b, c, e, f⟩
  choose y hy1 hy2 hy3 hy4 hy5 using hbad
  have hK : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Rd d) r) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hyK : ∀ n, y n ∈ Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Rd d) r := fun n =>
    ⟨⟨(hy1 n).le, (hy2 n).le⟩, mem_closedBall_zero_iff.2 (hy3 n).le⟩
  obtain ⟨w, hwK, φ, hφ, hlim⟩ := hK.tendsto_subseq hyK
  have hw1 : 0 ≤ w.1 := hwK.1.1
  have hw2 : ‖w.2‖ ≤ r := mem_closedBall_zero_iff.1 hwK.2
  have ht : Tendsto (fun k => (y (φ k)).1) atTop (𝓝 w.1) :=
    (continuous_fst.tendsto w).comp hlim
  have hx : Tendsto (fun k => ‖(y (φ k)).2‖) atTop (𝓝 ‖w.2‖) :=
    ((continuous_snd.tendsto w).comp hlim).norm
  have hτ : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hDom : ∀ k, y (φ k) ∈ Dom d := fun k =>
    ⟨(hy1 _).le, fun h => (hy1 (φ k)).ne' (by rw [h]; rfl)⟩
  have hlimD : Tendsto (fun k => y (φ k)) atTop (𝓝[Dom d] w) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hDom⟩
  have hbdry : ¬ (0 < w.1 ∧ w.1 < T ∧ ‖w.2‖ < r) := by
    rintro ⟨a, b, c⟩
    have e1 := (ht.sub hτ).eventually_const_lt (show (0 : ℝ) < w.1 - 0 by linarith)
    have e2 := ((tendsto_const_nhds (x := T)).sub (hτ.add ht)).eventually_const_lt
      (show (0 : ℝ) < T - (0 + w.1) by linarith)
    have e3 := ((tendsto_const_nhds (x := r)).sub (hτ.add hx)).eventually_const_lt
      (show (0 : ℝ) < r - (0 + ‖w.2‖) by linarith)
    obtain ⟨k, k1, k2, k3⟩ := (e1.and (e2.and e3)).exists
    exact hy5 (φ k) ⟨by linarith, by linarith, by linarith⟩
  by_cases hwT : T ≤ w.1
  · have hwD : w ∈ Dom d := by
      refine ⟨hw1, fun h => ?_⟩
      have : w.1 = 0 := by rw [h]; rfl
      linarith
    have hwT' : w.1 = T := le_antisymm hwK.1.2 hwT
    have hv : Tendsto (fun k => vbar (y (φ k))) atTop (𝓝 (vbar w)) := (hc1 w hwD).tendsto.comp hlimD
    have hlim0 : Tendsto (fun k => (vbar (y (φ k)) - m / 8) * (T - (y (φ k)).1)) atTop
        (𝓝 ((vbar w - m / 8) * (T - w.1))) :=
      (hv.sub_const _).mul (tendsto_const_nhds.sub ht)
    rw [hwT', sub_self, mul_zero] at hlim0
    have : s ≤ 0 := by
      refine ge_of_tendsto hlim0 (Eventually.of_forall fun k => ?_)
      have hu : 0 < T - (y (φ k)).1 := sub_pos.2 (hy2 _)
      have h3 := good_setup_chi_le s T r hs.le (y (φ k)) (hy1 _).le (hy2 _) (hy3 _).le
      have h4 := h2 _ (hDom k)
      have h5 := hy4 (φ k)
      have h6 : s * (1 / (T - (y (φ k)).1)) ≤ vbar (y (φ k)) - m / 8 := by linarith
      rw [mul_one_div, div_le_iff₀ hu] at h6
      exact h6
    linarith
  rw [not_le] at hwT
  by_cases hw0 : w = 0
  · rw [hw0] at hlimD
    obtain ⟨k, hk⟩ := (hlimD.eventually (horig (m / 16) (by positivity))).exists
    have h3 := good_setup_chi_nonpos s T r hs.le (y (φ k)) (hy1 _).le (hy2 _) (hy3 _).le
    have h5 := hy4 (φ k)
    linarith
  · have hwD : w ∈ Dom d := ⟨hw1, hw0⟩
    have hvw : vbar w = 0 := by
      rcases hw1.lt_or_eq with h | h
      · refine hsupp w hwD hwT.le (not_lt.1 fun hc => hbdry ⟨h, hwT, hc⟩)
      · have e : w = (0, w.2) := Prod.ext h.symm rfl
        have : w.2 ≠ 0 := fun hc => hw0 (by rw [e, hc]; rfl)
        rw [e]
        exact h0 _ this
    have hchi : ContinuousAt (chi (d := d) s T r) w := by
      unfold chi
      refine continuousAt_const.mul (ContinuousAt.sub (ContinuousAt.sub ?_ continuousAt_fst) ?_)
      · exact ((continuousAt_snd.norm.pow 2).sub continuousAt_const).div_const 2
      · exact continuousAt_const.div (continuousAt_const.sub continuousAt_fst)
          (sub_ne_zero.2 hwT.ne')
    have hG : Tendsto (fun k => vbar (y (φ k)) - v (y (φ k)) + chi s T r (y (φ k))) atTop
        (𝓝 (vbar w - v w + chi s T r w)) :=
      (((hc1 w hwD).tendsto.comp hlimD).sub ((hc2 w hwD).tendsto.comp hlimD)).add
        (hchi.tendsto.comp hlim)
    have h3 : m / 8 ≤ vbar w - v w + chi s T r w :=
      ge_of_tendsto hG (Eventually.of_forall fun k => (hy4 (φ k)).le)
    have h4 := h2 w hwD
    have h5 := good_setup_chi_nonpos s T r hs.le w hw1 hwT hw2
    linarith

theorem good_setup (vbar v : ℝ × Rd d → ℝ) (hc1 : ContinuousOn vbar (Dom d))
    (hc2 : ContinuousOn v (Dom d)) (h1 : ∀ z ∈ Dom d, 0 ≤ vbar z) (h2 : ∀ z ∈ Dom d, 0 ≤ v z)
    (h0 : ∀ x : Rd d, x ≠ 0 → vbar (0, x) = 0)
    (hsupp : ∀ T0 : ℝ, 0 < T0 → ∃ r : ℝ, 0 < r ∧
      ∀ z ∈ Dom d, z.1 ≤ T0 → r ≤ ‖z.2‖ → vbar z = 0)
    (horig : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[Dom d] (0 : ℝ × Rd d), vbar z - v z ≤ ε)
    (hex : ∃ z ∈ Dom d, v z < vbar z) : Nonempty (Regularized vbar v) := by
  obtain ⟨z0, hz0D, hlt⟩ := hex
  set m : ℝ := vbar z0 - v z0 with hmdef
  have hm : 0 < m := sub_pos.2 hlt
  have hvz0 : 0 < vbar z0 := (h2 z0 hz0D).trans_lt hlt
  have ht0 : 0 < z0.1 := by
    refine hz0D.1.lt_of_ne fun h => ?_
    have e : z0 = (0, z0.2) := Prod.ext h.symm rfl
    have : z0.2 ≠ 0 := fun hc => hz0D.2 (by rw [e, hc]; rfl)
    have := h0 _ this
    rw [← e] at this
    linarith
  set T : ℝ := z0.1 + 1 with hTdef
  have hT : 0 < T := by linarith
  obtain ⟨r, hr, hr0⟩ := hsupp T hT
  have hx0 : ‖z0.2‖ < r := by
    refine not_le.1 fun h => ?_
    have := hr0 z0 hz0D (by linarith) h
    linarith
  set E : ℝ := r ^ 2 / 2 + T with hEdef
  have hE : 0 < E := by positivity
  set s : ℝ := m / (2 * E) with hsdef
  have hs : 0 < s := by positivity
  have hG0 : m / 2 ≤ vbar z0 - v z0 + chi s T r z0 := by
    have hsE : s * E = m / 2 := by rw [hsdef]; field_simp
    have h3 : -E ≤ (‖z0.2‖ ^ 2 - r ^ 2) / 2 - z0.1 - 1 / (T - z0.1) := by
      have : T - z0.1 = 1 := by rw [hTdef]; ring
      rw [this, hEdef, hTdef]
      have := sq_nonneg ‖z0.2‖
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hs.le
    rw [mul_neg, hsE] at h4
    unfold chi
    rw [← hmdef]
    linarith
  obtain ⟨τ, hτ, hmar⟩ := good_setup_margin vbar v hc1 hc2 h2 h0 horig s T r m hs hT hr hm hr0
  have hz0Ω : z0 ∈ Omg d T r τ :=
    hmar z0 ht0 (by linarith) hx0 (by linarith)
  set N : Set (ℝ × Rd d) := Ncl d T r τ with hNdef
  have hNmem : ∀ z : ℝ × Rd d, τ ≤ z.1 → z.1 ≤ T - τ → ‖z.2‖ ≤ r - τ → z ∈ N := by
    intro z a b c
    exact ⟨by linarith, by linarith, by linarith⟩
  have hz0N : z0 ∈ N := hNmem z0 hz0Ω.1.le hz0Ω.2.1.le hz0Ω.2.2.le
  have hNc : IsCompact N := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc.prod (isCompact_closedBall (0 : Rd d) r))
      (s := Set.Icc (τ / 2) (T - τ / 2) ×ˢ Metric.closedBall (0 : Rd d) r) ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          (isClosed_le continuous_snd.norm continuous_const))
    · rintro z ⟨a, b, c⟩
      exact ⟨⟨a, b⟩, mem_closedBall_zero_iff.2 (by linarith)⟩
  have hND : N ⊆ Dom d := by
    rintro z ⟨a, _, _⟩
    have hz : 0 < z.1 := by linarith
    exact ⟨hz.le, fun h => hz.ne' (by rw [h]; rfl)⟩
  obtain ⟨M1, hM1⟩ := hNc.bddAbove_image (hc1.mono hND)
  obtain ⟨M2, hM2⟩ := hNc.bddAbove_image (hc2.mono hND)
  set Λ : ℝ := max (max M1 M2) 1 with hΛdef
  have hΛ : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΛ1 : ∀ z ∈ N, vbar z ≤ Λ := fun z hz =>
    (hM1 (Set.mem_image_of_mem _ hz)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hΛ2 : ∀ z ∈ N, v z ≤ Λ := fun z hz =>
    (hM2 (Set.mem_image_of_mem _ hz)).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨ρ1, hρ1, hu1⟩ := Metric.uniformContinuousOn_iff.1
    (hNc.uniformContinuousOn_of_continuous (hc1.mono hND)) (m / 16) (by positivity)
  obtain ⟨ρ2, hρ2, hu2⟩ := Metric.uniformContinuousOn_iff.1
    (hNc.uniformContinuousOn_of_continuous (hc2.mono hND)) (m / 16) (by positivity)
  set ρ : ℝ := min (min ρ1 ρ2) (τ / 2) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρ1 hρ2) (half_pos hτ)
  set δ : ℝ := ρ ^ 2 / (4 * Λ) with hδdef
  have hδ : 0 < δ := by positivity
  have hsmallsq : ∀ z z' : ℝ × Rd d, sqd z' z / (2 * δ) ≤ Λ → sqd z' z < ρ ^ 2 := by
    intro z z' h
    rw [div_le_iff₀ (by positivity)] at h
    have e : Λ * (2 * δ) = ρ ^ 2 / 2 := by rw [hδdef]; field_simp; ring
    have := pow_pos hρ 2
    linarith
  have hdist : ∀ z z' : ℝ × Rd d, sqd z' z < ρ ^ 2 → dist z' z < ρ := by
    intro z z' h
    unfold sqd at h
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq]
      refine abs_lt_of_sq_lt_sq ?_ hρ.le
      have := sq_nonneg ‖z'.2 - z.2‖
      linarith
    · rw [dist_eq_norm]
      refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1 ?_
      have := sq_nonneg (z'.1 - z.1)
      linarith
  have hsqd0 : ∀ z z' : ℝ × Rd d, 0 ≤ sqd z' z / (2 * δ) := fun z z' =>
    div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  have hself : ∀ z : ℝ × Rd d, sqd z z / (2 * δ) = 0 := fun z => by simp [sqd]
  have hbdd1 : ∀ z, BddAbove ((fun z' => vbar z' - sqd z' z / (2 * δ)) '' N) := by
    intro z
    refine ⟨Λ, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    have := hΛ1 z' hz'
    have := hsqd0 z z'
    dsimp only
    linarith
  have hbdd2 : ∀ z, BddBelow ((fun z' => v z' + sqd z' z / (2 * δ)) '' N) := by
    intro z
    refine ⟨0, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    exact add_nonneg (h2 z' (hND hz')) (hsqd0 z z')
  have ha_ge : ∀ z ∈ N, vbar z ≤ supConv N δ vbar z := by
    intro z hz
    refine le_csSup (hbdd1 z) ⟨z, hz, ?_⟩
    simp only [hself, sub_zero]
  have hb_le : ∀ z ∈ N, infConv N δ v z ≤ v z := by
    intro z hz
    refine csInf_le (hbdd2 z) ⟨z, hz, ?_⟩
    simp only [hself, add_zero]
  have ha_le : ∀ z ∈ N, supConv N δ vbar z ≤ vbar z + m / 16 := by
    intro z hz
    refine csSup_le ⟨_, Set.mem_image_of_mem _ hz⟩ ?_
    rintro _ ⟨z', hz', rfl⟩
    dsimp only
    by_cases hc : vbar z ≤ vbar z' - sqd z' z / (2 * δ)
    · have h3 : sqd z' z < ρ ^ 2 := by
        refine hsmallsq z z' ?_
        have := hΛ1 z' hz'
        have := h1 z (hND hz)
        linarith
      have h4 := hu1 z' hz' z hz ((hdist z z' h3).trans_le
        ((min_le_left _ _).trans (min_le_left _ _)))
      rw [Real.dist_eq, abs_lt] at h4
      have := hsqd0 z z'
      linarith [h4.2]
    · have := not_le.1 hc
      linarith
  have hb_ge : ∀ z ∈ N, v z - m / 16 ≤ infConv N δ v z := by
    intro z hz
    refine le_csInf ⟨_, Set.mem_image_of_mem _ hz⟩ ?_
    rintro _ ⟨z', hz', rfl⟩
    dsimp only
    by_cases hc : v z' + sqd z' z / (2 * δ) ≤ v z
    · have h3 : sqd z' z < ρ ^ 2 := by
        refine hsmallsq z z' ?_
        have := hΛ2 z hz
        have := h2 z' (hND hz')
        linarith
      have h4 := hu2 z' hz' z hz ((hdist z z' h3).trans_le
        ((min_le_left _ _).trans (min_le_right _ _)))
      rw [Real.dist_eq, abs_lt] at h4
      have := hsqd0 z z'
      linarith [h4.1]
    · have := not_le.1 hc
      linarith
  have hρτ : ρ ^ 2 ≤ (τ / 2) ^ 2 := pow_le_pow_left₀ hρ.le (min_le_right _ _) 2
  refine ⟨{ s := s, T := T, r := r, τ := τ, δ := δ, m := m, z0 := z0, s_pos := hs, τ_pos := hτ,
            δ_pos := hδ, m_pos := hm, z0_mem := hz0Ω, high := ?_, low := ?_, near_a := ?_,
            near_b := ?_ }⟩
  · rw [← hNdef]
    have := ha_ge z0 hz0N
    have := hb_le z0 hz0N
    linarith
  · intro z hz
    rw [← hNdef]
    have hopen : IsOpen (Omg d T r τ) :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_snd.norm continuous_const))
    rw [hopen.frontier_eq] at hz
    have hcl : closure (Omg d T r τ)
        ⊆ {z : ℝ × Rd d | τ ≤ z.1 ∧ z.1 ≤ T - τ ∧ ‖z.2‖ ≤ r - τ} := by
      refine closure_minimal (fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩) ?_
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          (isClosed_le continuous_snd.norm continuous_const))
    obtain ⟨a, b, c⟩ := hcl hz.1
    have hzN := hNmem z a b c
    have hG : vbar z - v z + chi s T r z ≤ m / 8 := by
      refine not_lt.1 fun h => hz.2 ?_
      exact hmar z (by linarith) (by linarith) (by linarith) h
    have := ha_le z hzN
    have := hb_ge z hzN
    linarith
  · intro z hz z' hz' h
    rw [← hNdef] at h hz hz'
    refine lt_of_lt_of_le (hsmallsq z z' ?_) hρτ
    have := ha_ge z hz
    have := hΛ1 z' hz'
    have := h1 z (hND hz)
    linarith
  · intro z hz z' hz' h
    rw [← hNdef] at h hz hz'
    refine lt_of_lt_of_le (hsmallsq z z' ?_) hρτ
    have := hb_le z hz
    have := hΛ2 z hz
    have := h2 z' (hND hz')
    linarith

end DirectedSandpile
