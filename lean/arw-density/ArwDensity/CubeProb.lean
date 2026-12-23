import ArwDensity.DensityConjectureFinal
/-!
Convergence in probability on the cubes `{0, …, w-1}^d` of every width `w`. The lower tail on a
cube of width `w` is at most the lower tail on a box of side `w` or `w - 1` inside it, and the upper
tail follows from the lower tail and the mean.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

private lemma wired_lower_shift (hd : 1 ≤ d) (hlam : 0 < lam) (c : Site d) (V : Finset (Site d))
    (s : ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y : shift d c V → Bool => (occ y : ℝ) < s),
        wired d lam (shift d c V) y
      = ∑ y ∈ Finset.univ.filter (fun y : V → Bool => (occ y : ℝ) < s), wired d lam V y := by
  have hF := family_wired (d := d) hd hlam
  let e : V ≃ shift d c V := (Equiv.addRight c).subtypeEquiv fun a => (Finset.mem_map' _).symm
  have hocc : ∀ y : shift d c V → Bool, occ (y ∘ e) = occ y := fun y =>
    Finset.card_equiv e fun v => by simp
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)).symm _ _ fun y => ?_
  change _ = if (occ (y ∘ e) : ℝ) < s then wired d lam V (y ∘ e) else 0
  rw [hocc, hF.cov c V y]
  rfl

private lemma lower_tail_cube (hd : 1 ≤ d) (hlam : 0 < lam) (m : ℝ)
    (hm : Tendsto (fun n => meanDens d lam (box d n)) atTop (𝓝 m)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun w => ∑ y ∈ Finset.univ.filter (fun y : cube d w → Bool =>
      (occ y : ℝ) / ((cube d w).card : ℝ) < m - ε), wired d lam (cube d w) y) atTop (𝓝 0) := by
  intro ε hε
  have hF := family_wired (d := d) hd hlam
  have hN : ∀ w : ℕ, (cube d w).card = w ^ d := fun w => by
    simp [cube, Fintype.card_piFinset, Int.card_Ico]
  have hU : ∀ n : ℕ, (box d n).card = (2 * n + 1) ^ d := fun n => by
    have : ((n : ℤ) + 1 + n).toNat = 2 * n + 1 := by omega
    simp [box, Fintype.card_piFinset, Int.card_Icc, this]
  -- the radius of the box inside the cube of width `w`
  set n : ℕ → ℕ := fun w => (w - 1) / 2 with hn
  have hnat : Tendsto n atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b + 1, fun w hw => by simp only [hn]; omega⟩
  have hshare : Tendsto (fun w => ((box d (n w)).card : ℝ) / ((cube d w).card : ℝ)) atTop
      (𝓝 1) := by
    have hlow : Tendsto (fun w : ℕ => (1 - 1 / (w : ℝ)) ^ d) atTop (𝓝 1) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).pow d
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with w hw
      have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
      have h1 : (w : ℝ) - 1 ≤ (2 * n w + 1 : ℕ) := by
        have : w ≤ 2 * n w + 1 + 1 := by simp only [hn]; omega
        have : (w : ℝ) ≤ (2 * n w + 1 : ℕ) + 1 := by exact_mod_cast this
        linarith
      rw [hN, hU, Nat.cast_pow, Nat.cast_pow, ← div_pow]
      refine pow_le_pow_left₀ ?_ ?_ d
      · rw [sub_nonneg, div_le_one hw0]; exact_mod_cast hw
      · rw [one_sub_div hw0.ne']
        exact div_le_div_of_nonneg_right h1 hw0.le
    · filter_upwards [eventually_ge_atTop 1] with w hw
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      rw [hN, hU]
      exact_mod_cast Nat.pow_le_pow_left (show 2 * n w + 1 ≤ w by simp only [hn]; omega) d
  have hlt : ∀ᶠ w in atTop,
      m - ε < ((box d (n w)).card : ℝ) / ((cube d w).card : ℝ) * (m - ε / 2) := by
    have := hshare.mul_const (m - ε / 2)
    rw [one_mul] at this
    exact this.eventually_const_lt (by linarith)
  refine squeeze_zero' (Eventually.of_forall fun w =>
      Finset.sum_nonneg fun y _ => hF.nonneg _ y) ?_
    ((lower_tail hd hlam m hm (ε / 2) (by linarith)).comp hnat)
  filter_upwards [hlt, eventually_ge_atTop 1] with w hw hw1
  have hN0 : (0 : ℝ) < (cube d w).card := by
    rw [hN]; exact_mod_cast pow_pos (show 0 < w from hw1) d
  have hU0 : (0 : ℝ) < (box d (n w)).card := by
    rw [hU]; exact_mod_cast pow_pos (show 0 < 2 * n w + 1 by omega) d
  have hsub : shift d (fun _ => (n w : ℤ)) (box d (n w)) ⊆ cube d w := by
    intro x hx
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr ?_
    have := mem_shift_box.mp hx i
    have : 2 * n w + 1 ≤ w := by simp only [hn]; omega
    omega
  have hthr : (m - ε) * (cube d w).card ≤ (m - ε / 2) * (box d (n w)).card := by
    have := mul_le_mul_of_nonneg_right hw.le hN0.le
    rwa [mul_right_comm, div_mul_cancel₀ _ hN0.ne', mul_comm ((box d (n w)).card : ℝ)] at this
  have e1 : ∑ y ∈ Finset.univ.filter (fun y : cube d w → Bool =>
        (occ y : ℝ) / (cube d w).card < m - ε), wired d lam (cube d w) y
      = ∑ y ∈ Finset.univ.filter (fun y : cube d w → Bool =>
          (occ y : ℝ) < (m - ε) * (cube d w).card), wired d lam (cube d w) y :=
    Finset.sum_congr (Finset.filter_congr fun y _ => by rw [div_lt_iff₀ hN0]) fun _ _ => rfl
  have e2 : ∑ y ∈ Finset.univ.filter (fun y : box d (n w) → Bool =>
        (occ y : ℝ) / (box d (n w)).card < m - ε / 2), wired d lam (box d (n w)) y
      = ∑ y ∈ Finset.univ.filter (fun y : box d (n w) → Bool =>
          (occ y : ℝ) < (m - ε / 2) * (box d (n w)).card), wired d lam (box d (n w)) y :=
    Finset.sum_congr (Finset.filter_congr fun y _ => by rw [div_lt_iff₀ hU0]) fun _ _ => rfl
  simp only [Function.comp_apply]
  rw [e1, e2]
  refine (lower_dom hd hlam hsub _).trans
    (le_of_eq_of_le (wired_lower_shift hd hlam _ _ _) ?_)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hF.nonneg _ y
  rw [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, hy.2.trans_le hthr⟩

/-- Under the wired laws the density on the cube of width `w` converges in probability to the
density of the infinite-volume limit. -/
theorem density_exists_prob_cube (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam)
    (μ : Measure (Site d → Bool)) (hμ : IsWiredLimit d lam μ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun w => ∑ y ∈ Finset.univ.filter (fun y : cube d w → Bool =>
        ε < |(occ y : ℝ) / ((cube d w).card : ℝ) - dens d μ|), wired d lam (cube d w) y)
      atTop (𝓝 0) := by
  have hF := family_wired (d := d) hd hlam
  have hX : ∀ (w : ℕ) (y : cube d w → Bool),
      0 ≤ (occ y : ℝ) / (cube d w).card ∧ (occ y : ℝ) / (cube d w).card ≤ 1 := by
    intro w y
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
    have : occ y ≤ (cube d w).card :=
      (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_coe])
    exact_mod_cast this
  have hmean : Tendsto (fun w => ∑ y, wired d lam (cube d w) y *
      ((occ y : ℝ) / (cube d w).card)) atTop (𝓝 (dens d μ)) := by
    refine (mean_cube _ hF μ hμ hd).congr fun w => ?_
    simp only [meanCount, Finset.sum_div, mul_div_assoc]
  have hlow := lower_tail_cube hd hlam (dens d μ) (mean_box _ hF μ hμ hd)
  have hup := upper_of_lower (fun w => wired d lam (cube d w))
    (fun w y => (occ y : ℝ) / (cube d w).card) (dens d μ) (fun w => hF.nonneg _)
    (fun w => hF.sum_one _) hX hmean hlow ε hε
  have h := (hlow ε hε).add hup
  rw [add_zero] at h
  refine squeeze_zero (fun w => Finset.sum_nonneg fun y _ => hF.nonneg _ y) (fun w => ?_) h
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have h0 := hF.nonneg (cube d w) y
  split_ifs with h1 h2 h3 h3 <;> try linarith
  rcases lt_abs.mp h1 with h4 | h4
  · exact absurd (by linarith) h3
  · exact absurd (by linarith) h2

/-- The density conjecture in probability, on cubes of every width. -/
theorem density_conjecture_prob_cube (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun w => ∑ y ∈ Finset.univ.filter (fun y : cube d w → Bool =>
        ε < |(occ y : ℝ) / ((cube d w).card : ℝ) - (rhoC d lam : ℝ)|), wired d lam (cube d w) y)
      atTop (𝓝 0) := by
  obtain ⟨_, _, _, μ, hμ, hdens⟩ := density_conjecture_holds d lam hd hlam
  rw [← hdens]
  exact density_exists_prob_cube d lam hd hlam μ hμ ε hε

end ArwDensity
