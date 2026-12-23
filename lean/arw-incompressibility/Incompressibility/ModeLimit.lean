/-
Every fixed sine coefficient of the centred wired configuration tends to `0` in mean.  The cube of
side `r` is cut into `n ^ d` tiles of side `r / n`.  On a tile the sine is nearly constant, and the
number of particles on a tile is close to `ρ` times its volume in mean: from below because the
wired law of the large cube dominates that of the tile, from above because the mean number of
particles of the large cube leaves no room for more.
-/
import Incompressibility.ModeTiles

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

open Mode

variable {d : ℕ}

private lemma coeff_le {n s r : ℕ} (hn : 1 ≤ n) (hr : n * s ≤ r) (hr1 : 1 ≤ r) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : Fin d → ℕ) (x : cube d r → Bool) :
    |modeCoef d r ρ k x| ≤
      (∑ j ∈ cube d n,
          |∑ w : cube d s, ext0 (cube d r) x ((w : Site d) + tau s j) - ρ * (s : ℝ) ^ d|)
        / (r : ℝ) ^ d + Real.pi * (∑ i, (k i : ℝ)) / n
        + (1 - ((n : ℝ) * s / r) ^ d) := by
  set S : Site d → ℝ := fun a =>
    ∏ i, Real.sin (Real.pi * (k i : ℝ) * ((a i : ℝ) + 1) / ((r : ℝ) + 1)) with hS
  set F : Site d → ℝ := fun a => (ext0 (cube d r) x a - ρ) * S a with hF
  set B := (cube d n).biUnion (fun i => ArwDensity.shift d (tau s i) (cube d s)) with hB
  set L : ℝ := Real.pi * (∑ i, (k i : ℝ)) / n with hL
  have hr0 : (0 : ℝ) < (r : ℝ) ^ d := by
    have : (0 : ℝ) < r := by exact_mod_cast hr1
    positivity
  have hBsub : B ⊆ cube d r := Finset.biUnion_subset.2 fun i hi => tile_sub hr hi
  have hBcard : (B.card : ℝ) = ((n : ℝ) * s) ^ d := by
    rw [hB, Finset.card_biUnion (tile_disjoint s _)]
    simp only [ArwDensity.shift, Finset.card_map, card_cube', Finset.sum_const, smul_eq_mul]
    push_cast
    ring
  have hSle : ∀ a, |S a| ≤ 1 := fun a => by
    rw [hS, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_sin_le_one _
  have hcen : ∀ a, |ext0 (cube d r) x a - ρ| ≤ 1 := fun a => by
    have h := ext0_bounds (cube d r) x a
    exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have hFle : ∀ a, |F a| ≤ 1 := fun a => by
    rw [hF, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hSle a)).trans (hcen a)
  have hrest : |∑ a ∈ cube d r \ B, F a| ≤ (r : ℝ) ^ d - ((n : ℝ) * s) ^ d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun a _ => hFle a).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset hBsub,
      Nat.cast_sub (Finset.card_le_card hBsub), hBcard, card_cube']
    push_cast
    rfl
  have htile : ∀ j ∈ cube d n, |∑ a ∈ ArwDensity.shift d (tau s j) (cube d s), F a| ≤
      |∑ w : cube d s, ext0 (cube d r) x ((w : Site d) + tau s j) - ρ * (s : ℝ) ^ d|
        + (s : ℝ) ^ d * L := by
    intro j _
    set E : cube d s → ℝ := fun w => ext0 (cube d r) x ((w : Site d) + tau s j) - ρ with hE
    have hosc : ∀ w : cube d s, |S ((w : Site d) + tau s j) - S (tau s j)| ≤ L := by
      intro w
      refine (prod_sin_sub _ _ _).trans ?_
      rw [hL, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      have hw := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 w.2 i)
      have hw0 : (0 : ℝ) ≤ ((w : Site d) i : ℝ) := by exact_mod_cast hw.1
      have hws : ((w : Site d) i : ℝ) ≤ s := by exact_mod_cast hw.2.le
      have hns : (n : ℝ) * s ≤ r := by exact_mod_cast hr
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hk : (0 : ℝ) ≤ Real.pi * (k i : ℝ) := by positivity
      have h1 : Real.pi * (k i : ℝ) * (((((w : Site d) + tau s j) i : ℤ) : ℝ) + 1) / ((r : ℝ) + 1)
          - Real.pi * (k i : ℝ) * ((((tau s j) i : ℤ) : ℝ) + 1) / ((r : ℝ) + 1)
          = Real.pi * (k i : ℝ) * (((w : Site d) i : ℝ) / ((r : ℝ) + 1)) := by
        rw [Pi.add_apply, Int.cast_add]
        ring
      have h2 : ((w : Site d) i : ℝ) / ((r : ℝ) + 1) ≤ 1 / n := by
        rw [div_le_div_iff₀ (by positivity) hn0, one_mul]
        nlinarith
      rw [h1, abs_of_nonneg (mul_nonneg hk (div_nonneg hw0 (by positivity)))]
      calc _ ≤ Real.pi * (k i : ℝ) * (1 / n) := mul_le_mul_of_nonneg_left h2 hk
        _ = _ := by ring
    have h1 : ∑ a ∈ ArwDensity.shift d (tau s j) (cube d s), F a
        = S (tau s j) * ∑ w, E w
          + ∑ w : cube d s, E w * (S ((w : Site d) + tau s j) - S (tau s j)) := by
      rw [sum_tile, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hF, hE]
      ring
    have h2 : ∑ w, E w
        = ∑ w : cube d s, ext0 (cube d r) x ((w : Site d) + tau s j) - ρ * (s : ℝ) ^ d := by
      simp only [hE, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, card_cube', nsmul_eq_mul]
      push_cast
      ring
    rw [h1, ← h2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hSle _)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => L)
        fun w _ => ?_).trans (le_of_eq ?_))
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hcen _)).trans (hosc w)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_cube', nsmul_eq_mul]
        push_cast
        rfl
  have hnum : ∑ z : cube d r, (bitReal (x z) - ρ) * S z
      = ∑ j ∈ cube d n, ∑ a ∈ ArwDensity.shift d (tau s j) (cube d s), F a
        + ∑ a ∈ cube d r \ B, F a := by
    rw [← Finset.sum_biUnion (tile_disjoint s _), ← hB, add_comm, Finset.sum_sdiff hBsub,
      ← Finset.sum_coe_sort (cube d r)]
    exact Finset.sum_congr rfl fun z _ => by rw [hF]; simp only [ext0_mem]
  have hmain : |∑ z : cube d r, (bitReal (x z) - ρ) * S z| ≤
      (∑ j ∈ cube d n,
          |∑ w : cube d s, ext0 (cube d r) x ((w : Site d) + tau s j) - ρ * (s : ℝ) ^ d|)
        + ((n : ℝ) * s) ^ d * L + ((r : ℝ) ^ d - ((n : ℝ) * s) ^ d) := by
    rw [hnum]
    refine (abs_add_le _ _).trans (add_le_add ?_ hrest)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum htile).trans (le_of_eq ?_))
    rw [Finset.sum_add_distrib, Finset.sum_const, card_cube', nsmul_eq_mul, mul_pow]
    push_cast
    ring
  have hLnn : 0 ≤ L := by positivity
  have hpow : ((n : ℝ) * s) ^ d ≤ (r : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) d
  change |(∑ z : cube d r, (bitReal (x z) - ρ) * S z) / (r : ℝ) ^ d| ≤ _
  rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0, div_pow]
  refine hmain.trans ?_
  have h3 := mul_le_mul_of_nonneg_right hpow hLnn
  have h4 : (∑ j ∈ cube d n,
          |∑ w : cube d s, ext0 (cube d r) x ((w : Site d) + tau s j) - ρ * (s : ℝ) ^ d|)
        / (r : ℝ) ^ d * (r : ℝ) ^ d
      = ∑ j ∈ cube d n,
          |∑ w : cube d s, ext0 (cube d r) x ((w : Site d) + tau s j) - ρ * (s : ℝ) ^ d| :=
    div_mul_cancel₀ _ hr0.ne'
  have h5 : ((n : ℝ) * s) ^ d / (r : ℝ) ^ d * (r : ℝ) ^ d = ((n : ℝ) * s) ^ d :=
    div_mul_cancel₀ _ hr0.ne'
  rw [add_mul, add_mul, sub_mul, h4, h5, one_mul]
  linarith

theorem ModeLimit_holds : CubeDensity → ModeLimit := by
  intro hcube d lam hd hlam μ hμ k
  have hd1 : 1 ≤ d := by omega
  have hp := family_wired (d := d) hd1 hlam
  set p := wired d lam with hpdef
  set ρ := dens d μ with hρdef
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hρ0 : 0 ≤ ρ := measureReal_nonneg
  have hρ1 : ρ ≤ 1 := measureReal_le_one
  set a : ℕ → ℝ := fun s => ∑ y : cube d s → Bool, p (cube d s) y *
    |(∑ z, bitReal (y z)) / (s : ℝ) ^ d - ρ| with ha
  have halim : Tendsto a atTop (𝓝 0) := hcube d lam hd hlam μ hμ
  have hM : Tendsto (fun s : ℕ => meanN p (cube d s) / (s : ℝ) ^ d) atTop (𝓝 ρ) := by
    refine (mean_cube p hp μ hμ hd1).congr fun s => ?_
    rw [card_cube', Nat.cast_pow]
    refine congrArg (· / _) (Finset.sum_congr rfl fun y _ => ?_)
    simp [ArwDensity.occ, bitReal, Finset.sum_boole]
  have hQ0 : ∀ r : ℕ, 0 ≤ ∑ x : cube d r → Bool, p (cube d r) x * |modeCoef d r ρ k x| :=
    fun r => Finset.sum_nonneg fun x _ => mul_nonneg (hp.nonneg _ _) (abs_nonneg _)
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun r => hb.trans_le (hQ0 r),
    fun ε hε => ?_⟩
  set C : ℝ := Real.pi * (∑ i, (k i : ℝ)) with hC
  obtain ⟨n, hn1, hnC⟩ : ∃ n : ℕ, 1 ≤ n ∧ C / n < ε := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const hε
    exact ((eventually_ge_atTop 1).and h).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set θ : ℕ → ℝ := fun r => (n : ℝ) * (r / n : ℕ) / r with hθ
  have hs : Tendsto (fun r : ℕ => r / n) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
  have hθlim : Tendsto θ atTop (𝓝 1) := by
    have hlow : Tendsto (fun r : ℕ => 1 - (n : ℝ) / r) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with r hr
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      have h1 : r ≤ n * (r / n) + n := by
        have h2 := Nat.div_add_mod r n
        have h3 := Nat.mod_lt r (by omega : 0 < n)
        omega
      have h4 : (r : ℝ) ≤ n * (r / n : ℕ) + n := by exact_mod_cast h1
      rw [hθ, le_div_iff₀ hr0, sub_mul, one_mul, div_mul_cancel₀ _ hr0.ne']
      linarith
    · exact Eventually.of_forall fun r => div_le_one_of_le₀
        (by exact_mod_cast Nat.mul_div_le r n) (by positivity)
  set B : ℕ → ℝ := fun r =>
    meanN p (cube d r) / (r : ℝ) ^ d * (n : ℝ) ^ d
      - θ r ^ d * (((n : ℝ) ^ d - 1) * (meanN p (cube d (r / n)) / ((r / n : ℕ) : ℝ) ^ d)
        + ρ - 2 * a (r / n))
      + C / n + (1 - θ r ^ d) with hBdef
  have hBlim : Tendsto B atTop
      (𝓝 (ρ * (n : ℝ) ^ d - 1 ^ d * (((n : ℝ) ^ d - 1) * ρ + ρ - 2 * 0) + C / n + (1 - 1 ^ d))) :=
    (((hM.mul_const _).sub ((hθlim.pow d).mul
      ((((hM.comp hs).const_mul _).add_const ρ).sub ((halim.comp hs).const_mul 2)))).add_const
        _).add ((hθlim.pow d).const_sub 1)
  have hlim : ρ * (n : ℝ) ^ d - 1 ^ d * (((n : ℝ) ^ d - 1) * ρ + ρ - 2 * 0) + C / n + (1 - 1 ^ d)
      = C / n := by
    rw [one_pow]
    ring
  rw [hlim] at hBlim
  filter_upwards [hBlim.eventually_lt_const hnC, eventually_ge_atTop n] with r hBr hrn
  refine lt_of_le_of_lt ?_ hBr
  set s := r / n with hsdef
  have hs1 : 1 ≤ s := (Nat.one_le_div_iff (by omega)).2 hrn
  have hnsr : n * s ≤ r := Nat.mul_div_le r n
  have hr1 : 1 ≤ r := hn1.trans hrn
  have hsR : (0 : ℝ) < (s : ℝ) ^ d := by
    have : (0 : ℝ) < s := by exact_mod_cast hs1
    positivity
  have hrR : (0 : ℝ) < (r : ℝ) ^ d := by
    have : (0 : ℝ) < r := by exact_mod_cast hr1
    positivity
  have hsmall : ∑ y : cube d s → Bool, p (cube d s) y * |∑ w, bitReal (y w) - ρ * (s : ℝ) ^ d|
      = (s : ℝ) ^ d * a s := by
    simp only [ha]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : ∑ w, bitReal (y w) - ρ * (s : ℝ) ^ d
        = (s : ℝ) ^ d * ((∑ z, bitReal (y z)) / (s : ℝ) ^ d - ρ) := by
      field_simp
    rw [h1, abs_mul, abs_of_pos hsR]
    ring
  set D : ℝ := meanN p (cube d r) - ((n : ℝ) ^ d - 1) * meanN p (cube d s) - ρ * (s : ℝ) ^ d
    + 2 * ((s : ℝ) ^ d * a s) with hD
  have hQ : ∑ x : cube d r → Bool, p (cube d r) x * |modeCoef d r ρ k x|
      ≤ (n : ℝ) ^ d * D / (r : ℝ) ^ d + C / n + (1 - θ r ^ d) := by
    have h1 := fun x => mul_le_mul_of_nonneg_left
      (coeff_le hn1 hnsr hr1 ρ hρ0 hρ1 k x) (hp.nonneg (cube d r) x)
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_one, one_mul, ← hC]
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum (cube d n)]
    refine div_le_div_of_nonneg_right ?_ hrR.le
    rw [Finset.sum_comm]
    have h2 : ∀ j ∈ cube d n, ∑ x : cube d r → Bool, p (cube d r) x *
        |∑ w : cube d s, ext0 (cube d r) x ((w : Site d) + tau s j) - ρ * (s : ℝ) ^ d| ≤ D := by
      intro j hj
      rw [hD, ← hsmall]
      exact tile_dev hp hnsr hj _
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_cube', nsmul_eq_mul, Nat.cast_pow]
  refine hQ.trans (le_of_eq ?_)
  have hθr : θ r = (n : ℝ) * s / r := rfl
  simp only [hBdef, hD, hθr, ← hsdef, div_pow, mul_pow]
  field_simp
  ring

end ArwIncompressibility
