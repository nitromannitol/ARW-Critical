/-
The density of the cube of side `s` under its own wired law tends in mean to the density of the
infinite-volume limit.
-/
import Incompressibility.Copies
import ArwDensity.Means
import ArwDensity.Packing

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

private lemma sum_bitReal {V : Type} [Fintype V] (x : V → Bool) :
    (∑ v, bitReal (x v)) = (ArwDensity.occ x : ℝ) := by
  simp only [bitReal, ArwDensity.occ, Finset.sum_boole]

private lemma prod_expect {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] (w : β → ℝ)
    (hw : ∑ a, w a = 1) (C : Finset ι) (g : ι → β → ℝ) :
    ∑ x : ι → β, (∏ i, w (x i)) * ∏ i ∈ C, g i (x i) = ∏ i ∈ C, ∑ a, w a * g i a := by
  have h := Fintype.prod_sum fun i a => w a * if i ∈ C then g i a else 1
  have e : ∀ i, (∑ a, w a * if i ∈ C then g i a else 1)
      = if i ∈ C then ∑ a, w a * g i a else 1 := by
    intro i
    split_ifs <;> simp [hw]
  simp only [e, Finset.prod_mul_distrib, Fintype.prod_ite_mem] at h
  exact h.symm

/-- The count in the cube of side `n` is rarely much below the number of copies times the mean
count of one copy. -/
private lemma low_count (geo : Th.GridFacts) (dom : BlockDomination) {d : ℕ} {lam η : ℝ}
    (hd : 2 ≤ d) (hlam : 0 < lam) {R n : ℕ} (hR : 1 ≤ R) (hm : 0 < n / (R + 1)) (hη : 0 < η) :
    ∑ y ∈ Finset.univ.filter (fun y : cube d n → Bool => (ArwDensity.occ y : ℝ) <
        ((n / (R + 1) : ℕ) : ℝ) ^ d * (meanCount (wired d lam (cube d R)) - (R : ℝ) ^ d * η)),
      wired d lam (cube d n) y ≤ 1 / (((n / (R + 1) : ℕ) : ℝ) ^ d * η ^ 2) := by
  have : NeZero d := ⟨by omega⟩
  have fam := family_wired (d := d) (lam := lam) (by omega) hlam
  have h := fun j hj => (geo d hd R n hR).1 j hj
  set w := wired d lam (cube d R) with hw
  set M := meanCount w with hM
  set N : ℝ := ((n / (R + 1) : ℕ) : ℝ) ^ d with hN
  set p : (cube d (n / (R + 1)) → cube d R → Bool) → ℝ := fun x => ∏ j, w (x j) with hp
  set X : cube d (n / (R + 1)) → (cube d (n / (R + 1)) → cube d R → Bool) → ℝ :=
    fun c x => (ArwDensity.occ (x c) : ℝ) with hX
  have hcard : ((Finset.univ : Finset (cube d (n / (R + 1)))).card : ℝ) = N := by
    rw [Finset.card_univ, Fintype.card_coe, card_cube, Nat.cast_pow]
  have hN0 : 0 < N := pow_pos (Nat.cast_pos.2 hm) d
  have hR0 : (0 : ℝ) < (R : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hR) d
  have hp1 : ∑ x, p x = 1 := by
    simpa [hp] using prod_expect (ι := cube d (n / (R + 1))) w (fam.sum_one _) ∅ fun _ _ => 1
  have one : ∀ c, ∑ x, p x * X c x = M := fun c => by
    simpa [hp, hX, hM, meanCount] using prod_expect w (fam.sum_one _) {c}
      fun _ a => (ArwDensity.occ a : ℝ)
  have cheb := chebyshev_pairs p (fun x => Finset.prod_nonneg fun j _ => fam.nonneg _ _) hp1
    Finset.univ X M ((R : ℝ) ^ d) (N * (R : ℝ) ^ d * η) (by positivity)
    (fun c _ x => ⟨Nat.cast_nonneg _, by
      have : ArwDensity.occ (x c) ≤ R ^ d := by
        refine (Finset.card_le_univ _).trans_eq ?_
        rw [Fintype.card_coe, card_cube]
      simp only [hX]
      exact_mod_cast this⟩)
    (fun c _ => one c) (fun c _ c' _ hcc => by
      have := prod_expect w (fam.sum_one _) {c, c'} fun _ a => (ArwDensity.occ a : ℝ)
      simp only [Finset.prod_pair hcc] at this
      rw [sq]
      simpa [hp, hX, hM, meanCount] using this)
  rw [hcard] at cheb
  have hb : N * ((R : ℝ) ^ d) ^ 2 / (N * (R : ℝ) ^ d * η) ^ 2 = 1 / (N * η ^ 2) := by
    field_simp
  have ht : N * M - N * (R : ℝ) ^ d * η = N * (M - (R : ℝ) ^ d * η) := by ring
  rw [hb, ht] at cheb
  set a := N * (M - (R : ℝ) ^ d * η) with ha
  refine le_trans ?_ cheb
  have key := wired_copies geo dom hd hlam hR h
    (fun x => if a ≤ ∑ c, X c x then 1 else 0) (by
      intro x x' hx
      have : ∑ c, X c x ≤ ∑ c, X c x' := Finset.sum_le_sum fun c _ => by
        refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact le_antisymm (Bool.le_true _) (hv ▸ hx c v)
      dsimp only
      split_ifs with h1 h2
      exacts [le_rfl, absurd (h1.trans this) h2, zero_le_one, le_rfl])
  have split : ∀ {Ω : Type} [Fintype Ω] (q : Ω → ℝ) (Y : Ω → ℝ), ∑ x, q x = 1 →
      ∑ x ∈ Finset.univ.filter (fun x => Y x < a), q x
        = 1 - ∑ x, q x * if a ≤ Y x then 1 else 0 := by
    intro Ω _ q Y hq
    rw [eq_sub_iff_add_eq, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hq
    rcases lt_or_ge (Y x) a with h1 | h1
    · simp [h1, h1.not_ge]
    · simp [h1, h1.not_gt]
  have low := split (wired d lam (cube d n)) (fun y => ∑ c, X c (copyRes R n h y))
    (fam.sum_one _)
  have high := split p (fun x => ∑ c, X c x) hp1
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
    fun y _ _ => fam.nonneg _ _) (low.trans_le (le_trans (sub_le_sub_left key 1) high.ge))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  refine lt_of_le_of_lt ?_ hy
  simp only [hX]
  exact_mod_cast copies_le geo hd hR h y

private lemma l1_le {Ω : Type*} [Fintype Ω] (q X : Ω → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) (hX : ∀ x, 0 ≤ X x) (ρ e : ℝ) (_hρ : 0 ≤ ρ) (he : 0 ≤ e) :
    ∑ x, q x * |X x - ρ|
      ≤ (∑ x, q x * X x - ρ) + 2 * (e + ρ * ∑ x ∈ Finset.univ.filter (fun x => X x < ρ - e), q x) := by
  have h : ∀ x, q x * |X x - ρ|
      ≤ q x * X x - q x * ρ + (2 * e * q x + 2 * ρ * if X x < ρ - e then q x else 0) := by
    intro x
    have h0 := hq x
    have h1 := hX x
    rcases abs_cases (X x - ρ) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> split_ifs <;>
      nlinarith [mul_nonneg h0 he, mul_nonneg h0 _hρ, mul_nonneg h0 h1]
  refine (Finset.sum_le_sum fun x _ => h x).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_filter, hq1]
  ring

theorem CubeDensity_holds : Th.GridFacts → BlockProduct → CubeDensity := by
  intro geo block d lam hd hlam μ hμ
  have fam := family_wired (d := d) (lam := lam) (by omega) hlam
  set ρ := dens d μ with hρ
  have hρ0 : 0 ≤ ρ := measureReal_nonneg
  have mean : Tendsto (fun w => meanCount (wired d lam (cube d w)) / (w : ℝ) ^ d) atTop (𝓝 ρ) := by
    refine (mean_cube (wired d lam) fam μ hμ (by omega)).congr fun w => ?_
    rw [card_cube, Nat.cast_pow]
  refine Metric.tendsto_atTop.2 fun ε hε => eventually_atTop.1 ?_
  set e := ε / 8 with he
  have he0 : 0 < e := by positivity
  -- the side of the copies
  have shrink : Tendsto (fun k : ℕ => meanCount (wired d lam (cube d k)) / (k : ℝ) ^ d
      * ((k : ℝ) / (k + 1)) ^ d) atTop (𝓝 ρ) := by
    simpa using mean.mul ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow d)
  obtain ⟨k, hk, hk1⟩ := ((shrink.eventually_const_lt (show ρ - e / 4 < ρ by linarith)).and
    (eventually_ge_atTop 1)).exists
  set M := meanCount (wired d lam (cube d k)) with hM
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hlim : ρ - e < (1 / ((k : ℝ) + 1)) ^ d * (M - (k : ℝ) ^ d * (e / 4)) := by
    have h1 : M / (k : ℝ) ^ d * ((k : ℝ) / (k + 1)) ^ d = (1 / ((k : ℝ) + 1)) ^ d * M := by
      rw [div_pow, div_pow, one_pow]
      field_simp
    have h2 : (1 / ((k : ℝ) + 1)) ^ d * (k : ℝ) ^ d ≤ 1 := by
      rw [← mul_pow, one_div_mul_eq_div]
      exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ e / 4 by positivity)
    rw [h1] at hk
    have h4 : (0 : ℝ) ≤ e / 2 := by positivity
    linear_combination hk + h3 + h4
  have ratio : Tendsto (fun s : ℕ => ((s / (k + 1) : ℕ) : ℝ) / s) atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
    refine ((tendsto_nat_floor_mul_div_atTop (a := 1 / ((k : ℝ) + 1)) (by positivity)).comp
      tendsto_natCast_atTop_atTop).congr fun s => ?_
    rw [Function.comp_apply, one_div_mul_eq_div, ← Nat.cast_add_one, Nat.floor_div_eq_div]
  have many : Tendsto (fun s : ℕ => ((s / (k + 1) : ℕ) : ℝ) ^ d) atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp
      (tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop (by omega)))
  have rare : Tendsto (fun s : ℕ => ρ * (1 / (((s / (k + 1) : ℕ) : ℝ) ^ d * (e / 4) ^ 2)))
      atTop (𝓝 0) := by
    simpa only [one_div, mul_zero, Pi.inv_apply] using
      ((many.atTop_mul_const (show 0 < (e / 4) ^ 2 by positivity)).inv_tendsto_atTop).const_mul ρ
  filter_upwards [((ratio.pow d).mul_const (M - (k : ℝ) ^ d * (e / 4))).eventually_const_lt hlim,
    rare.eventually_lt_const he0, mean.eventually_lt_const (show ρ < ρ + e by linarith),
    eventually_ge_atTop (k + 1)] with s h1 h2 h3 hs
  have hm : 0 < s / (k + 1) := Nat.div_pos hs (by omega)
  have hs0 : (0 : ℝ) < (s : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (by omega)) d
  have low := low_count geo block.2 (η := e / 4) hd hlam hk1 (n := s) hm (by positivity)
  have few : ∑ y ∈ Finset.univ.filter (fun y : cube d s → Bool =>
      (ArwDensity.occ y : ℝ) / (s : ℝ) ^ d < ρ - e), wired d lam (cube d s) y
        ≤ 1 / (((s / (k + 1) : ℕ) : ℝ) ^ d * (e / 4) ^ 2) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
      fun y _ _ => fam.nonneg _ _) low
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [div_lt_iff₀ hs0] at hy
    refine hy.trans (lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 hs0) (le_of_eq ?_))
    rw [div_pow]
    field_simp
    ring
  have bound := l1_le (wired d lam (cube d s))
    (fun y => (ArwDensity.occ y : ℝ) / (s : ℝ) ^ d) (fam.nonneg _) (fam.sum_one _)
    (fun y => by positivity) ρ e hρ0 he0.le
  have hmean : ∑ y, wired d lam (cube d s) y * ((ArwDensity.occ y : ℝ) / (s : ℝ) ^ d)
      = meanCount (wired d lam (cube d s)) / (s : ℝ) ^ d := by
    simp only [meanCount, Finset.sum_div, mul_div_assoc]
  rw [hmean] at bound
  have hfew := mul_le_mul_of_nonneg_left few hρ0
  simp only [sum_bitReal]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun y _ =>
    mul_nonneg (fam.nonneg _ _) (abs_nonneg _))]
  linarith

end ArwIncompressibility
