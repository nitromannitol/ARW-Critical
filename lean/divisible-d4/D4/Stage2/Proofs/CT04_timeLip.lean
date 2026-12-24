/-
CT04: the time estimate (l.1759-1773 of the text).
-/
import D4.Stage2.MeanTime
import Sandpile.Support.Iterate
import Sandpile.Support.Stationary
import Sandpile.Support.TightD4Covariance
import Sandpile.External.HeatKernelBoundsProved

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The increment `w_j = u_{j+1} - u_j`. -/
private noncomputable def CT04_timeLip_w (σ : Sandpile.Site 4 → ℝ) (j : ℕ)
    (x : Sandpile.Site 4) : ℝ :=
  Sandpile.odometer σ (j + 1) x - Sandpile.odometer σ j x

/-- The weighted sum `N⁻⁴ Σ_y e^{-c|y|²/N²} (u_q - u_p)(y)` (l.1765-1766). -/
private noncomputable def CT04_timeLip_M (c t₀ N : ℝ) (σ : Sandpile.Site 4 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (N⁻¹ ^ 4) * ∑' y : Sandpile.Site 4,
    ENNReal.ofReal (Real.exp (-c * ‖toE y‖ ^ 2 / N ^ 2)) *
      ENNReal.ofReal (Sandpile.odometer σ ⌊t₀ / 2 * N ^ 2⌋₊ y -
        Sandpile.odometer σ ⌊t₀ / 4 * N ^ 2⌋₊ y)

private lemma CT04_timeLip_w_le (σ : Sandpile.Site 4 → ℝ) (r j : ℕ) (hr : r ≤ j)
    (x : Sandpile.Site 4) :
    0 ≤ CT04_timeLip_w σ j x ∧ CT04_timeLip_w σ j x ≤
      ∑' y : Sandpile.Site 4, Sandpile.heatKernel 4 (j - r) x y * CT04_timeLip_w σ r y := by

  have hnn : ∀ i y, 0 ≤ CT04_timeLip_w σ i y := fun i y =>
    sub_nonneg.2 (Sandpile.odometer_le_succ σ i y)
  have hstep : ∀ i y, CT04_timeLip_w σ (i + 1) y ≤ Sandpile.avg (CT04_timeLip_w σ i) y := by
    intro i y
    have e : Sandpile.avg (CT04_timeLip_w σ i) y =
        (σ y - 1 + Sandpile.nbrSum (Sandpile.odometer σ (i + 1)) y) / (2 * ((4 : ℕ) : ℝ)) -
          (σ y - 1 + Sandpile.nbrSum (Sandpile.odometer σ i) y) / (2 * ((4 : ℕ) : ℝ)) := by
      simp only [Sandpile.avg, LatticeProb.walkOp, LatticeProb.nbrSum, CT04_timeLip_w,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have hmono : (σ y - 1 + Sandpile.nbrSum (Sandpile.odometer σ i) y) / (2 * ((4 : ℕ) : ℝ)) ≤
        (σ y - 1 + Sandpile.nbrSum (Sandpile.odometer σ (i + 1)) y) /
          (2 * ((4 : ℕ) : ℝ)) := by
      have := hnn i
      have e0 : 0 ≤ Sandpile.avg (CT04_timeLip_w σ i) y := by
        unfold Sandpile.avg LatticeProb.walkOp LatticeProb.nbrSum
        exact div_nonneg (Finset.sum_nonneg fun k _ => add_nonneg (this _) (this _))
          (by positivity)
      linarith [e ▸ e0]
    rw [e]
    change max 0 _ - max 0 _ ≤ _
    rcases max_cases (0 : ℝ) ((σ y - 1 + Sandpile.nbrSum (Sandpile.odometer σ (i + 1)) y) /
        (2 * ((4 : ℕ) : ℝ))) with h1 | h1 <;>
      rcases max_cases (0 : ℝ) ((σ y - 1 + Sandpile.nbrSum (Sandpile.odometer σ i) y) /
        (2 * ((4 : ℕ) : ℝ))) with h2 | h2 <;>
      linarith [h1.1, h1.2, h2.1, h2.2]
  have havg : ∀ f g : Sandpile.Site 4 → ℝ, (∀ y, f y ≤ g y) →
      ∀ y, Sandpile.avg f y ≤ Sandpile.avg g y := by
    intro f g hfg y
    unfold Sandpile.avg LatticeProb.walkOp LatticeProb.nbrSum
    gcongr <;> exact hfg _
  have hit : ∀ k y, CT04_timeLip_w σ (r + k) y ≤ (Sandpile.avg^[k] (CT04_timeLip_w σ r)) y := by
    intro k
    induction k with
    | zero => intro y; exact le_rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply']
      exact (hstep (r + k) y).trans (havg _ _ ih y)
  refine ⟨hnn j x, ?_⟩
  have := hit (j - r) x
  rwa [Nat.add_sub_cancel' hr, Sandpile.avg_iterate] at this

private lemma CT04_timeLip_point (t₀ t₁ R : ℝ) (h0 : 0 < t₀) (h1 : t₀ ≤ t₁) (_hR : 0 ≤ R) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ N : ℝ in atTop, ∀ σ, ∀ j : ℕ,
      ⌊t₀ * N ^ 2⌋₊ ≤ j → j ≤ ⌊t₁ * N ^ 2⌋₊ → ∀ x : Sandpile.Site 4, ‖toE x‖ ≤ R * N →
        ENNReal.ofReal (N ^ 2 * CT04_timeLip_w σ j x) ≤
          ENNReal.ofReal C * CT04_timeLip_M c t₀ N σ := by

  obtain ⟨C0, c0, hC0, hc0, hker⟩ := (Sandpile.External.heatKernelBounds 4 (by norm_num)).1
  have ht1 : 0 < t₁ := h0.trans_le h1
  set A : ℝ := C0 * (16 / t₀ ^ 2) * Real.exp (c0 * R ^ 2 / t₁) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨8 / t₀ * A, c0 / (2 * t₁), by positivity, by positivity, ?_⟩
  have hbig : ∀ᶠ N : ℝ in atTop, 8 ≤ t₀ * N ^ 2 :=
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop h0).eventually_ge_atTop 8
  filter_upwards [hbig, eventually_gt_atTop (0 : ℝ)] with N h8 hN σ j hj0 hj1 x hx
  have hN2 : (0 : ℝ) < N ^ 2 := pow_pos hN 2
  set p : ℕ := ⌊t₀ / 4 * N ^ 2⌋₊ with hp
  set q : ℕ := ⌊t₀ / 2 * N ^ 2⌋₊ with hq
  have hpN : (p : ℝ) ≤ t₀ / 4 * N ^ 2 := Nat.floor_le (by positivity)
  have hqN : (q : ℝ) ≤ t₀ / 2 * N ^ 2 := Nat.floor_le (by positivity)
  have hqN' : t₀ / 2 * N ^ 2 < q + 1 := Nat.lt_floor_add_one _
  have hj0' : t₀ * N ^ 2 < j + 1 := by
    have h2 : t₀ * N ^ 2 < ⌊t₀ * N ^ 2⌋₊ + 1 := Nat.lt_floor_add_one _
    have h3 : (⌊t₀ * N ^ 2⌋₊ : ℝ) ≤ j := by exact_mod_cast hj0
    linarith
  have hj1' : (j : ℝ) ≤ t₁ * N ^ 2 :=
    le_trans (by exact_mod_cast hj1) (Nat.floor_le (by positivity))
  have hpq : p ≤ q := Nat.floor_le_floor (by nlinarith)
  have hqp : t₀ / 8 * N ^ 2 ≤ (q : ℝ) - p := by nlinarith
  set e : Sandpile.Site 4 → ℝ :=
    fun y => Real.exp (-(c0 / (2 * t₁)) * ‖toE y‖ ^ 2 / N ^ 2) with he
  have hkr : ∀ r ∈ Finset.Ico p q, r ≤ j ∧ ∀ y,
      Sandpile.heatKernel 4 (j - r) x y ≤ A * N⁻¹ ^ 4 * e y := by
    intro r hr
    have hrq : r < q := (Finset.mem_Ico.1 hr).2
    have hrq' : (r : ℝ) + 1 ≤ q := by exact_mod_cast hrq
    have hrj : (r : ℝ) ≤ j := by nlinarith
    have hrj' : r ≤ j := by exact_mod_cast hrj
    refine ⟨hrj', fun y => ?_⟩
    have hn : t₀ / 4 * N ^ 2 ≤ ((j - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hrj']; nlinarith
    have hn' : ((j - r : ℕ) : ℝ) ≤ t₁ * N ^ 2 := by
      rw [Nat.cast_sub hrj']
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      linarith
    have hnpos : (0 : ℝ) < ((j - r : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hn
    have hn1 : 1 ≤ j - r := by exact_mod_cast hnpos
    refine (hker (j - r) hn1 x y).trans ?_
    have hpow : (((j - r : ℕ) : ℝ)) ^ (-((4 : ℕ) : ℝ) / 2) ≤ 16 / t₀ ^ 2 * N⁻¹ ^ 4 := by
      have e2 : -((4 : ℕ) : ℝ) / 2 = -((2 : ℕ) : ℝ) := by norm_num
      rw [e2, Real.rpow_neg hnpos.le, Real.rpow_natCast]
      have e3 : 16 / t₀ ^ 2 * N⁻¹ ^ 4 = ((t₀ / 4 * N ^ 2) ^ 2)⁻¹ := by
        field_simp
        ring
      rw [e3]
      gcongr
    have hdist : Sandpile.External.latticeDist x y = ‖toE x - toE y‖ := by
      rw [EuclideanSpace.norm_eq]
      unfold Sandpile.External.latticeDist
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [toE, sq_abs]
    have hexp : Real.exp (-c0 * Sandpile.External.latticeDist x y ^ 2 / ((j - r : ℕ) : ℝ)) ≤
        Real.exp (c0 * R ^ 2 / t₁) * e y := by
      rw [he, ← Real.exp_add, Real.exp_le_exp, hdist]
      have hy : ‖toE y‖ ≤ ‖toE x - toE y‖ + ‖toE x‖ := by
        have := norm_sub_le (toE x) (toE x - toE y)
        rw [sub_sub_cancel] at this
        linarith
      have hsq : ‖toE y‖ ^ 2 / 2 - (R * N) ^ 2 ≤ ‖toE x - toE y‖ ^ 2 := by
        have h2 : ‖toE y‖ ≤ ‖toE x - toE y‖ + R * N := by linarith
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        nlinarith [sq_nonneg (‖toE x - toE y‖ - R * N)]
      have h4 : -c0 * ‖toE x - toE y‖ ^ 2 / ((j - r : ℕ) : ℝ) ≤
          -c0 * ‖toE x - toE y‖ ^ 2 / (t₁ * N ^ 2) := by
        rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) hnpos hn'
      refine h4.trans ?_
      have e4 : c0 * R ^ 2 / t₁ + -(c0 / (2 * t₁)) * ‖toE y‖ ^ 2 / N ^ 2 =
          -c0 * (‖toE y‖ ^ 2 / 2 - (R * N) ^ 2) / (t₁ * N ^ 2) := by
        field_simp
        ring
      rw [e4]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonpos_left hsq (by linarith)) (by positivity)
    calc C0 * ((j - r : ℕ) : ℝ) ^ (-((4 : ℕ) : ℝ) / 2) *
          Real.exp (-c0 * Sandpile.External.latticeDist x y ^ 2 / ((j - r : ℕ) : ℝ))
        ≤ C0 * (16 / t₀ ^ 2 * N⁻¹ ^ 4) * (Real.exp (c0 * R ^ 2 / t₁) * e y) := by
          gcongr
      _ = A * N⁻¹ ^ 4 * e y := by rw [hA]; ring
  set S : ℝ≥0∞ := ∑' y : Sandpile.Site 4, ENNReal.ofReal (e y) *
    ENNReal.ofReal (Sandpile.odometer σ q y - Sandpile.odometer σ p y) with hS
  have hone : ∀ r ∈ Finset.Ico p q, ENNReal.ofReal (CT04_timeLip_w σ j x) ≤
      ENNReal.ofReal (A * N⁻¹ ^ 4) * ∑' y : Sandpile.Site 4,
        ENNReal.ofReal (e y) * ENNReal.ofReal (CT04_timeLip_w σ r y) := by
    intro r hr
    obtain ⟨hrj, hk⟩ := hkr r hr
    have hw := (CT04_timeLip_w_le σ r j hrj x).2
    have hnn : ∀ y, 0 ≤ Sandpile.heatKernel 4 (j - r) x y * CT04_timeLip_w σ r y := fun y =>
      mul_nonneg (Sandpile.heatKernel_nonneg _ _ _) (CT04_timeLip_w_le σ r r le_rfl y).1
    refine (ENNReal.ofReal_le_ofReal hw).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg hnn (Sandpile.summable_heatKernel_mul _ _ _),
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun y => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ A * N⁻¹ ^ 4),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ A * N⁻¹ ^ 4 * e y)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hk y) (CT04_timeLip_w_le σ r r le_rfl y).1)
  have htel : ∀ y, ∑ r ∈ Finset.Ico p q, ENNReal.ofReal (CT04_timeLip_w σ r y) =
      ENNReal.ofReal (Sandpile.odometer σ q y - Sandpile.odometer σ p y) := by
    intro y
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => (CT04_timeLip_w_le σ r r le_rfl y).1]
    congr 1
    exact Finset.sum_Ico_sub (fun r => Sandpile.odometer σ r y) hpq
  have hsum : ((q - p : ℕ) : ℝ≥0∞) * ENNReal.ofReal (CT04_timeLip_w σ j x) ≤
      ENNReal.ofReal (A * N⁻¹ ^ 4) * S := by
    have h2 := Finset.sum_le_sum hone
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum,
      ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable] at h2
    refine h2.trans (le_of_eq ?_)
    rw [hS]
    congr 1
    refine tsum_congr fun y => ?_
    rw [← Finset.mul_sum, htel]
  have hreal : N ^ 2 * CT04_timeLip_w σ j x ≤
      8 / t₀ * (((q - p : ℕ) : ℝ) * CT04_timeLip_w σ j x) := by
    have hw0 := (CT04_timeLip_w_le σ j j le_rfl x).1
    have h2 : N ^ 2 ≤ 8 / t₀ * ((q - p : ℕ) : ℝ) := by
      rw [Nat.cast_sub hpq, div_mul_eq_mul_div, le_div_iff₀ h0]
      linarith
    calc N ^ 2 * CT04_timeLip_w σ j x
        ≤ 8 / t₀ * ((q - p : ℕ) : ℝ) * CT04_timeLip_w σ j x :=
          mul_le_mul_of_nonneg_right h2 hw0
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8 / t₀),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (mul_le_mul_right hsum _).trans_eq ?_
  unfold CT04_timeLip_M
  rw [ENNReal.ofReal_mul hA0, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8 / t₀)]
  simp only [hS, he, hp, hq]
  ring

/-- The one-dimensional Gaussian sum, uniformly in the scale. -/
private lemma CT04_timeLip_line (c N : ℝ) (hc : 0 < c) (hN : 1 ≤ N) (u : Finset ℤ) :
    ∑ k ∈ u, Real.exp (-c * (k : ℝ) ^ 2 / N ^ 2) ≤
      Real.exp (1 / 4) * 2 * (1 + (Real.sqrt c)⁻¹) * N := by
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN
  set b : ℝ := Real.sqrt c / N with hb
  have hb0 : 0 < b := div_pos (Real.sqrt_pos.2 hc) hN0
  set r : ℝ := Real.exp (-b) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hb0)
  have hterm : ∀ k : ℤ, Real.exp (-c * (k : ℝ) ^ 2 / N ^ 2) ≤
      Real.exp (1 / 4) * r ^ k.natAbs := by
    intro k
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_natAbs, Int.cast_abs]
    have e : -c * (k : ℝ) ^ 2 / N ^ 2 = -(b * |(k : ℝ)|) ^ 2 := by
      rw [mul_pow, sq_abs, hb, div_pow, Real.sq_sqrt hc.le]
      ring
    rw [e]
    nlinarith [sq_nonneg (b * |(k : ℝ)| - 1 / 2)]
  have hfib : ∑ k ∈ u, r ^ k.natAbs ≤ 2 * ∑ n ∈ u.image Int.natAbs, r ^ n := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Int.natAbs) (t := u.image Int.natAbs)
      fun k hk => Finset.mem_image_of_mem _ hk, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => r ^ n)
      (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
    have hsub : u.filter (fun k => k.natAbs = n) ⊆ {(n : ℤ), -(n : ℤ)} := fun k hk => by
      have := (Finset.mem_filter.1 hk).2
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
  have hgeo : ∑ n ∈ u.image Int.natAbs, r ^ n ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun n _ => pow_nonneg hr0 n
  have hinv : (1 - r)⁻¹ ≤ (1 + (Real.sqrt c)⁻¹) * N := by
    have h1 : r ≤ (1 + b)⁻¹ := by
      rw [hr, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp b])
    have h2 : b / (1 + b) ≤ 1 - r := by
      have e : b / (1 + b) = 1 - (1 + b)⁻¹ := by
        field_simp
        ring
      rw [e]
      linarith
    refine (inv_anti₀ (div_pos hb0 (by positivity)) h2).trans ?_
    have e : (b / (1 + b))⁻¹ = 1 + (Real.sqrt c)⁻¹ * N := by
      have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
      rw [hb]
      field_simp
      ring
    rw [e]
    linarith
  calc ∑ k ∈ u, Real.exp (-c * (k : ℝ) ^ 2 / N ^ 2)
      ≤ ∑ k ∈ u, Real.exp (1 / 4) * r ^ k.natAbs := Finset.sum_le_sum fun k _ => hterm k
    _ = Real.exp (1 / 4) * ∑ k ∈ u, r ^ k.natAbs := by rw [Finset.mul_sum]
    _ ≤ Real.exp (1 / 4) * (2 * ((1 + (Real.sqrt c)⁻¹) * N)) := by
        refine mul_le_mul_of_nonneg_left (hfib.trans ?_) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (hgeo.trans hinv) zero_le_two
    _ = _ := by ring

/-- The four-dimensional Gaussian lattice sum is of order `N⁴`. -/
private lemma CT04_timeLip_gauss (c : ℝ) (hc : 0 < c) : ∃ G : ℝ, 0 ≤ G ∧ ∀ N : ℝ, 1 ≤ N →
    ∑' y : Sandpile.Site 4, ENNReal.ofReal (N⁻¹ ^ 4) *
      ENNReal.ofReal (Real.exp (-c * ‖toE y‖ ^ 2 / N ^ 2)) ≤ ENNReal.ofReal G := by
  set A : ℝ := Real.exp (1 / 4) * 2 * (1 + (Real.sqrt c)⁻¹) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A ^ 4, pow_nonneg hA0 _, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN
  refine ENNReal.summable.tsum_le_of_sum_le fun u => ?_
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set v : Fin 4 → Finset ℤ := fun i => u.image fun y => y i with hv
  have hsub : u ⊆ Fintype.piFinset v := fun y hy =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem (fun z => z i) hy
  have hprod : ∀ y : Sandpile.Site 4, Real.exp (-c * ‖toE y‖ ^ 2 / N ^ 2) =
      ∏ i : Fin 4, Real.exp (-c * (y i : ℝ) ^ 2 / N ^ 2) := by
    intro y
    rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [toE, sq_abs]
  have h2 : ∑ y ∈ u, Real.exp (-c * ‖toE y‖ ^ 2 / N ^ 2) ≤ (A * N) ^ 4 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ => (Real.exp_pos _).le).trans ?_
    rw [Finset.sum_congr rfl fun y _ => hprod y,
      ← Finset.prod_univ_sum v fun _ k => Real.exp (-c * (k : ℝ) ^ 2 / N ^ 2)]
    refine (Finset.prod_le_prod₀ (g := fun _ => A * N)
      (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (fun i _ => CT04_timeLip_line c N hc hN (v i))).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  rw [mul_pow, inv_pow]
  field_simp

private lemma CT04_timeLip_moment (h1 : S01_admissible) (h9 : S09_latticeInput)
    (h3 : L03_moments) (h6 : CT06_sceneryLaw) (ν t₀ c : ℝ) (hν : 0 < ν) (h0 : 0 < t₀) (hc : 0 < c) :
    (∀ N, Measurable (CT04_timeLip_M c t₀ N)) ∧
      ∃ B : ℝ≥0, ∀ᶠ N : ℝ in atTop,
        ∫⁻ σ, CT04_timeLip_M c t₀ N σ ^ 2 ∂massesLaw ν ≤ B := by

  have hMm : ∀ N, Measurable (CT04_timeLip_M c t₀ N) := fun N =>
    (Measurable.tsum fun y => ((Sandpile.measurable_odometer _ y).sub
      (Sandpile.measurable_odometer _ y)).ennreal_ofReal.const_mul _).const_mul _
  refine ⟨hMm, ?_⟩
  obtain ⟨χ, hχ⟩ := h1
  obtain ⟨C2, hC2⟩ := h3 χ hχ (t₀ / 2) 1 (by positivity) one_pos
  obtain ⟨C4, hC4⟩ := h3 χ hχ (t₀ / 4) 1 (by positivity) one_pos
  obtain ⟨G, hG0, hG⟩ := CT04_timeLip_gauss c hc
  set r : ℝ := ν / nuStar with hr
  set B0 : ℝ≥0∞ := ENNReal.ofReal (2 * r ^ 2) * (ENNReal.ofReal C2 + ENNReal.ofReal C4) with hB0
  have hB0top : B0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
  set Btop : ℝ≥0∞ := ENNReal.ofReal G ^ 2 * (2 * B0) with hBtop
  have hBt : Btop ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hB0top)
  refine ⟨Btop.toNNReal, ?_⟩
  filter_upwards [hC2, hC4, eventually_ge_atTop (1 : ℝ)] with N h2 h4 hN
  rw [ENNReal.coe_toNNReal hBt]
  obtain ⟨Ω, mΩ, P, hP, h, Fl, hin⟩ := h9 χ hχ N hN
  set p : ℕ := ⌊t₀ / 4 * N ^ 2⌋₊ with hp
  set q : ℕ := ⌊t₀ / 2 * N ^ 2⌋₊ with hq
  set X : Sandpile.Site 4 → (Sandpile.Site 4 → ℝ) → ℝ≥0∞ := fun y σ =>
    ENNReal.ofReal (Sandpile.odometer σ q y - Sandpile.odometer σ p y) with hX
  have hXm : ∀ y, Measurable (X y) := fun y =>
    ((Sandpile.measurable_odometer _ y).sub (Sandpile.measurable_odometer _ y)).ennreal_ofReal
  have h0 : ∫⁻ σ, X 0 σ ^ 2 ∂massesLaw ν ≤ B0 := by
    have hx0 : ‖toE (0 : Sandpile.Site 4)‖ ≤ 1 * N := by
      have : toE (0 : Sandpile.Site 4) = 0 := by
        ext i; simp [toE]
      rw [this, norm_zero]; linarith
    obtain ⟨m2, i2⟩ := h2.1 Ω P h Fl hin 0 hx0
    obtain ⟨m4, i4⟩ := h4.1 Ω P h Fl hin 0 hx0
    have hid := h6 χ hχ N hN Ω P h Fl hin ν hν p q
    have hφ : Measurable fun z : (Sandpile.Site 4 → ℝ) × (Sandpile.Site 4 → ℝ) =>
        ENNReal.ofReal (z.2 0 - z.1 0) ^ 2 :=
      (((measurable_pi_apply 0).comp measurable_snd).sub
        ((measurable_pi_apply 0).comp measurable_fst)).ennreal_ofReal.pow_const 2
    have htr := (hid.comp hφ).lintegral_eq
    simp only [Function.comp_def] at htr
    change ∫⁻ σ, ENNReal.ofReal (Sandpile.odometer σ q 0 - Sandpile.odometer σ p 0) ^ 2
      ∂massesLaw ν ≤ B0
    rw [htr]
    set a : Ω → ℝ := fun ω => Sval (YN χ N h Fl ω) q 0 - mlat (Vsc χ N) with ha
    set b : Ω → ℝ := fun ω => Sval (YN χ N h Fl ω) p 0 - mlat (Vsc χ N) with hb
    have hsq : ∀ x : ℝ, ENNReal.ofReal x ^ 2 ≤ ENNReal.ofReal (x ^ 2) := fun x => by
      rcases le_total 0 x with hx | hx
      · rw [ENNReal.ofReal_pow hx]
      · rw [ENNReal.ofReal_of_nonpos hx]; simp
    have hpt : ∀ ω, ENNReal.ofReal (r * (Sval (YN χ N h Fl ω) q 0 - YN χ N h Fl ω 0) -
        r * (Sval (YN χ N h Fl ω) p 0 - YN χ N h Fl ω 0)) ^ 2 ≤
        ENNReal.ofReal (2 * r ^ 2) * (ENNReal.ofReal (a ω ^ 2) + ENNReal.ofReal (b ω ^ 2)) := by
      intro ω
      refine (hsq _).trans ?_
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : r * (Sval (YN χ N h Fl ω) q 0 - YN χ N h Fl ω 0) -
          r * (Sval (YN χ N h Fl ω) p 0 - YN χ N h Fl ω 0) = r * (a ω - b ω) := by
        rw [ha, hb]; ring
      rw [e, mul_pow]
      have : (a ω - b ω) ^ 2 ≤ 2 * (a ω ^ 2 + b ω ^ 2) := by
        nlinarith [sq_nonneg (a ω + b ω)]
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg r)]
    refine (lintegral_mono hpt).trans ?_
    have hae : AEMeasurable (fun ω => ENNReal.ofReal (a ω ^ 2)) P :=
      (m2.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hae,
      ← ofReal_integral_eq_lintegral_ofReal m2.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal m4.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    exact mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal i2)
      (ENNReal.ofReal_le_ofReal i4)) _
  have hy : ∀ y, ∫⁻ σ, X y σ ^ 2 ∂massesLaw ν ≤ B0 := by
    intro y
    refine le_trans (le_of_eq ?_) h0
    have : IsProbabilityMeasure ((gaussianReal 0 (ν ^ 2).toNNReal).map
        fun z => 1 + 2 * ((4 : ℕ) : ℝ) * z) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    have hmap : (massesLaw ν).map (Sandpile.shiftField y) = massesLaw ν :=
      Sandpile.massLaw_map_shiftField 4 _ y
    have hsm : Measurable (Sandpile.shiftField (d := 4) y) :=
      Measurable.of_eval fun z => measurable_pi_apply _
    conv_rhs => rw [← hmap]
    rw [lintegral_map ((hXm 0).pow_const 2) hsm]
    refine lintegral_congr fun σ => ?_
    simp only [hX, Sandpile.odometer_shiftField, zero_add]
  set w : Sandpile.Site 4 → ℝ≥0∞ := fun y => ENNReal.ofReal (N⁻¹ ^ 4) *
    ENNReal.ofReal (Real.exp (-c * ‖toE y‖ ^ 2 / N ^ 2)) with hw
  have hMeq : ∀ σ, CT04_timeLip_M c t₀ N σ ^ 2 =
      ∑' y, ∑' z, w y * w z * (X y σ * X z σ) := by
    intro σ
    have e : CT04_timeLip_M c t₀ N σ = ∑' y, w y * X y σ := by
      unfold CT04_timeLip_M
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => (mul_assoc _ _ _).symm
    rw [e, sq, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by ring
  have hprod : ∀ y z, ∫⁻ σ, X y σ * X z σ ∂massesLaw ν ≤ 2 * B0 := by
    intro y z
    have h2' : ∀ a b : ℝ≥0∞, a * b ≤ a ^ 2 + b ^ 2 := fun a b => by
      rcases le_total a b with hab | hab
      · exact (mul_le_mul_left hab b).trans (by rw [← sq]; exact le_add_self)
      · exact (mul_le_mul_right hab a).trans (by rw [← sq]; exact le_self_add)
    refine (lintegral_mono fun σ => h2' _ _).trans ?_
    rw [lintegral_add_left ((hXm y).pow_const 2), two_mul]
    exact add_le_add (hy y) (hy z)
  calc ∫⁻ σ, CT04_timeLip_M c t₀ N σ ^ 2 ∂massesLaw ν
      = ∑' y, ∑' z, w y * w z * ∫⁻ σ, X y σ * X z σ ∂massesLaw ν := by
        simp only [hMeq]
        have hm : ∀ y z, Measurable fun σ => w y * w z * (X y σ * X z σ) := fun y z =>
          ((hXm y).mul (hXm z)).const_mul _
        refine (lintegral_tsum fun y => (Measurable.tsum (hm y)).aemeasurable).trans ?_
        refine tsum_congr fun y => ?_
        refine (lintegral_tsum fun z => (hm y z).aemeasurable).trans ?_
        exact tsum_congr fun z => lintegral_const_mul _ ((hXm y).mul (hXm z))
    _ ≤ ∑' y, ∑' z, w y * w z * (2 * B0) :=
        ENNReal.tsum_le_tsum fun y => ENNReal.tsum_le_tsum fun z =>
          mul_le_mul_right (hprod y z) _
    _ = (∑' y, w y) ^ 2 * (2 * B0) := by
        rw [sq, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun y => ?_
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ ≤ Btop := mul_le_mul_left (pow_le_pow_left' (hG N hN) 2) _

/-- The mean increment is bounded by the same estimate. -/
private lemma CT04_timeLip_mean (ν C c t₀ N : ℝ) (B : ℝ≥0) (j : ℕ) (hC : 0 ≤ C)
    (_hM : Measurable (CT04_timeLip_M c t₀ N))
    (hB : ∫⁻ σ, CT04_timeLip_M c t₀ N σ ^ 2 ∂massesLaw ν ≤ B)
    (hp : ∀ σ, ENNReal.ofReal (N ^ 2 * CT04_timeLip_w σ j 0) ≤
      ENNReal.ofReal C * CT04_timeLip_M c t₀ N σ) :
    0 ≤ N ^ 2 * (Sandpile.meanOdometer (massesLaw ν) (j + 1) -
        Sandpile.meanOdometer (massesLaw ν) j) ∧
      N ^ 2 * (Sandpile.meanOdometer (massesLaw ν) (j + 1) -
        Sandpile.meanOdometer (massesLaw ν) j) ≤ C * (1 + B) := by

  have hpos : Integrable (fun z : ℝ => max z 0) (gaussianReal 0 (ν ^ 2).toNNReal) :=
    (IsGaussian.integrable_id (μ := gaussianReal 0 (ν ^ 2).toNNReal)).pos_part
  have hint : ∀ t, Integrable (fun σ => Sandpile.odometer σ t (0 : Sandpile.Site 4))
      (massesLaw ν) := fun t =>
    Sandpile.Support.integrable_odometer _ hpos (by norm_num) t 0
  have hwi : Integrable (fun σ => N ^ 2 * CT04_timeLip_w σ j 0) (massesLaw ν) :=
    ((hint (j + 1)).sub (hint j)).const_mul _
  have hw0 : ∀ σ, 0 ≤ N ^ 2 * CT04_timeLip_w σ j 0 := fun σ =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Sandpile.odometer_le_succ σ j 0))
  have e : N ^ 2 * (Sandpile.meanOdometer (massesLaw ν) (j + 1) -
      Sandpile.meanOdometer (massesLaw ν) j) =
      ∫ σ, N ^ 2 * CT04_timeLip_w σ j 0 ∂massesLaw ν := by
    rw [integral_const_mul]
    unfold CT04_timeLip_w Sandpile.meanOdometer
    rw [integral_sub (hint _) (hint _)]
  rw [e]
  refine ⟨integral_nonneg hw0, ?_⟩
  have h1 : ∀ a : ℝ≥0∞, a ≤ 1 + a ^ 2 := fun a => by
    rcases le_total a 1 with h | h
    · exact h.trans le_self_add
    · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
  have h2 : ENNReal.ofReal (∫ σ, N ^ 2 * CT04_timeLip_w σ j 0 ∂massesLaw ν) ≤
      ENNReal.ofReal (C * (1 + B)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ hw0), ENNReal.ofReal_mul hC]
    refine (lintegral_mono hp).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    have hP : IsProbabilityMeasure (massesLaw ν) := by
      unfold massesLaw; infer_instance
    refine (lintegral_mono fun σ => h1 _).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_add zero_le_one B.coe_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_coe_nnreal]
    exact add_le_add_right hB _
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (by positivity))).1 h2

private lemma CT04_timeLip_dual {s : ℝ} (hs : 0 ≤ s) {U : Set E4} (hU : IsDomain U) (N K : ℝ)
    (hK : 0 ≤ K) (f g : Sandpile.Site 4 → ℝ)
    (h : ∀ z ∈ U, |embed N f z - embed N g z| ≤ K) :
    ‖latticeDomainDual hs hU.2.1 hU.1.measurableSet N f -
      latticeDomainDual hs hU.2.1 hU.1.measurableSet N g‖ ≤
        Real.sqrt (volume U).toReal * K := by

  have hf := memLp_embed_restrict hU.2.1 hU.1.measurableSet N f
  have hg := memLp_embed_restrict hU.2.1 hU.1.measurableSet N g
  have : IsFiniteMeasure ((volume : Measure E4).restrict U) :=
    isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  set F := hf.toLp (embed N f) with hF
  set G := hg.toLp (embed N g) with hG
  have hFG : ‖F - G‖ ≤ Real.sqrt (volume U).toReal * K := by
    have h2 : ∀ᵐ z ∂(volume : Measure E4).restrict U, ‖(F - G : Lp ℝ 2 _) z‖ ≤ K := by
      filter_upwards [Lp.coeFn_sub F G, hf.coeFn_toLp, hg.coeFn_toLp,
        ae_restrict_mem hU.1.measurableSet] with z e1 e2 e3 hz
      rw [e1, Pi.sub_apply, hF, hG, e2, e3, Real.norm_eq_abs]
      exact h z hz
    refine (Lp.norm_le_of_ae_bound hK h2).trans_eq ?_
    rw [Real.sqrt_eq_rpow]
    norm_num [measureUnivNNReal, Measure.restrict_apply_univ, ENNReal.coe_toNNReal_eq_toReal]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_
  set w := domainL2 hs U ((domainSobolevZero hs U).subtypeL φ) with hw
  have hwn : ‖w‖ ≤ ‖φ‖ := norm_domainL2_le hs U _
  have e : (latticeDomainDual hs hU.2.1 hU.1.measurableSet N f -
      latticeDomainDual hs hU.2.1 hU.1.measurableSet N g) φ = inner ℝ (F - G) w := by
    change (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict U) 2 2 F w -
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict U) 2 2 G w = _
    rw [← sub_apply, ← map_sub,
      ContinuousLinearMap.lpPairing_eq_integral, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [mul_comm]
  rw [e]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul hFG hwn (norm_nonneg _) (by positivity))

private lemma CT04_timeLip_interp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℕ → E) (L : ℝ) (j₀ j₁ : ℕ) (h : ∀ j, j₀ ≤ j → j ≤ j₁ → ‖v (j + 1) - v j‖ ≤ L)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha0 : j₀ ≤ ⌊a⌋₊) (ha1 : ⌊a⌋₊ ≤ j₁)
    (hb0 : j₀ ≤ ⌊b⌋₊) (hb1 : ⌊b⌋₊ ≤ j₁) :
    ‖((1 - (a - ⌊a⌋₊)) • v ⌊a⌋₊ + (a - ⌊a⌋₊) • v (⌊a⌋₊ + 1)) -
      ((1 - (b - ⌊b⌋₊)) • v ⌊b⌋₊ + (b - ⌊b⌋₊) • v (⌊b⌋₊ + 1))‖ ≤ L * |a - b| := by

  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → j₀ ≤ ⌊a⌋₊ → ⌊b⌋₊ ≤ j₁ →
      ‖((1 - (b - ⌊b⌋₊)) • v ⌊b⌋₊ + (b - ⌊b⌋₊) • v (⌊b⌋₊ + 1)) -
        ((1 - (a - ⌊a⌋₊)) • v ⌊a⌋₊ + (a - ⌊a⌋₊) • v (⌊a⌋₊ + 1))‖ ≤ L * (b - a) := by
    intro a b ha hab ha0 hb1
    have e : ∀ (t : ℝ) (n : ℕ), (1 - (t - n)) • v n + (t - n) • v (n + 1) =
        v n + (t - n) • (v (n + 1) - v n) := fun t n => by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [e, e]
    have hmn : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
    have ham : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
    have hbn : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (ha.trans hab)
    have ham' : a < ⌊a⌋₊ + 1 := Nat.lt_floor_add_one a
    set m := ⌊a⌋₊
    set n := ⌊b⌋₊
    have hd : ∀ k, m ≤ k → k ≤ n → ‖v (k + 1) - v k‖ ≤ L := fun k h1 h2 =>
      h k (ha0.trans h1) (h2.trans hb1)
    have hsm : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → m ≤ k → k ≤ n →
        ‖c • (v (k + 1) - v k)‖ ≤ L * c := fun c k hc h1 h2 => by
      rw [norm_smul, Real.norm_of_nonneg hc, mul_comm]
      exact mul_le_mul_of_nonneg_right (hd k h1 h2) hc
    rcases eq_or_lt_of_le hmn with heq | hlt
    · rw [← heq]
      have e2 : v m + (b - m) • (v (m + 1) - v m) - (v m + (a - m) • (v (m + 1) - v m)) =
          (b - a) • (v (m + 1) - v m) := by
        rw [add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right]
      rw [e2]
      exact hsm _ m (sub_nonneg.2 hab) le_rfl hmn
    · have e2 : v n + (b - n) • (v (n + 1) - v n) - (v m + (a - m) • (v (m + 1) - v m)) =
          (b - n) • (v (n + 1) - v n) + (v n - v (m + 1)) +
            (m + 1 - a) • (v (m + 1) - v m) := by
        have e3 : (m + 1 - a : ℝ) = 1 - (a - m) := by ring
        rw [e3, sub_smul (1 : ℝ), one_smul]
        abel
      have hmid : ‖v n - v (m + 1)‖ ≤ L * ((n : ℝ) - (m + 1)) := by
        have h2 := dist_le_Ico_sum_of_dist_le (f := v) (d := fun _ => L)
          (Nat.succ_le_of_lt hlt) (fun {k} h1 h2 => by
            rw [dist_comm, dist_eq_norm]
            exact hd k (by omega) h2.le)
        rw [dist_comm, dist_eq_norm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          Nat.cast_sub (Nat.succ_le_of_lt hlt), mul_comm] at h2
        exact_mod_cast h2
      rw [e2]
      refine (norm_add₃_le).trans ?_
      have h3 := hsm (b - n) n (sub_nonneg.2 hbn) hmn le_rfl
      have h4 := hsm (m + 1 - a) m (by linarith) le_rfl hmn
      linarith
  rcases le_total a b with hab | hab
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
    exact key a b ha hab ha0 hb1
  · rw [abs_of_nonneg (sub_nonneg.2 hab)]
    exact key b a hb hab hb0 ha1

theorem CT04_timeLip_holds (h1' : S01_admissible) : CT04_timeLip := by
  intro h9 _ h3 h6 ν hν s hs U hU t₀ t₁ h0 h01
  obtain ⟨R₀, hR₀⟩ := hU.1.2.1.exists_norm_le
  set R : ℝ := |R₀| + 2 with hRdef
  obtain ⟨C, c, hC, hc, hpt⟩ := CT04_timeLip_point t₀ t₁ R h0 h01 (by positivity)
  obtain ⟨hMm, B, hB⟩ := CT04_timeLip_moment h1' h9 h3 h6 ν t₀ c hν h0 hc
  set V : ℝ := Real.sqrt (volume U).toReal with hV
  set K : ℝ := V * C + 1 with hK
  set K' : ℝ≥0∞ := ENNReal.ofReal (1 + B) with hK'
  have hVn : 0 ≤ V := Real.sqrt_nonneg _
  have hKpos : 0 < K := by positivity
  set Lip : ℝ → (Sandpile.Site 4 → ℝ) → ℝ≥0∞ := fun N σ =>
    ENNReal.ofReal K * (CT04_timeLip_M c t₀ N σ + K') with hLip
  refine ⟨(ENNReal.ofReal K ^ 2 * (2 * (B + K' ^ 2))).toNNReal, Lip,
    fun N => ((hMm N).add_const _).const_mul _, ?_⟩
  filter_upwards [hpt, hB, eventually_ge_atTop (1 : ℝ)] with N hptN hBN hN1
  constructor
  · rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2
        ⟨ENNReal.coe_ne_top, ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩)))]
    have hsq : ∀ a b : ℝ≥0∞, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
      have := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
      norm_num at this
      exact_mod_cast this
    have hP : ∫⁻ _ : Sandpile.Site 4 → ℝ, K' ^ 2 ∂massesLaw ν = K' ^ 2 := by simp
    calc ∫⁻ σ, Lip N σ ^ 2 ∂massesLaw ν
        ≤ ∫⁻ σ, ENNReal.ofReal K ^ 2 *
            (2 * (CT04_timeLip_M c t₀ N σ ^ 2 + K' ^ 2)) ∂massesLaw ν := by
          refine lintegral_mono fun σ => ?_
          simp only [hLip, mul_pow]
          gcongr
          exact hsq _ _
      _ = ENNReal.ofReal K ^ 2 *
            (2 * (∫⁻ σ, CT04_timeLip_M c t₀ N σ ^ 2 ∂massesLaw ν + K' ^ 2)) := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_add_right _ measurable_const, hP]
      _ ≤ _ := by gcongr
  · intro σ T hT T' hT'
    have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN1
    have hN2 : (0 : ℝ) < N ^ 2 := pow_pos hN0 2
    set L : ℝ := (K * ((CT04_timeLip_M c t₀ N σ).toReal + (1 + B))) / N ^ 2 with hL
    by_cases htop : CT04_timeLip_M c t₀ N σ = ⊤
    · rcases eq_or_ne T T' with h | h
      · subst h
        rw [sub_self, ← ofReal_norm]
        exact le_of_eq_of_le ((congrArg ENNReal.ofReal ContinuousLinearMap.opNorm_zero).trans
          ENNReal.ofReal_zero) bot_le
      have : Lip N σ = ⊤ := by
        simp only [hLip, htop, top_add]
        exact ENNReal.mul_top (ENNReal.ofReal_pos.2 hKpos).ne'
      rw [this, ENNReal.top_mul]
      · exact le_top
      exact (ENNReal.ofReal_pos.2 (abs_pos.2 (sub_ne_zero.2 h))).ne'
    have hstep : ∀ j : ℕ, ⌊t₀ * N ^ 2⌋₊ ≤ j → j ≤ ⌊t₁ * N ^ 2⌋₊ →
        ‖stepField hs.le hU.1 ν N (j + 1) σ - stepField hs.le hU.1 ν N j σ‖ ≤ L := by
      intro j hj0 hj1
      set m : ℝ := Sandpile.meanOdometer (massesLaw ν) (j + 1) -
        Sandpile.meanOdometer (massesLaw ν) j with hm
      have h0R : ‖toE (0 : Sandpile.Site 4)‖ ≤ R * N := by
        have : toE (0 : Sandpile.Site 4) = 0 := by
          ext i; simp [toE]
        rw [this, norm_zero]; positivity
      have hmean := CT04_timeLip_mean ν C c t₀ N B j hC (hMm N) hBN
        (fun σ' => hptN σ' j hj0 hj1 0 h0R)
      refine (CT04_timeLip_dual hs.le hU.1 N
        ((C * (CT04_timeLip_M c t₀ N σ).toReal + C * (1 + B)) / N ^ 2) (by positivity)
        _ _ fun z hz => ?_).trans (by
          have e : V * ((C * (CT04_timeLip_M c t₀ N σ).toReal + C * (1 + B)) / N ^ 2) =
              V * C * ((CT04_timeLip_M c t₀ N σ).toReal + (1 + B)) / N ^ 2 := by ring
          rw [← hV, e, hL]
          gcongr
          linarith)
      set x : Sandpile.Site 4 := fun i => ⌊N * z i⌋ with hx
      have hxR : ‖toE x‖ ≤ R * N := by
        have hd : ‖toE x - N • z‖ ≤ 2 := by
          rw [EuclideanSpace.norm_eq, show (2 : ℝ) = Real.sqrt 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
          refine Real.sqrt_le_sqrt ?_
          have h1 : ∀ i : Fin 4, ‖(toE x - N • z) i‖ ^ 2 ≤ 1 := by
            intro i
            have e : (toE x - N • z) i = (⌊N * z i⌋ : ℝ) - N * z i := by simp [toE, hx]
            rw [e, Real.norm_eq_abs, sq_abs]
            have h2 := Int.floor_le (N * z i)
            have h3 := Int.lt_floor_add_one (N * z i)
            nlinarith
          exact (Finset.sum_le_sum fun i _ => h1 i).trans_eq (by simp)
        have hz' : ‖z‖ ≤ |R₀| := (hR₀ z hz).trans (le_abs_self _)
        have h4 : ‖N • z‖ ≤ N * |R₀| := by
          rw [norm_smul, Real.norm_of_nonneg hN0.le]
          exact mul_le_mul_of_nonneg_left hz' hN0.le
        have h5 := norm_le_norm_add_norm_sub' (toE x) (N • z)
        rw [hRdef]
        nlinarith
      have hw := hptN σ j hj0 hj1 x hxR
      have hw0 := (CT04_timeLip_w_le σ j j le_rfl x).1
      have hw' : N ^ 2 * CT04_timeLip_w σ j x ≤ C * (CT04_timeLip_M c t₀ N σ).toReal := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hw
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
          ENNReal.toReal_ofReal (mul_nonneg hN2.le hw0)] at this
      change |centredOdometer ν (j + 1) σ x - centredOdometer ν j σ x| ≤ _
      have he : centredOdometer ν (j + 1) σ x - centredOdometer ν j σ x =
          CT04_timeLip_w σ j x - m := by
        simp only [centredOdometer, CT04_timeLip_w, hm]; ring
      rw [he, le_div_iff₀ hN2]
      have e1 : |CT04_timeLip_w σ j x - m| * N ^ 2 =
          |N ^ 2 * CT04_timeLip_w σ j x - N ^ 2 * m| := by
        rw [← mul_sub, abs_mul, abs_of_pos hN2, mul_comm]
      rw [e1, abs_le]
      have := mul_nonneg hN2.le hw0
      have := mul_nonneg hC ENNReal.toReal_nonneg
        (a := C) (b := (CT04_timeLip_M c t₀ N σ).toReal)
      constructor <;> nlinarith [hmean.1, hmean.2]
    have h1B : (0 : ℝ) ≤ 1 + B := by positivity
    have hM0 : 0 ≤ (CT04_timeLip_M c t₀ N σ).toReal := ENNReal.toReal_nonneg
    have hfl : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ t * N ^ 2 ∧ ⌊t₀ * N ^ 2⌋₊ ≤ ⌊t * N ^ 2⌋₊ ∧
        ⌊t * N ^ 2⌋₊ ≤ ⌊t₁ * N ^ 2⌋₊ := fun t ht =>
      ⟨mul_nonneg (h0.le.trans ht.1) hN2.le,
        Nat.floor_le_floor (mul_le_mul_of_nonneg_right ht.1 hN2.le),
        Nat.floor_le_floor (mul_le_mul_of_nonneg_right ht.2 hN2.le)⟩
    obtain ⟨a0, a1, a2⟩ := hfl T hT
    obtain ⟨b0, b1, b2⟩ := hfl T' hT'
    have hlip := CT04_timeLip_interp (fun j => stepField hs.le hU.1 ν N j σ) L _ _ hstep
      (T * N ^ 2) (T' * N ^ 2) a0 b0 a1 a2 b1 b2
    have e : L * |T * N ^ 2 - T' * N ^ 2| =
        K * ((CT04_timeLip_M c t₀ N σ).toReal + (1 + B)) * |T - T'| := by
      rw [← sub_mul, abs_mul, abs_of_pos hN2, hL]
      field_simp
    rw [e] at hlip
    have hLipr : Lip N σ =
        ENNReal.ofReal (K * ((CT04_timeLip_M c t₀ N σ).toReal + (1 + B))) := by
      rw [hLip]
      change ENNReal.ofReal K * (CT04_timeLip_M c t₀ N σ + K') = _
      rw [ENNReal.ofReal_mul hKpos.le, ENNReal.ofReal_add hM0 h1B, ENNReal.ofReal_toReal htop]
    rw [hLipr, ← ENNReal.ofReal_mul (mul_nonneg hKpos.le (add_nonneg hM0 h1B)),
      ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hlip

end D4

#print axioms D4.CT04_timeLip_holds
