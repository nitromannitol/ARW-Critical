-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
L01 (l.703-711): a good site is visited by the walk with probability bounded below.
The second moment method: the first moment is the killed density computation
(l.386-398) with eq:normalization, the second is eq:meso summed against the Green
bound of eq:rw.
-/
import D4.Pieces.Walk
import D4.Pieces.Scales
import D4.Proofs.Shared.LatticeLaw
import D4.Proofs.Shared.PathLaw
import LatticeProb.Walk.SimpleRandomWalkKernels.Markov
import Sandpile.Support.Iterate
import Sandpile.External.GaussianUpperProved

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The walk -/

private theorem L01_hit_walk_prob (x : Z4) : IsProbabilityMeasure (Sandpile.walkLaw 4 x) := by
  show IsProbabilityMeasure (LatticeProb.siteWalkLaw 4 x)
  infer_instance

/-- `E_x q(X_{i+k} - X_i) = Σ_y p_k(0,y) q(y)`. -/
private theorem L01_hit_incr (q : Z4 → ℝ) (hq : ∀ y, ‖q y‖ ≤ 1) (x0 : Z4) (i k : ℕ) :
    ∫ X, q (X (i + k) - X i) ∂(Sandpile.walkLaw 4 x0) = ∑' y : Z4, pk k 0 y * q y := by
  set F : (ℕ → Z4) → ℝ := fun Y => q (Y k - Y 0) with hF
  have hFm : Measurable F := by
    have h1 : Measurable fun p : Z4 × Z4 => q (p.1 - p.2) := measurable_of_countable _
    have h2 : Measurable fun Y : ℕ → Z4 => (Y k, Y 0) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply 0)
    exact h1.comp h2
  have hexp : LatticeProb.pathExpect 4 F = fun _ => ∑' y : Z4, pk k 0 y * q y := by
    funext z
    have h1 : LatticeProb.pathExpect 4 F z
        = ∫ X, q (X k) ∂(LatticeProb.siteWalkLaw 4 (0 : Z4)) := by
      have hmk : Measurable fun X : ℕ → Z4 => q (X k) :=
        (measurable_of_countable q).comp (measurable_pi_apply k)
      rw [LatticeProb.pathExpect, LatticeProb.siteWalkLaw_eq, LatticeProb.siteWalkLaw_eq,
        integral_map (LatticeProb.measurable_sitePath _).aemeasurable hFm.aestronglyMeasurable,
        integral_map (LatticeProb.measurable_sitePath _).aemeasurable hmk.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      show q (LatticeProb.sitePath z ξ k - LatticeProb.sitePath z ξ 0)
        = q (LatticeProb.sitePath 0 ξ k)
      rw [LatticeProb.sitePath_zero]
      congr 1
      simp [LatticeProb.sitePath]
    rw [h1, LatticeProb.integral_apply_eq_walkOp_iterate 4 k q hq]
    exact Sandpile.avg_iterate k q 0
  have h := LatticeProb.integral_comp_shiftPath 4 i x0 F hFm (CF := 1) (fun Y => hq _)
  rw [hexp] at h
  have h2 : (LatticeProb.walkOp^[i] fun _ : Z4 => ∑' y : Z4, pk k 0 y * q y) x0
      = ∑' y : Z4, pk k 0 y * q y := by
    refine (Sandpile.avg_iterate i (fun _ : Z4 => ∑' y : Z4, pk k 0 y * q y) x0).trans ?_
    rw [tsum_mul_right, Sandpile.tsum_heatKernel (by norm_num : 1 ≤ 4), one_mul]
  rw [h2] at h
  exact h

/-! ### The Green bound with a Gaussian factor -/

private theorem L01_hit_norm_toE (y : Z4) :
    Sandpile.External.latticeDist (0 : Z4) y = ‖toE y‖ := by
  unfold Sandpile.External.latticeDist
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [toE]

private theorem L01_hit_one_le_norm {y : Z4} (hy : y ≠ 0) : 1 ≤ ‖toE y‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have h1 : (1 : ℝ) ≤ ‖(toE y) i‖ := by
    have : (1 : ℤ) ≤ |y i| := Int.one_le_abs hi
    have h2 : (1 : ℝ) ≤ |(y i : ℝ)| := by exact_mod_cast this
    simpa [toE] using h2
  exact h1.trans (PiLp.norm_apply_le (toE y) i)

/-- `Σ_{1 ≤ k ≤ j} k^{-2} e^{-a/k} ≤ 4 / a`. -/
private theorem L01_hit_sum_exp (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∑ k ∈ Finset.Ioc 0 j, ((k : ℝ) ^ 2)⁻¹ * Real.exp (-a / k) ≤ 4 / a := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 j) (fun k : ℕ => (k : ℝ) ≤ a)]
  have h4 : 4 / a = 2 / a + 2 / a := by ring
  rw [h4]
  refine add_le_add ?_ ?_
  · have hterm : ∀ k ∈ (Finset.Ioc 0 j).filter (fun k : ℕ => (k : ℝ) ≤ a),
        ((k : ℝ) ^ 2)⁻¹ * Real.exp (-a / k) ≤ 2 / a ^ 2 := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Ioc] at hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1.1
      have hx : 0 ≤ a / k := (div_pos ha hk0).le
      have h1 := Real.pow_div_factorial_le_exp (a / k) hx 2
      have h2 : Real.exp (-a / k) ≤ 2 / (a / k) ^ 2 := by
        rw [neg_div, Real.exp_neg]
        have h3 : 0 < (a / k) ^ 2 / 2 := by positivity
        have := inv_anti₀ h3 (by simpa [Nat.factorial] using h1)
        rwa [inv_div] at this
      calc ((k : ℝ) ^ 2)⁻¹ * Real.exp (-a / k)
          ≤ ((k : ℝ) ^ 2)⁻¹ * (2 / (a / k) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 / a ^ 2 := by field_simp
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    have hcard : (((Finset.Ioc 0 j).filter (fun k : ℕ => (k : ℝ) ≤ a)).card : ℝ) ≤ a := by
      have hsub : (Finset.Ioc 0 j).filter (fun k : ℕ => (k : ℝ) ≤ a) ⊆ Finset.Ioc 0 ⌊a⌋₊ := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Ioc] at hk
        exact Finset.mem_Ioc.2 ⟨hk.1.1, Nat.le_floor hk.2⟩
      have := Finset.card_le_card hsub
      rw [Nat.card_Ioc, Nat.sub_zero] at this
      exact (Nat.cast_le.2 this).trans (Nat.floor_le ha.le)
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
    field_simp
  · have hsub : (Finset.Ioc 0 j).filter (fun k : ℕ => ¬ (k : ℝ) ≤ a)
        ⊆ Finset.Ioo ⌊a⌋₊ (j + 1) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Ioc] at hk
      refine Finset.mem_Ioo.2 ⟨?_, by omega⟩
      exact (Nat.floor_lt ha.le).2 (not_le.1 hk.2)
    calc ∑ k ∈ (Finset.Ioc 0 j).filter (fun k : ℕ => ¬ (k : ℝ) ≤ a),
          ((k : ℝ) ^ 2)⁻¹ * Real.exp (-a / k)
        ≤ ∑ k ∈ (Finset.Ioc 0 j).filter (fun k : ℕ => ¬ (k : ℝ) ≤ a), ((k : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg k)
      _ ≤ ∑ k ∈ Finset.Ioo ⌊a⌋₊ (j + 1), ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 2 / ((⌊a⌋₊ : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
      _ ≤ 2 / a :=
          div_le_div_of_nonneg_left (by norm_num) ha (Nat.lt_floor_add_one a).le

private theorem L01_hit_kernel : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ j : ℕ, 1 ≤ j → ∀ y : Z4,
    ∑ k ∈ Finset.range (j + 1), pk k 0 y
      ≤ K * ((1 + ‖toE y‖) ^ 2)⁻¹ * Real.exp (-c * ‖toE y‖ ^ 2 / j) := by
  obtain ⟨C, c, hC, hc, hb⟩ := Sandpile.External.gaussianUpper 4 (by norm_num)
  have hpk : ∀ k : ℕ, 1 ≤ k → ∀ y : Z4,
      pk k 0 y ≤ C * ((k : ℝ) ^ 2)⁻¹ * Real.exp (-c * ‖toE y‖ ^ 2 / k) := by
    intro k hk y
    have h := hb k hk 0 y
    rw [L01_hit_norm_toE] at h
    have hr : (k : ℝ) ^ (-((4 : ℕ) : ℝ) / 2) = ((k : ℝ) ^ 2)⁻¹ := by
      have h2 : (-((4 : ℕ) : ℝ) / 2) = -((2 : ℕ) : ℝ) := by norm_num
      rw [h2, Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_natCast]
    rwa [hr] at h
  refine ⟨1 + 2 * C + 32 * C / c, c / 2, by positivity, by positivity, fun j hj y => ?_⟩
  have hsplit : ∑ k ∈ Finset.range (j + 1), pk k 0 y
      = pk 0 0 y + ∑ k ∈ Finset.Ioc 0 j, pk k 0 y := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < j + 1),
      ← Finset.Ico_add_one_add_one_eq_Ioc]
  have h0 : pk 0 0 y = if (0 : Z4) = y then 1 else 0 := rfl
  rw [hsplit, h0]
  by_cases hy : y = 0
  · subst hy
    have hn : ‖toE (0 : Z4)‖ = 0 := by
      have : toE (0 : Z4) = 0 := by ext i; simp [toE]
      rw [this, norm_zero]
    rw [ite_eq_left rfl, hn]
    have hsum : ∑ k ∈ Finset.Ioc 0 j, pk k 0 (0 : Z4) ≤ 2 * C := by
      calc ∑ k ∈ Finset.Ioc 0 j, pk k 0 (0 : Z4)
          ≤ ∑ k ∈ Finset.Ioc 0 j, C * ((k : ℝ) ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun k hk => ?_
            have h := hpk k (Finset.mem_Ioc.1 hk).1 0
            rwa [hn, zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at h
        _ = C * ∑ k ∈ Finset.Ioo 0 (j + 1), ((k : ℝ) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext k
            simp only [Finset.mem_Ioc, Finset.mem_Ioo]
            omega
        _ ≤ C * (2 / (((0 : ℕ) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le _ _) hC.le
        _ = 2 * C := by norm_num; ring
    have h32 : 0 ≤ 32 * C / c := by positivity
    norm_num
    linarith
  · rw [ite_eq_right (fun h : (0 : Z4) = y => hy h.symm), zero_add]
    set r := ‖toE y‖ with hr
    have hr1 : 1 ≤ r := L01_hit_one_le_norm hy
    have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    set a := c * r ^ 2 / 2 with ha
    have ha0 : 0 < a := by positivity
    have hterm : ∀ k ∈ Finset.Ioc 0 j, pk k 0 y
        ≤ C * Real.exp (-(c / 2) * r ^ 2 / j) * (((k : ℝ) ^ 2)⁻¹ * Real.exp (-a / k)) := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
      refine (hpk k hk.1 y).trans ?_
      have hsp : Real.exp (-c * r ^ 2 / k) = Real.exp (-a / k) * Real.exp (-a / k) := by
        rw [← Real.exp_add, ha]
        congr 1
        ring
      have hle : Real.exp (-a / k) ≤ Real.exp (-(c / 2) * r ^ 2 / j) := by
        rw [Real.exp_le_exp]
        have h1 : -(c / 2) * r ^ 2 / j = -(a / j) := by rw [ha]; ring
        rw [h1, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left ha0.le hk0 (by exact_mod_cast hk.2)
      rw [← hr, hsp]
      calc C * ((k : ℝ) ^ 2)⁻¹ * (Real.exp (-a / k) * Real.exp (-a / k))
          ≤ C * ((k : ℝ) ^ 2)⁻¹ * (Real.exp (-(c / 2) * r ^ 2 / j) * Real.exp (-a / k)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (L01_hit_sum_exp j ha0) (by positivity)).trans ?_
    have h1 : 4 / a ≤ 32 / c * ((1 + r) ^ 2)⁻¹ := by
      have h2 : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
      have h3 : 4 / a = 32 / c * (4 * r ^ 2)⁻¹ := by
        rw [ha]
        field_simp
        ring
      rw [h3]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) (by positivity)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have h4 : C * Real.exp (-(c / 2) * r ^ 2 / j) * (32 / c * ((1 + r) ^ 2)⁻¹)
        = 32 * C / c * ((1 + r) ^ 2)⁻¹ * Real.exp (-(c / 2) * r ^ 2 / j) := by ring
    rw [h4]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (Real.exp_nonneg _)
    linarith

/-! ### The first moment at one site -/

private theorem L01_hit_density {a n r : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hn : 1 ≤ n)
    (hr : r ∈ Set.Ioc (1 / 4 : ℝ) (1 / 2)) :
    Real.exp (-2) * Real.exp (-(1 / 2)) * (Real.sqrt (2 * Real.pi))⁻¹ / 4 *
        (Real.exp (-a ^ 2 * n / 2) * n ^ (-(3 : ℝ) / 2))
      ≤ Real.exp (a * (r - 1) - a ^ 2 * n / 2) * killedDensity n 1 r := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have hr0 : 0 < r := lt_trans (by norm_num) hr.1
  have hsplit : n ^ (-(3 : ℝ) / 2) = (Real.sqrt n)⁻¹ * n⁻¹ := by
    have h : (-(3 : ℝ) / 2) = -(1 / 2) + -1 := by norm_num
    rw [h, Real.rpow_add hn0, Real.rpow_neg hn0.le, Real.rpow_neg_one, Real.sqrt_eq_rpow]
  have hx0 : 0 < 2 * r / n := by positivity
  have hx1 : 2 * r / n ≤ 1 := by
    rw [div_le_one hn0]
    linarith [hr.2]
  have h1 : 1 / (4 * n) ≤ 1 - Real.exp (-(2 * r / n)) := by
    have h2 : Real.exp (-(2 * r / n)) ≤ (1 + 2 * r / n)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * r / n)])
    have h3 : 2 * r / n / 2 ≤ 1 - (1 + 2 * r / n)⁻¹ := by
      have h4 : 1 - (1 + 2 * r / n)⁻¹ = 2 * r / n / (1 + 2 * r / n) := by
        field_simp
        ring
      rw [h4]
      exact div_le_div_of_nonneg_left hx0.le (by positivity) (by linarith)
    have h5 : 1 / (4 * n) ≤ 2 * r / n / 2 := by
      have h6 : 2 * r / n / 2 = r / n := by ring
      have h7 : 1 / (4 * n) = (1 / 4) / n := by ring
      rw [h6, h7]
      exact div_le_div_of_nonneg_right hr.1.le hn0.le
    linarith
  have h8 : Real.exp (-(1 / 2)) ≤ Real.exp (-(1 - r) ^ 2 / (2 * n)) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    have : (1 - r) ^ 2 ≤ 1 := by nlinarith [hr.2]
    linarith
  have h9 : killedDensity n 1 r = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt n)⁻¹ *
      (Real.exp (-(1 - r) ^ 2 / (2 * n)) * (1 - Real.exp (-(2 * r / n)))) := by
    have he : Real.exp (-(1 + r) ^ 2 / (2 * n))
        = Real.exp (-(1 - r) ^ 2 / (2 * n)) * Real.exp (-(2 * r / n)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    unfold killedDensity
    rw [Real.sqrt_mul (by positivity), mul_inv, he]
    ring
  have h10 : Real.exp (-2) ≤ Real.exp (a * (r - 1)) := by
    rw [Real.exp_le_exp]
    nlinarith [hr.1, hr.2]
  have h11 : Real.exp (a * (r - 1) - a ^ 2 * n / 2)
      = Real.exp (a * (r - 1)) * Real.exp (-a ^ 2 * n / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h9, h11, hsplit]
  calc Real.exp (-2) * Real.exp (-(1 / 2)) * (Real.sqrt (2 * Real.pi))⁻¹ / 4 *
        (Real.exp (-a ^ 2 * n / 2) * ((Real.sqrt n)⁻¹ * n⁻¹))
      = Real.exp (-2) * Real.exp (-a ^ 2 * n / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt n)⁻¹ *
            (Real.exp (-(1 / 2)) * (1 / (4 * n)))) := by
        field_simp
    _ ≤ Real.exp (a * (r - 1)) * Real.exp (-a ^ 2 * n / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt n)⁻¹ *
            (Real.exp (-(1 - r) ^ 2 / (2 * n)) * (1 - Real.exp (-(2 * r / n))))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h10 (Real.exp_nonneg _))
          (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity) (by positivity)
        exact mul_le_mul h8 h1 (by positivity) (Real.exp_nonneg _)

/-- The good event at a site. -/
private def L01_hit_good {Ω : Type} (n : ℝ) (h : ℝ → Z4 → Ω → ℝ) (x : Z4) : Set Ω :=
  {ω | Below n 1 h ω x ∧ mlat n + 1 / 2 ≤ h n x ω}

private theorem L01_hit_point (h1 : P01_normalization) (h3 : P03_killed) (h8 : S08_variance)
    (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in atTop,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl → ∀ x : Z4,
      c / N ^ 2 ≤ (P (L01_hit_good (Vsc χ N) h x)).toReal := by
  set c0 : ℝ := Real.exp (-2) * Real.exp (-(1 / 2)) * (Real.sqrt (2 * Real.pi))⁻¹ / 4 with hc0
  have hc0p : 0 < c0 := by positivity
  set e : ℝ := Real.exp (-2 * cstar χ) with he
  have hep : 0 < e := Real.exp_pos _
  refine ⟨c0 * e / 8, by positivity, ?_⟩
  obtain ⟨-, -, -, hV, -⟩ := h8 χ hχ
  filter_upwards [(h1 χ hχ).eventually_const_le (show e / 2 < e by linarith),
    hV.eventually_ge_atTop 1, eventually_ge_atTop 1] with N hN1 hn1 hN
  intro Ω _ P _ h Fl H x
  set n := Vsc χ N with hn
  set a := slope n with haa
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn1
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
  have ha2 : a ≤ 2 := by
    rw [haa]
    unfold slope mlat
    rw [div_le_iff₀ hn0]
    linarith
  have ha0 : 0 ≤ a := by
    rw [haa]
    unfold slope mlat
    exact div_nonneg (by linarith) hn0.le
  set g : ℝ → ℝ≥0∞ := (Set.Ioc (1 / 4 : ℝ) (1 / 2)).indicator 1 with hg
  have hgm : Measurable g := measurable_one.indicator measurableSet_Ioc
  have hk := pathLaw_killed h3 h8 hχ hN0 H x (k := 0) (v := n) le_rfl hn0
    (by rw [zero_add]) a 1 one_pos g hgm
  simp only [zero_add] at hk
  set E : ℝ := Real.exp (-a ^ 2 * n / 2) * n ^ (-(3 : ℝ) / 2) with hE
  have hE0 : 0 ≤ E := mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hn0.le _)
  have hlow : ENNReal.ofReal (c0 * E / 4)
      ≤ ∫⁻ r in Set.Ioi 0,
        ENNReal.ofReal (Real.exp (a * (r - 1) - a ^ 2 * n / 2) * killedDensity n 1 r) * g r := by
    calc ENNReal.ofReal (c0 * E / 4)
        = ∫⁻ _ in Set.Ioc (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal (c0 * E) := by
          rw [setLIntegral_const, Real.volume_Ioc,
            ← ENNReal.ofReal_mul (mul_nonneg hc0p.le hE0)]
          congr 1
          ring
      _ ≤ ∫⁻ r in Set.Ioc (1 / 4 : ℝ) (1 / 2),
            ENNReal.ofReal (Real.exp (a * (r - 1) - a ^ 2 * n / 2) * killedDensity n 1 r) *
              g r := by
          refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
          rw [hg, Set.indicator_of_mem hr, Pi.one_apply, mul_one]
          exact ENNReal.ofReal_le_ofReal (L01_hit_density ha0 ha2 hn1 hr)
      _ ≤ _ := by
          refine lintegral_mono_set fun r hr => ?_
          exact lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hr.1
  have h00 : h 0 x =ᵐ[P] 0 := pathLaw_zero h8 hχ hN0 H x (by rw [← hn]; exact hn0.le)
  have hB : MeasurableSet {ω | Below n 1 h ω x} :=
    LatticeLaw_measurableSet_below hn0.le H.measurable_h H.continuous x
  have hA : MeasurableSet (L01_hit_good n h x) :=
    hB.inter (measurableSet_le measurable_const (H.measurable_h _ _))
  have hset : {ω | ∀ s ∈ Set.Icc 0 n, h s x ω - h 0 x ω - a * s ≤ 1}
      =ᵐ[P] {ω | Below n 1 h ω x} := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [h00] with ω hω
    have hω' : h 0 x ω = 0 := hω
    simp only [hω', sub_zero]
    exact Iff.rfl
  have hup : ∫⁻ ω in {ω | ∀ s ∈ Set.Icc 0 n, h s x ω - h 0 x ω - a * s ≤ 1},
      g (1 + a * n - (h n x ω - h 0 x ω)) ∂P ≤ P (L01_hit_good n h x) := by
    rw [setLIntegral_congr hset, ← lintegral_indicator hB, ← lintegral_indicator_one hA]
    refine lintegral_mono_ae ?_
    filter_upwards [h00] with ω hω
    have hω' : h 0 x ω = 0 := hω
    by_cases hb : ω ∈ {ω | Below n 1 h ω x}
    · rw [Set.indicator_of_mem hb, hω', sub_zero]
      by_cases hgw : 1 + a * n - h n x ω ∈ Set.Ioc (1 / 4 : ℝ) (1 / 2)
      · have hmem : ω ∈ L01_hit_good n h x := by
          refine ⟨hb, ?_⟩
          have hsm : a * n = mlat n := LatticeLaw_slope_mul n
          have := hgw.2
          linarith
        rw [hg, Set.indicator_of_mem hgw, Set.indicator_of_mem hmem]
        simp
      · rw [hg, Set.indicator_of_notMem hgw]
        exact bot_le
    · rw [Set.indicator_of_notMem hb]
      exact bot_le
  have hfin : ENNReal.ofReal (c0 * E / 4) ≤ P (L01_hit_good n h x) :=
    hlow.trans (hk ▸ hup)
  have hreal : c0 * E / 4 ≤ (P (L01_hit_good n h x)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hfin
  refine le_trans ?_ hreal
  have hEN : e / 2 ≤ N ^ 2 * E := by
    rw [hE, ← mul_assoc]
    exact hN1
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hEN hc0p.le
  nlinarith

/-! ### The second moment -/

private theorem L01_hit_dist_sum (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (n i : ℕ) (hi : i < n) :
    ∑ i' ∈ Finset.range n, g (max i i' - min i i') ≤ 2 * ∑ k ∈ Finset.range n, g k := by
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hi), two_mul]
  refine add_le_add ?_ ?_
  · have h1 : ∑ i' ∈ Finset.range (i + 1), g (max i i' - min i i')
        = ∑ i' ∈ Finset.range (i + 1), g (i + 1 - 1 - i') := by
      refine Finset.sum_congr rfl fun i' hi' => ?_
      rw [Finset.mem_range] at hi'
      congr 1
      omega
    rw [h1, Finset.sum_range_reflect g (i + 1)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => hg k
  · have h1 : ∑ i' ∈ Finset.Ico (i + 1) n, g (max i i' - min i i')
        = ∑ k ∈ Finset.range (n - (i + 1)), g (k + 1) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      omega
    rw [h1]
    have h2 : ∑ k ∈ Finset.range (n - (i + 1) + 1), g k
        = ∑ k ∈ Finset.range (n - (i + 1)), g (k + 1) + g 0 := Finset.sum_range_succ' g _
    have h3 : ∑ k ∈ Finset.range (n - (i + 1) + 1), g k ≤ ∑ k ∈ Finset.range n, g k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => hg k
    linarith [hg 0]

/-- The second moment method for a finite family of events. -/
private theorem L01_hit_second {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Finset ℕ) (B : ℕ → Set α) (hB : ∀ i, MeasurableSet (B i))
    {m1 M2 : ℝ} (hm1 : 0 < m1) (hM2 : 0 < M2) (h1 : m1 ≤ ∑ i ∈ s, μ.real (B i))
    (h2 : ∑ i ∈ s, ∑ i' ∈ s, μ.real (B i ∩ B i') ≤ M2) :
    m1 ^ 2 / M2 ≤ μ.real (⋃ i ∈ s, B i) := by
  set U := ⋃ i ∈ s, B i with hU
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion s fun i _ => hB i
  set Z : α → ℝ := fun p => ∑ i ∈ s, (B i).indicator 1 p with hZ
  have hone : ∀ (A : Set α), MeasurableSet A → Integrable (A.indicator (1 : α → ℝ)) μ :=
    fun A hA => (integrable_const (1 : ℝ)).indicator hA
  have hZi : Integrable Z μ := integrable_finsetSum _ fun i _ => hone _ (hB i)
  have hsq : ∀ p, Z p ^ 2 = ∑ i ∈ s, ∑ i' ∈ s, (B i ∩ B i').indicator (1 : α → ℝ) p := by
    intro p
    rw [sq, hZ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    rw [Set.inter_indicator_one, Pi.mul_apply]
  have hZ2i : Integrable (fun p => Z p ^ 2) μ := by
    simp only [hsq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
      hone _ ((hB i).inter (hB i'))
  have hEZ : ∫ p, Z p ∂μ = ∑ i ∈ s, μ.real (B i) := by
    rw [hZ, integral_finsetSum _ fun i _ => hone _ (hB i)]
    exact Finset.sum_congr rfl fun i _ => integral_indicator_one (hB i)
  have hEZ2 : ∫ p, Z p ^ 2 ∂μ = ∑ i ∈ s, ∑ i' ∈ s, μ.real (B i ∩ B i') := by
    simp only [hsq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
      hone _ ((hB i).inter (hB i'))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun i' _ => hone _ ((hB i).inter (hB i'))]
    exact Finset.sum_congr rfl fun i' _ => integral_indicator_one ((hB i).inter (hB i'))
  set t : ℝ := m1 / M2 with ht
  have ht0 : 0 < t := by positivity
  have hpt : ∀ p, 2 * Z p ≤ t * Z p ^ 2 + t⁻¹ * U.indicator 1 p := by
    intro p
    by_cases hp : p ∈ U
    · rw [Set.indicator_of_mem hp, Pi.one_apply, mul_one]
      have h3 : 0 ≤ t⁻¹ * (t * Z p - 1) ^ 2 := by positivity
      have h4 : t⁻¹ * (t * Z p - 1) ^ 2 = t * Z p ^ 2 + t⁻¹ - 2 * Z p := by
        field_simp
        ring
      linarith
    · have h0 : Z p = 0 := by
        refine Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun h => hp ?_) _
        exact Set.mem_biUnion hi h
      rw [Set.indicator_of_notMem hp, h0]
      simp
  have hint : ∫ p, 2 * Z p ∂μ ≤ ∫ p, (t * Z p ^ 2 + t⁻¹ * U.indicator 1 p) ∂μ :=
    integral_mono (hZi.const_mul 2)
      ((hZ2i.const_mul t).add ((hone U hUm).const_mul t⁻¹)) hpt
  rw [integral_add (hZ2i.const_mul t) ((hone U hUm).const_mul t⁻¹), integral_const_mul,
    integral_const_mul, integral_const_mul, hEZ, hEZ2, integral_indicator_one hUm] at hint
  have h5 : t * ∑ i ∈ s, ∑ i' ∈ s, μ.real (B i ∩ B i') ≤ m1 := by
    refine (mul_le_mul_of_nonneg_left h2 ht0.le).trans (le_of_eq ?_)
    rw [ht]
    field_simp
  have h6 : m1 ≤ t⁻¹ * μ.real U := by linarith
  have h7 : m1 ^ 2 / M2 = t * m1 := by rw [ht]; ring
  have h8 : t * m1 ≤ μ.real U := by
    have := mul_le_mul_of_nonneg_left h6 ht0.le
    rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at this
  rw [h7]
  exact h8

theorem L01_hit_holds (h1 : P01_normalization) (h3 : P03_killed) (h6 : P06_meso)
    (h8 : S08_variance) : L01_hit := by
  intro χ hχ T hT
  obtain ⟨c1, hc1, hpoint⟩ := L01_hit_point h1 h3 h8 χ hχ
  obtain ⟨K, ck, hK, hck, hker⟩ := L01_hit_kernel
  obtain ⟨C6, hC6⟩ := (h6 χ hχ 1 0 one_pos le_rfl).2.2 T ck hT hck
  set C6' : ℝ := max C6 1 with hC6'
  have hC6p : 0 < C6' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set m1 : ℝ := T * c1 with hm1
  set M2 : ℝ := 4 * T * K * C6' with hM2
  have hm1p : 0 < m1 := by positivity
  have hM2p : 0 < M2 := by positivity
  refine ⟨m1 ^ 2 / M2, by positivity, ?_⟩
  have hbig : ∀ᶠ N : ℝ in atTop, 1 ≤ T * N ^ 2 :=
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hT).eventually_ge_atTop 1
  obtain ⟨-, -, -, hV, -⟩ := h8 χ hχ
  filter_upwards [hpoint, hC6, hbig, hV.eventually_ge_atTop 0, eventually_ge_atTop 1]
    with N hp h6N hTN hn0 hN
  intro Ω _ P _ h Fl H x0
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  set n := Vsc χ N with hn
  show ENNReal.ofReal (m1 ^ 2 / M2) ≤ jointLaw x0 P {p | ∃ i ≤ ⌊T * N ^ 2⌋₊,
      Below n 1 h p.2 (p.1 i) ∧ mlat n + 1 / 2 ≤ h n (p.1 i) p.2}
  set j := ⌊T * N ^ 2⌋₊ with hj
  have hj1 : 1 ≤ j := Nat.le_floor (by exact_mod_cast hTN)
  have hjle : (j : ℝ) ≤ T * N ^ 2 := Nat.floor_le (by positivity)
  have hjlt : T * N ^ 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have := L01_hit_walk_prob x0
  set W := Sandpile.walkLaw 4 x0 with hW
  set μ := jointLaw x0 P with hμ
  have hμW : μ = W.prod P := rfl
  have : IsProbabilityMeasure μ := by rw [hμW]; infer_instance
  set A : Z4 → Set Ω := fun x => L01_hit_good n h x with hAdef
  have hA : ∀ x, MeasurableSet (A x) := fun x =>
    (LatticeLaw_measurableSet_below hn0 H.measurable_h H.continuous x).inter
      (measurableSet_le measurable_const (H.measurable_h _ _))
  set B : ℕ → Set ((ℕ → Z4) × Ω) := fun i => {p | p.2 ∈ A (p.1 i)} with hBdef
  have hB : ∀ i, MeasurableSet (B i) := by
    intro i
    have : B i = ⋃ x : Z4, ((fun X : ℕ → Z4 => X i) ⁻¹' {x}) ×ˢ A x := by
      ext p
      simp [hBdef]
    rw [this]
    exact MeasurableSet.iUnion fun x =>
      ((measurable_pi_apply i) (measurableSet_singleton x)).prod (hA x)
  have hset : {p : (ℕ → Z4) × Ω | ∃ i ≤ j,
      Below n 1 h p.2 (p.1 i) ∧ mlat n + 1 / 2 ≤ h n (p.1 i) p.2}
      = ⋃ i ∈ Finset.range (j + 1), B i := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
      exists_prop]
    exact Iff.rfl
  rw [hset, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  refine L01_hit_second μ (Finset.range (j + 1)) B hB hm1p hM2p ?_ ?_
  · -- first moment
    have hone : ∀ i, c1 / N ^ 2 ≤ μ.real (B i) := by
      intro i
      have h2 : ENNReal.ofReal (c1 / N ^ 2) ≤ μ (B i) := by
        rw [hμW, Measure.prod_apply (hB i)]
        have : ∫⁻ _ : ℕ → Z4, ENNReal.ofReal (c1 / N ^ 2) ∂W = ENNReal.ofReal (c1 / N ^ 2) := by
          rw [lintegral_const, measure_univ, mul_one]
        rw [← this]
        refine lintegral_mono fun X => ?_
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2
          (hp Ω P h Fl H (X i))
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2
    have h3' := Finset.card_nsmul_le_sum (Finset.range (j + 1)) (fun i => μ.real (B i))
      (c1 / N ^ 2) (fun i _ => hone i)
    rw [Finset.card_range, nsmul_eq_mul] at h3'
    refine le_trans ?_ h3'
    have h4 : m1 = T * N ^ 2 * (c1 / N ^ 2) := by
      rw [hm1]
      field_simp
    rw [h4, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right hjlt.le (by positivity)
  · -- second moment
    set q : Z4 → ℝ := fun y => (P {ω | Ev n 1 0 h ω 0 ∧ Ev n 1 0 h ω y}).toReal with hq
    have hq0 : ∀ y, 0 ≤ q y := fun y => ENNReal.toReal_nonneg
    have hq1 : ∀ y, ‖q y‖ ≤ 1 := by
      intro y
      rw [Real.norm_of_nonneg (hq0 y)]
      exact measureReal_le_one
    set g : ℕ → ℝ := fun k => ∑' y : Z4, pk k 0 y * q y with hgdef
    have hg0 : ∀ k, 0 ≤ g k := fun k =>
      tsum_nonneg fun y => mul_nonneg (Sandpile.heatKernel_nonneg _ _ _) (hq0 y)
    have hpair : ∀ i i' : ℕ, i ≤ i' → ∀ X : ℕ → Z4,
        P (A (X i) ∩ A (X i')) ≤ ENNReal.ofReal (q (X i' - X i)) := by
      intro i i' _ X
      have hsub : A (X i) ∩ A (X i') ⊆ {ω | Ev n 1 0 h ω (X i) ∧ Ev n 1 0 h ω (X i')} := by
        intro ω hω
        have hm : ∀ x, ω ∈ A x → Ev n 1 0 h ω x := fun x hx =>
          ⟨hx.1, by
            have := hx.2
            linarith⟩
        exact ⟨hm _ hω.1, hm _ hω.2⟩
      refine (measure_mono hsub).trans ?_
      rw [LatticeLaw_prob_pair H hn0 1 0, hq]
      exact le_of_eq (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hinter : ∀ i i' : ℕ, i ≤ i' → μ.real (B i ∩ B i') ≤ g (i' - i) := by
      intro i i' hii
      have h2 : μ (B i ∩ B i') ≤ ∫⁻ X, ENNReal.ofReal (q (X i' - X i)) ∂W := by
        rw [hμW, Measure.prod_apply ((hB i).inter (hB i'))]
        refine lintegral_mono fun X => ?_
        have e : Prod.mk X ⁻¹' (B i ∩ B i') = A (X i) ∩ A (X i') := by
          ext ω
          simp only [hBdef, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [e]
        exact hpair i i' hii X
      have hqm : Measurable fun X : ℕ → Z4 => q (X i' - X i) := by
        have h4 : Measurable fun X : ℕ → Z4 => X i' - X i := by
          have h5 : Measurable fun p : Z4 × Z4 => p.1 - p.2 := measurable_of_countable _
          have h6 : Measurable fun X : ℕ → Z4 => (X i', X i) :=
            (measurable_pi_apply i').prodMk (measurable_pi_apply i)
          exact h5.comp h6
        have h7 : ∀ f : Z4 → ℝ, Measurable fun X : ℕ → Z4 => f (X i' - X i) :=
          fun f => (measurable_of_countable f).comp h4
        exact h7 q
      have hqi : Integrable (fun X : ℕ → Z4 => q (X i' - X i)) W :=
        Integrable.of_bound hqm.aestronglyMeasurable 1 (Eventually.of_forall fun X => hq1 _)
      rw [← ofReal_integral_eq_lintegral_ofReal hqi (Eventually.of_forall fun X => hq0 _)] at h2
      have h3' : ∫ X, q (X i' - X i) ∂W = g (i' - i) := by
        have := L01_hit_incr q hq1 x0 i (i' - i)
        rw [Nat.add_sub_cancel' hii] at this
        exact this
      rw [h3'] at h2
      exact (ENNReal.toReal_le_of_le_ofReal (hg0 _) h2)
    have hinter' : ∀ i i' : ℕ, μ.real (B i ∩ B i') ≤ g (max i i' - min i i') := by
      intro i i'
      rcases le_total i i' with hii | hii
      · rw [max_eq_right hii, min_eq_left hii]
        exact hinter i i' hii
      · rw [max_eq_left hii, min_eq_right hii, Set.inter_comm]
        exact hinter i' i hii
    have hsum : ∑ i ∈ Finset.range (j + 1), ∑ i' ∈ Finset.range (j + 1), μ.real (B i ∩ B i')
        ≤ ((j + 1 : ℕ) : ℝ) * (2 * ∑ k ∈ Finset.range (j + 1), g k) := by
      have h2 : ∀ i ∈ Finset.range (j + 1),
          ∑ i' ∈ Finset.range (j + 1), μ.real (B i ∩ B i')
            ≤ 2 * ∑ k ∈ Finset.range (j + 1), g k := by
        intro i hi
        exact (Finset.sum_le_sum fun i' _ => hinter' i i').trans
          (L01_hit_dist_sum g hg0 (j + 1) i (Finset.mem_range.1 hi))
      have := Finset.sum_le_card_nsmul _ _ _ h2
      rwa [Finset.card_range, nsmul_eq_mul] at this
    obtain ⟨hsummable, hmeso⟩ := h6N Ω P h Fl H
    set w : Z4 → ℝ := fun y => pairWeight χ N 1 0 P h y *
      Real.exp (-ck * ‖toE y‖ ^ 2 / (T * N ^ 2)) with hw
    have hGk : ∑ k ∈ Finset.range (j + 1), g k ≤ K / N ^ 2 * C6' := by
      have hs : ∀ k, Summable fun y : Z4 => pk k 0 y * q y := fun k =>
        Sandpile.summable_heatKernel_mul k 0 q
      have hswap : ∑ k ∈ Finset.range (j + 1), g k
          = ∑' y : Z4, ∑ k ∈ Finset.range (j + 1), pk k 0 y * q y :=
        (Summable.tsum_finsetSum fun k _ => hs k).symm
      have hle : ∀ y : Z4, ∑ k ∈ Finset.range (j + 1), pk k 0 y * q y ≤ K / N ^ 2 * w y := by
        intro y
        rw [← Finset.sum_mul]
        refine (mul_le_mul_of_nonneg_right (hker j hj1 y) (hq0 y)).trans ?_
        have h2 : Real.exp (-ck * ‖toE y‖ ^ 2 / j)
            ≤ Real.exp (-ck * ‖toE y‖ ^ 2 / (T * N ^ 2)) := by
          rw [Real.exp_le_exp, neg_mul, neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (by positivity)
            (by exact_mod_cast hj1) hjle
        have h3' : K / N ^ 2 * w y = K * ((1 + ‖toE y‖) ^ 2)⁻¹ *
            Real.exp (-ck * ‖toE y‖ ^ 2 / (T * N ^ 2)) * q y := by
          rw [hw]
          simp only [pairWeight, hq, ← hn]
          field_simp
        rw [h3']
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (by positivity)) (hq0 y)
      have hsw : Summable fun y : Z4 => K / N ^ 2 * w y := hsummable.mul_left _
      rw [hswap]
      refine (Summable.tsum_le_tsum hle (summable_sum fun k _ => hs k) hsw).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hmeso.trans (le_max_left _ _)) (by positivity)
    refine hsum.trans ?_
    have h4 : ((j + 1 : ℕ) : ℝ) ≤ 2 * (T * N ^ 2) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    refine (mul_le_mul h4 (mul_le_mul_of_nonneg_left hGk zero_le_two)
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ => hg0 k)) (by positivity)).trans ?_
    refine le_of_eq ?_
    rw [hM2]
    field_simp
    ring

end D4
