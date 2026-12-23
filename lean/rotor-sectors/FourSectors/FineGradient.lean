import FourSectors.StatementsRate
import FourSectors.Gradient
import AlignedRotor.Outer

/-!
The finer gradient of the odometer in the annulus `r / 3 ≤ |x| ≤ 2 r`: one factor `log r` in place of two.

The difference of the odometer and the obstacle splits into the convolution of the kernel with a source that lives near
the circle, and a part whose unit differences involve second differences of the kernel only. Unit differences of the
first part are harmonic inside the circle, so the maximum principle carries the bound from a strip around the circle,
where it comes from the local gradient bound, to the whole disk.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter

namespace FineGradientProofs

open GradientAux

private theorem norm_toC (y : Z2) : ‖toC y‖ = zdNorm y := WeakEst.norm_toC y

private theorem toC_sub (x y : Z2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

private theorem zdNorm_step (d : Fin 4) : zdNorm (step d) = 1 := by
  have h : zdNorm (step d) ^ 2 = 1 := by
    rw [zdNorm_sq]
    fin_cases d <;> simp [step]
  nlinarith [zdNorm_nonneg (step d), h]

private theorem abs_norm_step_sub (x : Z2) (d : Fin 4) : |zdNorm (x + step d) - zdNorm x| ≤ 1 := by
  rw [← norm_toC, ← norm_toC]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  rw [← toC_sub, add_sub_cancel_left, norm_toC, zdNorm_step]

private theorem finite_disk (R : ℝ) : {y : Z2 | zdNorm y ≤ R}.Finite := by
  refine ((Set.finite_Icc (fun _ : Fin 2 => -⌈R⌉) (fun _ => ⌈R⌉))).subset fun y hy => ?_
  have h : ∀ i, -⌈R⌉ ≤ y i ∧ y i ≤ ⌈R⌉ := by
    intro i
    have h1 := abs_le.1 ((abs_coord_le y i).trans (hy.trans (Int.le_ceil R)))
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

/-- Just inside the circle the profile has slope at most twice the distance to the circle. -/
theorem prof_sub_le {r a s t : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (ha : a ≤ r / 2) (hs : r - a ≤ s) (ht : r - a ≤ t) :
    |prof r s - prof r t| ≤ 2 * a * |s - t| := by
  have hcut : ∀ u : ℝ, prof r u = prof r (min u r) := by
    intro u
    rcases le_total u r with h | h
    · rw [min_eq_left h]
    · rcases eq_or_lt_of_le h with h' | h'
      · rw [← h', min_self]
      · rw [min_eq_right h, prof, prof, if_neg (not_le.2 h'), if_pos le_rfl, div_self hr.ne']
        simp
  have key : ∀ s t : ℝ, r - a ≤ s → s ≤ t → t ≤ r → |prof r s - prof r t| ≤ 2 * a * (t - s) := by
    intro s t hs hst htr
    have hs2 : r / 2 ≤ s := by linarith
    have hs0 : 0 < s := by linarith
    have ht0 : 0 < t := by linarith
    have e : prof r s - prof r t = (s ^ 2 - t ^ 2) / 4 + r ^ 2 / 2 * Real.log (t / s) := by
      rw [prof, prof, if_pos (hst.trans htr), if_pos htr, Real.log_div hr.ne' hs0.ne',
        Real.log_div hr.ne' ht0.ne', Real.log_div ht0.ne' hs0.ne']
      ring
    have up : Real.log (t / s) ≤ (t - s) / s := by
      refine (Real.log_le_sub_one_of_pos (div_pos ht0 hs0)).trans_eq ?_
      rw [sub_div, div_self hs0.ne']
    have low : (t - s) / t ≤ Real.log (t / s) := by
      refine le_of_eq_of_le ?_ (Real.one_sub_inv_le_log_of_pos (div_pos ht0 hs0))
      rw [inv_div, sub_div, div_self ht0.ne']
    have hr2 : (0 : ℝ) ≤ r ^ 2 / 2 := by positivity
    have h0 : 0 ≤ prof r s - prof r t := by
      have h1 : (t + s) / 4 ≤ r ^ 2 / 2 / t := by
        rw [le_div_iff₀ ht0]
        have h2 : (t + s) * t ≤ (2 * r) * r := mul_le_mul (by linarith) htr ht0.le (by linarith)
        linarith
      have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hst)
      have h4 := mul_le_mul_of_nonneg_left low hr2
      have h5 : r ^ 2 / 2 / t * (t - s) = r ^ 2 / 2 * ((t - s) / t) := by ring
      have h6 : (t + s) / 4 * (t - s) = -((s ^ 2 - t ^ 2) / 4) := by ring
      linarith
    have h1 : prof r s - prof r t ≤ 2 * a * (t - s) := by
      have h2 : r ^ 2 / 2 / s - (t + s) / 4 ≤ 2 * a := by
        have h3 : r ^ 2 / 2 / s ≤ 2 * a + s / 2 := by
          rw [div_le_iff₀ hs0]
          have h4 : (r - s) * (r + s) ≤ a * (4 * s) :=
            mul_le_mul (by linarith) (by linarith) (by linarith) ha0
          linarith [show (r - s) * (r + s) = r ^ 2 - s ^ 2 by ring,
            show (2 * a + s / 2) * s = (a * (4 * s) + s ^ 2) / 2 by ring]
        linarith
      have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hst)
      have h5 := mul_le_mul_of_nonneg_left up hr2
      have h6 : (r ^ 2 / 2 / s - (t + s) / 4) * (t - s)
          = r ^ 2 / 2 * ((t - s) / s) + (s ^ 2 - t ^ 2) / 4 := by ring
      linarith
    rw [abs_of_nonneg h0]
    exact h1
  have hs' : r - a ≤ min s r := le_min hs (by linarith)
  have ht' : r - a ≤ min t r := le_min ht (by linarith)
  have hmin : |min s r - min t r| ≤ |s - t| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  rw [hcut s, hcut t]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmin (by linarith : 0 ≤ 2 * a))
  rcases le_total (min s r) (min t r) with h | h
  · rw [abs_sub_comm (min s r), abs_of_nonneg (sub_nonneg.2 h)]
    exact key _ _ hs' h (min_le_right _ _)
  · rw [abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
    exact key _ _ ht' h (min_le_right _ _)

/-- A lattice point farther out on the ray through `z`, just beyond radius `L`. -/
theorem exists_outward (z : Z2) (L : ℝ) (hz : 0 < zdNorm z) (hzL : zdNorm z ≤ L + 2) :
    ∃ a : Z2, L ≤ zdNorm a ∧ zdNorm a ≤ L + 4 ∧ zdNorm (z - a) ≤ L + 3 - zdNorm z := by
  obtain ⟨s, hs⟩ : ∃ s, s = (L + 2) / zdNorm z := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Z2, y = ![round (s * (z 0 : ℝ)), round (s * (z 1 : ℝ))] := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by
    rw [hs, one_le_div hz]
    exact hzL
  have hclose : ‖toC y - (s : ℂ) * toC z‖ ≤ 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h0 := abs_sub_round (s * (z 0 : ℝ))
    have h1 := abs_sub_round (s * (z 1 : ℝ))
    rw [abs_sub_comm] at h0 h1
    have e0 : (toC y - (s : ℂ) * toC z).re = (round (s * (z 0 : ℝ)) : ℝ) - s * (z 0 : ℝ) := by
      simp [toC, hy]
    have e1 : (toC y - (s : ℂ) * toC z).im = (round (s * (z 1 : ℝ)) : ℝ) - s * (z 1 : ℝ) := by
      simp [toC, hy]
    rw [e0, e1]
    linarith
  have hsz : ‖(s : ℂ) * toC z‖ = L + 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_toC, hs, div_mul_cancel₀ _ hz.ne']
  refine ⟨y, ?_, ?_, ?_⟩
  · have h := norm_sub_norm_le ((s : ℂ) * toC z) (toC y)
    rw [hsz, norm_sub_rev, norm_toC] at h
    linarith
  · have h := norm_sub_norm_le (toC y) ((s : ℂ) * toC z)
    rw [hsz, norm_toC] at h
    linarith
  · have h1 : ‖(s : ℂ) * toC z - toC z‖ = L + 2 - zdNorm z := by
      rw [show (s : ℂ) * toC z - toC z = ((s - 1 : ℝ) : ℂ) * toC z by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_toC, sub_mul, one_mul, hs,
        div_mul_cancel₀ _ hz.ne']
    rw [zdNorm_sub_comm, ← norm_toC, toC_sub]
    have := norm_sub_le_norm_sub_add_norm_sub (toC y) ((s : ℂ) * toC z) (toC z)
    linarith

/-- The part of the representation that comes from the fractional departures. -/
noncomputable def xi (G : Agg) (T : Finset Z2) (x : Z2) : ℝ :=
  ∑ y ∈ T, ∑ d : Fin 4, (potentialKernel 2 (x - y) - potentialKernel 2 (x - y - step d)) * bdep G d y

/-- The part of the representation that comes from the source `g0`. -/
noncomputable def src (g0 : Z2 → ℝ) (T : Finset Z2) (x : Z2) : ℝ := ∑ y ∈ T, potentialKernel 2 (x - y) * g0 y

theorem lap_src (g0 : Z2 → ℝ) (T : Finset Z2) (hg0 : ∀ y ∉ T, g0 y = 0) (x : Z2) : lap (src g0 T) x = g0 x := by
  have h : lap (src g0 T) x = ∑ y ∈ T, (if x = y then g0 y else 0) := by
    unfold lap src
    simp only [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : ∀ d : Fin 4, potentialKernel 2 (x + step d - y) * g0 y - potentialKernel 2 (x - y) * g0 y
        = (potentialKernel 2 (x - y + step d) - potentialKernel 2 (x - y)) * g0 y := by
      intro d
      rw [show x + step d - y = x - y + step d by abel, sub_mul]
    rw [Finset.sum_congr rfl fun d _ => e d, ← Finset.sum_mul, Harmonic.lap_kernel_sub, ite_mul, one_mul,
      zero_mul]
  rw [h, Finset.sum_ite_eq]
  split_ifs with hx
  · rfl
  · exact (hg0 x hx).symm

theorem src_add_xi (G : Agg) (T S : Finset Z2) (g g0 : Z2 → ℝ) (hgS : ∀ y ∉ S, g y = 0)
    (hlapg : ∀ y, lap g y = g0 y + ∑ d : Fin 4, (bdep G d y - bdep G d (y - step d)))
    (hg0T : ∀ y ∉ T, g0 y = 0) (hbT : ∀ d, ∀ y ∉ T, bdep G d y = 0)
    (hbT' : ∀ d, ∀ y ∉ T, bdep G d (y - step d) = 0) (x : Z2) : g x = src g0 T x + xi G T x := by
  have h := Harmonic.kernel_representation g S hgS x
  have s0 : Summable fun y => potentialKernel 2 (x - y) * g0 y :=
    Harmonic.summable_of_zero_off T fun y hy => by rw [hg0T y hy, mul_zero]
  have s1 : ∀ d, Summable fun y => potentialKernel 2 (x - y) * bdep G d y := fun d =>
    Harmonic.summable_of_zero_off T fun y hy => by rw [hbT d y hy, mul_zero]
  have s2 : ∀ d, Summable fun y => potentialKernel 2 (x - y) * bdep G d (y - step d) := fun d =>
    Harmonic.summable_of_zero_off T fun y hy => by rw [hbT' d y hy, mul_zero]
  have s3 : ∀ d, Summable fun y => potentialKernel 2 (x - y - step d) * bdep G d y := fun d =>
    Harmonic.summable_of_zero_off T fun y hy => by rw [hbT d y hy, mul_zero]
  have hshift : ∀ d, ∑' y, potentialKernel 2 (x - y) * bdep G d (y - step d)
      = ∑' y, potentialKernel 2 (x - y - step d) * bdep G d y := by
    intro d
    rw [← Harmonic.tsum_shift (fun y => potentialKernel 2 (x - y) * bdep G d (y - step d)) (step d)]
    refine tsum_congr fun y => ?_
    rw [add_sub_cancel_right, sub_add_eq_sub_sub]
  have hsplit : (fun y => potentialKernel 2 (x - y) * lap g y) = fun y => potentialKernel 2 (x - y) * g0 y
      + ∑ d : Fin 4, (potentialKernel 2 (x - y) * bdep G d y
        - potentialKernel 2 (x - y) * bdep G d (y - step d)) := by
    funext y
    rw [hlapg, mul_add, Finset.mul_sum]
    simp only [mul_sub]
  rw [hsplit, s0.tsum_add (summable_sum fun d _ => (s1 d).sub (s2 d)),
    Summable.tsum_finsetSum (fun d _ => (s1 d).sub (s2 d))] at h
  unfold src xi
  rw [← h, Finset.sum_comm, tsum_eq_sum (s := T) fun y hy => by rw [hg0T y hy, mul_zero]]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [(s1 d).tsum_sub (s2 d), hshift d, ← (s1 d).tsum_sub (s3 d),
    tsum_eq_sum (s := T) fun y hy => by rw [hbT d y hy, mul_zero, mul_zero, sub_zero]]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Unit differences of the second part are of order `log r`. -/
theorem xi_diff (G : Agg) (T : Finset Z2) {CK CL r ℓ : ℝ} (hCK : 0 < CK) (hCL : 0 < CL) (hr : 1 ≤ r)
    (hK2 : ∀ d e x, |latticeDiff (step d) (latticeDiff (step e) (potentialKernel 2)) x|
      ≤ CK / (1 + zdNorm x) ^ 2)
    (hL1 : ∀ (S : Finset Z2) (x : Z2) (R : ℝ), 2 ≤ R → (∀ y ∈ S, zdNorm (y - x) ≤ R) →
      ∑ y ∈ S, ((1 + zdNorm (y - x)) ^ 2)⁻¹ ≤ CL * Real.log R)
    (hlog : Real.log (6 * r) ≤ 2 * ℓ) (hA : ∀ y ∈ G.A, zdNorm y ≤ 2 * r) (x : Z2) (hx : zdNorm x ≤ 3 * r)
    (e : Fin 4) : |xi G T (x + step e) - xi G T x| ≤ 8 * CK * CL * ℓ := by
  classical
  have hdiff : xi G T (x + step e) - xi G T x = ∑ d : Fin 4, ∑ y ∈ T,
      latticeDiff (step d) (latticeDiff (step e) (potentialKernel 2)) (x - y - step d) * bdep G d y := by
    unfold xi
    rw [← Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have e1 : x - y - step d + step d = x - y := by abel
    have e2 : x + step e - y = x - y + step e := by abel
    have e3 : x + step e - y - step d = x - y - step d + step e := by abel
    simp only [latticeDiff]
    rw [e1, e3, e2]
    ring
  have hone : ∀ d : Fin 4, |∑ y ∈ T,
      latticeDiff (step d) (latticeDiff (step e) (potentialKernel 2)) (x - y - step d) * bdep G d y|
      ≤ 2 * CK * CL * ℓ := by
    intro d
    obtain ⟨SA, hSA⟩ : ∃ SA : Finset Z2, SA = T.filter fun y => y ∈ G.A := ⟨_, rfl⟩
    have h1 : ∑ y ∈ T, latticeDiff (step d) (latticeDiff (step e) (potentialKernel 2)) (x - y - step d)
          * bdep G d y
        = ∑ y ∈ SA, latticeDiff (step d) (latticeDiff (step e) (potentialKernel 2)) (x - y - step d)
          * bdep G d y := by
      rw [hSA, Finset.sum_filter_of_ne]
      intro y _ hy
      by_contra hc
      exact right_ne_zero_of_mul hy (bdep_zero G d hc)
    have h2 := hL1 SA (x - step d) (6 * r) (by linarith) (fun y hy => by
      rw [hSA, Finset.mem_filter] at hy
      have h3 := hA y hy.2
      have h4 := zdNorm_sub_le y (x - step d)
      have h5 := zdNorm_sub_le x (step d)
      rw [zdNorm_step] at h5
      linarith)
    have h3 : ∀ y ∈ SA, |latticeDiff (step d) (latticeDiff (step e) (potentialKernel 2)) (x - y - step d)
        * bdep G d y| ≤ CK * ((1 + zdNorm (y - (x - step d))) ^ 2)⁻¹ := by
      intro y _
      have k := hK2 d e (x - y - step d)
      rw [show x - y - step d = x - step d - y by abel, zdNorm_sub_comm] at k
      rw [show x - y - step d = x - step d - y by abel, abs_mul]
      have := mul_le_mul k (abs_bdep_le G d y) (abs_nonneg _) (div_nonneg hCK.le (sq_nonneg _))
      refine this.trans_eq ?_
      rw [mul_one, div_eq_mul_inv]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h3).trans ?_)
    rw [← Finset.mul_sum]
    have h4 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hlog hCL.le)) hCK.le
    refine h4.trans_eq ?_
    ring
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d _ => hone d).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem eventually_large (M : ℝ) (hM : 0 < M) (R L : ℝ) : ∀ᶠ r : ℝ in atTop,
    R ≤ r ∧ 1 ≤ Real.log r ∧ L ≤ Real.log r ∧ M * Real.log r ≤ r := by
  have h1 := Real.isLittleO_log_id_atTop.def (c := 1 / M) (by positivity)
  filter_upwards [h1, eventually_ge_atTop R, eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop L]
    with r hr hR h1r hlog hL
  refine ⟨hR, hlog, hL, ?_⟩
  rw [Real.norm_of_nonneg (by linarith), id, Real.norm_of_nonneg (by linarith)] at hr
  have h2 := mul_le_mul_of_nonneg_left hr hM.le
  have h3 : M * (1 / M * r) = r := by field_simp
  linarith

end FineGradientProofs

open GradientAux FineGradientProofs in
set_option maxHeartbeats 800000 in
theorem fineGradient_of (hG : LocalGradient) (hS : ShapeLog) (hQ : ObstQ) (hK : KernelDiff) (hL : LatticeSums) :
    FineGradient := by
  classical
  obtain ⟨CG, rG, R₁, hCG, -, hlocal⟩ := hG
  obtain ⟨CS, rS, hCS, -, hshape⟩ := hS
  obtain ⟨cQ, rQ, hcQ, hobst⟩ := hQ
  obtain ⟨CK, hCK, -, hK2, -⟩ := hK
  obtain ⟨CL, hCL, hL1, -, -, -⟩ := hL
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = CG * (2 * CS + 20) + 2 * cQ + (2 * CS + 10) + 8 * CK * CL := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = C2 + 8 * CK * CL := ⟨_, rfl⟩
  have hCKL : 0 < 8 * CK * CL := by positivity
  have hC2p : 0 < C2 := by
    have : 0 < CG * (2 * CS + 20) := mul_pos hCG (by linarith)
    linarith
  have hC1p : 0 < C1 := by linarith
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * C1 * (CS + 4) + 2 * C1 + 2 * cQ + 1 := ⟨_, rfl⟩
  have hCC : 0 ≤ 2 * C1 * (CS + 4) := mul_nonneg (by linarith) (by linarith)
  have hCp : 0 < C := by linarith
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1
    (eventually_large (1000 * (CS + 10)) (by linarith) (max rG (max rS rQ)) R₁)
  refine ⟨C, r₀, hCp, fun G hGr => ?_⟩
  obtain ⟨hR, hlog, hlogR, hsmall⟩ := hr₀ G.r hGr
  have hGG : rG ≤ G.r := (le_max_left _ _).trans hR
  have hGS : rS ≤ G.r := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hGQ : rQ ≤ G.r := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  obtain ⟨hQprof, -, hQin, hQout, -⟩ := hobst G hGQ
  have hsh := hshape G hGS
  have hloc := hlocal G hGG
  obtain ⟨r, hr⟩ : ∃ r, r = G.r := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log r := ⟨_, rfl⟩
  rw [← hr] at hlog hlogR hsmall hQprof hQin hQout hsh ⊢
  rw [← hℓ] at hlog hlogR hsmall hsh ⊢
  have hCSℓ : 0 < CS * ℓ := mul_pos hCS (by linarith)
  have hbig : 1000 * (CS * ℓ) + 10000 * ℓ ≤ r := by
    linarith [show 1000 * (CS + 10) * ℓ = 1000 * (CS * ℓ) + 10000 * ℓ by ring]
  have h60 : 10000 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hAin : ∀ y ∈ G.A, zdNorm y < r + CS * ℓ := fun y hy => hsh.2 hy
  have hAout : ∀ y : Z2, zdNorm y < r - CS * ℓ → y ∈ G.A := fun y hy => hsh.1 hy
  have h0norm : zdNorm (0 : Z2) = 0 := by
    have : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
    rw [← norm_toC, this, norm_zero]
  have hQfar : ∀ y : Z2, r < zdNorm y → obstQ G y = 0 := by
    intro y hy
    rw [obstQ, if_neg]
    rw [← hr, not_le]
    exact hy
  have hvac : ∀ y : Z2, r + CS * ℓ ≤ zdNorm y → G.v y = 0 := by
    intro y hy
    exact Nat.eq_zero_of_not_pos fun h => by linarith [hAin y (Deviation.mem_of_pos G y h)]
  have hUfar : ∀ y : Z2, r + CS * ℓ ≤ zdNorm y → G.U y = 0 := by
    intro y hy
    rw [Agg.U, hvac y hy]
    simp
  obtain ⟨T, hT⟩ : ∃ T : Finset Z2, T = (finite_disk (3 * r)).toFinset := ⟨_, rfl⟩
  have memT : ∀ y, y ∈ T ↔ zdNorm y ≤ 3 * r := fun y => by simp [hT]
  obtain ⟨g, hg⟩ : ∃ g : Z2 → ℝ, g = fun y => G.U y - obstQ G y := ⟨_, rfl⟩
  obtain ⟨g0, hg0⟩ : ∃ g0 : Z2 → ℝ, g0 = fun y => G.A.indicator (fun _ => (1 : ℝ)) y
      - (if y = 0 then (G.n : ℝ) else 0) - lap (obstQ G) y := ⟨_, rfl⟩
  have hgzero : ∀ y : Z2, r + CS * ℓ ≤ zdNorm y → r < zdNorm y → g y = 0 := by
    intro y h1 h2
    simp only [hg, hUfar y h1, hQfar y h2, sub_zero]
  have hlapg : ∀ y, lap g y = g0 y + ∑ d : Fin 4, (bdep G d y - bdep G d (y - step d)) := by
    intro y
    have h1 : lap g y = lap G.U y - lap (obstQ G) y := by
      rw [hg]
      exact Outer.lap_sub _ _ _
    rw [h1, lap_U_eq]
    simp only [hg0]
    ring
  -- the source lives near the circle
  have hg0in : ∀ y : Z2, zdNorm y < r - CS * ℓ - 1 → g0 y = 0 := by
    intro y hy
    have h1 := hQin y (by linarith)
    have h2 : y ∈ G.A := hAout y (by linarith)
    simp only [hg0, Set.indicator_of_mem h2, h1]
    ring
  have hg0out : ∀ y : Z2, r + CS * ℓ + 1 < zdNorm y → g0 y = 0 := by
    intro y hy
    have h1 := hQout y (by linarith)
    have h2 : y ∉ G.A := fun h => by linarith [hAin y h]
    have h3 : y ≠ 0 := by
      intro h
      rw [h, h0norm] at hy
      linarith
    simp only [hg0, Set.indicator_of_notMem h2, h1, if_neg h3]
    ring
  -- representation
  have hg0T : ∀ y ∉ T, g0 y = 0 := by
    intro y hy
    rw [memT, not_le] at hy
    exact hg0out y (by linarith)
  have hbT : ∀ d, ∀ y ∉ T, bdep G d y = 0 := by
    intro d y hy
    rw [memT, not_le] at hy
    exact bdep_zero G d fun h => by linarith [hAin y h]
  have hbT' : ∀ d, ∀ y ∉ T, bdep G d (y - step d) = 0 := by
    intro d y hy
    rw [memT, not_le] at hy
    refine bdep_zero G d fun h => ?_
    have h1 := hAin _ h
    have h2 := zdNorm_sub_le (y - step d) (-step d)
    have h3 : y - step d - -step d = y := by abel
    have h4 : zdNorm (-step d) = 1 := by
      have h5 := zdNorm_sub_comm (0 : Z2) (step d)
      rw [zero_sub, sub_zero, zdNorm_step] at h5
      exact h5
    rw [h3, h4] at h2
    linarith
  have hrep : ∀ x, g x = src g0 T x + xi G T x := by
    intro x
    refine src_add_xi G T T g g0 (fun y hy => ?_) hlapg hg0T hbT hbT' x
    rw [memT, not_le] at hy
    exact hgzero y (by linarith) (by linarith)
  have hlog6 : Real.log (6 * r) ≤ 2 * ℓ := by
    have h1 : Real.log (6 * r) ≤ Real.log (r * r) :=
      Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right (by linarith) hrpos.le)
    rw [Real.log_mul hrpos.ne' hrpos.ne', ← hℓ] at h1
    linarith
  have hxi : ∀ x, zdNorm x ≤ 3 * r → ∀ e, |xi G T (x + step e) - xi G T x| ≤ 8 * CK * CL * ℓ :=
    fun x hx e => xi_diff G T hCK hCL (by linarith) hK2 hL1 hlog6
      (fun y hy => by linarith [hAin y hy]) x hx e
  -- the strip around the circle
  have hstrip : ∀ z : Z2, r - CS * ℓ - 4 ≤ zdNorm z → zdNorm z ≤ r + CS * ℓ + 2 → ∀ e,
      |src g0 T (z + step e) - src g0 T z| ≤ C2 * ℓ := by
    intro z hz1 hz2 e
    have hzpos : 0 < zdNorm z := by linarith
    have hn := abs_le.1 (abs_norm_step_sub z e)
    have hU : |G.U (z + step e) - G.U z| ≤ CG * ((2 * CS + 20) * ℓ) := by
      obtain ⟨a, ha1, -, ha3⟩ := exists_outward z (r + CS * ℓ) hzpos hz2
      have hRℓ : ℓ ≤ (2 * CS + 20) * ℓ := le_mul_of_one_le_left (by linarith) (by linarith)
      have eR : (2 * CS + 20) * ℓ = 2 * (CS * ℓ) + 20 * ℓ := by ring
      exact hloc a z ((2 * CS + 20) * ℓ) (hlogR.trans hRℓ) (hvac a ha1) (by linarith) (by linarith) e
    have hQ : |obstQ G (z + step e) - obstQ G z| ≤ 2 * cQ + (2 * CS + 10) * ℓ := by
      have h1 := abs_le.1 (hQprof (z + step e) (by linarith))
      have h2 := abs_le.1 (hQprof z (by linarith))
      have eA : (CS + 5) * ℓ = CS * ℓ + 5 * ℓ := by ring
      have h3 := prof_sub_le (r := r) (a := (CS + 5) * ℓ) (s := zdNorm (z + step e)) (t := zdNorm z) hrpos
        (mul_nonneg (by linarith) (by linarith)) (by linarith) (by linarith) (by linarith)
      have h4 := mul_le_mul_of_nonneg_left (abs_norm_step_sub z e)
        (show 0 ≤ 2 * ((CS + 5) * ℓ) from mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))
      have h5 := abs_le.1 (h3.trans h4)
      have e5 : (2 * CS + 10) * ℓ = 2 * ((CS + 5) * ℓ) * 1 := by ring
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2]
    have hX := hxi z (by linarith) e
    have e1 := hrep (z + step e)
    have e0 := hrep z
    simp only [hg] at e1 e0
    have esrc : src g0 T (z + step e) - src g0 T z = (G.U (z + step e) - G.U z)
        - (obstQ G (z + step e) - obstQ G z) - (xi G T (z + step e) - xi G T z) := by linarith
    have eC : C2 * ℓ = CG * ((2 * CS + 20) * ℓ) + (2 * cQ * ℓ + (2 * CS + 10) * ℓ) + 8 * CK * CL * ℓ := by
      rw [hC2]
      ring
    have hcℓ : 2 * cQ ≤ 2 * cQ * ℓ := le_mul_of_one_le_right (by linarith) hlog
    have h1 := abs_le.1 hU
    have h2 := abs_le.1 hQ
    have h3 := abs_le.1 hX
    rw [esrc, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  -- inside the circle, by the maximum principle
  have hin : ∀ x : Z2, zdNorm x ≤ r - CS * ℓ - 3 → ∀ e, |src g0 T (x + step e) - src g0 T x| ≤ C2 * ℓ := by
    intro x hx e
    obtain ⟨Ω, hΩ⟩ : ∃ Ω : Finset Z2, Ω = (finite_disk (r - CS * ℓ - 3)).toFinset := ⟨_, rfl⟩
    have memΩ : ∀ y, y ∈ Ω ↔ zdNorm y ≤ r - CS * ℓ - 3 := fun y => by simp [hΩ]
    refine Outer.abs_le_of_harmonic Ω (fun y => src g0 T (y + step e) - src g0 T y) (C2 * ℓ) ?_ ?_ x
      ((memΩ x).2 hx)
    · intro w hw
      rw [memΩ] at hw
      have hn := abs_le.1 (abs_norm_step_sub w e)
      have h1 : lap (fun y => src g0 T (y + step e) - src g0 T y) w
          = lap (src g0 T) (w + step e) - lap (src g0 T) w := by
        rw [Outer.lap_sub]
        congr 1
        unfold lap
        exact Finset.sum_congr rfl fun d _ => by rw [add_right_comm]
      rw [h1, lap_src g0 T hg0T, lap_src g0 T hg0T, hg0in _ (by linarith), hg0in _ (by linarith), sub_zero]
    · intro w hw d hd
      rw [memΩ] at hw
      rw [memΩ, not_le] at hd
      have hn := abs_le.1 (abs_norm_step_sub w d)
      exact hstrip _ (by linarith) (by linarith) e
  have hunit : ∀ x, zdNorm x ≤ 3 * r → ∀ e, |g (x + step e) - g x| ≤ C1 * ℓ := by
    intro x hx e
    have hn := abs_le.1 (abs_norm_step_sub x e)
    by_cases hfar : r + CS * ℓ + 1 < zdNorm x
    · rw [hgzero x (by linarith) (by linarith), hgzero (x + step e) (by linarith) (by linarith), sub_zero,
        abs_zero]
      exact mul_nonneg hC1p.le (by linarith)
    · rw [not_lt] at hfar
      have hs : |src g0 T (x + step e) - src g0 T x| ≤ C2 * ℓ := by
        rcases le_or_gt (zdNorm x) (r - CS * ℓ - 3) with h | h
        · exact hin x h e
        · exact hstrip x (by linarith) (by linarith) e
      have h1 := abs_le.1 hs
      have h2 := abs_le.1 (hxi x hx e)
      have eC : C1 * ℓ = C2 * ℓ + 8 * CK * CL * ℓ := by
        rw [hC1]
        ring
      rw [hrep, hrep x, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the gradient bound
  have hgrad : ∀ x y : Z2, r / 3 ≤ zdNorm x → zdNorm x ≤ 2 * r → r / 3 ≤ zdNorm y → zdNorm y ≤ 2 * r →
      |G.U x - G.U y - (prof r (zdNorm x) - prof r (zdNorm y))| ≤ 2 * zdNorm (x - y) * (C1 * ℓ) + 2 * cQ := by
    intro x y hx1 hx2 hy1 hy2
    have h1 := walk_two (g := g) hrpos (show 0 ≤ C1 * ℓ from mul_nonneg hC1p.le (by linarith)) hunit x y hx2 hy2
    have h2 := abs_le.1 (hQprof x hx1)
    have h3 := abs_le.1 (hQprof y hy1)
    have h4 := abs_le.1 h1
    simp only [hg] at h4
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have h2C : 2 * C1 ≤ C := by linarith
  have h2Q : 2 * cQ ≤ C := by linarith
  refine ⟨fun x y hx1 hx2 hy1 hy2 => ?_, fun x hx1 hx2 => ?_⟩
  · refine (hgrad x y hx1 hx2 hy1 hy2).trans ?_
    have h1 : 0 ≤ zdNorm (x - y) * ℓ := mul_nonneg (zdNorm_nonneg _) (by linarith)
    have h4 := mul_le_mul_of_nonneg_right h2C h1
    calc 2 * zdNorm (x - y) * (C1 * ℓ) + 2 * cQ = 2 * C1 * (zdNorm (x - y) * ℓ) + 2 * cQ := by ring
      _ ≤ C * (zdNorm (x - y) * ℓ) + C := add_le_add h4 h2Q
      _ = C * (1 + zdNorm (x - y) * ℓ) := by ring
  · obtain ⟨hp, hh⟩ : ∃ hp, hp = max (r - zdNorm x) 0 := ⟨_, rfl⟩
    rw [← hh]
    have hh0 : 0 ≤ hp := hh ▸ le_max_right _ _
    have hprod : 0 ≤ (hp + ℓ) * ℓ := mul_nonneg (by linarith) (by linarith)
    by_cases hfar : r + CS * ℓ ≤ zdNorm x
    · have hP : prof r (zdNorm x) = 0 := by
        rw [prof, if_neg (by linarith)]
      rw [hUfar x hfar, hP, sub_zero, abs_zero]
      exact mul_nonneg hCp.le (by linarith)
    · rw [not_le] at hfar
      have hxpos : 0 < zdNorm x := by linarith
      obtain ⟨y, hy1, hy2, hy3⟩ := exists_outward x (r + CS * ℓ) hxpos (by linarith)
      have hxy : zdNorm (x - y) ≤ (CS + 4) * (hp + ℓ) := by
        have h3 : r - zdNorm x ≤ hp := hh ▸ le_max_left _ _
        have h4 : (CS + 4) * (hp + ℓ) = CS * hp + 4 * hp + CS * ℓ + 4 * ℓ := by ring
        have h5 : 0 ≤ CS * hp := mul_nonneg hCS.le hh0
        linarith
      have hUy : G.U y = 0 := hUfar y hy1
      have hPy : prof r (zdNorm y) = 0 := by
        rw [prof, if_neg (by linarith)]
      have h := hgrad x y hx1 hx2 (by linarith) (by linarith)
      rw [hUy, hPy, sub_zero, sub_zero] at h
      refine h.trans ?_
      have h1 : 2 * zdNorm (x - y) * (C1 * ℓ) ≤ 2 * C1 * (CS + 4) * ((hp + ℓ) * ℓ) := by
        have := mul_le_mul_of_nonneg_right hxy
          (show 0 ≤ 2 * C1 * ℓ from mul_nonneg (by linarith) (by linarith))
        linarith
      have h2 : 2 * C1 * (CS + 4) ≤ C := by linarith
      have h4 := mul_le_mul_of_nonneg_right h2 hprod
      linarith

end AlignedRotor.FourSectors
