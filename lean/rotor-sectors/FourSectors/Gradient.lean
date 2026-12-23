import FourSectors.Statements

/-!
Gradient and profile of the odometer in the annulus `r / 3 ≤ |x| ≤ 2 r`.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter

namespace GradientAux

/-! ### The plane -/

private theorem norm_toC_eq (y : Z2) : ‖toC y‖ = zdNorm y := WeakEst.norm_toC y

private theorem toC_add (x y : Z2) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

private theorem toC_sub (x y : Z2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

theorem zdNorm_nonneg (x : Z2) : 0 ≤ zdNorm x := Real.sqrt_nonneg _

theorem zdNorm_sq (x : Z2) : zdNorm x ^ 2 = (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 := by
  rw [zdNorm, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]

theorem zdNorm_sub_le (x y : Z2) : zdNorm (x - y) ≤ zdNorm x + zdNorm y := by
  rw [← norm_toC_eq, ← norm_toC_eq, ← norm_toC_eq, toC_sub]
  exact norm_sub_le _ _

theorem zdNorm_sub_comm (x y : Z2) : zdNorm (x - y) = zdNorm (y - x) := by
  rw [← norm_toC_eq, ← norm_toC_eq, toC_sub, toC_sub, norm_sub_rev]

private theorem zdNorm_step (d : Fin 4) : zdNorm (step d) = 1 := by
  have h : zdNorm (step d) ^ 2 = 1 := by
    rw [zdNorm_sq]
    fin_cases d <;> simp [step]
  nlinarith [zdNorm_nonneg (step d), h]

theorem abs_coord_le (x : Z2) (i : Fin 2) : |(x i : ℝ)| ≤ zdNorm x := by
  refine abs_le_of_sq_le_sq ?_ (zdNorm_nonneg x)
  rw [zdNorm_sq]
  fin_cases i
  · simp [sq_nonneg]
  · simp [sq_nonneg]

/-- A function with small unit differences in a disk, along one coordinate. -/
theorem walk_nat {g : Z2 → ℝ} {R B : ℝ} (h : ∀ z, zdNorm z ≤ R → ∀ d, |g (z + step d) - g z| ≤ B)
    (i : Fin 2) (z : Z2) (h0 : zdNorm z ≤ R) (n : ℕ) (h1 : zdNorm (z + Pi.single i (n : ℤ)) ≤ R) :
    |g (z + Pi.single i (n : ℤ)) - g z| ≤ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hw : zdNorm (z + Pi.single i (n : ℤ)) ≤ R := by
      have hR : 0 ≤ R := (zdNorm_nonneg z).trans h0
      refine le_of_sq_le_sq ?_ hR
      have e0 : zdNorm z ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (zdNorm_nonneg _) h0 2
      have e1 := pow_le_pow_left₀ (zdNorm_nonneg _) h1 2
      rw [zdNorm_sq] at e0 e1 ⊢
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      fin_cases i
      · simp only [Fin.zero_eta, Pi.add_apply, Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true,
          Pi.single_eq_of_ne, add_zero, Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one] at e1 ⊢
        push_cast at e1 ⊢
        rcases le_or_gt 0 (2 * (z 0 : ℝ) + n) with hc | hc
        · nlinarith
        · nlinarith
      · simp only [Fin.mk_one, Pi.add_apply, Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
          Pi.single_eq_of_ne, add_zero, Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one] at e1 ⊢
        push_cast at e1 ⊢
        rcases le_or_gt 0 (2 * (z 1 : ℝ) + n) with hc | hc
        · nlinarith
        · nlinarith
    obtain ⟨d, hd⟩ : ∃ d : Fin 4, step d = Pi.single i 1 := by
      fin_cases i
      · exact ⟨0, by ext j; fin_cases j <;> simp [step]⟩
      · exact ⟨1, by ext j; fin_cases j <;> simp [step]⟩
    have e : z + Pi.single i ((n + 1 : ℕ) : ℤ) = z + Pi.single i (n : ℤ) + step d := by
      rw [hd, add_assoc, ← Pi.single_add, Nat.cast_add, Nat.cast_one]
    have h2 := h _ hw d
    rw [← e] at h2
    have h3 := ih hw
    have h4 := abs_sub_le (g (z + Pi.single i ((n + 1 : ℕ) : ℤ))) (g (z + Pi.single i (n : ℤ))) (g z)
    push_cast at h2 h4 ⊢
    linarith

theorem walk_int {g : Z2 → ℝ} {R B : ℝ} (h : ∀ z, zdNorm z ≤ R → ∀ d, |g (z + step d) - g z| ≤ B)
    (i : Fin 2) (z : Z2) (k : ℤ) (h0 : zdNorm z ≤ R) (h1 : zdNorm (z + Pi.single i k) ≤ R) :
    |g (z + Pi.single i k) - g z| ≤ |(k : ℝ)| * B := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [Int.cast_natCast, Nat.abs_cast]
    exact walk_nat h i z h0 n h1
  · have e : z + Pi.single i (-(n : ℤ)) + Pi.single i (n : ℤ) = z := by
      rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]
    have := walk_nat h i _ h1 n (by rw [e]; exact h0)
    rw [e, abs_sub_comm] at this
    rwa [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]

/-- Two points of the annulus are joined along two coordinate segments inside the disk of radius `3 r`. -/
theorem walk_two {g : Z2 → ℝ} {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (h : ∀ z, zdNorm z ≤ 3 * r → ∀ d, |g (z + step d) - g z| ≤ B) (x y : Z2)
    (hx : zdNorm x ≤ 2 * r) (hy : zdNorm y ≤ 2 * r) :
    |g x - g y| ≤ 2 * zdNorm (x - y) * B := by
  set c : Z2 := x + Pi.single 0 (y 0 - x 0) with hc
  have hc0 : c 0 = y 0 := by simp [hc]
  have hc1 : c 1 = x 1 := by simp [hc]
  have hcn : zdNorm c ≤ 3 * r := by
    refine le_of_sq_le_sq ?_ (by linarith)
    have ex := pow_le_pow_left₀ (zdNorm_nonneg x) hx 2
    have ey := pow_le_pow_left₀ (zdNorm_nonneg y) hy 2
    rw [zdNorm_sq] at ex ey
    rw [zdNorm_sq, hc0, hc1]
    nlinarith [sq_nonneg ((y 1 : ℝ)), sq_nonneg ((x 0 : ℝ))]
  have hyc : c + Pi.single 1 (y 1 - x 1) = y := by
    ext j
    fin_cases j
    · simp [hc0]
    · simp [hc1]
  have h1 := walk_int h 0 x (y 0 - x 0) (by linarith) hcn
  have h2 := walk_int h 1 c (y 1 - x 1) hcn (by rw [hyc]; linarith)
  rw [← hc] at h1
  rw [hyc] at h2
  have k0 := abs_coord_le (y - x) 0
  have k1 := abs_coord_le (y - x) 1
  rw [zdNorm_sub_comm y x] at k0 k1
  simp only [Pi.sub_apply] at k0 k1
  have h3 := abs_sub_le (g y) (g c) (g x)
  rw [abs_sub_comm (g x)]
  have h4 := mul_le_mul_of_nonneg_right k0 hB
  have h5 := mul_le_mul_of_nonneg_right k1 hB
  linarith

/-! ### The departures -/

/-- Departures in direction `d` minus a quarter of the departures. -/
noncomputable def bdep (G : Agg) (d : Fin 4) (y : Z2) : ℝ := (dep d (G.v y) : ℝ) - G.U y

theorem abs_bdep_le (G : Agg) (d : Fin 4) (y : Z2) : |bdep G d y| ≤ 1 := by
  have h : -3 ≤ 4 * dep d (G.v y) - (G.v y : ℤ) ∧ 4 * dep d (G.v y) - (G.v y : ℤ) ≤ 3 := by
    unfold dep
    fin_cases d <;> simp <;> omega
  have h1 : (-3 : ℝ) ≤ 4 * (dep d (G.v y) : ℝ) - (G.v y : ℝ) := by exact_mod_cast h.1
  have h2 : 4 * (dep d (G.v y) : ℝ) - (G.v y : ℝ) ≤ 3 := by exact_mod_cast h.2
  rw [bdep, Agg.U, abs_le]
  constructor <;> linarith

theorem bdep_zero (G : Agg) (d : Fin 4) {y : Z2} (hy : y ∉ G.A) : bdep G d y = 0 := by
  have hv : G.v y = 0 := Nat.eq_zero_of_not_pos fun h => hy (Deviation.mem_of_pos G y h)
  rw [bdep, Agg.U, hv]
  fin_cases d <;> simp [dep]

theorem U_zero (G : Agg) {y : Z2} (hy : y ∉ G.A) : G.U y = 0 := by
  have hv : G.v y = 0 := Nat.eq_zero_of_not_pos fun h => hy (Deviation.mem_of_pos G y h)
  rw [Agg.U, hv]
  simp

theorem sum_bdep (G : Agg) (y : Z2) : ∑ d : Fin 4, bdep G d y = 0 := by
  have h : ∑ d : Fin 4, (dep d (G.v y) : ℝ) = (G.v y : ℝ) := by
    exact_mod_cast sum_dep (G.v y : ℤ)
  unfold bdep
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Agg.U]
  ring

theorem lap_U_eq (G : Agg) (x : Z2) :
    lap G.U x = G.A.indicator (fun _ => (1 : ℝ)) x - (if x = 0 then (G.n : ℝ) else 0)
      + ∑ d : Fin 4, (bdep G d x - bdep G d (x - step d)) := by
  have h := AggregateInflow_holds G.n G.A G.v G.isAgg x
  unfold inflow at h
  have h' := congrArg (fun m : ℤ => (m : ℝ)) h
  have hind : ((G.A.indicator (fun _ => (1 : ℤ)) x : ℤ) : ℝ) = G.A.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ G.A <;> simp [hx]
  push_cast [hind] at h'
  have hre : ∑ d : Fin 4, G.U (x - step d) = ∑ d : Fin 4, G.U (x + step d) := by
    simp only [Fin.sum_univ_four, Harmonic.sub_step0, Harmonic.sub_step1, Harmonic.sub_step2,
      Harmonic.sub_step3]
    ring
  have h4 : (G.v x : ℝ) = 4 * G.U x := by
    rw [Agg.U]
    ring
  rw [Finset.sum_sub_distrib, sum_bdep]
  unfold bdep
  rw [Finset.sum_sub_distrib, hre]
  unfold lap
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

private theorem eventually_large (CS : ℝ) (hCS : 0 < CS) (R : ℝ) : ∀ᶠ r : ℝ in atTop,
    R ≤ r ∧ 60 ≤ r ∧ 1 ≤ Real.log r ∧ CS * Real.log r ≤ r / 6 := by
  have h1 := Real.isLittleO_log_id_atTop.def (c := 1 / (6 * CS)) (by positivity)
  filter_upwards [h1, eventually_ge_atTop R, eventually_ge_atTop 60,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with r hr hR h60 hlog
  refine ⟨hR, h60, hlog, ?_⟩
  rw [Real.norm_of_nonneg (by linarith), id, Real.norm_of_nonneg (by linarith)] at hr
  have h2 := mul_le_mul_of_nonneg_left hr hCS.le
  have h3 : CS * (1 / (6 * CS) * r) = r / 6 := by field_simp
  linarith

end GradientAux

open GradientAux

set_option maxHeartbeats 800000 in
theorem gradient_of (hS : ShapeLog) (hQ : ObstQ) (hK : KernelDiff) (hL : LatticeSums) : CoarseGradient := by
  classical
  obtain ⟨CS, rS, hCS, -, hshape⟩ := hS
  obtain ⟨cQ, rQ, hcQ, hobst⟩ := hQ
  obtain ⟨CK, hCK, hK1, hK2, -⟩ := hK
  obtain ⟨CL, hCL, hL1, -, -, hL4⟩ := hL
  set C1 : ℝ := 2 * CK * (1 + cQ) * CL * (2 * CS + 3) + 8 * CK * CL with hC1
  have hC1p : 0 < C1 := by positivity
  set C : ℝ := 2 * C1 * (CS + 4) + 2 * C1 + 2 * cQ + 1 with hC
  have hCp : 0 < C := by positivity
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (eventually_large CS hCS (max rS rQ))
  refine ⟨C, r₀, hCp, fun G hG => ?_⟩
  obtain ⟨hR, h60, hlog, hsmall⟩ := hr₀ G.r hG
  have hGS : rS ≤ G.r := (le_max_left _ _).trans hR
  have hGQ : rQ ≤ G.r := (le_max_right _ _).trans hR
  obtain ⟨hQprof, -, hQin, hQout, hQb⟩ := hobst G hGQ
  set r := G.r with hr
  set ℓ := Real.log r with hℓ
  have hrpos : 0 < r := by linarith
  have hBb : 0 < CS * ℓ := by positivity
  have hsh := hshape G hGS
  rw [← hr, ← hℓ] at hsh
  have hAin : ∀ y ∈ G.A, zdNorm y < r + CS * ℓ := fun y hy => hsh.2 hy
  have hAout : ∀ y : Z2, zdNorm y < r - CS * ℓ → y ∈ G.A := fun y hy => hsh.1 hy
  have hfin : ∀ R : ℝ, {y : Z2 | zdNorm y ≤ R}.Finite := by
    intro R
    refine ((Set.finite_Icc (fun _ : Fin 2 => -⌈R⌉) (fun _ => ⌈R⌉))).subset fun y hy => ?_
    have h : ∀ i, -⌈R⌉ ≤ y i ∧ y i ≤ ⌈R⌉ := by
      intro i
      have h1 := abs_le.1 ((abs_coord_le y i).trans (hy.trans (Int.le_ceil R)))
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  set T : Finset Z2 := (hfin (3 * r)).toFinset with hT
  have memT : ∀ y, y ∈ T ↔ zdNorm y ≤ 3 * r := fun y => by simp [hT]
  -- the difference of the odometer and the obstacle
  set g : Z2 → ℝ := fun y => G.U y - obstQ G y with hg
  set g0 : Z2 → ℝ := fun y => G.A.indicator (fun _ => (1 : ℝ)) y - (if y = 0 then (G.n : ℝ) else 0)
    - lap (obstQ G) y with hg0
  have hgsupp : ∀ y : Z2, 2 * r < zdNorm y → g y = 0 := by
    intro y hy
    have hA : y ∉ G.A := fun h => by linarith [hAin y h]
    have hQ0 : obstQ G y = 0 := by
      rw [obstQ, if_neg]
      rw [not_le]
      linarith
    simp only [hg, U_zero G hA, hQ0, sub_zero]
  have hlapg : ∀ y, lap g y = g0 y + ∑ d : Fin 4, (bdep G d y - bdep G d (y - step d)) := by
    intro y
    have h1 : lap g y = lap G.U y - lap (obstQ G) y := Outer.lap_sub _ _ _
    rw [h1, lap_U_eq]
    simp only [hg0]
    ring
  have hg0supp : ∀ y, g0 y ≠ 0 → r - (CS * ℓ + 1) ≤ zdNorm y ∧ zdNorm y ≤ r + (CS * ℓ + 1) := by
    intro y hy
    constructor
    · by_contra hcon
      rw [not_le] at hcon
      have h1 := hQin y (by linarith)
      have h2 : y ∈ G.A := hAout y (by linarith)
      apply hy
      simp only [hg0, Set.indicator_of_mem h2, h1]
      ring
    · by_contra hcon
      rw [not_le] at hcon
      have h1 := hQout y (by linarith)
      have h2 : y ∉ G.A := fun h => by linarith [hAin y h]
      have h3 : y ≠ 0 := by
        intro h
        rw [h] at hcon
        have h0 : zdNorm (0 : Z2) = 0 := by
          rw [← norm_toC_eq]
          have : toC (0 : Z2) = 0 := by
            apply Complex.ext <;> simp [toC]
          rw [this, norm_zero]
        linarith
      apply hy
      simp only [hg0, Set.indicator_of_notMem h2, h1, if_neg h3]
      ring
  have hg0b : ∀ y, |g0 y| ≤ 1 + cQ := by
    intro y
    by_cases hy : y = 0
    · have h0 : zdNorm (0 : Z2) = 0 := by
        rw [← norm_toC_eq]
        have : toC (0 : Z2) = 0 := by
          apply Complex.ext <;> simp [toC]
        rw [this, norm_zero]
      have h1 := hQin 0 (by rw [h0]; linarith)
      have h2 : (0 : Z2) ∈ G.A := hAout 0 (by rw [h0]; linarith)
      have h3 : g0 y = 0 := by
        simp only [hg0, hy, Set.indicator_of_mem h2, h1, if_true]
        ring
      rw [h3, abs_zero]
      linarith
    · have h1 := abs_le.1 (hQb y hy)
      have h2 : 0 ≤ G.A.indicator (fun _ => (1 : ℝ)) y ∧ G.A.indicator (fun _ => (1 : ℝ)) y ≤ 1 := by
        by_cases h : y ∈ G.A <;> simp [h]
      simp only [hg0, if_neg hy, sub_zero]
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- representation
  have hrep : ∀ x, g x = ∑ y ∈ T, (potentialKernel 2 (x - y) * g0 y
      + ∑ d : Fin 4, (potentialKernel 2 (x - y) - potentialKernel 2 (x - y - step d)) * bdep G d y) := by
    intro x
    set S : Finset Z2 := (hfin (2 * r)).toFinset with hSdef
    have h := Harmonic.kernel_representation g S (fun y hy => hgsupp y (by
      rw [hSdef, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hy
      exact hy)) x
    have hg0T : ∀ y ∉ T, g0 y = 0 := by
      intro y hy
      rw [memT, not_le] at hy
      by_contra hc
      have := (hg0supp y hc).2
      linarith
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
    rw [← h, Finset.sum_add_distrib, Finset.sum_comm,
      tsum_eq_sum (s := T) fun y hy => by rw [hg0T y hy, mul_zero]]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [(s1 d).tsum_sub (s2 d), hshift d, ← (s1 d).tsum_sub (s3 d),
      tsum_eq_sum (s := T) fun y hy => by rw [hbT d y hy, mul_zero, mul_zero, sub_zero]]
    exact Finset.sum_congr rfl fun y _ => by ring
  -- unit differences
  have hunit : ∀ x, zdNorm x ≤ 3 * r → ∀ e, |g (x + step e) - g x| ≤ C1 * ℓ ^ 2 := by
    intro x hx e
    have hdiff : g (x + step e) - g x
        = (∑ y ∈ T, latticeDiff (step e) (potentialKernel 2) (x - y) * g0 y)
          + ∑ d : Fin 4, ∑ y ∈ T,
              latticeDiff (step d) (latticeDiff (step e) (potentialKernel 2)) (x - y - step d) * bdep G d y := by
      rw [hrep, hrep x, ← Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
      congr 1
      · rw [latticeDiff, show x + step e - y = x - y + step e by abel]
        ring
      · refine Finset.sum_congr rfl fun d _ => ?_
        have e1 : x - y - step d + step d = x - y := by abel
        have e2 : x + step e - y = x - y + step e := by abel
        have e3 : x + step e - y - step d = x - y - step d + step e := by abel
        simp only [latticeDiff]
        rw [e1, e3, e2]
        ring
    have hlog6 : Real.log (6 * r) ≤ 2 * ℓ := by
      have h1 : Real.log (6 * r) ≤ Real.log (r * r) :=
        Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right (by linarith) hrpos.le)
      rw [Real.log_mul hrpos.ne' hrpos.ne', ← hℓ] at h1
      linarith
    have hfirst : |∑ y ∈ T, latticeDiff (step e) (potentialKernel 2) (x - y) * g0 y|
        ≤ 2 * CK * (1 + cQ) * CL * (2 * CS + 3) * ℓ ^ 2 := by
      set S0 := T.filter fun y => g0 y ≠ 0 with hS0
      have h1 : ∑ y ∈ T, latticeDiff (step e) (potentialKernel 2) (x - y) * g0 y
          = ∑ y ∈ S0, latticeDiff (step e) (potentialKernel 2) (x - y) * g0 y := by
        rw [hS0, Finset.sum_filter_of_ne]
        intro y _ hy
        exact right_ne_zero_of_mul hy
      have h2 := hL4 S0 x (r - (CS * ℓ + 1)) (2 * (CS * ℓ + 1)) (6 * r) (by positivity) (by linarith)
        (fun y hy => by
          rw [hS0, Finset.mem_filter] at hy
          obtain ⟨g1, g2⟩ := hg0supp y hy.2
          refine ⟨g1, by linarith, ?_⟩
          have := zdNorm_sub_le y x
          linarith)
      have h3 : ∀ y ∈ S0, |latticeDiff (step e) (potentialKernel 2) (x - y) * g0 y|
          ≤ CK * (1 + cQ) * (1 + zdNorm (y - x))⁻¹ := by
        intro y _
        have k := hK1 e (x - y)
        rw [zdNorm_sub_comm] at k
        rw [abs_mul]
        have := mul_le_mul k (hg0b y) (abs_nonneg _)
          (div_nonneg hCK.le (by linarith [zdNorm_nonneg (y - x)]))
        refine this.trans_eq ?_
        rw [div_eq_mul_inv]
        ring
      rw [h1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h3).trans ?_)
      rw [← Finset.mul_sum]
      have h4 : 2 * (CS * ℓ + 1) + 1 ≤ (2 * CS + 3) * ℓ := by
        have : (2 * CS + 3) * ℓ = 2 * (CS * ℓ) + 3 * ℓ := by ring
        linarith
      have h5 : CL * (2 * (CS * ℓ + 1) + 1) * Real.log (6 * r) ≤ CL * ((2 * CS + 3) * ℓ) * (2 * ℓ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h4 hCL.le) hlog6 (Real.log_nonneg (by linarith))
          (by positivity)
      have h6 := mul_le_mul_of_nonneg_left (h2.trans h5) (show 0 ≤ CK * (1 + cQ) by positivity)
      refine h6.trans_eq ?_
      ring
    have hsecond : ∀ d : Fin 4, |∑ y ∈ T,
        latticeDiff (step d) (latticeDiff (step e) (potentialKernel 2)) (x - y - step d) * bdep G d y|
        ≤ 2 * CK * CL * ℓ := by
      intro d
      set SA := T.filter fun y => y ∈ G.A with hSA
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
        have h3 := hAin y hy.2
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
      have h4 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hlog6 hCL.le)) hCK.le
      refine h4.trans_eq ?_
      ring
    have hsum : |∑ d : Fin 4, ∑ y ∈ T,
        latticeDiff (step d) (latticeDiff (step e) (potentialKernel 2)) (x - y - step d) * bdep G d y|
        ≤ 8 * CK * CL * ℓ ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d _ => hsecond d).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : ℓ ≤ ℓ ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_left (by linarith) hlog
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 8 * CK * CL by positivity)
      push_cast
      linarith
    rw [hdiff]
    refine (abs_add_le _ _).trans ((add_le_add hfirst hsum).trans_eq ?_)
    rw [hC1]
    ring
  -- the gradient bound
  have hgrad : ∀ x y : Z2, r / 3 ≤ zdNorm x → zdNorm x ≤ 2 * r → r / 3 ≤ zdNorm y → zdNorm y ≤ 2 * r →
      |G.U x - G.U y - (prof r (zdNorm x) - prof r (zdNorm y))| ≤ 2 * zdNorm (x - y) * (C1 * ℓ ^ 2) + 2 * cQ := by
    intro x y hx1 hx2 hy1 hy2
    have h1 := walk_two (g := g) hrpos (show 0 ≤ C1 * ℓ ^ 2 by positivity) hunit x y hx2 hy2
    have h2 := abs_le.1 (hQprof x hx1)
    have h3 := abs_le.1 (hQprof y hy1)
    have h4 := abs_le.1 h1
    simp only [hg] at h4
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  refine ⟨fun x y hx1 hx2 hy1 hy2 => ?_, fun x hx1 hx2 => ?_⟩
  · refine (hgrad x y hx1 hx2 hy1 hy2).trans ?_
    have h1 : 0 ≤ zdNorm (x - y) * ℓ ^ 2 := mul_nonneg (zdNorm_nonneg _) (sq_nonneg _)
    have h2 : 2 * C1 ≤ C := by
      have : 0 ≤ 2 * C1 * (CS + 4) := by positivity
      rw [hC]
      linarith
    have h3 : 2 * cQ ≤ C := by
      have : 0 ≤ 2 * C1 * (CS + 4) := by positivity
      rw [hC]
      linarith
    have h4 := mul_le_mul_of_nonneg_right h2 h1
    calc 2 * zdNorm (x - y) * (C1 * ℓ ^ 2) + 2 * cQ = 2 * C1 * (zdNorm (x - y) * ℓ ^ 2) + 2 * cQ := by ring
      _ ≤ C * (zdNorm (x - y) * ℓ ^ 2) + C := add_le_add h4 h3
      _ = C * (1 + zdNorm (x - y) * ℓ ^ 2) := by ring
  · set hp := max (r - zdNorm x) 0 with hh
    have hh0 : 0 ≤ hp := le_max_right _ _
    have hrhs : 0 ≤ C * (1 + (hp + ℓ) * ℓ ^ 2) := by
      have : 0 ≤ (hp + ℓ) * ℓ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      exact mul_nonneg hCp.le (by linarith)
    by_cases hfar : r + CS * ℓ ≤ zdNorm x
    · have hA : x ∉ G.A := fun h => by linarith [hAin x h]
      have hP : prof r (zdNorm x) = 0 := by
        rw [prof, if_neg (by linarith)]
      rw [U_zero G hA, hP, sub_zero, abs_zero]
      exact hrhs
    · rw [not_le] at hfar
      have hxpos : 0 < zdNorm x := by linarith
      set s := (r + CS * ℓ + 2) / zdNorm x with hs
      set y : Z2 := ![round (s * (x 0 : ℝ)), round (s * (x 1 : ℝ))] with hydef
      have hs1 : 1 ≤ s := by
        rw [hs, one_le_div hxpos]
        linarith
      have hclose : ‖toC y - (s : ℂ) * toC x‖ ≤ 1 := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have h0 := abs_sub_round (s * (x 0 : ℝ))
        have h1 := abs_sub_round (s * (x 1 : ℝ))
        rw [abs_sub_comm] at h0 h1
        have e0 : (toC y - (s : ℂ) * toC x).re = (round (s * (x 0 : ℝ)) : ℝ) - s * (x 0 : ℝ) := by
          simp [toC, hydef]
        have e1 : (toC y - (s : ℂ) * toC x).im = (round (s * (x 1 : ℝ)) : ℝ) - s * (x 1 : ℝ) := by
          simp [toC, hydef]
        rw [e0, e1]
        linarith
      have hsx : ‖(s : ℂ) * toC x‖ = r + CS * ℓ + 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_toC_eq, hs,
          div_mul_cancel₀ _ hxpos.ne']
      have hylow : r + CS * ℓ ≤ zdNorm y := by
        have h := norm_sub_norm_le ((s : ℂ) * toC x) (toC y)
        rw [hsx, norm_sub_rev, norm_toC_eq] at h
        linarith
      have hyup : zdNorm y ≤ 2 * r := by
        have h := norm_sub_norm_le (toC y) ((s : ℂ) * toC x)
        rw [hsx, norm_toC_eq] at h
        linarith
      have hxy : zdNorm (x - y) ≤ (CS + 4) * (hp + ℓ) := by
        have h1 : ‖(s : ℂ) * toC x - toC x‖ = r + CS * ℓ + 2 - zdNorm x := by
          rw [show (s : ℂ) * toC x - toC x = ((s - 1 : ℝ) : ℂ) * toC x by push_cast; ring, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_toC_eq, sub_mul, one_mul, hs,
            div_mul_cancel₀ _ hxpos.ne']
        have h2 : zdNorm (x - y) ≤ 1 + (r + CS * ℓ + 2 - zdNorm x) := by
          rw [zdNorm_sub_comm, ← norm_toC_eq, toC_sub]
          have := norm_sub_le_norm_sub_add_norm_sub (toC y) ((s : ℂ) * toC x) (toC x)
          linarith
        have h3 : r - zdNorm x ≤ hp := le_max_left _ _
        have h4 : (CS + 4) * (hp + ℓ) = CS * hp + 4 * hp + CS * ℓ + 4 * ℓ := by ring
        have h5 : 0 ≤ CS * hp := mul_nonneg hCS.le hh0
        linarith
      have hUy : G.U y = 0 := U_zero G fun h => by linarith [hAin y h]
      have hPy : prof r (zdNorm y) = 0 := by
        rw [prof, if_neg (by linarith)]
      have h := hgrad x y hx1 hx2 (by linarith) hyup
      rw [hUy, hPy, sub_zero, sub_zero] at h
      refine h.trans ?_
      have h1 : 2 * zdNorm (x - y) * (C1 * ℓ ^ 2) ≤ 2 * C1 * (CS + 4) * ((hp + ℓ) * ℓ ^ 2) := by
        have := mul_le_mul_of_nonneg_right hxy (show 0 ≤ 2 * C1 * ℓ ^ 2 by positivity)
        linarith
      have h2 : 2 * C1 * (CS + 4) ≤ C := by
        rw [hC]
        linarith
      have h3 : 2 * cQ ≤ C := by
        have : 0 ≤ 2 * C1 * (CS + 4) := by positivity
        rw [hC]
        linarith
      have h4 := mul_le_mul_of_nonneg_right h2
        (show 0 ≤ (hp + ℓ) * ℓ ^ 2 from mul_nonneg (by linarith) (sq_nonneg _))
      linarith

end AlignedRotor.FourSectors
