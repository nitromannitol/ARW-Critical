/-
Two parts of the heat kernel lemma: the gradient as its value at time `T` minus a time integral, and the bounds
for the second differences along the heat flow.
-/
import FinalRotors.G5b

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex MeasureTheory Filter Topology

namespace G5bHeat

variable {t M : ℝ} {f g : Z2 → ℝ}

/-! ### Shifts of the kernel -/

/-- A shift moves from the function to the kernel. -/
theorem tsum_shift (t : ℝ) (f : Z2 → ℝ) (x a : Z2) :
    ∑' z, heat t z * f (x - z + a) = ∑' z, heat t (z + a) * f (x - z) := by
  rw [← (Equiv.addRight a).tsum_eq (fun z => heat t z * f (x - z + a))]
  refine tsum_congr fun z => ?_
  simp only [Equiv.coe_addRight]
  rw [show x - (z + a) + a = x - z by abel]

theorem hconv_at (t : ℝ) (f : Z2 → ℝ) (x a : Z2) :
    hconv t f (x + a) = ∑' z, heat t (z + a) * f (x - z) := by
  rw [← tsum_shift]
  exact tsum_congr fun z => by rw [sub_add_eq_add_sub]

theorem hasSum_shift (hk : heatKernelFacts) (ht : 0 ≤ t) (a : Z2) : HasSum (fun z => heat t (z + a)) 1 :=
  (Equiv.addRight a).hasSum_iff.2 (hk.2.2.1 t ht).2

theorem summable_mul (hk : heatKernelFacts) (ht : 0 ≤ t) (a : Z2) (hf : ∀ z, |f z| ≤ M) (x : Z2) :
    Summable fun z => heat t (z + a) * f (x - z) := by
  refine Summable.of_norm_bounded ((hasSum_shift hk ht a).summable.mul_right M) fun z => ?_
  have h0 := (hk.2.2.1 t ht).1 (z + a)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (hf _) h0

theorem summable_mul' (hk : heatKernelFacts) (ht : 0 ≤ t) (hf : ∀ z, |f z| ≤ M) (x a : Z2) :
    Summable fun z => heat t z * f (x - z + a) := by
  simpa using summable_mul (f := fun y => f (y + a)) hk ht 0 (fun _ => hf _) x

/-! ### The Laplacian of a gradient -/

theorem step_zero : step 0 = unitStep 0 := by
  funext k; fin_cases k <;> simp [step, unitStep]

theorem step_one : step 1 = unitStep 1 := by
  funext k; fin_cases k <;> simp [step, unitStep]

theorem step_two : step 2 = -unitStep 0 := by
  funext k; fin_cases k <;> simp [step, unitStep]

theorem step_three : step 3 = -unitStep 1 := by
  funext k; fin_cases k <;> simp [step, unitStep]

/-- `∇ Div (A + ∇g) = Δ ∇g` when `A` is solenoidal. -/
theorem gradDiv_eq (A : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ) (hA : ∀ x, divg A x = 0) (i : Fin 2) (y : Z2) :
    gradDiv (xiF A g) i y = ∑ d : Fin 4, (gradF g i (y + step d) - gradF g i y) := by
  have hdiv : ∀ w, divg (xiF A g) w = ∑ d : Fin 4, (g (w + step d) - g w) := by
    intro w
    have h := hA w
    rw [Fin.sum_univ_four, step_zero, step_one, step_two, step_three]
    simp only [divg, xiF, gradF, Fin.sum_univ_two, sub_add_cancel, ← sub_eq_add_neg] at h ⊢
    linarith
  unfold gradDiv
  rw [hdiv, hdiv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold gradF
  rw [add_right_comm y (unitStep i) (step d)]
  ring

/-- Summation by parts: the Laplacian moves to the kernel. -/
theorem hconv_laplace (hk : heatKernelFacts) (ht : 0 ≤ t) (hf : ∀ z, |f z| ≤ M) (x : Z2) :
    hconv t (fun y => ∑ d : Fin 4, (f (y + step d) - f y)) x
      = ∑' z, (∑ d : Fin 4, (heat t (z + step d) - heat t z)) * f (x - z) := by
  have h1 : ∀ a, Summable fun z => heat t z * f (x - z + a) := summable_mul' hk ht hf x
  have h2 : ∀ a, Summable fun z => heat t (z + a) * f (x - z) := fun a => summable_mul hk ht a hf x
  have h3 : Summable fun z => heat t z * f (x - z) := by simpa using h2 0
  unfold hconv
  calc ∑' z, heat t z * ∑ d : Fin 4, (f (x - z + step d) - f (x - z))
      = ∑' z, ∑ d : Fin 4, (heat t z * f (x - z + step d) - heat t z * f (x - z)) :=
        tsum_congr fun z => by rw [Finset.mul_sum]; simp only [mul_sub]
    _ = ∑ d : Fin 4, ∑' z, (heat t z * f (x - z + step d) - heat t z * f (x - z)) :=
        Summable.tsum_finsetSum fun d _ => (h1 _).sub h3
    _ = ∑ d : Fin 4, ∑' z, (heat t (z + step d) * f (x - z) - heat t z * f (x - z)) :=
        Finset.sum_congr rfl fun d _ => by
          rw [(h1 _).tsum_sub h3, (h2 _).tsum_sub h3, tsum_shift]
    _ = ∑' z, ∑ d : Fin 4, (heat t (z + step d) * f (x - z) - heat t z * f (x - z)) :=
        (Summable.tsum_finsetSum fun d _ => (h2 _).sub h3).symm
    _ = _ := tsum_congr fun z => by rw [Finset.sum_mul]; simp only [sub_mul]

/-! ### The semigroup and finite differences -/

theorem hconv_semigroup (hk : heatKernelFacts) (ht : 0 ≤ t) (hf : ∀ z, |f z| ≤ M) (x : Z2) :
    hconv (t + t) f x = hconv t (hconv t f) x := by
  have h0 := (hk.2.2.1 t ht).1
  have h1 := (hk.2.2.1 t ht).2.summable
  set F : Z2 × Z2 → ℝ := fun p => heat t p.1 * heat t p.2 * f (x - p.1 - p.2) with hF
  have H : Summable F := by
    refine Summable.of_norm_bounded ((h1.mul_of_nonneg h1 h0 h0).mul_right M) fun p => ?_
    rw [hF, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (h0 _) (h0 _))]
    exact mul_le_mul_of_nonneg_left (hf _) (mul_nonneg (h0 _) (h0 _))
  let e : Z2 × Z2 ≃ Z2 × Z2 :=
    { toFun := fun q => (q.2, q.1 - q.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := fun q => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  have He : Summable (F ∘ e) := e.summable_iff.2 H
  calc hconv (t + t) f x = ∑' z, ∑' y, (F ∘ e) (z, y) := tsum_congr fun z => by
        rw [← (hk.2.2.2 t t ht ht z).tsum_eq, ← tsum_mul_right]
        refine tsum_congr fun y => ?_
        show _ = heat t y * heat t (z - y) * f (x - y - (z - y))
        rw [show x - y - (z - y) = x - z by abel]
    _ = ∑' q, (F ∘ e) q := He.tsum_prod.symm
    _ = ∑' p, F p := e.tsum_eq F
    _ = ∑' y, ∑' w, F (y, w) := H.tsum_prod
    _ = hconv t (hconv t f) x := tsum_congr fun y => by
        unfold hconv
        rw [← tsum_mul_left]
        exact tsum_congr fun w => by rw [hF]; exact mul_assoc _ _ _

theorem hconv_add (hk : heatKernelFacts) (ht : 0 ≤ t) {N : ℝ} (hf : ∀ z, |f z| ≤ M) (hg : ∀ z, |g z| ≤ N)
    (x : Z2) : hconv t (fun y => f y + g y) x = hconv t f x + hconv t g x := by
  have h1 : Summable fun z => heat t z * f (x - z) := by simpa using summable_mul hk ht 0 hf x
  have h2 : Summable fun z => heat t z * g (x - z) := by simpa using summable_mul hk ht 0 hg x
  unfold hconv
  rw [← h1.tsum_add h2]
  exact tsum_congr fun z => by ring

theorem hconv_four (hk : heatKernelFacts) (ht : 0 ≤ t) (hf : ∀ z, |f z| ≤ M) (a b c d x : Z2) :
    hconv t (fun y => f (y + a) - f (y + b) - f (y + c) + f (y + d)) x
      = hconv t f (x + a) - hconv t f (x + b) - hconv t f (x + c) + hconv t f (x + d) := by
  have S : ∀ e, Summable fun z => heat t z * f (x - z + e) := summable_mul' hk ht hf x
  have E : ∀ e, hconv t f (x + e) = ∑' z, heat t z * f (x - z + e) := fun e => by
    rw [hconv_at, tsum_shift]
  rw [E a, E b, E c, E d, ← (S a).tsum_sub (S b), ← ((S a).sub (S b)).tsum_sub (S c),
    ← (((S a).sub (S b)).sub (S c)).tsum_add (S d)]
  exact tsum_congr fun z => by ring

theorem abs_four {a b c d N : ℝ} (ha : |a| ≤ N) (hb : |b| ≤ N) (hc : |c| ≤ N) (hd : |d| ≤ N) :
    |a - b - c + d| ≤ 4 * N := by
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]

end G5bHeat

open G5bHeat

/-- The gradient at any time `T`: its value smoothed to time `T`, less the integral of the second
differences of `ξ` along the flow. -/
theorem heatIdentity_of (hk : heatKernelFacts) : heatIdentity := by
  intro A g hA _ ⟨M, hM⟩ T hT i x
  set f : Z2 → ℝ := gradF g i with hfdef
  have hf : ∀ z, |f z| ≤ M := hM i
  have hφ : gradDiv (xiF A g) i = fun y => ∑ d : Fin 4, (f (y + step d) - f y) :=
    funext fun y => gradDiv_eq A g hA i y
  rw [hφ]
  set φ : Z2 → ℝ := fun y => ∑ d : Fin 4, (f (y + step d) - f y) with hφdef
  have hcont : ∀ z, Continuous fun s => heat s z := fun z =>
    continuous_iff_continuousAt.2 fun s => (hk.2.1 s z).continuousAt
  have hrate : ∀ z : Z2, Continuous fun s => ∑ d : Fin 4, (heat s (z + step d) - heat s z) := fun z =>
    continuous_finsetSum _ fun d _ => (hcont _).sub (hcont _)
  set F : Z2 → ℝ → ℝ := fun n s => (∑ d : Fin 4, (heat s (n + step d) - heat s n)) * f (x - n) with hF
  have hFc : ∀ n, Continuous (F n) := fun n => (hrate n).mul continuous_const
  have h3 : ∀ s : ℝ, 0 ≤ s → Summable fun z => heat s z * f (x - z) := fun s hs => by
    simpa using summable_mul hk hs 0 hf x
  have hsum : ∀ s : ℝ, 0 ≤ s → HasSum (fun n => F n s) (hconv s φ x) := fun s hs => by
    have hS : Summable fun n => F n s := by
      refine (summable_sum (s := Finset.univ) fun d (_ : d ∈ Finset.univ) =>
        (summable_mul hk hs (step d) hf x).sub (h3 s hs)).congr fun n => ?_
      simp only [hF, Finset.sum_mul, sub_mul]
    rw [hφdef, hconv_laplace hk hs hf x]
    exact hS.hasSum
  set bnd : Z2 → ℝ → ℝ := fun n s => M * ∑ d : Fin 4, (heat s (n + step d) + heat s n) with hbnd
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hf 0)
  have hB : ∀ s : ℝ, 0 ≤ s → HasSum (fun n => bnd n s) (M * ∑ _d : Fin 4, ((1 : ℝ) + 1)) := fun s hs =>
    (hasSum_sum fun d _ => (hasSum_shift hk hs (step d)).add (hk.2.2.1 s hs).2).mul_left M
  have hU : ∀ s ∈ Set.uIoc 0 T, 0 ≤ s := by
    rw [Set.uIoc_of_le hT]
    exact fun s hs => hs.1.le
  have hI : HasSum (fun n => ∫ s in (0 : ℝ)..T, F n s) (∫ s in (0 : ℝ)..T, hconv s φ x) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bnd
      (fun n => (hFc n).aestronglyMeasurable) (fun n => ae_of_all _ fun s hs => ?_)
      (ae_of_all _ fun s hs => (hB s (hU s hs)).summable) ?_ (ae_of_all _ fun s hs => hsum s (hU s hs))
    · have h0 := (hk.2.2.1 s (hU s hs)).1
      simp only [hF, hbnd, Real.norm_eq_abs, abs_mul]
      rw [mul_comm M]
      refine mul_le_mul ?_ (hf _) (abs_nonneg _)
        (Finset.sum_nonneg fun d _ => add_nonneg (h0 _) (h0 _))
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_nonneg (h0 _), abs_of_nonneg (h0 _)]
    · exact (intervalIntegrable_const (c := M * ∑ _d : Fin 4, ((1 : ℝ) + 1))).congr
        fun s hs => (hB s (hU s hs)).tsum_eq.symm
  have hint : IntervalIntegrable (fun s => hconv s φ x) volume 0 T := by
    have hmeas : AEStronglyMeasurable (fun s => hconv s φ x) (volume.restrict (Set.uIoc 0 T)) :=
      aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun (S : Finset Z2) s => ∑ n ∈ S, F n s)
        (fun S => (continuous_finsetSum S fun n _ => hFc n).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_uIoc).mono fun s hs => hsum s (hU s hs))
    have hφb : ∀ z, |φ z| ≤ ∑ _d : Fin 4, (M + M) := fun z =>
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun d _ => (abs_sub _ _).trans (add_le_add (hf _) (hf _)))
    refine (intervalIntegrable_const (c := ∑ _d : Fin 4, (M + M))).mono_fun' hmeas ?_
    refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs => ?_
    exact abs_hconv_le hk (hU s hs) hφb x
  refine ⟨hint, ?_⟩
  have hterm : ∀ n, ∫ s in (0 : ℝ)..T, F n s = heat T n * f (x - n) - heat 0 n * f (x - n) := fun n => by
    rw [hF, intervalIntegral.integral_mul_const, ← sub_mul]
    congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hk.2.1 s n)
      ((hrate n).intervalIntegrable _ _)
  have h0 : HasSum (fun n => heat 0 n * f (x - n)) (f x) := by
    have h := hasSum_single (f := fun n => heat 0 n * f (x - n)) 0 fun n hn => by
      rw [hk.1, if_neg hn, zero_mul]
    rwa [hk.1, if_pos rfl, one_mul, sub_zero] at h
  have h4 : HasSum (fun n => ∫ s in (0 : ℝ)..T, F n s) (hconv T f x - f x) := by
    simp only [hterm]
    exact (h3 T hT).hasSum.sub h0
  rw [hI.unique h4]
  ring

/-- The second differences along the flow are bounded, and after time `2` they gain a factor `1/s`. -/
theorem heatSecond_of (hk : heatKernelFacts) (hd : heatDiff) : heatSecond := by
  obtain ⟨Cd, hCd⟩ := hd
  refine ⟨max 4 (4 * max Cd 0), fun ξ hξ i x => ?_⟩
  have hgd : ∀ y, gradDiv ξ i y = ∑ j : Fin 2, (ξ j (y + unitStep i) - ξ j (y + (unitStep i - unitStep j))
      - ξ j (y + 0) + ξ j (y + -unitStep j)) := fun y => by
    simp only [gradDiv, divg, add_zero, ← add_sub_assoc, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hφ : ∀ y, |gradDiv ξ i y| ≤ 4 := fun y => by
    rw [hgd]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => abs_four (hξ j _) (hξ j _) (hξ j _) (hξ j _)).trans ?_
    norm_num
  refine ⟨fun s hs => (abs_hconv_le hk hs hφ x).trans (le_max_left _ _), fun s M hs hM => ?_⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ s = t + t := ⟨s / 2, by linarith, by ring⟩
  rw [show (t + t) / 2 = t by ring] at hM
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 0)
  set u : Fin 2 → Z2 → ℝ := fun j => hconv t (ξ j) with hu
  set Φ : Fin 2 → Z2 → ℝ := fun j y => u j (y + unitStep i) - u j (y + (unitStep i - unitStep j))
    - u j (y + 0) + u j (y + -unitStep j) with hΦ
  have hΦb : ∀ j y, |Φ j y| ≤ 4 * M := fun j y => abs_four (hM _ _) (hM _ _) (hM _ _) (hM _ _)
  have hfirst : hconv t (gradDiv ξ i) = fun y => Φ 0 y + Φ 1 y := by
    funext y
    set q : Fin 2 → Z2 → ℝ := fun j z => ξ j (z + unitStep i) - ξ j (z + (unitStep i - unitStep j))
      - ξ j (z + 0) + ξ j (z + -unitStep j) with hq
    have hqb : ∀ j z, |q j z| ≤ 4 * (1 / 2) := fun j z => abs_four (hξ j _) (hξ j _) (hξ j _) (hξ j _)
    have e : gradDiv ξ i = fun z => q 0 z + q 1 z := funext fun z => by rw [hgd, Fin.sum_univ_two]
    rw [e, hconv_add hk ht.le (hqb 0) (hqb 1)]
    simp only [hq, hΦ, hu]
    rw [hconv_four hk ht.le (hξ 0), hconv_four hk ht.le (hξ 1)]
  -- one component: the kernel carries a second difference
  have hpart : ∀ j, |hconv t (Φ j) x| ≤ max Cd 0 / t * M := by
    intro j
    set K : Z2 → ℝ := fun z => heat t (z + unitStep i) - heat t (z + (unitStep i - unitStep j))
      - heat t (z + 0) + heat t (z + -unitStep j) with hK
    set D : Z2 → ℝ := fun w => heat t (w + unitStep i + unitStep j) - heat t (w + unitStep i)
      - heat t (w + unitStep j) + heat t w with hD
    have hKD : ∀ z, K z = D (z + -unitStep j) := fun z => by
      simp only [hK, hD]
      rw [show z + -unitStep j + unitStep i + unitStep j = z + unitStep i by abel,
        show z + -unitStep j + unitStep i = z + (unitStep i - unitStep j) by abel,
        show z + -unitStep j + unitStep j = z + 0 by abel]
    obtain ⟨hDs, hDle⟩ := (hCd t ht i).2 j
    have hKs : Summable fun z => |K z| := by
      refine ((Equiv.addRight (-unitStep j)).summable_iff.2 hDs).congr fun z => ?_
      rw [hKD]
      rfl
    have hKle : ∑' z, |K z| ≤ max Cd 0 / t := by
      have e : ∑' z, |K z| = ∑' w, |D w| := by
        rw [← (Equiv.addRight (-unitStep j)).tsum_eq (fun w => |D w|)]
        exact tsum_congr fun z => by rw [hKD]; rfl
      rw [e]
      exact hDle.trans (div_le_div_of_nonneg_right (le_max_left _ _) ht.le)
    have hub : ∀ z, |u j z| ≤ M := hM j
    have h1 : ∀ a, Summable fun z => heat t (z + a) * u j (x - z) := fun a =>
      summable_mul hk ht.le a hub x
    have e : hconv t (Φ j) x = ∑' z, K z * u j (x - z) := by
      simp only [hΦ]
      rw [hconv_four hk ht.le hub, hconv_at, hconv_at, hconv_at, hconv_at, ← (h1 _).tsum_sub (h1 _),
        ← ((h1 _).sub (h1 _)).tsum_sub (h1 _), ← (((h1 _).sub (h1 _)).sub (h1 _)).tsum_add (h1 _)]
      exact tsum_congr fun z => by simp only [hK]; ring
    rw [e, ← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded (hKs.hasSum.mul_right M) fun z => ?_).trans
      (mul_le_mul_of_nonneg_right hKle hM0)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hub _) (abs_nonneg _)
  rw [hconv_semigroup hk ht.le hφ x, hfirst, hconv_add hk ht.le (hΦb 0) (hΦb 1)]
  refine (abs_add_le _ _).trans ((add_le_add (hpart 0) (hpart 1)).trans ?_)
  have e : max Cd 0 / t * M + max Cd 0 / t * M = 4 * max Cd 0 / (t + t) * M := by
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) (by linarith)) hM0

end FinalRotors

#print axioms FinalRotors.heatIdentity_of
#print axioms FinalRotors.heatSecond_of
