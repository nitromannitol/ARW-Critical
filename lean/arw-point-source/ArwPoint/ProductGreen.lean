/-
The killed Green function of a cube is the time integral of the product of the killed kernels on the
lines, each run at rate `1 / d`.
-/
import ArwPoint.PiecesA
import ArwPoint.KilledImages
import ArwPoint.PieceKilledLine
import ArwPoint.FreeLine
import ArwStacks.Restriction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical Matrix

namespace ArwPoint

/-! ## One line -/

private lemma killedLine_coe (s : ℕ) (t : ℝ) (x y : Fin s) :
    killedLine s t x (y : ℕ) = NormedSpace.exp (t • (lineWalk s - 1)) x y := by
  simp [killedLine, y.isLt]

private lemma killedLine_off (s : ℕ) (t : ℝ) (x : Fin s) (y : ℤ) (h : ¬(0 ≤ y ∧ y < s)) :
    killedLine s t x y = 0 := by
  unfold killedLine
  exact dite_eq_right fun h' => h ⟨h'.1, by omega⟩

private lemma killedLine_nonneg (s : ℕ) (hs : 1 ≤ s) (t : ℝ) (ht : 0 ≤ t) (x : Fin s) (y : ℤ) :
    0 ≤ killedLine s t x y := by
  obtain ⟨C, hC⟩ := PieceKilledLine_holds FreeLine_holds
  exact ((hC s t hs ht x).1 y).1

private lemma exp_deriv (s : ℕ) (x y : Fin s) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (lineWalk s - 1)) x y)
      (∑ w, NormedSpace.exp (t • (lineWalk s - 1)) x w * (lineWalk s - 1) w y) t := by
  rw [← Matrix.mul_apply]
  open scoped Matrix.Norms.Operator in
  exact (Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (lineWalk s - 1) t)

private lemma lineGen_symm (s : ℕ) (w y : Fin s) :
    (lineWalk s - 1) w y = (lineWalk s - 1) y w := by
  simp only [lineWalk, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, eq_comm (a := w),
    or_comm]

private lemma killedLine_deriv (s : ℕ) (x : Fin s) (y : ℤ) (hy : 0 ≤ y ∧ y < s) (t : ℝ) :
    HasDerivAt (fun u => killedLine s u x y)
      ((killedLine s t x (y - 1) + killedLine s t x (y + 1)) / 2 - killedLine s t x y) t := by
  obtain ⟨w, rfl⟩ : ∃ w : Fin s, ((w : ℕ) : ℤ) = y :=
    ⟨⟨y.toNat, by omega⟩, Int.toNat_of_nonneg hy.1⟩
  have h := exp_deriv s x w t
  simp only [← killedLine_coe] at h
  refine h.congr_deriv ?_
  rw [← lineWalk_mulVec s (killedLine s t x) (killedLine_off _ _ _ _ (by omega))
    (killedLine_off _ _ _ _ (by omega))]
  unfold Matrix.mulVec dotProduct
  exact Finset.sum_congr rfl fun v _ => by rw [lineGen_symm, mul_comm]

/-- A crude exponential decay, from the expected exit time `(p + 1) (s - p)`. -/
private lemma killedLine_le (s : ℕ) (hs : 1 ≤ s) (t : ℝ) (ht : 0 ≤ t) (x : Fin s) (y : ℤ) :
    killedLine s t x y ≤ ((s : ℝ) + 1) ^ 2 * Real.exp (-t / ((s : ℝ) + 1) ^ 2) := by
  set M : ℝ := ((s : ℝ) + 1) ^ 2 with hM
  have hM0 : 0 < M := by positivity
  by_cases hy : 0 ≤ y ∧ y < s
  swap
  · rw [killedLine_off s t x y hy]
    positivity
  obtain ⟨w, rfl⟩ : ∃ w : Fin s, ((w : ℕ) : ℤ) = y :=
    ⟨⟨y.toNat, by omega⟩, Int.toNat_of_nonneg hy.1⟩
  set H : ℤ → ℝ := fun p => ((p : ℝ) + 1) * ((s : ℝ) - p) with hH
  have hH1 : ∀ v : Fin s, 1 ≤ H (v : ℕ) ∧ H (v : ℕ) ≤ M := by
    intro v
    have h1 : ((v : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast v.isLt
    have h2 : (0 : ℝ) ≤ ((v : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [hH, hM, Int.cast_natCast]
    exact ⟨one_le_mul_of_one_le_of_one_le (by linarith) (by linarith),
      by rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)⟩
  have hgen : ∀ v : Fin s, ∑ u : Fin s, (lineWalk s - 1) v u * H (u : ℕ) = -1 := by
    intro v
    have h := lineWalk_mulVec s H (by simp [hH]) (by simp [hH]) v
    refine h.trans ?_
    simp only [hH]
    push_cast
    ring
  set E : ℝ → Fin s → ℝ := fun u v => NormedSpace.exp (u • (lineWalk s - 1)) x v with hE
  have hE0 : ∀ u, 0 ≤ u → ∀ v, 0 ≤ E u v := fun u hu v => by
    have := killedLine_nonneg s hs u hu x (v : ℕ)
    rwa [killedLine_coe] at this
  set F : ℝ → ℝ := fun u => ∑ v, E u v * H (v : ℕ) with hF
  have hFd : ∀ u, HasDerivAt F (-∑ v, E u v) u := by
    intro u
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun (v : Fin s) _ =>
      (exp_deriv s x v u).mul_const (H (v : ℕ))
    refine h.congr_deriv ?_
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hgen, mul_neg_one, Finset.sum_neg_distrib, hE]
  have hGd : ∀ u, HasDerivAt (fun u => F u * Real.exp (u / M))
      ((-∑ v, E u v) * Real.exp (u / M) + F u * (Real.exp (u / M) * (1 / M))) u :=
    fun u => (hFd u).mul ((hasDerivAt_id u).div_const M).exp
  have hG : AntitoneOn (fun u => F u * Real.exp (u / M)) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _ => (hGd u).continuousAt.continuousWithinAt)
      (fun u _ => (hGd u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici] at hu
    rw [(hGd u).deriv]
    have h1 : F u ≤ (∑ v, E u v) * M := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (hH1 v).2 (hE0 u (le_of_lt hu) v)
    have h2 : F u * (1 / M) ≤ ∑ v, E u v := by
      rw [mul_one_div, div_le_iff₀ hM0]
      exact h1
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (u / M)).le
    linarith
  have h0 : F 0 = H (x : ℕ) := by
    simp [hF, hE, Matrix.one_apply]
  have hFt : F t * Real.exp (t / M) ≤ M := by
    have h := hG Set.self_mem_Ici ht ht
    simp only [zero_div, Real.exp_zero, mul_one, h0] at h
    exact h.trans (hH1 x).2
  rw [killedLine_coe, neg_div, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hFt
  calc E t w ≤ E t w * H (w : ℕ) := le_mul_of_one_le_right (hE0 t ht w) (hH1 w).1
    _ ≤ F t := Finset.single_le_sum (f := fun v : Fin s => E t v * H (v : ℕ))
        (fun v _ => mul_nonneg (hE0 t ht v) (zero_le_one.trans (hH1 v).1)) (Finset.mem_univ w)

/-! ## The cube -/

private lemma mem_cube {d s : ℕ} {z y : Site d} :
    y ∈ ArwDensity.shift d z (cube d s) ↔ ∀ i, 0 ≤ y i - z i ∧ y i - z i < s := by
  simp only [ArwDensity.shift, cube, Finset.mem_map_equiv, Equiv.addRight_symm,
    Equiv.coe_addRight, Fintype.mem_piFinset, Finset.mem_Ico, ← sub_eq_add_neg, Pi.sub_apply]

/-- The integrals of the cube kernel are integrable and are a left inverse of `1 - walk`. -/
private lemma cube_row (d : ℕ) (hd : 1 ≤ d) (s : ℕ) (hs : 1 ≤ s) (z x : Site d)
    (hx : x ∈ ArwDensity.shift d z (cube d s)) :
    (∀ y, IntegrableOn (fun t => cubeKernel d s z t x y) (Set.Ioi 0)) ∧
    (∀ y ∉ ArwDensity.shift d z (cube d s), ∀ t, cubeKernel d s z t x y = 0) ∧
    ∀ v : ArwDensity.shift d z (cube d s),
      ∑ j : ArwDensity.shift d z (cube d s),
        (∫ t in Set.Ioi 0, cubeKernel d s z t x j.1)
          * (1 - walk d (ArwDensity.shift d z (cube d s))) j v = if x = v.1 then 1 else 0 := by
  set V := ArwDensity.shift d z (cube d s) with hV
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hxm := mem_cube.1 hx
  set a : Fin d → Fin s := fun i => ⟨(x i - z i).toNat, by have := hxm i; omega⟩ with ha
  set k : ℝ → Fin d → ℤ → ℝ := fun t i m => killedLine s (t / d) (a i) m with hk
  set K : ℝ → Site d → ℝ := fun t y => cubeKernel d s z t x y with hKdef
  have hK : ∀ t y, K t y = ∏ i, k t i (y i - z i) := fun t y =>
    Finset.prod_congr rfl fun i _ => dite_eq_left (a i).isLt
  have hKoff : ∀ t, ∀ y ∉ V, K t y = 0 := by
    intro t y hy
    obtain ⟨i, hi⟩ := not_forall.1 fun h => hy (mem_cube.2 h)
    rw [hK]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (killedLine_off _ _ _ _ hi)
  have hshift : ∀ t y (i : Fin d) (c : ℤ), K t (Function.update y i (y i + c))
      = (∏ j ∈ Finset.univ.erase i, k t j (y j - z j)) * k t i (y i - z i + c) := by
    intro t y i c
    rw [hK, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self,
      add_sub_right_comm]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hKd : ∀ y ∈ V, ∀ t, HasDerivAt (fun t => K t y) (nbrAvg (K t) y - K t y) t := by
    intro y hy t
    have hym := mem_cube.1 hy
    have h1 : ∀ i, HasDerivAt (fun t => k t i (y i - z i))
        (((k t i (y i - z i - 1) + k t i (y i - z i + 1)) / 2 - k t i (y i - z i))
          * (1 / d)) t := fun i =>
      HasDerivAt.comp (h₂ := fun u => killedLine s u (a i) (y i - z i)) t
        (killedLine_deriv s (a i) _ (hym i) (t / d)) ((hasDerivAt_id' t).div_const (d : ℝ))
    have h2 := HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h1 i
    simp only [← hK] at h2
    refine h2.congr_deriv ?_
    have h3 : ∀ i : Fin d, (∏ j ∈ Finset.univ.erase i, k t j (y j - z j)) •
        (((k t i (y i - z i - 1) + k t i (y i - z i + 1)) / 2 - k t i (y i - z i)) * (1 / d))
        = (∑ b : Bool, K t (nbr y (i, b))) / (2 * d) - K t y * (1 / d) := by
      intro i
      have e1 : K t (nbr y (i, true)) = _ := hshift t y i 1
      have e2 : K t (nbr y (i, false)) = _ := hshift t y i (-1)
      have e0 : K t y
          = (∏ j ∈ Finset.univ.erase i, k t j (y j - z j)) * k t i (y i - z i) := by
        rw [hK, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      rw [Fintype.sum_bool, e1, e2, e0, ← sub_eq_add_neg, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nbrAvg,
      Fintype.sum_prod_type]
    field_simp
  set M : ℝ := ((s : ℝ) + 1) ^ 2 with hM
  have hM0 : 0 < M := by positivity
  have hbound : ∀ y, ∀ t, 0 ≤ t → 0 ≤ K t y ∧ K t y ≤ M ^ d * Real.exp (-(1 / M) * t) := by
    intro y t ht
    have htd : 0 ≤ t / d := div_nonneg ht hd0.le
    rw [hK]
    refine ⟨Finset.prod_nonneg fun i _ => killedLine_nonneg s hs _ htd _ _, ?_⟩
    refine (Finset.prod_le_prod₀ (fun i _ => killedLine_nonneg s hs _ htd _ _)
      fun i _ => killedLine_le s hs _ htd _ _).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul, ← hM]
    congr 2
    field_simp
  have hcont : ∀ y ∈ V, Continuous fun t => K t y := fun y hy =>
    continuous_iff_continuousAt.2 fun t => (hKd y hy t).continuousAt
  have hint : ∀ y, IntegrableOn (fun t => K t y) (Set.Ioi 0) := by
    intro y
    by_cases hy : y ∈ V
    swap
    · simp only [hKoff _ y hy]
      exact integrableOn_zero
    refine (exp_neg_integrableOn_Ioi 0 (one_div_pos.2 hM0) |>.const_mul (M ^ d)).mono'
      (hcont y hy).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have h := hbound y t (le_of_lt ht)
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hlim : ∀ y, Tendsto (fun t => K t y) atTop (𝓝 0) := by
    intro y
    have h : Tendsto (fun t => M ^ d * Real.exp (-(1 / M) * t)) atTop (𝓝 (M ^ d * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by simpa using hM0))).const_mul _
    rw [mul_zero] at h
    exact squeeze_zero' ((eventually_ge_atTop 0).mono fun t ht => (hbound y t ht).1)
      ((eventually_ge_atTop 0).mono fun t ht => (hbound y t ht).2) h
  have hzero : ∀ v : V, K 0 v.1 = if x = v.1 then 1 else 0 := by
    intro v
    have hvm := mem_cube.1 v.2
    have h1 : ∀ i, k 0 i (v.1 i - z i) = if x i = v.1 i then 1 else 0 := by
      intro i
      obtain ⟨w, hw⟩ : ∃ w : Fin s, ((w : ℕ) : ℤ) = v.1 i - z i :=
        ⟨⟨(v.1 i - z i).toNat, by have := hvm i; omega⟩, Int.toNat_of_nonneg (hvm i).1⟩
      have e : a i = w ↔ x i = v.1 i := by
        have := hxm i
        simp only [ha, Fin.ext_iff]
        omega
      simp only [hk, ← hw, killedLine_coe, zero_div, zero_smul, NormedSpace.exp_zero,
        Matrix.one_apply, e]
    rw [hK, Finset.prod_congr rfl fun i _ => h1 i]
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ => ite_eq_left (congrFun h i)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  refine ⟨hint, fun y hy t => hKoff t y hy, fun v => ?_⟩
  have hsym : ∀ j : V, walk d V j v = walk d V v j := fun j => by
    have h : Adj (j : Site d) v.1 ↔ Adj (v : Site d) j.1 := by
      unfold Adj
      simp only [← Int.natAbs_neg (j.1 _ - v.1 _), neg_sub]
    simp only [walk, Matrix.of_apply, h]
  have hW : ∀ t, nbrAvg (K t) v = ∑ j : V, walk d V v j * K t j := fun t =>
    (Restrict.walk_mulVec V (K t) (hKoff t) v).symm
  have hwi : ∀ j : V, Integrable (fun t => walk d V v j * K t j) (volume.restrict (Set.Ioi 0)) :=
    fun j => (hint j).const_mul _
  have hni : IntegrableOn (fun t => nbrAvg (K t) v) (Set.Ioi 0) := by
    simp only [hW]
    exact integrable_finsetSum _ fun j _ => hwi j
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (m := 0)
    (fun t _ => hKd v v.2 t) (Integrable.sub hni (hint v)) (hlim v)
  rw [integral_sub hni (hint v), zero_sub, hzero] at h
  simp only [hW] at h
  rw [integral_finsetSum _ fun j _ => hwi j] at h
  simp only [integral_const_mul] at h
  change ∑ j : V, (∫ t in Set.Ioi 0, K t j) * (1 - walk d V) j v = _
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsym,
    mul_comm _ (walk d V _ _)]
  linarith

theorem ProductGreen_holds : ProductGreen := by
  intro d hd s hs z x hx y
  obtain ⟨hint, hoff, -⟩ := cube_row d hd s hs z x hx
  refine ⟨hint y, ?_⟩
  set V := ArwDensity.shift d z (cube d s) with hV
  by_cases hy : y ∈ V
  swap
  · unfold greenAt
    rw [dite_eq_right fun h => hy h.2]
    simp only [hoff y hy, integral_zero]
  set J : Matrix V V ℝ := Matrix.of fun u v => ∫ t in Set.Ioi 0, cubeKernel d s z t u.1 v.1
  have hJ : J * (1 - walk d V) = 1 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact ((cube_row d hd s hs z u.1 u.2).2.2 v).trans (by simp only [Subtype.coe_inj])
  unfold greenAt greenMat
  rw [dite_eq_left ⟨hx, hy⟩, Matrix.inv_eq_left_inv hJ]
  rfl

end ArwPoint
