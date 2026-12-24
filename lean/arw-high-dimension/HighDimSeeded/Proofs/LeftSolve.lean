/-
The left eigenvector of the simple eigenvalue near `1` of a matrix near one whose `h`-th power is a
projection of rank one, and the inverse bound on its kernel.

`ℓ = ν (γ - A + V ν)⁻¹`. The sign of `ℓ` comes from the powers of `A / γ`, which converge along
the multiples of `h` to `V ℓ`.
-/
import HighDimSeeded.TailPieces

set_option autoImplicit false

namespace ArwHighDim.Seeded

open Filter Matrix
open scoped Topology

private lemma LeftSolve_norm_mulVec_le {S : Type} [Fintype S] (E : Matrix S S ℝ) (y : S → ℝ) :
    ‖E *ᵥ y‖ ≤ (∑ i, ∑ j, |E i j|) * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖(E *ᵥ y) i‖ = |∑ j, E i j * y j| := rfl
    _ ≤ ∑ j, |E i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |E i j| * ‖y‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (abs_nonneg _)
    _ = (∑ j, |E i j|) * ‖y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i, ∑ j, |E i j|) * ‖y‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i => ∑ j, |E i j|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
          (norm_nonneg _)

private lemma LeftSolve_abs_dot_le {S : Type} [Fintype S] (a y : S → ℝ) :
    |a ⬝ᵥ y| ≤ (∑ j, |a j|) * ‖y‖ := by
  rw [Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (abs_nonneg _)

private lemma LeftSolve_pow_nonneg {S : Type} [Fintype S] [DecidableEq S] (B : Matrix S S ℝ)
    (hB : ∀ i j, 0 ≤ B i j) : ∀ (k : ℕ) (i j : S), 0 ≤ (B ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hB l j)

/-- A nonnegative matrix whose `h`-th power contracts the kernel of the left eigenvector has a
nonnegative left eigenvector. -/
private lemma LeftSolve_nonneg {S : Type} [Fintype S] [DecidableEq S] (h : ℕ)
    (B : Matrix S S ℝ) (V ℓ : S → ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (hBV : B *ᵥ V = V) (hℓB : ℓ ᵥ* B = ℓ) (hℓV : ℓ ⬝ᵥ V = 1)
    (hsmall : (∑ i, ∑ j, |(B ^ h - vecMulVec V ℓ) i j|) ≤ 1 / 2)
    (i : S) (hi : 0 < V i) : ∀ t, 0 ≤ ℓ t := by
  intro t
  set C := B ^ h with hC
  have hCV : ∀ k : ℕ, (C ^ k) *ᵥ V = V := by
    have h1 : C *ᵥ V = V := by
      have : ∀ m : ℕ, (B ^ m) *ᵥ V = V := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, ← mulVec_mulVec, hBV, ih]
      exact this h
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, h1, ih]
  have hℓC : ℓ ᵥ* C = ℓ := by
    have : ∀ m : ℕ, ℓ ᵥ* (B ^ m) = ℓ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← vecMul_vecMul, ih, hℓB]
    exact this h
  set x : S → ℝ := Pi.single t 1 with hx
  set z : S → ℝ := x - (ℓ ⬝ᵥ x) • V with hz
  have hℓz : ℓ ⬝ᵥ z = 0 := by
    rw [hz, dotProduct_sub, dotProduct_smul, hℓV, smul_eq_mul, mul_one, sub_self]
  have hzk : ∀ k : ℕ, ℓ ⬝ᵥ ((C ^ k) *ᵥ z) = 0 ∧ ‖(C ^ k) *ᵥ z‖ ≤ (1 / 2) ^ k * ‖z‖ := by
    intro k
    induction k with
    | zero => simp [hℓz]
    | succ k ih =>
      set y := (C ^ k) *ᵥ z with hy
      have hstep : (C ^ (k + 1)) *ᵥ z = C *ᵥ y := by
        rw [pow_succ', ← mulVec_mulVec]
      have hker : ℓ ⬝ᵥ (C *ᵥ y) = 0 := by
        rw [dotProduct_mulVec, hℓC, ih.1]
      have hCy : C *ᵥ y = (C - vecMulVec V ℓ) *ᵥ y := by
        rw [sub_mulVec]
        have : vecMulVec V ℓ *ᵥ y = 0 := by
          funext a
          have : (vecMulVec V ℓ *ᵥ y) a = V a * (ℓ ⬝ᵥ y) := by
            simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]
          rw [this, ih.1, mul_zero, Pi.zero_apply]
        rw [this, sub_zero]
      refine ⟨by rw [hstep, hker], ?_⟩
      rw [hstep, hCy]
      refine le_trans (LeftSolve_norm_mulVec_le _ _) ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul hsmall ih.2 (norm_nonneg _) (by norm_num)
  have hlim : Tendsto (fun k => (C ^ k) *ᵥ x) atTop (𝓝 ((ℓ ⬝ᵥ x) • V)) := by
    have h0 : Tendsto (fun k => (C ^ k) *ᵥ z) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => (hzk k).2) ?_
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_const ‖z‖
      simpa using this
    have heq : ∀ k, (C ^ k) *ᵥ x = (ℓ ⬝ᵥ x) • V + (C ^ k) *ᵥ z := by
      intro k
      rw [hz, mulVec_sub, mulVec_smul, hCV]
      abel
    simp only [heq]
    simpa using h0.const_add ((ℓ ⬝ᵥ x) • V)
  have hpos : 0 ≤ ((ℓ ⬝ᵥ x) • V) i := by
    refine ge_of_tendsto' (tendsto_pi_nhds.1 hlim i) fun k => ?_
    rw [hx, mulVec_single_one]
    exact LeftSolve_pow_nonneg C (LeftSolve_pow_nonneg B hB h) k i t
  have hℓx : ℓ ⬝ᵥ x = ℓ t := by rw [hx, dotProduct_single, mul_one]
  rw [Pi.smul_apply, smul_eq_mul, hℓx] at hpos
  exact nonneg_of_mul_nonneg_left hpos hi

theorem LeftSolveStmt_holds : LeftSolveStmt := by
  intro S _ _ h hh A₀ w ν hpow hw hνw A γ V hA hγ hV heig
  -- `ν` is a left eigenvector of the limit
  obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := by
    by_contra hc
    push Not at hc
    have : w = 0 := funext hc
    simp [this] at hνw
  have hνA : ν ᵥ* A₀ = ν := by
    have h1 : vecMulVec w (ν ᵥ* A₀) = vecMulVec w ν := by
      have e1 : vecMulVec w ν * A₀ = vecMulVec w (ν ᵥ* A₀) := by
        ext i j
        simp only [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum,
          mul_assoc]
      have e2 : A₀ * vecMulVec w ν = vecMulVec w ν := by
        ext i j
        have hi : ∑ l, A₀ i l * w l = w i := congrFun hw i
        simp only [Matrix.mul_apply, vecMulVec_apply, ← mul_assoc, ← Finset.sum_mul, hi]
      rw [← e1, ← hpow, ← pow_succ, pow_succ', hpow, e2]
    funext j
    have := congrFun (congrFun h1 i₀) j
    simp only [vecMulVec_apply] at this
    exact mul_left_cancel₀ hi₀ this
  have hMvec : ∀ (g : ℝ) (B : Matrix S S ℝ) (v x : S → ℝ),
      (g • (1 : Matrix S S ℝ) - B + vecMulVec v ν) *ᵥ x = g • x - B *ᵥ x + (ν ⬝ᵥ x) • v := by
    intro g B v x
    rw [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
    congr 1
    funext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hMleft : ∀ (g : ℝ) (B : Matrix S S ℝ) (v l : S → ℝ),
      l ᵥ* (g • (1 : Matrix S S ℝ) - B + vecMulVec v ν) = g • l - l ᵥ* B + (l ⬝ᵥ v) • ν := by
    intro g B v l
    rw [vecMul_add, vecMul_sub, vecMul_smul, vecMul_one]
    congr 1
    funext j
    simp only [vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨M, hM⟩ : ∃ M : Matrix S S ℝ, M = (1 : ℝ) • 1 - A₀ + vecMulVec w ν := ⟨_, rfl⟩
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.mpr h0
    rw [hM, hMvec, one_smul] at hx
    have hνx : ν ⬝ᵥ x = 0 := by
      have := congrArg (fun y => ν ⬝ᵥ y) hx
      simpa only [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_mulVec, hνA, hνw,
        dotProduct_zero, smul_eq_mul, mul_one, sub_self, zero_add] using this
    rw [hνx, zero_smul, add_zero, sub_eq_zero] at hx
    have hpowx : ∀ k : ℕ, (A₀ ^ k) *ᵥ x = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, ← hx, ih]
    have h2 := hpowx h
    rw [hpow] at h2
    apply hx0
    rw [← h2]
    funext i
    have : (vecMulVec w ν *ᵥ x) i = w i * (ν ⬝ᵥ x) := by
      simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]
    rw [this, hνx, mul_zero, Pi.zero_apply]
  have hνM : ν ᵥ* M = ν := by
    rw [hM, hMleft, one_smul, hνA, sub_self, zero_add, hνw, one_smul]
  obtain ⟨Mn, hMn⟩ : ∃ Mn : ℕ → Matrix S S ℝ,
      Mn = fun n => γ n • 1 - A n + vecMulVec (V n) ν := ⟨_, rfl⟩
  have hMnlim : Tendsto Mn atTop (𝓝 M) := by
    rw [hM, hMn]
    refine ((hγ.smul_const _).sub hA).add ?_
    have hc : Continuous fun v : S → ℝ => vecMulVec v ν :=
      continuous_id.matrix_vecMulVec continuous_const
    exact (hc.tendsto w).comp hV
  have hinv : Tendsto (fun n => (Mn n)⁻¹) atTop (𝓝 M⁻¹) := by
    refine Tendsto.comp (g := Inv.inv) (continuousAt_matrix_inv M ?_) hMnlim
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ → S → ℝ, ℓ = fun n => ν ᵥ* (Mn n)⁻¹ := ⟨_, rfl⟩
  have hℓlim : Tendsto ℓ atTop (𝓝 ν) := by
    have hc : Continuous fun B : Matrix S S ℝ => ν ᵥ* B :=
      continuous_const.matrix_vecMul continuous_id
    have hlim : ν ᵥ* M⁻¹ = ν := by
      conv_lhs => rw [← hνM]
      rw [vecMul_vecMul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), vecMul_one]
    have := (hc.tendsto M⁻¹).comp hinv
    rw [hlim] at this
    rw [hℓ]
    exact this
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = (∑ i, ∑ j, |M⁻¹ i j|) * (1 + (∑ j, |ν j|) * ‖w‖) + 1 := ⟨_, rfl⟩
  have hK : Tendsto (fun n => (∑ i, ∑ j, |(Mn n)⁻¹ i j|) * (1 + (∑ j, |ℓ n j|) * ‖V n‖))
      atTop (𝓝 ((∑ i, ∑ j, |M⁻¹ i j|) * (1 + (∑ j, |ν j|) * ‖w‖))) := by
    refine Tendsto.mul ?_ (tendsto_const_nhds.add (Tendsto.mul ?_ hV.norm))
    · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hinv i) j).abs
    · exact tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.1 hℓlim j).abs
  have hdetn : ∀ᶠ n in atTop, (Mn n).det ≠ 0 := by
    have hc : Continuous fun B : Matrix S S ℝ => B.det := continuous_id.matrix_det
    exact ((hc.tendsto M).comp hMnlim).eventually_ne hdet
  have hνV : ∀ᶠ n in atTop, ν ⬝ᵥ V n ≠ 0 := by
    have hc : Continuous fun v : S → ℝ => ν ⬝ᵥ v := continuous_const.dotProduct continuous_id
    have := (hc.tendsto w).comp hV
    rw [hνw] at this
    exact this.eventually_ne one_ne_zero
  have hKC : ∀ᶠ n in atTop,
      (∑ i, ∑ j, |(Mn n)⁻¹ i j|) * (1 + (∑ j, |ℓ n j|) * ‖V n‖) ≤ C := by
    refine (hK.eventually_le_const ?_)
    rw [hC]; exact lt_add_one _
  -- the powers, for the sign
  have hsign : ∀ᶠ n in atTop, (∀ t, 0 ≤ w t) → 0 < γ n ∧ (∃ i, 0 < V n i ∧ 0 < w i) ∧
      (∑ i, ∑ j, |(((γ n)⁻¹ • A n) ^ h - vecMulVec (V n) (ℓ n)) i j|) ≤ 1 / 2 := by
    by_cases hw0 : ∀ t, 0 ≤ w t
    swap
    · exact Eventually.of_forall fun n hc => absurd hc hw0
    have hi : 0 < w i₀ := lt_of_le_of_ne (hw0 i₀) (Ne.symm hi₀)
    have hγpos : ∀ᶠ n in atTop, 0 < γ n := hγ.eventually_const_lt one_pos
    have hVi : ∀ᶠ n in atTop, 0 < V n i₀ :=
      (tendsto_pi_nhds.1 hV i₀).eventually_const_lt hi
    have hB : Tendsto (fun n => ((γ n)⁻¹ • A n) ^ h - vecMulVec (V n) (ℓ n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (γ n)⁻¹ • A n) atTop (𝓝 A₀) := by
        have := (hγ.inv₀ one_ne_zero).smul hA
        rwa [inv_one, one_smul] at this
      have h2 : Tendsto (fun n => vecMulVec (V n) (ℓ n)) atTop (𝓝 (vecMulVec w ν)) := by
        have hc : Continuous fun p : (S → ℝ) × (S → ℝ) => vecMulVec p.1 p.2 :=
          continuous_fst.matrix_vecMulVec continuous_snd
        exact (hc.tendsto (w, ν)).comp (hV.prodMk_nhds hℓlim)
      have := (h1.pow h).sub h2
      rwa [hpow, sub_self] at this
    have hsum : Tendsto (fun n => ∑ i, ∑ j,
        |(((γ n)⁻¹ • A n) ^ h - vecMulVec (V n) (ℓ n)) i j|) atTop (𝓝 0) := by
      have : Tendsto (fun n => ∑ i, ∑ j,
          |(((γ n)⁻¹ • A n) ^ h - vecMulVec (V n) (ℓ n)) i j|) atTop
          (𝓝 (∑ i : S, ∑ j : S, |(0 : Matrix S S ℝ) i j|)) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hB i) j).abs
      simpa using this
    filter_upwards [hγpos, hVi, hsum.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
      with n h1 h2 h3 _
    exact ⟨h1, ⟨i₀, h2, hi⟩, h3⟩
  refine ⟨ℓ, C, hℓlim, ?_⟩
  filter_upwards [heig, hdetn, hνV, hKC, hsign] with n he hd hν hKn hs
  have hu : IsUnit (Mn n).det := isUnit_iff_ne_zero.2 hd
  have hℓM : ℓ n ᵥ* Mn n = ν := by
    rw [hℓ]
    simp only
    rw [vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
  have hMV : Mn n *ᵥ V n = (ν ⬝ᵥ V n) • V n := by
    rw [hMn]
    simp only
    rw [hMvec, he, sub_self, zero_add]
  have hℓV : ℓ n ⬝ᵥ V n = 1 := by
    have h1 : ν ⬝ᵥ V n = (ν ⬝ᵥ V n) * (ℓ n ⬝ᵥ V n) := by
      conv_lhs => rw [← hℓM]
      rw [← dotProduct_mulVec, hMV, dotProduct_smul, smul_eq_mul]
    exact mul_left_cancel₀ hν (by rw [mul_one]; exact h1.symm)
  have hℓA : ℓ n ᵥ* A n = γ n • ℓ n := by
    have h1 := hℓM
    rw [hMn] at h1
    simp only at h1
    rw [hMleft, hℓV, one_smul] at h1
    have h2 : γ n • ℓ n - ℓ n ᵥ* A n = 0 := by
      have := congrArg (fun f => f - ν) h1
      simpa using this
    exact (sub_eq_zero.1 h2).symm
  refine ⟨hℓA, hℓV, ?_, ?_⟩
  · intro x hx
    set y := γ n • x - A n *ᵥ x with hy
    set u := (Mn n)⁻¹ *ᵥ y with hu'
    set c := (ν ⬝ᵥ x) / (ν ⬝ᵥ V n) with hc
    have hMx : Mn n *ᵥ x = y + (ν ⬝ᵥ x) • V n := by
      rw [hMn]
      simp only
      rw [hMvec]
    have hMiV : (Mn n)⁻¹ *ᵥ V n = (ν ⬝ᵥ V n)⁻¹ • V n := by
      have h1 : (Mn n)⁻¹ *ᵥ (Mn n *ᵥ V n) = V n := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      rw [hMV, mulVec_smul] at h1
      exact (inv_smul_smul₀ hν _).symm.trans (by rw [h1])
    have hxu : x = u + c • V n := by
      have h1 : (Mn n)⁻¹ *ᵥ (Mn n *ᵥ x) = x := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      rw [hMx, mulVec_add, mulVec_smul, hMiV, smul_smul] at h1
      rw [hc, div_eq_mul_inv]
      exact h1.symm
    have hcu : c = -(ℓ n ⬝ᵥ u) := by
      have h1 := hx
      rw [hxu, dotProduct_add, dotProduct_smul, hℓV, smul_eq_mul, mul_one] at h1
      linarith
    have hun : ‖u‖ ≤ (∑ i, ∑ j, |(Mn n)⁻¹ i j|) * ‖y‖ := LeftSolve_norm_mulVec_le _ _
    have hcn : |c| ≤ (∑ j, |ℓ n j|) * ‖u‖ := by
      rw [hcu, abs_neg]; exact LeftSolve_abs_dot_le _ _
    calc ‖x‖ = ‖u + c • V n‖ := by rw [← hxu]
      _ ≤ ‖u‖ + |c| * ‖V n‖ := by
          refine le_trans (norm_add_le _ _) ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖u‖ + ((∑ j, |ℓ n j|) * ‖u‖) * ‖V n‖ := by
          gcongr
      _ = ‖u‖ * (1 + (∑ j, |ℓ n j|) * ‖V n‖) := by ring
      _ ≤ ((∑ i, ∑ j, |(Mn n)⁻¹ i j|) * ‖y‖) * (1 + (∑ j, |ℓ n j|) * ‖V n‖) := by
          gcongr
      _ = ((∑ i, ∑ j, |(Mn n)⁻¹ i j|) * (1 + (∑ j, |ℓ n j|) * ‖V n‖)) * ‖y‖ := by ring
      _ ≤ C * ‖y‖ := mul_le_mul_of_nonneg_right hKn (norm_nonneg _)
  · intro hAn hw0 t
    obtain ⟨hγn, ⟨i, hVi, _⟩, hsm⟩ := hs hw0
    refine LeftSolve_nonneg h ((γ n)⁻¹ • A n) (V n) (ℓ n) ?_ ?_ ?_ hℓV hsm i hVi t
    · intro a b
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hγn.le) (hAn a b)
    · rw [smul_mulVec, he, smul_smul, inv_mul_cancel₀ hγn.ne', one_smul]
    · rw [vecMul_smul, hℓA, smul_smul, inv_mul_cancel₀ hγn.ne', one_smul]

end ArwHighDim.Seeded
