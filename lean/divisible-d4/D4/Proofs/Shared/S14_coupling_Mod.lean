import D4.Proofs.Shared.S14_coupling_Gauss
import D4.Pieces.Scales
import LatticeProb.Prob.KolmogorovChentsovContinuity.KolmogorovBound

/-!
# Uniform moduli of continuity of the lattice fields, read on a grid
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- A rational point of `ℝ^4`. -/
noncomputable def S14_coupling_ptR (z : Fin 4 → ℚ) : E4 := WithLp.toLp 2 fun i => (z i : ℝ)

/-- The oscillation of `f` on the grid points of size at most `R` that are `2^{-j}` close. -/
noncomputable def S14_coupling_osc (R j : ℕ) (f : (Fin 5 → ℚ) → ℝ) : ℝ≥0∞ :=
  ⨆ p : {p : (Fin 5 → ℚ) × (Fin 5 → ℚ) // (∀ i, |(p.1 i : ℝ)| ≤ R) ∧
      (∀ i, |(p.2 i : ℝ)| ≤ R) ∧ ∀ i, |(p.1 i : ℝ) - p.2 i| ≤ (1 / 2) ^ j},
    ENNReal.ofReal |f p.1.1 - f p.1.2|

/-- The values of a lattice field at the grid points, in space-time. -/
noncomputable def S14_coupling_grid {Ω : Type} (N : ℝ) (g : ℝ → Z4 → Ω → ℝ) (ω : Ω)
    (d : Fin 5 → ℚ) : ℝ :=
  g (d 0) (cell N (S14_coupling_ptR (Fin.tail d))) ω

/-- The tent function of the site `x`. -/
noncomputable def S14_coupling_tent (N : ℝ) (x : Z4) (w : Fin 4 → ℝ) : ℝ :=
  ∏ i, max 0 (1 - |N * w i - x i|)

lemma S14_coupling_tent_nonneg (N : ℝ) (x : Z4) (w : Fin 4 → ℝ) : 0 ≤ S14_coupling_tent N x w :=
  Finset.prod_nonneg fun _ _ => le_max_left _ _

lemma S14_coupling_tent1 (y : ℝ) (M : ℤ) (hy : |y| ≤ M - 1) :
    ∑ n ∈ Finset.Icc (-M) M, max 0 (1 - |y - n|) = 1 := by
  obtain ⟨y1, y2⟩ := abs_le.mp hy
  have f1 := Int.floor_le y
  have f2 := Int.lt_floor_add_one y
  set m := ⌊y⌋ with hm
  have m1 : -M ≤ m := by
    have : ((-M : ℤ) : ℝ) ≤ y := by push_cast; linarith
    exact Int.le_floor.2 this
  have m2 : m + 1 ≤ M := by
    have : (m : ℝ) ≤ ((M - 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_le.1 this
    omega
  have hsub : ({m, m + 1} : Finset ℤ) ⊆ Finset.Icc (-M) M := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by omega)]
    have a1 : |y - (m : ℝ)| = y - m := abs_of_nonneg (by linarith)
    have a2 : |y - ((m + 1 : ℤ) : ℝ)| = (m : ℝ) + 1 - y := by
      push_cast
      rw [abs_of_nonpos (by linarith)]; ring
    rw [a1, a2, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · intro n _ hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    refine max_eq_left ?_
    have : 1 ≤ |y - n| := by
      rcases lt_or_gt_of_ne hn.1 with h | h
      · have h' : (n : ℝ) ≤ (m : ℝ) - 1 := by
          have : n ≤ m - 1 := by omega
          exact_mod_cast this
        exact le_trans (by linarith) (le_abs_self _)
      · have h' : (m : ℝ) + 2 ≤ n := by
          have h2 := hn.2
          have : m + 2 ≤ n := by omega
          exact_mod_cast this
        exact le_trans (by linarith) (neg_le_abs _)
    linarith

/-- The sites in a box. -/
def S14_coupling_box (M : ℤ) : Finset Z4 := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-M) M

lemma S14_coupling_tent_sum (N : ℝ) (M : ℤ) (w : Fin 4 → ℝ) (hw : ∀ i, |N * w i| ≤ M - 1) :
    ∑ x ∈ S14_coupling_box M, S14_coupling_tent N x w = 1 := by
  unfold S14_coupling_box S14_coupling_tent
  rw [← Finset.prod_univ_sum (fun _ : Fin 4 => Finset.Icc (-M) M)
    (fun i n => max 0 (1 - |N * w i - (n : ℝ)|))]
  exact Finset.prod_eq_one fun i _ => S14_coupling_tent1 _ _ (hw i)

lemma S14_coupling_prod_diff (a b : Fin 4 → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) : |∏ i, a i - ∏ i, b i| ≤ ∑ i, |a i - b i| := by
  have key : ∀ x y u v : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      |x * u - y * v| ≤ |u - v| + |x - y| := by
    intro x y u v hx hv
    have e : x * u - y * v = x * (u - v) + (x - y) * v := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hx.2
    · rw [abs_mul, abs_of_nonneg hv.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hv.2
  have mem : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      x * y ∈ Set.Icc (0 : ℝ) 1 := fun x y hx hy =>
    ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
  simp only [Fin.prod_univ_four, Fin.sum_univ_four]
  have m01 := mem _ _ (ha 0) (ha 1)
  have m012 := mem _ _ m01 (ha 2)
  have n01 := mem _ _ (hb 0) (hb 1)
  have s1 : |a 0 * a 1 - b 0 * b 1| ≤ |a 1 - b 1| + |a 0 - b 0| := key _ _ _ _ (ha 0) (hb 1)
  have s2 : |a 0 * a 1 * a 2 - b 0 * b 1 * b 2| ≤ |a 2 - b 2| + |a 0 * a 1 - b 0 * b 1| :=
    key _ _ _ _ m01 (hb 2)
  have s3 : |a 0 * a 1 * a 2 * a 3 - b 0 * b 1 * b 2 * b 3|
      ≤ |a 3 - b 3| + |a 0 * a 1 * a 2 - b 0 * b 1 * b 2| := key _ _ _ _ m012 (hb 3)
  linarith

lemma S14_coupling_tent_lip (N : ℝ) (hN : 0 ≤ N) (x : Z4) (w w' : Fin 4 → ℝ) {δ : ℝ}
    (h : ∀ i, |w i - w' i| ≤ δ) :
    |S14_coupling_tent N x w - S14_coupling_tent N x w'| ≤ 4 * (N * δ) := by
  have mem : ∀ t : ℝ, max 0 (1 - |t|) ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg t])⟩
  refine (S14_coupling_prod_diff _ _ (fun i => mem _) (fun i => mem _)).trans ?_
  have : ∀ i : Fin 4, |max 0 (1 - |N * w i - x i|) - max 0 (1 - |N * w' i - x i|)| ≤ N * δ := by
    intro i
    have m : |max (1 - |N * w i - x i|) 0 - max (1 - |N * w' i - x i|) 0|
        ≤ |(1 - |N * w i - x i|) - (1 - |N * w' i - x i|)| := abs_max_sub_max_le_abs _ _ _
    rw [max_comm (1 - |N * w i - x i|), max_comm (1 - |N * w' i - x i|)] at m
    refine m.trans ?_
    have e : (1 - |N * w i - x i|) - (1 - |N * w' i - x i|)
        = |N * w' i - x i| - |N * w i - x i| := by ring
    rw [e]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have e2 : N * w' i - x i - (N * w i - x i) = N * (w' i - w i) := by ring
    rw [e2, abs_mul, abs_of_nonneg hN, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (h i) hN
  refine (Finset.sum_le_sum fun i _ => this i).trans_eq ?_
  simp

lemma S14_coupling_tent_ne {N : ℝ} {x : Z4} {w : Fin 4 → ℝ} (h : S14_coupling_tent N x w ≠ 0)
    (i : Fin 4) : |N * w i - x i| < 1 := by
  have h1 := Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
  by_contra hc
  exact h1 (max_eq_left (by linarith [not_lt.1 hc]))

/-- The tent interpolation of a lattice field, in space-time `ℝ × ℝ^4`. -/
noncomputable def S14_coupling_interp {Ω : Type} (N : ℝ) (M : ℤ) (g : ℝ → Z4 → Ω → ℝ)
    (u : Fin 5 → ℝ) (ω : Ω) : ℝ :=
  ∑ x ∈ S14_coupling_box M, S14_coupling_tent N x (Fin.tail u) * g (u 0) x ω

lemma S14_coupling_interp_site {Ω : Type} {N : ℝ} (hN : 0 < N) {M : ℤ} (g : ℝ → Z4 → Ω → ℝ)
    (u : Fin 5 → ℝ) (ω : Ω) (z : Z4) (hz : z ∈ S14_coupling_box M)
    (hu : ∀ i : Fin 4, Fin.tail u i = z i / N) :
    S14_coupling_interp N M g u ω = g (u 0) z ω := by
  have e : ∀ i, N * Fin.tail u i = z i := fun i => by rw [hu i]; field_simp
  unfold S14_coupling_interp
  rw [Finset.sum_eq_single_of_mem z hz]
  · have : S14_coupling_tent N z (Fin.tail u) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [e i]
    rw [this, one_mul]
  · intro x _ hx
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have : S14_coupling_tent N x (Fin.tail u) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_left ?_)
      rw [e i]
      have : (1 : ℤ) ≤ |z i - x i| := Int.one_le_abs (sub_ne_zero.2 (Ne.symm hi))
      have : (1 : ℝ) ≤ |(z i : ℝ) - x i| := by exact_mod_cast this
      linarith
    rw [this, zero_mul]

lemma S14_coupling_norm_le (x y : Z4) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |(x i : ℝ) - y i| ≤ c) : ‖toE x - toE y‖ ≤ 2 * c := by
  rw [EuclideanSpace.norm_eq]
  have : ∑ i : Fin 4, ‖(toE x - toE y) i‖ ^ 2 ≤ (2 * c) ^ 2 := by
    have h1 : ∀ i : Fin 4, ‖(toE x - toE y) i‖ ^ 2 ≤ c ^ 2 := by
      intro i
      have e : (toE x - toE y) i = (x i : ℝ) - y i := by simp [toE]
      rw [e, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
    simp; ring
  exact (Real.sqrt_le_sqrt this).trans (Real.sqrt_sq (by linarith)).le

/-- Variance of an increment of the interpolation. -/
lemma S14_coupling_interp_var {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (g : ℝ → Z4 → Ω → ℝ) (hmem : ∀ s x, MemLp (g s x) 2 P) {N A S : ℝ} (hN : 1 ≤ N)
    (hA : 0 ≤ A)
    (hinc : ∀ s r : ℝ, |s| ≤ S → |r| ≤ S → ∀ x y : Z4,
      ∫ ω, (g s x ω - g r y ω) ^ 2 ∂P ≤ |s - r| + A * ‖toE x - toE y‖ ^ 2 / N ^ 2)
    (M : ℤ) (u v : Fin 5 → ℝ) (hu : ∀ i, |u i| ≤ S) (hv : ∀ i, |v i| ≤ S)
    (huM : ∀ i : Fin 4, |N * Fin.tail u i| ≤ M - 1)
    (hvM : ∀ i : Fin 4, |N * Fin.tail v i| ≤ M - 1) :
    ∫ ω, (S14_coupling_interp N M g u ω - S14_coupling_interp N M g v ω) ^ 2 ∂P
      ≤ (2 + 2 * (2 * S + 72) ^ 0 * (31104 ^ 2 * (A + 1)) * (2 * S)) * dist u v := by
  have Npos : 0 < N := one_pos.trans_le hN
  have S0 : 0 ≤ S := (abs_nonneg _).trans (hu 0)
  rw [pow_zero, mul_one]
  set δ := dist u v with hδ
  have δ0 : 0 ≤ δ := dist_nonneg
  have cδ : ∀ i, |u i - v i| ≤ δ := fun i => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist u v i
  have δS : δ ≤ 2 * S := by
    refine (dist_pi_le_iff (by linarith)).2 fun i => ?_
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hu i, hv i])
  set w := Fin.tail u with hw
  set w' := Fin.tail v with hw'
  set s := u 0 with hs
  set r := v 0 with hr
  have cw : ∀ i, |w i - w' i| ≤ δ := fun i => cδ i.succ
  set bx := S14_coupling_box M with hbx
  set φ := fun x => S14_coupling_tent N x w with hφ
  set ψ := fun x => S14_coupling_tent N x w' with hψ
  have sumφ : ∑ x ∈ bx, φ x = 1 := S14_coupling_tent_sum N M w huM
  have sumψ : ∑ x ∈ bx, ψ x = 1 := S14_coupling_tent_sum N M w' hvM
  -- the reference site
  set x0 : Z4 := fun i => ⌊N * w i⌋ with hx0
  set T1 := fun ω => ∑ x ∈ bx, φ x * (g s x ω - g r x ω) with hT1
  set T2 := fun ω => ∑ x ∈ bx, (φ x - ψ x) * (g r x ω - g r x0 ω) with hT2
  have split : (fun ω => (S14_coupling_interp N M g u ω - S14_coupling_interp N M g v ω) ^ 2)
      = fun ω => (T1 ω + T2 ω) ^ 2 := by
    funext ω
    have e1 : ∑ x ∈ bx, (φ x - ψ x) * (g r x0 ω) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, sumφ, sumψ, sub_self, zero_mul]
    have e2 : T2 ω = ∑ x ∈ bx, (φ x - ψ x) * g r x ω := by
      simp only [hT2]
      rw [show ∑ x ∈ bx, (φ x - ψ x) * (g r x ω - g r x0 ω)
          = ∑ x ∈ bx, (φ x - ψ x) * g r x ω - ∑ x ∈ bx, (φ x - ψ x) * (g r x0 ω) by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring, e1, sub_zero]
    rw [e2]
    congr 1
    simp only [S14_coupling_interp, hT1, ← hbx, ← hw, ← hw', ← hs, ← hr]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by simp only [hφ, hψ]; ring
  have mT1 : MemLp T1 2 P := by
    exact memLp_finsetSum _ fun x _ => ((hmem s x).sub (hmem r x)).const_mul _
  have mT2 : MemLp T2 2 P := by
    exact memLp_finsetSum _ fun x _ => ((hmem r x).sub (hmem r x0)).const_mul _
  have b1 : ∫ ω, T1 ω ^ 2 ∂P ≤ |s - r| := by
    have h := S14_coupling_sumSq (P := P) bx (fun x ω => g s x ω - g r x ω)
      (fun x _ => (hmem s x).sub (hmem r x)) φ (fun _ => √|s - r|)
      (fun _ _ => Real.sqrt_nonneg _) (fun x _ _ => by
        rw [Real.sq_sqrt (abs_nonneg _)]
        have := hinc s r (hu 0) (hv 0) x x
        simpa using this)
    refine h.trans_eq ?_
    have : ∑ a ∈ bx, |φ a| * √|s - r| = √|s - r| := by
      rw [Finset.sum_congr rfl fun a _ => by
        rw [abs_of_nonneg (S14_coupling_tent_nonneg N a w)], ← Finset.sum_mul, sumφ, one_mul]
    rw [this, Real.sq_sqrt (abs_nonneg _)]
  have b2 : ∫ ω, T2 ω ^ 2 ∂P ≤ (31104 ^ 2 * (A + 1)) * δ ^ 2 := by
    -- two regimes: close points and far points
    by_cases hclose : N * δ ≤ 1
    · set Sx : Finset Z4 := Fintype.piFinset fun i : Fin 4 => Finset.Icc (x0 i - 2) (x0 i + 3)
        with hSx
      have card : Sx.card = 1296 := by
        rw [hSx, Fintype.card_piFinset]
        have : ∀ i : Fin 4, (Finset.Icc (x0 i - 2) (x0 i + 3)).card = 6 := fun i => by
          rw [Int.card_Icc]
          have : x0 i + 3 + 1 - (x0 i - 2) = 6 := by ring
          rw [this]; rfl
        simp [this]
      have supp : ∀ x, φ x - ψ x ≠ 0 → x ∈ Sx := by
        intro x hx
        have h01 : φ x ≠ 0 ∨ ψ x ≠ 0 := by
          by_contra hc
          rw [not_or, not_not, not_not] at hc
          exact hx (by rw [hc.1, hc.2, sub_self])
        refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
        have f1 := Int.floor_le (N * w i)
        have f2 := Int.lt_floor_add_one (N * w i)
        have nd : |N * w i - N * w' i| ≤ 1 := by
          rw [← mul_sub, abs_mul, abs_of_pos Npos]
          exact (mul_le_mul_of_nonneg_left (cw i) Npos.le).trans hclose
        obtain ⟨n1, n2⟩ := abs_le.mp nd
        have key : (x0 i : ℝ) - 3 < x i ∧ (x i : ℝ) < x0 i + 4 := by
          simp only [hx0]
          rcases h01 with h | h
          · obtain ⟨t1, t2⟩ := abs_lt.mp (S14_coupling_tent_ne h i)
            constructor <;> linarith
          · obtain ⟨t1, t2⟩ := abs_lt.mp (S14_coupling_tent_ne h i)
            constructor <;> linarith
        have k1 : x0 i - 3 < x i := by exact_mod_cast key.1
        have k2 : x i < x0 i + 4 := by exact_mod_cast key.2
        omega
      set bb := 6 * √(A + 1) / N with hbb
      have bb0 : 0 ≤ bb := by positivity
      have h := S14_coupling_sumSq (P := P) bx (fun x ω => g r x ω - g r x0 ω)
        (fun x _ => (hmem r x).sub (hmem r x0)) (fun x => φ x - ψ x) (fun _ => bb)
        (fun _ _ => bb0) (fun x _ hx => by
          have h1 := hinc r r (hv 0) (hv 0) x x0
          rw [sub_self, abs_zero, zero_add] at h1
          refine h1.trans ?_
          have hxS := Fintype.mem_piFinset.1 (supp x hx)
          have n3 : ‖toE x - toE x0‖ ≤ 2 * 3 := by
            refine S14_coupling_norm_le x x0 (by norm_num) fun i => ?_
            have := Finset.mem_Icc.1 (hxS i)
            have : |x i - x0 i| ≤ 3 := abs_le.2 ⟨by omega, by omega⟩
            exact_mod_cast this
          have e : bb ^ 2 = (A + 1) * 6 ^ 2 / N ^ 2 := by
            rw [hbb, div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
          rw [e]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul (by linarith) (pow_le_pow_left₀ (norm_nonneg _) (n3.trans_eq (by
              norm_num)) 2)
            (sq_nonneg _) (by linarith))
      have tot : ∑ x ∈ bx, |φ x - ψ x| * bb ≤ 31104 * √(A + 1) * δ := by
        have e : ∑ x ∈ bx, |φ x - ψ x| * bb = ∑ x ∈ bx ∩ Sx, |φ x - ψ x| * bb := by
          refine (Finset.sum_subset Finset.inter_subset_left fun x hx hxn => ?_).symm
          have : φ x - ψ x = 0 := by
            by_contra hc
            exact hxn (Finset.mem_inter.2 ⟨hx, supp x hc⟩)
          rw [this, abs_zero, zero_mul]
        rw [e]
        have each : ∀ x ∈ bx ∩ Sx, |φ x - ψ x| * bb ≤ 4 * (N * δ) * bb := fun x _ =>
          mul_le_mul_of_nonneg_right (S14_coupling_tent_lip N Npos.le x w w' cw) bb0
        refine (Finset.sum_le_sum each).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have c2 : ((bx ∩ Sx).card : ℝ) ≤ 1296 := by
          have := Finset.card_le_card (Finset.inter_subset_right : bx ∩ Sx ⊆ Sx)
          rw [card] at this
          exact_mod_cast this
        refine (mul_le_mul_of_nonneg_right c2 (by positivity)).trans_eq ?_
        rw [hbb]; field_simp; ring
      refine h.trans ?_
      refine (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => by positivity) tot 2).trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    · have far : 1 < N * δ := not_le.1 hclose
      -- write `T2` as a double sum
      set pr := bx ×ˢ bx with hpr
      have e2 : T2 = fun ω => ∑ p ∈ pr, (φ p.1 * ψ p.2) * (g r p.1 ω - g r p.2 ω) := by
        funext ω
        have e1 : ∑ x ∈ bx, (φ x - ψ x) * (g r x0 ω) = 0 := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, sumφ, sumψ, sub_self, zero_mul]
        have l : T2 ω = ∑ x ∈ bx, φ x * g r x ω - ∑ y ∈ bx, ψ y * g r y ω := by
          simp only [hT2]
          rw [show ∑ x ∈ bx, (φ x - ψ x) * (g r x ω - g r x0 ω)
              = (∑ x ∈ bx, φ x * g r x ω - ∑ y ∈ bx, ψ y * g r y ω)
                - ∑ x ∈ bx, (φ x - ψ x) * (g r x0 ω) by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x _ => by ring, e1, sub_zero]
        have rr : ∑ p ∈ pr, (φ p.1 * ψ p.2) * (g r p.1 ω - g r p.2 ω)
            = (∑ x ∈ bx, φ x * g r x ω) * (∑ y ∈ bx, ψ y)
              - (∑ x ∈ bx, φ x) * (∑ y ∈ bx, ψ y * g r y ω) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, hpr,
            Finset.sum_product]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [l, rr, sumφ, sumψ, mul_one, one_mul]
      set bb := 6 * √(A + 1) * δ with hbb
      have bb0 : 0 ≤ bb := by positivity
      have h := S14_coupling_sumSq (P := P) pr (fun p ω => g r p.1 ω - g r p.2 ω)
        (fun p _ => (hmem r p.1).sub (hmem r p.2)) (fun p => φ p.1 * ψ p.2) (fun _ => bb)
        (fun _ _ => bb0) (fun p _ hp => by
          obtain ⟨p1, p2⟩ := mul_ne_zero_iff.1 hp
          have h1 := hinc r r (hv 0) (hv 0) p.1 p.2
          rw [sub_self, abs_zero, zero_add] at h1
          refine h1.trans ?_
          have n3 : ‖toE p.1 - toE p.2‖ ≤ 2 * (3 * (N * δ)) := by
            refine S14_coupling_norm_le _ _ (by positivity) fun i => ?_
            have t1 := S14_coupling_tent_ne p1 i
            have t2 := S14_coupling_tent_ne p2 i
            have nd : |N * w i - N * w' i| ≤ N * δ := by
              rw [← mul_sub, abs_mul, abs_of_pos Npos]
              exact mul_le_mul_of_nonneg_left (cw i) Npos.le
            obtain ⟨a1, a2⟩ := abs_lt.mp t1
            obtain ⟨c1, c2⟩ := abs_lt.mp t2
            obtain ⟨n1, n2⟩ := abs_le.mp nd
            exact abs_le.2 ⟨by linarith, by linarith⟩
          have e : bb ^ 2 = (A + 1) * (2 * (3 * (N * δ))) ^ 2 / N ^ 2 := by
            rw [hbb, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; field_simp; ring
          rw [e]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul (by linarith) (pow_le_pow_left₀ (norm_nonneg _) n3 2)
            (sq_nonneg _) (by linarith))
      have tot : ∑ p ∈ pr, |φ p.1 * ψ p.2| * bb = bb := by
        rw [Finset.sum_congr rfl fun p _ => by
          rw [abs_of_nonneg (mul_nonneg (S14_coupling_tent_nonneg N p.1 w)
            (S14_coupling_tent_nonneg N p.2 w'))], ← Finset.sum_mul, hpr, Finset.sum_product]
        dsimp only
        rw [← Finset.sum_mul_sum, sumφ, sumψ, one_mul, one_mul]
      rw [e2]
      refine h.trans ?_
      rw [tot, hbb, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)) (sq_nonneg δ)
  have mono : ∫ ω, (T1 ω + T2 ω) ^ 2 ∂P
      ≤ 2 * ∫ ω, T1 ω ^ 2 ∂P + 2 * ∫ ω, T2 ω ^ 2 ∂P := by
    have i1 : Integrable (fun ω => 2 * T1 ω ^ 2) P := mT1.integrable_sq.const_mul 2
    have i2 : Integrable (fun ω => 2 * T2 ω ^ 2) P := mT2.integrable_sq.const_mul 2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono (mT1.add mT2).integrable_sq (i1.add i2) fun ω => ?_
    nlinarith [sq_nonneg (T1 ω - T2 ω)]
  rw [split]
  have sr : |s - r| ≤ δ := cδ 0
  have c0 : 0 ≤ 31104 ^ 2 * (A + 1) := by positivity
  have d2 : δ ^ 2 ≤ 2 * S * δ := by
    rw [sq]; exact mul_le_mul_of_nonneg_right δS δ0
  have d3 := mul_le_mul_of_nonneg_left d2 c0
  have e : (2 + 2 * (31104 ^ 2 * (A + 1)) * (2 * S)) * δ
      = 2 * δ + 2 * ((31104 ^ 2 * (A + 1)) * (2 * S * δ)) := by ring
  rw [e]
  linarith

/-- The oscillation on the grid is small with large probability, uniformly in the mesh. -/
lemma S14_coupling_moduli (R : ℕ) {A : ℝ} (hA : 0 ≤ A) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (j : ℕ) (N0 : ℝ), ∀ N : ℝ, N0 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (g : ℝ → Z4 → Ω → ℝ),
      IsGaussianProcess (fun p : ℝ × Z4 => g p.1 p.2) P → (∀ s x, ∫ ω, g s x ω ∂P = 0) →
      (∀ s x, Measurable (g s x)) → (∀ x ω, Continuous fun s => g s x ω) →
      (∀ s r : ℝ, |s| ≤ R + 1 → |r| ≤ R + 1 → ∀ x y : Z4,
        ∫ ω, (g s x ω - g r y ω) ^ 2 ∂P ≤ |s - r| + A * ‖toE x - toE y‖ ^ 2 / N ^ 2) →
      P {ω | ENNReal.ofReal η < S14_coupling_osc R j (S14_coupling_grid N g ω)}
        ≤ ENNReal.ofReal ε := by
  set S : ℝ := R + 1 with hS
  have S0 : 0 ≤ S := by positivity
  set M1 := 2 + 2 * (31104 ^ 2 * (A + 1)) * (2 * S) with hM1
  have M10 : 0 ≤ M1 := by positivity
  obtain ⟨δ, δ0, hK⟩ := LatticeProb.kolmogorovModulusPi 5 (fun _ => -S) (fun _ => S) 12 6
    (M1 ^ 6 * S14_coupling_m12) (by norm_num) (by norm_num) ε η hε hη
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos δ0) (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨j, max 1 (4 / δ), ?_⟩
  intro N hN Ω _ P _ g hg hg0 hgm hgc hinc
  have N1 : 1 ≤ N := (le_max_left _ _).trans hN
  have Npos : 0 < N := one_pos.trans_le N1
  have N1δ : 1 / N < δ / 2 := by
    have h4 : 4 / δ ≤ N := (le_max_right _ _).trans hN
    rw [div_le_iff₀ δ0] at h4
    rw [div_lt_iff₀ Npos]
    nlinarith
  have hmem : ∀ s x, MemLp (g s x) 2 P := fun s x => by
    have h := S14_coupling_gsum hg (fun _ : Unit => (s, x)) (fun _ => 1)
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at h
    exact h.memLp_two
  set bN : ℤ := ⌈N * S⌉ + 2 with hbN
  have hbNle : N * S ≤ bN - 1 := by
    have := Int.le_ceil (N * S)
    rw [hbN]; push_cast; linarith
  have hM : ∀ u : Fin 5 → ℝ, (∀ i, |u i| ≤ S) → ∀ i : Fin 4, |N * Fin.tail u i| ≤ bN - 1 := by
    intro u hu i
    rw [abs_mul, abs_of_pos Npos]
    exact (mul_le_mul_of_nonneg_left (hu i.succ) Npos.le).trans hbNle
  set Y := S14_coupling_interp N bN g with hY
  have Ym : ∀ u, Measurable (Y u) := fun u =>
    Finset.measurable_sum _ fun x _ => (hgm _ x).const_mul _
  have Yc : ∀ ω, Continuous fun u => Y u ω := by
    intro ω
    refine continuous_finsetSum _ fun x _ => ?_
    refine Continuous.mul ?_ ((hgc x ω).comp (continuous_apply 0))
    refine continuous_finsetProd _ fun i _ => ?_
    have : Continuous fun u : Fin 5 → ℝ => Fin.tail u i := continuous_apply i.succ
    exact continuous_const.max (continuous_const.sub
      ((continuous_const.mul this).sub continuous_const).abs)
  have mem_box : ∀ u ∈ Set.Icc (fun _ : Fin 5 => -S) (fun _ => S), ∀ i, |u i| ≤ S :=
    fun u hu i => abs_le.2 ⟨hu.1 i, hu.2 i⟩
  have mom : ∀ u ∈ Set.Icc (fun _ : Fin 5 => -S) (fun _ => S),
      ∀ v ∈ Set.Icc (fun _ : Fin 5 => -S) (fun _ => S),
      Integrable (fun ω => |Y u ω - Y v ω| ^ (12 : ℝ)) P ∧
        ∫ ω, |Y u ω - Y v ω| ^ (12 : ℝ) ∂P ≤ M1 ^ 6 * S14_coupling_m12 * dist u v ^ (6 : ℝ) := by
    intro u hu v hv
    have hu' := mem_box u hu
    have hv' := mem_box v hv
    have var := S14_coupling_interp_var g hmem N1 hA hinc bN u v hu' hv' (hM u hu') (hM v hv')
    rw [pow_zero, mul_one, ← hM1, ← hY] at var
    set bx := S14_coupling_box bN with hbx
    set m : bx ⊕ bx → ℝ × Z4 := Sum.elim (fun x => (u 0, x.1)) (fun x => (v 0, x.1)) with hm
    set c : bx ⊕ bx → ℝ := Sum.elim (fun x => S14_coupling_tent N x.1 (Fin.tail u))
      (fun x => -S14_coupling_tent N x.1 (Fin.tail v)) with hc
    have eD : (fun ω => Y u ω - Y v ω) = fun ω => ∑ a, c a * g (m a).1 (m a).2 ω := by
      funext ω
      rw [Fintype.sum_sum_type]
      simp only [hc, hm, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, hY,
        S14_coupling_interp, ← hbx, sub_eq_add_neg]
      rw [← Finset.sum_coe_sort bx (fun x => S14_coupling_tent N x (Fin.tail u) * g (u 0) x ω),
        ← Finset.sum_coe_sort bx (fun x => S14_coupling_tent N x (Fin.tail v) * g (v 0) x ω)]
    have gD : HasGaussianLaw (fun ω => Y u ω - Y v ω) P := by
      rw [eD]; exact S14_coupling_gsum hg m c
    have cD : ∫ ω, (Y u ω - Y v ω) ∂P = 0 := by
      have : (fun ω => Y u ω - Y v ω) = fun ω => ∑ a, c a * g (m a).1 (m a).2 ω := eD
      rw [this, integral_finsetSum _ fun a _ => ((hmem _ _).integrable one_le_two).const_mul _]
      exact Finset.sum_eq_zero fun a _ => by rw [integral_const_mul, hg0, mul_zero]
    have p12 := S14_coupling_pow12 gD cD
    have r12 : ∀ t : ℝ, |t| ^ (12 : ℝ) = |t| ^ (12 : ℕ) := fun t => by
      rw [← Real.rpow_natCast]; norm_num
    have r6 : dist u v ^ (6 : ℝ) = dist u v ^ (6 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    simp only [r12, r6]
    refine ⟨p12.1, ?_⟩
    rw [p12.2]
    have v0 : 0 ≤ ∫ ω, (Y u ω - Y v ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have h6 := pow_le_pow_left₀ v0 var 6
    rw [mul_pow] at h6
    refine (mul_le_mul_of_nonneg_right h6 S14_coupling_m12_nonneg).trans_eq ?_
    ring
  have bad := hK P inferInstance Y Ym (fun u hu v hv => (mom u hu v hv).1)
    (fun u hu v hv => (mom u hu v hv).2) (fun ω => (Yc ω).continuousOn)
  refine le_trans (measure_mono fun ω hω => ?_) bad
  have hω' : ENNReal.ofReal η < S14_coupling_osc R j (S14_coupling_grid N g ω) := hω
  unfold S14_coupling_osc at hω'
  obtain ⟨⟨⟨d, d'⟩, h1, h2, h3⟩, hlt⟩ := lt_iSup_iff.1 hω'
  have hlt' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη.le).1 hlt
  -- the grid points as points of the box
  have key : ∀ d : Fin 5 → ℚ, (∀ i, |(d i : ℝ)| ≤ R) →
      ∃ u : Fin 5 → ℝ, u ∈ Set.Icc (fun _ : Fin 5 => -S) (fun _ => S) ∧
        Y u ω = S14_coupling_grid N g ω d ∧ u 0 = d 0 ∧
        ∀ i : Fin 4, Fin.tail u i ≤ d i.succ ∧ (d i.succ : ℝ) - 1 / N ≤ Fin.tail u i := by
    intro d hd
    set z := cell N (S14_coupling_ptR (Fin.tail d)) with hz
    set u : Fin 5 → ℝ := Fin.cons (d 0 : ℝ) (fun i => (z i : ℝ) / N) with hu
    have ut : ∀ i : Fin 4, Fin.tail u i = z i / N := fun i => by rw [hu, Fin.tail_cons]
    have zi : ∀ i : Fin 4, z i = ⌊N * (d i.succ : ℝ)⌋ := fun i => rfl
    have bnd : ∀ i : Fin 4, (z i : ℝ) / N ≤ d i.succ ∧ (d i.succ : ℝ) - 1 / N ≤ z i / N := by
      intro i
      have f1 := Int.floor_le (N * (d i.succ : ℝ))
      have f2 := Int.lt_floor_add_one (N * (d i.succ : ℝ))
      rw [zi i]
      constructor
      · rw [div_le_iff₀ Npos]; linarith
      · rw [le_div_iff₀ Npos, sub_mul, one_div_mul_cancel Npos.ne']; linarith
    have N1' : 1 / N ≤ 1 := by rw [div_le_one Npos]; exact N1
    have ub : ∀ i, |u i| ≤ S := by
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · rw [hu, Fin.cons_zero]; exact (hd 0).trans (by linarith)
      · rw [hu, Fin.cons_succ]
        obtain ⟨b1, b2⟩ := bnd k
        obtain ⟨d1, d2⟩ := abs_le.mp (hd k.succ)
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have zmem : z ∈ S14_coupling_box bN := by
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
      have h5 := hM u ub i
      rw [ut i, mul_div_cancel₀ _ Npos.ne'] at h5
      obtain ⟨z1, z2⟩ := abs_le.mp h5
      have k1 : -(bN - 1) ≤ z i := by exact_mod_cast z1
      have k2 : z i ≤ bN - 1 := by exact_mod_cast z2
      omega
    refine ⟨u, ⟨fun i => (abs_le.mp (ub i)).1, fun i => (abs_le.mp (ub i)).2⟩, ?_, ?_,
      fun i => ?_⟩
    · rw [hY, S14_coupling_interp_site Npos g u ω z zmem ut]
      rfl
    · rw [hu, Fin.cons_zero]
    · rw [ut i]; exact bnd i
  obtain ⟨u, um, uY, u0, ut⟩ := key d h1
  obtain ⟨v, vm, vY, v0, vt⟩ := key d' h2
  refine ⟨u, um, v, vm, ?_, ?_⟩
  · refine (dist_pi_lt_iff δ0).2 fun i => ?_
    rw [Real.dist_eq]
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [u0, v0]
      exact (h3 0).trans_lt (hj.trans (half_lt_self δ0))
    · have a := ut k
      have b := vt k
      obtain ⟨c1, c2⟩ := abs_le.mp (h3 k.succ)
      change |Fin.tail u k - Fin.tail v k| < δ
      exact abs_lt.2 ⟨by linarith [a.1, a.2, b.1, b.2], by linarith [a.1, a.2, b.1, b.2]⟩
  · rw [uY, vY]; exact hlt'

end D4
