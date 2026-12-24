/-
The analysis of the Laplace transforms: the two errors of the coupling vanish on the scale
`n ≤ ε^(-2k)`, the approximate quadratic equation has its positive root as limit, and `ν₀` is bounded
and linear on real functions of states.

Text: line 159.
-/
import LongRange.StageBSeed
import LongRange.Tree.RealOps

open MeasureTheory ArwMonotonicity Filter
open scoped Topology

namespace ArwLongrange.StageB.Laplace

/-! ## The errors of the coupling -/

lemma sqrt_le_inv_pow {e : ℝ} {n k : ℕ} (he : 0 < e) (h : (n : ℝ) ≤ e⁻¹ ^ (2 * k)) :
    Real.sqrt n ≤ e⁻¹ ^ k := by
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg (inv_nonneg.2 he.le) _)]

lemma tendsto_sqrt_mul_pow {e : ℕ → ℝ} {n : ℕ → ℕ} {k : ℕ} (he : Tendsto e atTop (𝓝 0))
    (hpos : ∀ᶠ m in atTop, 0 < e m) (hn : ∀ m, (n m : ℝ) ≤ (e m)⁻¹ ^ (2 * k)) :
    Tendsto (fun m => Real.sqrt (n m) * e m ^ (2 * k + 1)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m => e m ^ (k + 1)) atTop (𝓝 0) := by
    simpa using he.pow (k + 1)
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [hpos] with m hm
    exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hm.le _)
  filter_upwards [hpos] with m hm
  refine (mul_le_mul_of_nonneg_right (sqrt_le_inv_pow hm (hn m))
    (pow_nonneg hm.le _)).trans_eq ?_
  rw [show 2 * k + 1 = k + (k + 1) by ring, pow_add (e m), ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hm.ne', one_pow, one_mul]

lemma tendsto_sqrt_mul_exp {e : ℕ → ℝ} {n : ℕ → ℕ} {k B : ℕ} (hB : 3 * k + 1 ≤ B) {t : ℝ}
    (ht : 0 < t) (he : Tendsto e atTop (𝓝 0)) (hpos : ∀ᶠ m in atTop, 0 < e m)
    (hn : ∀ m, (n m : ℝ) ≤ (e m)⁻¹ ^ (2 * k)) (hn1 : ∀ᶠ m in atTop, 1 ≤ n m) :
    Tendsto (fun m => Real.sqrt (n m)
      * Real.exp (-(t / n m * ((⌈(e m)⁻¹ ^ B⌉₊ - 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m => 2 / t * e m) atTop (𝓝 0) := by
    simpa using he.const_mul (2 / t)
  refine squeeze_zero' (Eventually.of_forall fun m =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) ?_ h0
  filter_upwards [hpos, hn1, he.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)]
    with m hm h1 h2
  set X : ℝ := (e m)⁻¹ with hX
  have hX2 : 2 ≤ X := by
    rw [hX, le_inv_comm₀ two_pos hm]
    simpa using h2
  have hX0 : 0 < X := by linarith
  have hXB : (2 : ℝ) ≤ X ^ B := hX2.trans (le_self_pow₀ (by linarith) (by omega))
  set N : ℕ := ⌈X ^ B⌉₊ - 1 with hN
  have hNge : X ^ B / 2 ≤ (N : ℝ) := by
    have h3 : X ^ B ≤ (⌈X ^ B⌉₊ : ℝ) := Nat.le_ceil _
    have h4 : 1 ≤ ⌈X ^ B⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
    rw [hN, Nat.cast_sub h4, Nat.cast_one]
    linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNge
  have hn0 : (0 : ℝ) < n m := by exact_mod_cast h1
  have hy : 0 < t / n m * N := by positivity
  have hexp : Real.exp (-(t / n m * N)) ≤ (t / n m * N)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hy (by linarith [Real.add_one_le_exp (t / n m * N)])
  have hsq := sqrt_le_inv_pow hm (hn m)
  refine (mul_le_mul hsq hexp (Real.exp_pos _).le (pow_nonneg hX0.le _)).trans ?_
  have key : X ^ k * (n m : ℝ) * X ≤ X ^ B := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hn m) (pow_nonneg hX0.le _)) hX0.le).trans ?_
    rw [← pow_add, ← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have h5 : X ^ k * (n m : ℝ) * X ≤ 2 * N := key.trans (by linarith)
  have e1 : e m = X⁻¹ := by rw [hX, inv_inv]
  have e2 : X ^ k * (t / n m * N)⁻¹ = X ^ k * (n m : ℝ) * X / (t * N * X) := by
    field_simp
  have e3 : 2 / t * e m = 2 * N / (t * N * X) := by
    rw [e1]
    field_simp
  rw [e2, e3]
  exact div_le_div_of_nonneg_right h5 (by positivity)

/-! ## The approximate quadratic equation -/

/-- If `x ≥ 0` and `c x^2 - t - b x = o (t + x^2)` with `b → a`, then `x` tends to the positive root
of `c x^2 - a x - t`. -/
lemma tendsto_root {c t a : ℝ} (hc : 0 < c) (ht : 0 < t) {x b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 a))
    (h : ∀ η > 0, ∀ᶠ m in atTop, 0 ≤ x m ∧ |c * x m ^ 2 - t - b m * x m| ≤ η * (t + x m ^ 2)) :
    Tendsto x atTop (𝓝 ((a + Real.sqrt (a ^ 2 + 4 * c * t)) / (2 * c))) := by
  set M : ℝ := max 1 (2 * (|a| + 1 + 2 * t) / c) with hM
  have hbound : ∀ᶠ m in atTop, 0 ≤ x m ∧ x m ≤ M := by
    have hb1 : ∀ᶠ m in atTop, b m ≤ |a| + 1 :=
      hb.eventually_le_const (lt_of_le_of_lt (le_abs_self a) (lt_add_one _))
    filter_upwards [h (min (c / 2) 1) (lt_min (half_pos hc) one_pos), hb1] with m ⟨h0, h1⟩ h2
    refine ⟨h0, ?_⟩
    by_cases hx1 : x m ≤ 1
    · exact hx1.trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hc]
    have h3 := (le_abs_self _).trans h1
    have h4 : min (c / 2) 1 * (t + x m ^ 2) ≤ t + c / 2 * x m ^ 2 := by
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left ht.le (min_le_right _ _))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    have h5 : b m * x m ≤ (|a| + 1) * x m := mul_le_mul_of_nonneg_right h2 h0
    have h6 : 2 * t ≤ 2 * t * x m := le_mul_of_one_le_right (by linarith) (by linarith)
    have h7 : c / 2 * x m * x m ≤ (|a| + 1 + 2 * t) * x m := by nlinarith
    have h8 := le_of_mul_le_mul_right h7 (by linarith)
    linarith
  have hf : Tendsto (fun m => c * x m ^ 2 - a * x m - t) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    set η' : ℝ := η / (2 * (t + M ^ 2)) with hη'
    have hη'0 : 0 < η' := div_pos hη (by positivity)
    have hba : ∀ᶠ m in atTop, dist (b m) a < η / (2 * M) :=
      Metric.tendsto_nhds.1 hb _ (div_pos hη (by positivity))
    filter_upwards [h η' hη'0, hbound, hba] with m ⟨h0, h1⟩ ⟨_, h2⟩ h3
    rw [Real.dist_eq, sub_zero]
    rw [Real.dist_eq] at h3
    have e : c * x m ^ 2 - a * x m - t
        = (c * x m ^ 2 - t - b m * x m) + (b m - a) * x m := by ring
    have h4 : |c * x m ^ 2 - t - b m * x m| ≤ η / 2 := by
      refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (pow_le_pow_left₀ h0 h2 2)) hη'0.le).trans_eq ?_)
      rw [hη']
      field_simp
    have h5 : |(b m - a) * x m| < η / 2 := by
      rw [abs_mul, abs_of_nonneg h0]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) ?_
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_right h3 hM0) (le_of_eq ?_)
      field_simp
    rw [e]
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  set D : ℝ := a ^ 2 + 4 * c * t with hD
  have hD0 : 0 ≤ D := by positivity
  set y : ℝ := (a + Real.sqrt D) / (2 * c) with hy
  set w : ℝ := (a - Real.sqrt D) / (2 * c) with hw
  have hlt : |a| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [hD]; nlinarith [mul_pos hc ht])
  have hw0 : w < 0 :=
    div_neg_of_neg_of_pos (by linarith [le_abs_self a]) (by linarith)
  have hfac : ∀ z : ℝ, c * z ^ 2 - a * z - t = c * (z - y) * (z - w) := by
    intro z
    have hs := Real.mul_self_sqrt hD0
    have e : c * (z - y) * (z - w)
        = c * z ^ 2 - a * z + (a * a - Real.sqrt D * Real.sqrt D) / (4 * c) := by
      rw [hy, hw]
      field_simp
      ring
    rw [e, hs, hD]
    field_simp
    ring
  have hk : 0 < c * (-w) := mul_pos hc (neg_pos.2 hw0)
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun m => |c * x m ^ 2 - a * x m - t| / (c * (-w))) atTop (𝓝 0) := by
    simpa using hf.abs.div_const (c * (-w))
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [hbound] with m ⟨h1, _⟩
  rw [Real.dist_eq, le_div_iff₀ hk, hfac, abs_mul, abs_mul, abs_of_pos hc,
    abs_of_pos (show 0 < x m - w by linarith)]
  have := mul_le_mul_of_nonneg_left (show -w ≤ x m - w by linarith)
    (mul_nonneg (abs_nonneg (x m - y)) hc.le)
  linarith

/-! ## `ν₀` on real functions -/

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ}

lemma nuZero_cast (P : G → ℝ) (s r p : ℝ) (f : TState G h → ℝ) :
    nuZero P s (r : ℂ) (p : ℂ) (fun x => (f x : ℂ)) = ((nuZero P s r p f : ℝ) : ℂ) := by
  unfold nuZero rootMean
  simp [oldSum, emitSum, bern, binw, visits_cast]

/-- `ν₀` is bounded and linear on real functions of states. -/
lemma nuZero_real (hO : OperatorPiece) (h : ℕ) (h1 : 1 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ),
      IsStepLaw P δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ (q V : TState G h → ℝ) (v B E : ℝ),
        (∀ t, |V t| ≤ B) → (∀ t, |q t - v * V t| ≤ E) →
          |nuZero P s r p q - v * nuZero P s r p V| ≤ C * E := by
  obtain ⟨C, hC, H⟩ := hO h h1
  refine ⟨C, hC, fun G _ _ P δ hP s hs r hr p hp q V v B E hV hE => ?_⟩
  have hn : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖(x : ℂ)‖ ≤ 2 := fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.trans one_le_two
  obtain ⟨-, -, H⟩ := H G P δ hP s hs r p (hn r hr) (hn p hp)
  set f : TState G h → ℂ := fun x => (V x : ℂ) with hf
  set g : TState G h → ℂ := fun x => ((q x - v * V x : ℝ) : ℂ) with hg
  have hbg : ∀ {M : ℝ}, E ≤ M → Bdd M g := fun hM t => by
    rw [hg, Complex.norm_real, Real.norm_eq_abs]
    exact (hE t).trans hM
  have hbf : Bdd (max B E) f := fun t => by
    rw [hf, Complex.norm_real, Real.norm_eq_abs]
    exact (hV t).trans (le_max_left _ _)
  have hlin := ((H f g (max B E) hbf (hbg (le_max_right _ _))).2.2.2.2 (v : ℂ)).2.2
  have hbound := (H g g E (hbg le_rfl) (hbg le_rfl)).2.2.1
  have e : (fun x => (v : ℂ) * f x + g x) = fun x => (q x : ℂ) := by
    funext x
    simp only [hf, hg]
    push_cast
    ring
  rw [e, nuZero_cast, hf, nuZero_cast] at hlin
  have e2 : nuZero P s (r : ℂ) (p : ℂ) g
      = ((nuZero P s r p q - v * nuZero P s r p V : ℝ) : ℂ) := by
    push_cast
    rw [hlin]
    ring
  rwa [e2, Complex.norm_real, Real.norm_eq_abs] at hbound

end ArwLongrange.StageB.Laplace
