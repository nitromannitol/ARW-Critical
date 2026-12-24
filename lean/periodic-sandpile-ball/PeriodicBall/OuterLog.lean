import PeriodicBall.InnerLog

/-!
# Row 25: the outer bound with the logarithmic error

Log lines 71-75 (AI-generated text, unverified). With `T` the largest excess `|x| - R` of a site that
sends, the maximum principle on the set of these sites gives `q ≤ C T log (2 + R)` near the sphere and
beyond, and the strict subharmonicity at an outermost site gives `T² ≤ C T log (2 + R)`. The last step
is the argument of lines 468-478 of the main text with the new bound, so row 13 is not used.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

open Digraph

noncomputable section

namespace LogComparison

open SummedDiff

variable {d : ℕ}

/-! ## The maximum principle and the square of the distance -/

theorem lap_sub (f g : Cell d → ℝ) (x : Cell d) :
    (zd d).laplacian (fun y => f y - g y) x = (zd d).laplacian f x - (zd d).laplacian g x := by
  simp only [laplacian_eq]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem max_principle (h18 : Row18) (hd : 2 ≤ d) (U : Finset (Cell d)) (f : Cell d → ℝ)
    (hf : ∀ z ∈ U, 0 ≤ (zd d).laplacian f z) {x : Cell d} (hx : x ∈ U) :
    ∃ y, y ∉ U ∧ (∃ z ∈ U, ∃ i : Dir d, y = z + step i) ∧ f x ≤ f y := by
  have hx' : x ∈ (U : Set (Cell d)) := Finset.mem_coe.2 hx
  have hneg : ∀ z, (zd d).laplacian (fun y => -f y) z = -(zd d).laplacian f z := by
    intro z
    simp only [laplacian_eq]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨y, hy, hle⟩ := h18 d (by omega) (U : Set (Cell d)) U.finite_toSet ⟨x, hx'⟩
    (fun y => -f y) (fun z hz => by
      rw [hneg]
      linarith [hf z (Finset.mem_coe.1 hz)]) x hx'
  obtain ⟨hyU, z, hz, i, hyz⟩ := exists_step hy
  exact ⟨y, fun h => hyU (Finset.mem_coe.2 h), ⟨z, Finset.mem_coe.1 hz, i, hyz⟩,
    neg_le_neg_iff.1 hle⟩

theorem cellPoint_neg (x : Cell d) : cellPoint (-x) = -cellPoint x := by
  ext j
  simp [cellPoint]

theorem eq_of_rad (x y : Cell d) (h : rad x y = 0) : y = x := by
  have h1 : cellPoint (y - x) = 0 := norm_eq_zero.1 h
  funext j
  have h2 : cellPoint (y - x) j = 0 := by rw [h1]; rfl
  have h3 : ((y j - x j : ℤ) : ℝ) = 0 := h2
  have h4 : y j - x j = 0 := by exact_mod_cast h3
  omega

/-- The Laplacian of `|y - x|²`, as a sum over the `2d` neighbours. -/
theorem lap_sq (x y : Cell d) : (zd d).laplacian (fun z => rad x z ^ 2) y = 2 * d := by
  have h : ∀ i : Dir d, rad x (y + step i) ^ 2 - rad x y ^ 2 =
      2 * inner ℝ (cellPoint (y - x)) (cellPoint (step i)) + 1 := by
    intro i
    have e : cellPoint (y + step i - x) = cellPoint (y - x) + cellPoint (step i) := by
      rw [← cellPoint_add]
      congr 1
      abel
    unfold rad
    rw [e, norm_add_sq_real, norm_step]
    ring
  rw [laplacian_eq, Finset.sum_congr rfl fun i _ => h i, Fintype.sum_prod_type]
  have h2 : ∀ j : Fin d, ∑ b : Bool,
      (2 * inner ℝ (cellPoint (y - x)) (cellPoint (step (j, b))) + 1) = 2 := by
    intro j
    rw [Fintype.sum_bool, step_true, cellPoint_neg, inner_neg_right]
    ring
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm]

/-! ## Sites that send -/

theorem input_zero {n ℓ : ℕ} {p : Cell d → ℤ} (hp : ∀ x, |p x| ≤ onBall ℓ ((bigD d : ℤ) + 1) x)
    {x : Cell d} (hx : (ℓ : ℝ) < ‖cellPoint x‖) : (point n + p : Cell d → ℤ) x = 0 := by
  have h0 : x ≠ 0 := by
    rintro rfl
    have : ‖cellPoint (0 : Cell d)‖ = 0 := by
      have := rad_self (0 : Cell d)
      rwa [rad_zero] at this
    rw [this] at hx
    exact absurd hx (not_lt.2 (Nat.cast_nonneg ℓ))
  have h := hp x
  unfold onBall at h
  rw [if_neg (not_le.2 hx)] at h
  simp [point, h0, abs_nonpos_iff.1 h]

theorem input_finite {n ℓ : ℕ} {p : Cell d → ℤ}
    (hp : ∀ x, |p x| ≤ onBall ℓ ((bigD d : ℤ) + 1) x) : (Function.support (point n + p : Cell d → ℤ)).Finite := by
  refine (box (0 : Cell d) ℓ).finite_toSet.subset fun y hy => Finset.mem_coe.2 (mem_box ?_)
  rw [rad_zero]
  exact not_lt.1 fun h => hy (input_zero hp h)

/-- `q` is strictly subharmonic at a site that sends, outside the central region (eq:div). -/
theorem lap_full_ge (h8 : Row08) (hd : 2 ≤ d) {n ℓ : ℕ} {p F : Cell d → ℤ}
    (hp : ∀ x, |p x| ≤ onBall ℓ ((bigD d : ℤ) + 1) x) (hF : Done (point n + p) F) {x : Cell d}
    (hx : (ℓ : ℝ) < ‖cellPoint x‖) (hFx : 0 < F x) :
    (12 : ℝ) * d ^ 2 ≤ (zd d).laplacian (fun y => (full F y : ℝ)) x := by
  have h1 := ((((h8 d hd).2.1 _ (input_finite hp)).2 F hF.run).1 x hFx)
  obtain ⟨h2, h3⟩ := (h8 d hd).2.2 (point n + p) F x
  have h4 := (abs_le.1 h3).1
  rw [h2, input_zero hp hx]
  have h5 : (bigK d : ℝ) ≤ height (point n + p) F x := by exact_mod_cast h1
  have h6 : -(2 * (d : ℝ)) ≤ errE F x := by exact_mod_cast h4
  rw [bigK_eq] at h5
  push_cast
  linarith

/-- The maximum principle on the set of sites that send (log lines 71-72). -/
theorem upper (h8 : Row08) (h18 : Row18) (h21 : Row21) (hd : 2 ≤ d) {n : ℕ} {p F : Cell d → ℤ}
    {C : ℝ}
    (hγ : ∀ x, (zd d).laplacian (gam d n) x =
      2 * d * (1 - (n : ℝ) / bigK d * (if x = 0 then 1 else 0)))
    (hlow : ∀ y : Cell d, -C ≤ gam d n y) (hF : Done (point n + p) F)
    (hfin : (Function.support (point n + p : Cell d → ℤ)).Finite)
    (S : Finset (Cell d)) (hS : ∀ y, y ∈ S ↔ 0 < F y) {x : Cell d} (hx : x ∈ S) :
    2 * d / bigK d * (full F x : ℝ) ≤ gam d n x + C +
      |gsum S (fun y => (errE F y : ℝ)) x| + |gsum S (fun y => (p y : ℝ)) x| := by
  have hF0 : ∀ y, 0 ≤ F y := (h8 d hd).1 _ _ hF.run
  obtain ⟨y, hy, -, hle⟩ := max_principle h18 hd S (comp n p F S) (fun z hz => by
    rw [lap_comp h8 h21 hd p F hγ S hz]
    have h1 : (bigK d : ℝ) ≤ height (point n + p) F z := by
      exact_mod_cast (((h8 d hd).2.1 _ hfin).2 F hF.run).1 z ((hS z).1 hz)
    exact mul_nonneg (by positivity) (by linarith)) hx
  have hFy : F y = 0 := le_antisymm (not_lt.1 fun h => hy ((hS y).2 h)) (hF0 y)
  have hqy : full F y = 0 := by simp [full, hFy]
  have h6 := (abs_le.1 (abs_part hd S p F x)).1
  have h7 := hlow y
  unfold comp at hle
  rw [gsum_off h21 hd S _ hy, hqy, Int.cast_zero, mul_zero, mul_zero, add_zero] at hle
  linarith

/-- The logarithm of row 23 on the larger domain. -/
theorem log_le {R L t : ℝ} (hR : 4 ≤ R) (hL0 : 0 ≤ L) (hL : L ≤ 2 * R + 1) (ht : 1 ≤ t) :
    Real.log (2 + L / t) ≤ 2 * Real.log (2 + R) := by
  have ht0 : 0 < t := by linarith
  have a1 : 2 + L / t ≤ (2 + R) ^ 2 := by
    have h1 := div_le_self hL0 ht
    have h2 : (2 + R) ^ 2 = 4 + 4 * R + R ^ 2 := by ring
    have h3 := sq_nonneg R
    linarith
  calc Real.log (2 + L / t) ≤ Real.log ((2 + R) ^ 2) := Real.log_le_log (by positivity) a1
    _ = 2 * Real.log (2 + R) := by
        rw [Real.log_pow]
        norm_num

/-- The arithmetic of the bound near the sphere. -/
theorem arith_outer {k C₀ C₂ T lam t g e i q lg : ℝ} (hk : 0 < k) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (hT : 2 < T) (hlam : 1 / 2 ≤ lam) (ht : 0 ≤ t) (ht3 : t ≤ 3 + T) (hg : g ≤ C₂)
    (hlg : lg ≤ 2 * lam) (he : e ≤ C₀ * t * lg) (hi : i ≤ C₀ * t)
    (h1 : k * q ≤ g + C₂ + e + i) : q ≤ 1 / k * (10 * C₀ + 2 * C₂) * (T * lam) := by
  have hTl : 2 * (1 / 2) ≤ T * lam := mul_le_mul hT.le hlam (by norm_num) (by linarith)
  have h5 : C₀ * t * lg ≤ C₀ * t * (2 * lam) := mul_le_mul_of_nonneg_left hlg (by positivity)
  have a1 : t * (2 * lam + 1) ≤ 5 / 2 * T * (4 * lam) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have a2 := mul_le_mul_of_nonneg_left a1 hC₀
  have h7 : 2 * C₂ ≤ 2 * C₂ * (T * lam) := le_mul_of_one_le_right (by positivity) (by linarith)
  have h8 : k * q ≤ (10 * C₀ + 2 * C₂) * (T * lam) := by linarith
  have h9 : 1 / k * (k * q) = q := by field_simp
  have h10 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 1 / k)
  rw [h9] at h10
  linarith

theorem arith_final {M T lam : ℝ} (hT : 0 < T) (h : (T / 2) ^ 2 ≤ M * (T * lam)) :
    T ≤ 4 * (M * lam) := by
  by_contra hcon
  have h1 := mul_lt_mul_of_pos_left (not_le.1 hcon) hT
  linarith [show (T / 2) ^ 2 = T * T / 4 by ring]

end LogComparison

open SummedDiff LogComparison in
/-- Row 25 from rows 3, 8, 18, 21, 22 and 23. -/
theorem row25_of (h3 : Row03) (h8 : Row08) (h18 : Row18) (h21 : Row21) (h22 : Row22)
    (h23 : Row23) : Row25 := by
  classical
  intro d hd A C₁
  obtain ⟨C₃, c₃, n₁, -, h₃⟩ := h3 d hd
  obtain ⟨C₀, hC₀, herr⟩ := err_bounds hd h21 h22 h23
  set C₂ : ℝ := max C₃ 0 with hC₂def
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have hC₃₂ : C₃ ≤ C₂ := le_max_left _ _
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hK := bigK_pos hd
  obtain ⟨n₂, h₄⟩ := large hd A (max 4 (C₁ ^ 2)) (1 / 4) (by norm_num)
  set M : ℝ := 1 / (2 * d / bigK d) * (10 * C₀ + 2 * C₂) with hMdef
  have hM : 0 ≤ M := by positivity
  refine ⟨4 * M + 5, max n₁ n₂, ?_⟩
  intro n hn ℓ p hp F hF hcrude x hFx
  obtain ⟨hB, hsmall⟩ := h₄ n (le_trans (le_max_right _ _) hn)
  have h₃' := h₃ n (le_trans (le_max_left _ _) hn)
  set R : ℝ := rn d n with hRdef
  have hR4 : 4 ≤ R := (le_max_left _ _).trans hB
  have hR0 : 0 < R := by linarith
  have hRC : C₁ ^ 2 ≤ R := (le_max_right _ _).trans hB
  have hsm := hsmall ℓ hp.2.1
  have hℓ := le_quarter hd hR0.le le_rfl hsm
  set lam : ℝ := Real.log (2 + R) with hlam
  have hlam2 : 1 / 2 ≤ lam := half_le_log hR0.le
  have hMlam : 0 ≤ M * lam := by positivity
  have hF0 : ∀ y, 0 ≤ F y := (h8 d hd).1 _ _ hF.run
  have hq0 : ∀ y, (0 : ℝ) ≤ full F y := full_nonneg hF0
  have hqz : ∀ y, ¬ 0 < F y → (full F y : ℝ) = 0 := by
    intro y hy
    have : F y = 0 := le_antisymm (not_lt.1 hy) (hF0 y)
    simp [full, this]
  have hinp := input_finite (n := n) hp.2.2
  have hSfin : {y | 0 < F y}.Finite := (((h8 d hd).2.1 _ hinp).2 F hF.run).2.1
  set S : Finset (Cell d) := hSfin.toFinset with hSdef
  have hS : ∀ y, y ∈ S ↔ 0 < F y := fun y => hSfin.mem_toFinset
  -- an outermost site that sends
  obtain ⟨x₀, hx₀, hmax⟩ := S.exists_max_image (fun y => ‖cellPoint y‖) ⟨x, (hS x).2 hFx⟩
  have hxx₀ : ‖cellPoint x‖ ≤ ‖cellPoint x₀‖ := hmax x ((hS x).2 hFx)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ‖cellPoint x₀‖ - R := ⟨_, rfl⟩
  rcases le_or_gt T 2 with hT2 | hT2
  · have h1 : (4 * M + 5) * lam = 4 * (M * lam) + 5 * lam := by ring
    rw [h1]
    linarith
  have hTR : T ≤ R := by
    have h1 := hcrude x₀ ((hS x₀).1 hx₀)
    have h2 : C₁ ≤ √R := Real.le_sqrt_of_sq_le hRC
    have h3 : C₁ * √R ≤ √R * √R := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg R)
    rw [Real.mul_self_sqrt hR0.le] at h3
    linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = R + T + 1 := ⟨_, rfl⟩
  have hSL : ∀ y ∈ S, ‖cellPoint y‖ < L := fun y hy => by
    have : ‖cellPoint y‖ ≤ ‖cellPoint x₀‖ := hmax y hy
    linarith
  have hQ0 : 0 ≤ M * (T * lam) :=
    mul_nonneg hM (mul_nonneg (by linarith) (by linarith))
  -- the bound on the unit shell
  have shell : ∀ y, R - 1 ≤ ‖cellPoint y‖ → ‖cellPoint y‖ ≤ R + 1 →
      (full F y : ℝ) ≤ M * (T * lam) := by
    intro y hy1 hy2
    by_cases hFy : 0 < F y
    · have hyS := (hS y).2 hFy
      have h1 := upper h8 h18 h21 hd (C := C₂) (fun z => (h₃' z).1)
        (fun z => by linarith [(h₃' z).2.1]) hF hinp S hS hyS
      have h2 := (abs_le.1 ((h₃' y).2.2.1 (abs_le.2 ⟨by linarith, by linarith⟩))).2
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + L - ‖cellPoint y‖ := ⟨_, rfl⟩
      have ht1 : 1 ≤ t := by linarith [hSL y hyS]
      have ht3 : t ≤ 3 + T := by linarith
      obtain ⟨e1, e2⟩ := herr L (by linarith) S hSL y hyS t ht
      have h3 : |gsum S (fun z => (p z : ℝ)) y| ≤ C₀ * t :=
        ((e2 p ℓ hp.2.2).2 (R / 4) (by linarith) (by linarith)).trans
          (input_far hC₀ hR0 le_rfl (by linarith) hsm)
      exact arith_outer (by positivity) hC₀ hC₂ hT2 hlam2 (by linarith) ht3 (h2.trans hC₃₂)
        (log_le hR4 (by linarith) (by linarith) ht1) (e1 F) h3 h1
    · rw [hqz y hFy]
      exact hQ0
  -- the same bound farther out
  have beyond : ∀ y, R - 1 ≤ ‖cellPoint y‖ → (full F y : ℝ) ≤ M * (T * lam) := by
    intro y hy
    rcases le_or_gt ‖cellPoint y‖ (R + 1) with h | h
    · exact shell y hy h
    by_cases hFy : 0 < F y
    · have hV : ∀ z, z ∈ S.filter (fun z => R < ‖cellPoint z‖) ↔ 0 < F z ∧ R < ‖cellPoint z‖ :=
        fun z => by rw [Finset.mem_filter, hS]
      obtain ⟨z, hz, ⟨v, hv, i, hzv⟩, hle⟩ := max_principle h18 hd
        (S.filter fun z => R < ‖cellPoint z‖) (fun z => (full F z : ℝ)) (fun v hv => by
          have hv' := (hV v).1 hv
          exact le_trans (by positivity) (lap_full_ge h8 hd hp.2.2 hF (by linarith [hv'.2]) hv'.1))
        ((hV y).2 ⟨hFy, by linarith⟩)
      refine hle.trans ?_
      by_cases hFz : 0 < F z
      · have h1 : ‖cellPoint z‖ ≤ R := not_lt.1 fun h' => hz ((hV z).2 ⟨hFz, h'⟩)
        have h2 := (abs_le.1 (norm_add_step v i)).1
        rw [← hzv] at h2
        exact shell z (by linarith [((hV v).1 hv).2]) (by linarith)
      · change (full F z : ℝ) ≤ _
        rw [hqz z hFz]
        exact hQ0
    · rw [hqz y hFy]
      exact hQ0
  -- the strict subharmonicity at the outermost site
  have hV : ∀ z, z ∈ S.filter (fun z => rad x₀ z < T / 2) ↔ 0 < F z ∧ rad x₀ z < T / 2 :=
    fun z => by rw [Finset.mem_filter, hS]
  have hdist : ∀ z, ‖cellPoint x₀‖ - rad x₀ z ≤ ‖cellPoint z‖ := by
    intro z
    have h1 := norm_sub_norm_le (cellPoint x₀) (cellPoint z)
    rw [norm_sub_rev, ← cellPoint_sub] at h1
    unfold rad
    linarith
  obtain ⟨z, hz, ⟨v, hv, i, hzv⟩, hle⟩ := max_principle h18 hd
    (S.filter fun z => rad x₀ z < T / 2) (fun z => (full F z : ℝ) - rad x₀ z ^ 2) (fun v hv => by
      have hv' := (hV v).1 hv
      have h1 := lap_full_ge h8 hd hp.2.2 hF (by linarith [hv'.2, hdist v]) hv'.1
      rw [lap_sub, lap_sq]
      have h2 : (d : ℝ) * 2 ≤ d * d := mul_le_mul_of_nonneg_left hd' (by linarith)
      have h3 : (d : ℝ) ^ 2 = d * d := sq _
      linarith)
    ((hV x₀).2 ⟨(hS x₀).1 hx₀, by rw [rad_self]; linarith⟩)
  have hle' : (full F x₀ : ℝ) - rad x₀ x₀ ^ 2 ≤ (full F z : ℝ) - rad x₀ z ^ 2 := hle
  rw [rad_self] at hle'
  have hqz' : rad x₀ z ^ 2 ≤ full F z := by linarith [hq0 x₀]
  have hrz : T / 2 ≤ rad x₀ z := by
    by_contra hcon
    have hFz : ¬ 0 < F z := fun h => hz ((hV z).2 ⟨h, not_le.1 hcon⟩)
    rw [hqz z hFz] at hqz'
    have h1 : rad x₀ z = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hqz' (sq_nonneg _))
    rw [eq_of_rad x₀ z h1] at hFz
    exact hFz ((hS x₀).1 hx₀)
  have hfar : R - 1 ≤ ‖cellPoint z‖ := by
    have h1 := (abs_le.1 (rad_step x₀ v i)).2
    rw [← hzv] at h1
    linarith [hdist z, ((hV v).1 hv).2]
  have hsq : (T / 2) ^ 2 ≤ M * (T * lam) :=
    (pow_le_pow_left₀ (by linarith) hrz 2).trans (hqz'.trans (beyond z hfar))
  have hfinal := arith_final (by linarith) hsq
  have h1 : (4 * M + 5) * lam = 4 * (M * lam) + 5 * lam := by ring
  rw [h1]
  linarith

end

end LaplacianGrowth.PeriodicBall

#print axioms LaplacianGrowth.PeriodicBall.row25_of
