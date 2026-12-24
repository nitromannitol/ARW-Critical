import PeriodicBall.Root
import LaplacianGrowth.Potential.PolynomialGrowth
import LaplacianGrowth.Potential.SlicedBall
import LaplacianGrowth.Potential.BallGreens

/-!
# Row 6: bounds of the Green function (lines 407-416)

`g = 2 d 𝒢`, with `𝒢` the library's `zdGreen`. The Laplacian identity and the two asymptotics are the
library's; the bound of the first differences follows from the asymptotics.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

open LaplacianGrowth Real

variable {d : ℕ}

theorem norm_cellPoint (x : Cell d) : ‖cellPoint x‖ = zdNorm x :=
  PolynomialGrowth.norm_zdToEuc x

theorem norm_cellPoint_step (i : Dir d) : ‖cellPoint (step i)‖ = 1 := by
  have h : cellPoint (step i) = EuclideanSpace.single i.1 (if i.2 then (-1 : ℝ) else 1) := by
    ext j
    by_cases h : j = i.1
    · subst h
      cases hb : i.2 <;> simp [cellPoint, step, hb]
    · simp [cellPoint, step, h]
  rw [h, PiLp.norm_single]
  cases i.2 <;> simp

/-- A bound `|f| ≤ C w` for the sites of large norm holds, with another constant, at all sites with `P`:
the other sites are finitely many. -/
theorem bound_of_far (f w : Cell d → ℝ) (P : Cell d → Prop) (R C : ℝ) (hw : ∀ x, 0 ≤ w x)
    (hP : ∀ x, P x → 0 < w x) (hfar : ∀ x, P x → R ≤ zdNorm x → |f x| ≤ C * w x) :
    ∃ C' : ℝ, ∀ x, P x → |f x| ≤ C' * w x := by
  classical
  set F := (PolynomialGrowth.finite_zdBall (d := d) R).toFinset with hF
  set M := ∑ y ∈ F, |f y| / w y with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun y _ => div_nonneg (abs_nonneg _) (hw y)
  refine ⟨max C 0 + M, fun x hx => ?_⟩
  by_cases h : R ≤ zdNorm x
  · exact (hfar x hx h).trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left C 0) (le_add_of_nonneg_right hM0)) (hw x))
  · have hxF : x ∈ F := by
      rw [hF, Set.Finite.mem_toFinset]
      exact not_le.1 h
    have h1 : |f x| / w x ≤ M :=
      Finset.single_le_sum (f := fun y => |f y| / w y)
        (fun y _ => div_nonneg (abs_nonneg _) (hw y)) hxF
    rw [div_le_iff₀ (hP x hx)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (le_max_right C 0)) (hw x))

theorem laplacian_gfun (hd : 2 ≤ d) (x : Cell d) :
    (zd d).laplacian (gfun d) x = -(if x = 0 then 2 * (d : ℝ) else 0) := by
  have e : gfun d = fun y => (2 * (d : ℝ)) * zdGreen d y := rfl
  rw [e, KilledGreen.laplacian_const_mul, KilledGreen.laplacian_zdGreen_all hd]
  split_ifs <;> ring

/-- The plane: the asymptotic of `g` for the sites of large norm. -/
theorem gfun_two_far : ∃ c C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ x : Cell 2, R ≤ zdNorm x →
    |gfun 2 x + 2 / π * log (zdNorm x) - c| ≤ C * zdNorm x ^ (-(2 : ℝ)) := by
  obtain ⟨C, R, h⟩ := GreenAsymptotics.greenasymp_two
  refine ⟨-4 * potentialKappa, 4 * max C 0, max R 1, by positivity, le_max_right _ _, fun x hx => ?_⟩
  have h1 := h x ((le_max_left _ _).trans hx)
  have e : gfun 2 x + 2 / π * log (zdNorm x) - -4 * potentialKappa
      = 4 * ((-potentialKernel 2 x) - (-(1 / (2 * π)) * log (zdNorm x) - potentialKappa)) := by
    have hg : gfun 2 x = 4 * -potentialKernel 2 x := by
      unfold gfun zdGreen
      rw [if_pos (le_refl 2)]
      push_cast
      ring
    have hπ := pi_ne_zero
    rw [hg]
    field_simp
    ring
  rw [e, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_assoc]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (BallExit.zdNorm_nonneg x) _)

/-- Dimension at least three: the asymptotic of `g` for the sites of large norm. -/
theorem gfun_three_far (hd : 3 ≤ d) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ x : Cell d, R ≤ zdNorm x →
    |gfun d x - 2 * zdNorm x ^ (2 - (d : ℝ)) / (((d : ℝ) - 2) * unitBallVolume d)| ≤
      C * zdNorm x ^ (-(d : ℝ)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C, R, h⟩ := GreenAsymptotics.greenasymp_ge_three e (by omega)
  refine ⟨2 * ((e + 1 : ℕ) : ℝ) * max C 0, max R 1, by positivity, le_max_right _ _, fun x hx => ?_⟩
  have h1 := h x ((le_max_left _ _).trans hx)
  have hω : unitBallVolume (e + 1) = LaplacianGrowth.unitBallVolume (e + 1) := rfl
  have hω0 : LaplacianGrowth.unitBallVolume (e + 1) ≠ 0 := (GreenContinuum.unitBallVolume_pos _).ne'
  have hd0 : ((e + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd2 : ((e + 1 : ℕ) : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    intro h0
    linarith
  have key : gfun (e + 1) x
      - 2 * zdNorm x ^ (2 - ((e + 1 : ℕ) : ℝ)) / ((((e + 1 : ℕ) : ℝ) - 2) * unitBallVolume (e + 1))
      = 2 * ((e + 1 : ℕ) : ℝ) * (zdGreen (e + 1) x
          - greenConstAd (e + 1) * zdNorm x ^ (2 - ((e + 1 : ℕ) : ℝ))) := by
    rw [hω]
    unfold gfun greenConstAd
    field_simp
  rw [key, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((e + 1 : ℕ) : ℝ)), mul_assoc
    (2 * ((e + 1 : ℕ) : ℝ))]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (BallExit.zdNorm_nonneg x) _)

/-- Powers of `r` and of `1 + r` with a nonpositive exponent `-n`, for `1 ≤ r`. -/
theorem rpow_neg_le_one_add {r : ℝ} (hr : 1 ≤ r) {s : ℝ} (hs : s ≤ 0) :
    r ^ s ≤ 2 ^ (-s) * (1 + r) ^ s := by
  have h0 : 0 < r := by linarith
  have h1 : (2 * r) ^ s ≤ (1 + r) ^ s :=
    rpow_le_rpow_of_nonpos (by linarith) (by linarith) hs
  rw [mul_rpow (by norm_num) h0.le] at h1
  have h2 : (2 : ℝ) ^ (-s) * 2 ^ s = 1 := by
    rw [← rpow_add (by norm_num), neg_add_cancel, rpow_zero]
  calc r ^ s = 2 ^ (-s) * (2 ^ s * r ^ s) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ 2 ^ (-s) * (1 + r) ^ s := mul_le_mul_of_nonneg_left h1 (rpow_nonneg (by norm_num) _)

/-- `|r^{-n} - s^{-n}| ≤ n 2^{2n-1} r^{-(n+1)}` when `|r - s| ≤ 1` and `2 ≤ r`. -/
theorem abs_inv_pow_sub_le {r s : ℝ} (hr : 2 ≤ r) (hrs : |r - s| ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    |(r ^ n)⁻¹ - (s ^ n)⁻¹| ≤ n * 2 ^ (2 * n - 1) * (r ^ (n + 1))⁻¹ := by
  have h := abs_le.1 hrs
  have hr0 : 0 < r := by linarith
  have hs0 : r / 2 ≤ s := by linarith [h.2]
  have hs1 : s ≤ 2 * r := by linarith [h.1]
  have hs : 0 < s := by linarith
  have hrn : 0 < r ^ n := pow_pos hr0 n
  have hsn : 0 < s ^ n := pow_pos hs n
  have h1 : |s ^ n - r ^ n| ≤ n * (2 * r) ^ (n - 1) := by
    refine (abs_pow_sub_pow_le s r n).trans ?_
    have hm : max |s| |r| ≤ 2 * r := by
      rw [abs_of_pos hs, abs_of_pos hr0]
      exact max_le hs1 (by linarith)
    have hsr : |s - r| ≤ 1 := by rwa [abs_sub_comm]
    calc |s - r| * n * max |s| |r| ^ (n - 1) ≤ 1 * n * (2 * r) ^ (n - 1) := by gcongr
      _ = n * (2 * r) ^ (n - 1) := by rw [one_mul]
  have h2 : r ^ n * (r / 2) ^ n ≤ r ^ n * s ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hs0 n) hrn.le
  rw [inv_sub_inv hrn.ne' hsn.ne', abs_div, abs_of_pos (mul_pos hrn hsn)]
  refine (div_le_div₀ (by positivity) h1 (by positivity) h2).trans (le_of_eq ?_)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : m + 1 - 1 = m := by omega
  have e2 : 2 * (m + 1) - 1 = m + (m + 1) := by omega
  rw [e1, e2, div_pow, mul_pow]
  have h2m : (2 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hrm : r ^ (m + 1) ≠ 0 := hrn.ne'
  field_simp
  ring

/-- The first differences for the sites of large norm. -/
theorem gfun_diff_far (hd : 2 ≤ d) : ∃ C R : ℝ, 0 ≤ C ∧ ∀ (z : Cell d) (i : Dir d), R ≤ zdNorm z →
    |gfun d z - gfun d (z - step i)| ≤ C * (1 + zdNorm z) ^ (1 - (d : ℝ)) := by
  -- the two norms
  have hnorm : ∀ (z : Cell d) (i : Dir d), |zdNorm z - zdNorm (z - step i)| ≤ 1 := by
    intro z i
    rw [← norm_cellPoint, ← norm_cellPoint]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    have : cellPoint z - cellPoint (z - step i) = cellPoint (step i) := by
      ext j
      simp [cellPoint]
    rw [this, norm_cellPoint_step]
  -- it suffices to bound by `r^(1-d)`
  have key : ∃ K R : ℝ, 0 ≤ K ∧ 2 ≤ R ∧ ∀ (z : Cell d) (i : Dir d), R ≤ zdNorm z →
      |gfun d z - gfun d (z - step i)| ≤ K * zdNorm z ^ (1 - (d : ℝ)) := by
    rcases Nat.lt_or_ge d 3 with h3 | h3
    · have hd2 : d = 2 := by omega
      subst hd2
      obtain ⟨c, C, R, hC, hR, h⟩ := gfun_two_far
      refine ⟨C + C * 4 + 2 / π * 2, max (2 * R) 2, by positivity, le_max_right _ _, fun z i hz => ?_⟩
      set r := zdNorm z with hr
      set w := z - step i with hw
      set s := zdNorm w with hs
      have hr2 : 2 ≤ r := (le_max_right _ _).trans hz
      have hr2R : 2 * R ≤ r := (le_max_left _ _).trans hz
      have hrs := abs_le.1 (hnorm z i)
      rw [← hw, ← hr, ← hs] at hrs
      have hr0 : 0 < r := by linarith
      have hsr : r / 2 ≤ s := by linarith [hrs.2]
      have hs0 : 0 < s := by linarith
      have h1 := h z (by rw [← hr]; linarith)
      have h2 := h w (by rw [← hs]; linarith)
      rw [← hr] at h1
      rw [← hs] at h2
      have e1 : (1 : ℝ) - ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [e1, rpow_neg_one]
      have p2 : ∀ t : ℝ, 0 < t → t ^ (-(2 : ℝ)) = (t ^ 2)⁻¹ := by
        intro t ht
        rw [rpow_neg ht.le, rpow_two]
      rw [p2 r hr0] at h1
      rw [p2 s hs0] at h2
      have q1 : (r ^ 2)⁻¹ ≤ r⁻¹ := inv_anti₀ hr0 (by nlinarith)
      have q2 : (s ^ 2)⁻¹ ≤ 4 * r⁻¹ := by
        have : r ≤ 4 * s ^ 2 := by nlinarith [mul_le_mul hsr hsr (by linarith) hs0.le]
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) hr0]
        linarith
      have qlog : |log r - log s| ≤ 2 * r⁻¹ := by
        have a1 : log r - log s ≤ 2 * r⁻¹ := by
          rw [← log_div hr0.ne' hs0.ne']
          refine (log_le_sub_one_of_pos (div_pos hr0 hs0)).trans ?_
          rw [div_sub_one hs0.ne', ← div_eq_mul_inv, div_le_div_iff₀ hs0 hr0]
          nlinarith [hrs.2]
        have a2 : log s - log r ≤ 2 * r⁻¹ := by
          rw [← log_div hs0.ne' hr0.ne']
          refine (log_le_sub_one_of_pos (div_pos hs0 hr0)).trans ?_
          rw [div_sub_one hr0.ne', ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right (by linarith [hrs.1]) hr0.le
        exact abs_le.2 ⟨by linarith, a1⟩
      have split : gfun 2 z - gfun 2 w = (gfun 2 z + 2 / π * log r - c)
          - (gfun 2 w + 2 / π * log s - c) - 2 / π * (log r - log s) := by ring
      rw [split]
      refine (abs_sub _ _).trans (le_trans (add_le_add (abs_sub _ _) le_rfl) ?_)
      have hπ : (0 : ℝ) ≤ 2 / π := by positivity
      rw [abs_mul (2 / π), abs_of_nonneg hπ]
      have b1 := h1.trans (mul_le_mul_of_nonneg_left q1 hC)
      have b2 := h2.trans (mul_le_mul_of_nonneg_left q2 hC)
      have b3 := mul_le_mul_of_nonneg_left qlog hπ
      linear_combination b1 + b2 + b3
    · obtain ⟨C, R, hC, hR, h⟩ := gfun_three_far h3
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
      have hn : 1 ≤ n := by omega
      set A : ℝ := 2 / ((((n + 2 : ℕ) : ℝ) - 2) * unitBallVolume (n + 2)) with hA
      have hA0 : 0 ≤ A := by
        have h1 : 0 ≤ ((n + 2 : ℕ) : ℝ) - 2 := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
        have h2 : 0 ≤ unitBallVolume (n + 2) := ENNReal.toReal_nonneg
        exact div_nonneg (by norm_num) (mul_nonneg h1 h2)
      refine ⟨C + C * 2 ^ (n + 2) + A * (n * 2 ^ (2 * n - 1)), max (2 * R) 2, by positivity,
        le_max_right _ _, fun z i hz => ?_⟩
      set r := zdNorm z with hr
      set w := z - step i with hw
      set s := zdNorm w with hs
      have hr2 : 2 ≤ r := (le_max_right _ _).trans hz
      have hr2R : 2 * R ≤ r := (le_max_left _ _).trans hz
      have hrs := hnorm z i
      rw [← hw, ← hr, ← hs] at hrs
      have hrs' := abs_le.1 hrs
      have hr0 : 0 < r := by linarith
      have hsr : r / 2 ≤ s := by linarith [hrs'.2]
      have hs0 : 0 < s := by linarith
      have h1 := h z (by rw [← hr]; linarith)
      have h2 := h w (by rw [← hs]; linarith)
      rw [← hr] at h1
      rw [← hs] at h2
      have pmain : ∀ t : ℝ, 0 < t →
          2 * t ^ (2 - ((n + 2 : ℕ) : ℝ)) / ((((n + 2 : ℕ) : ℝ) - 2) * unitBallVolume (n + 2))
            = A * (t ^ n)⁻¹ := by
        intro t ht
        have e : (2 : ℝ) - ((n + 2 : ℕ) : ℝ) = -(n : ℝ) := by push_cast; ring
        rw [e, rpow_neg ht.le, rpow_natCast, hA]
        ring
      have perr : ∀ t : ℝ, 0 < t → t ^ (-((n + 2 : ℕ) : ℝ)) = (t ^ (n + 2))⁻¹ := by
        intro t ht
        rw [rpow_neg ht.le, rpow_natCast]
      have pgoal : r ^ (1 - ((n + 2 : ℕ) : ℝ)) = (r ^ (n + 1))⁻¹ := by
        have e : (1 : ℝ) - ((n + 2 : ℕ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [e, rpow_neg hr0.le, rpow_natCast]
      rw [pmain r hr0, perr r hr0] at h1
      rw [pmain s hs0, perr s hs0] at h2
      rw [pgoal]
      have q1 : (r ^ (n + 2))⁻¹ ≤ (r ^ (n + 1))⁻¹ :=
        inv_anti₀ (pow_pos hr0 _) (pow_le_pow_right₀ (by linarith) (by omega))
      have q2 : (s ^ (n + 2))⁻¹ ≤ 2 ^ (n + 2) * (r ^ (n + 1))⁻¹ := by
        have a1 : (s ^ (n + 2))⁻¹ ≤ ((r / 2) ^ (n + 2))⁻¹ :=
          inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hsr _)
        have a2 : ((r / 2) ^ (n + 2))⁻¹ = 2 ^ (n + 2) * (r ^ (n + 2))⁻¹ := by
          rw [div_pow, inv_div, div_eq_mul_inv]
        rw [a2] at a1
        exact a1.trans (mul_le_mul_of_nonneg_left q1 (by positivity))
      have qpow := abs_inv_pow_sub_le hr2 hrs n hn
      have split : gfun (n + 2) z - gfun (n + 2) w = (gfun (n + 2) z - A * (r ^ n)⁻¹)
          - (gfun (n + 2) w - A * (s ^ n)⁻¹) + A * ((r ^ n)⁻¹ - (s ^ n)⁻¹) := by ring
      rw [split]
      refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_sub _ _) le_rfl) ?_)
      rw [abs_mul A, abs_of_nonneg hA0]
      have b1 := h1.trans (mul_le_mul_of_nonneg_left q1 hC)
      have b2 := h2.trans (mul_le_mul_of_nonneg_left q2 hC)
      have b3 := mul_le_mul_of_nonneg_left qpow hA0
      linear_combination b1 + b2 + b3
  obtain ⟨K, R, hK, hR, h⟩ := key
  have hs : (1 : ℝ) - (d : ℝ) ≤ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  refine ⟨K * 2 ^ (-(1 - (d : ℝ))), R, by positivity, fun z i hz => ?_⟩
  refine (h z i hz).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_neg_le_one_add (by linarith) hs) hK

/-- Row 6. -/
theorem row06_holds : Row06 := by
  refine ⟨fun d hd x => laplacian_gfun hd x, ?_, ?_, ?_, ?_, ?_⟩
  · -- the plane
    obtain ⟨c, C, R, _, _, h⟩ := gfun_two_far
    obtain ⟨C', h'⟩ := bound_of_far (d := 2)
      (fun x => gfun 2 x + 2 / π * log (zdNorm x) - c) (fun x => zdNorm x ^ (-(2 : ℝ)))
      (fun x => x ≠ 0) R C (fun x => rpow_nonneg (BallExit.zdNorm_nonneg x) _)
      (fun x hx => rpow_pos_of_pos (lt_of_lt_of_le one_pos (BallGreens.one_le_zdNorm hx)) _)
      (fun x _ hx => h x hx)
    exact ⟨c, C', fun x hx => by rw [norm_cellPoint]; exact h' x hx⟩
  · -- dimension at least three
    intro d hd
    obtain ⟨C, R, _, _, h⟩ := gfun_three_far hd
    obtain ⟨C', h'⟩ := bound_of_far (d := d)
      (fun x => gfun d x - 2 * zdNorm x ^ (2 - (d : ℝ)) / (((d : ℝ) - 2) * unitBallVolume d))
      (fun x => zdNorm x ^ (-(d : ℝ))) (fun x => x ≠ 0) R C
      (fun x => rpow_nonneg (BallExit.zdNorm_nonneg x) _)
      (fun x hx => rpow_pos_of_pos (lt_of_lt_of_le one_pos (BallGreens.one_le_zdNorm hx)) _)
      (fun x _ hx => h x hx)
    exact ⟨C', fun x hx => by rw [norm_cellPoint]; exact h' x hx⟩
  · -- first differences
    intro d hd
    obtain ⟨C, R, _, h⟩ := gfun_diff_far hd
    have hw : ∀ x : Cell d, 0 < (1 + zdNorm x) ^ (1 - (d : ℝ)) := fun x =>
      rpow_pos_of_pos (by linarith [BallExit.zdNorm_nonneg x]) _
    obtain ⟨C', h'⟩ := bound_of_far (d := d)
      (fun z => ∑ i : Dir d, |gfun d z - gfun d (z - step i)|)
      (fun x => (1 + zdNorm x) ^ (1 - (d : ℝ))) (fun _ => True) R
      (Fintype.card (Dir d) * C) (fun x => (hw x).le) (fun x _ => hw x) (fun z _ hz => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        refine (Finset.sum_le_sum fun i _ => h z i hz).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])
    refine ⟨C', fun z i => ?_⟩
    rw [norm_cellPoint]
    have h1 := h' z trivial
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
    exact (Finset.single_le_sum (f := fun i => |gfun d z - gfun d (z - step i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans h1
  · -- the logarithmic bound in the plane
    obtain ⟨c, C, R, hC, hR, h⟩ := gfun_two_far
    have hlog2 : 0 < log 2 := log_pos one_lt_two
    have hw : ∀ x : Cell 2, 0 < log (2 + zdNorm x) := fun x =>
      log_pos (by linarith [BallExit.zdNorm_nonneg x])
    obtain ⟨C', h'⟩ := bound_of_far (d := 2) (gfun 2) (fun x => log (2 + zdNorm x))
      (fun _ => True) R ((C + |c|) / log 2 + 1) (fun x => (hw x).le) (fun x _ => hw x)
      (fun x _ hx => by
        have h1 := h x hx
        have hr1 : 1 ≤ zdNorm x := hR.trans hx
        have hpow : zdNorm x ^ (-(2 : ℝ)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
        have h2 := h1.trans (mul_le_mul_of_nonneg_left hpow hC)
        rw [mul_one] at h2
        have hl0 : 0 ≤ log (zdNorm x) := log_nonneg hr1
        have hl1 : log (zdNorm x) ≤ log (2 + zdNorm x) := log_le_log (by linarith) (by linarith)
        have hl2 : log 2 ≤ log (2 + zdNorm x) := log_le_log two_pos (by linarith)
        have hπ : 2 / π ≤ 1 := by
          rw [div_le_one pi_pos]
          exact two_le_pi
        have hm : 2 / π * log (zdNorm x) ≤ log (2 + zdNorm x) :=
          (mul_le_of_le_one_left hl0 hπ).trans hl1
        have hm0 : 0 ≤ 2 / π * log (zdNorm x) := mul_nonneg (by positivity) hl0
        have hconst : C + |c| ≤ (C + |c|) / log 2 * log (2 + zdNorm x) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
          exact mul_le_mul_of_nonneg_left hl2 (add_nonneg hC (abs_nonneg _))
        have habs : |gfun 2 x| ≤ C + |c| + 2 / π * log (zdNorm x) := by
          have h3 := abs_le.1 h2
          have h4 := le_abs_self c
          have h5 := neg_abs_le c
          exact abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
        rw [add_mul, one_mul]
        linarith)
    exact ⟨C', fun x => by
      rw [norm_cellPoint]
      have := h' x trivial
      exact this⟩
  · -- boundedness in dimension at least three
    intro d hd
    obtain ⟨C, R, hC, hR, h⟩ := gfun_three_far hd
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    set A : ℝ := 2 / (((d : ℝ) - 2) * unitBallVolume d) with hA
    have hA0 : 0 ≤ A := by
      have h2 : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg
      exact div_nonneg (by norm_num) (mul_nonneg (by linarith) h2)
    obtain ⟨C', h'⟩ := bound_of_far (d := d) (gfun d) (fun _ => 1) (fun _ => True) R (A + C)
      (fun _ => zero_le_one) (fun _ _ => one_pos) (fun x _ hx => by
        have h1 := h x hx
        have hr1 : 1 ≤ zdNorm x := hR.trans hx
        have p1 : zdNorm x ^ (2 - (d : ℝ)) ≤ 1 :=
          rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
        have p2 : zdNorm x ^ (-(d : ℝ)) ≤ 1 :=
          rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
        have emain : 2 * zdNorm x ^ (2 - (d : ℝ)) / (((d : ℝ) - 2) * unitBallVolume d)
            = A * zdNorm x ^ (2 - (d : ℝ)) := by
          rw [hA]
          ring
        rw [emain] at h1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left p2 hC)
        have h3 := mul_le_mul_of_nonneg_left p1 hA0
        have h4 := mul_nonneg hA0 (rpow_nonneg (BallExit.zdNorm_nonneg x) (2 - (d : ℝ)))
        have h5 := abs_le.1 h2
        rw [mul_one]
        exact abs_le.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩)
    exact ⟨C', fun x => by simpa using h' x trivial⟩

end LaplacianGrowth.PeriodicBall

#print axioms LaplacianGrowth.PeriodicBall.row06_holds
