/-
Example critical: a smaller function.  With `B t = max (3 + κ (2 - t)) 0` the function
`w + Φ` is replaced after time `3/2` by its minimum with `B`.  Nothing changes before time
`2`.  Where the minimum is `B`, a test function from below has nonpositive second space
derivative and time derivative at least `-κ`.  At time `2 + 3/κ` the function `B` vanishes.
-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace DirectedSandpile

open LatticeProb (Site unit)

private theorem smaller_solution_phi_le (z : ℝ × Rd 1) (hz : 1 ≤ z.1) : Phi z ≤ 1 := by
  have h0 : 0 < z.1 := by linarith
  have hπ := Real.pi_gt_three
  unfold Phi
  rw [ite_eq_left h0]
  have h1 : ((2 * ((1 : ℕ) : ℝ) + 1) / (4 * Real.pi * z.1)) ^ (((1 : ℕ) : ℝ) / 2) ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    rw [div_le_one (by positivity)]
    push_cast
    nlinarith
  have h2 : Real.exp (-(2 * ((1 : ℕ) : ℝ) + 1) * ‖z.2‖ ^ 2 / (4 * z.1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    push_cast
    nlinarith [sq_nonneg ‖z.2‖]
  have h3 : (1 : ℝ) / (2 * ((1 : ℕ) : ℝ) + 1) ≤ 1 := by norm_num
  exact (mul_le_mul ((mul_le_mul h3 h1 (by positivity) zero_le_one).trans (one_mul 1).le)
    h2 (Real.exp_pos _).le zero_le_one).trans (one_mul 1).le

private theorem smaller_solution_phi_cont (z : ℝ × Rd 1) (hz : 0 < z.1) :
    ContinuousAt (Phi (d := 1)) z := by
  have hz0 : z.1 ≠ 0 := hz.ne'
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have h : (Phi (d := 1)) =ᶠ[𝓝 z] fun y : ℝ × Rd 1 =>
      1 / (2 * ((1 : ℕ) : ℝ) + 1) *
        ((2 * ((1 : ℕ) : ℝ) + 1) / (4 * Real.pi * y.1)) ^ (((1 : ℕ) : ℝ) / 2) *
        Real.exp (-(2 * ((1 : ℕ) : ℝ) + 1) * ‖y.2‖ ^ 2 / (4 * y.1)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with y hy
    unfold Phi
    rw [ite_eq_left hy]
  refine ContinuousAt.congr ?_ h.symm
  refine (continuousAt_const.mul (ContinuousAt.rpow_const ?_ (Or.inr (by positivity)))).mul
    (ContinuousAt.rexp ?_)
  · exact continuousAt_const.div (continuousAt_const.mul continuousAt_fst)
      (mul_ne_zero (mul_ne_zero four_ne_zero hπ) hz0)
  · exact (continuousAt_const.mul (continuousAt_snd.norm.pow 2)).div
      (continuousAt_const.mul continuousAt_fst) (mul_ne_zero four_ne_zero hz0)

/-- At a local maximum the second derivative is not positive. -/
private theorem smaller_solution_second (k : ℝ → ℝ) (hk : IsLocalMax k 0)
    (hc : ContinuousAt k 0) : deriv (deriv k) 0 ≤ 0 := by
  by_contra h
  push Not at h
  have hmin : IsLocalMin k 0 := isLocalMin_of_deriv_deriv_pos h hk.deriv_eq_zero hc
  have hconst : k =ᶠ[𝓝 0] fun _ => k 0 := by
    filter_upwards [hk, hmin] with s h1 h2
    exact le_antisymm h1 h2
  have h2 : deriv (deriv k) 0 = 0 := by
    have h1 : deriv k =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      refine hconst.deriv.trans (Filter.Eventually.of_forall fun s => ?_)
      exact deriv_const s (k 0)
    rw [h1.deriv_eq]
    exact deriv_const 0 (0 : ℝ)
  linarith

/-- A test function which touches a function of the time alone from below. -/
private theorem smaller_solution_test (κ : ℝ) (hκ : 0 < κ) (φ : ℝ × Rd 1 → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (Half 1)) (z : ℝ × Rd 1) (hz : z ∈ Half 1)
    (hmin : IsLocalMin (fun y : ℝ × Rd 1 => max (3 + κ * (2 - y.1)) 0 - φ y) z) :
    hess φ z 0 0 ≤ 0 ∧ -κ ≤ dt φ z := by
  have hopen : IsOpen (Half 1) := isOpen_lt continuous_const continuous_fst
  have hat : ∀ y ∈ Half 1, ContDiffAt ℝ ∞ φ y := fun y hy =>
    hφ.contDiffAt (hopen.mem_nhds hy)
  have hd : ∀ y ∈ Half 1, DifferentiableAt ℝ φ y := fun y hy =>
    (hat y hy).differentiableAt (by simp)
  constructor
  · set e : Rd 1 := EuclideanSpace.single 0 1 with he
    set γ : ℝ → ℝ × Rd 1 := fun s => (z.1, z.2 + s • e) with hγ
    have hγd : ∀ s, HasDerivAt γ ((0 : ℝ), e) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => z.2 + s • e) e s := by
        simpa using ((hasDerivAt_id s).smul_const e).const_add z.2
      exact (hasDerivAt_const s z.1).prodMk h1
    have hγ0 : γ 0 = z := by simp [hγ]
    have hγc : ContinuousAt γ 0 := (hγd 0).continuousAt
    have hmem : ∀ s, γ s ∈ Half 1 := fun s => hz
    have hmax : IsLocalMax (fun s => φ (γ s)) 0 := by
      have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), max (3 + κ * (2 - z.1)) 0 - φ z ≤
          max (3 + κ * (2 - (γ s).1)) 0 - φ (γ s) := by
        have h2 : Tendsto γ (𝓝 0) (𝓝 z) := hγ0 ▸ hγc.tendsto
        exact h2.eventually hmin
      filter_upwards [h1] with s hs
      have : (γ s).1 = z.1 := rfl
      rw [this] at hs
      show φ (γ s) ≤ φ (γ 0)
      rw [hγ0]
      linarith
    have hc : ContinuousAt (fun s => φ (γ s)) 0 :=
      ContinuousAt.comp (g := φ) (f := γ) (by rw [hγ0]; exact (hd z hz).continuousAt) hγc
    have h1 : deriv (fun s => φ (γ s)) = fun s => dx 0 φ (γ s) := by
      funext s
      exact ((hd (γ s) (hmem s)).hasFDerivAt.comp_hasDerivAt s (hγd s)).deriv
    have h2 : DifferentiableAt ℝ (dx 0 φ) z := by
      have h3 : ContDiffAt ℝ 1 (fderiv ℝ φ) z :=
        (hat z hz).fderiv_right
          (le_of_eq_of_le (show (1 : WithTop ℕ∞) + 1 = ((2 : ℕ∞) : WithTop ℕ∞) from rfl)
            (WithTop.coe_le_coe.2 le_top))
      exact (h3.clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have h4 : HasDerivAt (fun s => dx 0 φ (γ s)) (hess φ z 0 0) 0 := by
      have h5 : HasFDerivAt (dx 0 φ) (fderiv ℝ (dx 0 φ) z) (γ 0) := by
        rw [hγ0]
        exact h2.hasFDerivAt
      exact h5.comp_hasDerivAt 0 (hγd 0)
    have h6 := smaller_solution_second _ hmax hc
    rwa [h1, h4.deriv] at h6
  · set γ : ℝ → ℝ × Rd 1 := fun s => (z.1 + s, z.2) with hγ
    have hγd : HasDerivAt γ ((1 : ℝ), (0 : Rd 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add z.1).prodMk (hasDerivAt_const 0 z.2)
    have hγ0 : γ 0 = z := by simp [hγ]
    have hg : HasDerivAt (fun s => φ (γ s)) (dt φ z) 0 := by
      have h5 : HasFDerivAt φ (fderiv ℝ φ z) (γ 0) := by
        rw [hγ0]
        exact (hd z hz).hasFDerivAt
      exact h5.comp_hasDerivAt 0 hγd
    have ht := (hasDerivAt_iff_tendsto_slope_zero.1 hg).mono_left
      (nhdsWithin_mono 0 (show Set.Iio (0 : ℝ) ⊆ {0}ᶜ from fun s hs => ne_of_lt hs))
    refine ge_of_tendsto ht ?_
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), max (3 + κ * (2 - z.1)) 0 - φ z ≤
        max (3 + κ * (2 - (γ s).1)) 0 - φ (γ s) := by
      have h2 : Tendsto γ (𝓝 0) (𝓝 z) := hγ0 ▸ hγd.continuousAt.tendsto
      exact h2.eventually hmin
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs (hs0 : s < 0)
    have hB : max (3 + κ * (2 - (z.1 + s))) 0 ≤ max (3 + κ * (2 - z.1)) 0 - κ * s := by
      have hks : κ * s < 0 := mul_neg_of_pos_of_neg hκ hs0
      refine max_le ?_ ?_
      · have := le_max_left (3 + κ * (2 - z.1)) 0
        linarith
      · have := le_max_right (3 + κ * (2 - z.1)) 0
        linarith
    have h3 : (γ s).1 = z.1 + s := rfl
    rw [h3] at hs
    have h4 : φ (γ s) - φ (γ 0) ≤ -κ * s := by
      rw [hγ0]
      linarith
    rw [zero_add, smul_eq_mul, inv_mul_eq_div, le_div_iff_of_neg hs0]
    exact h4

/-- A smaller function. -/
theorem smaller_solution (S : Set (SymMat 1 × ℝ)) (hS : MonotoneConstraint S) (κ : ℝ)
    (hκ : 0 < κ) (hmem : (zeroS 1, -κ) ∈ S) (w : ℝ × Rd 1 → ℝ) (hc : ContinuousOn w (Dom 1))
    (hO : Obstacle S w) (hup : ∀ z ∈ Dom 1, |w z| ≤ z.1)
    (hlow : ∀ z : ℝ × Rd 1, 1 / 5 ≤ z.1 → 1 / 4800 ≤ w z + Phi z) :
    ∃ w' : ℝ × Rd 1 → ℝ, ContinuousOn w' (Dom 1) ∧ Obstacle S w' ∧ ∃ z ∈ Dom 1, w' z < w z := by
  set B : ℝ → ℝ := fun t => max (3 + κ * (2 - t)) 0 with hB
  set w' : ℝ × Rd 1 → ℝ := fun z =>
    if z.1 < 3 / 2 then w z else min (w z) (B z.1 - Phi z) with hw'
  have hdom : ∀ y : ℝ × Rd 1, 0 < y.1 → y ∈ Dom 1 := by
    intro y hy
    refine ⟨hy.le, fun h => ?_⟩
    rw [h] at hy
    exact lt_irrefl _ hy
  -- before time `2` the minimum is `w`
  have hle : ∀ y : ℝ × Rd 1, 1 ≤ y.1 → y.1 ≤ 2 → w y ≤ B y.1 - Phi y := by
    intro y h1 h2
    have h3 := (le_abs_self (w y)).trans (hup y (hdom y (by linarith)))
    have h4 := smaller_solution_phi_le y h1
    have h5 : (3 : ℝ) ≤ B y.1 := by
      refine le_trans ?_ (le_max_left _ _)
      have := mul_nonneg hκ.le (sub_nonneg.2 h2)
      linarith
    linarith
  have heq1 : ∀ y : ℝ × Rd 1, y.1 < 2 → w' y = w y := by
    intro y hy
    simp only [hw']
    split_ifs with h
    · rfl
    · exact min_eq_left (hle y (by linarith [not_lt.1 h]) hy.le)
  have heq2 : ∀ y : ℝ × Rd 1, 1 < y.1 → w' y = min (w y) (B y.1 - Phi y) := by
    intro y hy
    simp only [hw']
    split_ifs with h
    · exact (min_eq_left (hle y hy.le (by linarith))).symm
    · rfl
  have hsum : ∀ y : ℝ × Rd 1, 1 < y.1 → w' y + Phi y = min (w y + Phi y) (B y.1) := by
    intro y hy
    rw [heq2 y hy, ← min_add_add_right, sub_add_cancel]
  have hlt2 : IsOpen {y : ℝ × Rd 1 | y.1 < 2} := isOpen_lt continuous_fst continuous_const
  have hgt1 : IsOpen {y : ℝ × Rd 1 | 1 < y.1} := isOpen_lt continuous_const continuous_fst
  refine ⟨w', ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    by_cases h : z.1 < 7 / 4
    · refine (hc z hz).congr_of_eventuallyEq ?_ (heq1 z (by linarith))
      exact nhdsWithin_le_nhds (Filter.mem_of_superset
        (hlt2.mem_nhds (show z.1 < 2 by linarith)) fun y hy => heq1 y hy)
    · have h1 : 1 < z.1 := by linarith [not_lt.1 h]
      have h2 : ContinuousWithinAt (fun y : ℝ × Rd 1 => min (w y) (B y.1 - Phi y)) (Dom 1) z := by
        have hBc : Continuous fun y : ℝ × Rd 1 => B y.1 := by
          simp only [hB]
          fun_prop
        exact (hc z hz).min (hBc.continuousWithinAt.sub
          (smaller_solution_phi_cont z (by linarith)).continuousWithinAt)
      refine h2.congr_of_eventuallyEq ?_ (heq2 z h1)
      exact nhdsWithin_le_nhds (Filter.mem_of_superset (hgt1.mem_nhds h1) fun y hy => heq2 y hy)
  · intro z hz
    have h1 := hO.above z hz
    simp only [hw']
    split_ifs
    · exact h1
    · refine le_min h1 ?_
      have : (0 : ℝ) ≤ B z.1 := le_max_right _ _
      linarith
  · intro φ hφ z hz hmin
    by_cases h : z.1 < 3 / 2
    · refine hO.inSet φ hφ z hz ?_
      filter_upwards [hmin, hlt2.mem_nhds (show z.1 < 2 by linarith)] with y hy (hy2 : y.1 < 2)
      rwa [heq1 z (by linarith), heq1 y hy2] at hy
    · have h1 : 1 < z.1 := by linarith [not_lt.1 h]
      rcases le_or_gt (w z + Phi z) (B z.1) with hv | hv
      · refine hO.inSet φ hφ z hz ?_
        filter_upwards [hmin, hgt1.mem_nhds h1] with y hy (hy1 : 1 < y.1)
        rw [hsum z h1, hsum y hy1, min_eq_left hv] at hy
        exact hy.trans (sub_le_sub_right (min_le_left _ _) _)
      · have hB' : IsLocalMin (fun y : ℝ × Rd 1 => max (3 + κ * (2 - y.1)) 0 - φ y) z := by
          filter_upwards [hmin, hgt1.mem_nhds h1] with y hy (hy1 : 1 < y.1)
          rw [hsum z h1, hsum y hy1, min_eq_right hv.le] at hy
          exact hy.trans (sub_le_sub_right (min_le_right _ _) _)
        obtain ⟨hsp, htm⟩ := smaller_solution_test κ hκ φ hφ z hz hB'
        refine hS (zeroS 1) (symHess φ z) (-κ) (dt φ z) hmem ?_ htm
        have e : (zeroS 1).1 - (symHess φ z).1
            = Matrix.diagonal fun _ : Fin 1 => -hess φ z 0 0 := by
          ext i j
          obtain rfl : i = 0 := Subsingleton.elim _ _
          obtain rfl : j = 0 := Subsingleton.elim _ _
          simp [zeroS, symHess]
          ring
        rw [e]
        exact Matrix.PosSemidef.diagonal fun _ => neg_nonneg.2 hsp
  · intro ε hε
    have h0 : (0 : ℝ × Rd 1) ∈ {y : ℝ × Rd 1 | y.1 < 2} := by simp
    filter_upwards [hO.origin ε hε, nhdsWithin_le_nhds (hlt2.mem_nhds h0)] with y hy (hy2 : y.1 < 2)
    rwa [heq1 y hy2]
  · have h3 : (0 : ℝ) < 3 / κ := by positivity
    refine ⟨(2 + 3 / κ, 0), hdom _ (show (0 : ℝ) < 2 + 3 / κ by linarith), ?_⟩
    have h1 : (1 : ℝ) < 2 + 3 / κ := by linarith
    have hB0 : B (2 + 3 / κ) = 0 := by
      have : 3 + κ * (2 - (2 + 3 / κ)) = 0 := by
        field_simp
        ring
      simp only [hB, this, max_self]
    have h2 := hlow (2 + 3 / κ, (0 : Rd 1)) (show (1 : ℝ) / 5 ≤ 2 + 3 / κ by linarith)
    rw [heq2 _ h1]
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    show B (2 + 3 / κ) - Phi (2 + 3 / κ, (0 : Rd 1)) < w (2 + 3 / κ, 0)
    rw [hB0]
    linarith

end DirectedSandpile
